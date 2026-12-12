{-# OPTIONS --safe #-}
module Hopf.StableRecognitionFiniteComparisonReverse where

-- The finite descent that is essential for the reverse comparison.
-- It works on the actual finite Pages data, not on abstract dimensions.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; Unit*; isContrUnit*; isPropUnit*)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology
open import Bott.Algebra.TwoTermChainComparison
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionFiniteComparison
open import Hopf.StableRecognitionFiniteComparisonTower
open import Hopf.StableRecognitionFiniteComparisonBounds
open import Hopf.StableRecognitionFiniteComparisonGrid

record MapCoordinates {ℓ : Level} {A B A' B' : Type ℓ}
  (f : A → B) (g : A' → B') : Type ℓ where
  field
    left : A ≃ A'
    right : B ≃ B'
    square : ∀ x → g (fst left x) ≡ fst right (f x)

  surjective : isSurjection g → isSurjection f
  surjective = AcrossEquivalences.surjective left right f g square

module KernelTools {ℓ : Level} {R : Ring ℓ} (C : TwoTerm R) where
  module H = NativeHomology C
  private
    module C = TwoTerm C
    module L = LeftModuleStr (snd C.C₀)

  all-cycles : (∀ x → fst C.differential x ≡ L.0m) → H.H₁ ≃ fst C.C₁
  all-cycles zero-d = isoToEquiv
    (iso fst (λ x → x , zero-d x) (λ _ → refl) (λ _ → H.cycle-path refl))

  contractible : isContr (fst C.C₁) → isContr H.H₁
  contractible source-contr = H.cycle-zero ,
    λ y → H.cycle-path (isContr→isProp source-contr _ _)

module Reverse {ℓ : Level} (R : Ring ℓ) where
  module G = FiniteGrid R
  open G

  terminal : ∀ {D s C n} → Pages D s C n → Comparison
  terminal {C = C} done = C
  terminal (next step rest) = terminal rest

  Stable : ∀ {D s C n} → Pages D s C n → Type ℓ
  Stable {D} pages = (p q : ℕ) → p + q ≤ D
    → isEquiv (fst (Comparison.map (terminal pages) p q))

  outgoing-prop : ∀ s E p q → q < suc s → isProp (fst (outgoing s E p q))
  outgoing-prop s E p q below with ≤Dec (suc s) q
  ... | yes at-least = Empty.rec (<-irrefl (≤-trans below at-least))
  ... | no _ = isPropUnit*

  incoming-contractible : ∀ s E p q → ¬ (suc (suc s) ≤ p)
    → isContr (fst (incoming s E p q))
  incoming-contractible s E p q outside with ≤Dec (suc (suc s)) p
  ... | yes inside = Empty.rec (outside inside)
  ... | no _ = isContrUnit*

  -- A fixed cell with no outgoing differential can be descended through
  -- every remaining page by lifting a quotient class and then a boundary.
  after-outgoing : ∀ {D k s C n} (pages : Pages D s C n)
    → Invariant D k s C → (p q : ℕ) → MonoRegion D k s p q → q < suc s
    → isSurjection (fst (Comparison.map (terminal pages) p q))
    → isSurjection (fst (Comparison.map C p q))
  after-outgoing done invariant p q region below terminal-onto = terminal-onto
  after-outgoing {D} {k} {s} {C} (next {N = N} step rest) invariant p q region below terminal-onto y =
    PT.map (λ { (x , path) → fst x , cong fst path })
      (cycles-onto (y , target-zero y))
    where
    module S = CellStep (step p q (fst region) (fst (snd region)))
    module F = InducedWindow S.window-map
    module V = Differential S.target-differential

    target-zero : ∀ x → fst V.down x
      ≡ LeftModuleStr.0m (snd (outgoing s (Comparison.target C) p q))
    target-zero x = outgoing-prop s (Comparison.target C) p q below _ _

    next-onto : isSurjection (fst (Comparison.map N p q))
    next-onto = after-outgoing rest (advance step invariant) p q region
      (≤-suc below) terminal-onto

    quotient-onto : isSurjection (fst F.homology-map)
    quotient-onto = AcrossEquivalences.surjective
      (fst S.source-next) (fst S.target-next)
      (fst F.homology-map) (fst (Comparison.map N p q)) S.next-square next-onto

    cycles-onto : isSurjection (fst F.cycle-map)
    cycles-onto = TwoTermComparison.middle-surjective F.boundary-chain
      (isEquiv→isSurjection (incoming-equivalence {C = C} (fst invariant) p q region))
      quotient-onto

  -- The last step retains the actual kernel. Its successor is already
  -- past the outgoing differential, so the previous finite descent applies.
  head-cycles : ∀ {D k s C N n} (step : PageStep D s C N)
    (rest : Pages D (suc s) N n)
    → Invariant D k s C → (p q : ℕ) (region : MonoRegion D k s p q)
    → q ≤ suc s
    → isSurjection (fst (Comparison.map (terminal rest) p q))
    → isSurjection (fst (InducedWindow.cycle-map
        (CellStep.window-map (step p q (fst region) (fst (snd region))))))
  head-cycles {D} {k} {s} {C} {N} step rest invariant p q region height terminal-onto =
    TwoTermComparison.middle-surjective F.boundary-chain
      (isEquiv→isSurjection (incoming-equivalence {C = C} (fst invariant) p q region))
      quotient-onto
    where
    module S = CellStep (step p q (fst region) (fst (snd region)))
    module F = InducedWindow S.window-map

    quotient-onto : isSurjection (fst F.homology-map)
    quotient-onto = AcrossEquivalences.surjective
      (fst S.source-next) (fst S.target-next)
      (fst F.homology-map) (fst (Comparison.map N p q)) S.next-square
      (after-outgoing rest (advance step invariant) p q region
        (suc-≤-suc height) terminal-onto)

  module AtBottom {D k s : ℕ} {C N : Comparison}
    (step : PageStep D s C N) (bound : suc k ≤ D) where
    private
      total : suc k + 0 ≤ D
      total = subst (_≤ D) (sym (+-zero (suc k))) bound

      height : 0 < D
      height = <≤-trans zero-<suc bound

    bottom : CellStep s (suc k) 0 C N
    bottom = step (suc k) 0 total height

    module S = CellStep bottom
    module F = InducedWindow S.window-map
    module K = Induced F.boundary-chain

    source-region : (a : ℕ) → a + suc (suc s) ≡ suc k
      → MonoRegion D k s a (suc s)
    source-region a position = iso→mono (bottom-source position bound)

    source-cell : (a : ℕ) (position : a + suc (suc s) ≡ suc k)
      → CellStep s a (suc s) C N
    source-cell a position = step a (suc s)
      (fst (source-region a position)) (fst (snd (source-region a position)))

    -- This is structural gluing of the same differential: its incoming
    -- kernel at the bottom and its outgoing kernel at the source use
    -- specified coordinates, and their comparison maps commute. Actual
    -- page constructions must supply this from their one differential;
    -- independently chosen local up/down arrows do not suffice.
    KernelLinks : Type ℓ
    KernelLinks = (a : ℕ) (position : a + suc (suc s) ≡ suc k)
      → MapCoordinates (fst K.H₁-map)
          (fst (InducedWindow.cycle-map (CellStep.window-map (source-cell a position))))

    bottom-incoming-equiv : IsoRegionHolds D k s C
      → isEquiv (fst (incoming-map s (Comparison.map C) (suc k) 0))
    bottom-incoming-equiv known with ≤Dec (suc (suc s)) (suc k)
    ... | yes (a , position) = known a (suc s) (bottom-source position bound)
    ... | no _ = snd (idEquiv (Unit* {ℓ}))

    kernel-surjective : ∀ {n} (rest : Pages D (suc s) N n)
      → Invariant D k s C → KernelLinks → Stable rest → isSurjection (fst K.H₁-map)
    kernel-surjective rest invariant links stable = decide (≤Dec (suc (suc s)) (suc k))
      where
      decide : Dec (suc (suc s) ≤ suc k) → isSurjection (fst K.H₁-map)
      decide (yes (a , position)) = MapCoordinates.surjective (links a position)
        (head-cycles step rest invariant a (suc s) (source-region a position) ≤-refl
          (isEquiv→isSurjection (stable a (suc s) (fst (source-region a position)))))
      decide (no outside) = λ y → PT.∣ fst source-contr , isContr→isProp target-contr _ y ∣₁
        where
        source-contr : isContr K.HC.H₁
        source-contr = KernelTools.contractible F.HW.boundary-complex
          (incoming-contractible s (Comparison.source C) (suc k) 0 outside)

        target-contr : isContr K.HD.H₁
        target-contr = KernelTools.contractible F.HV.boundary-complex
          (incoming-contractible s (Comparison.target C) (suc k) 0 outside)

    recover : isEquiv (fst (incoming-map s (Comparison.map C) (suc k) 0))
      → isSurjection (fst K.H₁-map)
      → isEquiv (fst (Comparison.map N (suc k) 0))
      → isEquiv (fst (Comparison.map C (suc k) 0))
    recover incoming kernels next-eq = ForwardCoordinates.equivalence
      source-cycles target-cycles (fst F.cycle-map) (fst (Comparison.map C (suc k) 0))
      (λ _ → refl) (snd (fst
        (TwoTermComparison.middle-equivalence F.boundary-chain incoming kernels quotient-eq)))
      where
      source-cycles : F.HW.Cycles.H₁ ≃ fst (Comparison.source C (suc k) 0)
      source-cycles = KernelTools.all-cycles F.HW.lower-complex
        (λ _ → outgoing-prop s (Comparison.source C) (suc k) 0 zero-<suc _ _)

      target-cycles : F.HV.Cycles.H₁ ≃ fst (Comparison.target C (suc k) 0)
      target-cycles = KernelTools.all-cycles F.HV.lower-complex
        (λ _ → outgoing-prop s (Comparison.target C) (suc k) 0 zero-<suc _ _)

      quotient-eq : isEquiv (fst F.homology-map)
      quotient-eq = AcrossEquivalences.equivalence
        (fst S.source-next) (fst S.target-next)
        (fst F.homology-map) (fst (Comparison.map N (suc k) 0)) S.next-square
        (LeftModuleStr.is-set (snd F.HV.H-module)) next-eq

  CoherentAtBottom : ∀ {D s C n} (k : ℕ) → suc k ≤ D → Pages D s C n → Type ℓ
  CoherentAtBottom k bound done = Lift ℓ Unit
  CoherentAtBottom k bound (next step rest) =
    AtBottom.KernelLinks step bound × CoherentAtBottom k bound rest

  bottom-descent : ∀ {D k s C n} (pages : Pages D s C n)
    → Invariant D k s C → (bound : suc k ≤ D)
    → CoherentAtBottom k bound pages → Stable pages
    → isEquiv (fst (Comparison.map C (suc k) 0))
  bottom-descent {D} {k} done invariant bound links stable =
    stable (suc k) 0 (subst (_≤ D) (sym (+-zero (suc k))) bound)
  bottom-descent (next step rest) invariant bound (links , later-links) stable =
    AtBottom.recover step bound (AtBottom.bottom-incoming-equiv step bound (fst invariant))
      (AtBottom.kernel-surjective step bound rest invariant links stable)
      (bottom-descent rest (advance step invariant) bound later-links stable)
