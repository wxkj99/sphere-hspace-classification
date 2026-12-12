{-# OPTIONS --safe #-}
module Hopf.StableRecognitionFiniteComparisonGrid where

-- The two-region forward induction, for a genuinely finite sequence of
-- actual homology steps. Step data is required only in C_D; no basis or
-- comparison property at fibre height D or total degree D+1 is assumed.
-- Incoming/outgoing modules outside the first quadrant are actual zero
-- modules. This is a general comparison theorem, not a constructed Serre
-- sequence and not an extra hypothesis on the main theorem.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionFiniteComparison
open import Hopf.StableRecognitionFiniteComparisonBounds

module ForwardCoordinates {ℓ : Level} {A B A' B' : Type ℓ}
  (e : A ≃ A') (e' : B ≃ B') (f : A → B) (g : A' → B')
  (square : ∀ x → g (fst e x) ≡ fst e' (f x)) where

  injective : Injective f → Injective g
  injective mono x y p = sym (secEq e x)
    ∙ cong (fst e) (mono (invEq e x) (invEq e y)
        (equiv-injective (snd e') _ _
          (sym (square (invEq e x)) ∙ cong g (secEq e x)
            ∙ p ∙ cong g (sym (secEq e y)) ∙ square (invEq e y))))
    ∙ secEq e y

  equivalence : isEquiv f → isEquiv g
  equivalence proof = subst isEquiv (sym map-path)
    (snd (compEquiv (compEquiv (invEquiv e) (f , proof)) e'))
    where
    map-path : g ≡ (λ x → fst e' (f (invEq e x)))
    map-path = funExt λ x → sym (cong g (secEq e x)) ∙ square (invEq e x)

module FiniteGrid {ℓ : Level} (R : Ring ℓ) where
  Zero : LeftModule R ℓ
  fst Zero = Unit*
  snd Zero .LeftModuleStr.0m = tt*
  snd Zero .LeftModuleStr._+_ _ _ = tt*
  snd Zero .LeftModuleStr.-_ _ = tt*
  snd Zero .LeftModuleStr._⋆_ _ _ = tt*
  snd Zero .LeftModuleStr.isLeftModule = makeIsLeftModule isSetUnit*
    (λ _ _ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ _ → refl)
    (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ → refl)

  Grid : Type (ℓ-suc ℓ)
  Grid = ℕ → ℕ → LeftModule R ℓ

  GridMap : Grid → Grid → Type ℓ
  GridMap E F = (p q : ℕ) → LeftModuleHom (E p q) (F p q)

  incoming : (s : ℕ) → Grid → ℕ → ℕ → LeftModule R ℓ
  incoming s E p q with ≤Dec (suc (suc s)) p
  ... | yes (a , position) = E a (q + suc s)
  ... | no _ = Zero

  outgoing : (s : ℕ) → Grid → ℕ → ℕ → LeftModule R ℓ
  outgoing s E p q with ≤Dec (suc s) q
  ... | yes (b , position) = E (p + suc (suc s)) b
  ... | no _ = Zero

  incoming-map : (s : ℕ) {E F : Grid} → GridMap E F → (p q : ℕ)
    → LeftModuleHom (incoming s E p q) (incoming s F p q)
  incoming-map s f p q with ≤Dec (suc (suc s)) p
  ... | yes (a , position) = f a (q + suc s)
  ... | no _ = idLeftModuleHom Zero

  outgoing-map : (s : ℕ) {E F : Grid} → GridMap E F → (p q : ℕ)
    → LeftModuleHom (outgoing s E p q) (outgoing s F p q)
  outgoing-map s f p q with ≤Dec (suc s) q
  ... | yes (b , position) = f (p + suc (suc s)) b
  ... | no _ = idLeftModuleHom Zero

  record Comparison : Type (ℓ-suc ℓ) where
    field
      source target : Grid
      map : GridMap source target

  record Differential (s : ℕ) (E : Grid) (p q : ℕ) : Type ℓ where
    field
      up : LeftModuleHom (incoming s E p q) (E p q)
      down : LeftModuleHom (E p q) (outgoing s E p q)
      consecutive-zero : ∀ x → fst down (fst up x)
        ≡ LeftModuleStr.0m (snd (outgoing s E p q))

    window : Window {R = R}
    window .Window.upper = incoming s E p q
    window .Window.center = E p q
    window .Window.lower = outgoing s E p q
    window .Window.up = up
    window .Window.down = down
    window .Window.consecutive-zero = consecutive-zero

  record CellStep (s p q : ℕ) (C N : Comparison) : Type ℓ where
    private
      module C = Comparison C
      module N = Comparison N
    field
      source-differential : Differential s C.source p q
      target-differential : Differential s C.target p q

    private
      module W = Differential source-differential
      module V = Differential target-differential

    field
      upper-square : ∀ x → fst (C.map p q) (fst W.up x)
        ≡ fst V.up (fst (incoming-map s C.map p q) x)
      lower-square : ∀ x → fst (outgoing-map s C.map p q) (fst W.down x)
        ≡ fst V.down (fst (C.map p q) x)

    window-map : WindowMap W.window V.window
    window-map = record
      { upper-map = incoming-map s C.map p q
      ; center-map = C.map p q
      ; lower-map = outgoing-map s C.map p q
      ; upper-square = upper-square
      ; lower-square = lower-square
      }

    module H = InducedWindow window-map

    field
      source-next : LeftModuleEquiv H.HW.H-module (N.source p q)
      target-next : LeftModuleEquiv H.HV.H-module (N.target p q)
      next-square : ∀ x → fst (N.map p q) (fst (fst source-next) x)
        ≡ fst (fst target-next) (fst H.homology-map x)

    next-injective : Injective (fst (C.map p q))
      → isSurjection (fst (incoming-map s C.map p q))
      → Injective (fst (N.map p q))
    next-injective mono onto = ForwardCoordinates.injective
      (fst source-next) (fst target-next) (fst H.homology-map) (fst (N.map p q))
      next-square (WindowComparison.homology-injective window-map mono onto)

    next-equivalence : isEquiv (fst (C.map p q))
      → isSurjection (fst (incoming-map s C.map p q))
      → Injective (fst (outgoing-map s C.map p q))
      → isEquiv (fst (N.map p q))
    next-equivalence proof onto mono = ForwardCoordinates.equivalence
      (fst source-next) (fst target-next) (fst H.homology-map) (fst (N.map p q))
      next-square (snd (fst
        (WindowComparison.homology-equivalence window-map proof onto mono)))

  -- Only C_D needs its next-page homology identification. Values outside
  -- C_D may occur as outgoing targets, but carry no basis or mono premise.
  PageStep : (D s : ℕ) → Comparison → Comparison → Type ℓ
  PageStep D s C N = (p q : ℕ) → p + q ≤ D → q < D → CellStep s p q C N

  IsoRegionHolds : (D k s : ℕ) → Comparison → Type ℓ
  IsoRegionHolds D k s C = (p q : ℕ) → IsoRegion D k s p q
    → isEquiv (fst (Comparison.map C p q))

  MonoRegionHolds : (D k s : ℕ) → Comparison → Type ℓ
  MonoRegionHolds D k s C = (p q : ℕ) → MonoRegion D k s p q
    → Injective (fst (Comparison.map C p q))

  Invariant : (D k s : ℕ) → Comparison → Type ℓ
  Invariant D k s C = IsoRegionHolds D k s C × MonoRegionHolds D k s C

  incoming-equivalence : ∀ {D k s C} → IsoRegionHolds D k s C
    → (p q : ℕ) → MonoRegion D k s p q
    → isEquiv (fst (incoming-map s (Comparison.map C) p q))
  incoming-equivalence {D} {k} {s} known p q bound with ≤Dec (suc (suc s)) p
  ... | yes (a , position) = known a (q + suc s)
    (incoming-iso (subst (λ j → MonoRegion D k s j q) (sym position) bound))
  ... | no _ = snd (idEquiv (Unit* {ℓ}))

  outgoing-injective : ∀ {D k s C} → MonoRegionHolds D k s C
    → (p q : ℕ) → IsoRegion D k (suc s) p q
    → Injective (fst (outgoing-map s (Comparison.map C) p q))
  outgoing-injective {D} {k} {s} known p q bound with ≤Dec (suc s) q
  ... | yes (b , position) = known (p + suc (suc s)) b
    (outgoing-mono (subst (λ j → IsoRegion D k (suc s) p j) (sym position) bound))
  ... | no _ = λ x y p → p

  advance : ∀ {D k s C N} → PageStep D s C N
    → Invariant D k s C → Invariant D k (suc s) N
  advance {D} {k} {s} {C} {N} step (known-iso , known-mono) = next-iso , next-mono
    where
    next-iso : IsoRegionHolds D k (suc s) N
    next-iso p q bound = CellStep.next-equivalence
      (step p q (<-weaken (fst bound)) (<-+-transˡ (fst bound)))
      (known-iso p q (previous-iso bound))
      (isEquiv→isSurjection (incoming-equivalence {C = C} known-iso p q (iso→mono bound)))
      (outgoing-injective {C = C} known-mono p q bound)

    next-mono : MonoRegionHolds D k (suc s) N
    next-mono p q bound = CellStep.next-injective
      (step p q (fst bound) (fst (snd bound))) (known-mono p q bound)
      (isEquiv→isSurjection (incoming-equivalence {C = C} known-iso p q bound))

  data Pages (D s : ℕ) (C : Comparison) : ℕ → Type (ℓ-suc ℓ) where
    done : Pages D s C 0
    next : ∀ {n N} → PageStep D s C N → Pages D (suc s) N n → Pages D s C (suc n)

  AllInvariants : ∀ {D s C n} → ℕ → Pages D s C n → Type ℓ
  AllInvariants {D} {s} {C} k done = Invariant D k s C
  AllInvariants {D} {s} {C} k (next step rest) =
    Invariant D k s C × AllInvariants k rest

  propagate : ∀ {D k s C n} (pages : Pages D s C n)
    → Invariant D k s C → AllInvariants k pages
  propagate done initial = initial
  propagate (next step rest) initial = initial , propagate rest (advance step initial)
