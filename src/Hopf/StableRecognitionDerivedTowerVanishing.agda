{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedTowerVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; isContrUnit)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (π; πHom; πIso; hLevΩ+)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.Groups.Unit as UnitCohomology
import Hopf.BoundedKunnethHomotopyGroups as HLevels
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionWhiteheadConvergence as Convergence
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionFiberNaturality as Natural
import Hopf.StableRecognitionDerivedTowerPages as Actual
import Hopf.StableRecognitionDerivedVanishing as Vanishing
open import Hopf.StableRecognitionDerivedIndices

positive-cohomology : {A : Type} → isContr A → (n : ℕ)
  → isContr (Cohomology.coHom (suc n) ℤ/2 A)
positive-cohomology small n = isOfHLevelRetractFromIso zero
  (equivToIso (fst (Cohomology.coHomEquiv (suc n) (isContr→Iso isContrUnit small))))
  (UnitCohomology.isContr-Hⁿ⁺¹[Unit,G] n)

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module T = Tower.Sections B F M
  module C = Convergence.Sections B F M
  module P = Actual.Sections B F M
  module V = Vanishing.Pages P.initial

  -- Every stage above M is contractible; the original terminal theorem
  -- is extended by raising the actual mapping space's truncation level.
  terminal-stage : (a : ℕ) → M < a → isContr (T.Stage a)
  terminal-stage zero bound = Empty.rec (¬-<-zero bound)
  terminal-stage (suc a) bound = isOfHLevelΠ zero λ b →
    Tower.At.terminal (T.mapping b) a
      (HLevels.raise (suc-≤-suc (suc-≤-suc (pred-≤-pred bound)))
        (isOfHLevelΠ (suc (suc M)) (λ _ → hLevelEM ℤ/2 M)))

  terminal-D : (a k : ℕ) → M < a → isContr (fst (P.D zero a k))
  terminal-D a k bound = ST.isContr→isContrSetTrunc
    (hLevΩ+ zero (suc (suc k)) (isOfHLevelPlus (suc (suc k)) (terminal-stage a bound)))

  terminal-layer : (a : ℕ) → M < a → isContr (Layers.Sections.Layer B F M a)
  terminal-layer a bound = isContrΣ
    (terminal-stage (suc a) (≤-trans bound ≤-sucℕ))
    (λ x → isContr→isContrPath (terminal-stage a bound) _ _)

  terminal-E : (a k : ℕ) → M < a → isContr (fst (P.E zero a k))
  terminal-E a k bound = ST.isContr→isContrSetTrunc
    (hLevΩ+ zero (suc (suc k)) (isOfHLevelPlus (suc (suc k)) (terminal-layer a bound)))

  below-column : (s a k : ℕ)
    → source-stage s a ≤ suc (suc (homotopy-index s k))
    → isContr (fst (P.E s a k))
  below-column s a k bound = V.E-from-center s a k
    (C.layer-vanishes (source-stage s a) (suc (homotopy-index s k)) bound)

  above-height : (s a k : ℕ) → M < source-stage s a → isContr (fst (P.E s a k))
  above-height s a k bound = V.E-from-center s a k
    (terminal-E (source-stage s a) (homotopy-index s k) bound)

  total∙ : (a : ℕ) → C.stage∙ a →∙ Mapping.Mapping (Σ B F) M
  total∙ a = T.total-map a , refl

  total-square : (a : ℕ)
    → total∙ a ∘∙ (T.transition a , refl) ≡ total∙ (suc a)
  fst (total-square a i) = T.total-map (suc a)
  snd (total-square a i) = sym (rUnit refl) i

  -- This pins the finite descent down to the actual total-space map.
  total-normalization : (n a : ℕ) (x : π (suc n) (C.stage∙ a))
    → fst (πHom n (total∙ a)) x
      ≡ fst (πHom n (≃∙map C.initial∙)) (fst (C.down n a) x)
  total-normalization n zero x = refl
  total-normalization n (suc a) x =
    cong (λ h → fst (πHom n h) x) (sym (total-square a))
    ∙ Natural.π-compose n (total∙ a) (T.transition a , refl) x
    ∙ total-normalization n a (fst (P.Sequence.descend a n) x)

  total-isEquiv : (a k : ℕ) → a ≤ suc (suc k)
    → isEquiv (fst (πHom (suc k) (total∙ a)))
  total-isEquiv a k bound = subst isEquiv
    (sym (funExt (total-normalization (suc k) a)))
    (snd (compEquiv (fst (C.down (suc k) a) , C.down-isEquiv k a bound)
      (fst (πIso C.initial∙ (suc k)))))

  total-coordinates : (a k n : ℕ) → a ≤ suc (suc k)
    → suc (suc k) + n ≡ M
    → Iso (fst (P.D zero a k)) (Cohomology.coHom n ℤ/2 (Σ B F))
  total-coordinates a k n bound degree = compIso
    (equivToIso (fst (πHom (suc k) (total∙ a)) , total-isEquiv a k bound))
    (subst (λ m → Iso (π (suc (suc k)) (Mapping.Mapping (Σ B F) m))
      (Cohomology.coHom n ℤ/2 (Σ B F))) degree
      (Mapping.At.coefficientIso (Σ B F) (suc (suc k)) n))

  low-D : isContr (Σ B F) → (a k n : ℕ) → a ≤ suc (suc k)
    → suc (suc k) + suc n ≡ M → isContr (fst (P.D zero a k))
  low-D small a k n bound degree = isOfHLevelRetractFromIso zero
    (total-coordinates a k (suc n) bound degree) (positive-cohomology small n)

  -- A finite convergence criterion, with the exact original source and
  -- target stages exposed. It is specialized to the needed vanishing
  -- abutment, rather than claiming a general associated-graded theorem.
  stable-positive : isContr (Σ B F) → (s a k n : ℕ)
    → target-stage s a ≤ suc (suc (homotopy-index s (suc k)))
    → suc (suc (homotopy-index s (suc k))) + suc n ≡ M
    → M < source-stage s (suc (s + a))
    → isContr (fst (P.E s a k))
  stable-positive small s a k n low degree high = V.stable-criterion s a k
    (low-D small (target-stage s a) (homotopy-index s (suc k)) n low degree)
    (terminal-D (source-stage s (suc (s + a))) (homotopy-index s k) high)
