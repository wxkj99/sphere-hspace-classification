{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLooping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω≃∙; Ω→∘∙)
import Cubical.HITs.Truncation as Tr
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionMappingCoefficients as Mapping

-- Transport of the entire tower along a pointed equivalence retains
-- both the actual projections and the transition squares.
record TowerEquivalence (A B : Pointed₀) (e : A ≃∙ B) : Type where
  field
    level : (a : ℕ) → Tower.At.space∙ A a ≃∙ Tower.At.space∙ B a
    projects : (a : ℕ)
      → Tower.At.projection B a ∘∙ ≃∙map (level a)
        ≡ ≃∙map e ∘∙ Tower.At.projection A a
    commutes : (a : ℕ)
      → Tower.At.transition∙ B a ∘∙ ≃∙map (level (suc a))
        ≡ ≃∙map (level a) ∘∙ Tower.At.transition∙ A a

tower-equivalence : {A B : Pointed₀} (e : A ≃∙ B) → TowerEquivalence A B e
tower-equivalence {B = B} = Equiv∙J (λ A e → TowerEquivalence A B e) identity
  where
  identity : TowerEquivalence B B (idEquiv (typ B) , refl)
  TowerEquivalence.level identity a = idEquiv _ , refl
  TowerEquivalence.projects identity a = refl
  TowerEquivalence.commutes identity a = refl

module CoverLoop (Y : Pointed₀) (a : ℕ) where
  module W = Tower.At Y
  module L = Tower.At (Ω Y)

  -- The inverse of PathIdTruncIso computes on the unit.  Using that
  -- direction avoids silently dropping its nontrivial encode beta path.
  paths : Iso
    (Path (Tr.∥ typ Y ∥ (suc (suc a))) Tr.∣ pt Y ∣ₕ Tr.∣ pt Y ∣ₕ)
    (Tr.∥ typ (Ω Y) ∥ (suc a))
  paths = Tr.PathIdTruncIso (suc a)

  RawFiber : Type
  RawFiber = Σ[ p ∈ typ (Ω Y) ]
    (cong (Tr.∣_∣ₕ {n = suc (suc a)}) p ≡ refl)

  loopFiberIso : Iso (typ (Ω (W.space∙ (suc a)))) RawFiber
  Iso.fun loopFiberIso q = (λ i → fst (q i)) , (λ j i → snd (q i) j)
  Iso.inv loopFiberIso (p , h) i = p i , (λ j → h j i)
  Iso.sec loopFiberIso z = refl
  Iso.ret loopFiberIso z = refl

  to-loops : L.space∙ a ≃∙ Ω (W.space∙ (suc a))
  fst to-loops = compEquiv
    (Σ-cong-equiv-snd (λ p → congEquiv (isoToEquiv (invIso paths))))
    (isoToEquiv (invIso loopFiberIso))
  snd to-loops = refl

  -- This specifies the underlying loop in Y, not just an abstract
  -- equivalence of the two cover objects.
  projects : (z : L.Space a)
    → cong fst (fst (fst to-loops) z) ≡ fst z
  projects z = refl

module CoverNatural (Y : Pointed₀) where
  module W = Tower.At Y
  module L = Tower.At (Ω Y)

  decode-lower : (a : ℕ) (z : Tr.∥ typ (Ω Y) ∥ (suc (suc a)))
    → cong (W.lower-trunc (suc a)) (Iso.inv (CoverLoop.paths Y (suc a)) z)
      ≡ Iso.inv (CoverLoop.paths Y a) (L.lower-trunc a z)
  decode-lower a = Tr.elim
    (λ _ → isOfHLevelPath (suc (suc a))
      (isOfHLevelPath (suc (suc a))
        (Tr.isOfHLevelTrunc (suc (suc a))) _ _) _ _)
    (λ _ → refl)

  transition-raw : (a : ℕ) (z : L.Space (suc a))
    → cong (W.transition (suc a))
        (fst (fst (CoverLoop.to-loops Y (suc a))) z)
      ≡ fst (fst (CoverLoop.to-loops Y a)) (L.transition a z)
  transition-raw a (p , h) k i = p i ,
    (λ j → decode-lower a (h j) k i)

  transition-natural : (a : ℕ)
    → Ω→ (W.transition∙ (suc a)) ∘∙ ≃∙map (CoverLoop.to-loops Y (suc a))
      ≡ ≃∙map (CoverLoop.to-loops Y a) ∘∙ L.transition∙ a
  transition-natural a = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ z → sym (rUnit
      (cong (W.transition (suc a)) (fst (fst (CoverLoop.to-loops Y (suc a))) z)))
      ∙ transition-raw a z)

module MappingTower (A : Type) (M : ℕ) where
  module S = Tower.At (Mapping.Mapping A M)
  module T = Tower.At (Mapping.Mapping A (suc M))
  module L = Tower.At (Ω (Mapping.Mapping A (suc M)))

  coefficients : TowerEquivalence (Mapping.Mapping A M)
    (Ω (Mapping.Mapping A (suc M))) (invEquiv∙ (Mapping.At.step A M))
  coefficients = tower-equivalence (invEquiv∙ (Mapping.At.step A M))

  raise : (a : ℕ) → S.space∙ a ≃∙ Ω (T.space∙ (suc a))
  raise a = compEquiv∙ (TowerEquivalence.level coefficients a)
    (CoverLoop.to-loops (Mapping.Mapping A (suc M)) a)

  transition-natural : (a : ℕ)
    → Ω→ (T.transition∙ (suc a)) ∘∙ ≃∙map (raise (suc a))
      ≡ ≃∙map (raise a) ∘∙ S.transition∙ a
  transition-natural a =
    sym (∘∙-assoc (Ω→ (T.transition∙ (suc a)))
      (≃∙map (CoverLoop.to-loops (Mapping.Mapping A (suc M)) (suc a)))
      (≃∙map (TowerEquivalence.level coefficients (suc a))))
    ∙ cong (_∘∙ ≃∙map (TowerEquivalence.level coefficients (suc a)))
      (CoverNatural.transition-natural (Mapping.Mapping A (suc M)) a)
    ∙ ∘∙-assoc (≃∙map (CoverLoop.to-loops (Mapping.Mapping A (suc M)) a))
      (L.transition∙ a) (≃∙map (TowerEquivalence.level coefficients (suc a)))
    ∙ cong (≃∙map (CoverLoop.to-loops (Mapping.Mapping A (suc M)) a) ∘∙_)
      (TowerEquivalence.commutes coefficients a)
    ∙ sym (∘∙-assoc (≃∙map (CoverLoop.to-loops (Mapping.Mapping A (suc M)) a))
      (≃∙map (TowerEquivalence.level coefficients a)) (S.transition∙ a))

module Pointwise (A : Type) (M a : ℕ) where
  upper : Pointed₀
  upper = Mapping.Mapping A (suc M)

  lower-mapping : Pointed₀
  lower-mapping = Mapping.Mapping A M

  loop-cover : Ω (Tower.At.space∙ upper (suc a))
    ≃∙ Tower.At.space∙ lower-mapping a
  loop-cover = compEquiv∙ (invEquiv∙ (CoverLoop.to-loops upper a))
    (TowerEquivalence.level (tower-equivalence (Mapping.At.step A M)) a)

-- Dependent products commute with loops by transposing the two
-- coordinates, including their specified zero sections.
sectionLoopIso : (B : Type) (X : B → Pointed₀)
  → Iso (typ (Ω (((b : B) → typ (X b)) , (λ b → pt (X b)))))
    ((b : B) → typ (Ω (X b)))
Iso.fun (sectionLoopIso B X) p b i = p i b
Iso.inv (sectionLoopIso B X) q i b = q b i
Iso.sec (sectionLoopIso B X) q = refl
Iso.ret (sectionLoopIso B X) p = refl

module Sections (B : Type) (F : B → Type) where
  stage∙ : (M a : ℕ) → Pointed₀
  stage∙ M a = Tower.Sections.Stage B F M a , Tower.Sections.point B F M a

  step : (M a : ℕ) → Ω (stage∙ (suc M) (suc a)) ≃∙ stage∙ M a
  fst (step M a) = compEquiv
    (isoToEquiv (sectionLoopIso B (λ b → Tower.At.space∙
      (Mapping.Mapping (F b) (suc M)) (suc a))))
    (equivΠCod (λ b → fst (Pointwise.loop-cover (F b) M a)))
  snd (step M a) = funExt (λ b → snd (Pointwise.loop-cover (F b) M a))

  transition∙ : (M a : ℕ) → stage∙ M (suc a) →∙ stage∙ M a
  transition∙ M a = Tower.Sections.transition B F M a , refl

  raise : (M a : ℕ) → stage∙ M a ≃∙ Ω (stage∙ (suc M) (suc a))
  fst (raise M a) = compEquiv
    (equivΠCod (λ b → fst (MappingTower.raise (F b) M a)))
    (isoToEquiv (invIso (sectionLoopIso B (λ b → Tower.At.space∙
      (Mapping.Mapping (F b) (suc M)) (suc a)))))
  snd (raise M a) j i b = snd (MappingTower.raise (F b) M a) j i

  raise-transition-raw : (M a : ℕ) (s : typ (stage∙ M (suc a)))
    → cong (fst (transition∙ (suc M) (suc a)))
        (fst (fst (raise M (suc a))) s)
      ≡ fst (fst (raise M a)) (fst (transition∙ M a) s)
  raise-transition-raw M a s j i b = pointwise b j i
    where
    pointwise : (b : B)
      → cong (Tower.At.transition (Mapping.Mapping (F b) (suc M)) (suc a))
          (fst (fst (MappingTower.raise (F b) M (suc a))) (s b))
        ≡ fst (fst (MappingTower.raise (F b) M a))
          (Tower.At.transition (Mapping.Mapping (F b) M) a (s b))
    pointwise b = rUnit _ ∙ funExt⁻
      (cong fst (MappingTower.transition-natural (F b) M a)) (s b)

  raise-natural : (M a : ℕ)
    → Ω→ (transition∙ (suc M) (suc a)) ∘∙ ≃∙map (raise M (suc a))
      ≡ ≃∙map (raise M a) ∘∙ transition∙ M a
  raise-natural M a = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ s → sym (rUnit _) ∙ raise-transition-raw M a s)

  -- Finite recursion shifts both the coefficient height and the cover
  -- level.  No infinite stabilization or choice of a limiting spectrum
  -- is involved in this construction.
  Raised : (k M a : ℕ) → Pointed₀
  Raised zero M a = stage∙ M a
  Raised (suc k) M a = Ω (Raised k (suc M) (suc a))

  raised-transition : (k M a : ℕ) → Raised k M (suc a) →∙ Raised k M a
  raised-transition zero M a = transition∙ M a
  raised-transition (suc k) M a = Ω→ (raised-transition k (suc M) (suc a))

  shift : (k M a : ℕ) → stage∙ M a ≃∙ Raised k M a
  shift zero M a = idEquiv _ , refl
  shift (suc k) M a = compEquiv∙ (raise M a)
    (Ω≃∙ (shift k (suc M) (suc a)))

  shift-natural : (k M a : ℕ)
    → raised-transition k M a ∘∙ ≃∙map (shift k M (suc a))
      ≡ ≃∙map (shift k M a) ∘∙ transition∙ M a
  shift-natural zero M a = refl
  shift-natural (suc k) M a =
    sym (∘∙-assoc (Ω→ (raised-transition k (suc M) (suc a)))
      (Ω→ (≃∙map (shift k (suc M) (suc (suc a)))))
      (≃∙map (raise M (suc a))))
    ∙ cong (_∘∙ ≃∙map (raise M (suc a)))
      (sym (Ω→∘∙ (raised-transition k (suc M) (suc a))
        (≃∙map (shift k (suc M) (suc (suc a)))))
      ∙ cong Ω→ (shift-natural k (suc M) (suc a))
      ∙ Ω→∘∙ (≃∙map (shift k (suc M) (suc a)))
        (transition∙ (suc M) (suc a)))
    ∙ ∘∙-assoc (Ω→ (≃∙map (shift k (suc M) (suc a))))
      (Ω→ (transition∙ (suc M) (suc a))) (≃∙map (raise M (suc a)))
    ∙ cong (Ω→ (≃∙map (shift k (suc M) (suc a))) ∘∙_)
      (raise-natural M a)
    ∙ sym (∘∙-assoc (Ω→ (≃∙map (shift k (suc M) (suc a))))
      (≃∙map (raise M a)) (transition∙ M a))

  raised-shape : (k M a : ℕ)
    → Raised k M a ≡ (Ω^ k) (stage∙ (Mapping.height k M) (Mapping.height k a))
  raised-shape zero M a = refl
  raised-shape (suc k) M a = cong Ω (raised-shape k (suc M) (suc a))


