{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionMappingCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Loopspace
  using (Ω; Ω^_; Ω→; Ω^→; Ω≃∙; Ω→pres∙; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; EM→ΩEM+1; ΩEM+1→EM; ΩEM+1→EM-refl;
         ΩEM+1→EM-hom; isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E

-- This recursion makes the finite sequence of loop comparisons compute
-- without transporting the source at each successor.  The displayed
-- equality fixes its ordinary degree: height a q = a + q.
height : ℕ → ℕ → ℕ
height zero q = q
height (suc a) q = height a (suc q)

height-sum : (a q : ℕ) → height a q ≡ a + q
height-sum zero q = refl
height-sum (suc a) q = height-sum a (suc q) ∙ +-suc a q

Mapping : Type → ℕ → Pointed₀
Mapping A q = (A → EM ℤ/2 q) , (λ _ → 0ₖ q)

add : (q : ℕ) → EM ℤ/2 q → EM ℤ/2 q → EM ℤ/2 q
add q = _+ₖ_ {G = ℤ/2} {n = q}

pull : {A B : Type} (f : B → A) (q : ℕ) → Mapping A q →∙ Mapping B q
pull f q = (λ g x → g (f x)) , refl

module At (A : Type) where
  -- The forward map is exactly pointwise loop decoding in the chosen EM
  -- model.  It uses unreduced mapping types, including in coefficient 0.
  stepIso : (q : ℕ) → Iso (typ (Ω (Mapping A (suc q)))) (typ (Mapping A q))
  Iso.fun (stepIso q) p x = ΩEM+1→EM q (λ i → p i x)
  Iso.inv (stepIso q) f i x = EM→ΩEM+1 q (f x) i
  Iso.sec (stepIso q) f i x = Iso.ret (Iso-EM-ΩEM+1 q) (f x) i
  Iso.ret (stepIso q) p i j x = Iso.sec (Iso-EM-ΩEM+1 q) (λ k → p k x) i j

  step : (q : ℕ) → Ω (Mapping A (suc q)) ≃∙ Mapping A q
  step q = isoToEquiv (stepIso q) , funExt (λ _ → ΩEM+1→EM-refl q)

  coordinates∙ : (a q : ℕ) → (Ω^ a) (Mapping A (height a q)) ≃∙ Mapping A q
  coordinates∙ zero q = idEquiv _ , refl
  coordinates∙ (suc a) q = compEquiv∙ (Ω≃∙ (coordinates∙ a (suc q))) (step q)

  coordinates : (a q : ℕ) → Iso (π a (Mapping A (height a q))) (E.coHom q ℤ/2 A)
  coordinates a q = ST.setTruncIso (equivToIso (fst (coordinates∙ a q)))

  coefficientIso : (a q : ℕ) → Iso (π a (Mapping A (a + q))) (E.coHom q ℤ/2 A)
  coefficientIso a q = subst (λ m → Iso (π a (Mapping A m)) (E.coHom q ℤ/2 A))
    (height-sum a q) (coordinates a q)

  step-add : (q : ℕ) (p r : typ (Ω (Mapping A (suc q))))
    → Iso.fun (stepIso q) (p ∙ r)
      ≡ (λ x → add q (Iso.fun (stepIso q) p x) (Iso.fun (stepIso q) r x))
  step-add q p r = funExt λ x →
    cong (ΩEM+1→EM q) (cong-∙ (λ f → f x) p r)
    ∙ ΩEM+1→EM-hom q (λ i → p i x) (λ i → r i x)

  coordinates-add : (a q : ℕ)
    (p r : typ ((Ω^ (suc a)) (Mapping A (height (suc a) q))))
    → fst (fst (coordinates∙ (suc a) q)) (p ∙ r)
      ≡ (λ x → add q (fst (fst (coordinates∙ (suc a) q)) p x)
        (fst (fst (coordinates∙ (suc a) q)) r x))
  coordinates-add a q p r =
    cong (Iso.fun (stepIso q)) (Ω→pres∙ (≃∙map (coordinates∙ a (suc q))) p r)
    ∙ step-add q (fst (Ω→ (≃∙map (coordinates∙ a (suc q)))) p)
      (fst (Ω→ (≃∙map (coordinates∙ a (suc q)))) r)

  -- πGr a is π_(a+1).  This fixes the group operation as well as the
  -- underlying coefficient type; no choice of representatives is made.
  coefficientGroupIso : (a q : ℕ)
    → GroupIso (πGr a (Mapping A (height (suc a) q)))
      (AbGroup→Group (E.coHomGr q ℤ/2 A))
  fst (coefficientGroupIso a q) = coordinates (suc a) q
  snd (coefficientGroupIso a q) = makeIsGroupHom
    (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ p r → cong ST.∣_∣₂ (coordinates-add a q p r)))

module Natural {A B : Type} (f : B → A) where
  module S = At A
  module T = At B

  step-natural : (q : ℕ)
    → ≃∙map (T.step q) ∘∙ Ω→ (pull f (suc q))
      ≡ pull f q ∘∙ ≃∙map (S.step q)
  step-natural q = →∙Homogeneous≡
    (isHomogeneousPi (λ _ → isHomogeneousEM q))
    (funExt λ p → funExt λ x → cong (ΩEM+1→EM q)
      (cong (at-x x)
        (sym (rUnit (cong (fst (pull f (suc q))) p)))))
    where
    at-x : B → typ (Ω (Mapping B (suc q))) → typ (Ω (EM∙ ℤ/2 (suc q)))
    at-x x r i = r i x

  coordinates-natural∙ : (a q : ℕ)
    → ≃∙map (T.coordinates∙ a q) ∘∙ Ω^→ a (pull f (height a q))
      ≡ pull f q ∘∙ ≃∙map (S.coordinates∙ a q)
  coordinates-natural∙ zero q = refl
  coordinates-natural∙ (suc a) q =
      ∘∙-assoc (≃∙map (T.step q))
        (Ω→ (≃∙map (T.coordinates∙ a (suc q)))) (Ω→ (Ω^→ a (pull f (height a (suc q)))))
    ∙ cong (≃∙map (T.step q) ∘∙_)
        (sym (Ω→∘∙ (≃∙map (T.coordinates∙ a (suc q))) (Ω^→ a (pull f (height a (suc q)))))
         ∙ cong Ω→ (coordinates-natural∙ a (suc q))
         ∙ Ω→∘∙ (pull f (suc q)) (≃∙map (S.coordinates∙ a (suc q))))
    ∙ sym (∘∙-assoc (≃∙map (T.step q)) (Ω→ (pull f (suc q)))
        (Ω→ (≃∙map (S.coordinates∙ a (suc q)))))
    ∙ cong (_∘∙ Ω→ (≃∙map (S.coordinates∙ a (suc q)))) (step-natural q)
    ∙ ∘∙-assoc (pull f q) (≃∙map (S.step q)) (Ω→ (≃∙map (S.coordinates∙ a (suc q))))

  coordinates-natural : (a q : ℕ) (x : π a (Mapping A (height a q)))
    → Iso.fun (T.coordinates a q) (ST.map (fst (Ω^→ a (pull f (height a q)))) x)
      ≡ E.coHomFun q f (Iso.fun (S.coordinates a q) x)
  coordinates-natural a q = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (coordinates-natural∙ a q)) p))
