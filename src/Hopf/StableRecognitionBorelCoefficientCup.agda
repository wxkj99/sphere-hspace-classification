{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelCoefficientCup where

-- A concrete EM smash pairing induced by a tensor homomorphism.
-- The final instance is the ACTUAL ordinary F2 cohomology cup on the
-- coefficient groups; neither its bilinearity nor its tensor map is
-- left as an uninstantiated field.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using
  (_⨂_; _⊗_; ⨂→AbGroup-elim-hom; inducedHom⨂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using
  (_⋀∙_; _⋀→∙_; SmashAdjIso; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (inducedFun-EM; inducedFun-EM0ₖ; inducedFun-EM-comp; isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProductTensor as Tensor
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup

em-map : {C D : AbGroup ℓ-zero} → AbGroupHom C D → (n : ℕ)
  → EM∙ C n →∙ EM∙ D n
em-map f n = inducedFun-EM f n , inducedFun-EM0ₖ n

module At (C D E : AbGroup ℓ-zero) (β : AbGroupHom (C ⨂ D) E) where
  cup : (n m : ℕ) → EM C n → EM D m → EM E (n +' m)
  cup n m x y = inducedFun-EM β (n +' m)
    (Tensor._⌣ₖ_ {G' = C} {H' = D} {n = n} {m = m} x y)

  right : (n m : ℕ) → EM C n → EM∙ D m →∙ EM∙ E (n +' m)
  right n m x = em-map β (n +' m) ∘∙ Tensor.cup∙ n m x

  curried : (n m : ℕ) → EM∙ C n →∙ (EM∙ D m →∙ EM∙ E (n +' m) ∙)
  fst (curried n m) = right n m
  snd (curried n m) = →∙Homogeneous≡ (isHomogeneousEM {G = E} (n +' m))
    (funExt λ y → cong (inducedFun-EM β (n +' m))
      (Tensor.0ₖ-⌣ₖ {G' = C} {H' = D} n m y) ∙ inducedFun-EM0ₖ (n +' m))

  smash : (n m : ℕ) → EM∙ C n ⋀∙ EM∙ D m →∙ EM∙ E (n +' m)
  smash n m = Iso.inv SmashAdjIso (curried n m)

  value : (n m : ℕ) (x : EM C n) (y : EM D m)
    → fst (smash n m) (inr (x , y)) ≡ cup n m x y
  value n m x y = refl

module Natural (C D E C' D' E' : AbGroup ℓ-zero)
  (β : AbGroupHom (C ⨂ D) E) (β' : AbGroupHom (C' ⨂ D') E')
  (left : AbGroupHom C C') (right : AbGroupHom D D') (target : AbGroupHom E E')
  (square : compGroupHom (inducedHom⨂ left right) β' ≡ compGroupHom β target) where
  private
    module S = At C D E β
    module T = At C' D' E' β'

  opaque
    value : (n m : ℕ) (x : EM C n) (y : EM D m)
      → inducedFun-EM target (n +' m) (S.cup n m x y)
        ≡ T.cup n m (inducedFun-EM left n x) (inducedFun-EM right m y)
    value n m x y =
        sym (inducedFun-EM-comp β target (n +' m)
          (Tensor._⌣ₖ_ {G' = C} {H' = D} {n = n} {m = m} x y))
      ∙ cong (λ h → inducedFun-EM h (n +' m)
          (Tensor._⌣ₖ_ {G' = C} {H' = D} {n = n} {m = m} x y)) (sym square)
      ∙ inducedFun-EM-comp (inducedHom⨂ left right) β' (n +' m)
          (Tensor._⌣ₖ_ {G' = C} {H' = D} {n = n} {m = m} x y)
      ∙ cong (inducedFun-EM β' (n +' m))
          (sym (Tensor.⌣ₖ-AbGroupHom-Distr left right n m x y))

    pointed : (n m : ℕ)
      → em-map target (n +' m) ∘∙ S.smash n m
        ≡ T.smash n m ∘∙ (em-map left n ⋀→∙ em-map right m)
    pointed n m = ⋀→∙Homogeneous≡ (isHomogeneousEM {G = E'} (n +' m)) (value n m)

module Coefficients (A : Type) (q r : ℕ) where
  C D E : AbGroup ℓ-zero
  C = Cohomology.coHomGr q ℤ/2 A
  D = Cohomology.coHomGr r ℤ/2 A
  E = Cohomology.coHomGr (q +' r) ℤ/2 A

  cup : fst C → fst D → fst E
  cup = Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r}

  tensor-hom : AbGroupHom (C ⨂ D) E
  tensor-hom = ⨂→AbGroup-elim-hom E (λ xy → cup (fst xy) (snd xy))
    (Cup.distrL⌣ {G'' = ℤ/2Ring} q r)
    (Cup.distrR⌣ {G'' = ℤ/2Ring} q r)
    (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} q r (Cohomology.0ₕ r))

  on-tensor : (x : fst C) (y : fst D) → fst tensor-hom (x ⊗ y) ≡ cup x y
  on-tensor x y = refl

  module Operation = At C D E tensor-hom
