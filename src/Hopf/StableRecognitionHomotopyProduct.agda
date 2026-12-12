{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionHomotopyProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_; ΣPathP; ≡-×)
open import Cubical.Algebra.Group using (Group; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (πGr; π'Gr; πHom; π'∘∙Hom; π'Gr≅πGr)
import Cubical.HITs.SetTruncation as ST
import Sphere.EMEval as Sphere

pointed-product : (S X Y : Pointed₀)
  → Iso (S →∙ (X ×∙ Y)) ((S →∙ X) × (S →∙ Y))
Iso.fun (pointed-product S X Y) (f , p) =
  ((λ s → fst (f s)) , cong fst p) , ((λ s → snd (f s)) , cong snd p)
Iso.inv (pointed-product S X Y) ((f , p) , (g , q)) =
  (λ s → f s , g s) , (λ i → p i , q i)
Iso.sec (pointed-product S X Y) z = refl
Iso.ret (pointed-product S X Y) z = refl

module At (X Y : Pointed₀) (n : ℕ) where
  first : (X ×∙ Y) →∙ X
  first = fst , refl

  second : (X ×∙ Y) →∙ Y
  second = snd , refl

  left : X →∙ (X ×∙ Y)
  left = (λ x → x , pt Y) , refl

  right : Y →∙ (X ×∙ Y)
  right = (λ y → pt X , y) , refl

  Source Target : Group ℓ-zero
  Source = πGr n (X ×∙ Y)
  Target = DirProd (πGr n X) (πGr n Y)

  coordinate : GroupHom Source Target
  fst coordinate z = fst (πHom n first) z , fst (πHom n second) z
  snd coordinate = makeIsGroupHom λ z w → ≡-×
    (IsGroupHom.pres· (snd (πHom n first)) z w)
    (IsGroupHom.pres· (snd (πHom n second)) z w)

  private
    sphere-product : Iso (fst (π'Gr n (X ×∙ Y)))
      (fst (π'Gr n X) × fst (π'Gr n Y))
    sphere-product = compIso (ST.setTruncIso (pointed-product (S₊∙ (suc n)) X Y))
      ST.setTruncOfProdIso

    coordinate-iso : Iso (fst Source) (fst Target)
    coordinate-iso = compIso (invIso (fst (π'Gr≅πGr n (X ×∙ Y))))
      (compIso sphere-product (iso
        (λ z → Iso.fun (fst (π'Gr≅πGr n X)) (fst z)
             , Iso.fun (fst (π'Gr≅πGr n Y)) (snd z))
        (λ z → Iso.inv (fst (π'Gr≅πGr n X)) (fst z)
             , Iso.inv (fst (π'Gr≅πGr n Y)) (snd z))
        (λ z → ≡-× (Iso.sec (fst (π'Gr≅πGr n X)) (fst z))
                     (Iso.sec (fst (π'Gr≅πGr n Y)) (snd z)))
        (λ z → ≡-× (Iso.ret (fst (π'Gr≅πGr n X)) (fst z))
                     (Iso.ret (fst (π'Gr≅πGr n Y)) (snd z)))))

    sphere-first : (z : fst (π'Gr n (X ×∙ Y)))
      → fst (Iso.fun sphere-product z) ≡ fst (π'∘∙Hom n first) z
    sphere-first = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (ΣPathP (refl , rUnit (cong fst (snd f)))))

    sphere-second : (z : fst (π'Gr n (X ×∙ Y)))
      → snd (Iso.fun sphere-product z) ≡ fst (π'∘∙Hom n second) z
    sphere-second = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (ΣPathP (refl , rUnit (cong snd (snd f)))))

    actual-coordinate : (z : fst Source) → Iso.fun coordinate-iso z ≡ fst coordinate z
    actual-coordinate z = ≡-×
      (cong (Iso.fun (fst (π'Gr≅πGr n X))) (sphere-first representative)
       ∙ Sphere.π-sphere-natural n first representative
       ∙ cong (fst (πHom n first)) (Iso.sec (fst (π'Gr≅πGr n (X ×∙ Y))) z))
      (cong (Iso.fun (fst (π'Gr≅πGr n Y))) (sphere-second representative)
       ∙ Sphere.π-sphere-natural n second representative
       ∙ cong (fst (πHom n second)) (Iso.sec (fst (π'Gr≅πGr n (X ×∙ Y))) z))
      where
      representative = Iso.inv (fst (π'Gr≅πGr n (X ×∙ Y))) z

  -- The forward function is literally the pair of the two actual π
  -- projection maps, not just an unspecified product equivalence.
  product : GroupIso Source Target
  Iso.fun (fst product) = fst coordinate
  Iso.inv (fst product) = Iso.inv coordinate-iso
  Iso.sec (fst product) z = sym (actual-coordinate (Iso.inv coordinate-iso z))
    ∙ Iso.sec coordinate-iso z
  Iso.ret (fst product) z = cong (Iso.inv coordinate-iso) (sym (actual-coordinate z))
    ∙ Iso.ret coordinate-iso z
  snd product = snd coordinate

  joint-injective : (z w : fst Source)
    → fst (πHom n first) z ≡ fst (πHom n first) w
    → fst (πHom n second) z ≡ fst (πHom n second) w → z ≡ w
  joint-injective z w p q = isoFunInjective (fst product) z w (≡-× p q)
