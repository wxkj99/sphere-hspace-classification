{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionFiberwiseIsoProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-iso-snd)

opaque
  sigma-retract-first : {A : Type} {B C : A → Type}
    (e : (a : A) → Iso (B a) (C a)) (z : Σ A B)
    → cong fst (retEq (isoToEquiv (Σ-cong-iso-snd e)) z) ≡ refl
  sigma-retract-first {A} {B} {C} e z =
    cong (cong fst) (retEqIsoToEquiv E z)
    ∙ cong-∙ fst (sym (Iso.ret E (Iso.inv E (Iso.fun E z)))
      ∙ cong (Iso.inv E) (Iso.sec E (Iso.fun E z))) (Iso.ret E z)
    ∙ cong (_∙ refl)
      (cong-∙ fst (sym (Iso.ret E (Iso.inv E (Iso.fun E z))))
        (cong (Iso.inv E) (Iso.sec E (Iso.fun E z))))
    ∙ sym (rUnit (refl ∙ refl)) ∙ sym (rUnit refl)
    where
    E : Iso (Σ A B) (Σ A C)
    E = Σ-cong-iso-snd e

module Vertical {A : Type} {B C : A → Type}
  (e : (a : A) → Iso (B a) (C a))
  (a : A) (b : B a) (c : C a) (p : Iso.fun (e a) b ≡ c) where

  pointed : ((Σ A B) , (a , b)) ≃∙ ((Σ A C) , (a , c))
  pointed = isoToEquiv (Σ-cong-iso-snd e) , ΣPathP (refl , p)

  opaque
    inverse-point-first : cong fst (snd (invEquiv∙ pointed)) ≡ refl
    inverse-point-first =
      cong-∙ fst (sym (cong (fst (fst (invEquiv∙ pointed))) (snd pointed)))
        (retEq (fst pointed) (a , b))
      ∙ cong (refl ∙_) (sigma-retract-first e (a , b))
      ∙ sym (lUnit refl)
