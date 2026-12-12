{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreFinalRPCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.S1 using (S¹; base; loop; IsoFunSpaceS¹)
open import Cubical.HITs.Pushout using (cofib; inl; inr; push)
open import Cubical.HITs.RPn using (RP²; point; line; square; RP²FunCharacIso)

private
  variable
    ℓ : Level

-- The dependent circle universal property, with strict cell evaluation.
circle-sections-Iso : (B : S¹ → Type ℓ)
  → Iso ((a : S¹) → B a)
      (Σ[ b ∈ B base ] PathP (λ i → B (loop i)) b b)
Iso.fun (circle-sections-Iso B) f = f base , cong f loop
Iso.inv (circle-sections-Iso B) (b , p) base = b
Iso.inv (circle-sections-Iso B) (b , p) (loop i) = p i
Iso.sec (circle-sections-Iso B) _ = refl
Iso.ret (circle-sections-Iso B) f =
  funExt λ { base → refl ; (loop i) → refl }

-- Retain the actual attaching map; no degree classification is used.
module CofibreCells (d : S¹ → S¹) (d-base : d base ≡ base) where
  -- The main application has d base judgmentally base.  The following
  -- generic UP itself does not need the displayed basepoint equation.
  Raw : (Z : Type ℓ) → Type ℓ
  Raw Z = Σ[ g ∈ (S¹ → Z) ] Σ[ z ∈ Z ] ((a : S¹) → z ≡ g (d a))

  maps-Iso : (Z : Type ℓ) → Iso (cofib d → Z) (Raw Z)
  Iso.fun (maps-Iso Z) f = (f ∘ inr) , f (inl tt) , (λ a → cong f (push a))
  Iso.inv (maps-Iso Z) (g , z , h) (inl tt) = z
  Iso.inv (maps-Iso Z) (g , z , h) (inr a) = g a
  Iso.inv (maps-Iso Z) (g , z , h) (push a i) = h a i
  Iso.sec (maps-Iso Z) _ = refl
  Iso.ret (maps-Iso Z) f = funExt λ
    { (inl tt) → refl ; (inr a) → refl ; (push a i) → refl }

-- The cone vertex and the path to its prescribed endpoint are contractible.
end-singleton : {Z : Type ℓ} (x : Z) → isContr (Σ[ z ∈ Z ] z ≡ x)
fst (end-singleton x) = x , refl
fst (snd (end-singleton x) (z , p) i) = p (~ i)
snd (snd (end-singleton x) (z , p) i) j = p (~ i ∨ j)

module NormalCone {Z : Type ℓ} (h : S¹ → Z) where
  Cone : Type ℓ
  Cone = Σ[ z ∈ Z ] ((a : S¹) → z ≡ h a)

  Boundary : (Σ[ z ∈ Z ] z ≡ h base) → Type ℓ
  Boundary (z , p) = PathP (λ i → z ≡ h (loop i)) p p

  rotate-Iso : Iso (cong h loop ≡ refl) (Boundary (h base , refl))
  Iso.fun rotate-Iso q i j = q (~ j) i
  Iso.inv rotate-Iso q i j = q j (~ i)
  Iso.sec rotate-Iso _ = refl
  Iso.ret rotate-Iso _ = refl

  cone-Iso : Iso (cong h loop ≡ refl) Cone
  cone-Iso = compIso rotate-Iso
    (compIso (invIso (Σ-contractFstIso (end-singleton (h base))))
      (compIso Σ-assoc-Iso
        (Σ-cong-iso-snd (λ z → invIso (circle-sections-Iso (λ a → z ≡ h a))))))

-- A normalized cone is an equivalence of mapping data, not only a recursor.
module NormalizedCofibre (d : S¹ → S¹) where
  Data : (Z : Type ℓ) → Type ℓ
  Data Z = Σ[ g ∈ (S¹ → Z) ] (cong (g ∘ d) loop ≡ refl)

  raw-Iso : (Z : Type ℓ)
    → Iso (Data Z) (Σ[ g ∈ (S¹ → Z) ] Σ[ z ∈ Z ] ((a : S¹) → z ≡ g (d a)))
  raw-Iso Z = Σ-cong-iso-snd (λ g → NormalCone.cone-Iso (g ∘ d))

RPData : (Z : Type ℓ) → Type ℓ
RPData Z = Σ[ x ∈ Z ] Σ[ p ∈ (x ≡ x) ] p ≡ sym p

RP-rec : {Z : Type ℓ} → RPData Z → RP² → Z
RP-rec = Iso.inv RP²FunCharacIso
