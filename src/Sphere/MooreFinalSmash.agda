{-# OPTIONS --safe --cubical #-}
module Sphere.MooreFinalSmash where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using
  (Iso; compIso; invIso; isoToIsEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using
  (isHomogeneous; →∙Homogeneous≡)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct using
  (_⋀∙_; _⋀→∙_; SmashAdjIso; ⋀→∙Homogeneous≡)

private
  variable
    A B : Pointed₀

opaque
  -- Curry, precompose the outer variable, precompose the inner variable,
  -- and uncurry. Homogeneity identifies this with the actual smash map.
  smash-maps-isEquiv : (r : A →∙ B)
    → ((Z : Pointed₀) → isEquiv (λ (g : B →∙ Z) → g ∘∙ r))
    → (Y : Pointed₀) → isHomogeneous Y
    → isEquiv (λ (g : (B ⋀∙ B) →∙ Y) → g ∘∙ (r ⋀→∙ r))
  smash-maps-isEquiv {A = A} {B = B} r E Y homogeneousY =
    subst isEquiv (funExt curry-twice≡precomp) (isoToIsEquiv curry-twice)
    where
    inner : (B →∙ Y ∙) ≃∙ (A →∙ Y ∙)
    inner = ((λ g → g ∘∙ r) , E Y)
          , →∙Homogeneous≡ homogeneousY refl

    outer : Iso (B →∙ (B →∙ Y ∙)) (A →∙ (B →∙ Y ∙))
    outer = equivToIso ((λ g → g ∘∙ r) , E (B →∙ Y ∙))

    curry-twice : Iso ((B ⋀∙ B) →∙ Y) ((A ⋀∙ A) →∙ Y)
    curry-twice = compIso SmashAdjIso
      (compIso outer (compIso (pre∘∙equiv inner) (invIso SmashAdjIso)))

    -- The transports in SmashAdjIso leave the pair coordinate unchanged.
    curry-twice-β : (g : (B ⋀∙ B) →∙ Y) (a a' : fst A)
      → fst (Iso.fun curry-twice g) (inr (a , a'))
        ≡ fst g (inr (fst r a , fst r a'))
    curry-twice-β g a a' = refl

    curry-twice≡precomp : (g : (B ⋀∙ B) →∙ Y)
      → Iso.fun curry-twice g ≡ g ∘∙ (r ⋀→∙ r)
    curry-twice≡precomp g =
      ⋀→∙Homogeneous≡ homogeneousY (curry-twice-β g)
