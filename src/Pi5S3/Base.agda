{-

Basic notation for the formalisation of

  T. Jack, A. Ljungström. "Yet another homotopy group, yet another
  Brunerie number". TYPES 2025.

- homotopy groups with the usual numbering (π n X = π_n(X))
- cofibres and the pinch map
- generalised Whitehead products [f , g] : A * B → D for f : ΣA → D, g : ΣB → D

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)
open import Cubical.Data.Unit

open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.HITs.Join
open import Cubical.HITs.Sn

open import Cubical.Homotopy.Group.Base hiding (π)
open import Cubical.Homotopy.WhiteheadProducts.Generalised.Join.Base

open import Cubical.Algebra.Group.Base

private
  variable
    ℓ ℓ' ℓ'' : Level

-- Homotopy groups with the usual numbering: π n X = π_n(X) (n ≥ 1)
π : ℕ → Pointed ℓ → Group ℓ
π n X = π'Gr (predℕ n) X

𝕊 : ℕ → Pointed₀
𝕊 n = S₊∙ n

-- Pointed cofibre C_f, pointed by the cone point
C∙ : {A : Type ℓ} {B : Type ℓ'} (f : A → B) → Pointed (ℓ-max ℓ ℓ')
C∙ f = cofib f , inl tt

-- The pinch map C_f → ΣA
pinch : {A : Type ℓ} {B : Type ℓ'} (f : A → B) → cofib f → Susp A
pinch f (inl tt) = north
pinch f (inr b) = south
pinch f (push a i) = merid a i

pinch∙ : {A : Type ℓ} {B : Type ℓ'} (f : A → B) → C∙ f →∙ Susp∙ A
pinch∙ f = pinch f , refl

-- The (pointed) fibre of the pinch map over north
fibPinch∙ : {A : Type ℓ} {B : Type ℓ'} (f : A → B) → Pointed (ℓ-max ℓ ℓ')
fibPinch∙ f = fiber (pinch f) north , inl tt , refl

-- Generalised Whitehead product [f , g] : A * B →∙ D
-- (Brunerie; Ljungström–Mörtberg; this is ·wh from the cubical library)
[_,_]ᵍ : {A : Pointed ℓ} {B : Pointed ℓ'} {D : Pointed ℓ''}
  → (Susp∙ (typ A) →∙ D) → (Susp∙ (typ B) →∙ D) → join∙ A B →∙ D
[_,_]ᵍ {A = A} {B = B} f g = ·wh A B f g
