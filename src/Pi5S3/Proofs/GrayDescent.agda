{-

Gray, step 1: descent for the pinch map.

For f : X → Y, the fibre of pinch_f : C_f → ΣX over north is the pushout

  R := Pushout (Unit × Ω ←Σf─ X × Ω ─Σg→ Y × T)

where Ω = (north ≡ north), T = (south ≡ north), Σf (x , p) = (tt , p) and
Σg (x , p) = (f x , transport (λ i → merid x i ≡ north) p).

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.GrayDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.HITs.Pushout.Flattening

open import Pi5S3.Base using (pinch)

module Descent {ℓ : Level} {X Y : Type ℓ} (f : X → Y) where

  ΩN : Type ℓ
  ΩN = Path (Susp X) north north

  T : Type ℓ
  T = Path (Susp X) south north

  P : X → ΩN ≡ T
  P x i = merid x i ≡ north

  e : (x : X) → ΩN ≃ T
  e x = pathToEquiv (P x)

  open FlatteningLemma {A = X} {B = Unit} {C = Y} (λ _ → tt) f
         (λ _ → ΩN) (λ _ → T) e
    public using (E ; Σf ; Σg ; flatten)

  E≡ : (c : cofib f) → E c ≡ (pinch f c ≡ north)
  E≡ (inl tt) = refl
  E≡ (inr y) = refl
  E≡ (push x i) j = ua-pathToEquiv (P x) j i

  R : Type ℓ
  R = Pushout Σf Σg

  fibPinch≃R : fiber (pinch f) north ≃ R
  fibPinch≃R =
    compEquiv (Σ-cong-equiv-snd (λ c → pathToEquiv (sym (E≡ c)))) flatten
