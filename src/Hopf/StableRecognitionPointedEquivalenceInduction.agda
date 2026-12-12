{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedEquivalenceInduction where

-- Computation of the library's specified equivalence eliminators at
-- identity.  Neither EquivJ nor Equiv∙J computes judgmentally there.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed

equiv-refl : ∀ {ℓ ℓ'} {B : Type ℓ}
  (P : (A : Type ℓ) → A ≃ B → Type ℓ') (r : P B (idEquiv B))
  → EquivJ P r (idEquiv B) ≡ r
equiv-refl {B = B} P r =
  cong (λ p → subst (λ x → P (fst x) (snd x)) p r)
    (isProp→isSet (isContr→isProp (EquivContr B)) _ _
      (contrSinglEquiv (idEquiv B)) refl)
  ∙ transportRefl r

pointed-refl : ∀ {ℓ ℓ'} {B : Pointed ℓ}
  (C : (A : Pointed ℓ) → A ≃∙ B → Type ℓ')
  (r : C B (idEquiv (typ B) , refl))
  → Equiv∙J C r (idEquiv (typ B) , refl) ≡ r
pointed-refl {ℓ} {ℓ'} {B} C r =
  cong (λ h → h (pt B) (pt B) refl C r)
    (equiv-refl P base)
  ∙ cong (λ h → h C r)
      (JRefl (Q (pt B)) (λ _ x → x))
  where
  P : (A : Type ℓ) → A ≃ typ B → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ'))
  P A e = (a : A) (b : typ B) (p : fst e a ≡ b)
    (D : (X : Pointed ℓ) → X ≃∙ (typ B , b) → Type ℓ')
    → D (typ B , b) (idEquiv (typ B) , refl)
    → D (A , a) (e , p)

  Q : (a b : typ B) → a ≡ b → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ'))
  Q a b p =
    (D : (X : Pointed ℓ) → X ≃∙ (typ B , b) → Type ℓ')
    → D (typ B , b) (idEquiv (typ B) , refl)
    → D (typ B , a) (idEquiv (typ B) , p)

  base : P (typ B) (idEquiv (typ B))
  base a b = J (Q a) (λ _ x → x)
