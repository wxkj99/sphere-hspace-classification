{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionHomogeneousPathRetraction where

-- The library's homogeneous normalization does NOT preserve every
-- unpointed homotopy.  It does retract a homotopy that already comes
-- from a complete pointed path.  The beta case below contracts the
-- actual double-composition filler and the actual normalized h(pt)
-- cancellation used by the library, rather than assuming judgmental beta.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (flipSquare)

private
  strict-beta : ∀ {ℓ ℓ'} {A : Pointed ℓ} {B : Type ℓ'}
    (f : typ A → B) (h : isHomogeneous (B , f (pt A)))
    → →∙Homogeneous≡ {f∙ = f , refl} {g∙ = f , refl} h refl ≡ refl
  strict-beta {A = A} {B = B} f h =
    sym (λ r → normalized r)
    ∙ cong (λ p → subst D p refl)
        (λ r → sym (flipSquare (contract-fix r)))
    ∙ substRefl {B = D} refl
    where
    b : B
    b = f (pt A)

    Y : Pointed _
    Y = B , b

    f∙ : A →∙ Y
    f∙ = f , refl

    δ : (r : I) → b ≡ b
    δ r = doubleCompPath-filler refl refl refl r

    D : (Y ≡ Y) → Type _
    D Q = PathP (λ i → A →∙ Q i) f∙ f∙

    bad : (r : I) → D (λ i → B , δ r i)
    bad r i .fst = f
    bad r i .snd j = δ (r ∧ j) i

    fix : (r : I) → PathP (λ i → Y ≡ (B , δ r i)) refl refl
    fix r i = hcomp
      (λ j → λ
        { (i = i0) → lCancel (h b) j
        ; (i = i1) → lCancel (h b) j
        })
      (sym (h b) ∙ h (δ r i))

    normalized : I → f∙ ≡ f∙
    normalized r = subst D (sym (flipSquare (fix r))) (bad r)

    contract-fix : fix i0 ≡ refl
    contract-fix r i = hcomp
      (λ j → λ
        { (i = i0) → lCancel (h b) (r ∨ j)
        ; (i = i1) → lCancel (h b) (r ∨ j)
        ; (r = i1) → refl
        })
      (lCancel (h b) r)

beta : ∀ {ℓ ℓ'} {A : Pointed ℓ} {B : Pointed ℓ'} {f : A →∙ B}
  (h : isHomogeneous B) → →∙Homogeneous≡ {f∙ = f} {g∙ = f} h refl ≡ refl
beta {A = A} {B = B , b} {f = f , f₀} h = J
  (λ b f₀ → (h : isHomogeneous (B , b))
    → →∙Homogeneous≡ {f∙ = f , f₀} {g∙ = f , f₀} h refl ≡ refl)
  (strict-beta f) f₀ h

retraction : ∀ {ℓ ℓ'} {A : Pointed ℓ} {B : Pointed ℓ'} {f g : A →∙ B}
  (h : isHomogeneous B) (p : f ≡ g)
  → →∙Homogeneous≡ h (cong fst p) ≡ p
retraction {f = f} h = J
  (λ g p → →∙Homogeneous≡ h (cong fst p) ≡ p) (beta h)
