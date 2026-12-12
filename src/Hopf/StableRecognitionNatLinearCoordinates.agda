{-# OPTIONS --safe #-}
module Hopf.StableRecognitionNatLinearCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionLinearCoordinateComposition as Composition

module On {ℓ : Level} {R : Ring ℓ} (A : ℕ → LeftModule R ℓ) where
  forward : {x y : ℕ} → x ≡ y → fst (A x) → fst (A y)
  forward p = fst (LinearIso.forward (path-iso (cong A p)))

  backward : {x y : ℕ} → x ≡ y → fst (A y) → fst (A x)
  backward p = fst (LinearIso.backward (path-iso (cong A p)))

  forward-refl : {x : ℕ} (a : fst (A x)) → forward refl a ≡ a
  forward-refl {x} a = cong (λ e → fst (LinearIso.forward e) a) (path-iso-refl (A x))

  backward-refl : {x : ℕ} (a : fst (A x)) → backward refl a ≡ a
  backward-refl {x} a = cong (λ e → fst (LinearIso.backward e) a) (path-iso-refl (A x))

  coherent : {x y : ℕ} (p q : x ≡ y) (a : fst (A x)) → forward p a ≡ forward q a
  coherent p q a = cong (λ r → forward r a) (isSetℕ _ _ p q)

  backward-forward : {x y : ℕ} (p : x ≡ y) (a : fst (A y))
    → backward p a ≡ forward (sym p) a
  backward-forward {x} p = J (λ y p → (a : fst (A y)) → backward p a ≡ forward (sym p) a)
    (λ a → backward-refl a ∙ sym (forward-refl a)) p

  composite : {x y z : ℕ} (p : x ≡ y) (q : y ≡ z) (r : x ≡ z) (a : fst (A x))
    → forward q (forward p a) ≡ forward r a
  composite p q r a = Composition.Over.composite (cong A p) (cong A q) a
    ∙ cong (λ v → Composition.Over.move v a) (sym (cong-∙ A p q))
    ∙ coherent (p ∙ q) r a

  round-trip : {x y : ℕ} (p : x ≡ y) (q : y ≡ x) (a : fst (A x))
    → forward q (forward p a) ≡ a
  round-trip p q a = composite p q refl a ∙ forward-refl a
