{-# OPTIONS --safe #-}
module Hopf.StableRecognitionSetLinearCoordinates where

-- Coordinate maps indexed by a set have no ambiguous path choices.
-- This is used for pairs of actual stage/loop indices, while preserving
-- all non-definitionally-trivial module transports.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionLinearCoordinateComposition as Composition

module On {ℓ ℓ' : Level} {R : Ring ℓ} {I : Type ℓ'} (set : isSet I)
  (A : I → LeftModule R ℓ) where
  forward : {x y : I} → x ≡ y → fst (A x) → fst (A y)
  forward p = fst (LinearIso.forward (path-iso (cong A p)))

  backward : {x y : I} → x ≡ y → fst (A y) → fst (A x)
  backward p = fst (LinearIso.backward (path-iso (cong A p)))

  forward-refl : {x : I} (a : fst (A x)) → forward refl a ≡ a
  forward-refl {x} a = cong (λ e → fst (LinearIso.forward e) a) (path-iso-refl (A x))

  backward-refl : {x : I} (a : fst (A x)) → backward refl a ≡ a
  backward-refl {x} a = cong (λ e → fst (LinearIso.backward e) a) (path-iso-refl (A x))

  coherent : {x y : I} (p q : x ≡ y) (a : fst (A x)) → forward p a ≡ forward q a
  coherent p q a = cong (λ r → forward r a) (set _ _ p q)

  backward-forward : {x y : I} (p : x ≡ y) (a : fst (A y))
    → backward p a ≡ forward (sym p) a
  backward-forward {x} p = J (λ y p → (a : fst (A y)) → backward p a ≡ forward (sym p) a)
    (λ a → backward-refl a ∙ sym (forward-refl a)) p

  composite : {x y z : I} (p : x ≡ y) (q : y ≡ z) (r : x ≡ z) (a : fst (A x))
    → forward q (forward p a) ≡ forward r a
  composite p q r a = Composition.Over.composite (cong A p) (cong A q) a
    ∙ cong (λ v → Composition.Over.move v a) (sym (cong-∙ A p q))
    ∙ coherent (p ∙ q) r a

  triangle : {x y z : I} (p : x ≡ y) (q : x ≡ z) (r : y ≡ z) (a : fst (A y))
    → backward q (forward r a) ≡ backward p a
  triangle p q r a = backward-forward q (forward r a)
    ∙ composite r (sym q) (sym p) a ∙ sym (backward-forward p a)
