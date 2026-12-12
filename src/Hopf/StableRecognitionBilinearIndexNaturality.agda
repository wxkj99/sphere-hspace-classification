{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBilinearIndexNaturality where

-- A family of bilinear products commutes with the ACTUAL path-iso in
-- all three arguments.  The reflexive case calibrates path-iso-refl;
-- neither that coordinate nor its inverse is assumed judgmental id.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionExactCoupleCoordinates

module At {ℓ ℓ' : Level} {R : Ring ℓ} {I : Type ℓ'}
  (A B C : I → LeftModule R ℓ) (product : (i : I) → Bilinear (A i) (B i) (C i)) where

  forward-natural : {i j : I} (p : i ≡ j) (x : fst (A i)) (y : fst (B i))
    → fst (LinearIso.forward (path-iso (cong C p))) (Bilinear.value (product i) x y)
      ≡ Bilinear.value (product j)
          (fst (LinearIso.forward (path-iso (cong A p))) x)
          (fst (LinearIso.forward (path-iso (cong B p))) y)
  forward-natural {i} p = J
    (λ j p → (x : fst (A i)) (y : fst (B i))
      → fst (LinearIso.forward (path-iso (cong C p))) (Bilinear.value (product i) x y)
        ≡ Bilinear.value (product j)
            (fst (LinearIso.forward (path-iso (cong A p))) x)
            (fst (LinearIso.forward (path-iso (cong B p))) y))
    (λ x y → cong (λ e → fst (LinearIso.forward e) (Bilinear.value (product i) x y))
        (path-iso-refl (C i))
      ∙ sym (cong₂ (Bilinear.value (product i))
          (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (A i)))
          (cong (λ e → fst (LinearIso.forward e) y) (path-iso-refl (B i))))) p

  backward-natural : {i j : I} (p : i ≡ j) (x : fst (A j)) (y : fst (B j))
    → fst (LinearIso.backward (path-iso (cong C p))) (Bilinear.value (product j) x y)
      ≡ Bilinear.value (product i)
          (fst (LinearIso.backward (path-iso (cong A p))) x)
          (fst (LinearIso.backward (path-iso (cong B p))) y)
  backward-natural {i} p = J
    (λ j p → (x : fst (A j)) (y : fst (B j))
      → fst (LinearIso.backward (path-iso (cong C p))) (Bilinear.value (product j) x y)
        ≡ Bilinear.value (product i)
            (fst (LinearIso.backward (path-iso (cong A p))) x)
            (fst (LinearIso.backward (path-iso (cong B p))) y))
    (λ x y → cong (λ e → fst (LinearIso.backward e) (Bilinear.value (product i) x y))
        (path-iso-refl (C i))
      ∙ sym (cong₂ (Bilinear.value (product i))
          (cong (λ e → fst (LinearIso.backward e) x) (path-iso-refl (A i)))
          (cong (λ e → fst (LinearIso.backward e) y) (path-iso-refl (B i))))) p
