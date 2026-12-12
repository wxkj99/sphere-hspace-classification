{-# OPTIONS --safe #-}
module Hopf.StableRecognitionModuleFunctionCoordinates where

-- A dependent coordinate function commutes with the actual path-iso
-- selected by a path of module indices.  The target is fixed; no group
-- structure or uniqueness of module paths is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module using (LeftModule)
open import Hopf.StableRecognitionExactCoupleCoordinates using
  (LinearIso; path-iso; path-iso-refl)

module At {ℓ ℓ' ℓ'' : Level} {R : Ring ℓ} {I : Type ℓ'}
  (A : I → LeftModule R ℓ) (T : Type ℓ'')
  (coordinate : (i : I) → fst (A i) → T) where

  forward : {i j : I} (p : i ≡ j) (x : fst (A i))
    → coordinate j (fst (LinearIso.forward (path-iso (cong A p))) x)
      ≡ coordinate i x
  forward {i} p = J (λ j p → (x : fst (A i))
      → coordinate j (fst (LinearIso.forward (path-iso (cong A p))) x)
        ≡ coordinate i x)
    (λ x → cong (coordinate i)
      (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (A i)))) p

  backward : {i j : I} (p : i ≡ j) (x : fst (A j))
    → coordinate i (fst (LinearIso.backward (path-iso (cong A p))) x)
      ≡ coordinate j x
  backward {i} p = J (λ j p → (x : fst (A j))
      → coordinate i (fst (LinearIso.backward (path-iso (cong A p))) x)
        ≡ coordinate j x)
    (λ x → cong (coordinate i)
      (cong (λ e → fst (LinearIso.backward e) x) (path-iso-refl (A i)))) p
