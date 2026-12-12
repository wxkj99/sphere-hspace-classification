{-# OPTIONS --safe #-}
module Hopf.StableRecognitionProjectionTransport where

open import Cubical.Foundations.Prelude

-- Two different dependent records may carry the same projected data.
-- Transporting the whole records preserves that equality; this avoids
-- pretending the remaining record fields are judgmentally irrelevant.
module At {ℓI ℓD ℓE ℓP : Level} {I : Type ℓI}
  (D : I → Type ℓD) (E : I → Type ℓE) (P : I → Type ℓP)
  (left : (i : I) → D i → P i) (right : (i : I) → E i → P i) where

  compare : {i j : I} (p : i ≡ j) (x : D i) (y : E i)
    → left i x ≡ right i y
    → left j (subst D p x) ≡ right j (subst E p y)
  compare {i} p = J
    (λ j p → (x : D i) (y : E i) → left i x ≡ right i y
      → left j (subst D p x) ≡ right j (subst E p y))
    (λ x y q → cong (left i) (transportRefl x)
      ∙ q ∙ sym (cong (right i) (transportRefl y))) p
