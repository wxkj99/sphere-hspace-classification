{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelSupportDegree where

-- The earlier rectangular bit weight equals a sum over precisely the
-- supported dyadic indices, in any explicitly supplied enumeration.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using
  (ℕ; suc; _+_; _·_; ·-identityˡ; ·-distribˡ; ·-distribʳ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Vec.Base using ([]; _∷_; lookup)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv)
import Cubical.Data.SumFin as Fin
import Cubical.Data.FinData as Digit
open import Cubical.Relation.Nullary using (yes; no)
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionBorelBinary using (Digits; weighted)
open import Hopf.StableRecognitionBorelTensorCoordinates using (choose)
import Hopf.StableRecognitionBorelSupport as Support
import Hopf.StableRecognitionBorelFiniteRestriction as Restriction

private
  double-product : ∀ a w → (a + a) · w ≡ a · (w + w)
  double-product a w = sym (·-distribʳ a a w) ∙ ·-distribˡ a w w

weighted-sum : ∀ {t} (w : ℕ) (bs : Digits t)
  → weighted w bs ≡ Fin.totalSum (λ j →
      choose (lookup (Fin.SumFin→FinData j) bs) (pow2 (Digit.toℕ (Fin.SumFin→FinData j)) · w))
weighted-sum w [] = refl
weighted-sum w (false ∷ bs) = weighted-sum (w + w) bs
  ∙ cong Fin.totalSum (funExt λ j → cong (choose (lookup (Fin.SumFin→FinData j) bs))
    (sym (double-product (pow2 (Digit.toℕ (Fin.SumFin→FinData j))) w)))
weighted-sum w (true ∷ bs) = cong₂ _+_ (sym (·-identityˡ w))
  (weighted-sum (w + w) bs
    ∙ cong Fin.totalSum (funExt λ j → cong (choose (lookup (Fin.SumFin→FinData j) bs))
      (sym (double-product (pow2 (Digit.toℕ (Fin.SumFin→FinData j))) w))))

module On (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N)
  (Q : ℕ) (weight : X → ℕ) (positive : ∀ x → 0 < weight x)
  (M : ℕ) (supported : Support.On.Index X N enumeration Q weight positive ≃ Fin.Fin M) where
  module S = Support.On X N enumeration Q weight positive

  Rectangle : Type
  Rectangle = X × Digit.Fin (suc Q)

  rectangle : Rectangle ≃ Fin.Fin (N · suc Q)
  rectangle = compEquiv (Σ-cong-equiv enumeration (λ _ → Fin.FinData≃SumFin))
    (Fin.SumFin×≃ N (suc Q))

  index-weight : Rectangle → ℕ
  index-weight z = pow2 (Digit.toℕ (snd z)) · weight (fst z)

  module Rect = Restriction.Rectangular X (Digit.Fin (suc Q)) N (suc Q) (N · suc Q)
    enumeration Fin.FinData≃SumFin rectangle

  module R = Restriction.On Rectangle (N · suc Q) rectangle
    (λ z → index-weight z ≤ Q) (λ _ → isProp≤) (λ z → ≤Dec (index-weight z) Q) M supported

  private
    rectangle-value : S.B.Bits → Rectangle → ℕ
    rectangle-value bs (x , j) = choose (lookup j (bs x)) (index-weight (x , j))

    bit-rectangle : (bs : S.B.Bits) → S.B.bit-degree bs
      ≡ Fin.totalSum (λ i → rectangle-value bs (invEq rectangle i))
    bit-rectangle bs = cong Fin.totalSum (funExt λ i → weighted-sum (weight (invEq enumeration i)) (bs (invEq enumeration i)))
      ∙ Rect.sum-rectangle (rectangle-value bs)

  supported-value : S.Choices → S.Index → ℕ
  supported-value c z = choose (c z) (index-weight (fst z))

  private
    point : (c : S.Choices) (z : Rectangle)
      → rectangle-value (S.inflate c) z ≡ R.extend (supported-value c) z
    point c (x , j) = cong (λ b → choose b (index-weight (x , j))) (S.inflate-lookup c x j) ∙ entry
      where
      entry : choose (S.extend-entry c x j) (index-weight (x , j)) ≡ R.extend (supported-value c) (x , j)
      entry with ≤Dec (index-weight (x , j)) Q
      ... | yes small = refl
      ... | no _ = refl

  supported-sum : (c : S.Choices) → S.choice-degree c
    ≡ Fin.totalSum (λ i → supported-value c (invEq supported i))
  supported-sum c = bit-rectangle (S.inflate c)
    ∙ cong Fin.totalSum (funExt λ i → point c (invEq rectangle i))
    ∙ R.sum-restriction (supported-value c)
