{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelBinaryFamily where

-- The binary theorem in the same finite-enumeration convention as
-- StableRecognitionFiniteExponents: exponent functions on X, and
-- Cubical.Data.SumFin.totalSum.  This is the direct composition point
-- with the sorted-monomial equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-identityʳ; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Vec.Base using (lookup)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.SumFin as Fin
import Cubical.Data.FinData as Digit
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionBorelBinary using
  (Digits; digits; value; weighted; weighted-value; value-digits;
   digits-value; selected-bound; room)

sum-cong : (k : ℕ) (f g : Fin.Fin k → ℕ)
  → (∀ i → f i ≡ g i) → Fin.totalSum f ≡ Fin.totalSum g
sum-cong zero f g same = refl
sum-cong (suc k) f g same = cong₂ _+_ (same (inl tt))
  (sum-cong k (λ i → f (inr i)) (λ i → g (inr i)) (λ i → same (inr i)))

summand-bound : (k : ℕ) (f : Fin.Fin k → ℕ) (i : Fin.Fin k)
  → f i ≤ Fin.totalSum f
summand-bound zero f ()
summand-bound (suc k) f (inl tt) = ≤SumLeft
summand-bound (suc k) f (inr i) = ≤-trans (summand-bound k (λ j → f (inr j)) i) ≤SumRight

module On (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N)
  (Q : ℕ) (weight : X → ℕ) (positive : ∀ x → 0 < weight x) where

  Exponents : Type
  Exponents = X → ℕ

  Bits : Type
  Bits = X → Digits (suc Q)

  degree : Exponents → ℕ
  degree e = Fin.totalSum (λ i → e (invEq enumeration i) · weight (invEq enumeration i))

  bit-degree : Bits → ℕ
  bit-degree bs = Fin.totalSum (λ i → weighted (weight (invEq enumeration i)) (bs (invEq enumeration i)))

  encode : Exponents → Bits
  encode e x = digits (suc Q) (e x)

  decode : Bits → Exponents
  decode bs x = value (bs x)

  finite-bound : (f : X → ℕ) (x : X)
    → f x ≤ Fin.totalSum (λ i → f (invEq enumeration i))
  finite-bound f x = subst (_≤ Fin.totalSum (λ i → f (invEq enumeration i)))
    (cong f (retEq enumeration x)) (summand-bound N _ (fst enumeration x))

  exponent-bound : (e : Exponents) → degree e ≤ Q → (x : X) → e x ≤ Q
  exponent-bound e small x = ≤-trans
    (subst (_≤ e x · weight x) (·-identityʳ (e x)) (≤-·ˡ {k = e x} (positive x)))
    (≤-trans (finite-bound (λ y → e y · weight y) x) small)

  decode-encode : (e : Exponents) → degree e ≤ Q → decode (encode e) ≡ e
  decode-encode e small = funExt λ x → value-digits (suc Q) (e x)
    (≤<-trans (exponent-bound e small x) (room Q))

  encode-decode : (bs : Bits) → encode (decode bs) ≡ bs
  encode-decode bs = funExt λ x → digits-value (bs x)

  decode-degree : (bs : Bits) → degree (decode bs) ≡ bit-degree bs
  decode-degree bs = sum-cong N _ _
    (λ i → weighted-value (weight (invEq enumeration i)) (bs (invEq enumeration i)))

  encode-degree : (e : Exponents) → degree e ≤ Q → bit-degree (encode e) ≡ degree e
  encode-degree e small = sym (decode-degree (encode e)) ∙ cong degree (decode-encode e small)

  HomogeneousExponents : ℕ → Type
  HomogeneousExponents q = Σ[ e ∈ Exponents ] (degree e ≡ q)

  HomogeneousBits : ℕ → Type
  HomogeneousBits q = Σ[ bs ∈ Bits ] (bit-degree bs ≡ q)

  homogeneous-iso : (q : ℕ) → q ≤ Q → Iso (HomogeneousExponents q) (HomogeneousBits q)
  Iso.fun (homogeneous-iso q small) (e , grade) = encode e ,
    encode-degree e (subst (_≤ Q) (sym grade) small) ∙ grade
  Iso.inv (homogeneous-iso q small) (bs , grade) = decode bs , decode-degree bs ∙ grade
  Iso.sec (homogeneous-iso q small) (bs , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (encode-decode bs)
  Iso.ret (homogeneous-iso q small) (e , grade) = Σ≡Prop (λ _ → isSetℕ _ _)
    (decode-encode e (subst (_≤ Q) (sym grade) small))

  selected-total-bound : (bs : Bits) (x : X) (j : Digit.Fin (suc Q))
    → lookup j (bs x) ≡ true → pow2 (Digit.toℕ j) · weight x ≤ bit-degree bs
  selected-total-bound bs x j chosen = ≤-trans (selected-bound (weight x) (bs x) j chosen)
    (finite-bound (λ y → weighted (weight y) (bs y)) x)

  private
    forced-false : (b : Bool) → ¬ (b ≡ true) → b ≡ false
    forced-false false _ = refl
    forced-false true bad = Empty.rec (bad refl)

  outside-zero : (bs : Bits) → bit-degree bs ≤ Q
    → (x : X) (j : Digit.Fin (suc Q)) → ¬ (pow2 (Digit.toℕ j) · weight x ≤ Q)
    → lookup j (bs x) ≡ false
  outside-zero bs small x j outside = forced-false (lookup j (bs x))
    (λ chosen → outside (≤-trans (selected-total-bound bs x j chosen) small))
