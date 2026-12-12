{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelBinary where

-- Fixed-width binary digits give the actual squarefree dyadic indices.
-- The width Q+1 is a convenient finite bound, not an asymptotic claim.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using
  (ℕ; zero; suc; _+_; _·_; +-suc; ·-identityˡ; ·-identityʳ;
   ·-distribˡ; ·-distribʳ; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.PolynomialGradientParity using (half; bit; pack)

private
  half-pack : (k : ℕ) (b : Bool) → half (pack k b) ≡ k
  half-pack zero false = refl
  half-pack zero true = refl
  half-pack (suc k) b = cong suc (half-pack k b)

  bit-pack : (k : ℕ) (b : Bool) → bit (pack k b) ≡ b
  bit-pack zero false = refl
  bit-pack zero true = refl
  bit-pack (suc k) b = bit-pack k b

  pack-split : (k : ℕ) → pack (half k) (bit k) ≡ k
  pack-split zero = refl
  pack-split (suc zero) = refl
  pack-split (suc (suc k)) = cong (λ n → suc (suc n)) (pack-split k)

  pack-false : (k : ℕ) → pack k false ≡ k + k
  pack-false zero = refl
  pack-false (suc k) = cong (λ n → suc (suc n)) (pack-false k)
    ∙ sym (cong suc (+-suc k k))

  pack-true : (k : ℕ) → pack k true ≡ suc (k + k)
  pack-true zero = refl
  pack-true (suc k) = cong (λ n → suc (suc n)) (pack-true k)
    ∙ sym (cong (λ n → suc (suc n)) (+-suc k k))

Digits : ℕ → Type
Digits = Vec Bool

value : {t : ℕ} → Digits t → ℕ
value [] = zero
value (b ∷ bs) = pack (value bs) b

value-false : {t : ℕ} (bs : Digits t) → value (false ∷ bs) ≡ value bs + value bs
value-false bs = pack-false (value bs)

value-true : {t : ℕ} (bs : Digits t) → value (true ∷ bs) ≡ suc (value bs + value bs)
value-true bs = pack-true (value bs)

digits : (t n : ℕ) → Digits t
digits zero n = []
digits (suc t) n = bit n ∷ digits t (half n)

digits-value : {t : ℕ} (bs : Digits t) → digits t (value bs) ≡ bs
digits-value [] = refl
digits-value {suc t} (b ∷ bs) = cong₂ _∷_ (bit-pack (value bs) b)
  (cong (digits t) (half-pack (value bs) b) ∙ digits-value bs)

private
  half-below : (n k : ℕ) → n < k + k → half n < k
  half-below n zero bound = Empty.rec (¬-<-zero bound)
  half-below zero (suc k) bound = zero-<suc
  half-below (suc zero) (suc k) bound = zero-<suc
  half-below (suc (suc n)) (suc k) bound = suc-≤-suc
    (half-below n k (pred-≤-pred (pred-≤-pred
      (subst (suc (suc n) <_) (cong suc (+-suc k k)) bound))))

value-digits : (t n : ℕ) → n < pow2 t → value (digits t n) ≡ n
value-digits zero n bound = sym (≤-antisym (pred-≤-pred bound) zero-≤)
value-digits (suc t) n bound =
  cong (λ k → pack k (bit n)) (value-digits t (half n) (half-below n (pow2 t) bound))
  ∙ pack-split n

value-small : {t : ℕ} (bs : Digits t) → value bs < pow2 t
value-small [] = ≤-refl
value-small {suc t} (false ∷ bs) = subst (_< pow2 t + pow2 t) (sym (pack-false (value bs)))
  (≤-+-≤ (value-small bs) (<-weaken (value-small bs)))
value-small {suc t} (true ∷ bs) = subst (_< pow2 t + pow2 t) (sym (pack-true (value bs)))
  (subst (_≤ pow2 t + pow2 t) (cong suc (+-suc (value bs) (value bs)))
    (≤-+-≤ (value-small bs) (value-small bs)))

binary-iso : (t : ℕ) → Iso (Σ[ n ∈ ℕ ] (n < pow2 t)) (Digits t)
Iso.fun (binary-iso t) (n , small) = digits t n
Iso.inv (binary-iso t) bs = value bs , value-small bs
Iso.sec (binary-iso t) = digits-value
Iso.ret (binary-iso t) (n , small) = Σ≡Prop (λ _ → isProp≤) (value-digits t n small)

weighted : {t : ℕ} → ℕ → Digits t → ℕ
weighted w [] = zero
weighted w (false ∷ bs) = weighted (w + w) bs
weighted w (true ∷ bs) = w + weighted (w + w) bs

private
  double-product : (k w : ℕ) → (k + k) · w ≡ k · (w + w)
  double-product k w = sym (·-distribʳ k k w) ∙ ·-distribˡ k w w

weighted-value : {t : ℕ} (w : ℕ) (bs : Digits t) → value bs · w ≡ weighted w bs
weighted-value w [] = refl
weighted-value w (false ∷ bs) = cong (_· w) (pack-false (value bs))
  ∙ double-product (value bs) w ∙ weighted-value (w + w) bs
weighted-value w (true ∷ bs) = cong (_· w) (pack-true (value bs))
  ∙ cong (w +_) (double-product (value bs) w ∙ weighted-value (w + w) bs)

selected-bound : {t : ℕ} (w : ℕ) (bs : Digits t) (i : Fin t)
  → lookup i bs ≡ true → pow2 (toℕ i) · w ≤ weighted w bs
selected-bound w (false ∷ bs) fz selected = Empty.rec (false≢true selected)
selected-bound w (true ∷ bs) fz selected =
  subst (_≤ w + weighted (w + w) bs) (sym (·-identityˡ w)) ≤SumLeft
selected-bound w (false ∷ bs) (fs i) selected =
  subst (_≤ weighted (w + w) bs) (sym (double-product (pow2 (toℕ i)) w))
    (selected-bound (w + w) bs i selected)
selected-bound w (true ∷ bs) (fs i) selected = ≤-trans
  (subst (_≤ weighted (w + w) bs) (sym (double-product (pow2 (toℕ i)) w))
    (selected-bound (w + w) bs i selected)) ≤SumRight

room : (Q : ℕ) → Q < pow2 (suc Q)
room zero = zero-<suc
room (suc Q) = ≤-+-≤ (pow2-positive (suc Q)) (room Q)

sumFin : (n : ℕ) → (Fin n → ℕ) → ℕ
sumFin zero f = zero
sumFin (suc n) f = f fz + sumFin n (λ i → f (fs i))

sum-cong : (n : ℕ) (f g : Fin n → ℕ)
  → ((i : Fin n) → f i ≡ g i) → sumFin n f ≡ sumFin n g
sum-cong zero f g same = refl
sum-cong (suc n) f g same = cong₂ _+_ (same fz)
  (sum-cong n (λ i → f (fs i)) (λ i → g (fs i)) (λ i → same (fs i)))

summand-bound : (n : ℕ) (f : Fin n → ℕ) (i : Fin n) → f i ≤ sumFin n f
summand-bound (suc n) f fz = ≤SumLeft
summand-bound (suc n) f (fs i) = ≤-trans (summand-bound n (λ j → f (fs j)) i) ≤SumRight

module Family (N Q : ℕ) (w : Fin N → ℕ) (positive : (i : Fin N) → 0 < w i) where
  Exponents : Type
  Exponents = Fin N → ℕ

  Bits : Type
  Bits = Fin N → Digits (suc Q)

  degree : Exponents → ℕ
  degree e = sumFin N (λ i → e i · w i)

  bit-degree : Bits → ℕ
  bit-degree bs = sumFin N (λ i → weighted (w i) (bs i))

  encode : Exponents → Bits
  encode e i = digits (suc Q) (e i)

  decode : Bits → Exponents
  decode bs i = value (bs i)

  exponent-bound : (e : Exponents) → degree e ≤ Q → (i : Fin N) → e i ≤ Q
  exponent-bound e small i = ≤-trans
    (subst (_≤ e i · w i) (·-identityʳ (e i)) (≤-·ˡ {k = e i} (positive i)))
    (≤-trans (summand-bound N (λ j → e j · w j) i) small)

  decode-encode : (e : Exponents) → degree e ≤ Q → decode (encode e) ≡ e
  decode-encode e small = funExt λ i → value-digits (suc Q) (e i)
    (≤<-trans (exponent-bound e small i) (room Q))

  encode-decode : (bs : Bits) → encode (decode bs) ≡ bs
  encode-decode bs = funExt λ i → digits-value (bs i)

  decode-degree : (bs : Bits) → degree (decode bs) ≡ bit-degree bs
  decode-degree bs = sum-cong N _ _ (λ i → weighted-value (w i) (bs i))

  encode-degree : (e : Exponents) → degree e ≤ Q → bit-degree (encode e) ≡ degree e
  encode-degree e small = sym (decode-degree (encode e)) ∙ cong degree (decode-encode e small)

  homogeneous-iso : (q : ℕ) → q ≤ Q
    → Iso (Σ[ e ∈ Exponents ] (degree e ≡ q)) (Σ[ bs ∈ Bits ] (bit-degree bs ≡ q))
  Iso.fun (homogeneous-iso q small) (e , grade) =
    encode e , (encode-degree e (subst (_≤ Q) (sym grade) small) ∙ grade)
  Iso.inv (homogeneous-iso q small) (bs , grade) = decode bs , (decode-degree bs ∙ grade)
  Iso.sec (homogeneous-iso q small) (bs , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (encode-decode bs)
  Iso.ret (homogeneous-iso q small) (e , grade) = Σ≡Prop (λ _ → isSetℕ _ _)
    (decode-encode e (subst (_≤ Q) (sym grade) small))

  selected-total-bound : (bs : Bits) (i : Fin N) (j : Fin (suc Q))
    → lookup j (bs i) ≡ true → pow2 (toℕ j) · w i ≤ bit-degree bs
  selected-total-bound bs i j chosen = ≤-trans (selected-bound (w i) (bs i) j chosen)
    (summand-bound N (λ a → weighted (w a) (bs a)) i)

  private
    forced-false : (b : Bool) → ¬ (b ≡ true) → b ≡ false
    forced-false false _ = refl
    forced-false true bad = Empty.rec (bad refl)

  outside-zero : (bs : Bits) → bit-degree bs ≤ Q
    → (i : Fin N) (j : Fin (suc Q)) → ¬ (pow2 (toℕ j) · w i ≤ Q)
    → lookup j (bs i) ≡ false
  outside-zero bs small i j outside = forced-false (lookup j (bs i))
    (λ chosen → outside (≤-trans (selected-total-bound bs i j chosen) small))
