{-# OPTIONS --safe #-}
module Hopf.CriticalBaseAdem where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; isSetℕ; +-zero; +-assoc)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation hiding (distL; distR)

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]
  unit : ∀ {n} (x : Op n) → zeroOp +A x ≡ x
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aUnit a))
  comm : ∀ {n} (x y : Op n) → x +A y ≡ y +A x
  comm = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ a b → Q.eq/ _ _ (aComm a b))
  runit : ∀ {n} (x : Op n) → x +A zeroOp ≡ x
  runit x = comm x zeroOp ∙ unit x
  assoc : ∀ {n} (x y z : Op n) → x +A (y +A z) ≡ (x +A y) +A z
  assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (aAssoc a b c))
  cancel : ∀ {n} (x : Op n) → x +A x ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (char2 a))
  fixed-cast : ∀ {n} (p : n ≡ n) (x : Raw n) → rep (subst Raw p x) ≡ rep x
  fixed-cast p x = cong rep (cong (λ e → subst Raw e x) (isSetℕ _ _ p refl) ∙ substRefl {B = Raw} x)
  up≤ : ∀ n {a b} → a ≤ b → a ≤ n + b
  up≤ zero p = p
  up≤ (suc n) p = ≤-suc (up≤ n p)
  cut : ∀ a b u → u ≤ a → (a + b) ∸ u + u ≡ a + b
  cut a b u p = ≤-∸-+-cancel (≤-trans p ≤SumLeft)
  row : ∀ a b → 0 < a → a < b + b → Sq a *A Sq b ≡ rep (ademRhs a b)
  row a b pos range = Q.eq/ _ _ (adem a b pos range)
  distL : ∀ {a b} (x : Op a) (y z : Op b) → x *A (y +A z) ≡ (x *A y) +A (x *A z)
  distL = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ x y z → Q.eq/ _ _ (Hopf.AdemPresentation.distL x y z))
  distR : ∀ {a b} (x y : Op a) (z : Op b) → (x +A y) *A z ≡ (x *A z) +A (y *A z)
  distR = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ x y z → Q.eq/ _ _ (Hopf.AdemPresentation.distR x y z))
  annihR : ∀ {a b} (x : Op a) → x *A zeroOp {b} ≡ zeroOp
  annihR {b = b} x = cong (x *A_) (sym (cancel (zeroOp {b}))) ∙ distL x zeroOp zeroOp ∙ cancel (x *A zeroOp {b})
  T = Σ ℕ Op
  pack : ∀ {n} → Op n → T
  pack {n} x = n , x
  unpack : ∀ n {x y : Op n} → pack x ≡ pack y → x ≡ y
  unpack n {x} {y} p = subst (λ q → PathP (λ i → Op (q i)) x y)
    (isSetℕ _ _ (cong fst p) refl) (λ i → p i .snd)
  graded-cast : ∀ {m n} (p : m ≡ n) (x : Raw m) → pack (rep x) ≡ pack (rep (subst Raw p x))
  graded-cast p x i = p i , rep (subst-filler Raw p x i)
  reassociate : ∀ {a b c} (x : Raw a) (y : Raw b) (z : Raw c)
    → pack (rep x *A (rep y *A rep z)) ≡ pack ((rep x *A rep y) *A rep z)
  reassociate {a} {b} {c} x y z = graded-cast (+-assoc a b c) (mul x (mul y z))
    ∙ cong pack (Q.eq/ _ _ (mAssoc x y z))

sq11 : Sq 1 *A Sq 1 ≡ zeroOp
sq11 = Q.eq/ _ _ (adem 1 1 ≤-refl ≤-refl) ∙ unit zeroOp

sq13 : Sq 1 *A Sq 3 ≡ zeroOp
sq13 = Q.eq/ _ _ (adem 1 3 ≤-refl (4 , refl)) ∙ unit zeroOp

sq17 : Sq 1 *A Sq 7 ≡ zeroOp
sq17 = Q.eq/ _ _ (adem 1 7 ≤-refl (12 , refl)) ∙ unit zeroOp

sq12 : Sq 1 *A Sq 2 ≡ Sq 3
sq12 = row 1 2 ≤-refl (2 , refl)
  ∙ runit _ ∙ fixed-cast (cut 1 2 0 (up≤ 1 ≤-refl)) (mul (sq 3) (sq 0))
  ∙ sym (fixed-cast (+-zero 3) (mul (sq 3) (sq 0))) ∙ Q.eq/ _ _ (unitR (sq 3))

sq14 : Sq 1 *A Sq 4 ≡ Sq 5
sq14 = row 1 4 ≤-refl (6 , refl)
  ∙ runit _ ∙ fixed-cast (cut 1 4 0 (up≤ 1 ≤-refl)) (mul (sq 5) (sq 0))
  ∙ sym (fixed-cast (+-zero 5) (mul (sq 5) (sq 0))) ∙ Q.eq/ _ _ (unitR (sq 5))

sq16 : Sq 1 *A Sq 6 ≡ Sq 7
sq16 = row 1 6 ≤-refl (10 , refl)
  ∙ runit _ ∙ fixed-cast (cut 1 6 0 (up≤ 1 ≤-refl)) (mul (sq 7) (sq 0))
  ∙ sym (fixed-cast (+-zero 7) (mul (sq 7) (sq 0))) ∙ Q.eq/ _ _ (unitR (sq 7))

sq22 : Sq 2 *A Sq 2 ≡ Sq 3 *A Sq 1
sq22 = row 2 2 (1 , refl) (1 , refl)
  ∙ runit _ ∙ unit _ ∙ fixed-cast (cut 2 2 1 (up≤ 1 ≤-refl)) (mul (sq 3) (sq 1))

sq23 : Sq 2 *A Sq 3 ≡ Sq 5 +A (Sq 4 *A Sq 1)
sq23 = row 2 3 (1 , refl) (3 , refl)
  ∙ runit _ ∙ cong₂ _+A_ (fixed-cast (cut 2 3 0 (up≤ 2 ≤-refl)) (mul (sq 5) (sq 0))
    ∙ sym (fixed-cast (+-zero 5) (mul (sq 5) (sq 0))) ∙ Q.eq/ _ _ (unitR (sq 5)))
    (fixed-cast (cut 2 3 1 (up≤ 1 ≤-refl)) (mul (sq 4) (sq 1)))

sq24 : Sq 2 *A Sq 4 ≡ Sq 6 +A (Sq 5 *A Sq 1)
sq24 = row 2 4 (1 , refl) (5 , refl)
  ∙ runit _ ∙ cong₂ _+A_ (fixed-cast (cut 2 4 0 (up≤ 2 ≤-refl)) (mul (sq 6) (sq 0))
    ∙ sym (fixed-cast (+-zero 6) (mul (sq 6) (sq 0))) ∙ Q.eq/ _ _ (unitR (sq 6)))
    (fixed-cast (cut 2 4 1 (up≤ 1 ≤-refl)) (mul (sq 5) (sq 1)))

sq25 : Sq 2 *A Sq 5 ≡ Sq 6 *A Sq 1
sq25 = row 2 5 (1 , refl) (7 , refl)
  ∙ runit _ ∙ unit _ ∙ fixed-cast (cut 2 5 1 (up≤ 1 ≤-refl)) (mul (sq 6) (sq 1))

sq43 : Sq 4 *A Sq 3 ≡ Sq 5 *A Sq 2
sq43 = row 4 3 (3 , refl) (1 , refl)
  ∙ runit _ ∙ runit _ ∙ cong (_+A rep (ademTerm 4 3 2 (up≤ 2 ≤-refl))) (unit zeroOp) ∙ unit _
  ∙ fixed-cast (cut 4 3 2 (up≤ 2 ≤-refl)) (mul (sq 5) (sq 2))

sq44 : Sq 4 *A Sq 4 ≡ (Sq 7 *A Sq 1) +A (Sq 6 *A Sq 2)
sq44 = row 4 4 (3 , refl) (3 , refl)
  ∙ runit _ ∙ runit _ ∙ cong (_+A rep (ademTerm 4 4 2 (up≤ 2 ≤-refl)))
    (unit (rep (ademTerm 4 4 1 (up≤ 3 ≤-refl))))
  ∙ cong₂ _+A_ (fixed-cast (cut 4 4 1 (up≤ 3 ≤-refl)) (mul (sq 7) (sq 1)))
    (fixed-cast (cut 4 4 2 (up≤ 2 ≤-refl)) (mul (sq 6) (sq 2)))

sq53 : Sq 5 *A Sq 3 ≡ zeroOp
sq53 = Q.eq/ _ _ (adem 5 3 (4 , refl) ≤-refl)
  ∙ runit _ ∙ runit _ ∙ runit _ ∙ runit _ ∙ unit zeroOp

sq64 : Sq 6 *A Sq 4 ≡ Sq 7 *A Sq 3
sq64 = row 6 4 (5 , refl) (1 , refl)
  ∙ runit _ ∙ runit _ ∙ runit _
  ∙ cong (_+A rep (ademTerm 6 4 3 (up≤ 3 ≤-refl))) (runit _ ∙ unit zeroOp) ∙ unit _
  ∙ fixed-cast (cut 6 4 3 (up≤ 3 ≤-refl)) (mul (sq 7) (sq 3))

-- The auxiliary class is built from this literal relation in degree 5.
psi-relation : ((Sq 4 *A Sq 1) +A (Sq 2 *A Sq 3)) +A (Sq 1 *A Sq 4) ≡ zeroOp
psi-relation = cong₂ _+A_ (cong ((Sq 4 *A Sq 1) +A_) sq23) sq14
  ∙ cong (_+A Sq 5) (cong ((Sq 4 *A Sq 1) +A_) (comm (Sq 5) (Sq 4 *A Sq 1))
    ∙ assoc (Sq 4 *A Sq 1) (Sq 4 *A Sq 1) (Sq 5)
    ∙ cong (_+A Sq 5) (cancel (Sq 4 *A Sq 1)) ∙ unit (Sq 5))
  ∙ cancel (Sq 5)

theta : Op 6
theta = Sq 4 *A Sq 2

-- The three rows of the manuscript's 3 by 3 matrix. Zero entries have
-- already been removed; every remaining equality is in the presented A.
matrix-row₀ : Sq 4 *A Sq 3 ≡ Sq 1 *A theta
matrix-row₀ = sq43 ∙ sym (unpack 7 (reassociate (sq 1) (sq 4) (sq 2))
  ∙ cong (_*A Sq 2) sq14)

matrix-row₁ : (Sq 7 *A Sq 1) +A (Sq 4 *A Sq 4) ≡ Sq 2 *A theta
matrix-row₁ = left ∙ sym right
  where
  a = Sq 7 *A Sq 1
  b = Sq 6 *A Sq 2
  left : a +A (Sq 4 *A Sq 4) ≡ b
  left = cong (a +A_) sq44 ∙ assoc a a b ∙ cong (_+A b) (cancel a) ∙ unit b
  right : Sq 2 *A theta ≡ b
  right = unpack 8 (reassociate (sq 2) (sq 4) (sq 2))
    ∙ cong (_*A Sq 2) sq24 ∙ distR (Sq 6) (Sq 5 *A Sq 1) (Sq 2)
    ∙ cong (b +A_) (sym (unpack 8 (reassociate (sq 5) (sq 1) (sq 2)))
      ∙ cong (Sq 5 *A_) sq12 ∙ sq53) ∙ runit b

matrix-row₂ : ((Sq 6 *A Sq 3) *A Sq 1) +A ((Sq 7 +A (Sq 6 *A Sq 1)) *A Sq 3)
  ≡ Sq 4 *A theta
matrix-row₂ = left ∙ sym right
  where
  a = Sq 7 *A Sq 3
  b = (Sq 6 *A Sq 3) *A Sq 1
  left : b +A ((Sq 7 +A (Sq 6 *A Sq 1)) *A Sq 3) ≡ a +A b
  left = cong (b +A_) (distR (Sq 7) (Sq 6 *A Sq 1) (Sq 3)
      ∙ cong (a +A_) (sym (unpack 10 (reassociate (sq 6) (sq 1) (sq 3)))
        ∙ cong (Sq 6 *A_) sq13 ∙ annihR (Sq 6)) ∙ runit a) ∙ comm b a
  right : Sq 4 *A theta ≡ a +A b
  right = unpack 10 (reassociate (sq 4) (sq 4) (sq 2))
    ∙ cong (_*A Sq 2) sq44 ∙ distR (Sq 7 *A Sq 1) (Sq 6 *A Sq 2) (Sq 2)
    ∙ cong₂ _+A_ (sym (unpack 10 (reassociate (sq 7) (sq 1) (sq 2))) ∙ cong (Sq 7 *A_) sq12)
      (sym (unpack 10 (reassociate (sq 6) (sq 2) (sq 2))) ∙ cong (Sq 6 *A_) sq22
        ∙ unpack 10 (reassociate (sq 6) (sq 3) (sq 1)))

-- Left multiplication by (Sq⁴,Sq² Sq¹,Sq¹) yields Sq⁶ times
-- (Sq⁴,Sq²,Sq¹). These identities compare the actual fiber restrictions.
matrix-column₀ : ((Sq 2 *A Sq 1) *A Sq 7) +A (Sq 1 *A (Sq 6 *A Sq 3))
  ≡ Sq 6 *A Sq 4
matrix-column₀ = cong₂ _+A_
    (sym (unpack 10 (reassociate (sq 2) (sq 1) (sq 7))) ∙ cong (Sq 2 *A_) sq17 ∙ annihR (Sq 2))
    (unpack 10 (reassociate (sq 1) (sq 6) (sq 3)) ∙ cong (_*A Sq 3) sq16)
  ∙ unit (Sq 7 *A Sq 3) ∙ sym sq64

matrix-column₁ : (Sq 4 *A Sq 4) +A (Sq 1 *A (Sq 7 +A (Sq 6 *A Sq 1)))
  ≡ Sq 6 *A Sq 2
matrix-column₁ = cong₂ _+A_ sq44
    (distL (Sq 1) (Sq 7) (Sq 6 *A Sq 1)
      ∙ cong₂ _+A_ sq17 (unpack 8 (reassociate (sq 1) (sq 6) (sq 1)) ∙ cong (_*A Sq 1) sq16)
      ∙ unit a)
  ∙ sym (assoc a b a) ∙ cong (a +A_) (comm b a)
  ∙ assoc a a b ∙ cong (_+A b) (cancel a) ∙ unit b
  where
  a = Sq 7 *A Sq 1
  b = Sq 6 *A Sq 2

matrix-column₂ : (Sq 2 *A Sq 1) *A Sq 4 ≡ Sq 6 *A Sq 1
matrix-column₂ = sym (unpack 7 (reassociate (sq 2) (sq 1) (sq 4)))
  ∙ cong (Sq 2 *A_) sq14 ∙ sq25

standard-relation : ((Sq 4 *A Sq 1) +A ((Sq 2 *A Sq 1) *A Sq 2)) +A (Sq 1 *A Sq 4) ≡ zeroOp
standard-relation = cong (λ x → ((Sq 4 *A Sq 1) +A x) +A (Sq 1 *A Sq 4))
  (sym (unpack 5 (reassociate (sq 2) (sq 1) (sq 2))) ∙ cong (Sq 2 *A_) sq12) ∙ psi-relation
