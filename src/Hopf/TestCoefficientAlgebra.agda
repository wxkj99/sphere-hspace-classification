module Hopf.TestCoefficientAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-assoc)
open import Cubical.Data.Nat.Order hiding (lt; eq)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.AdemRows using (doubleH)
import Hopf.Algebra as A
import Hopf.LowIdeal as I
import Hopf.PrimaryFiber as S
import Hopf.ActionLaws as W
open import Hopf.Dimensions using (pow2)

-- The bound is on the rightmost positive square, not a cohomology gap:
-- the intervening even cohomology groups of K(ℤ,2) need not vanish.
module Detect {X : Type} (m h : ℕ) (x : S.H m X)
  (small : (l : ℕ) → pow2 l < h → S.act m (pow2 l) (A.Sq (pow2 l)) x ≡ W.zeroH (m + pow2 l)) where
  private
    val : ∀ {r} → A.Op r → S.H (m + r) X
    val {r} a = S.act m r a x
    shift : ∀ i j → (m + j) + i ≡ m + (i + j)
    shift i j = sym (+-assoc m j i) ∙ cong (m +_) (+-comm j i)
    left-zero : ∀ {i j} (a : A.Op i) (b : A.Op j) → val b ≡ W.zeroH (m + j)
      → val (a A.*A b) ≡ W.zeroH (m + (i + j))
    left-zero {i} {j} a b killed = W.act-mul m i j a b x
      ∙ cong (subst (λ n → S.H n X) (shift i j))
        (cong (S.act (m + j) i a) killed ∙ W.act-zero {X} (m + j) i a)
      ∙ W.zero-cast {X} (shift i j)
    killed-term : ∀ {r} (t : I.Terms (λ l → pow2 l < h) r) → val (I.eval t) ≡ W.zeroH (m + r)
    killed-term I.nil = refl
    killed-term (I.dyadic l lt) = small l lt
    killed-term {r} (I.plus a b) = W.act-add m r (I.eval a) (I.eval b) x
      ∙ cong₂ (W.plusH (m + r)) (killed-term a) (killed-term b) ∙ W.zero-plus (m + r)
    killed-term (I.left a b) = left-zero a (I.eval b) (killed-term b)
    killed-op : ∀ r → 0 < r → r < h → (a : A.Op r) → val a ≡ W.zeroH (m + r)
    killed-op r pos lt a = PT.rec (ST.squash₂ _ _) (λ { (t , eq) → cong val (sym eq) ∙ killed-term t })
      (I.Generate.generate (λ l → pow2 l < h) r pos (λ l le → ≤<-trans le lt) a)
    cast-zero : ∀ {r n} (p : r ≡ n) (a : A.Op r) → val a ≡ W.zeroH (m + r)
      → val (subst A.Op p a) ≡ W.zeroH (m + n)
    cast-zero {r} p a van = J (λ n q → val (subst A.Op q a) ≡ W.zeroH (m + n))
      (cong val (substRefl {B = A.Op} a) ∙ van) p

  products-zero : (ts : A.Products h) → val (A.value ts) ≡ W.zeroH (m + h)
  products-zero A.empty = refl
  products-zero (A.product {i} {j} p a b ts) = W.act-add m h (subst A.Op p (a A.*A b)) (A.value ts) x
    ∙ cong₂ (W.plusH (m + h)) (cast-zero p (a A.*A b) (left-zero a b
        (killed-op (suc j) zero-<suc (subst (suc j <_) p (suc-≤-suc (≤SumRight {n = suc j} {k = i}))) b)))
        (products-zero ts) ∙ W.zero-plus (m + h)

  mod-square : (a : A.Op h) → A.ModSquare a (A.Sq h) → val a ≡ val (A.Sq h)
  mod-square a = PT.rec (ST.squash₂ _ _) λ { (ts , eq) → cancel
    (sym (W.act-add m h a (A.Sq h) x) ∙ cong val eq ∙ products-zero ts) }
    where
    n = m + h
    plus = W.plusH {X} n
    cancel : plus (val a) (val (A.Sq h)) ≡ W.zeroH n → val a ≡ val (A.Sq h)
    cancel e = sym (H.rUnitₕ n {G = ℤ/2} _)
      ∙ cong (plus (val a)) (sym (doubleH n (val (A.Sq h))))
      ∙ H.assocₕ n {G = ℤ/2} (val a) (val (A.Sq h)) (val (A.Sq h))
      ∙ cong (λ v → plus v (val (A.Sq h))) e ∙ H.lUnitₕ n {G = ℤ/2} _

-- B's actual coefficient, after the canonical degree conversion.
corner-square : ∀ {X} k (high : 3 ≤ k) m (x : S.H m X)
  → (small : (l : ℕ) → pow2 l < pow2 k → S.act m (pow2 l) (A.Sq (pow2 l)) x ≡ W.zeroH (m + pow2 l))
  → S.act m (pow2 k) (subst A.Op (A.distinguishedDegree k high) (A.coefficients k high (A.distinguished k high))) x
  ≡ S.act m (pow2 k) (A.Sq (pow2 k)) x
corner-square k high m x small = Detect.mod-square m (pow2 k) x small
  (subst A.Op (A.distinguishedDegree k high) (A.coefficients k high (A.distinguished k high)))
  (A.indecomposable (A.theoremB A.normalizedCycles k high))
