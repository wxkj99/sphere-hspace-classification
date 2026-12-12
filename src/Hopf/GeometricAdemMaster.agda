{-# OPTIONS --safe --lossy-unification #-}
module Hopf.GeometricAdemMaster where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import LW.CohBase using (H; T; pullH)
open import LW.AdemAlgebra
open import LW.AdemMaster using (T-iterate)
open import Hopf.GeometricAdemPolynomial using (unit)
open import Hopf.GeometricAdemScalar using (probe)
open import Hopf.GeometricAdem
open import Hopf.GeometricAdemDiagonal
open import Hopf.GeometricAdemExtension
open import Hopf.GeometricAdemExpansion
open import Hopf.GeometricAdemCartan
open import Hopf.GeometricAdemSwap
import Hopf.AdemPresentation as A
import Hopf.RawCompatibility as RC

-- The source degree m, composite degree d and test index k are
-- independent. The two orientations use the same master theorem on
-- RP × RP × X. Cartan expands each residual RP factor as uv + v².
-- After dropping u+v the only surviving summands have i+j=d.
module Actual {X : Type} (m d : ℕ) (x : H m X) (k : ℕ) where
  D = m + d
  open Degree m d x hiding (V)
  open Sum {X} D
  open Iterated X D
  open Tests X D
  open Test
  module P = Pair X D (test m k)
  Y = T (m +' m) (T m x)
  N = (m +' m) +' (m +' m)

  align : ∀ i j → j + i ≡ d → (m + i) + j ≡ D
  align i j t = sym (+-assoc m i j) ∙ cong (m +_) (+-comm i j ∙ t)

  composition : ∀ i j (t : j + i ≡ d) →
    q i ≡ subst (λ n → H n X) (align i j t) (square (m + i) j (square m i x))
  composition i j t with ≤Dec i d
  ... | no ne = Empty.rec (ne (j , t))
  ... | yes h = cong (λ p → RC.eval m (subst A.Raw (≤-∸-+-cancel p)
      (A.mul (A.sq (d ∸ i)) (A.sq i))) x) (isProp≤ h (j , t))
      ∙ relate (d ∸ i) (≤-∸-+-cancel (j , t))
      ∙ cong (λ p → subst (λ n → H n X) (align i (p .fst) (p .snd))
          (square (m + i) (p .fst) (square m i x))) (isProp≤ (d ∸ i , ≤-∸-+-cancel (j , t)) (j , t))
    where
    relate : ∀ j (e : j + i ≡ d) → RC.eval m (subst A.Raw e (A.mul (A.sq j) (A.sq i))) x
      ≡ subst (λ n → H n X) (align i j e) (square (m + i) j (square m i x))
    relate j e = J (λ n p → RC.eval m (subst A.Raw p (A.mul (A.sq j) (A.sq i))) x ≡
      subst (λ l → H l X) (sym (+-assoc m i j) ∙ cong (m +_) (+-comm i j ∙ p)) (square (m + i) j (square m i x)))
      (cong (λ w → RC.eval m w x) (substRefl {B = A.Raw} (A.mul (A.sq j) (A.sq i)))
       ∙ cong (λ p → subst (λ l → H l X) p (square (m + i) j (square m i x)))
         (isSetℕ _ _ (sym (+-assoc m i j) ∙ cong (m +_) (+-comm i j))
                     (sym (+-assoc m i j) ∙ cong (m +_) (+-comm i j ∙ refl)))) e

  too-late : ∀ i → d < i → q i ≡ z
  too-late i h with ≤Dec i d
  ... | no _ = refl
  ... | yes p = Empty.rec (<-asym h p)

  scale0 : ∀ b → scale b z ≡ z
  scale0 false = refl
  scale0 true = refl

  module Orientation (F : Test Z)
      (up : ∀ n i a → run F (suc n) i (raise n u a) ≡ run F n (U i) a)
      (vp : ∀ n i a → run F (suc n) i (raise n v a) ≡ run F n (V i) a)
      (o : Index → Index)
      (base : ∀ n i a → run F n i (pullH n P.π a) ≡ P.B.at n (o i) a)
      (w : ℕ → Bool)
      (weight : ∀ i j p r → p + i ≡ m → r + j ≡ m + i → j + i ≡ d →
        probe (test m k) (o (r + d , p + d) .fst) (o (r + d , p + d) .snd) ≡ w i) where
    open Apply F up vp
    term : ℕ → H D X
    term i = scale (w i) (q i)

    van : ∀ i → q i ≡ z → term i ≡ z
    van i e = cong (scale (w i)) e ∙ scale0 (w i)

    unstable : ∀ i → m < i → term i ≡ z
    unstable i high with splitℕ-≤ i d
    ... | inr high₁ = van i (too-late i high₁)
    ... | inl (j , e) = van i (composition i j e ∙ cong (subst (λ n → H n X) (align i j e))
      (cong (square (m + i) j) (outside m i (<-asym high) x) ∙ square-zero (m + i) j) ∙ zero-cast (align i j e))

    absent : ∀ i → (∀ j → j ≤ m + i → ¬ (j + i ≡ d)) → term i ≡ z
    absent i h with splitℕ-≤ i d
    ... | inr high₁ = van i (too-late i high₁)
    ... | inl (j , e) = van i (composition i j e ∙ cong (subst (λ n → H n X) (align i j e))
      (outside (m + i) j (λ le → h j le e) (square m i x)) ∙ zero-cast (align i j e))

    extract : ∀ i p → p + i ≡ m → ∀ j r → r + j ≡ m + i →
      second d p ((m + i) + j) r (pullH _ snd (square (m + i) j (square m i x))) ≡ marker i d (term i) j
    extract i p a j r b = cong (run F _ ix) (pull-compose _ snd drop y) ∙ base _ ix y ∙ read
      where
      n : ℕ
      n = (m + i) + j
      y : H n X
      y = square (m + i) j (square m i x)
      ix : Index
      ix = r + d , p + d
      read : P.B.at n (o ix) y ≡ marker i d (term i) j
      read with discreteℕ (j + i) d
      ... | no ne = P.B.miss n (λ h → ne (inj-m+ {m = m} (cong (m +_) (+-comm j i) ∙ +-assoc m i j ∙ h))) (o ix) y
      ... | yes e = P.B.hit n (align i j e) (o ix .fst) (o ix .snd) y
        ∙ cong₂ scale (weight i j p r a b e) (sym (composition i j e))

    row : run F N (d , d) Y ≡ sum d term
    row = First.integrate m d x term column
      ∙ change m d term unstable (λ i h → van i (too-late i h))
      where
      column : ∀ i p → p + i ≡ m → first d (m + i) p (pullH _ snd (square m i x)) ≡ term i
      column i p e = cong (run F _ (d , p + d)) (natural (m + i) snd (square m i x))
        ∙ Second.integrate (m + i) d p (square m i x) (marker i d (term i)) (extract i p e)
        ∙ pick i d (term i) (m + i) (absent i)

  module L = Orientation P.left P.left-u P.left-v (λ t → t) P.left-base
    (λ i → probe (unit k) (i + i) (d ∸ i))
    (λ i j p r a b c → cong₂ (probe (test m k)) (offsets m d i j p r a b c .fst) (offsets m d i j p r a b c .snd)
      ∙ strip m k (i + i) j ∙ cong (probe (unit k) (i + i)) (sym (inj-+m {m = i} (≤-∸-+-cancel (j , c) ∙ sym c))))
  module R = Orientation P.right P.right-u P.right-v P.swap P.right-base
    (λ i → probe (unit k) (d ∸ i) (i + i))
    (λ i j p r a b c → cong₂ (probe (test m k)) (offsets m d i j p r a b c .snd) (offsets m d i j p r a b c .fst)
      ∙ strip m k j (i + i) ∙ cong (λ l → probe (unit k) l (i + i)) (sym (inj-+m {m = i} (≤-∸-+-cancel (j , c) ∙ sym c))))

  equalRows : Comparison.L.row (unit k) ≡ Comparison.R.row (unit k)
  equalRows = sym L.row ∙ cong (run P.left N (d , d)) (T-iterate m x) ∙ R.row

master : MasterCoefficients
master m d x k = Actual.equalRows m d x k
