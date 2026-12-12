{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimaryRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2)
open import Hopf.AdemPresentation using (Op; Sq; _*A_; _+A_; zeroOp; fold≤)
open import Hopf.CycleModule using (L; boundary; boundaryCell; boundaryTerm)
open import Hopf.BarSplitting using (boundary-onto)
open import Hopf.ActionLaws using (plusH; zeroH; zero-plus; zero-cast; act-add; act-mul)
open import Hopf.SquareStability using (sqClass)
import Hopf.PrimaryFiber as S
open import Hopf.CriticalPrimaryLinear using (cast-zero; sum-zero)

private
  align : ∀ m a b → (m + b) + a ≡ m + (a + b)
  align m a b = sym (+-assoc m b a) ∙ cong (m +_) (+-comm b a)

module At {X : Type} (m j q : ℕ) (x : S.H m X) where
  Rows : Type
  Rows = (l : ℕ) → l ≤ j → (d : ℕ) → d + pow2 l ≡ q → (a : Op d)
    → S.act (m + pow2 l) d a (sqClass m (pow2 l) x) ≡ zeroH ((m + pow2 l) + d)

  private
    boundary-zero : Rows → (v : L j q) → S.act m q (boundary {j = j} {q = q} v) x ≡ zeroH (m + q)
    boundary-zero rows v = sum-zero m q x j (boundaryCell {j = j} {q = q} v)
      (λ l le → cell l le (≤Dec (pow2 l) q))
      where
      cell : (l : ℕ) (le : l ≤ j) (D : Dec (pow2 l ≤ q))
        → S.act m q (boundaryTerm {j = j} {q = q} v l le D) x ≡ zeroH (m + q)
      cell l le (no _) = refl
      cell l le (yes (d , p)) = cast-zero m p (v l le d p *A Sq (pow2 l)) x
        (act-mul m d (pow2 l) (v l le d p) (Sq (pow2 l)) x
          ∙ cong (subst (λ n → S.H n X) (align m d (pow2 l))) (rows l le d p (v l le d p))
          ∙ zero-cast (align m d (pow2 l)))

  -- Augmentation-ideal generation gives the finite rightmost dyadic
  -- expansion. No basis of A and no choice of expansion are required.
  kill : 0 < q → q < pow2 (suc j) → Rows → (a : Op q) → S.act m q a x ≡ zeroH (m + q)
  kill positive small rows a = PT.rec (ST.squash₂ _ _)
    (λ { (v , represents) → cong (λ a → S.act m q a x) (sym represents) ∙ boundary-zero rows v })
    (boundary-onto j q positive small a)
