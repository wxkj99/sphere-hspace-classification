{-# OPTIONS --safe #-}
module Hopf.SquareTwoAdem where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-suc; +-comm)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.SquareOneDerivative using (tag; cast; untag)
open import Hopf.SquareOneAdem using (atom; atom-at; mark; sum; row; extended; prev)
import Hopf.SquareOneParity as C
import Hopf.SquareTwoCoefficient as B
open B using (ε; down; ε-cast)

private
  zeros : ∀ {m n} (p : m ≡ n) → tag (zeroOp {m}) ≡ tag (zeroOp {n})
  zeros p i = p i , zeroOp
  cross-zero : ∀ a (x : Op a) (y : Op 0) → B.cross a 0 x y ≡ zeroOp
  cross-zero zero x y = refl
  cross-zero (suc zero) x y = refl
  cross-zero (suc (suc a)) x y = refl
  pair-zero : ∀ N a (p : a + 0 ≡ N) → ε (subst Raw p (mul (sq a) (sq 0))) ≡ zeroOp
  pair-zero N a p = untag (ε-cast p (mul (sq a) (sq 0))
    ∙ cong tag (B.pair a 0 ∙ cross-zero a (Sq a) (Sq 0)) ∙ zeros (cong down p))
  pair-positive : ∀ N a u → 2 ≤ a → (p : a + suc u ≡ N)
    → tag (ε (subst Raw p (mul (sq a) (sq (suc u))))) ≡ tag (atom (down N) u)
  pair-positive N zero u big p = E.rec (¬-<-zero big)
  pair-positive N (suc zero) u big p = E.rec (¬-<-zero (pred-≤-pred big))
  pair-positive N (suc (suc a)) u big p = ε-cast p (mul (sq (suc (suc a))) (sq (suc u)))
    ∙ cong tag (B.pair (suc (suc a)) (suc u)) ∙ cast (B.cross-grade a u) (Sq a *A Sq u)
    ∙ sym (atom-at (down N) u a (B.cross-grade a u ∙ cong down p))

  head : ∀ a b p → ε (ademTerm a b 0 p) ≡ zeroOp
  head a b p with ≤Dec 0 a | choose₂ (b ∸ 1) a
  ... | no _ | _ = refl
  ... | yes _ | false = refl
  ... | yes _ | true = pair-zero (a + b) (a + b) (≤-∸-+-cancel (≤-trans p ≤SumLeft))

  term : ∀ a b → 2 ≤ b → ∀ u p
    → ε (ademTerm a b u p) ≡ mark (C.c a b u) (prev (down (a + b)) u)
  term a b big zero p with ≤Dec 0 a | choose₂ (b ∸ 1) a
  ... | no bad | _ = E.rec (bad zero-≤)
  ... | yes _ | false = refl
  ... | yes _ | true = pair-zero (a + b) (a + b) (≤-∸-+-cancel (≤-trans p ≤SumLeft))
  term a b big (suc u) p with ≤Dec (suc u + suc u) a | choose₂ (b ∸ suc (suc u)) (a ∸ (suc u + suc u))
  ... | no _ | _ = refl
  ... | yes _ | false = refl
  ... | yes h | true = untag (pair-positive (a + b) d u large grade)
    where
    d = (a + b) ∸ suc u
    grade = ≤-∸-+-cancel (≤-trans p ≤SumLeft)
    align : d ≡ b + (a ∸ suc u)
    align = cong (_∸ suc u) (+-comm a b) ∙ sym (≤-+∸ {k = b} p)
    large : 2 ≤ d
    large = subst (2 ≤_) (sym align) (≤-trans big ≤SumLeft)

  fold : ∀ a b → 2 ≤ b → ε (ademRhs a b)
    ≡ sum a (λ u → mark (C.c a b u) (prev (down (a + b)) u))
  fold a b big = go a (ademTerm a b) (term a b big)
    where
    f = λ u → mark (C.c a b u) (prev (down (a + b)) u)
    go : ∀ k (g : (u : ℕ) → u ≤ k → Raw (a + b))
      → (∀ u p → ε (g u p) ≡ f u) → ε (fold≤ k add g) ≡ sum k f
    go zero g p = p 0 ≤-refl
    go (suc k) g p = cong₂ _+A_ (go k (λ u h → g u (≤-suc h)) (λ u h → p u (≤-suc h))) (p (suc k) ≤-refl)

  coefficient-in : ∀ a b u → u + u ≤ a → C.c a b u ≡ choose₂ (b ∸ suc u) (a ∸ (u + u))
  coefficient-in a b u h with ≤Dec (u + u) a
  ... | yes _ = refl
  ... | no bad = E.rec (bad h)
  shift : ∀ a b u → C.c (suc (suc a)) (suc b) (suc u) ≡ C.c a b u
  shift a b u with splitℕ-≤ (u + u) a
  ... | inl h = coefficient-in (suc (suc a)) (suc b) (suc u)
      (subst (_≤ suc (suc a)) (sym (cong suc (+-suc u u))) (suc-≤-suc (suc-≤-suc h)))
    ∙ cong (choose₂ (b ∸ suc u)) (cong (suc (suc a) ∸_) (cong suc (+-suc u u)))
    ∙ sym (coefficient-in a b u h)
  ... | inr small = C.off (suc (suc a)) (suc b) (suc u)
      (subst (suc (suc a) <_) (sym (cong suc (+-suc u u))) (suc-≤-suc (suc-≤-suc small)))
    ∙ sym (C.off a b u small)

  module S (n : ℕ) where
    front : ∀ k (f : ℕ → Op n) → sum (suc k) f ≡ f 0 +A sum k (λ u → f (suc u))
    front zero f = refl
    front (suc k) f = cong (_+A f (suc (suc k))) (front k f)
      ∙ sym (Space.assoc (opSpace n) (f 0) (sum k (λ u → f (suc u))) (f (suc (suc k))))
    same : ∀ k (f g : ℕ → Op n) → (∀ u → u ≤ k → f u ≡ g u) → sum k f ≡ sum k g
    same zero f g p = p 0 ≤-refl
    same (suc k) f g p = cong₂ _+A_ (same k f g (λ u h → p u (≤-suc h))) (p (suc k) ≤-refl)
    mark-zero : ∀ b → mark b (zeroOp {n}) ≡ zeroOp
    mark-zero false = refl
    mark-zero true = refl

  shifted-row : ∀ a b → 2 ≤ suc b → tag (ε (ademRhs (suc (suc a)) (suc b))) ≡ tag (row a b)
  shifted-row a b big = cong tag (fold (suc (suc a)) (suc b) big
    ∙ S.front N (suc a) g ∙ cong (_+A sum (suc a) (λ u → g (suc u))) (S.mark-zero N (C.c (suc (suc a)) (suc b) 0))
    ∙ Space.unit (opSpace N) (sum (suc a) (λ u → g (suc u)))
    ∙ S.same N (suc a) (λ u → g (suc u)) f (λ u h → cong (λ bit → mark bit (atom N u)) (shift a b u))
    ∙ cong (sum a f +A_) (cong (λ bit → mark bit (atom N (suc a)))
      (C.off a b (suc a) (<≤-trans ≤-refl ≤SumLeft))) ∙ Space.runit (opSpace N) (sum a f))
    ∙ sym (cong tag move) ∙ cast (B.cross-grade a b) (row a b)
    where
    N = down (suc (suc a) + suc b)
    g : ℕ → Op N
    g u = mark (C.c (suc (suc a)) (suc b) u) (prev N u)
    f : ℕ → Op N
    f u = mark (C.c a b u) (atom N u)
    move : subst Op (B.cross-grade a b) (row a b) ≡ sum a f
    move = fromPathP (λ i → sum a (λ u → mark (C.c a b u) (atom (B.cross-grade a b i) u)))

ademE : B.Adem
ademE zero b positive range = E.rec (¬-<-zero positive)
ademE (suc zero) b positive range = B.pair 1 b ∙ sym
  (cong (_+A zeroOp) (head 1 b (≤-suc ≤-refl)) ∙ Space.unit (opSpace (down (1 + b))) zeroOp)
ademE (suc (suc a)) zero positive range = E.rec (¬-<-zero range)
ademE (suc (suc a)) (suc zero) positive range = E.rec (¬-<-zero (pred-≤-pred (pred-≤-pred range)))
ademE (suc (suc a)) (suc (suc b)) positive range = untag
  (cong tag (B.pair (suc (suc a)) (suc (suc b))) ∙ cast (B.cross-grade a (suc b)) (Sq a *A Sq (suc b))
    ∙ cong tag (extended a (suc b) small) ∙ sym (shifted-row a (suc b) (suc-≤-suc (suc-≤-suc zero-≤))))
  where
  small : a ≤ suc b + suc b
  small = <-weaken (pred-≤-pred (pred-≤-pred
    (subst (suc (suc (suc a)) ≤_) (cong suc (+-suc (suc b) (suc b))) range)))
