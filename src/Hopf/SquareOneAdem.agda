{-# OPTIONS --safe #-}
module Hopf.SquareOneAdem where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-zero; +-suc; +-comm; +-assoc; isSetℕ; discreteℕ)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.SquareOneDerivative using (δ; tag; untag; cast; sum-path; δ-cast; positive; plus; plus-tag)
import Hopf.SquareOneParity as C

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]

atom : ∀ n u → Op n
atom n u with ≤Dec u n
... | no _ = zeroOp
... | yes (d , p) = subst Op p (Sq d *A Sq u)

atom-at : ∀ n u d (p : d + u ≡ n) → tag (atom n u) ≡ tag (Sq d *A Sq u)
atom-at n u d p with ≤Dec u n
... | no bad = E.rec (bad (d , p))
... | yes b = cong (λ s → tag (subst Op (s .snd) (Sq (s .fst) *A Sq u))) (isProp≤ b (d , p)) ∙ cast p (Sq d *A Sq u)

prev : (n u : ℕ) → Op n
prev n zero = zeroOp
prev n (suc u) = atom n u

mark : ∀ {n} → Bool → Op n → Op n
mark false _ = zeroOp
mark true x = x

sum : ∀ {n} → ℕ → (ℕ → Op n) → Op n
sum a f = fold≤ a _+A_ (λ u _ → f u)

private module F₂ (n : ℕ) where
  open Space (opSpace n)
  shuffle : ∀ a b c d → (a +A b) +A (c +A d) ≡ (a +A c) +A (b +A d)
  shuffle a b c d = sym (assoc a b (c +A d)) ∙ cong (a +A_) (exchange b c d) ∙ assoc a c (b +A d)
  m+ : ∀ b (x y : Op n) → mark b (x +A y) ≡ mark b x +A mark b y
  m+ false x y = sym (unit zeroOp)
  m+ true x y = refl
  mark-xor : ∀ b c (x : Op n) → mark b x +A mark c x ≡ mark (b ⊕ c) x
  mark-xor false c x = unit (mark c x)
  mark-xor true false x = runit x
  mark-xor true true x = double x
  sum+ : ∀ k (f g : ℕ → Op n) → sum k (λ u → f u +A g u) ≡ sum k f +A sum k g
  sum+ zero f g = refl
  sum+ (suc k) f g = cong (_+A (f (suc k) +A g (suc k))) (sum+ k f g)
    ∙ shuffle (sum k f) (sum k g) (f (suc k)) (g (suc k))
  sum-cong : ∀ k (f g : ℕ → Op n) → (∀ u → u ≤ k → f u ≡ g u) → sum k f ≡ sum k g
  sum-cong zero f g p = p zero ≤-refl
  sum-cong (suc k) f g p = cong₂ _+A_ (sum-cong k f g (λ u h → p u (≤-suc h))) (p (suc k) ≤-refl)
  sum0 : ∀ k (f : ℕ → Op n) → (∀ u → u ≤ k → f u ≡ zeroOp) → sum k f ≡ zeroOp
  sum0 zero f p = p zero ≤-refl
  sum0 (suc k) f p = cong₂ _+A_ (sum0 k f (λ u h → p u (≤-suc h))) (p (suc k) ≤-refl) ∙ unit zeroOp
  front : ∀ k (f : ℕ → Op n) → sum (suc k) f ≡ f 0 +A sum k (λ u → f (suc u))
  front zero f = refl
  front (suc k) f = cong (_+A f (suc (suc k))) (front k f) ∙ sym (assoc (f 0) (sum k (λ u → f (suc u))) (f (suc (suc k))))
  sum-cast : ∀ {m} (e : m ≡ n) k (f : ℕ → Op m) → subst Op e (sum k f) ≡ sum k (λ u → subst Op e (f u))
  sum-cast e k f = fromPathP (λ i → sum k (λ u → subst-filler Op e (f u) i))

row : ∀ a b → Op (a + b)
row a b = sum a (λ u → mark (C.c a b u) (atom (a + b) u))

private
  term : ∀ a b u p → rep (ademTerm a b u p) ≡ mark (C.c a b u) (atom (a + b) u)
  term a b u p with ≤Dec (u + u) a | choose₂ (b ∸ suc u) (a ∸ (u + u))
  ... | no _ | _ = refl
  ... | yes _ | false = refl
  ... | yes h | true = untag (cong tag (sym (substCommSlice Raw Op (λ _ → rep) g (mul (sq d) (sq u))))
      ∙ cast g (Sq d *A Sq u) ∙ sym (atom-at (a + b) u d g))
    where
    d = (a + b) ∸ u
    g = ≤-∸-+-cancel (≤-trans p ≤SumLeft)

row-raw : ∀ a b → rep (ademRhs a b) ≡ row a b
row-raw a b = fold a (ademTerm a b) (λ u p → term a b u p)
  where
  fold : ∀ k (f : (u : ℕ) → u ≤ k → Raw (a + b))
    → (∀ u p → rep (f u p) ≡ mark (C.c a b u) (atom (a + b) u))
    → rep (fold≤ k add f) ≡ sum k (λ u → mark (C.c a b u) (atom (a + b) u))
  fold zero f e = e 0 ≤-refl
  fold (suc k) f e = cong₂ _+A_ (fold k (λ u p → f u (≤-suc p)) (λ u p → e u (≤-suc p))) (e (suc k) ≤-refl)

private
  pair : ∀ n r u → 0 < r → (p : r + u ≡ suc n)
       → tag (δ (subst Raw p (mul (sq r) (sq u)))) ≡ tag (atom n u +A prev n u)
  pair n zero u pos p = E.rec (¬-<-zero pos)
  pair n (suc r) zero pos p = δ-cast p (mul (sq (suc r)) (sq 0))
    ∙ sym (atom-at n 0 r (cong predℕ p)) ∙ cong tag (sym (Space.runit (opSpace n) (atom n 0)))
  pair n (suc r) (suc u) pos p = δ-cast p (mul (sq (suc r)) (sq (suc u)))
    ∙ positive r u (Sq (suc r)) (Sq r) (Sq (suc u)) (Sq u)
    ∙ cong₂ plus (sym (atom-at n (suc u) r (cong predℕ p))) (sym (atom-at n u (suc r) (sym (+-suc r u) ∙ cong predℕ p)))
    ∙ plus-tag (atom n (suc u)) (atom n u)

  derivative-term : ∀ a b → 0 < b → ∀ u p
    → δ (ademTerm (suc a) b u p) ≡ mark (C.c (suc a) b u) (atom (a + b) u +A prev (a + b) u)
  derivative-term a b pos u p with ≤Dec (u + u) (suc a) | choose₂ (b ∸ suc u) (suc a ∸ (u + u))
  ... | no _ | _ = refl
  ... | yes _ | false = refl
  ... | yes h | true = untag (pair (a + b) d u positiveD grade)
    where
    d = (suc a + b) ∸ u
    grade = ≤-∸-+-cancel (≤-trans p ≤SumLeft)
    positiveD : 0 < d
    positiveD = <→0<∸ (suc a + b) u (≤<-trans p
      (subst (_< suc a + b) (+-zero (suc a)) (<-+ˡ {k = suc a} pos)))

  derivative-fold : ∀ a b → 0 < b → δ (ademRhs (suc a) b)
    ≡ sum (suc a) (λ u → mark (C.c (suc a) b u) (atom (a + b) u +A prev (a + b) u))
  derivative-fold a b pos = fold (suc a) (ademTerm (suc a) b) (derivative-term a b pos)
    where
    f = λ u → mark (C.c (suc a) b u) (atom (a + b) u +A prev (a + b) u)
    fold : ∀ k (g : (u : ℕ) → u ≤ k → Raw (suc a + b))
      → (∀ u p → δ (g u p) ≡ f u) → δ (fold≤ k add g) ≡ sum k f
    fold zero g e = e 0 ≤-refl
    fold (suc k) g e = cong₂ _+A_ (fold k (λ u p → g u (≤-suc p)) (λ u p → e u (≤-suc p))) (e (suc k) ≤-refl)

-- The second summand is shifted once, since differentiating the right
-- square reduces its index. At the two endpoints it is zero.
derivative-row : ∀ a b → 0 < b → δ (ademRhs (suc a) b)
  ≡ sum (suc a) (λ u → mark (C.c (suc a) b u ⊕ C.c (suc a) b (suc u)) (atom (a + b) u))
derivative-row a b pos = derivative-fold a b pos
  ∙ F.sum-cong (suc a) (λ u → mark (C.c (suc a) b u) (atom (a + b) u +A prev (a + b) u)) (λ u → f u +A g u) (λ u _ → F.m+ (C.c (suc a) b u) (atom (a + b) u) (prev (a + b) u))
  ∙ F.sum+ (suc a) f g ∙ cong (sum (suc a) f +A_) shift
  ∙ sym (F.sum+ (suc a) f s)
  ∙ F.sum-cong (suc a) (λ u → f u +A s u) (λ u → mark (C.c (suc a) b u ⊕ C.c (suc a) b (suc u)) (atom (a + b) u)) (λ u _ → F.mark-xor (C.c (suc a) b u) (C.c (suc a) b (suc u)) (atom (a + b) u))
  where
  module F = F₂ (a + b)
  f g s : ℕ → Op (a + b)
  f = λ u → mark (C.c (suc a) b u) (atom (a + b) u)
  g = λ u → mark (C.c (suc a) b u) (prev (a + b) u)
  s = λ u → mark (C.c (suc a) b (suc u)) (atom (a + b) u)
  g0 : g 0 ≡ zeroOp
  g0 = mzero (C.c (suc a) b 0)
    where
    mzero : ∀ z → mark {a + b} z zeroOp ≡ zeroOp
    mzero false = refl
    mzero true = refl
  last : s (suc a) ≡ zeroOp
  last = cong (λ c → mark c (atom (a + b) (suc a))) (C.off (suc a) b (suc (suc a)) (<≤-trans ≤-refl ≤SumLeft))
  shift : sum (suc a) g ≡ sum (suc a) s
  shift = F.front a g ∙ cong (_+A sum a s) g0 ∙ Space.unit (opSpace (a + b)) (sum a s)
    ∙ sym (Space.runit (opSpace (a + b)) (sum a s)) ∙ cong (sum a s +A_) (sym last)

private
  sum-hit : ∀ {n} k t (f : ℕ → Op n) y → t ≤ k → f t ≡ y
    → (∀ u → u ≤ k → ¬ (t ≡ u) → f u ≡ zeroOp) → sum k f ≡ y
  sum-hit {n} zero t f y le on off = cong f (sym (≤0→≡0 le)) ∙ on
  sum-hit {n} (suc k) t f y le on off with discreteℕ t (suc k)
  ... | yes e = cong₂ _+A_ (F₂.sum0 n k f
      (λ u h → off u (≤-suc h) (λ p → <-irrefl (subst (_≤ k) (sym p ∙ e) h)))) (cong f (sym e) ∙ on)
    ∙ Space.unit (opSpace n) y
  ... | no neq = cong₂ _+A_ (sum-hit k t f y (≤-suc-≢ le neq) on (λ u h → off u (≤-suc h)))
      (off (suc k) ≤-refl neq) ∙ Space.runit (opSpace n) y

  row-single : ∀ a b t → t ≤ a → C.c a b t ≡ true → (∀ u → ¬ (t ≡ u) → C.c a b u ≡ false)
      → row a b ≡ atom (a + b) t
  row-single a b t le on off = sum-hit a t (λ u → mark (C.c a b u) (atom (a + b) u)) (atom (a + b) t) le
    (cong (λ bit → mark bit (atom (a + b) t)) on)
    (λ u _ neq → cong (λ bit → mark bit (atom (a + b) u)) (off u neq))

  even-row : ∀ b → Sq (b + b) *A Sq b ≡ row (b + b) b
  even-row b = untag (sym (atom-at ((b + b) + b) b (b + b) refl) ∙ cong tag
    (sym (row-single (b + b) b b ≤SumLeft (C.even-edge-hit b) (C.even-edge-miss b))))

extended : ∀ a b → a ≤ b + b → Sq a *A Sq b ≡ row a b
extended zero b h = Q.eq/ _ _ (unitL (sq b)) ∙ sym (Q.eq/ _ _ (unitR (sq b))) ∙ row-raw 0 b
extended (suc a) b h with ≤-split h
... | inl below = Q.eq/ _ _ (adem (suc a) b zero-<suc below) ∙ row-raw (suc a) b
... | inr eq = subst (λ a → Sq a *A Sq b ≡ row a b) (sym eq) (even-row b)

private
  ordinary : ∀ a b → suc (suc a) < suc b + suc b
      → δ (ademRhs (suc a) (suc b)) ≡ δ (mul (sq (suc a)) (sq (suc b)))
  ordinary a b h = derivative-row a (suc b) zero-<suc
    ∙ F.sum-cong (suc a) _ _ (λ u _ → cong (λ c → mark c (atom N u)) (C.identity (suc a) (suc b) u zero-<suc h)
       ∙ sym (F.mark-xor (C.c a (suc b) u) (C.c (suc a) b u) (atom N u)))
    ∙ F.sum+ (suc a) f g
    ∙ cong₂ _+A_ left (sym right)
    ∙ sym (cong₂ _+A_ (extended a (suc b) (≤-trans (≤-trans ≤-sucℕ ≤-sucℕ) (<-weaken h)))
      (cong (subst Op path) (extended (suc a) b small)))
    where
    N = a + suc b
    path = sym (+-suc a b)
    module F = F₂ N
    f g : ℕ → Op N
    f u = mark (C.c a (suc b) u) (atom N u)
    g u = mark (C.c (suc a) b u) (atom N u)
    small : suc a ≤ b + b
    small = pred-≤-pred (pred-≤-pred (subst (suc (suc (suc a)) ≤_) (cong suc (+-suc b b)) h))
    left : sum (suc a) f ≡ row a (suc b)
    left = cong (sum a f +A_) (cong (λ bit → mark bit (atom N (suc a))) (C.off a (suc b) (suc a) (<≤-trans ≤-refl ≤SumLeft)))
      ∙ Space.runit (opSpace N) (sum a f)
    right : subst Op path (row (suc a) b) ≡ sum (suc a) g
    right = fromPathP {A = λ i → Op (path i)} (λ i → sum (suc a) (λ u → mark (C.c (suc a) b u) (atom (path i) u)))

  odd : ∀ b → δ (mul (sq (suc (b + b))) (sq (suc b))) ≡ δ (ademRhs (suc (b + b)) (suc b))
  odd b = cong (_+A second) first ∙ Space.double (opSpace N) second ∙ sym
    (derivative-row (b + b) (suc b) zero-<suc ∙ F₂.sum0 N (suc (b + b)) _
      (λ u _ → cong (λ bit → mark bit (atom N u)) (cong₂ _⊕_ (C.odd-edge b u) (C.odd-edge b (suc u)))))
    where
    N = (b + b) + suc b
    p = sym (+-suc (b + b) b)
    second = subst Op p (Sq (suc (b + b)) *A Sq b)
    first : Sq (b + b) *A Sq (suc b) ≡ second
    first = extended (b + b) (suc b) (≤-+-≤ ≤-sucℕ ≤-sucℕ)
      ∙ row-single (b + b) (suc b) b ≤SumLeft (C.almost-edge-hit b) (C.almost-edge-miss b)
      ∙ untag (atom-at N b (suc (b + b)) p ∙ sym (cast p (Sq (suc (b + b)) *A Sq b)))

ademD : Hopf.SquareOneDerivative.AdemD
ademD zero b pos range = E.rec (¬-<-zero pos)
ademD (suc a) zero pos range = E.rec (¬-<-zero range)
ademD (suc a) (suc b) pos range with ≤-split range
... | inl smaller = sym (ordinary a b smaller)
... | inr edge = subst (λ a → δ (mul (sq a) (sq (suc b))) ≡ δ (ademRhs a (suc b)))
  (sym (Cubical.Data.Nat.injSuc edge ∙ +-suc b b)) (odd b)
