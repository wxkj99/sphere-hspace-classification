{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Series where

-- On K(ℤ/2,2) take z₀ = ι₂ and zⱼ₊₁ = Sq^(2^j) zⱼ.
open import Topology
open import LW.Coefficients using (above)
open import Cohomology using (K; H)
open import Hopf.Deloop.Base using (Map)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Hopf.Dimensions using (pow2; pow2-positive; double-as-sum)
open import Hopf.Adem.Parity using (above-row; choose-even-odd)
open import Hopf.Adem.Binary using (norm)
open import Hopf.Adem

tower : (j : ℕ) → Map 2 (suc (pow2 j))
tower zero = (λ x → x) , refl
tower (suc j) = component∙ (suc (pow2 j)) (suc (pow2 (suc j))) ∘∙ tower j

z : (j : ℕ) → H (suc (pow2 j)) (K 2)
z j = ST.∣ fst (tower j) ∣₂

private
  -- Sq^(2b+1) Sq^(b+1) = 0.
  edge : ∀ b i → norm (suc (b + b)) (suc b) i ≡ false
  edge b zero = above-row b (suc (b + b)) (suc-≤-suc ≤SumLeft)
  edge zero (suc i) = refl
  edge (suc b) (suc i) = cong (λ a → norm (suc (suc a)) (suc (suc b)) (suc i))
    (+-suc b b) ∙ edge b i

  commute : ∀ m a h → m + (a + h) ≡ a + (m + h)
  commute m a h = +-assoc m a h ∙ cong (_+ h) (+-comm m a) ∙ sym (+-assoc a m h)

  first : ∀ j → let b = pow2 j; m = suc (b + b) in
    componentH m (suc m) (z (suc j))
      ≡ Linear.scale {K 2} (suc m) (norm 1 b 0) (componentH (suc b) (suc m) (z j))
  first j = head-term (suc b) _ (z j) 1 b (cong suc (+-suc b b))
    (λ i pos le → Empty.rec (<-asym {m = 1} (≤-+-≤ pos pos) le))
    where b = pow2 j

opaque
  one : ∀ j → let b = pow2 (suc j); m = suc (b + b) in
    componentH m (suc m) (z (suc (suc j))) ≡ componentH (suc b) (suc m) (z (suc j))
  one j = first (suc j) ∙ cong (λ c → Linear.scale {K 2} (2 + (b + b)) c
    (componentH (suc b) (2 + (b + b)) (z (suc j))))
    (power-head (suc j) 1 (≤-+-≤ (pow2-positive j) (pow2-positive j)))
    where
    b : ℕ
    b = pow2 (suc j)

private
  -- The i=1 summand for Sq² reduces to the edge relation above,
  -- while for Sq³ its coefficient vanishes.
  boundary : ∀ j → let b = pow2 j; h = b + b; m = suc h; N = 2 + (m + h) in
    componentH (suc m) N (componentH m (suc m) (z (suc j))) ≡ zeroH N
  boundary j = cong (componentH D N) (first j) ∙ go (norm 1 b 0)
    where
    b = pow2 j
    h = b + b
    m = suc h
    D = suc m
    N = 2 + (m + h)
    e : suc b + suc b ≡ D
    e = cong suc (+-suc b b)
    grade : suc b + (m + suc b) ≡ N
    grade = commute (suc b) m (suc b) ∙ cong (m +_) e ∙ +-comm m D ∙ cong (2 +_) (+-suc h h)
    go : ∀ c → componentH D N (Linear.scale {K 2} D c (componentH (suc b) D (z j))) ≡ zeroH N
    go false = entry-zero D N
    go true = cong (λ n → componentH n N (componentH (suc b) n (z j))) (sym e)
      ∙ head-term (suc b) N (z j) m (suc b) grade
          (λ i _ _ t → Empty.rec (false≢true (sym (edge b i) ∙ t)))
      ∙ cong (λ c → Linear.scale {K 2} N c (componentH (suc b) N (z j))) (edge b zero)

  three : ∀ b → 0 < b → norm 3 (b + b) 1 ≡ false
  three zero p = Empty.rec (¬-<-zero p)
  three (suc b) _ = cong (λ n → norm 3 n 1) (sym (double-as-sum (suc b))) ∙ choose-even-odd b 0

  halve : ∀ i j → i + i < j + j → i < j
  halve i j p with splitℕ-≤ j i
  ... | inr h = h
  ... | inl h = Empty.rec (<-asym p (≤-+-≤ h h))

  Low : ℕ → Type
  Low j = ∀ a → 2 ≤ a → a < pow2 (suc j) →
    let m = suc (pow2 (suc j)) in componentH m (a + m) (z (suc j)) ≡ zeroH (a + m)

  module Step (j : ℕ) (ih : Low j) where
    b = pow2 j
    h = b + b
    m = suc h
    x = z (suc j)
    N : ℕ → ℕ
    N a = a + (m + h)

    inner : ∀ a i → 0 < i → i + i ≤ a → a < h + h → norm a h i ≡ true →
      componentH (i + m) (N a) (componentH m (i + m) x) ≡ zeroH (N a)
    inner a zero p _ _ _ = Empty.rec (¬-<-zero p)
    inner zero 1 _ p _ _ = Empty.rec (¬-<-zero p)
    inner 1 1 _ p _ _ = Empty.rec (<-irrefl p)
    inner 2 1 _ _ _ _ = boundary j
    inner 3 1 _ _ _ e = Empty.rec (false≢true (sym (three b (pow2-positive j)) ∙ e))
    inner (suc (suc (suc (suc a)))) 1 _ _ _ _ =
      above (suc m) (N (4 + a)) (<-asym
        (subst (_< N (4 + a)) (sym (cong (3 +_) (+-suc h h))) (<-+ʳ {m = 3} {n = 4 + a} ≤SumLeft)))
        (componentH m (suc m) x)
    inner a i@(suc (suc _)) _ p q _ =
      cong (componentH (i + m) (N a))
        (ih i (suc-≤-suc (suc-≤-suc zero-≤)) (halve i h (≤<-trans p q)))
      ∙ entry-zero (i + m) (N a)

    step : Low (suc j)
    step a pos le = head-term m (N a) x a h (commute m a h) (λ i p q → inner a i p q le)
      ∙ cut (norm a h 0)
      where
      cut : ∀ c → Linear.scale {K 2} (N a) c (componentH m (N a) x) ≡ zeroH (N a)
      cut false = refl
      cut true = above m (N a) (<-asym (≤-+-≤ pos ≤-refl)) x

opaque
  low : ∀ j → Low j
  low zero a p q = Empty.rec (<-asym q p)
  low (suc j) = Step.step j (low j)
