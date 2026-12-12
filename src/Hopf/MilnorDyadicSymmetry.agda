{-# OPTIONS --safe #-}
module Hopf.MilnorDyadicSymmetry where

open import Cubical.Foundations.Prelude hiding (_◁_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; ⊕-assoc; ⊕-comm; and-zeroʳ)
open import Hopf.MilnorDyadicTrajectories using (Choice; keep; down; before; charge; Step; done; _◁_; source; cost; sumSteps; sumSteps-cong; equal)
open import Hopf.MilnorForwardCoefficients using (backward; listEqual)

sumChoice : ∀ c → (Choice c → Bool) → Bool
sumChoice zero f = f (keep 0)
sumChoice (suc c) f = f (keep (suc c)) ⊕ f (down c)

choice-cong : ∀ c (f g : Choice c → Bool) → (∀ b → f b ≡ g b) → sumChoice c f ≡ sumChoice c g
choice-cong zero f g same = same (keep 0)
choice-cong (suc c) f g same = cong₂ _⊕_ (same (keep (suc c))) (same (down c))

private
  switch : ∀ a b c → a ⊕ (b ⊕ c) ≡ b ⊕ (a ⊕ c)
  switch a b c = ⊕-assoc a b c ∙ cong (_⊕ c) (⊕-comm a b) ∙ sym (⊕-assoc b a c)
  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = sym (⊕-assoc a b (c ⊕ d)) ∙ cong (a ⊕_) (switch b c d) ∙ ⊕-assoc a c (b ⊕ d)
  and-switch : ∀ a b c → a and (b and c) ≡ b and (a and c)
  and-switch a false c = and-zeroʳ a
  and-switch a true c = refl
  nat-switch : ∀ a b c → a + (b + c) ≡ b + (a + c)
  nat-switch a b c = +-assoc a b c ∙ cong (_+ c) (+-comm a b) ∙ sym (+-assoc b a c)

choice-switch : ∀ c d (f : Choice c → Choice d → Bool)
  → sumChoice c (λ a → sumChoice d (f a)) ≡ sumChoice d (λ b → sumChoice c (λ a → f a b))
choice-switch zero d f = refl
choice-switch (suc c) zero f = refl
choice-switch (suc c) (suc d) f = shuffle
  (f (keep (suc c)) (keep (suc d))) (f (keep (suc c)) (down d))
  (f (down c) (keep (suc d))) (f (down c) (down d))

transition : List ℕ → (ℕ → List ℕ → Bool) → Bool
transition cs f = sumSteps cs (λ s → f (cost s) (source s))

transition-cong : ∀ cs f g → (∀ n ds → f n ds ≡ g n ds) → transition cs f ≡ transition cs g
transition-cong cs f g same = sumSteps-cong cs _ _ (λ s → same (cost s) (source s))

transition-cons : ∀ c cs f → transition (c ∷ cs) f
  ≡ sumChoice c (λ b → transition cs (λ n ds → f (charge b + n) (before b ∷ ds)))
transition-cons zero cs f = refl
transition-cons (suc c) cs f = refl

transition-pair : ∀ c d ds f → transition (c ∷ d ∷ ds) f
  ≡ sumChoice c (λ b → sumChoice d (λ e → transition ds
      (λ n es → f (charge b + (charge e + n)) (before b ∷ before e ∷ es))))
transition-pair c d ds f = transition-cons c (d ∷ ds) f
  ∙ choice-cong c _ _ (λ b → transition-cons d ds (λ n es → f (charge b + n) (before b ∷ es)))

transition-append : ∀ cs ds f → transition (cs ++ ds) f
  ≡ transition cs (λ n es → transition ds (λ m fs → f (n + m) (es ++ fs)))
transition-append [] ds f = refl
transition-append (c ∷ cs) ds f = transition-cons c (cs ++ ds) f
  ∙ choice-cong c _ _ (λ b → transition-append cs ds (λ n es → f (charge b + n) (before b ∷ es))
    ∙ transition-cong cs _ _ (λ n es → transition-cong ds _ _ (λ m fs →
      cong (λ q → f q (before b ∷ (es ++ fs))) (+-assoc (charge b) n m))))
  ∙ sym (transition-cons c cs (λ n es → transition ds (λ m fs → f (n + m) (es ++ fs))))

swapAt : ℕ → List ℕ → List ℕ
swapAt zero [] = []
swapAt zero (a ∷ []) = a ∷ []
swapAt zero (a ∷ b ∷ cs) = b ∷ a ∷ cs
swapAt (suc k) [] = []
swapAt (suc k) (a ∷ cs) = a ∷ swapAt k cs

swap-prefix : ∀ ps a b cs → swapAt (length ps) (ps ++ a ∷ b ∷ cs) ≡ ps ++ b ∷ a ∷ cs
swap-prefix [] a b cs = refl
swap-prefix (p ∷ ps) a b cs = cong (p ∷_) (swap-prefix ps a b cs)

-- The full finite Cartan sum is equivariant under an adjacent swap.
-- The statement includes arbitrary tests of cost and the source list.
transition-swap : ∀ k cs f → transition (swapAt k cs) f
  ≡ transition cs (λ n ds → f n (swapAt k ds))
transition-swap zero [] f = refl
transition-swap zero (c ∷ []) f = transition-cons c [] f
  ∙ sym (transition-cons c [] (λ n ds → f n (swapAt 0 ds)))
transition-swap zero (c ∷ d ∷ cs) f = transition-pair d c cs f
  ∙ choice-switch d c (λ b e → transition cs
    (λ n ds → f (charge b + (charge e + n)) (before b ∷ before e ∷ ds)))
  ∙ choice-cong c _ _ (λ e → choice-cong d _ _ (λ b → transition-cong cs _ _
    (λ n ds → cong (λ q → f q (before b ∷ before e ∷ ds)) (nat-switch (charge b) (charge e) n))))
  ∙ sym (transition-pair c d cs (λ n ds → f n (swapAt 0 ds)))
transition-swap (suc k) [] f = refl
transition-swap (suc k) (c ∷ cs) f = transition-cons c (swapAt k cs) f
  ∙ choice-cong c _ _ (λ b → transition-swap k cs (λ n ds → f (charge b + n) (before b ∷ ds)))
  ∙ sym (transition-cons c cs (λ n ds → f n (swapAt (suc k) ds)))

private
  equal-swap : ∀ k cs ds → listEqual (swapAt k cs) (swapAt k ds) ≡ listEqual cs ds
  equal-swap zero [] [] = refl
  equal-swap zero [] (c ∷ []) = refl
  equal-swap zero [] (c ∷ d ∷ ds) = refl
  equal-swap zero (a ∷ []) [] = refl
  equal-swap zero (a ∷ []) (c ∷ []) = refl
  equal-swap zero (a ∷ []) (c ∷ d ∷ ds) = and-zeroʳ (equal a d) ∙ sym (and-zeroʳ (equal a c))
  equal-swap zero (a ∷ b ∷ cs) [] = refl
  equal-swap zero (a ∷ b ∷ cs) (c ∷ []) = and-zeroʳ (equal b c) ∙ sym (and-zeroʳ (equal a c))
  equal-swap zero (a ∷ b ∷ cs) (c ∷ d ∷ ds) = and-switch (equal b d) (equal a c) (listEqual cs ds)
  equal-swap (suc k) [] [] = refl
  equal-swap (suc k) [] (c ∷ ds) = refl
  equal-swap (suc k) (a ∷ cs) [] = refl
  equal-swap (suc k) (a ∷ cs) (c ∷ ds) = cong (equal a c and_) (equal-swap k cs ds)

backward-swap : ∀ w k cs ds → backward w (swapAt k cs) (swapAt k ds) ≡ backward w cs ds
backward-swap [] k cs ds = equal-swap k cs ds
backward-swap (a ∷ w) k cs ds = transition-swap k ds
  (λ n es → equal a n and backward w (swapAt k cs) es)
  ∙ transition-cong ds _ _ (λ n es → cong (equal a n and_) (backward-swap w k cs es))

backward-head-swap : ∀ w a b cs c d ds
  → backward w (b ∷ a ∷ cs) (d ∷ c ∷ ds) ≡ backward w (a ∷ b ∷ cs) (c ∷ d ∷ ds)
backward-head-swap w a b cs c d ds = backward-swap w 0 (a ∷ b ∷ cs) (c ∷ d ∷ ds)

backward-swap-under : ∀ w ps qs → length ps ≡ length qs → ∀ a b cs c d ds
  → backward w (ps ++ b ∷ a ∷ cs) (qs ++ d ∷ c ∷ ds)
    ≡ backward w (ps ++ a ∷ b ∷ cs) (qs ++ c ∷ d ∷ ds)
backward-swap-under w ps qs lengths a b cs c d ds = sym (cong₂ (backward w)
    (swap-prefix ps a b cs)
    (cong (λ k → swapAt k (qs ++ c ∷ d ∷ ds)) lengths ∙ swap-prefix qs c d ds))
  ∙ backward-swap w (length ps) (ps ++ a ∷ b ∷ cs) (qs ++ c ∷ d ∷ ds)
