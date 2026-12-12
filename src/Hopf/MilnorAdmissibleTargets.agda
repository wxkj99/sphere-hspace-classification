{-# OPTIONS --safe #-}
module Hopf.MilnorAdmissibleTargets where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-assoc; +-comm; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Cubical.Data.List.Properties using (map++; length++; length-map)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionIndices using (Weight; Admissible)
open import Hopf.MilnorDyadicTrajectories

repeat : ℕ → ℕ → List ℕ
repeat zero c = []
repeat (suc n) c = c ∷ repeat n c

head : List ℕ → ℕ
head [] = 0
head (a ∷ w) = a

targets : List ℕ → List ℕ
targets [] = []
targets (a ∷ w) = repeat (a ∸ (head w + head w)) 1 ++ map suc (targets w)

Positive : List ℕ → Type
Positive [] = Unit
Positive (c ∷ cs) = (0 < c) × Positive cs

private
  shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle a b c d = sym (+-assoc a b (c + d)) ∙ cong (a +_)
    (+-assoc b c d ∙ cong (_+ d) (+-comm b c) ∙ sym (+-assoc c b d)) ∙ +-assoc a c (b + d)

  positive-append : ∀ cs ds → Positive cs → Positive ds → Positive (cs ++ ds)
  positive-append [] ds p q = q
  positive-append (c ∷ cs) ds (p , rest) q = p , positive-append cs ds rest q
  positive-repeat : ∀ n → Positive (repeat n 1)
  positive-repeat zero = tt
  positive-repeat (suc n) = ≤-refl , positive-repeat n
  positive-successor : ∀ cs → Positive (map suc cs)
  positive-successor [] = tt
  positive-successor (c ∷ cs) = zero-<suc , positive-successor cs

targets-positive : ∀ w → Positive (targets w)
targets-positive [] = tt
targets-positive (a ∷ w) = positive-append (repeat r 1) (map suc (targets w)) (positive-repeat r) (positive-successor (targets w))
  where r = a ∸ (head w + head w)

ceiling-append : ∀ cs ds → ceiling (cs ++ ds) ≡ ceiling cs + ceiling ds
ceiling-append [] ds = refl
ceiling-append (zero ∷ cs) ds = ceiling-append cs ds
ceiling-append (suc c ∷ cs) ds = cong (pow2 c +_) (ceiling-append cs ds)
  ∙ +-assoc (pow2 c) (ceiling cs) (ceiling ds)

ceiling-repeat : ∀ n → ceiling (repeat n 1) ≡ n
ceiling-repeat zero = refl
ceiling-repeat (suc n) = cong suc (ceiling-repeat n)

ceiling-successor : ∀ cs → Positive cs → ceiling (map suc cs) ≡ ceiling cs + ceiling cs
ceiling-successor [] positive = refl
ceiling-successor (zero ∷ cs) (positive , _) = E.rec (¬-<-zero positive)
ceiling-successor (suc c ∷ cs) (positive , rest) = cong (pow2 (suc c) +_) (ceiling-successor cs rest)
  ∙ shuffle (pow2 c) (pow2 c) (ceiling cs) (ceiling cs)

private
  tail-admissible : ∀ a w → Admissible (a ∷ w) → Admissible w
  tail-admissible a [] p = tt
  tail-admissible a (b ∷ w) p = snd p
  leading-bound : ∀ a w → Admissible (a ∷ w) → head w + head w ≤ a
  leading-bound a [] p = zero-≤
  leading-bound a (b ∷ w) p = fst p

ceiling-targets : ∀ w → Admissible w → ceiling (targets w) ≡ head w
ceiling-targets [] admissible = refl
ceiling-targets (a ∷ w) admissible = ceiling-append (repeat r 1) (map suc (targets w))
  ∙ cong₂ _+_ (ceiling-repeat r) (ceiling-successor (targets w) (targets-positive w)
    ∙ cong₂ _+_ (ceiling-targets w (tail-admissible a w admissible)) (ceiling-targets w (tail-admissible a w admissible)))
  ∙ ≤-∸-+-cancel (leading-bound a w admissible)
  where r = a ∸ (head w + head w)

private
  lower-repeat : ∀ n c → lower (repeat n c) ≡ repeat n (predℕ c)
  lower-repeat zero c = refl
  lower-repeat (suc n) c = cong (predℕ c ∷_) (lower-repeat n c)
  lower-successor : ∀ cs → lower (map suc cs) ≡ cs
  lower-successor [] = refl
  lower-successor (c ∷ cs) = cong (c ∷_) (lower-successor cs)
  ceiling-zeros : ∀ n cs → ceiling (repeat n 0 ++ cs) ≡ ceiling cs
  ceiling-zeros zero cs = refl
  ceiling-zeros (suc n) cs = ceiling-zeros n cs
  lower-zeros : ∀ n cs → lower (repeat n 0 ++ cs) ≡ repeat n 0 ++ lower cs
  lower-zeros zero cs = refl
  lower-zeros (suc n) cs = cong (0 ∷_) (lower-zeros n cs)

greedy-zeros : ∀ n r cs → greedy n (repeat r 0 ++ cs) ≡ greedy n cs
greedy-zeros zero r cs = refl
greedy-zeros (suc n) r cs = cong₂ _∷_ (ceiling-zeros r cs)
  (cong (greedy n) (lower-zeros r cs) ∙ greedy-zeros n r (lower cs))

lower-targets : ∀ a w → lower (targets (a ∷ w)) ≡ repeat (a ∸ (head w + head w)) 0 ++ targets w
lower-targets a w = sym (map++ predℕ (repeat r 1) (map suc (targets w)))
  ∙ cong₂ _++_ (lower-repeat r 1) (lower-successor (targets w))
  where r = a ∸ (head w + head w)

greedy-targets : ∀ w → Admissible w → greedy (length w) (targets w) ≡ w
greedy-targets [] admissible = refl
greedy-targets (a ∷ w) admissible = cong₂ _∷_ (ceiling-targets (a ∷ w) admissible)
  (cong (greedy (length w)) (lower-targets a w)
    ∙ greedy-zeros (length w) (a ∸ (head w + head w)) (targets w)
    ∙ greedy-targets w (tail-admissible a w admissible))

private
  bounded-append : ∀ n cs ds → Bounded n cs → Bounded n ds → Bounded n (cs ++ ds)
  bounded-append n [] ds p q = q
  bounded-append n (c ∷ cs) ds (p , rest) q = p , bounded-append n cs ds rest q
  bounded-repeat : ∀ n c r → c ≤ n → Bounded n (repeat r c)
  bounded-repeat n c zero small = tt
  bounded-repeat n c (suc r) small = small , bounded-repeat n c r small
  bounded-successor : ∀ n cs → Bounded n cs → Bounded (suc n) (map suc cs)
  bounded-successor n [] bound = tt
  bounded-successor n (c ∷ cs) (small , bound) = suc-≤-suc small , bounded-successor n cs bound

targets-bounded : ∀ w → Bounded (length w) (targets w)
targets-bounded [] = tt
targets-bounded (a ∷ w) = bounded-append (suc (length w)) (repeat r 1) (map suc (targets w))
  (bounded-repeat (suc (length w)) 1 r (suc-≤-suc zero-≤))
  (bounded-successor (length w) (targets w) (targets-bounded w))
  where r = a ∸ (head w + head w)

targets-diagonal : ∀ w → Admissible w → parityCoefficient w (targets w) ≡ true
targets-diagonal w admissible = sym (cong (λ v → parityCoefficient v (targets w)) (greedy-targets w admissible))
  ∙ diagonal (length w) (targets w) (targets-bounded w)

targets-above-zero : ∀ w → Admissible w → ∀ v → Above v w → parityCoefficient v (targets w) ≡ false
targets-above-zero w admissible v high = above-zero (length w) (targets w) (targets-bounded w) v
  (subst (Above v) (sym (greedy-targets w admissible)) high)

length-repeat : ∀ n c → length (repeat n c) ≡ n
length-repeat zero c = refl
length-repeat (suc n) c = cong suc (length-repeat n c)

length-targets : ∀ w → length (targets w) ≤ Weight w
length-targets [] = ≤-refl
length-targets (a ∷ w) = subst (_≤ a + Weight w) (sym
  (length++ (repeat r 1) (map suc (targets w))
    ∙ cong₂ _+_ (length-repeat r 1) (length-map suc (targets w))))
  (≤-+-≤ (∸-≤ a (head w + head w)) (length-targets w))
  where r = a ∸ (head w + head w)

-- Zero heights are variables on which the operation acts as the identity.
padded : ℕ → List ℕ → List ℕ
padded m w = repeat (m ∸ length (targets w)) 0 ++ targets w

padded-length : ∀ m w → length (targets w) ≤ m → length (padded m w) ≡ m
padded-length m w small = length++ (repeat r 0) (targets w)
  ∙ cong (_+ length (targets w)) (length-repeat r 0) ∙ ≤-∸-+-cancel small
  where r = m ∸ length (targets w)

padded-bounded : ∀ m w → Bounded (length w) (padded m w)
padded-bounded m w = bounded-append (length w) (repeat r 0) (targets w)
  (bounded-repeat (length w) 0 r zero-≤) (targets-bounded w)
  where r = m ∸ length (targets w)

padded-greedy : ∀ m w → Admissible w → greedy (length w) (padded m w) ≡ w
padded-greedy m w admissible = greedy-zeros (length w) (m ∸ length (targets w)) (targets w) ∙ greedy-targets w admissible

padded-diagonal : ∀ m w → Admissible w → parityCoefficient w (padded m w) ≡ true
padded-diagonal m w admissible = sym (cong (λ v → parityCoefficient v (padded m w)) (padded-greedy m w admissible))
  ∙ diagonal (length w) (padded m w) (padded-bounded m w)

padded-above-zero : ∀ m w → Admissible w → ∀ v → Above v w → parityCoefficient v (padded m w) ≡ false
padded-above-zero m w admissible v high = above-zero (length w) (padded m w) (padded-bounded m w) v
  (subst (Above v) (sym (padded-greedy m w admissible)) high)
