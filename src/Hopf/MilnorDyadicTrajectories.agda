{-# OPTIONS --safe #-}
module Hopf.MilnorDyadicTrajectories where

open import Cubical.Foundations.Prelude hiding (_◁_; lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-assoc; +-comm; inj-m+; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; map; length)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; false≢true; ⊕-identityʳ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2; pow2-positive)

-- Targets are heights: c means the exponent 2^c. Reading an operation
-- backwards, a positive target can either stay fixed or be halved.
data Choice : ℕ → Type where
  keep : ∀ c → Choice c
  down : ∀ c → Choice (suc c)

before : ∀ {c} → Choice c → ℕ
before (keep c) = c
before (down c) = c

charge : ∀ {c} → Choice c → ℕ
charge (keep c) = 0
charge (down c) = pow2 c

data Step : List ℕ → Type where
  done : Step []
  _◁_ : ∀ {c cs} → Choice c → Step cs → Step (c ∷ cs)
infixr 5 _◁_

source : ∀ {cs} → Step cs → List ℕ
source done = []
source (c ◁ s) = before c ∷ source s

cost : ∀ {cs} → Step cs → ℕ
cost done = 0
cost (c ◁ s) = charge c + cost s

maximal : (cs : List ℕ) → Step cs
maximal [] = done
maximal (zero ∷ cs) = keep 0 ◁ maximal cs
maximal (suc c ∷ cs) = down c ◁ maximal cs

ceiling : List ℕ → ℕ
ceiling cs = cost (maximal cs)

lower : List ℕ → List ℕ
lower = map predℕ

source-maximal : ∀ cs → source (maximal cs) ≡ lower cs
source-maximal [] = refl
source-maximal (zero ∷ cs) = cong (0 ∷_) (source-maximal cs)
source-maximal (suc c ∷ cs) = cong (c ∷_) (source-maximal cs)

cost-bound : ∀ {cs} (s : Step cs) → cost s ≤ ceiling cs
cost-bound done = ≤-refl
cost-bound (keep zero ◁ s) = cost-bound s
cost-bound (keep (suc c) ◁ s) = ≤-trans (cost-bound s) ≤SumRight
cost-bound (down c ◁ s) = ≤-+ˡ (cost-bound s)

maximal-unique : ∀ {cs} (s : Step cs) → cost s ≡ ceiling cs → s ≡ maximal cs
maximal-unique done p = refl
maximal-unique (keep zero ◁ s) p = cong (keep 0 ◁_) (maximal-unique s p)
maximal-unique {suc c ∷ cs} (keep (suc c) ◁ s) p = E.rec (<-asym
  (<-+ʳ {k = ceiling cs} (pow2-positive c))
  (subst (_≤ ceiling cs) p (cost-bound s)))
maximal-unique (down c ◁ s) p = cong (down c ◁_)
  (maximal-unique s (inj-m+ {m = pow2 c} p))

-- This is a finite sum over all allowable backward Cartan choices.
sumSteps : (cs : List ℕ) → (Step cs → Bool) → Bool
sumSteps [] f = f done
sumSteps (zero ∷ cs) f = sumSteps cs (λ s → f (keep 0 ◁ s))
sumSteps (suc c ∷ cs) f = sumSteps cs (λ s → f (keep (suc c) ◁ s))
  ⊕ sumSteps cs (λ s → f (down c ◁ s))

sumSteps-cong : ∀ cs (f g : Step cs → Bool) → (∀ s → f s ≡ g s) → sumSteps cs f ≡ sumSteps cs g
sumSteps-cong [] f g same = same done
sumSteps-cong (zero ∷ cs) f g same = sumSteps-cong cs _ _ (λ s → same (keep 0 ◁ s))
sumSteps-cong (suc c ∷ cs) f g same = cong₂ _⊕_
  (sumSteps-cong cs _ _ (λ s → same (keep (suc c) ◁ s)))
  (sumSteps-cong cs _ _ (λ s → same (down c ◁ s)))

sumSteps-zero : ∀ cs (f : Step cs → Bool) → (∀ s → f s ≡ false) → sumSteps cs f ≡ false
sumSteps-zero [] f gone = gone done
sumSteps-zero (zero ∷ cs) f gone = sumSteps-zero cs _ (λ s → gone (keep 0 ◁ s))
sumSteps-zero (suc c ∷ cs) f gone = cong₂ _⊕_
  (sumSteps-zero cs _ (λ s → gone (keep (suc c) ◁ s)))
  (sumSteps-zero cs _ (λ s → gone (down c ◁ s)))

private
  tail : ∀ {c cs} → Step (c ∷ cs) → Step cs
  tail (_ ◁ s) = s
  selected : ∀ {c cs} → Step (c ∷ cs) → Bool
  selected (keep c ◁ s) = false
  selected (down c ◁ s) = true

sumSteps-maximal : ∀ cs (f : Step cs → Bool)
  → (∀ s → ¬ (s ≡ maximal cs) → f s ≡ false)
  → sumSteps cs f ≡ f (maximal cs)
sumSteps-maximal [] f off = refl
sumSteps-maximal (zero ∷ cs) f off = sumSteps-maximal cs _
  (λ s apart → off (keep 0 ◁ s) (λ p → apart (cong tail p)))
sumSteps-maximal (suc c ∷ cs) f off = cong₂ _⊕_
  (sumSteps-zero cs _ (λ s → off (keep (suc c) ◁ s) (λ p → false≢true (cong selected p))))
  (sumSteps-maximal cs _ (λ s apart → off (down c ◁ s) (λ p → apart (cong tail p))))

equal : ℕ → ℕ → Bool
equal a b with discreteℕ a b
... | yes _ = true
... | no _ = false

equal-hit : ∀ a → equal a a ≡ true
equal-hit a with discreteℕ a a
... | yes _ = refl
... | no absent = E.rec (absent refl)

equal-miss : ∀ a b → ¬ (a ≡ b) → equal a b ≡ false
equal-miss a b apart with discreteℕ a b
... | yes p = E.rec (apart p)
... | no _ = refl

at-maximum : ∀ cs (f : Step cs → Bool)
  → sumSteps cs (λ s → equal (ceiling cs) (cost s) and f s) ≡ f (maximal cs)
at-maximum cs f = sumSteps-maximal cs _
  (λ s apart → cong (_and f s) (equal-miss (ceiling cs) (cost s)
    (λ p → apart (maximal-unique s (sym p)))))
  ∙ cong (_and f (maximal cs)) (equal-hit (ceiling cs))

allZero : List ℕ → Bool
allZero [] = true
allZero (zero ∷ cs) = allZero cs
allZero (suc c ∷ cs) = false

parityCoefficient : List ℕ → List ℕ → Bool
parityCoefficient [] cs = allZero cs
parityCoefficient (a ∷ w) cs = sumSteps cs
  (λ s → equal a (cost s) and parityCoefficient w (source s))

head-maximal : ∀ w cs → parityCoefficient (ceiling cs ∷ w) cs ≡ parityCoefficient w (lower cs)
head-maximal w cs = at-maximum cs (λ s → parityCoefficient w (source s))
  ∙ cong (parityCoefficient w) (source-maximal cs)

head-above : ∀ a w cs → ceiling cs < a → parityCoefficient (a ∷ w) cs ≡ false
head-above a w cs high = sumSteps-zero cs _ λ s → cong (_and parityCoefficient w (source s))
  (equal-miss a (cost s) (λ p → <-irrefl (subst (_< a) (sym p) (≤<-trans (cost-bound s) high))))

Bounded : ℕ → List ℕ → Type
Bounded n [] = Unit
Bounded n (c ∷ cs) = (c ≤ n) × Bounded n cs

lower-bounded : ∀ n cs → Bounded (suc n) cs → Bounded n (lower cs)
lower-bounded n [] bound = tt
lower-bounded n (zero ∷ cs) (small , bound) = zero-≤ , lower-bounded n cs bound
lower-bounded n (suc c ∷ cs) (small , bound) = pred-≤-pred small , lower-bounded n cs bound

zero-bounded : ∀ cs → Bounded 0 cs → allZero cs ≡ true
zero-bounded [] bound = refl
zero-bounded (zero ∷ cs) (small , bound) = zero-bounded cs bound
zero-bounded (suc c ∷ cs) (small , bound) = E.rec (¬-<-zero small)

ceiling-zero : ∀ cs → Bounded 0 cs → ceiling cs ≡ 0
ceiling-zero [] bound = refl
ceiling-zero (zero ∷ cs) (small , bound) = ceiling-zero cs bound
ceiling-zero (suc c ∷ cs) (small , bound) = E.rec (¬-<-zero small)

greedy : ℕ → List ℕ → List ℕ
greedy zero cs = []
greedy (suc n) cs = ceiling cs ∷ greedy n (lower cs)

diagonal : ∀ n cs → Bounded n cs → parityCoefficient (greedy n cs) cs ≡ true
diagonal zero cs bound = zero-bounded cs bound
diagonal (suc n) cs bound = head-maximal (greedy n (lower cs)) cs
  ∙ diagonal n (lower cs) (lower-bounded n cs bound)

-- Strict lexicographic comparison, with a positive first extra letter.
-- This coincides with ordinary lexicographic order on admissible words.
data Above : List ℕ → List ℕ → Type where
  beyond : ∀ {a w} → 0 < a → Above (a ∷ w) []
  larger : ∀ {a b w v} → a < b → Above (b ∷ w) (a ∷ v)
  later : ∀ {a w v} → Above w v → Above (a ∷ w) (a ∷ v)

above-zero : ∀ n cs → Bounded n cs → ∀ w → Above w (greedy n cs)
  → parityCoefficient w cs ≡ false
above-zero zero cs bound (a ∷ w) (beyond positive) = head-above a w cs
  (subst (_< a) (sym (ceiling-zero cs bound)) positive)
above-zero (suc n) cs bound (a ∷ w) (larger high) = head-above a w cs high
above-zero (suc n) cs bound (.(ceiling cs) ∷ w) (later high) = head-maximal w cs
  ∙ above-zero n (lower cs) (lower-bounded n cs bound) w high
