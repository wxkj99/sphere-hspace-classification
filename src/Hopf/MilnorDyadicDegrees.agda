{-# OPTIONS --safe #-}
module Hopf.MilnorDyadicDegrees where

open import Cubical.Foundations.Prelude hiding (_◁_; lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; map; length)
open import Cubical.Data.List.Properties using (length-map)
open import Cubical.Data.Bool using (true; false; _and_; false≢true)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionIndices using (Weight)
open import Hopf.MilnorDyadicTrajectories
import Hopf.MilnorAdmissibleTargets as Targets

powerSum : List ℕ → ℕ
powerSum [] = 0
powerSum (c ∷ cs) = pow2 c + powerSum cs

private
  shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle a b c d = sym (+-assoc a b (c + d)) ∙ cong (a +_)
    (+-assoc b c d ∙ cong (_+ d) (+-comm b c) ∙ sym (+-assoc c b d)) ∙ +-assoc a c (b + d)

choice-degree : ∀ {c} (b : Choice c) → charge b + pow2 (before b) ≡ pow2 c
choice-degree (keep c) = refl
choice-degree (down c) = refl

step-degree : ∀ {cs} (s : Step cs) → cost s + powerSum (source s) ≡ powerSum cs
step-degree done = refl
step-degree (b ◁ s) = shuffle (charge b) (cost s) (pow2 (before b)) (powerSum (source s))
  ∙ cong₂ _+_ (choice-degree b) (step-degree s)

source-length : ∀ {cs} (s : Step cs) → length (source s) ≡ length cs
source-length done = refl
source-length (b ◁ s) = cong suc (source-length s)

zero-degree : ∀ cs → Bounded 0 cs → powerSum cs ≡ length cs
zero-degree [] bound = refl
zero-degree (zero ∷ cs) (small , bound) = cong suc (zero-degree cs bound)
zero-degree (suc c ∷ cs) (small , bound) = E.rec (¬-<-zero small)

greedy-degree : ∀ n cs → Bounded n cs
  → Weight (greedy n cs) + length cs ≡ powerSum cs
greedy-degree zero cs bound = sym (zero-degree cs bound)
greedy-degree (suc n) cs bound = sym (+-assoc (ceiling cs) (Weight (greedy n (lower cs))) (length cs))
  ∙ cong (ceiling cs +_)
    (cong (Weight (greedy n (lower cs)) +_) (sym (length-map Cubical.Data.Nat.predℕ cs))
      ∙ greedy-degree n (lower cs) (lower-bounded n cs bound)
      ∙ cong powerSum (sym (source-maximal cs)))
  ∙ step-degree (maximal cs)

targets-degree : ∀ w → Hopf.StableRecognitionIndices.Admissible w
  → Weight w + length (Targets.targets w) ≡ powerSum (Targets.targets w)
targets-degree w admissible = cong (λ v → Weight v + length (Targets.targets w)) (sym (Targets.greedy-targets w admissible))
  ∙ greedy-degree (length w) (Targets.targets w) (Targets.targets-bounded w)

padded-degree : ∀ m w → Hopf.StableRecognitionIndices.Admissible w → length (Targets.targets w) ≤ m
  → m + Weight w ≡ powerSum (Targets.padded m w)
padded-degree m w admissible small = +-comm m (Weight w)
  ∙ cong₂ _+_ (cong Weight (sym (Targets.padded-greedy m w admissible))) (sym (Targets.padded-length m w small))
  ∙ greedy-degree (length w) (Targets.padded m w) (Targets.padded-bounded m w)

private
  allZero-degree : ∀ cs → allZero cs ≡ true → powerSum cs ≡ length cs
  allZero-degree [] on = refl
  allZero-degree (zero ∷ cs) on = cong suc (allZero-degree cs on)
  allZero-degree (suc c ∷ cs) on = E.rec (false≢true on)

coefficient-off-degree : ∀ w cs → ¬ (Weight w + length cs ≡ powerSum cs)
  → parityCoefficient w cs ≡ false
coefficient-off-degree [] cs apart = finish (allZero cs) refl
  where
  finish : ∀ b → allZero cs ≡ b → b ≡ false
  finish false same = refl
  finish true same = E.rec (apart (sym (allZero-degree cs same)))
coefficient-off-degree (a ∷ w) cs apart = sumSteps-zero cs _ cell
  where
  cell : ∀ s → equal a (cost s) and parityCoefficient w (source s) ≡ false
  cell s = choose (Cubical.Data.Nat.discreteℕ a (cost s))
    where
    choose : Dec (a ≡ cost s) → equal a (cost s) and parityCoefficient w (source s) ≡ false
    choose (no absent) = cong (_and parityCoefficient w (source s)) (equal-miss a (cost s) absent)
    choose (yes same) = cong (equal a (cost s) and_)
      (coefficient-off-degree w (source s) (λ p → apart
        (sym (+-assoc a (Weight w) (length cs))
          ∙ cong (a +_) (cong (Weight w +_) (sym (source-length s)) ∙ p)
          ∙ cong (_+ powerSum (source s)) same ∙ step-degree s)))
      ∙ end (equal a (cost s))
      where
      end : ∀ b → b and false ≡ false
      end false = refl
      end true = refl
