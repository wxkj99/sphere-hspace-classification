{-# OPTIONS --safe #-}
module Hopf.MilnorForwardDegrees where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm)
open import Cubical.Data.List.Base using (length)
open import Hopf.Dimensions using (pow2)
open import Hopf.MilnorForwardCoefficients using (Advance; doneA; keepA; riseA; target; costA)
open import Hopf.MilnorDyadicDegrees using (powerSum)

remain : ∀ {cs} → Advance cs → ℕ
remain doneA = 0
remain (keepA c s) = pow2 c + remain s
remain (riseA c s) = remain s

private
  switch : ∀ a b c → a + (b + c) ≡ b + (a + c)
  switch a b c = +-assoc a b c ∙ cong (_+ c) (+-comm a b) ∙ sym (+-assoc b a c)

  shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle a b c d = sym (+-assoc a b (c + d))
    ∙ cong (a +_) (switch b c d) ∙ +-assoc a c (b + d)

remain-cost : ∀ {cs} (s : Advance cs) → remain s + costA s ≡ powerSum cs
remain-cost doneA = refl
remain-cost (keepA c s) = sym (+-assoc (pow2 c) (remain s) (costA s))
  ∙ cong (pow2 c +_) (remain-cost s)
remain-cost (riseA c s) = switch (remain s) (pow2 c) (costA s)
  ∙ cong (pow2 c +_) (remain-cost s)

target-degree : ∀ {cs} (s : Advance cs) → powerSum (target s) ≡ powerSum cs + costA s
target-degree doneA = refl
target-degree {cs = c Cubical.Data.List.Base.∷ cs} (keepA c s) =
  cong (pow2 c +_) (target-degree s) ∙ +-assoc (pow2 c) (powerSum cs) (costA s)
target-degree {cs = c Cubical.Data.List.Base.∷ cs} (riseA c s) =
  cong ((pow2 c + pow2 c) +_) (target-degree s)
  ∙ shuffle (pow2 c) (pow2 c) (powerSum cs) (costA s)

target-length : ∀ {cs} (s : Advance cs) → length (target s) ≡ length cs
target-length doneA = refl
target-length (keepA c s) = cong suc (target-length s)
target-length (riseA c s) = cong suc (target-length s)
