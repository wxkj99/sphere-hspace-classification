{-# OPTIONS --safe --cubical #-}
module Sphere.MooreSqInterchangeGeneric where

open import Cubical.Foundations.Prelude

-- A finite associativity/commutativity calculation, kept generic so the
-- checker never unfolds Eilenberg--MacLane cup products along the chain.
module _ (T₁ T₂ T₃ T₄ : Type₀)
  (c₁₁ : T₁ → T₁ → T₂) (c₁₂ : T₁ → T₂ → T₃)
  (c₂₁ : T₂ → T₁ → T₃) (c₂₂ : T₂ → T₂ → T₄) (c₃₁ : T₃ → T₁ → T₄)
  (assoc₁₁₁ : (u v w : T₁) → c₂₁ (c₁₁ u v) w ≡ c₁₂ u (c₁₁ v w))
  (assoc₂₁₁ : (b : T₂) (u v : T₁) → c₃₁ (c₂₁ b u) v ≡ c₂₂ b (c₁₁ u v))
  (comm₁₁ : (u v : T₁) → c₁₁ u v ≡ c₁₁ v u) where

  opaque
    square-interchange : (u v : T₁)
      → c₂₂ (c₁₁ u v) (c₁₁ u v) ≡ c₂₂ (c₁₁ u u) (c₁₁ v v)
    square-interchange u v = sym (assoc₂₁₁ (c₁₁ u v) u v)
      ∙ cong (λ t → c₃₁ t v)
          (assoc₁₁₁ u v u ∙ cong (c₁₂ u) (comm₁₁ v u) ∙ sym (assoc₁₁₁ u u v))
      ∙ assoc₂₁₁ (c₁₁ u u) v v
