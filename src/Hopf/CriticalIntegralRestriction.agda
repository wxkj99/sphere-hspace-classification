{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.CriticalIntegralDescent as Tower
import Hopf.CriticalIntegralRestrictionLinear as Rows
import Hopf.CriticalIntegralInitialRestriction as Initial
import Hopf.CriticalIntegralFiberInclusion as Fiber
import Hopf.CriticalHeightCoefficientTotal as Total
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.PrimaryFiber as S
open import Hopf.LoopingAction using (τ)

open import Hopf.CriticalIntegralStrongDescent public using (Strong; descents)
open import Hopf.CriticalIntegralRestrictionChain using (Chain; done; next; run; preserves)

module Chosen (D : Tower.Descent) (strong : Strong D) where
  open Tower.Descent D
  private
    c₃ : Maps.Compatible 3 e₃
    c₃ = fst strong
    c₄ : Maps.Compatible 4 e₄
    c₄ = fst (snd strong)
    c₅ : Maps.Compatible 5 e₅
    c₅ = fst (snd (snd strong))
    c₆ : Maps.Compatible 6 e₆
    c₆ = fst (snd (snd (snd strong)))
    c₇ : Maps.Compatible 7 e₇
    c₇ = fst (snd (snd (snd (snd strong))))
    c₈ : Maps.Compatible 8 e₈
    c₈ = fst (snd (snd (snd (snd (snd strong)))))
    c₉ : Maps.Compatible 9 e₉
    c₉ = fst (snd (snd (snd (snd (snd (snd strong))))))
    c₁₀ : Maps.Compatible 10 e₁₀
    c₁₀ = fst (snd (snd (snd (snd (snd (snd (snd strong)))))))
    c₁₁ : Maps.Compatible 11 e₁₁
    c₁₁ = snd (snd (snd (snd (snd (snd (snd (snd strong)))))))

  chain : Chain 3 12
  chain = next e₃ c₃ (next e₄ c₄ (next e₅ c₅ (next e₆ c₆
    (next e₇ c₇ (next e₈ c₈ (next e₉ c₉ (next e₁₀ c₁₀ (next e₁₁ c₁₁ (done 12)))))))))

  module Value (h : Integral.Null) (p : Aux.Psi.Extension) where
    top : S.H 16 (typ (Loop.Space 12))
    top = S.pull 16 (Integral.into h) (fst p)
    c : S.H 7 (typ (Loop.Space 3))
    c = Tower.Chosen.descend D top
    v : S.H 6 (typ Tower.G)
    v = τ (Loop.Space 3) 6 c

    opaque
      column-restriction : Rows.map (Maps.include 3) (Total.On.embed (typ (Loop.Space 3)) c)
        ≡ Rows.lower (Maps.Column 3) (Rows.Row.value 3)
      column-restriction = preserves chain (Total.On.embed (typ (Loop.Space 12)) top)
        (Initial.restriction h p)

      restriction : S.pull 6 Fiber.fiber v ≡ Fiber.value
      restriction = Fiber.restriction c column-restriction
