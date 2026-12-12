{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionCycleProductPageFormula where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Functions.Surjection using (isSurjection)
open import Hopf.StableRecognitionBilinear
import Hopf.StableRecognitionSurjectiveDescent as Cover

-- Recover the current Z-page formula from the actual long formula.
-- Both eliminations have propositional targets; no representative is
-- chosen. This lets the induction store only its long representative.
module At {ℓ : Level} {R : Ring ℓ}
  {A B C ZA ZB ZC EA EB EC : LeftModule R ℓ}
  (u : LeftModuleHom A ZA) (onto-u : isSurjection (fst u))
  (v : LeftModuleHom B ZB) (onto-v : isSurjection (fst v))
  (w : LeftModuleHom C ZC)
  (qa : LeftModuleHom ZA EA) (qb : LeftModuleHom ZB EB)
  (qc : LeftModuleHom ZC EC)
  (raw : Bilinear A B C) (cycles : Bilinear ZA ZB ZC) (page : Bilinear EA EB EC)
  (cycles-representatives : ∀ x y → Bilinear.value cycles (fst u x) (fst v y)
    ≡ fst w (Bilinear.value raw x y))
  (page-representatives : ∀ x y → fst qc (fst w (Bilinear.value raw x y))
    ≡ Bilinear.value page (fst qa (fst u x)) (fst qb (fst v y))) where
  private
    module U = Cover.Cover u onto-u
    module V = Cover.Cover v onto-v
    module T = LeftModuleStr (snd EC)

  formula : ∀ x y → fst qc (Bilinear.value cycles x y)
    ≡ Bilinear.value page (fst qa x) (fst qb y)
  formula = U.elimProp (λ _ → isPropΠ (λ _ → T.is-set _ _))
    (λ x → V.elimProp (λ _ → T.is-set _ _)
      (λ y → cong (fst qc) (cycles-representatives x y) ∙ page-representatives x y))
