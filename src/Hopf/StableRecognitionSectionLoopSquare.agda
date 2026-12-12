{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSectionLoopSquare where

-- Assemble a specified family of pointed squares, retaining every
-- point two-cell.  The vertical arrows land in actual section loops.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionLocalLoopCoordinates as Sections

module At (B : Type) (A C A' C' : B → Pointed₀)
  (f : (b : B) → A b →∙ C b) (g : (b : B) → A' b →∙ C' b)
  (upper : (b : B) → A b →∙ Ω (A' b))
  (lower : (b : B) → C b →∙ Ω (C' b))
  (face : (b : B) → Ω→ (g b) ∘∙ upper b ≡ lower b ∘∙ f b) where
  private
    module S = Sections.Sections B

  source : Πᵘ∙ B A →∙ Πᵘ∙ B C
  source = S.map f

  target : Πᵘ∙ B A' →∙ Πᵘ∙ B C'
  target = S.map g

  up : Πᵘ∙ B A →∙ Ω (Πᵘ∙ B A')
  fst up x i b = fst (upper b) (x b) i
  snd up j i b = snd (upper b) j i

  down : Πᵘ∙ B C →∙ Ω (Πᵘ∙ B C')
  fst down x i b = fst (lower b) (x b) i
  snd down j i b = snd (lower b) j i

  assembled : Ω→ target ∘∙ up ≡ down ∘∙ source
  fst (assembled i) x j b = fst (face b i) (x b) j
  snd (assembled i) j k b = snd (face b i) j k
