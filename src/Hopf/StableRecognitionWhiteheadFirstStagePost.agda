{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadFirstStagePost where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedSquareComposition as Compose
import Hopf.StableRecognitionRelativeAssemblyAsRow as Assembly
import Hopf.StableRecognitionContractibleRowFubini as Fubini
import Hopf.StableRecognitionContractibleRowConnect as Connect
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionSmashFirstStageNormalized as Normal
import Hopf.StableRecognitionSmashFiberGeneratorNaturality as Generator
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Original
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low

-- Everything AFTER the first-variable source calculation is actual:
-- the last restriction, the original square transport, the original
-- target row square, and its original contractible-source collapse.
module At (A : Type) (M N a v u : ℕ) where
  private
    b = suc v
    t = suc u
    module O = Original.At A M N a b t
    module C = O.C
    module L = Low.At A M N a v u
    module S = O.S
    module D = S.RestrictSecond
    module F = Normal.At L.Upper (C.P.Right.space∙ (t + b))
      (typ L.Lower) (typ (C.P.Right.space∙ b)) (fst C.i) (fst C.j)
    module R = Assembly.At.WithInterchange L.Upper (C.P.Right.space∙ (t + b))
      (typ L.Lower) (typ (C.P.Right.space∙ b))
      (fst C.i) (fst C.j) C.δ O.commutes-agrees
    module R₀ = Square.PointedSquare R.row-square
    module P₁ = Compose.At D.Complete.square R₀.bottom R₀.left R₀.right R₀.commutes
    module P₂ = Compose.At P₁.composite C.Actual.Target.T.row-map
      C.Actual.upper C.Actual.lower-map C.Actual.row-square
    module P = Square.PointedSquare P₂.composite
    module T = Fubini.At P.top P.bottom P.left P.right P.commutes
      C.Actual.Target.identity-fiber-contractible
    module K = Connect.At P.top P.bottom P.left P.right P.commutes
      C.Actual.Target.identity-fiber-contractible
    module G = Generator.At L.Upper S.G.F (typ L.Lower)
      (typ (C.P.Right.space∙ b)) (fst C.i) (λ y → fst C.j (fst y))

  post : F.Intermediate →∙ Ω L.Target
  post = C.relative-target ∘∙ (≃∙map O.source-comparison ∘∙ D.map)

  lower-map : fiber∙ D.S.β →∙ L.Target
  lower-map = P.right

  private
    restrict-normalization : D.map ≡ Square.On.row-map D.Complete.square
    restrict-normalization = D.map-normalization D.Choices.canonical-choice

    post-value : (z : typ F.Intermediate) → fst post z ≡ fst T.original z
    post-value z = cong
        (λ h → fst C.relative-target (fst (≃∙map O.source-comparison) (fst h z)))
        restrict-normalization
      ∙ cong (fst C.relative-target) (R.value (fst (Square.On.row-map D.Complete.square) z))
      ∙ cong (λ w → fst (≃∙map C.Actual.Target.total-fiber-equivalence)
          (fst C.Actual.Total.map w)) (sym (P₁.value z))
      ∙ cong (fst (≃∙map C.Actual.Target.total-fiber-equivalence)) (sym (P₂.value z))

  basic-value : (p : typ (Ω (fiber∙ D.S.β)))
    → fst post (fst (Boundary.basic F.bottom) p) ≡ fst (Ω→ lower-map) p
  basic-value p = post-value (fst (Boundary.basic F.bottom) p) ∙ K.value p

  -- This is the original relative product, not a replacement.
  original : O.relative-pairing ≡ post ∘∙ F.pre-source
  original = O.Assemble.assembly-formula C.relative-target
    ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ z → cong (λ w → fst C.relative-target
        (fst (≃∙map O.source-comparison) w)) (F.factorization z))

  low-value : (x : typ L.Lower) (y : typ L.Layer)
    → fst lower-map (G.target x y (snd y)) ≡ fst L.low (inr (x , y))
  low-value x y = cong (fst C.Actual.lower-map)
      (ΣPathP (refl , sym (lUnit _) ∙ sym (rUnit _)))
    ∙ sym (L.generator x y)
