{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongUpperComparisons where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivCong)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; _+_)
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionWhiteheadLongUpperCorner as Upper

module At (A : Type) (M N a b t : ℕ) where
  private
    module C = Cube.At A M N a b t
    module U = Upper.At A M N a b t
    module CL = Cube.At A M N (t + a) b t
    module CR = Cube.At A M N a (t + b) t

  forget : {D : Pointed₀} (h : ℕ)
    → (D →∙ C.P.Target.space∙ h) → D →∙ C.Z
  forget h (f , p) = (λ d → fst (f d)) , cong fst p

  -- The corner is transported together with its chosen face and its
  -- actual ordinary projection paths.  Transporting only its maps would
  -- discard data needed to compare relative pairings.
  record Corner (D : Pointed₀) (edge : C.U.Domain →∙ D)
    (ordinary : D →∙ C.Z) (h : ℕ) : Type where
    field
      lower : D →∙ C.P.Target.space∙ h
      upper : C.U.Domain →∙ C.P.Target.space∙ (t + h)
      face : Long.At.strict-down C.U.Domain C.Z h t ∘∙ upper
        ≡ lower ∘∙ edge
      lower-projects : forget h lower ≡ ordinary
      upper-projects : forget (t + h) upper ≡ C.U.ordinary

  left-shifted : Corner C.V.Domain C.av C.V.ordinary ((t + a) + b)
  Corner.lower left-shifted = CL.μ₀₀
  Corner.upper left-shifted = CL.μ₀₁
  Corner.face left-shifted = CL.e₀₁
  Corner.lower-projects left-shifted = CL.P.projects
  Corner.upper-projects left-shifted = CL.right-projects

  right-shifted : Corner C.W.Domain C.bh C.W.ordinary (a + (t + b))
  Corner.lower right-shifted = CR.μ₀₀
  Corner.upper right-shifted = CR.μ₁₀
  Corner.face right-shifted = CR.e₁₀
  Corner.lower-projects right-shifted = CR.P.projects
  Corner.upper-projects right-shifted = CR.left-projects

  left : Corner C.V.Domain C.av C.V.ordinary (t + C.c)
  left = subst (Corner C.V.Domain C.av C.V.ordinary) C.left-degree left-shifted

  right : Corner C.W.Domain C.bh C.W.ordinary (t + C.c)
  right = subst (Corner C.W.Domain C.bh C.W.ordinary) C.right-degree right-shifted

  module Left = Corner left
  module Right = Corner right

  opaque
    left-lower-data : Path (fiber (forget (t + C.c)) C.V.ordinary)
      (C.μ₁₀ , C.left-projects) (Left.lower , Left.lower-projects)
    left-lower-data = isContr→isProp (C.LeftLift.unique-lift C.V.ordinary) _ _

    right-lower-data : Path (fiber (forget (t + C.c)) C.W.ordinary)
      (C.μ₀₁ , C.right-projects) (Right.lower , Right.lower-projects)
    right-lower-data = isContr→isProp (C.RightLift.unique-lift C.W.ordinary) _ _

  left-lower : C.μ₁₀ ≡ Left.lower
  left-lower = cong fst left-lower-data

  right-lower : C.μ₀₁ ≡ Right.lower
  right-lower = cong fst right-lower-data

  left-face-path : U.r ∘∙ U.μ₁₁ ≡ U.r ∘∙ Left.upper
  left-face-path = U.e₁₁v
    ∙ (cong (_∘∙ C.av) left-lower ∙ sym Left.face)

  right-face-path : U.r ∘∙ U.μ₁₁ ≡ U.r ∘∙ Right.upper
  right-face-path = U.e₁₁h
    ∙ (cong (_∘∙ C.bh) right-lower ∙ sym Right.face)

  -- These upper comparisons preserve the exact transition face.  We do
  -- not identify them with a separately chosen ordinary-fiber path.
  left-upper-data : fiber
    (cong {x = U.μ₁₁} {y = Left.upper} (fst U.post)) left-face-path
  left-upper-data = fst (equiv-proof (isEquivCong U.post) left-face-path)

  right-upper-data : fiber
    (cong {x = U.μ₁₁} {y = Right.upper} (fst U.post)) right-face-path
  right-upper-data = fst (equiv-proof (isEquivCong U.post) right-face-path)

  left-upper : U.μ₁₁ ≡ Left.upper
  left-upper = fst left-upper-data

  right-upper : U.μ₁₁ ≡ Right.upper
  right-upper = fst right-upper-data

  left-upper-face : cong (U.r ∘∙_) left-upper ≡ left-face-path
  left-upper-face = snd left-upper-data

  right-upper-face : cong (U.r ∘∙_) right-upper ≡ right-face-path
  right-upper-face = snd right-upper-data
