{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeUpperBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
  using (cong-∙; lUnit; rUnit; lCancel; symDistr; assoc)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedFiberSquareProjection as Projection
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint
import Hopf.StableRecognitionFiberPasting as Pasting
import Hopf.StableRecognitionPointedFiberAction as Action
import Hopf.StableRecognitionPointedFiberLiftDifference as Difference
import Hopf.StableRecognitionFiberDifferenceHomotopy as Homotopy
import Hopf.StableRecognitionPointedLoopNormalization as Normalize

private
  cancel-common : {X : Type} {x y z w : X}
    (e : x ≡ y) (p : y ≡ z) (h : y ≡ w) (q : w ≡ z)
    → sym (e ∙ p) ∙ ((e ∙ h) ∙ q) ≡ sym p ∙ (h ∙ q)
  cancel-common e p h q = cong (_∙ ((e ∙ h) ∙ q)) (symDistr e p)
    ∙ sym (assoc (sym p) (sym e) ((e ∙ h) ∙ q))
    ∙ cong (sym p ∙_)
      (cong (sym e ∙_) (sym (assoc e h q))
       ∙ assoc (sym e) e (h ∙ q)
       ∙ cong (_∙ (h ∙ q)) (lCancel e)
       ∙ sym (lUnit (h ∙ q)))

-- One actual upper map supplies both faces.  The second face is the
-- first face followed by the specified H; this identity is essential.
module At {U V W : Pointed₀} (A B : Type) (a₀ : A) (f : A → B)
  (av : U →∙ V) (bh : U →∙ W)
  (upper : U →∙ (A , a₀))
  (μ₁₀ : V →∙ (B , f a₀)) (μ₀₁ : W →∙ (B , f a₀))
  (face : (f , refl) ∘∙ upper ≡ μ₁₀ ∘∙ av)
  (H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh) where

  module F = Action.At A B a₀ f

  Domain : Pointed₀
  Domain = Joint.joint-maps (av , bh)

  module M = F.Maps Domain

  left-square : Square.PointedSquare U V F.A∙ F.B∙
  Square.PointedSquare.top left-square = av
  Square.PointedSquare.bottom left-square = f , refl
  Square.PointedSquare.left left-square = upper
  Square.PointedSquare.right left-square = μ₁₀
  Square.PointedSquare.commutes left-square = face

  right-square : Square.PointedSquare U W F.A∙ F.B∙
  Square.PointedSquare.top right-square = bh
  Square.PointedSquare.bottom right-square = f , refl
  Square.PointedSquare.left right-square = upper
  Square.PointedSquare.right right-square = μ₀₁
  Square.PointedSquare.commutes right-square = face ∙ H

  top : Domain →∙ fiber∙ av
  top = (λ z → fst z , fst (snd z)) , refl

  side : Domain →∙ fiber∙ bh
  side = (λ z → fst z , snd (snd z)) , refl

  left right : Domain →∙ F.F
  left = Square.On.row-map left-square ∘∙ top
  right = Square.On.row-map right-square ∘∙ side

  vertex : Domain →∙ F.A∙
  vertex = (λ z → fst upper (fst z)) , snd upper

  left-forget : M.forget left ≡ vertex
  left-forget = ΣPathP (refl ,
      cong-∙ fst refl (snd (Square.On.row-map left-square))
    ∙ sym (lUnit (cong fst (snd (Square.On.row-map left-square))))
    ∙ Projection.On.row-point-first left-square)

  right-forget : M.forget right ≡ vertex
  right-forget = ΣPathP (refl ,
      cong-∙ fst refl (snd (Square.On.row-map right-square))
    ∙ sym (lUnit (cong fst (snd (Square.On.row-map right-square))))
    ∙ Projection.On.row-point-first right-square)

  projection : M.forget left ≡ M.forget right
  projection = left-forget ∙ sym right-forget

  projection-static : (z : typ Domain)
    → (λ i → fst (projection i) z) ≡ refl
  projection-static z = cong-∙ (λ v → fst v z) left-forget (sym right-forget)
    ∙ sym (rUnit refl)

  module Diff = Difference.At A B a₀ f Domain left right projection

  raw-boundary : typ Domain → typ (Ω F.B∙)
  raw-boundary (z , p , q) = sym (Pasting.action μ₁₀ p)
    ∙ ((λ i → fst (H i) z) ∙ Pasting.action μ₀₁ q)

  difference-value : (z : typ Domain)
    → fst Diff.difference z ≡ raw-boundary z
  difference-value z@(u , p , q) = Diff.value z
    ∙ cong (λ v → sym (snd (fst left z))
        ∙ (cong f v ∙ snd (fst right z))) (projection-static z)
    ∙ cong (sym (snd (fst left z)) ∙_) (sym (lUnit (snd (fst right z))))
    ∙ cong (λ v → sym (snd (fst left z)) ∙ (v ∙ Pasting.action μ₀₁ q))
      (cong-∙ (λ v → fst v u) face H)
    ∙ cancel-common (λ i → fst (face i) u)
        (Pasting.action μ₁₀ p) (λ i → fst (H i) u) (Pasting.action μ₀₁ q)

  private
    module N = Normalize.At Domain F.B∙ raw-boundary

  boundary-map : Domain →∙ Ω F.B∙
  boundary-map = N.normalized

  normalized-difference : Diff.difference ≡ boundary-map
  normalized-difference = N.normalize Diff.difference (funExt difference-value)

  module OnHomotopy (homogeneous : isHomogeneous F.F) (n : ℕ) where
    private
      module Result = Homotopy.At A B a₀ f Domain left right projection homogeneous n
      module G = GroupStr (snd (πGr n F.F))

    boundary-difference : (x : fst (πGr n Domain))
      → fst (πHom n F.connect) (fst (πHom n boundary-map) x)
        ≡ G._·_ (G.inv (fst (πHom n left) x)) (fst (πHom n right) x)
    boundary-difference x = cong (fst (πHom n F.connect))
      (cong (λ h → fst (πHom n h) x) (sym normalized-difference))
      ∙ Result.boundary-difference x
