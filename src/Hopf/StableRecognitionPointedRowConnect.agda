{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedRowConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Pointed.FunExt using (funExt∙⁻)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberPasting as Pasting
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary

-- Naturality for the actual row-map, with a full pointed square.
-- No identification of its inverse-equivalence point path is assumed.
module At (A B C D : Type) (a₀ : A) (c₀ : C)
  (f : A → B) (g : C → D)
  (u : (A , a₀) →∙ (C , c₀))
  (v : (B , f a₀) →∙ (D , g c₀))
  (face : (g , refl) ∘∙ u ≡ v ∘∙ (f , refl)) where

  module F = Boundary.Strict A B a₀ f
  module G = Boundary.Strict C D c₀ g

  square : Square.PointedSquare (A , a₀) (B , f a₀) (C , c₀) (D , g c₀)
  Square.PointedSquare.top square = f , refl
  Square.PointedSquare.bottom square = g , refl
  Square.PointedSquare.left square = u
  Square.PointedSquare.right square = v
  Square.PointedSquare.commutes square = face

  private
    e : g (fst u a₀) ≡ fst v (f a₀)
    e = λ i → fst (face i) a₀

    point-face : e ≡ cong g (snd u) ∙ sym (snd v)
    point-face = snd (funExt∙⁻ face)
      ∙ cong₂ _∙_ (sym (rUnit (cong g (snd u))))
          (cong sym (sym (lUnit (snd v))))

    path-relation : (p : f a₀ ≡ f a₀)
      → e ∙ (cong (fst v) p ∙ snd v)
        ≡ cong g (snd u) ∙ (sym (snd v) ∙∙ cong (fst v) p ∙∙ snd v)
    path-relation p = cong (_∙ (cong (fst v) p ∙ snd v)) point-face
      ∙ sym (assoc (cong g (snd u)) (sym (snd v)) (cong (fst v) p ∙ snd v))
      ∙ cong (cong g (snd u) ∙_)
          (sym (doubleCompPath≡compPath (sym (snd v)) (cong (fst v) p) (snd v)))

  value : (p : typ (Ω (B , f a₀)))
    → fst (Square.On.row-map square) (fst F.simple p)
      ≡ fst G.simple (fst (Ω→ v) p)
  value p = Pasting.fiber-path g (snd u) (path-relation p)

  pointed : isHomogeneous (fiber∙ G.arrow)
    → Square.On.row-map square ∘∙ F.simple ≡ G.simple ∘∙ Ω→ v
  pointed homogeneous = →∙Homogeneous≡ homogeneous (funExt value)
