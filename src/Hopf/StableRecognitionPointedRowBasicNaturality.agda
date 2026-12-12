{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedRowBasicNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedRowConnect as Strict
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary

square : {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D)
  (u : A →∙ C) (v : B →∙ D) (face : g ∘∙ u ≡ v ∘∙ f)
  → Square.PointedSquare A B C D
Square.PointedSquare.top (square f g u v face) = f
Square.PointedSquare.bottom (square f g u v face) = g
Square.PointedSquare.left (square f g u v face) = u
Square.PointedSquare.right (square f g u v face) = v
Square.PointedSquare.commutes (square f g u v face) = face

Statement : {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) → Type
Statement {A} {B} {C} {D} f g =
  (u : A →∙ C) (v : B →∙ D) (face : g ∘∙ u ≡ v ∘∙ f) (p : typ (Ω B))
  → fst (Square.On.row-map (square f g u v face)) (fst (Boundary.basic f) p)
    ≡ fst (Boundary.basic g) (fst (Ω→ v) p)

-- Both arrow basepoint paths are generalized during induction.  The
-- full face, including its point two-cell, is transported with them.
-- Thus this is not a claim that the original arrows have refl points.
value : {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) → Statement f g
value {A} {B} {C} {D} = →∙J
  (λ b f → (g : C →∙ D) → Statement f g)
  (λ f → →∙J (λ d g → Statement (f , refl) g)
    (λ g u v face p →
      cong (fst (Square.On.row-map (square (f , refl) (g , refl) u v face)))
        (cong (λ h → fst h p) (Boundary.Strict.basic-normalization (typ A) (typ B) (pt A) f))
      ∙ Strict.At.value (typ A) (typ B) (typ C) (typ D) (pt A) (pt C) f g u v face p
      ∙ sym (cong (λ h → fst h (fst (Ω→ v) p))
        (Boundary.Strict.basic-normalization (typ C) (typ D) (pt C) g))))

module At {A B C D : Pointed₀} (S : Square.PointedSquare A B C D) where
  open Square.PointedSquare S

  natural-value : (p : typ (Ω B))
    → fst (Square.On.row-map S) (fst (Boundary.basic top) p)
      ≡ fst (Boundary.basic bottom) (fst (Ω→ right) p)
  natural-value = value top bottom left right commutes

  natural : isHomogeneous (fiber∙ bottom)
    → Square.On.row-map S ∘∙ Boundary.basic top
      ≡ Boundary.basic bottom ∘∙ Ω→ right
  natural homogeneous = →∙Homogeneous≡ homogeneous (funExt natural-value)

  after : {Z : Pointed₀} (h : fiber∙ bottom →∙ Z) (homogeneous : isHomogeneous Z)
    → h ∘∙ (Square.On.row-map S ∘∙ Boundary.basic top)
      ≡ h ∘∙ (Boundary.basic bottom ∘∙ Ω→ right)
  after h homogeneous = →∙Homogeneous≡ homogeneous
    (funExt λ p → cong (fst h) (natural-value p))
