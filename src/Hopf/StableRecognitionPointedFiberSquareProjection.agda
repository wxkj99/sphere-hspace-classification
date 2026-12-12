{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedFiberSquareProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.FunExt using (funExt∙⁻)
open import Cubical.Foundations.GroupoidLaws
  using (cong-∙; assoc; lCancel; rCancel; lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-iso-snd)
import Hopf.StableRecognitionPointedFiberSquare as Square
open import Hopf.StableRecognitionFiberwiseIsoProjection using (sigma-retract-first)
import Hopf.StableRecognitionFiberChangeProjection as ChangeProjection

opaque
  change-back-first : {A B : Pointed₀} {f g : A →∙ B} (p : f ≡ g)
    → cong fst (snd (Square.change-fiber-back p)) ≡ refl
  change-back-first p = ChangeProjection.Change.inverse-point-first (funExt∙⁻ p)

  -- Spell out the same J as pre-fiber so its JRefl computation can be
  -- applied.  J at refl is a path computation, not a definitional rewrite.
  slide : {X Y : Type} (f : X → Y) {x y : X} {z : Y}
    (p : x ≡ y) (q : f y ≡ z)
    → Path (fiber f z) (x , cong f p ∙ q) (y , q)
  slide f {x} {z = z} = J
    (λ y p → (q : f y ≡ z) → Path (fiber f z) (x , cong f p ∙ q) (y , q))
    (λ q → ΣPathP (refl , sym (lUnit q)))

  slide-first : {X Y : Type} (f : X → Y) {x y : X} {z : Y}
    (p : x ≡ y) (q : f y ≡ z) → cong fst (slide f p q) ≡ p
  slide-first f {x} {z = z} = J
    (λ y p → (q : f y ≡ z) → cong fst (slide f p q) ≡ p)
    (λ q → cong (λ k → cong fst (k q))
      (JRefl (λ y p → (q : f y ≡ z)
        → Path (fiber f z) (x , cong f p ∙ q) (y , q))
        (λ q → ΣPathP (refl , sym (lUnit q)))))

  pre-point-first : {A C D : Pointed₀} (u : A →∙ C) (g : C →∙ D)
    → cong fst (snd (Square.pre-fiber u g)) ≡ snd u
  pre-point-first u g = slide-first (fst g) (snd u) (snd g)

module On {A B C D : Pointed₀} (S : Square.PointedSquare A B C D) where
  open Square.PointedSquare S
  module R = Square.On S

  opaque
    row-point-first : cong fst (snd R.row-map) ≡ snd left
    row-point-first =
      cong-∙ fst
        (cong (fst (Square.pre-fiber left bottom))
          (snd (Square.change-fiber-back commutes ∘∙ Square.post-fiber top right)))
        (snd (Square.pre-fiber left bottom))
      ∙ cong₂ _∙_
        (cong (cong (fst left))
          (cong-∙ fst
            (cong (fst (Square.change-fiber-back commutes))
              (snd (Square.post-fiber top right)))
            (snd (Square.change-fiber-back commutes))
           ∙ cong (refl ∙_) (change-back-first commutes)
           ∙ sym (lUnit refl)))
        (pre-point-first left bottom)
      ∙ sym (lUnit (snd left))
