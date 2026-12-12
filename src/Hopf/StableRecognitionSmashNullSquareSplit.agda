{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashNullSquareSplit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberSource as Smash
import Hopf.StableRecognitionRelativeSmashSource as Source

-- A path of pointed types carries its entire point coordinate.  The
-- inverse functor law is proved for the project's actual J-defined
-- equivalence, including its non-judgmental JRefl calibration.
inverse-map : {A B : Pointed₀} → A ≡ B → B →∙ A
inverse-map p = ≃∙map (invEquiv∙ (Square.pointed-path-equivalence p))

inverse-refl : (A : Pointed₀) → inverse-map (refl {x = A}) ≡ idfun∙ A
inverse-refl A = cong (λ e → ≃∙map (invEquiv∙ e))
    (JRefl (λ B _ → A ≃∙ B) (idEquiv (typ A) , refl))
  ∙ ΣPathP (refl , sym (rUnit refl))

inverse-composition : {A B C : Pointed₀} (p : A ≡ B) (q : B ≡ C)
  → inverse-map (p ∙ q) ≡ inverse-map p ∘∙ inverse-map q
inverse-composition {A} {B} {C} p q = J
  (λ B p → {C : Pointed₀} (q : B ≡ C)
    → inverse-map (p ∙ q) ≡ inverse-map p ∘∙ inverse-map q)
  (λ q → cong inverse-map (sym (lUnit q))
    ∙ sym (∘∙-idʳ (inverse-map q))
    ∙ cong (_∘∙ inverse-map q) (sym (inverse-refl A))) p {C} q

module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module S = Source.At A B X Y f g
  private
    module N = S.Null

  family : I → I → Square.PointedSquare
    N.Before.U N.Before.V N.Before.W N.Before.T
  family r s = Smash.StrictSquare.square S.F.F S.G.F X Y
    (λ x → snd x r) (λ y → snd y s)

  middle : Square.PointedSquare N.Before.U N.Before.V N.Before.W N.Before.T
  middle = family i0 i1

  first : N.Before.square ≡ middle
  first i = family i0 i

  second : middle ≡ N.After.square
  second i = family i i1

  -- This is an equality of paths of FULL pointed squares.  The
  -- interchange face and all pointed data are part of the type.
  diagonal-split : N.squares ≡ first ∙ second
  diagonal-split = cong fst
    (compPath-unique refl first second
      (N.squares , (λ j i → family (i ∧ j) i))
      (first ∙ second , compPath-filler first second))

  first-fibers : Square.On.total-fiber N.Before.square
    ≡ Square.On.total-fiber middle
  first-fibers = cong Square.On.total-fiber first

  second-fibers : Square.On.total-fiber middle
    ≡ Square.On.total-fiber N.After.square
  second-fibers = cong Square.On.total-fiber second

  fibers-split : cong Square.On.total-fiber N.squares
    ≡ first-fibers ∙ second-fibers
  fibers-split = cong (cong Square.On.total-fiber) diagonal-split
    ∙ cong-∙ Square.On.total-fiber first second

  right-back : Square.On.total-fiber middle →∙ Square.On.total-fiber N.Before.square
  right-back = inverse-map first-fibers

  left-back : Square.On.total-fiber N.After.square →∙ Square.On.total-fiber middle
  left-back = inverse-map second-fibers

  inverse-transport : ≃∙map (invEquiv∙ N.total-fibers)
    ≡ right-back ∘∙ left-back
  inverse-transport = cong (λ e → ≃∙map (invEquiv∙ e)) N.total-fibers-definition
    ∙ cong inverse-map fibers-split
    ∙ inverse-composition first-fibers second-fibers

  -- This is the ORIGINAL source null-stage, not a replacement source
  -- map whose fourth coordinate would still need a comparison.
  null-stage-split : S.null-stage
    ≡ right-back ∘∙ (left-back ∘∙ S.constant-stage)
  null-stage-split = cong (_∘∙ S.constant-stage) inverse-transport
    ∙ ∘∙-assoc right-back left-back S.constant-stage
