{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberDifferenceHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionPointedFiberAction as Action
import Hopf.StableRecognitionPointedFiberLiftDifference as Difference
import Hopf.StableRecognitionHomotopyProductActionMaps as Product
import Hopf.StableRecognitionLongRelativeLES as Identity

-- The equation is proved in the integral homotopy group.  In
-- particular its first inverse is present before any characteristic
-- two page or coefficient group is considered.
module At (A B : Type) (a₀ : A) (f : A → B) (D : Pointed₀)
  (left right : D →∙ Action.At.F A B a₀ f)
  (projection : Action.At.Maps.forget A B a₀ f D left
    ≡ Action.At.Maps.forget A B a₀ f D right)
  (homogeneous : isHomogeneous (Action.At.F A B a₀ f)) (n : ℕ) where

  private
    module F = Action.At A B a₀ f
    module L = Difference.At A B a₀ f D left right projection
    module P = Product.At D F.F (Ω F.B∙) F.F n F.action
      (idfun∙ F.F) F.connect F.left-axis F.right-axis left L.difference
    module G = GroupStr (snd (πGr n F.F))

  difference = L.difference

  opaque
    right-is-action : (x : fst (πGr n D))
      → fst (πHom n right) x
        ≡ G._·_ (fst (πHom n left) x)
          (fst (πHom n F.connect) (fst (πHom n difference) x))
    right-is-action x =
      cong (λ h → fst (πHom n h) x) (sym (L.action-equation homogeneous))
      ∙ P.value x
      ∙ cong (λ z → G._·_ z
          (fst (πHom n F.connect) (fst (πHom n difference) x)))
        (Identity.π-identity n F.F (fst (πHom n left) x))

    boundary-difference : (x : fst (πGr n D))
      → fst (πHom n F.connect) (fst (πHom n difference) x)
        ≡ G._·_ (G.inv (fst (πHom n left) x)) (fst (πHom n right) x)
    boundary-difference x = sym (G.·IdL d)
      ∙ cong (G._· d) (sym (G.·InvL l))
      ∙ sym (G.·Assoc (G.inv l) l d)
      ∙ cong (G.inv l G.·_) (sym (right-is-action x))
      where
      l d : fst (πGr n F.F)
      l = fst (πHom n left) x
      d = fst (πHom n F.connect) (fst (πHom n difference) x)
