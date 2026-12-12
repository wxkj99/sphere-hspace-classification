{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionPointedFiberAction as Action
import Hopf.StableRecognitionHomotopyProductActionMaps as Product
import Hopf.StableRecognitionLongRelativeLES as Identity

-- These are actual dependent sections of strict fibers.  Uniform
-- pointed maps and homotopies, rather than pointwise truncated facts,
-- are assembled before taking a homotopy group.
module At (B : Type) (A : B → Pointed₀) (C : B → Type)
  (f : (b : B) → typ (A b) → C b) where
  module Point (b : B) = Action.At (typ (A b)) (C b) (pt (A b)) (f b)
  private
    module D = Dependent.Map B A (λ b → Point.B∙ b) (λ b → f b , refl)
  module Section = Action.At ((b : B) → typ (A b)) ((b : B) → C b)
    (λ b → pt (A b)) (λ h b → f b (h b))

  homogeneous : ((b : B) → isHomogeneous (Point.F b))
    → isHomogeneous Section.F
  homogeneous h = subst isHomogeneous
    (sym (ua∙ (fst D.pointwise) (snd D.pointwise))) (isHomogeneousPi h)

  module Maps (X : Pointed₀) where
    module M = Section.Maps X

    assemble : ((b : B) → X →∙ Point.F b) → X →∙ Section.F
    fst (assemble h) x = (λ b → fst (fst (h b) x)) ,
      (λ i b → snd (fst (h b) x) i)
    snd (assemble h) i = (λ b → fst (snd (h b) i)) ,
      (λ j b → snd (snd (h b) i) j)

    loops : ((b : B) → X →∙ Ω (Point.B∙ b)) → X →∙ Ω Section.B∙
    fst (loops h) x i b = fst (h b) x i
    snd (loops h) i j b = snd (h b) i j

    module Equation
      (left right : (b : B) → X →∙ Point.F b)
      (difference : (b : B) → X →∙ Ω (Point.B∙ b))
      (h : (b : B) → isHomogeneous (Point.F b))
      (value : (b : B) (x : typ X)
        → fst (Point.action b) (fst (left b) x , fst (difference b) x)
          ≡ fst (right b) x) where

      left-section right-section : X →∙ Section.F
      left-section = assemble left
      right-section = assemble right

      difference-section : X →∙ Ω Section.B∙
      difference-section = loops difference

      action-equation : Section.action ∘∙ M.pair left-section difference-section
        ≡ right-section
      action-equation = →∙Homogeneous≡ (homogeneous h)
        (funExt λ x → cong (Iso.inv D.pointwiseIso) (funExt λ b → value b x))

      module OnHomotopy (n : ℕ) where
        private
          module P = Product.At X Section.F (Ω Section.B∙) Section.F n
            Section.action (idfun∙ Section.F) Section.connect
            Section.left-axis Section.right-axis left-section difference-section
          module G = GroupStr (snd (πGr n Section.F))

        right-is-action : (x : fst (πGr n X))
          → fst (πHom n right-section) x
            ≡ G._·_ (fst (πHom n left-section) x)
              (fst (πHom n Section.connect) (fst (πHom n difference-section) x))
        right-is-action x = cong (λ h → fst (πHom n h) x) (sym action-equation)
          ∙ P.value x
          ∙ cong (λ z → G._·_ z
              (fst (πHom n Section.connect) (fst (πHom n difference-section) x)))
            (Identity.π-identity n Section.F (fst (πHom n left-section) x))

        boundary-difference : (x : fst (πGr n X))
          → fst (πHom n Section.connect) (fst (πHom n difference-section) x)
            ≡ G._·_ (G.inv (fst (πHom n left-section) x))
              (fst (πHom n right-section) x)
        boundary-difference x = sym (G.·IdL d)
          ∙ cong (G._· d) (sym (G.·InvL l))
          ∙ sym (G.·Assoc (G.inv l) l d)
          ∙ cong (G.inv l G.·_) (sym (right-is-action x))
          where
          l d : fst (πGr n Section.F)
          l = fst (πHom n left-section) x
          d = fst (πHom n Section.connect) (fst (πHom n difference-section) x)
