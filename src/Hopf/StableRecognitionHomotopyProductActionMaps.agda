{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionHomotopyProductActionMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Hopf.StableRecognitionHomotopyProduct as Product
import Hopf.StableRecognitionHomotopyProductAction as Action
import Hopf.StableRecognitionFiberNaturality as Natural

module At (D X Y Z : Pointed₀) (n : ℕ)
  (action : (X ×∙ Y) →∙ Z) (left : X →∙ Z) (right : Y →∙ Z)
  (left-axis : action ∘∙ Product.At.left X Y n ≡ left)
  (right-axis : action ∘∙ Product.At.right X Y n ≡ right)
  (h : D →∙ X) (q : D →∙ Y) where
  private
    module P = Product.At X Y n
    module A = Action.At.On X Y n Z action left right left-axis right-axis
    module GZ = GroupStr (snd (πGr n Z))

  pair : D →∙ (X ×∙ Y)
  pair = Iso.inv (Product.pointed-product D X Y) (h , q)

  first-pair : P.first ∘∙ pair ≡ h
  first-pair = ΣPathP (refl , sym (rUnit (snd h)))

  second-pair : P.second ∘∙ pair ≡ q
  second-pair = ΣPathP (refl , sym (rUnit (snd q)))

  opaque
    first : (x : fst (πGr n D))
      → fst (πHom n P.first) (fst (πHom n pair) x) ≡ fst (πHom n h) x
    first x = sym (Natural.π-compose n P.first pair x)
      ∙ cong (λ f → fst (πHom n f) x) first-pair

    second : (x : fst (πGr n D))
      → fst (πHom n P.second) (fst (πHom n pair) x) ≡ fst (πHom n q) x
    second x = sym (Natural.π-compose n P.second pair x)
      ∙ cong (λ f → fst (πHom n f) x) second-pair

    value : (x : fst (πGr n D))
      → fst (πHom n (action ∘∙ pair)) x
        ≡ GZ._·_ (fst (πHom n left) (fst (πHom n h) x))
            (fst (πHom n right) (fst (πHom n q) x))
    value x = Natural.π-compose n action pair x
      ∙ A.value (fst (πHom n pair) x)
      ∙ cong₂ GZ._·_ (cong (fst (πHom n left)) (first x))
          (cong (fst (πHom n right)) (second x))
