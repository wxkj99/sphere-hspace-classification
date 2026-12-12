{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionHomotopyProductAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω^→const)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionHomotopyProduct as Product
import Hopf.StableRecognitionFiberNaturality as Natural
import Hopf.StableRecognitionLongRelativeLES as Identity

opaque
  π-constant : (n : ℕ) (X Y : Pointed₀) (x : fst (πGr n X))
    → fst (πHom n (const∙ X Y)) x ≡ GroupStr.1g (snd (πGr n Y))
  π-constant n X Y = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (Ω^→const (suc n))) p))

module At (X Y : Pointed₀) (n : ℕ) where
  private
    module P = Product.At X Y n
    module GX = GroupStr (snd (πGr n X))
    module GY = GroupStr (snd (πGr n Y))
    module GP = GroupStr (snd P.Source)

  opaque
    first-left : (x : fst (πGr n X))
      → fst (πHom n P.first) (fst (πHom n P.left) x) ≡ x
    first-left x = sym (Natural.π-compose n P.first P.left x)
      ∙ cong (λ (f : X →∙ X) → fst (πHom n f) x) (ΣPathP (refl , sym (rUnit refl)))
      ∙ Identity.π-identity n X x

    first-right : (y : fst (πGr n Y))
      → fst (πHom n P.first) (fst (πHom n P.right) y) ≡ GX.1g
    first-right y = sym (Natural.π-compose n P.first P.right y)
      ∙ cong (λ (f : Y →∙ X) → fst (πHom n f) y) (ΣPathP (refl , sym (rUnit refl)))
      ∙ π-constant n Y X y

    second-left : (x : fst (πGr n X))
      → fst (πHom n P.second) (fst (πHom n P.left) x) ≡ GY.1g
    second-left x = sym (Natural.π-compose n P.second P.left x)
      ∙ cong (λ (f : X →∙ Y) → fst (πHom n f) x) (ΣPathP (refl , sym (rUnit refl)))
      ∙ π-constant n X Y x

    second-right : (y : fst (πGr n Y))
      → fst (πHom n P.second) (fst (πHom n P.right) y) ≡ y
    second-right y = sym (Natural.π-compose n P.second P.right y)
      ∙ cong (λ (f : Y →∙ Y) → fst (πHom n f) y) (ΣPathP (refl , sym (rUnit refl)))
      ∙ Identity.π-identity n Y y

    decomposition : (z : fst P.Source)
      → z ≡ GP._·_ (fst (πHom n P.left) (fst (πHom n P.first) z))
          (fst (πHom n P.right) (fst (πHom n P.second) z))
    decomposition z = P.joint-injective z _
      (sym (IsGroupHom.pres· (snd (πHom n P.first)) _ _
        ∙ cong₂ GX._·_ (first-left _) (first-right _) ∙ GX.·IdR _))
      (sym (IsGroupHom.pres· (snd (πHom n P.second)) _ _
        ∙ cong₂ GY._·_ (second-left _) (second-right _) ∙ GY.·IdL _))

  module On (Z : Pointed₀) (action : (X ×∙ Y) →∙ Z)
    (left : X →∙ Z) (right : Y →∙ Z)
    (left-axis : action ∘∙ P.left ≡ left)
    (right-axis : action ∘∙ P.right ≡ right) where
    private
      module GZ = GroupStr (snd (πGr n Z))

    opaque
      value : (z : fst P.Source)
        → fst (πHom n action) z
          ≡ GZ._·_ (fst (πHom n left) (fst (πHom n P.first) z))
              (fst (πHom n right) (fst (πHom n P.second) z))
      value z = cong (fst (πHom n action)) (decomposition z)
        ∙ IsGroupHom.pres· (snd (πHom n action)) _ _
        ∙ cong₂ GZ._·_
            (sym (Natural.π-compose n action P.left _)
             ∙ cong (λ f → fst (πHom n f) (fst (πHom n P.first) z)) left-axis)
            (sym (Natural.π-compose n action P.right _)
             ∙ cong (λ f → fst (πHom n f) (fst (πHom n P.second) z)) right-axis)

  module Action (action : (X ×∙ Y) →∙ X) (connect : Y →∙ X)
    (left-axis : action ∘∙ P.left ≡ idfun∙ X)
    (right-axis : action ∘∙ P.right ≡ connect) where
    private
      module Result = On X action (idfun∙ X) connect left-axis right-axis

    value : (z : fst P.Source)
      → fst (πHom n action) z
        ≡ GX._·_ (fst (πHom n P.first) z)
            (fst (πHom n connect) (fst (πHom n P.second) z))
    value z = Result.value z
      ∙ cong (λ x → GX._·_ x
          (fst (πHom n connect) (fst (πHom n P.second) z)))
          (Identity.π-identity n X (fst (πHom n P.first) z))
