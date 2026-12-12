{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Sphere.MooreSqCofibre using (module CofibreRestriction)
open import Sphere.MooreSqSuspension using (sphere-double)
open import Sphere.WhiteheadSquareMoore using (M; M∙)
open import Sphere.WhiteheadSquareAxioms using (H; suspend-class)

Vanish : ℕ → Type₀ → Type₀
Vanish n Z = (x : H n Z) → x ≡ 0ₕ n

opaque
  sphere-below : (n k : ℕ) → Vanish (suc n) (S₊ (suc k + suc n))
  sphere-below n k x = isContr→isProp
    (isOfHLevelRetractFromIso 0
      (equivToIso (fst (Hⁿ[Sᵐ⁺ⁿ,G]≅0 ℤ/2 n k))) isContrUnit*) x (0ₕ (suc n))

  sphere-above : (n k : ℕ) → Vanish (suc k + suc n) (S₊ (suc n))
  sphere-above n k x = isContr→isProp (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 n k) x (0ₕ (suc k + suc n))

  unit-zero : (n : ℕ) → Vanish (suc n) Unit
  unit-zero n x = sym (snd (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} n) x)

module Cofibre {A B : Type₀} (f : A → B) where
  module V = MV ℤ/2 Unit B A (λ _ → tt) f
  module R = CofibreRestriction ℤ/2 f

  inclusion : B → cofib f
  inclusion = inr

  quotient : cofib f → Susp A
  quotient (inl _) = north
  quotient (inr _) = south
  quotient (push a j) = merid a j

  δ : (n : ℕ) → H n A → H (suc n) (cofib f)
  δ n = fst (V.d n)

  opaque
    quotient-suspension : (n : ℕ) (x : H n A)
      → coHomFun (suc n) quotient (suspend-class n x) ≡ δ n x
    quotient-suspension n = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ h → cong ST.∣_∣₂ (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a j) → refl }))

    restriction-surjective : (n : ℕ) → Vanish (suc n) A
      → isSurjective (coHomHom {G = ℤ/2} (suc n) inclusion)
    restriction-surjective n vanish x = PT.map
      (λ { (y , e) → y , sym (cong snd (R.restriction-shape n y)) ∙ cong snd e })
      (V.Ker-Δ⊂Im-i (suc n) (0ₕ (suc n) , x) (vanish _))

    restriction-equiv : (n : ℕ) → Vanish n A → Vanish (suc n) A
      → AbGroupEquiv (coHomGr (suc n) ℤ/2 (cofib f)) (coHomGr (suc n) ℤ/2 B)
    restriction-equiv n lower upper = BijectionIsoToGroupEquiv
      (bijIso (coHomHom {G = ℤ/2} (suc n) inr)
        (R.restriction-kernel-zero n lower) (restriction-surjective n upper))

    restriction-equiv-formula : (n : ℕ) (lower : Vanish n A) (upper : Vanish (suc n) A)
      (x : H (suc n) (cofib f))
      → fst (fst (restriction-equiv n lower upper)) x ≡ coHomFun (suc n) inclusion x
    restriction-equiv-formula n lower upper x = refl

    vanish : (n : ℕ) → Vanish n A → Vanish (suc n) B → Vanish (suc n) (cofib f)
    vanish n lower upper x = R.restriction-kernel-zero n lower x (upper _)

    δ-injective : (n : ℕ) → Vanish (suc n) B
      → isInjective (V.d (suc n))
    δ-injective n zeroB x p = PT.rec (ST.squash₂ _ _)
      (λ { ((a , b) , e) → sym e
        ∙ cong (fst (V.Δ (suc n))) (ΣPathP (unit-zero n a , zeroB b))
        ∙ IsGroupHom.pres1 (snd (V.Δ (suc n))) })
      (V.Ker-d⊂Im-Δ (suc n) x p)

    δ-surjective : (n : ℕ) → Vanish (suc n) B → isSurjective (V.d n)
    δ-surjective n zeroB x = V.Ker-i⊂Im-d n x
      (R.restriction-shape n x ∙ cong (0ₕ (suc n) ,_) (zeroB _))

    δ-equiv : (n : ℕ) → Vanish (suc n) B → Vanish (suc (suc n)) B
      → AbGroupEquiv (coHomGr (suc n) ℤ/2 A) (coHomGr (suc (suc n)) ℤ/2 (cofib f))
    δ-equiv n lower upper = BijectionIsoToGroupEquiv
      (bijIso (V.d (suc n)) (δ-injective n lower) (δ-surjective (suc n) upper))

    δ-equiv-formula : (n : ℕ) (lower : Vanish (suc n) B) (upper : Vanish (suc (suc n)) B)
      (x : H (suc n) A) → fst (fst (δ-equiv n lower upper)) x ≡ δ (suc n) x
    δ-equiv-formula n lower upper x = refl

-- The low-degree vanishings require no computation of the degree-two
-- action.  They follow from the two adjacent zero groups on S⁹.
opaque
  M9-H⁴ : Vanish 4 (M 8)
  M9-H⁴ = Cofibre.vanish (fst (sphere-double 8)) 3 (sphere-below 2 5) (sphere-below 3 4)

  M9-H⁵ : Vanish 5 (M 8)
  M9-H⁵ = Cofibre.vanish (fst (sphere-double 8)) 4 (sphere-below 3 4) (sphere-below 4 3)

  M9-H⁶ : Vanish 6 (M 8)
  M9-H⁶ = Cofibre.vanish (fst (sphere-double 8)) 5 (sphere-below 4 3) (sphere-below 5 2)

  M9-H⁷ : Vanish 7 (M 8)
  M9-H⁷ = Cofibre.vanish (fst (sphere-double 8)) 6 (sphere-below 5 2) (sphere-below 6 1)

  M9-H⁸ : Vanish 8 (M 8)
  M9-H⁸ = Cofibre.vanish (fst (sphere-double 8)) 7 (sphere-below 6 1) (sphere-below 7 0)

module ThreeCell (g : M∙ 8 →∙ S₊∙ 6) where
  X : Type₀
  X = cofib (fst g)
  module C = Cofibre (fst g)

  opaque
    H⁶-restriction : AbGroupEquiv (coHomGr 6 ℤ/2 X) (coHomGr 6 ℤ/2 (S₊ 6))
    H⁶-restriction = C.restriction-equiv 5 M9-H⁵ M9-H⁶

    H⁶-restriction-formula : (x : H 6 X)
      → fst (fst H⁶-restriction) x ≡ coHomFun 6 C.inclusion x
    H⁶-restriction-formula = C.restriction-equiv-formula 5 M9-H⁵ M9-H⁶

    H⁷-zero : Vanish 7 X
    H⁷-zero = C.vanish 6 M9-H⁶ (sphere-above 5 0)

    H⁸-zero : Vanish 8 X
    H⁸-zero = C.vanish 7 M9-H⁷ (sphere-above 5 1)

    H⁹-zero : Vanish 9 X
    H⁹-zero = C.vanish 8 M9-H⁸ (sphere-above 5 2)

    H¹⁰-boundary : AbGroupEquiv (coHomGr 9 ℤ/2 (M 8)) (coHomGr 10 ℤ/2 X)
    H¹⁰-boundary = C.δ-equiv 8 (sphere-above 5 2) (sphere-above 5 3)

    H¹¹-boundary : AbGroupEquiv (coHomGr 10 ℤ/2 (M 8)) (coHomGr 11 ℤ/2 X)
    H¹¹-boundary = C.δ-equiv 9 (sphere-above 5 3) (sphere-above 5 4)
