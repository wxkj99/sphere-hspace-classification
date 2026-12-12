{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Int using (abs)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant)
open import Sphere.LInput using (cofibre-suspension)
open import Sphere.NatLemmas using (+'-suc')
open import Sphere.WhiteheadSquareAxioms
open import Sphere.WhiteheadSquareMoore using (v)
open import Sphere.WhiteheadSquareStability

-- Cup-detection input to the three-cell argument.  The final module
-- proves it via an EM-only Hopf invariant and the checked splitting,
-- without assuming a multiplicative comparison of cohomology models.
OddHopfCupDetection : Type₀
OddHopfCupDetection = (f : S₊∙ 7 →∙ S₊∙ 4) → abs (HopfInvariant 2 f) ≡ 1
  → PT.∥ Σ[ x ∈ H 4 (cofib (fst f)) ]
      (_⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} x x ≡ 0ₕ 8 {G = ℤ/2} → ⊥) ∥₁

opaque
  double-suspension-cofibre : (f : S₊∙ 7 →∙ S₊∙ 4)
    → cofib (fst (v f)) ≃ Susp (Susp (cofib (fst f)))
  double-suspension-cofibre f = compEquiv
    (isoToEquiv (cofibre-suspension (suspFun (fst f))))
    (congSuspEquiv (isoToEquiv (cofibre-suspension (fst f))))

module Detection (ops : SqAxioms) where
  open SqAxioms ops
  open Laws ops
  open Stable ops

  opaque
    Sq⁴-suspend₄ : (Z : Pointed₀) (x : H 4 (typ Z))
      → Sq 5 4 (1 , refl) (suspend-class 4 x)
        ≡ suspend-class 8 (Sq 4 4 ≤-refl x)
    Sq⁴-suspend₄ Z x = Sq-proof 5 4 (1 , refl) (≤-trans ≤-refl (≤-suc ≤-refl)) _
      ∙ stable 3 4 ≤-refl Z x
      ∙ erase-degree-loop 9 (Susp (typ Z)) (+'-suc' 4 4) _

    Sq⁴-suspend₅ : (Z : Pointed₀) (x : H 5 (typ Z))
      → Sq 6 4 (2 , refl) (suspend-class 5 x)
        ≡ suspend-class 9 (Sq 5 4 (1 , refl) x)
    Sq⁴-suspend₅ Z x = Sq-proof 6 4 (2 , refl) (≤-trans (1 , refl) (≤-suc ≤-refl)) _
      ∙ stable 4 4 (1 , refl) Z x
      ∙ erase-degree-loop 10 (Susp (typ Z)) (+'-suc' 4 5) _

    double-suspension-detects : (Z : Pointed₀) (x : H 4 (typ Z))
      → (_⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} x x ≡ 0ₕ 8 {G = ℤ/2} → ⊥)
      → Sq 6 4 (2 , refl) (suspend-class 5 (suspend-class 4 x)) ≡ 0ₕ 10 {G = ℤ/2} → ⊥
    double-suspension-detects Z x nonzero p = nonzero
      (sym (top-at 4 x)
        ∙ suspend-reflects-zero 7 Z (Sq 4 4 ≤-refl x)
          (suspend-reflects-zero 8 (Susp∙ (typ Z)) (suspend-class 8 (Sq 4 4 ≤-refl x))
            (sym (cong (suspend-class 9) (Sq⁴-suspend₄ Z x))
              ∙ sym (Sq⁴-suspend₅ (Susp∙ (typ Z)) (suspend-class 4 x)) ∙ p)))

    odd-Hopf-detects-Sq⁴ : OddHopfCupDetection
      → (f : S₊∙ 7 →∙ S₊∙ 4) → abs (HopfInvariant 2 f) ≡ 1
      → PT.∥ Σ[ x ∈ H 6 (cofib (fst (v f))) ] (Sq 6 4 (2 , refl) x ≡ 0ₕ 10 {G = ℤ/2} → ⊥) ∥₁
    odd-Hopf-detects-Sq⁴ bridge f odd = PT.map
      (λ { (x , nz) →
        coHomFun 6 (fst (double-suspension-cofibre f)) (suspend-class 5 (suspend-class 4 x)) ,
        equiv-nonzero 6 4 10 (2 , refl) refl (double-suspension-cofibre f)
          (suspend-class 5 (suspend-class 4 x))
          (double-suspension-detects (cofib (fst f) , inl tt) x nz) })
      (bridge f odd)
