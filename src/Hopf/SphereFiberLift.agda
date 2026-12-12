module Hopf.SphereFiberLift where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import Hopf.BoundedKunnethEvaluation using (fund)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.SquareStability using (sqClass)
import Hopf.PrimaryFiber as S
import Hopf.SuspendedDetectorLift as Lift

opaque
  above-sphere : (a r : ℕ) → 1 ≤ a → 0 < r
    → (x : S.H (a + r) (S₊ a)) → x ≡ zeroH (a + r)
  above-sphere zero r bad pos = Empty.rec (¬-<-zero bad)
  above-sphere (suc a) zero pos bad = Empty.rec (¬-<-zero bad)
  above-sphere (suc a) (suc r) pos rp x = isContr→isProp
    (subst (λ n → isContr (S.H n (S₊ (suc a))))
      (+-comm (suc r) (suc a)) (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 a r)) x (zeroH (suc a + suc r))

module At (j a : ℕ) (positive : 1 ≤ a) where
  module Build = Lift.At j a positive (S₊∙ a)

  Lift : Type
  Lift = Build.PointedLift ST.∣ fund a .fst ∣₂

  pointed : PT.∥ Lift ∥₁
  pointed = Build.pointed-lift ST.∣ fund a .fst ∣₂ λ l bound →
    above-sphere a (pow2 l) positive (pow2-positive l)
      (sqClass a (pow2 l) ST.∣ fund a .fst ∣₂)
