{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalBockstein where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (H)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.SquareStability using (sqClass)
import Hopf.IntegerNextCohomology as Integral
import Hopf.CriticalBaseIntegral as Base

-- In the relevant range the whole target cohomology group vanishes.
-- Apply that checked fact to the specified mod-two reduction and Sq¹.
opaque
  bockstein : Base.Bockstein
  bockstein n positive = at-plus (sqClass n 1 ST.∣ Base.reduction n ∣₂)
    where
    at-plus : (x : H (n + 1) (Integral.K n)) → x ≡ zeroH (n + 1)
    at-plus = subst (λ d → (x : H d (Integral.K n)) → x ≡ zeroH d)
      (sym (+-comm n 1)) (Integral.vanishes n positive)
