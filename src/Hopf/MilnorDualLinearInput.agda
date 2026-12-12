{-# OPTIONS --safe --lossy-unification #-}
module Hopf.MilnorDualLinearInput where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.FinData.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2)
open import Hopf.RelationDefinitions using (total)
open import Hopf.RelationDual using (Dual; Closed; Primitive)
import Hopf.MilnorDualPolynomialInput as Input
import Hopf.MilnorPolynomialDualDescent as Descent
import Hopf.MilnorPolynomialLinearCoordinates as Coordinates
import Hopf.MilnorPolynomialLinearResidues as Residues
import Hopf.MilnorPolynomialMixedSupport as Support
import Hopf.MilnorPolynomialQuadraticKernel as Quadratic
import Hopf.MilnorZetaLinearAction as Action
import Hopf.MilnorZetaLinearPrimitive as Linear
import Hopf.MilnorZetaProfileInjection as Injection

-- This boundary consumes the second-order mixed-partial calculation.
-- The remaining potential, its finite support, and its interpretation
-- as a genuine Dual primitive are constructed by the checked modules.
module At (j d : ℕ) (f : Dual d) (closed : Closed (suc (suc j)) f) where
  module I = Input.At j d f closed
  module C = Coordinates.At I.row d
  module R = Residues.At I.row d
  module M = Support.At I.N
  module A = Action.At j d
  module L = Linear.At j d
  module K = Quadratic.At I.row d
  module D = Descent.At I.N

  opaque
    form : Fin (suc I.row) → C.P
    form = R.coefficients I.normal

    image : M.MixedZero I.row I.normal → A.O.profile (C.linear form) ≡ I.polynomial
    image mixed = cong A.O.profile (R.reconstruct I.normal mixed) ∙ I.normal-image

    closed-form : M.MixedZero I.row I.normal → C.closed-expression form ≡ C.z
    closed-form mixed = Injection.At.zero-kernel I.N (suc j) (C.closed-expression form)
      (sym (A.linear form) ∙ cong A.action (image mixed) ∙ I.at-row)

    polynomial-primitive : M.MixedZero I.row I.normal → PT.∥ L.Target I.polynomial ∥₁
    polynomial-primitive mixed = L.represent I.polynomial form (image mixed)
      (K.solve form (closed-form mixed))

    finish : (k : ℕ) (degree : d + pow2 I.row ≡ total k)
      → M.MixedZero I.row I.normal → Primitive k I.row d degree f
    finish k degree mixed = PT.rec PT.squash₁
      (λ { (q , low , exact) → D.from-polynomial k I.row d degree f I.polynomial q I.represents low exact })
      (polynomial-primitive mixed)
