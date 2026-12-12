{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.FinitePresentation where

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
open import Cubical.Foundations.Prelude using (_,_)
open import Hopf.AdemPresentation using (Op)
open import Hopf.StableRecognition using (q)
open import Hopf.StableRecognitionIndices using (Adm)
open import Hopf.MilnorFiniteAdmissibles using (finiteAdm; discreteAdm)
open import Hopf.MilnorFiniteBoolean using (module Coordinates)
open import Hopf.StableRecognitionDetection using (module Detection)
open import Hopf.StableRecognitionSeparation using (module Reduction)
open import Hopf.StableRecognitionCoefficientSearch using (rows-from-nonzero)
open import Hopf.StableRecognitionNonzeroRows using (nonzero-rows)
open import Hopf.GeometricAdem using (from-master)
open import Hopf.GeometricAdemMaster using (master)

-- Use only the action on a finite product of RP∞'s: at m = n the
-- admissible columns already separate. No calculation of H*(K_n), and
-- no decision procedure for derivability of bounded Adem relations.
opaque
  finiteOp : (n : ℕ) → isFinOrd (Op n)
  finiteOp n = EquivPresIsFinOrd (q , Detection.admissible-basis (from-master master) n n separates)
    (Coordinates.Finite.finite (Adm n) (discreteAdm n) (finiteAdm n))
    where
    separates : Hopf.StableRecognitionDetection.MatrixSeparates n n
    separates = Reduction.separates n n (rows-from-nonzero n n (nonzero-rows n n ≤-refl))
