{-# OPTIONS --safe #-}
module Hopf.MilnorTriangularPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Hopf.StableRecognitionIndices using (Adm)
open import Hopf.MilnorDyadicTrajectories using (parityCoefficient)
open import Hopf.MilnorAdmissibleTargets
open import Hopf.MilnorWordOrder

module Padded (m n : ℕ) where
  module O = AdmissibleOrder n
  module M = O.Matrix
    (λ I J → parityCoefficient (I .fst) (padded m (J .fst)))
    (λ I → padded-diagonal m (I .fst) (I .snd .fst))
    (λ I J → padded-above-zero m (J .fst) (J .snd .fst) (I .fst))
  open M public

module Unpadded (n : ℕ) where
  module O = AdmissibleOrder n
  module M = O.Matrix
    (λ I J → parityCoefficient (I .fst) (targets (J .fst)))
    (λ I → targets-diagonal (I .fst) (I .snd .fst))
    (λ I J → targets-above-zero (J .fst) (J .snd .fst) (I .fst))
  open M public

module Transpose (n : ℕ) where
  module O = OppositeOrder n
  module M = O.Matrix
    (λ I J → parityCoefficient (J .fst) (targets (I .fst)))
    (λ I → targets-diagonal (I .fst) (I .snd .fst))
    (λ I J → targets-above-zero (I .fst) (I .snd .fst) (J .fst))
  open M public
