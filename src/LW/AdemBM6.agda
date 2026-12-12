{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM6 where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import LW.CohBase
open import LW.AdemHorner
open import LW.AdemFinite
open import LW.AdemParameters
open import LW.AdemExpansion
open import LW.AdemFinish

open import LW.AdemBMNatural using (T-natural)
open import LW.AdemBMCommon using (module Paths)

module Inner {ℓ : Level}
  (vanishing : Vanishing ℓ) (zeroOne : ZeroOne ℓ) (additivity : Additive ℓ)
  {W : Type ℓ} (x : H 6 W) where
  module E = Expansion vanishing zeroOne additivity
  module C = ForClass x
  f : RP × (RP × W) → W
  f z = snd (snd z)
  keepU : RP × (RP × W) → RP × W
  keepU z = fst z , snd (snd z)

  open Paths.Constant f uH 6
    (SqH 6 0 (6 , refl) (SqH 6 0 (6 , refl) x))
    public renaming (vector to innerVec0-0 ; path to innerPath0-0)

  open Paths.Step f uH 6 innerVec0-0
    (SqH 6 1 (5 , refl) (SqH 6 0 (6 , refl) x))
    (C.interpret (squarePolynomial 6 0 b₀)) innerPath0-0
    public renaming (vector to innerVec0-1 ; path to innerPath0-1)

  open Paths.Step f uH 7 innerVec0-1
    (SqH 6 2 (4 , refl) (SqH 6 0 (6 , refl) x))
    (C.interpret (squarePolynomial 6 1 b₀)) innerPath0-1
    public renaming (vector to innerVec0-2 ; path to innerPath0-2)

  open Paths.Step f uH 8 innerVec0-2
    (SqH 6 3 (3 , refl) (SqH 6 0 (6 , refl) x))
    (C.interpret (squarePolynomial 6 2 b₀)) innerPath0-2
    public renaming (vector to innerVec0-3 ; path to innerPath0-3)

  open Paths.Step f uH 9 innerVec0-3
    (SqH 6 4 (2 , refl) (SqH 6 0 (6 , refl) x))
    (C.interpret (squarePolynomial 6 3 b₀)) innerPath0-3
    public renaming (vector to innerVec0-4 ; path to innerPath0-4)

  open Paths.Step f uH 10 innerVec0-4
    (SqH 6 5 (1 , refl) (SqH 6 0 (6 , refl) x))
    (C.interpret (squarePolynomial 6 4 b₀)) innerPath0-4
    public renaming (vector to innerVec0-5 ; path to innerPath0-5)

  open Paths.Step f uH 11 innerVec0-5
    (SqH 6 6 (0 , refl) (SqH 6 0 (6 , refl) x))
    (C.interpret (squarePolynomial 6 5 b₀)) innerPath0-5
    public renaming (vector to innerVec0-6 ; path to innerPath0-6)

  opaque
    innerExpansion0 : T 6 (pullH 6 snd (SqH 6 0 (6 , refl) x)) ≡ C.interpret E₀
    innerExpansion0 = T-natural 6 snd (SqH 6 0 (6 , refl) x)
      ∙ cong (pullH 12 keepU) (E.expansion6 (SqH 6 0 (6 , refl) x))
      ∙ pull-eval keepU 12 (E.squares6 (SqH 6 0 (6 , refl) x))
      ∙ innerPath0-6

