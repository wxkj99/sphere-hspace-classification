{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM7 where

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

  open Paths.Constant f uH 7
    (SqH 7 0 (7 , refl) (SqH 6 1 (5 , refl) x))
    public renaming (vector to innerVec1-0 ; path to innerPath1-0)

  open Paths.Step f uH 7 innerVec1-0
    (SqH 7 1 (6 , refl) (SqH 6 1 (5 , refl) x))
    (C.interpret (squarePolynomial 7 0 b₁)) innerPath1-0
    public renaming (vector to innerVec1-1 ; path to innerPath1-1)

  open Paths.Step f uH 8 innerVec1-1
    (SqH 7 2 (5 , refl) (SqH 6 1 (5 , refl) x))
    (C.interpret (squarePolynomial 7 1 b₁)) innerPath1-1
    public renaming (vector to innerVec1-2 ; path to innerPath1-2)

  open Paths.Step f uH 9 innerVec1-2
    (SqH 7 3 (4 , refl) (SqH 6 1 (5 , refl) x))
    (C.interpret (squarePolynomial 7 2 b₁)) innerPath1-2
    public renaming (vector to innerVec1-3 ; path to innerPath1-3)

  open Paths.Step f uH 10 innerVec1-3
    (SqH 7 4 (3 , refl) (SqH 6 1 (5 , refl) x))
    (C.interpret (squarePolynomial 7 3 b₁)) innerPath1-3
    public renaming (vector to innerVec1-4 ; path to innerPath1-4)

  open Paths.Step f uH 11 innerVec1-4
    (SqH 7 5 (2 , refl) (SqH 6 1 (5 , refl) x))
    (C.interpret (squarePolynomial 7 4 b₁)) innerPath1-4
    public renaming (vector to innerVec1-5 ; path to innerPath1-5)

  open Paths.Step f uH 12 innerVec1-5
    (SqH 7 6 (1 , refl) (SqH 6 1 (5 , refl) x))
    (C.interpret (squarePolynomial 7 5 b₁)) innerPath1-5
    public renaming (vector to innerVec1-6 ; path to innerPath1-6)

  open Paths.Step f uH 13 innerVec1-6
    (SqH 7 7 (0 , refl) (SqH 6 1 (5 , refl) x))
    (C.interpret (squarePolynomial 7 6 b₁)) innerPath1-6
    public renaming (vector to innerVec1-7 ; path to innerPath1-7)

  opaque
    innerExpansion1 : T 7 (pullH 7 snd (SqH 6 1 (5 , refl) x)) ≡ C.interpret E₁
    innerExpansion1 = T-natural 7 snd (SqH 6 1 (5 , refl) x)
      ∙ cong (pullH 14 keepU) (E.expansion7 (SqH 6 1 (5 , refl) x))
      ∙ pull-eval keepU 14 (E.squares7 (SqH 6 1 (5 , refl) x))
      ∙ innerPath1-7

