{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM11 where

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

  open Paths.Constant f uH 11
    (SqH 11 0 (11 , refl) (SqH 6 5 (1 , refl) x))
    public renaming (vector to innerVec5-0 ; path to innerPath5-0)

  open Paths.Step f uH 11 innerVec5-0
    (SqH 11 1 (10 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 0 b₅)) innerPath5-0
    public renaming (vector to innerVec5-1 ; path to innerPath5-1)

  open Paths.Step f uH 12 innerVec5-1
    (SqH 11 2 (9 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 1 b₅)) innerPath5-1
    public renaming (vector to innerVec5-2 ; path to innerPath5-2)

  open Paths.Step f uH 13 innerVec5-2
    (SqH 11 3 (8 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 2 b₅)) innerPath5-2
    public renaming (vector to innerVec5-3 ; path to innerPath5-3)

  open Paths.Step f uH 14 innerVec5-3
    (SqH 11 4 (7 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 3 b₅)) innerPath5-3
    public renaming (vector to innerVec5-4 ; path to innerPath5-4)

  open Paths.Step f uH 15 innerVec5-4
    (SqH 11 5 (6 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 4 b₅)) innerPath5-4
    public renaming (vector to innerVec5-5 ; path to innerPath5-5)

  open Paths.Step f uH 16 innerVec5-5
    (SqH 11 6 (5 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 5 b₅)) innerPath5-5
    public renaming (vector to innerVec5-6 ; path to innerPath5-6)

  open Paths.Step f uH 17 innerVec5-6
    (SqH 11 7 (4 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 6 b₅)) innerPath5-6
    public renaming (vector to innerVec5-7 ; path to innerPath5-7)

  open Paths.Step f uH 18 innerVec5-7
    (SqH 11 8 (3 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 7 b₅)) innerPath5-7
    public renaming (vector to innerVec5-8 ; path to innerPath5-8)

  open Paths.Step f uH 19 innerVec5-8
    (SqH 11 9 (2 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 8 b₅)) innerPath5-8
    public renaming (vector to innerVec5-9 ; path to innerPath5-9)

  open Paths.Step f uH 20 innerVec5-9
    (SqH 11 10 (1 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 9 b₅)) innerPath5-9
    public renaming (vector to innerVec5-10 ; path to innerPath5-10)

  open Paths.Step f uH 21 innerVec5-10
    (SqH 11 11 (0 , refl) (SqH 6 5 (1 , refl) x))
    (C.interpret (squarePolynomial 11 10 b₅)) innerPath5-10
    public renaming (vector to innerVec5-11 ; path to innerPath5-11)

  opaque
    innerExpansion5 : T 11 (pullH 11 snd (SqH 6 5 (1 , refl) x)) ≡ C.interpret E₅
    innerExpansion5 = T-natural 11 snd (SqH 6 5 (1 , refl) x)
      ∙ cong (pullH 22 keepU) (E.expansion11 (SqH 6 5 (1 , refl) x))
      ∙ pull-eval keepU 22 (E.squares11 (SqH 6 5 (1 , refl) x))
      ∙ innerPath5-11

