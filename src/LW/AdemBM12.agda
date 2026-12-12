{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM12 where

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

  open Paths.Constant f uH 12
    (SqH 12 0 (12 , refl) (SqH 6 6 (0 , refl) x))
    public renaming (vector to innerVec6-0 ; path to innerPath6-0)

  open Paths.Step f uH 12 innerVec6-0
    (SqH 12 1 (11 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 0 b₆)) innerPath6-0
    public renaming (vector to innerVec6-1 ; path to innerPath6-1)

  open Paths.Step f uH 13 innerVec6-1
    (SqH 12 2 (10 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 1 b₆)) innerPath6-1
    public renaming (vector to innerVec6-2 ; path to innerPath6-2)

  open Paths.Step f uH 14 innerVec6-2
    (SqH 12 3 (9 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 2 b₆)) innerPath6-2
    public renaming (vector to innerVec6-3 ; path to innerPath6-3)

  open Paths.Step f uH 15 innerVec6-3
    (SqH 12 4 (8 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 3 b₆)) innerPath6-3
    public renaming (vector to innerVec6-4 ; path to innerPath6-4)

  open Paths.Step f uH 16 innerVec6-4
    (SqH 12 5 (7 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 4 b₆)) innerPath6-4
    public renaming (vector to innerVec6-5 ; path to innerPath6-5)

  open Paths.Step f uH 17 innerVec6-5
    (SqH 12 6 (6 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 5 b₆)) innerPath6-5
    public renaming (vector to innerVec6-6 ; path to innerPath6-6)

  open Paths.Step f uH 18 innerVec6-6
    (SqH 12 7 (5 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 6 b₆)) innerPath6-6
    public renaming (vector to innerVec6-7 ; path to innerPath6-7)

  open Paths.Step f uH 19 innerVec6-7
    (SqH 12 8 (4 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 7 b₆)) innerPath6-7
    public renaming (vector to innerVec6-8 ; path to innerPath6-8)

  open Paths.Step f uH 20 innerVec6-8
    (SqH 12 9 (3 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 8 b₆)) innerPath6-8
    public renaming (vector to innerVec6-9 ; path to innerPath6-9)

  open Paths.Step f uH 21 innerVec6-9
    (SqH 12 10 (2 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 9 b₆)) innerPath6-9
    public renaming (vector to innerVec6-10 ; path to innerPath6-10)

  open Paths.Step f uH 22 innerVec6-10
    (SqH 12 11 (1 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 10 b₆)) innerPath6-10
    public renaming (vector to innerVec6-11 ; path to innerPath6-11)

  open Paths.Step f uH 23 innerVec6-11
    (SqH 12 12 (0 , refl) (SqH 6 6 (0 , refl) x))
    (C.interpret (squarePolynomial 12 11 b₆)) innerPath6-11
    public renaming (vector to innerVec6-12 ; path to innerPath6-12)

  opaque
    innerExpansion6 : T 12 (pullH 12 snd (SqH 6 6 (0 , refl) x)) ≡ C.interpret E₆
    innerExpansion6 = T-natural 12 snd (SqH 6 6 (0 , refl) x)
      ∙ cong (pullH 24 keepU) (E.expansion12 (SqH 6 6 (0 , refl) x))
      ∙ pull-eval keepU 24 (E.squares12 (SqH 6 6 (0 , refl) x))
      ∙ innerPath6-12

