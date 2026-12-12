{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM10 where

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

  open Paths.Constant f uH 10
    (SqH 10 0 (10 , refl) (SqH 6 4 (2 , refl) x))
    public renaming (vector to innerVec4-0 ; path to innerPath4-0)

  open Paths.Step f uH 10 innerVec4-0
    (SqH 10 1 (9 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 0 b₄)) innerPath4-0
    public renaming (vector to innerVec4-1 ; path to innerPath4-1)

  open Paths.Step f uH 11 innerVec4-1
    (SqH 10 2 (8 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 1 b₄)) innerPath4-1
    public renaming (vector to innerVec4-2 ; path to innerPath4-2)

  open Paths.Step f uH 12 innerVec4-2
    (SqH 10 3 (7 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 2 b₄)) innerPath4-2
    public renaming (vector to innerVec4-3 ; path to innerPath4-3)

  open Paths.Step f uH 13 innerVec4-3
    (SqH 10 4 (6 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 3 b₄)) innerPath4-3
    public renaming (vector to innerVec4-4 ; path to innerPath4-4)

  open Paths.Step f uH 14 innerVec4-4
    (SqH 10 5 (5 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 4 b₄)) innerPath4-4
    public renaming (vector to innerVec4-5 ; path to innerPath4-5)

  open Paths.Step f uH 15 innerVec4-5
    (SqH 10 6 (4 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 5 b₄)) innerPath4-5
    public renaming (vector to innerVec4-6 ; path to innerPath4-6)

  open Paths.Step f uH 16 innerVec4-6
    (SqH 10 7 (3 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 6 b₄)) innerPath4-6
    public renaming (vector to innerVec4-7 ; path to innerPath4-7)

  open Paths.Step f uH 17 innerVec4-7
    (SqH 10 8 (2 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 7 b₄)) innerPath4-7
    public renaming (vector to innerVec4-8 ; path to innerPath4-8)

  open Paths.Step f uH 18 innerVec4-8
    (SqH 10 9 (1 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 8 b₄)) innerPath4-8
    public renaming (vector to innerVec4-9 ; path to innerPath4-9)

  open Paths.Step f uH 19 innerVec4-9
    (SqH 10 10 (0 , refl) (SqH 6 4 (2 , refl) x))
    (C.interpret (squarePolynomial 10 9 b₄)) innerPath4-9
    public renaming (vector to innerVec4-10 ; path to innerPath4-10)

  opaque
    innerExpansion4 : T 10 (pullH 10 snd (SqH 6 4 (2 , refl) x)) ≡ C.interpret E₄
    innerExpansion4 = T-natural 10 snd (SqH 6 4 (2 , refl) x)
      ∙ cong (pullH 20 keepU) (E.expansion10 (SqH 6 4 (2 , refl) x))
      ∙ pull-eval keepU 20 (E.squares10 (SqH 6 4 (2 , refl) x))
      ∙ innerPath4-10

