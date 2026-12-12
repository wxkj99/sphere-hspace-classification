{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM9 where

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

  open Paths.Constant f uH 9
    (SqH 9 0 (9 , refl) (SqH 6 3 (3 , refl) x))
    public renaming (vector to innerVec3-0 ; path to innerPath3-0)

  open Paths.Step f uH 9 innerVec3-0
    (SqH 9 1 (8 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 0 b₃)) innerPath3-0
    public renaming (vector to innerVec3-1 ; path to innerPath3-1)

  open Paths.Step f uH 10 innerVec3-1
    (SqH 9 2 (7 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 1 b₃)) innerPath3-1
    public renaming (vector to innerVec3-2 ; path to innerPath3-2)

  open Paths.Step f uH 11 innerVec3-2
    (SqH 9 3 (6 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 2 b₃)) innerPath3-2
    public renaming (vector to innerVec3-3 ; path to innerPath3-3)

  open Paths.Step f uH 12 innerVec3-3
    (SqH 9 4 (5 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 3 b₃)) innerPath3-3
    public renaming (vector to innerVec3-4 ; path to innerPath3-4)

  open Paths.Step f uH 13 innerVec3-4
    (SqH 9 5 (4 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 4 b₃)) innerPath3-4
    public renaming (vector to innerVec3-5 ; path to innerPath3-5)

  open Paths.Step f uH 14 innerVec3-5
    (SqH 9 6 (3 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 5 b₃)) innerPath3-5
    public renaming (vector to innerVec3-6 ; path to innerPath3-6)

  open Paths.Step f uH 15 innerVec3-6
    (SqH 9 7 (2 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 6 b₃)) innerPath3-6
    public renaming (vector to innerVec3-7 ; path to innerPath3-7)

  open Paths.Step f uH 16 innerVec3-7
    (SqH 9 8 (1 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 7 b₃)) innerPath3-7
    public renaming (vector to innerVec3-8 ; path to innerPath3-8)

  open Paths.Step f uH 17 innerVec3-8
    (SqH 9 9 (0 , refl) (SqH 6 3 (3 , refl) x))
    (C.interpret (squarePolynomial 9 8 b₃)) innerPath3-8
    public renaming (vector to innerVec3-9 ; path to innerPath3-9)

  opaque
    innerExpansion3 : T 9 (pullH 9 snd (SqH 6 3 (3 , refl) x)) ≡ C.interpret E₃
    innerExpansion3 = T-natural 9 snd (SqH 6 3 (3 , refl) x)
      ∙ cong (pullH 18 keepU) (E.expansion9 (SqH 6 3 (3 , refl) x))
      ∙ pull-eval keepU 18 (E.squares9 (SqH 6 3 (3 , refl) x))
      ∙ innerPath3-9

