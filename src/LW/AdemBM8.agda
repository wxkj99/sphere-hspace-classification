{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM8 where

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

  open Paths.Constant f uH 8
    (SqH 8 0 (8 , refl) (SqH 6 2 (4 , refl) x))
    public renaming (vector to innerVec2-0 ; path to innerPath2-0)

  open Paths.Step f uH 8 innerVec2-0
    (SqH 8 1 (7 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 0 b₂)) innerPath2-0
    public renaming (vector to innerVec2-1 ; path to innerPath2-1)

  open Paths.Step f uH 9 innerVec2-1
    (SqH 8 2 (6 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 1 b₂)) innerPath2-1
    public renaming (vector to innerVec2-2 ; path to innerPath2-2)

  open Paths.Step f uH 10 innerVec2-2
    (SqH 8 3 (5 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 2 b₂)) innerPath2-2
    public renaming (vector to innerVec2-3 ; path to innerPath2-3)

  open Paths.Step f uH 11 innerVec2-3
    (SqH 8 4 (4 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 3 b₂)) innerPath2-3
    public renaming (vector to innerVec2-4 ; path to innerPath2-4)

  open Paths.Step f uH 12 innerVec2-4
    (SqH 8 5 (3 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 4 b₂)) innerPath2-4
    public renaming (vector to innerVec2-5 ; path to innerPath2-5)

  open Paths.Step f uH 13 innerVec2-5
    (SqH 8 6 (2 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 5 b₂)) innerPath2-5
    public renaming (vector to innerVec2-6 ; path to innerPath2-6)

  open Paths.Step f uH 14 innerVec2-6
    (SqH 8 7 (1 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 6 b₂)) innerPath2-6
    public renaming (vector to innerVec2-7 ; path to innerPath2-7)

  open Paths.Step f uH 15 innerVec2-7
    (SqH 8 8 (0 , refl) (SqH 6 2 (4 , refl) x))
    (C.interpret (squarePolynomial 8 7 b₂)) innerPath2-7
    public renaming (vector to innerVec2-8 ; path to innerPath2-8)

  opaque
    innerExpansion2 : T 8 (pullH 8 snd (SqH 6 2 (4 , refl) x)) ≡ C.interpret E₂
    innerExpansion2 = T-natural 8 snd (SqH 6 2 (4 , refl) x)
      ∙ cong (pullH 16 keepU) (E.expansion8 (SqH 6 2 (4 , refl) x))
      ∙ pull-eval keepU 16 (E.squares8 (SqH 6 2 (4 , refl) x))
      ∙ innerPath2-8

