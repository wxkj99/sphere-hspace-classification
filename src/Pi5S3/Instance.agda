{-

The specific maps and spaces used in the paper:

  η   : S³ → S²              the Hopf map (generator of π₃(S²))
  Ση  : S⁴ → S³              its suspension
  W   : S³ → S²              the Whitehead product [id_S², id_S²]  (= ±2η)
  C₀  := C_W                 the cofibre of [id_S², id_S²]
  C₁  := C_[id_S², W]         the cofibre of [id_S², [id_S², id_S²]]
  pinch : C₀ → S⁴

Theorem 1 is instantiated with A := S², B := S¹, f := W, a := 2.
Note that S₊ 3 = Susp (S₊ 2) and S₊ 2 = Susp (S₊ 1) definitionally, so
W : S³ →∙ S² literally has the type Susp∙ (S₊ 2) →∙ Susp∙ (S₊ 1)
required by Theorem 1 (the paper's conflation S¹ * S¹ ≃ S³ is built
into the library's definition of [_∣_]).

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Instance where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)
open import Cubical.Data.Sigma

open import Cubical.HITs.Susp
open import Cubical.HITs.Sn

open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.WhiteheadProducts.Base

open import Pi5S3.Base
open import Pi5S3.Gray
open import Pi5S3.Proofs.GrayMain using (Gray-proof)

-- The Hopf map
η : 𝕊 3 →∙ 𝕊 2
η = HopfMap

-- Its suspension
Ση : 𝕊 4 →∙ 𝕊 3
Ση = suspFun∙ (fst η)

-- [id_S² , id_S²]
-- Opaque: unfolding W during conversion checking makes type checking
-- of the exact sequence hang. Use `opaque unfolding W` to compute.
opaque
  W : 𝕊 3 →∙ 𝕊 2
  W = [ idfun∙ (𝕊 2) ∣ idfun∙ (𝕊 2) ]

-- C_[id,id]
C₀ : Pointed₀
C₀ = C∙ (fst W)

-- pinch_W : C₀ → Σ S³ = S⁴
pinchW : C₀ →∙ 𝕊 4
pinchW = pinch∙ (fst W)

-- fib(pinch_W)
F : Pointed₀
F = fibPinch∙ (fst W)

-- [id_S² , W] : S¹ * S² → S²  (generalised Whitehead product)
W' : _
W' = W[id,f] 2 (𝕊 2) (𝕊 1) (sphereConnected 2) W

-- C_[id,[id,id]]
C₁ : Pointed₀
C₁ = C∙ (fst W')

-- Theorem 1 instantiated: a 4-connected map γ : C₁ → F
γ : C₁ →∙ F
γ = fst (Gray-proof 2 (𝕊 2) (𝕊 1) (sphereConnected 2) W)

γ-conn : isConnectedFun 6 (fst γ)
γ-conn = snd (Gray-proof 2 (𝕊 2) (𝕊 1) (sphereConnected 2) W)
