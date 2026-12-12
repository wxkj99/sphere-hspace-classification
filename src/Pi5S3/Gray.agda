{-

Theorem 1 (HoTT version of Gray's theorem [Gra73]).

Let A be (a-1)-connected, B any pointed type and f : ΣA →⋆ ΣB. Then
there is a 2a-connected map

  γ : C_[id_ΣB , f] → fib(pinch_f)

where pinch_f : C_f → Σ²A.

Connectivity conventions: "k-connected" in the HoTT book sense is
isConnected (k + 2) in the cubical library, so (a-1)-connected is
isConnected (suc a) and a 2a-connected map is isConnectedFun (2a + 2).

The proof is Pi5S3.Proofs.GrayMain.Gray-proof (see the files
Pi5S3.Proofs.Gray*).

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Gray where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)
open import Cubical.Data.Sigma

open import Cubical.HITs.Susp

open import Cubical.Homotopy.Connected

open import Pi5S3.Base

module _ {ℓ : Level} (a : ℕ) (A B : Pointed ℓ)
         (conA : isConnected (suc a) (typ A))
         (f : Susp∙ (typ A) →∙ Susp∙ (typ B)) where

  -- [id_ΣB , f] : B * A → ΣB
  W[id,f] : _
  W[id,f] = [ idfun∙ (Susp∙ (typ B)) , f ]ᵍ

  GrayStatement : Type ℓ
  GrayStatement =
    Σ[ γ ∈ C∙ (fst W[id,f]) →∙ fibPinch∙ (fst f) ]
      isConnectedFun (2 · a + 2) (fst γ)
