{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionFiniteProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.Sigma using (_×_; Σ-cong-iso-snd)
import Cubical.HITs.SetTruncation as ST

head-tail : (N : ℕ) (P : Fin (suc N) → Type)
  → Iso ((i : Fin (suc N)) → P i) (P fz × ((i : Fin N) → P (fs i)))
Iso.fun (head-tail N P) f = f fz , λ i → f (fs i)
Iso.inv (head-tail N P) (x , f) fz = x
Iso.inv (head-tail N P) (x , f) (fs i) = f i
Iso.sec (head-tail N P) z = refl
Iso.ret (head-tail N P) f = funExt λ { fz → refl ; (fs i) → refl }

-- Finite products commute with set truncation constructively.  The
-- inverse uses finitely many truncation eliminations, never choice for
-- an arbitrary family.
finite-truncation : (N : ℕ) (P : Fin N → Type)
  → Iso ST.∥ ((i : Fin N) → P i) ∥₂ ((i : Fin N) → ST.∥ P i ∥₂)
Iso.fun (finite-truncation zero P) x ()
Iso.inv (finite-truncation zero P) f = ST.∣ (λ ()) ∣₂
Iso.sec (finite-truncation zero P) f = funExt λ ()
Iso.ret (finite-truncation zero P) = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong ST.∣_∣₂ (funExt λ ()))
finite-truncation (suc N) P = compIso
  (ST.setTruncIso (head-tail N P))
  (compIso ST.setTruncOfProdIso
    (compIso (Σ-cong-iso-snd (λ _ → finite-truncation N (λ i → P (fs i))))
      (invIso (head-tail N (λ i → ST.∥ P i ∥₂)))))

finite-truncation-unit : (N : ℕ) (P : Fin N → Type)
  (f : (i : Fin N) → P i) (i : Fin N)
  → Iso.fun (finite-truncation N P) ST.∣ f ∣₂ i ≡ ST.∣ f i ∣₂
finite-truncation-unit zero P f ()
finite-truncation-unit (suc N) P f fz = refl
finite-truncation-unit (suc N) P f (fs i) =
  finite-truncation-unit N (λ j → P (fs j)) (λ j → f (fs j)) i

finite-truncation-coordinate : (N : ℕ) (P : Fin N → Type)
  (i : Fin N) (x : ST.∥ ((j : Fin N) → P j) ∥₂)
  → Iso.fun (finite-truncation N P) x i ≡ ST.map (λ f → f i) x
finite-truncation-coordinate N P i = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → finite-truncation-unit N P f i)

