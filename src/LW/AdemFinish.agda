{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemFinish where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Vec using (Vec ; [] ; _∷_ ; replicate)
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (_+ₕ_ ; +ₕ-syntax ; 0ₕ ; rUnitₕ ; assocₕ)
open import LW.CohBase
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemFinite
open import LW.AdemInterpret
open import LW.AdemMaster
open import LW.AdemRows

module SwapInterpretation {ℓ : Level} {W : Type ℓ} (cs : (n : ℕ) → Vec (H n W) 7) where
  open Interpretation cs

  opaque
    pull-swap-coefficient : (n : ℕ) (a : H n W)
      → pullH n swapRP (pullH n (λ z → snd (snd z)) a)
        ≡ pullH n (λ z → snd (snd z)) a
    pull-swap-coefficient n = ST.elim (λ _ → isSetPathImplicit) λ f → refl

    interpret-swap : {n : ℕ} (p : Polynomial n)
      → pullH n swapRP (interpret p) ≡ interpret (swap p)
    interpret-swap {n} (constant b) = pull-swap-coefficient n (sumBits n (cs n) b)
    interpret-swap {n} (p ⊞ q) = pull-add n swapRP (interpret p) (interpret q)
      ∙ cong₂ _+ₕ_ (interpret-swap p) (interpret-swap q)
    interpret-swap (U {n} p) = pull-raise n swapRP uH (interpret p)
      ∙ cong (raise n vH) (interpret-swap p)
    interpret-swap (V {n} p) = pull-raise n swapRP vH (interpret p)
      ∙ cong (raise n uH) (interpret-swap p)

module ForClass {ℓ : Level} {W : Type ℓ} (x : H 6 W) where
  -- Slot i at degree d is Sq^(d-6-i) Sq^i x when the index is valid.
  -- The other slots are zero; no assertion of a square outside its domain.
  cs : (d : ℕ) → Vec (H d W) 7
  cs 6 = (SqH 6 0 (6 , refl) (SqH 6 0 (6 , refl) x)) ∷ (0ₕ 6) ∷ (0ₕ 6) ∷ (0ₕ 6) ∷ (0ₕ 6) ∷ (0ₕ 6) ∷ (0ₕ 6) ∷ []
  cs 7 = (SqH 6 1 (5 , refl) (SqH 6 0 (6 , refl) x)) ∷ (SqH 7 0 (7 , refl) (SqH 6 1 (5 , refl) x)) ∷ (0ₕ 7) ∷ (0ₕ 7) ∷ (0ₕ 7) ∷ (0ₕ 7) ∷ (0ₕ 7) ∷ []
  cs 8 = (SqH 6 2 (4 , refl) (SqH 6 0 (6 , refl) x)) ∷ (SqH 7 1 (6 , refl) (SqH 6 1 (5 , refl) x)) ∷ (SqH 8 0 (8 , refl) (SqH 6 2 (4 , refl) x)) ∷ (0ₕ 8) ∷ (0ₕ 8) ∷ (0ₕ 8) ∷ (0ₕ 8) ∷ []
  cs 9 = (SqH 6 3 (3 , refl) (SqH 6 0 (6 , refl) x)) ∷ (SqH 7 2 (5 , refl) (SqH 6 1 (5 , refl) x)) ∷ (SqH 8 1 (7 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 0 (9 , refl) (SqH 6 3 (3 , refl) x)) ∷ (0ₕ 9) ∷ (0ₕ 9) ∷ (0ₕ 9) ∷ []
  cs 10 = (SqH 6 4 (2 , refl) (SqH 6 0 (6 , refl) x)) ∷ (SqH 7 3 (4 , refl) (SqH 6 1 (5 , refl) x)) ∷ (SqH 8 2 (6 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 1 (8 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 0 (10 , refl) (SqH 6 4 (2 , refl) x)) ∷ (0ₕ 10) ∷ (0ₕ 10) ∷ []
  cs 11 = (SqH 6 5 (1 , refl) (SqH 6 0 (6 , refl) x)) ∷ (SqH 7 4 (3 , refl) (SqH 6 1 (5 , refl) x)) ∷ (SqH 8 3 (5 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 2 (7 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 1 (9 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 0 (11 , refl) (SqH 6 5 (1 , refl) x)) ∷ (0ₕ 11) ∷ []
  cs 12 = (SqH 6 6 (0 , refl) (SqH 6 0 (6 , refl) x)) ∷ (SqH 7 5 (2 , refl) (SqH 6 1 (5 , refl) x)) ∷ (SqH 8 4 (4 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 3 (6 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 2 (8 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 1 (10 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 0 (12 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 13 = (0ₕ 13) ∷ (SqH 7 6 (1 , refl) (SqH 6 1 (5 , refl) x)) ∷ (SqH 8 5 (3 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 4 (5 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 3 (7 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 2 (9 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 1 (11 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 14 = (0ₕ 14) ∷ (SqH 7 7 (0 , refl) (SqH 6 1 (5 , refl) x)) ∷ (SqH 8 6 (2 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 5 (4 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 4 (6 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 3 (8 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 2 (10 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 15 = (0ₕ 15) ∷ (0ₕ 15) ∷ (SqH 8 7 (1 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 6 (3 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 5 (5 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 4 (7 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 3 (9 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 16 = (0ₕ 16) ∷ (0ₕ 16) ∷ (SqH 8 8 (0 , refl) (SqH 6 2 (4 , refl) x)) ∷ (SqH 9 7 (2 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 6 (4 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 5 (6 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 4 (8 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 17 = (0ₕ 17) ∷ (0ₕ 17) ∷ (0ₕ 17) ∷ (SqH 9 8 (1 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 7 (3 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 6 (5 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 5 (7 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 18 = (0ₕ 18) ∷ (0ₕ 18) ∷ (0ₕ 18) ∷ (SqH 9 9 (0 , refl) (SqH 6 3 (3 , refl) x)) ∷ (SqH 10 8 (2 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 7 (4 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 6 (6 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 19 = (0ₕ 19) ∷ (0ₕ 19) ∷ (0ₕ 19) ∷ (0ₕ 19) ∷ (SqH 10 9 (1 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 8 (3 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 7 (5 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs 20 = (0ₕ 20) ∷ (0ₕ 20) ∷ (0ₕ 20) ∷ (0ₕ 20) ∷ (SqH 10 10 (0 , refl) (SqH 6 4 (2 , refl) x)) ∷ (SqH 11 9 (2 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 8 (4 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs (suc 20) = (0ₕ 21) ∷ (0ₕ 21) ∷ (0ₕ 21) ∷ (0ₕ 21) ∷ (0ₕ 21) ∷ (SqH 11 10 (1 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 9 (3 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs (suc (suc 20)) = (0ₕ 22) ∷ (0ₕ 22) ∷ (0ₕ 22) ∷ (0ₕ 22) ∷ (0ₕ 22) ∷ (SqH 11 11 (0 , refl) (SqH 6 5 (1 , refl) x)) ∷ (SqH 12 10 (2 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs (suc (suc (suc 20))) = (0ₕ 23) ∷ (0ₕ 23) ∷ (0ₕ 23) ∷ (0ₕ 23) ∷ (0ₕ 23) ∷ (0ₕ 23) ∷ (SqH 12 11 (1 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs (suc (suc (suc (suc 20)))) = (0ₕ 24) ∷ (0ₕ 24) ∷ (0ₕ 24) ∷ (0ₕ 24) ∷ (0ₕ 24) ∷ (0ₕ 24) ∷ (SqH 12 12 (0 , refl) (SqH 6 6 (0 , refl) x)) ∷ []
  cs d = replicate (0ₕ d)

  open Interpretation cs public
  open SwapInterpretation cs

  c₀ c₁ c₃ c₄ c₅ : H 11 W
  c₀ = SqH 6 5 (1 , refl) (SqH 6 0 (6 , refl) x)
  c₁ = SqH 7 4 (3 , refl) (SqH 6 1 (5 , refl) x)
  c₃ = SqH 9 2 (7 , refl) (SqH 6 3 (3 , refl) x)
  c₄ = SqH 10 1 (9 , refl) (SqH 6 4 (2 , refl) x)
  c₅ = SqH 11 0 (11 , refl) (SqH 6 5 (1 , refl) x)

  opaque
    A5-from-comparison : interpret (BM ⊞ swap BM) ≡ 0ₕ 24
      → ((c₄ +[ 11 ]ₕ c₃) +[ 11 ]ₕ c₁) ≡ 0ₕ 11
    A5-from-comparison p = combine-three-rows c₀ c₁ c₃ c₄ c₅ r₁ r₂ r₃
      where
      r₁ : (c₀ +[ 11 ]ₕ c₅) ≡ 0ₕ 11
      r₁ = cong (c₀ +ₕ_) (sym (rUnitₕ 11 c₅)) ∙ comparison-row-1 p
      r₂ : (c₄ +[ 11 ]ₕ c₅) ≡ 0ₕ 11
      r₂ = cong (c₄ +ₕ_) (sym (rUnitₕ 11 c₅)) ∙ comparison-row-2 p
      r₃ : ((c₀ +[ 11 ]ₕ c₁) +[ 11 ]ₕ c₃) ≡ 0ₕ 11
      r₃ = sym (assocₕ 11 c₀ c₁ c₃)
        ∙ cong (λ a → c₀ +ₕ (c₁ +ₕ a)) (sym (rUnitₕ 11 c₃))
        ∙ comparison-row-3 p

    A5-from-BM-expansion : T 12 (T 6 x) ≡ interpret BM
      → ((c₄ +[ 11 ]ₕ c₃) +[ 11 ]ₕ c₁) ≡ 0ₕ 11
    A5-from-BM-expansion expansion = A5-from-comparison
      (cong (interpret BM +ₕ_) (sym comparison-path) ∙ doubleH 24 (interpret BM))
      where
      comparison-path : interpret BM ≡ interpret (swap BM)
      comparison-path = sym expansion ∙ T-iterate 6 x
        ∙ cong (pullH 24 swapRP) expansion ∙ interpret-swap BM
