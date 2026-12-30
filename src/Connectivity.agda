{-# OPTIONS --safe --cubical #-}
module Connectivity where

open import Topology
open import Cubical.Data.Unit using (tt)

lower-connectivity : ∀ {n N} {T : Type} → n ≤ N → isConnected N T → isConnected n T
lower-connectivity {n} {T = T} (r , e) c =
  isConnectedSubtr n r (subst (λ t → isConnected t T) (sym e) c)

-- Evaluation is precomposition with the basepoint, which lowers connectivity by one.
pointed-level : ∀ {ℓ ℓ'} {A : Pointed ℓ} {B : Pointed ℓ'} (n k : ℕ)
  → isConnected (suc n) (typ A) → isOfHLevel (suc (n + k)) (typ B)
  → isOfHLevel (suc k) (A →∙ B)
pointed-level {A = A} {B} n k c h = isOfHLevelRetract (suc k)
  (λ (f , p) → f , λ i _ → p i) (λ (f , p) → f , λ i → p i tt) (λ _ → refl)
  (isOfHLevelPrecomposeConnected (suc k) n
    (λ _ → typ B , subst (λ j → isOfHLevel (suc j) (typ B)) (+-comm n k) h)
    (λ _ → pt A) (isConnectedPoint n c (pt A)) (λ _ → pt B))
