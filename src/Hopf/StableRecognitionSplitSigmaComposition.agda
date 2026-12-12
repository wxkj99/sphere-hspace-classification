{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionSplitSigmaComposition where

open import Cubical.Foundations.Prelude

-- A local Kan composition for an ordinary fibrant Sigma type, whose
-- first projection uses exactly the given base composition.  The
-- second projection is composed dependently along that base filler.
-- No identification of a strict SSet with Type is used.
module At {ℓ ℓ' : Level} (X : Type ℓ) (P : X → Type ℓ') where

  base-line : {φ : I} (u : I → Partial φ (Σ X P))
    (a : Σ X P [ φ ↦ u i0 ]) → I → X
  base-line u a = hfill (λ i o → fst (u i o)) (inS (fst (outS a)))

  split-hcomp : {φ : I} (u : I → Partial φ (Σ X P))
    (a : Σ X P [ φ ↦ u i0 ]) → Σ X P [ φ ↦ u i1 ]
  split-hcomp {φ} u a = inS
    (base-line u a i1 ,
     comp (λ i → P (base-line u a i))
       (λ i → λ { (φ = i1) → snd (u i 1=1) }) (snd (outS a)))

  first : {φ : I} (u : I → Partial φ (Σ X P))
    (a : Σ X P [ φ ↦ u i0 ])
    → fst (outS (split-hcomp u a)) ≡ hcomp (λ i o → fst (u i o)) (fst (outS a))
  first u a = refl

  split-hfill : {φ : I} (u : I → Partial φ (Σ X P))
    (a : Σ X P [ φ ↦ u i0 ]) → (r : I)
    → Σ X P [ φ ∨ ~ r ↦ (λ { (φ = i1) → u r 1=1 ; (r = i0) → outS a }) ]
  split-hfill {φ} u a r = inS
    (base-line u a r ,
     fill (λ i → P (base-line u a i))
       (λ i → λ { (φ = i1) → snd (u i 1=1) }) (inS (snd (outS a))) r)

  fill-first : {φ : I} (u : I → Partial φ (Σ X P))
    (a : Σ X P [ φ ↦ u i0 ]) (r : I)
    → fst (outS (split-hfill u a r)) ≡ base-line u a r
  fill-first u a r = refl
