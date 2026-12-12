{-# OPTIONS --safe #-}
module Hopf.MilnorFiniteEndomorphism where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet; FinSet)
open import Cubical.Data.FinSet.Properties using (isFinOrdUnit; isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinSet⊎)
open import Cubical.Data.FinSet.Cardinality using (card↪Inequality')
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_; Discrete→isSet)
import Cubical.Data.Empty as E
open import Hopf.SyzygySearch using (search)

-- Search chooses an actual inverse. If a value were missed, adjoining
-- it would inject a set of cardinal n+1 into one of cardinal n.
module Invert (X : Type) (ord : isFinOrd X) (f : X → X)
  (injective : ∀ x y → f x ≡ f y → x ≡ y) where

  private
    SX : FinSet ℓ-zero
    SX = X , isFinOrd→isFinSet ord
    SU : FinSet ℓ-zero
    SU = Unit , isFinOrd→isFinSet isFinOrdUnit
    disc = isFinSet→Discrete (SX .snd)

    impossible : (y : X) → ¬ (Σ[ x ∈ X ] (f x ≡ y)) → E.⊥
    impossible y absent = <-irrefl (subst (_≤ ord .fst) (+-comm (ord .fst) 1)
      (card↪Inequality' (X ⊎ Unit , isFinSet⊎ SX SU) SX extend
        (injEmbedding (Discrete→isSet disc) (λ {x} {y} → inject x y))))
      where
      extend : X ⊎ Unit → X
      extend (inl x) = f x
      extend (inr _) = y
      inject : ∀ x z → extend x ≡ extend z → x ≡ z
      inject (inl x) (inl z) same = cong inl (injective x z same)
      inject (inl x) (inr tt) same = E.rec (absent (x , same))
      inject (inr tt) (inl z) same = E.rec (absent (z , sym same))
      inject (inr tt) (inr tt) same = refl

  preimage : ∀ y → Σ[ x ∈ X ] (f x ≡ y)
  preimage y with search ord (λ x → f x ≡ y) (λ x → disc (f x) y)
  ... | yes found = found
  ... | no absent = E.rec (impossible y absent)

  inversion : Iso X X
  Iso.fun inversion = f
  Iso.inv inversion y = preimage y .fst
  Iso.sec inversion y = preimage y .snd
  Iso.ret inversion x = injective (preimage (f x) .fst) x (preimage (f x) .snd)
