{-# OPTIONS --safe #-}
module Hopf.SyzygySearch where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_) renaming (_≟_ to discreteBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.SumFin.Base as F
import Cubical.Data.Empty as E
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)

private
  finite-search : ∀ {ℓ} n (P : F.Fin n → Type ℓ) → ((i : F.Fin n) → Dec (P i)) → Dec (Σ (F.Fin n) P)
  finite-search zero P decide = no (λ { (() , _) })
  finite-search (suc n) P decide with decide F.fzero
  ... | yes p = yes (F.fzero , p)
  ... | no absent with finite-search n (λ i → P (F.fsuc i)) (λ i → decide (F.fsuc i))
  ...   | yes (i , p) = yes (F.fsuc i , p)
  ...   | no missing = no λ { (F.fzero , p) → absent p ; (F.fsuc i , p) → missing (i , p) }

-- Returns a witness on the positive branch, not its truncation.
search : ∀ {ℓ ℓ'} {X : Type ℓ} → isFinOrd X → (P : X → Type ℓ')
       → ((x : X) → Dec (P x)) → Dec (Σ X P)
search (n , e) P decide with finite-search n (λ i → P (invEq e i)) (λ i → decide (invEq e i))
... | yes (i , p) = yes (invEq e i , p)
... | no missing = no (λ { (x , p) → missing (e .fst x , subst P (sym (retEq e x)) p) })

private
  not-true : ∀ b → ¬ (b ≡ true) → b ≡ false
  not-true false n = refl
  not-true true n = E.rec (n refl)

-- A pointwise discrepancy with a specified boundary produces an actual
-- detecting bar triple. Co₂ is the space of legal (linear) cochains; no
-- assumption that an arbitrary function on algebra elements is a cochain.
module Comparison {ℓ ℓ' ℓ'' : Level} {Triple : Type ℓ} (finite : isFinOrd Triple)
  {Co₂ : Type ℓ'} (d : Co₂ → Triple → Bool) (c : Triple → Bool)
  (nonboundary : (b : Co₂) → ¬ ((t : Triple) → d b t ≡ c t))
  {V : Type ℓ''} (λₖ : V → Bool) (R : Triple → V) where

  detect : (b : Co₂) → ((t : Triple) → λₖ (R t) ≡ false → d b t ≡ c t)
         → Σ[ t ∈ Triple ] (λₖ (R t) ≡ true)
  detect b compare with search finite (λ t → λₖ (R t) ≡ true) (λ t → discreteBool (λₖ (R t)) true)
  ... | yes witness = witness
  ... | no absent = E.rec (nonboundary b (λ t → compare t (not-true (λₖ (R t)) (λ p → absent (t , p)))))

  -- In the application R(t) is the actual graded P₂ bar lift, trimmed to
  -- J_k. The certificate is constructed from the SAME family's R(t).
  extract : ∀ {ℓ₁ ℓ₂} {K : V → Type ℓ₁} {M : V → Type ℓ₂}
          → ((t : Triple) → K (R t)) → ((a : V) → λₖ a ≡ true → M a)
          → (b : Co₂) → ((t : Triple) → λₖ (R t) ≡ false → d b t ≡ c t)
          → Σ[ a ∈ V ] (Σ (K a) (λ _ → M a))
  extract closed mod-square b compare with detect b compare
  ... | t , bit = R t , closed t , mod-square (R t) bit

-- The actual Boolean comparison on a bar triple. Set a = αₖ(first),
-- u = α₀(second)αₖ(third), s = τ(second · third), where
-- τ(x) = α₀((s₁ x)ₖ). The augmented coordinate of s₂(second,third)
-- is u+s. Let v,w be λₖs₂(first · second,third), λₖs₂(first,second · third).
-- The corrected cochain is b=q+αₖ⊗τ, q=λₖs₂. The term αₖ(first · second)
-- vanishes because both factors have positive degree.
private
  bit-law : ∀ a u s v w → (a and (u ⊕ s)) ⊕ (v ⊕ w) ≡ false
          → v ⊕ (w ⊕ (a and s)) ≡ a and u
  bit-law false u s false false h = refl
  bit-law false u s false true h = h
  bit-law false u s true false h = h
  bit-law false u s true true h = refl
  bit-law true false false false false h = refl
  bit-law true false false false true h = h
  bit-law true false false true false h = h
  bit-law true false false true true h = refl
  bit-law true false true false false h = h
  bit-law true false true false true h = refl
  bit-law true false true true false h = refl
  bit-law true false true true true h = h
  bit-law true true false false false h = sym h
  bit-law true true false false true h = refl
  bit-law true true false true false h = refl
  bit-law true true false true true h = sym h
  bit-law true true true false false h = refl
  bit-law true true true false true h = sym h
  bit-law true true true true false h = sym h
  bit-law true true true true true h = refl

compare-triple : ∀ a u s v w e r b c → e ≡ u ⊕ s
  → r ≡ (a and e) ⊕ (v ⊕ w) → b ≡ v ⊕ (w ⊕ (a and s)) → c ≡ a and u
  → r ≡ false → b ≡ c
compare-triple a u s v w e r b c pe pr pb pc vanish = pb
  ∙ bit-law a u s v w (sym (pr ∙ cong (λ z → (a and z) ⊕ (v ⊕ w)) pe) ∙ vanish) ∙ sym pc
