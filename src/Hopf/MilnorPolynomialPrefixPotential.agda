{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialPrefixPotential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (≤SumRight)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialBox as Box
import Hopf.MilnorPolynomialPotential as Potential
open Box using (Small; small-monotone)

split : ∀ {m r} → V.Vec ℕ (m + r) → V.Vec ℕ m × V.Vec ℕ r
split {zero} v = V.[] , v
split {suc m} (x V.∷ v) = (x V.∷ fst (split {m} v)) , snd (split {m} v)

join-split : ∀ {m r} (v : V.Vec ℕ (m + r)) → fst (split {m} v) V.++ snd (split {m} v) ≡ v
join-split {zero} v = refl
join-split {suc m} (x V.∷ v) = cong (x V.∷_) (join-split {m} v)

split-join : ∀ {m r} (u : V.Vec ℕ m) (v : V.Vec ℕ r) → split {m} (u V.++ v) ≡ (u , v)
split-join V.[] v = refl
split-join (x V.∷ u) v = cong (λ q → (x V.∷ fst q) , snd q) (split-join u v)

private
  split-small : ∀ {m r b} (u : V.Vec ℕ m) (v : V.Vec ℕ r)
    → Small b (u V.++ v) → Small b u × Small b v
  split-small V.[] v small = tt , small
  split-small (x V.∷ u) v (low , rest) = (low , fst (split-small u v rest)) , snd (split-small u v rest)

  join-small : ∀ {m r b} (u : V.Vec ℕ m) (v : V.Vec ℕ r)
    → Small b u → Small b v → Small b (u V.++ v)
  join-small V.[] v first last = last
  join-small (x V.∷ u) v (low , rest) last = low , join-small u v rest last

-- The last r variables are arbitrary polynomial parameters. Only the
-- first m variables are integrated; no extra closedness in the tail is
-- requested, and no coefficient outside the finite box is introduced.
module At (m r : ℕ) where
  open Polynomial.At (m + r)
  module C = Coefficients.At (m + r)
  module B = Box.At (m + r)
  module F = Potential.At (m + r)
  Tail = V.Vec ℕ r
  Prefix = V.Vec ℕ m
  module G = Gradient.Ordinary (Tail → Bool) (λ _ → false)

  coefficients : P → Prefix → Tail → Bool
  coefficients p u v = C.coefficient p (u V.++ v)

  components : (Fin m → P) → G.Components m
  components f i = coefficients (f i)

  value : (Fin m → P) → Mon → Bool
  value f v = G.potential (components f) (fst (split {m} v)) (snd (split {m} v))

  private
    support : ∀ b (f : Fin m → P) → (∀ i → B.Outside b (C.coefficient (f i)))
      → B.Outside (b + b) (value f)
    support b f finite v bad = G.preserve (λ _ → 0) (components f)
      (λ e _ a → ∀ tail → ¬ (Small b e × Small b tail) → a tail ≡ false)
      (λ e k tail outside → refl)
      (λ i u tail outside → finite i (u V.++ tail) (λ small → outside
        (Potential.small-half u (fst (split-small u tail small)) , snd (split-small u tail small))))
      (fst (split {m} v)) (snd (split {m} v))
      (λ small → bad (subst (Small (b + b)) (join-split {m} v)
        (join-small (fst (split {m} v)) (snd (split {m} v))
          (Potential.small-unhalf _ (fst small)) (small-monotone _ ≤SumRight (snd small)))))

  bounded-potential : ∀ b (f : Fin m → P) → (∀ i → B.Outside b (C.coefficient (f i)))
    → Σ[ p ∈ P ] ((u : Prefix) (v : Tail) → coefficients p u v ≡ G.potential (components f) u v)
  bounded-potential b f finite = p , λ u v → same (u V.++ v)
    ∙ cong (λ q → G.potential (components f) (fst q) (snd q)) (split-join u v)
    where
    witness : Σ[ p ∈ P ] ((v : Mon) → C.coefficient p v ≡ value f v)
    witness = B.realize-bounded (b + b) (value f) (support b f finite)
    p : P
    p = fst witness
    same : (v : Mon) → C.coefficient p v ≡ value f v
    same = snd witness

  potential : (f : Fin m → P)
    → PT.∥ Σ[ p ∈ P ] ((u : Prefix) (v : Tail) → coefficients p u v ≡ G.potential (components f) u v) ∥₁
  potential f = PT.map (λ { (b , finite) → bounded-potential b f finite }) (F.finite-family m f)

  solve : (f : Fin m → P)
    → (∀ i j u v → G.δ i (components f j) u v ≡ G.δ j (components f i) u v)
    → (∀ i u v → G.δ i (components f i) u v ≡ false)
    → PT.∥ Σ[ p ∈ P ] ((i : Fin m) (u : Prefix) (v : Tail)
        → G.δ i (coefficients p) u v ≡ coefficients (f i) u v) ∥₁
  solve f closed diagonal = PT.map
    (λ { (p , same) → p , (λ i u v → cong (λ c → G.δ i c u v) (funExt (λ u → funExt (same u)))
      ∙ cong (λ a → a v) (G.integrate (components f)
        (λ i j u → funExt (closed i j u)) (λ i u → funExt (diagonal i u)) i u)) }) (potential f)
