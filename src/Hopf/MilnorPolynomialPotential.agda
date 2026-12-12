{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialPotential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialBox as Box
open Box using (Small; small-monotone)

private
  half≤ : ∀ n → Gradient.half n ≤ n
  half≤ zero = ≤-refl
  half≤ 1 = zero-≤
  half≤ (suc (suc n)) = ≤-suc (suc-≤-suc (half≤ n))

  half-small : ∀ {N b} (v : V.Vec ℕ N) → Small b v → Small b (V.map Gradient.half v)
  half-small V.[] h = tt
  half-small (x V.∷ xs) (low , rest) = ≤-trans (suc-≤-suc (half≤ x)) low , half-small xs rest

  double-bound : ∀ b x → Gradient.half x < b → x < b + b
  double-bound zero x h = Empty.rec (¬-<-zero h)
  double-bound (suc b) zero h = zero-<suc
  double-bound (suc b) 1 h = ≤-+-≤ zero-<suc zero-<suc
  double-bound (suc b) (suc (suc x)) h = subst (suc (suc x) <_)
    (sym (cong suc (+-suc b b)))
    (suc-≤-suc (suc-≤-suc (double-bound b x (pred-≤-pred h))))

  unhalf-small : ∀ {N b} (v : V.Vec ℕ N) → Small b (V.map Gradient.half v) → Small (b + b) v
  unhalf-small V.[] h = tt
  unhalf-small (x V.∷ xs) (low , rest) = double-bound _ x low , unhalf-small xs rest

small-half : ∀ {N b} (v : V.Vec ℕ N) → Small b v → Small b (V.map Gradient.half v)
small-half = half-small

small-unhalf : ∀ {N b} (v : V.Vec ℕ N) → Small b (V.map Gradient.half v) → Small (b + b) v
small-unhalf = unhalf-small

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module B = Box.At N
  module G = Gradient.Ordinary Bool false

  outside-monotone : ∀ {b c} f → b ≤ c → B.Outside b f → B.Outside c f
  outside-monotone f le finite v bad = finite v (λ small → bad (small-monotone v le small))

  -- Only finitely many components occur, so truncated support bounds
  -- can be combined without any countable choice principle.
  finite-family : ∀ m (f : Fin m → P)
    → PT.∥ Σ[ b ∈ ℕ ] ((i : Fin m) → B.Outside b (C.coefficient (f i))) ∥₁
  finite-family zero f = PT.∣ 0 , (λ ()) ∣₁
  finite-family (suc m) f = PT.map2 combine (B.finite (f fz)) (finite-family m (λ i → f (fs i)))
    where
    combine : (Σ[ b ∈ ℕ ] B.Outside b (C.coefficient (f fz)))
      → (Σ[ c ∈ ℕ ] ((i : Fin m) → B.Outside c (C.coefficient (f (fs i)))))
      → Σ[ d ∈ ℕ ] ((i : Fin (suc m)) → B.Outside d (C.coefficient (f i)))
    combine (b , first) (c , rest) = b + c , λ where
      fz → outside-monotone (C.coefficient (f fz)) ≤SumLeft first
      (fs i) → outside-monotone (C.coefficient (f (fs i))) ≤SumRight (rest i)

  potential-finite : ∀ b (f : G.Components N)
    → (∀ i → B.Outside b (f i)) → B.Outside (b + b) (G.potential f)
  potential-finite b f finite v bad = Gradient.Ordinary.preserve Bool false
    (λ _ → 0) f (λ e _ a → ¬ Small b e → a ≡ false) (λ e k outside → refl)
    (λ i u outside → finite i u (λ small → outside (half-small u small))) v
    (λ small → bad (unhalf-small v small))

  coefficients : (Fin N → P) → G.Components N
  coefficients f i = C.coefficient (f i)

  bounded-potential : ∀ b (f : Fin N → P)
    → (∀ i → B.Outside b (C.coefficient (f i)))
    → Σ[ p ∈ P ] ((v : Mon) → C.coefficient p v ≡ G.potential (coefficients f) v)
  bounded-potential b f finite = B.realize-bounded (b + b) (G.potential (coefficients f))
    (potential-finite b (coefficients f) finite)

  potential : (f : Fin N → P)
    → PT.∥ Σ[ p ∈ P ] ((v : Mon) → C.coefficient p v ≡ G.potential (coefficients f) v) ∥₁
  potential f = PT.map (λ { (b , finite) → bounded-potential b f finite }) (finite-family N f)

  -- The antiderivative is an actual finite DS polynomial.  Its formal
  -- partial coefficients satisfy the original equations in every monomial.
  solve : (f : Fin N → P)
    → (∀ i j v → G.δ i (coefficients f j) v ≡ G.δ j (coefficients f i) v)
    → (∀ i v → G.δ i (coefficients f i) v ≡ false)
    → PT.∥ Σ[ p ∈ P ] ((i : Fin N) (v : Mon) → G.δ i (C.coefficient p) v ≡ C.coefficient (f i) v) ∥₁
  solve f closed diagonal = PT.map
    (λ { (p , same) → p , (λ i v → cong (λ c → G.δ i c v) (funExt same)
      ∙ G.integrate (coefficients f) closed diagonal i v) }) (potential f)
