{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialDerivativeProduct where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; +-suc; znots)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing using (CommRingStr; CommRing→Ring)
import Cubical.Algebra.Ring.Properties as RingProperties
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialDerivativeMonomial as Monomial
open Monomial using (lower; bit-suc)

private
  bit-add : ∀ a b → Gradient.bit (a + b) ≡ Gradient.bit a ⊕ Gradient.bit b
  bit-add zero b = refl
  bit-add 1 b = bit-suc b
  bit-add (suc (suc a)) b = bit-add a b

  lookup-add : ∀ {N} (i : Fin N) (u v : V.Vec ℕ N)
    → V.lookup i (u +n-vec v) ≡ V.lookup i u + V.lookup i v
  lookup-add fz (x V.∷ xs) (y V.∷ ys) = refl
  lookup-add (fs i) (x V.∷ xs) (y V.∷ ys) = lookup-add i xs ys

  lower-add-left : ∀ {N} (i : Fin N) (u v : V.Vec ℕ N) k → V.lookup i u ≡ suc k
    → lower i (u +n-vec v) ≡ lower i u +n-vec v
  lower-add-left fz (zero V.∷ xs) (y V.∷ ys) k eq = Empty.rec (znots eq)
  lower-add-left fz (suc x V.∷ xs) (y V.∷ ys) k eq = refl
  lower-add-left (fs i) (x V.∷ xs) (y V.∷ ys) k eq = cong ((x + y) V.∷_) (lower-add-left i xs ys k eq)

  lower-add-right : ∀ {N} (i : Fin N) (u v : V.Vec ℕ N) k → V.lookup i v ≡ suc k
    → lower i (u +n-vec v) ≡ u +n-vec lower i v
  lower-add-right fz (x V.∷ xs) (zero V.∷ ys) k eq = Empty.rec (znots eq)
  lower-add-right fz (x V.∷ xs) (suc y V.∷ ys) k eq = cong (λ n → predℕ n V.∷ (xs +n-vec ys)) (+-suc x y)
  lower-add-right (fs i) (x V.∷ xs) (y V.∷ ys) k eq = cong ((x + y) V.∷_) (lower-add-right i xs ys k eq)

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module D = Derivative.At N
  module M = Monomial.At N
  module R = CommRingStr (snd ring)
  module RP = RingProperties.RingTheory (CommRing→Ring ring)

  private
    scale-add : ∀ b c p → M.scale (b ⊕ c) p ≡ M.scale b p ⊞ M.scale c p
    scale-add false false p = sym (add-unit z)
    scale-add false true p = sym (unit-add p)
    scale-add true false p = sym (add-unit p)
    scale-add true true p = sym (C.double p)

    scale-left : ∀ b p q → M.scale b (p ⊗ q) ≡ M.scale b p ⊗ q
    scale-left false p q = sym (RP.0LeftAnnihilates q)
    scale-left true p q = refl
    scale-right : ∀ b p q → M.scale b (p ⊗ q) ≡ p ⊗ M.scale b q
    scale-right false p q = sym (RP.0RightAnnihilates p)
    scale-right true p q = refl

    monomial-product : ∀ u v → monomial (u +n-vec v) ≡ monomial u ⊗ monomial v
    monomial-product u v = refl

    left-term : ∀ i u v → M.scale (Gradient.bit (V.lookup i u)) (monomial (lower i (u +n-vec v)))
      ≡ M.monomial-partial i u ⊗ monomial v
    left-term i u v = choose (V.lookup i u) refl
      where
      choose : ∀ k → V.lookup i u ≡ k
        → M.scale (Gradient.bit (V.lookup i u)) (monomial (lower i (u +n-vec v)))
          ≡ M.monomial-partial i u ⊗ monomial v
      choose zero eq = cong (λ b → M.scale b (monomial (lower i (u +n-vec v)))) (cong Gradient.bit eq)
        ∙ sym (cong (_⊗ monomial v)
            (cong (λ b → M.scale b (monomial (lower i u))) (cong Gradient.bit eq))
          ∙ RP.0LeftAnnihilates (monomial v))
      choose (suc k) eq = cong (M.scale (Gradient.bit (V.lookup i u)))
          (cong monomial (lower-add-left i u v k eq) ∙ monomial-product (lower i u) v)
        ∙ scale-left (Gradient.bit (V.lookup i u)) (monomial (lower i u)) (monomial v)

    right-term : ∀ i u v → M.scale (Gradient.bit (V.lookup i v)) (monomial (lower i (u +n-vec v)))
      ≡ monomial u ⊗ M.monomial-partial i v
    right-term i u v = choose (V.lookup i v) refl
      where
      choose : ∀ k → V.lookup i v ≡ k
        → M.scale (Gradient.bit (V.lookup i v)) (monomial (lower i (u +n-vec v)))
          ≡ monomial u ⊗ M.monomial-partial i v
      choose zero eq = cong (λ b → M.scale b (monomial (lower i (u +n-vec v)))) (cong Gradient.bit eq)
        ∙ sym (cong (monomial u ⊗_)
            (cong (λ b → M.scale b (monomial (lower i v))) (cong Gradient.bit eq))
          ∙ RP.0RightAnnihilates (monomial u))
      choose (suc k) eq = cong (M.scale (Gradient.bit (V.lookup i v)))
          (cong monomial (lower-add-right i u v k eq) ∙ monomial-product u (lower i v))
        ∙ scale-right (Gradient.bit (V.lookup i v)) (monomial u) (monomial (lower i v))

    shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
    shuffle a b c d = sym (add-assoc a b (c ⊞ d)) ∙ cong (a ⊞_)
      (add-assoc b c d ∙ cong (_⊞ d) (add-comm b c) ∙ sym (add-assoc c b d)) ∙ add-assoc a c (b ⊞ d)

  opaque
    on-monomials : ∀ i u v → D.derivative i (monomial u ⊗ monomial v)
      ≡ D.derivative i (monomial u) ⊗ monomial v ⊞ monomial u ⊗ D.derivative i (monomial v)
    on-monomials i u v = cong (D.derivative i) (sym (monomial-product u v)) ∙ M.on-monomial i (u +n-vec v)
      ∙ cong (λ b → M.scale b (monomial (lower i (u +n-vec v))))
          (cong Gradient.bit (lookup-add i u v) ∙ bit-add (V.lookup i u) (V.lookup i v))
      ∙ scale-add (Gradient.bit (V.lookup i u)) (Gradient.bit (V.lookup i v)) (monomial (lower i (u +n-vec v)))
      ∙ cong₂ _⊞_ (left-term i u v) (right-term i u v)
      ∙ cong₂ (λ p q → p ⊗ monomial v ⊞ monomial u ⊗ q) (sym (M.on-monomial i u)) (sym (M.on-monomial i v))

  private
    linear : (f g : P → P) → f z ≡ g z
      → (∀ p q → f (p ⊞ q) ≡ f p ⊞ f q)
      → (∀ p q → g (p ⊞ q) ≡ g p ⊞ g q)
      → (∀ v → f (monomial v) ≡ g (monomial v)) → ∀ p → f p ≡ g p
    linear f g nil f+ g+ basis p = PT.rec (setP (f p) (g p)) finish (span p)
      where
      on-list : ∀ xs → f (sumPoly xs) ≡ g (sumPoly xs)
      on-list [] = nil
      on-list (v ∷ vs) = f+ (monomial v) (sumPoly vs)
        ∙ cong₂ _⊞_ (basis v) (on-list vs) ∙ sym (g+ (monomial v) (sumPoly vs))
      finish : (Σ[ xs ∈ List Mon ] (sumPoly xs ≡ p)) → f p ≡ g p
      finish (xs , same) = cong f (sym same) ∙ on-list xs ∙ cong g same

  module Rule (i : Fin N) where
    private
      d : P → P
      d = D.derivative i
      left right : P → P → P
      left p q = d (p ⊗ q)
      right p q = d p ⊗ q ⊞ p ⊗ d q
      left-zero₁ : ∀ q → left z q ≡ z
      left-zero₁ q = cong d (RP.0LeftAnnihilates q) ∙ D.zero i
      left-zero₂ : ∀ p → left p z ≡ z
      left-zero₂ p = cong d (RP.0RightAnnihilates p) ∙ D.zero i
      right-zero₁ : ∀ q → right z q ≡ z
      right-zero₁ q = cong₂ _⊞_
        (cong (_⊗ q) (D.zero i) ∙ RP.0LeftAnnihilates q) (RP.0LeftAnnihilates (d q)) ∙ add-unit z
      right-zero₂ : ∀ p → right p z ≡ z
      right-zero₂ p = cong₂ _⊞_ (RP.0RightAnnihilates (d p))
        (cong (p ⊗_) (D.zero i) ∙ RP.0RightAnnihilates p) ∙ add-unit z
      left-add₁ : ∀ p s q → left (p ⊞ s) q ≡ left p q ⊞ left s q
      left-add₁ p s q = cong d (R.·DistL+ p s q) ∙ D.add i (p ⊗ q) (s ⊗ q)
      left-add₂ : ∀ p q s → left p (q ⊞ s) ≡ left p q ⊞ left p s
      left-add₂ p q s = cong d (R.·DistR+ p q s) ∙ D.add i (p ⊗ q) (p ⊗ s)
      right-add₁ : ∀ p s q → right (p ⊞ s) q ≡ right p q ⊞ right s q
      right-add₁ p s q = cong₂ _⊞_
        (cong (_⊗ q) (D.add i p s) ∙ R.·DistL+ (d p) (d s) q) (R.·DistL+ p s (d q))
        ∙ shuffle (d p ⊗ q) (d s ⊗ q) (p ⊗ d q) (s ⊗ d q)
      right-add₂ : ∀ p q s → right p (q ⊞ s) ≡ right p q ⊞ right p s
      right-add₂ p q s = cong₂ _⊞_ (R.·DistR+ (d p) q s)
        (cong (p ⊗_) (D.add i q s) ∙ R.·DistR+ p (d q) (d s))
        ∙ shuffle (d p ⊗ q) (d p ⊗ s) (p ⊗ d q) (p ⊗ d s)

    opaque
      leibniz : ∀ p q → D.derivative i (p ⊗ q)
        ≡ D.derivative i p ⊗ q ⊞ p ⊗ D.derivative i q
      leibniz p q = linear (λ u → left u q) (λ u → right u q)
        (left-zero₁ q ∙ sym (right-zero₁ q)) (λ u v → left-add₁ u v q) (λ u v → right-add₁ u v q)
        (λ u → linear (left (monomial u)) (right (monomial u))
          (left-zero₂ (monomial u) ∙ sym (right-zero₂ (monomial u)))
          (left-add₂ (monomial u)) (right-add₂ (monomial u)) (on-monomials i u) q) p
