{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondIdentify where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; pred-≤-pred; Trichotomy; lt; eq; gt; _≟_)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; lookup; map)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (inj-toℕ)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Hopf.MilnorFiniteProfiles using (unitVec)
open import Hopf.MilnorPrefixParity using (Mask)
open import Hopf.MilnorPrefixMasks using (zeroMask)
open import Hopf.MilnorPolynomialSecondMasks using (pair-label; pair-nonzero)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialDerivativeCommutation as Commutation
import Hopf.MilnorPolynomialMixedSupport as Support
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialResidueProduct as Inclusion
import Hopf.MilnorPolynomialSecondBlocks as Extraction
import Hopf.MilnorPolynomialSecondGradientBase as Gradient
import Hopf.MilnorPolynomialSecondGradientProduct as GradientProduct
import Hopf.MilnorPolynomialSecondOrder as Second
import Hopf.MilnorPolynomialSecondMixed as Mixed

private
  lookup-map : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} {n}
    (f : A → B) (xs : Vec A n) i → lookup i (map f xs) ≡ f (lookup i xs)
  lookup-map f (x ∷ xs) fz = refl
  lookup-map f (x ∷ xs) (fs i) = lookup-map f xs i

  lookup-basis : ∀ {n} (i : Fin n) → lookup i (Generators.basis n) ≡ unitVec i
  lookup-basis fz = refl
  lookup-basis (fs i) = lookup-map (0 ∷_) (Generators.basis _) i
    ∙ cong (0 ∷_) (lookup-basis i)

module At (N m : ℕ) where
  open Polynomial.At N
  module V = Generators.At N
  module D = Derivative.At N
  module Comm = Commutation.At N
  module B = Blocks.At N
  module S = Scaling.At N
  module G = Gradient.At N m
  module Products = GradientProduct.At N m
  module E = Extraction.At N
  module L = Second.At N ring

  correction : P → P → P
  correction p q = G.gradient (λ i → D.derivative i p) ⊗ G.gradient (λ i → D.derivative i q)

  private
    lookup-variable : ∀ i → lookup i V.variables ≡ monomial (unitVec i)
    lookup-variable i = lookup-map monomial (Generators.basis N) i ∙ cong monomial (lookup-basis i)

  module With (raw : P → P) (laws : L.Laws (S.step m) correction raw)
    (variables : ∀ i → Σ[ q ∈ P ] (S.step m q ≡ raw (monomial (unitVec i)))) where

    module Pair (i j : Fin N) (hi : toℕ i ≤ m) (hj : toℕ j ≤ m) (order : toℕ i < toℕ j) where
      module Q = Mixed.At N i j
      private
        mask : Mask m N
        mask = pair-label m i j hi hj order

      coefficient : P → P
      coefficient p = B.block m mask (raw p)

      private
        step-zero : ∀ q → B.block m mask (S.step m q) ≡ z
        step-zero q = cong (B.block m mask) (sym (Inclusion.At.include-zero N m q))
          ∙ E.block-other m mask (zeroMask m N)
            (λ same → pair-nonzero m i j hi hj order (sym same)) q

        on-variable : ∀ k → coefficient (monomial (unitVec k)) ≡ z
        on-variable k = cong (B.block m mask) (sym (snd (variables k)))
          ∙ step-zero (fst (variables k))

        coefficient-laws : L.Laws (λ p → p) Q.cross coefficient
        L.Laws.at-zero coefficient-laws = cong (B.block m mask) (L.Laws.at-zero laws) ∙ E.block-zero m mask
        L.Laws.at-one coefficient-laws = cong (B.block m mask) (L.Laws.at-one laws) ∙ E.block-zero m mask
        L.Laws.additive coefficient-laws p q = cong (B.block m mask) (L.Laws.additive laws p q)
          ∙ E.block-add m mask (raw p) (raw q)
        L.Laws.product coefficient-laws p q = cong (B.block m mask) (L.Laws.product laws p q)
          ∙ E.block-add m mask ((S.step m p ⊗ raw q) ⊞ (S.step m q ⊗ raw p)) (correction p q)
          ∙ cong₂ _⊞_
            (E.block-add m mask (S.step m p ⊗ raw q) (S.step m q ⊗ raw p)
              ∙ cong₂ _⊞_ (E.scalar m mask p (raw q)) (E.scalar m mask q (raw p)))
            (Products.read i j hi hj order (λ k → D.derivative k p) (λ k → D.derivative k q))

        same-variables : ∀ k → coefficient (lookup k V.variables) ≡ Q.mixed (lookup k V.variables)
        same-variables k = cong coefficient (lookup-variable k) ∙ on-variable k
          ∙ sym (Q.on-variable k) ∙ cong Q.mixed (sym (lookup-variable k))

        module Compare = L.Compare (λ p → p) Q.cross coefficient Q.mixed coefficient-laws Q.laws same-variables

      opaque
        identified : ∀ p → B.block m mask (raw p) ≡ D.derivative i (D.derivative j p)
        identified = Compare.all

        vanishes : ∀ p → raw p ≡ z → D.derivative i (D.derivative j p) ≡ z
        vanishes p gone = sym (identified p) ∙ cong (B.block m mask) gone ∙ E.block-zero m mask

    opaque
      kernel : ∀ p → raw p ≡ z → Support.At.MixedZero N (suc m) p
      kernel p gone i j hi hj apart = choose (toℕ i ≟ toℕ j)
        where
        choose : Trichotomy (toℕ i) (toℕ j) → D.derivative i (D.derivative j p) ≡ z
        choose (lt order) = Pair.vanishes i j (pred-≤-pred hi) (pred-≤-pred hj) order p gone
        choose (eq same) = Empty.rec (apart (inj-toℕ same))
        choose (gt order) = Comm.commute i j p
          ∙ Pair.vanishes j i (pred-≤-pred hj) (pred-≤-pred hi) order p gone
