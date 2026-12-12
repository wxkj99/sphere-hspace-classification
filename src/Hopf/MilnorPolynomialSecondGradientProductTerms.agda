{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondGradientProductTerms where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤Dec; _≟_; Trichotomy; lt; eq; gt)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Data.FinData.Properties using (inj-toℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialResidueProduct as Product
import Hopf.MilnorPolynomialSecondBlocks as SecondBlocks
import Hopf.MilnorPolynomialSecondGradientBase as Base
import Hopf.MilnorPolynomialSecondGradientProductRing as Ring
import Hopf.MilnorPolynomialSecondMasks as Masks
open import Hopf.MilnorPrefixParity using (Mask; offset)
open import Hopf.MilnorPrefixMasks using (zeroMask)
open import Hopf.MilnorProfileResidues using (label)

twice-offset : ∀ {N} m (s : Mask m N)
  → Scaling.twiceFirst m (offset m s) ≡ offset m s +n-vec offset m s
twice-offset {N} zero s = sym (+n-vec-lid (replicate {n = N} 0))
twice-offset {zero} (suc m) s = refl
twice-offset {suc N} (suc m) (false , s) = cong (0 ∷_) (twice-offset m s)
twice-offset {suc N} (suc m) (true , s) = cong (2 ∷_) (twice-offset m s)

module At (N m : ℕ) where
  open Polynomial.At N
  module S = Scaling.At N
  module B = Blocks.At N
  module P = Product.At N
  module SB = SecondBlocks.At N
  module G = Base.At N m
  module R = CommRingStr (snd ring)
  module RT = RingTheory (CommRing→Ring ring)
  module H = IsCommRingHom (snd (S.stepHom m))

  monomial-product : ∀ u v → monomial u ⊗ monomial v ≡ monomial (u +n-vec v)
  monomial-product u v = refl

  opaque
    product : ∀ (s t : Mask m N) p q
      → B.include m s p ⊗ B.include m t q
        ≡ monomial (offset m s +n-vec offset m t) ⊗ S.step m (p ⊗ q)
    product s t p q = cong₂ _⊗_ (P.include-product m s p) (P.include-product m t q)
      ∙ Ring.At.interchange ring (monomial (offset m s)) (S.step m p) (monomial (offset m t)) (S.step m q)
      ∙ cong₂ _⊗_ (monomial-product (offset m s) (offset m t)) (sym (H.pres· p q))

    ordered : ∀ i k hi hk order p q
      → B.include m (label m i hi) p ⊗ B.include m (label m k hk) q
        ≡ B.include m (Masks.pair-label m i k hi hk order) (p ⊗ q)
    ordered i k hi hk order p q = product (label m i hi) (label m k hk) p q
      ∙ cong (λ v → monomial v ⊗ S.step m (p ⊗ q)) (sym (Masks.pair-offset m i k hi hk order))
      ∙ sym (P.include-product m (Masks.pair-label m i k hi hk order) (p ⊗ q))

    diagonal : ∀ s p q → B.include m s p ⊗ B.include m s q
      ≡ B.include m (zeroMask m N) (monomial (offset m s) ⊗ (p ⊗ q))
    diagonal s p q = product s s p q
      ∙ cong (λ v → monomial v ⊗ S.step m (p ⊗ q)) (sym (twice-offset m s))
      ∙ sym (H.pres· (monomial (offset m s)) (p ⊗ q))
      ∙ sym (P.include-zero m (monomial (offset m s) ⊗ (p ⊗ q)))

  module Pair (i j : Fin N) (hi : toℕ i ≤ m) (hj : toℕ j ≤ m) (order : toℕ i < toℕ j) where
    target : Mask m N
    target = Masks.pair-label m i j hi hj order

    opaque
      forward : ∀ p q → B.block m target (G.component i p ⊗ G.component j q) ≡ p ⊗ q
      forward p q = cong (B.block m target) (cong₂ _⊗_ (G.active i hi p) (G.active j hj q)
        ∙ ordered i j hi hj order p q) ∙ SB.block-include m target (p ⊗ q)

      backward : ∀ p q → B.block m target (G.component j p ⊗ G.component i q) ≡ p ⊗ q
      backward p q = cong (B.block m target) (R.·Comm (G.component j p) (G.component i q))
        ∙ forward q p ∙ R.·Comm q p

      miss : ∀ (a b : Fin N) → ¬ ((a ≡ i) × (b ≡ j)) → ¬ ((a ≡ j) × (b ≡ i))
        → ∀ p q → B.block m target (G.component a p ⊗ G.component b q) ≡ z
      miss a b noforward nobackward p q = choose (≤Dec (toℕ a) m) (≤Dec (toℕ b) m)
        where
        choose : Dec (toℕ a ≤ m) → Dec (toℕ b ≤ m)
          → B.block m target (G.component a p ⊗ G.component b q) ≡ z
        choose (no high) other = cong (B.block m target)
          (cong (_⊗ G.component b q) (G.inactive a high p) ∙ RT.0LeftAnnihilates (G.component b q)) ∙ SB.block-zero m target
        choose (yes ha) (no high) = cong (B.block m target)
          (cong (G.component a p ⊗_) (G.inactive b high q) ∙ RT.0RightAnnihilates (G.component a p)) ∙ SB.block-zero m target
        choose (yes ha) (yes hb) = cong (B.block m target) (cong₂ _⊗_ (G.active a ha p) (G.active b hb q))
          ∙ compare (toℕ a ≟ toℕ b)
          where
          compare : Trichotomy (toℕ a) (toℕ b)
            → B.block m target (B.include m (label m a ha) p ⊗ B.include m (label m b hb) q) ≡ z
          compare (lt ab) = cong (B.block m target) (ordered a b ha hb ab p q)
            ∙ SB.block-other m target (Masks.pair-label m a b ha hb ab)
              (λ same → noforward (Masks.pair-injective m a b i j ha hb hi hj ab order same)) (p ⊗ q)
          compare (gt ba) = cong (B.block m target)
              (R.·Comm (B.include m (label m a ha) p) (B.include m (label m b hb) q)
                ∙ ordered b a hb ha ba q p)
            ∙ SB.block-other m target (Masks.pair-label m b a hb ha ba)
              (λ same → nobackward (snd (Masks.pair-injective m b a i j hb ha hi hj ba order same) ,
                fst (Masks.pair-injective m b a i j hb ha hi hj ba order same))) (q ⊗ p)
          compare (eq same) = cong (B.block m target)
              (cong (B.include m (label m a ha) p ⊗_)
                (cong (λ t → B.include m t q) label-same)
                ∙ diagonal (label m a ha) p q)
            ∙ SB.block-other m target (zeroMask m N)
              (λ same → Masks.pair-nonzero m i j hi hj order (sym same))
              (monomial (offset m (label m a ha)) ⊗ (p ⊗ q))
            where
            label-same : label m b hb ≡ label m a ha
            label-same = cong (λ (x : Σ[ k ∈ Fin N ] (toℕ k ≤ m)) → label m (fst x) (snd x))
              (Cubical.Data.Sigma.Σ≡Prop (λ _ → Cubical.Data.Nat.Order.isProp≤) (sym (inj-toℕ same)))
