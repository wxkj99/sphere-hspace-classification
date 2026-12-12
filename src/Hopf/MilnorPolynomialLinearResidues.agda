{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialLinearResidues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; isProp≤)
open import Cubical.Data.Vec.Base using (replicate)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (inj-toℕ; toℕ<n; weakenRespToℕ; fromℕ'; toFromId')
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Hopf.MilnorPolynomialLinearCoordinates as Coordinates
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialResidueProduct as Product
import Hopf.MilnorPolynomialResidueSum as Residues
import Hopf.MilnorPolynomialMixedSupport as Mixed
import Hopf.MilnorFinitePrefixSum as Prefix
open import Hopf.MilnorPrefixParity using (Mask; bits; halves; offset; join; join-split)
open import Hopf.MilnorPrefixMasks using (zeroMask; zero-offset; discreteMask)
open import Hopf.MilnorPrefixMaskSingles using (single; single-active; single-nonzero; single-injective; offset-single)

module At (m r : ℕ) where
  open Coordinates.At m r
  module C = Coefficients.At N
  module B = Blocks.At N
  module R = Product.At N
  module M = Mixed.At N

  yindex-value : ∀ i → toℕ (yindex i) ≡ toℕ i
  yindex-value i = Prefix.left-value _ ∙ weakenRespToℕ i

  active : ∀ i → toℕ (yindex i) < m
  active i = subst (_< m) (sym (yindex-value i)) (toℕ<n i)

  mask : Fin (suc m) → Mask m N
  mask fz = zeroMask m N
  mask (fs i) = single m (yindex i) (active i)

  injective : ∀ i k → mask i ≡ mask k → i ≡ k
  injective fz fz same = refl
  injective fz (fs k) same = Empty.rec (single-nonzero m (yindex k) (active k) (sym same))
  injective (fs i) fz same = Empty.rec (single-nonzero m (yindex i) (active i) same)
  injective (fs i) (fs k) same = cong fs (inj-toℕ (sym (yindex-value i)
    ∙ cong toℕ (single-injective m (yindex i) (yindex k) (active i) (active k) same)
    ∙ yindex-value k))

  module F = Residues.At.Family N m (suc m) mask injective

  e-offset : ∀ i → e i ≡ monomial (offset m (mask i))
  e-offset fz = sym (cong monomial (zero-offset m N))
  e-offset (fs i) = sym (cong monomial (offset-single m (yindex i) (active i)))

  covers : (k : Fin N) (small : toℕ k < m) → Σ[ i ∈ Fin (suc m) ] (mask i ≡ single m k small)
  covers k small = fs i , cong single-active (Σ≡Prop (λ _ → isProp≤) same)
    where
    i : Fin m
    i = fromℕ' m (toℕ k) small
    same : yindex i ≡ k
    same = inj-toℕ (yindex-value i ∙ toFromId' m (toℕ k) small)

  private
    search : ∀ n (f : Fin n → Mask m N) s → Dec (Σ[ i ∈ Fin n ] (f i ≡ s))
    search zero f s = no (λ { (() , _) })
    search (suc n) f s = choose (discreteMask m N (f fz) s) (search n (λ i → f (fs i)) s)
      where
      choose : Dec (f fz ≡ s) → Dec (Σ[ i ∈ Fin n ] (f (fs i) ≡ s))
        → Dec (Σ[ i ∈ Fin (suc n) ] (f i ≡ s))
      choose (yes same) rest = yes (fz , same)
      choose (no apart) (yes (i , same)) = yes (fs i , same)
      choose (no apart) (no absent) = no λ { (fz , same) → apart same ; (fs i , same) → absent (i , same) }

  opaque
    linear-includes : ∀ f → linear f ≡ F.collect f
    linear-includes f = Sum.congruent (suc m) _ _ λ i → cong (_⊗ S.step m (f i)) (e-offset i)
      ∙ sym (R.include-product m (mask i) (f i))

    read : ∀ f i v → C.coefficient (linear f) (join m v (mask i)) ≡ C.coefficient (f i) v
    read f i v = cong (λ p → C.coefficient p (join m v (mask i))) (linear-includes f) ∙ F.read f i v

    zero-kernel : ∀ f → linear f ≡ z → ∀ i → f i ≡ z
    zero-kernel f gone i = C.zero-kernel (f i) λ v → sym (read f i v)
      ∙ cong (λ p → C.coefficient p (join m v (mask i))) gone

    outside : ∀ f s → (∀ i → ¬ (mask i ≡ s)) → ∀ v → C.coefficient (linear f) (join m v s) ≡ false
    outside f s absent v = cong (λ p → C.coefficient p (join m v s)) (linear-includes f) ∙ F.outside f s absent v

    coefficients : P → Fin (suc m) → P
    coefficients p i = B.block m (mask i) p

    reconstruct : ∀ p → M.MixedZero m p → linear (coefficients p) ≡ p
    reconstruct p mixed = C.separates (linear (coefficients p)) p at
      where
      f : Fin (suc m) → P
      f = coefficients p
      at : ∀ v → C.coefficient (linear f) v ≡ C.coefficient p v
      at v = choose (search (suc m) mask (bits m v))
        where
        choose : Dec (Σ[ i ∈ Fin (suc m) ] (mask i ≡ bits m v))
          → C.coefficient (linear f) v ≡ C.coefficient p v
        choose (yes (i , same)) = cong (C.coefficient (linear f)) (sym target)
          ∙ read f i (halves m v) ∙ B.coefficient-block m (mask i) p (halves m v)
          ∙ cong (C.coefficient p) target
          where
          target : join m (halves m v) (mask i) ≡ v
          target = cong (join m (halves m v)) same ∙ join-split m v
        choose (no absent) = cong (C.coefficient (linear f)) (sym (join-split m v))
          ∙ outside f (bits m v) (λ i same → absent (i , same)) (halves m v)
          ∙ sym (cong (C.coefficient p) (sym (join-split m v))
            ∙ M.sparse m p mixed (halves m v) (bits m v)
              (λ same → absent (fz , sym same))
              (λ k small same → absent (fst (covers k small) , snd (covers k small) ∙ sym same)))
