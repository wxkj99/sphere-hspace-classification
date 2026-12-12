{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialEvenKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Data.Bool using (false)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Hopf.MilnorPrefixParity using (Mask; bits; halves; join; join-split)
open import Hopf.MilnorPrefixMasks using (zeroMask; discreteMask; zero-join)
import Hopf.MilnorPrefixEvenSeries as Series
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialReindex as Reindex
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialDerivative as Derivative

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module B = Blocks.At N
  module D = Derivative.At N

  PrefixKernel : ℕ → P → Type
  PrefixKernel m p = (i : Fin N) → toℕ i < m → D.derivative i p ≡ z

  opaque
    odd-zero : ∀ m p → PrefixKernel m p → ∀ v → ¬ (bits m v ≡ zeroMask m N) → C.coefficient p v ≡ false
    odd-zero m p kernel = Series.nonzero-mask m (C.coefficient p)
      (λ i small v → sym (D.coefficient-derivative i p v) ∙ cong (λ q → C.coefficient q v) (kernel i small))

    include-zero : ∀ m p → B.include m (zeroMask m N) p ≡ Scaling.At.step N m p
    include-zero m p = cong (λ f → Reindex.Linear.map N N f p) (funExt (zero-join m))

    project : ∀ m p → (∀ v → ¬ (bits m v ≡ zeroMask m N) → C.coefficient p v ≡ false)
      → p ≡ B.include m (zeroMask m N) (B.block m (zeroMask m N) p)
    project m p gone = C.separates p image at
      where
      s : Mask m N
      s = zeroMask m N
      q : P
      q = B.block m s p
      image : P
      image = B.include m s q
      at : ∀ v → C.coefficient p v ≡ C.coefficient image v
      at v = choose (discreteMask m N (bits m v) s)
        where
        choose : Dec (bits m v ≡ s) → C.coefficient p v ≡ C.coefficient image v
        choose (yes same) = cong (C.coefficient p) (sym join-value)
          ∙ sym (B.coefficient-block m s p (halves m v))
          ∙ sym (B.coefficient-include m s q (halves m v))
          ∙ cong (C.coefficient image) join-value
          where
          join-value : join m (halves m v) s ≡ v
          join-value = cong (join m (halves m v)) (sym same) ∙ join-split m v
        choose (no apart) = gone v apart ∙ sym
          (cong (C.coefficient image) (sym (join-split m v))
            ∙ B.coefficient-other m s (bits m v) (λ same → apart (sym same)) q (halves m v))

    factor : ∀ m p → PrefixKernel m p → Σ[ q ∈ P ] (Scaling.At.step N m q ≡ p)
    factor m p kernel = B.block m (zeroMask m N) p , sym
      (project m p (odd-zero m p kernel) ∙ include-zero m (B.block m (zeroMask m N) p))

    next-profile : ∀ j p → PrefixKernel (suc j) p
      → Σ[ q ∈ P ] (Scaling.At.profile N j p ≡ Scaling.At.profile N (suc j) q)
    next-profile j p kernel = q , cong (Scaling.At.profile N j) (sym same) ∙ Scaling.At.next N j q
      where
      pair : Σ[ q ∈ P ] (Scaling.At.step N (suc j) q ≡ p)
      pair = factor (suc j) p kernel
      q : P
      q = fst pair
      same : Scaling.At.step N (suc j) q ≡ p
      same = snd pair
