{-# OPTIONS --safe #-}
module Hopf.MilnorZetaActionSlices where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; +-zero) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-refl; ≤-trans; ≤-sucℕ; <≤-trans; ¬-<-zero; <-irrefl)
open import Cubical.Data.FinData.Base using () renaming (zero to fz; suc to fs)
open import Cubical.Data.Vec.Base using (Vec; _∷_; replicate)
open import Cubical.Data.Vec.OperationsNat using (+n-vec-lid)
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.MilnorDyadicTrajectories using (equal; equal-hit; equal-miss)
import Hopf.MilnorPolynomialTShift as Shift
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorZetaActionEmbedding as Embedding
import Hopf.MilnorZetaActionPowers as Powers
import Hopf.MilnorZetaActionBounds as Bounds
open Bounds using (Slot; index; cost; cost-bound; positive-lower)

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)

  positive-miss : ∀ r → 0 < r → equal r 0 ≡ false
  positive-miss r positive = equal-miss r 0 λ same → ¬-<-zero (subst (0 <_) same positive)

  below-miss : ∀ r k → r < k → equal r k ≡ false
  below-miss r k small = equal-miss r k λ same → <-irrefl (subst (r <_) (sym same) small)

  above-miss : ∀ r k → k < r → equal r k ≡ false
  above-miss r k large = equal-miss r k λ same → <-irrefl (subst (k <_) same large)

module At (N : ℕ) where
  module M = Powers.At N
  module Z = M.Z
  module P = M.P
  module D = M.D
  module E = Embedding.At N
  module T = Shift.At N
  module PM = CommRingStr (snd P.ring)
  module TM = CommRingStr (snd D.T.ring)
  module Src = Bounds.Sum P.ring
  open M public using (η; powered)
  open M.ET using () renaming (_^_ to _^T_)

  module Read (r : ℕ) = Bounds.Natural D.T.ring P.ring (T.slice r) (Slice.At.slice-add N r)

  opaque
    parameter-power : ∀ k → D.parameter ^T k ≡ T.powerT k
    parameter-power zero = refl
    parameter-power (suc k) = cong (D.parameter TM.·_) (parameter-power k)
      ∙ cong D.T.monomial (cong (suc k ∷_) (+n-vec-lid (replicate {n = N} 0)))

    power-multiply : ∀ k p → (D.parameter ^T k) TM.· p ≡ T.shift k p
    power-multiply k p = cong (TM._· p) (parameter-power k) ∙ sym (T.shift-multiply k p)

    recurrence : ∀ m c → suc c ≤ N → D.total (powered m (suc c))
      ≡ T.embed (powered m (suc c)) TM.+ T.shift (pow2 (m +ℕ c)) (D.total (powered m c))
    recurrence m c small = M.recurrence m c small
      ∙ cong₂ TM._+_ (E.lift-reindex (powered m (suc c)))
        (power-multiply (pow2 (m +ℕ c)) (D.total (powered m c)))

    read-shifted : ∀ r k p → T.slice r (T.shift k (T.embed p)) ≡ T.pick (equal r k) p
    read-shifted r k = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → T.slice r (T.shift k (T.embed p)) ≡ T.pick (equal r k) p)
      (λ _ → PM.is-set _ _) (sym (T.pick-zero (equal r k)))
      (λ rs a → cong (λ q → T.pick (equal r q) (T.baseP rs a)) (+-zero k))
      (λ {p} {q} hp hq → cong₂ PM._+_ hp hq ∙ T.pick-add (equal r k) p q)

    term-shift : ∀ m c i → M.term m c i
      ≡ T.shift (cost m c i) (T.embed (powered m (index c i)))
    term-shift m c i = cong₂ TM._·_ (parameter-power (cost m c i))
      (E.lift-reindex (powered m (index c i)))
      ∙ sym (T.shift-multiply (cost m c i) (T.embed (powered m (index c i))))

    coefficients : ∀ r m c → c ≤ N → T.slice r (D.total (powered m c))
      ≡ Src.sum c (λ i → T.pick (equal r (cost m c i)) (powered m (index c i)))
    coefficients r m c small = cong (T.slice r) (M.expansion m c small)
      ∙ Read.sum r c (M.term m c)
      ∙ Src.congruent c _ _ (λ i → cong (T.slice r) (term-shift m c i)
        ∙ read-shifted r (cost m c i) (powered m (index c i)))

    constant : ∀ m c → c ≤ N → T.slice 0 (D.total (powered m c)) ≡ powered m c
    constant m zero small = coefficients 0 m 0 small
      ∙ cong (λ b → T.pick b (powered m 0)) (equal-hit 0)
    constant m (suc c) small = coefficients 0 m (suc c) small
      ∙ cong₂ PM._+_ (cong (λ b → T.pick b (powered m (suc c))) (equal-hit 0))
        (Src.all-zero c _ (λ i → cong (λ b → T.pick b (powered m (index c i)))
          (below-miss 0 (cost m (suc c) (fs i))
            (≤-trans (pow2-positive (m +ℕ c)) (positive-lower m c i)))))
      ∙ PM.+IdR (powered m (suc c))

    above : ∀ r m c → c ≤ N → pow2 (m +ℕ c) ≤ r
      → T.slice r (D.total (powered m c)) ≡ PM.0r
    above r m c small large = coefficients r m c small
      ∙ Src.all-zero c _ (λ i → cong (λ b → T.pick b (powered m (index c i)))
        (above-miss r (cost m c i) (<≤-trans (cost-bound m c i) large)))

    below : ∀ r m c → suc c ≤ N → 0 < r → r < pow2 (m +ℕ c)
      → T.slice r (D.total (powered m (suc c))) ≡ PM.0r
    below r m c small positive lower = cong (T.slice r) (recurrence m c small)
      ∙ Slice.At.slice-add N r (T.embed (powered m (suc c)))
        (T.shift (pow2 (m +ℕ c)) (D.total (powered m c)))
      ∙ cong₂ PM._+_
        (T.slice-embed r (powered m (suc c))
          ∙ cong (λ b → T.pick b (powered m (suc c))) (positive-miss r positive))
        (T.slice-below r (pow2 (m +ℕ c)) lower (D.total (powered m c)))
      ∙ PM.+IdL PM.0r

    leading : ∀ m c → suc c ≤ N
      → T.slice (pow2 (m +ℕ c)) (D.total (powered m (suc c))) ≡ powered m c
    leading m c small = cong (T.slice h) (recurrence m c small)
      ∙ Slice.At.slice-add N h (T.embed (powered m (suc c))) (T.shift h rest)
      ∙ cong₂ PM._+_
        (T.slice-embed h (powered m (suc c))
          ∙ cong (λ b → T.pick b (powered m (suc c))) (positive-miss h (pow2-positive (m +ℕ c))))
        (cong (λ r → T.slice r (T.shift h rest)) (sym (+-zero h))
          ∙ T.slice-shift h 0 rest ∙ constant m c (≤-trans ≤-sucℕ small))
      ∙ PM.+IdL (powered m c)
      where
      h : ℕ
      h = pow2 (m +ℕ c)
      rest : D.T.P
      rest = D.total (powered m c)

    double-zero : ∀ m c → suc c ≤ N
      → T.slice (pow2 (m +ℕ suc c)) (D.total (powered m (suc c))) ≡ PM.0r
    double-zero m c small = above (pow2 (m +ℕ suc c)) m (suc c) small ≤-refl
