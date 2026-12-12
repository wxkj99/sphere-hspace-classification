{-# OPTIONS --lossy-unification #-}
module Hopf.FiberFiniteCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet; isFinSetBool; isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiberDisc)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Pushout.Base using (cofib)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.Dimensions using (pow2)
open import Hopf.ActionLaws using (zeroH)
import Hopf.PrimaryFiber as S
import Hopf.FiberComparison as FC
import Hopf.FiberFiniteEM as EMFinite
import Hopf.FiberFiniteLoops as LoopsFinite
import Hopf.FiberFiniteKernel as Kernel
import Hopf.FiberBottomRank as Bottom
import Hopf.SecondaryUniqueness as Uniqueness

opaque
  bottom : (j k : ℕ) → isFinSet (S.H (2 + k) (S.F j (2 + k)))
  bottom j k = EquivPresIsFinSet
    (value , isEmbedding×isSurjection→isEquiv (injEmbedding ST.squash₂ injective , onto))
    isFinSetBool
    where
    m : ℕ
    m = 2 + k
    value : Bool → S.H m (S.F j m)
    value false = zeroH m
    value true = S.u j m
    injective : ∀ {b c} → value b ≡ value c → b ≡ c
    injective {false} {false} h = refl
    injective {true} {true} h = refl
    injective {false} {true} h = Empty.rec (Bottom.At.u-nonzero j k (sym h))
    injective {true} {false} h = Empty.rec (Bottom.At.u-nonzero j k h)
    onto : isSurjection value
    onto x = choose (Bottom.At.rank j k x)
      where
      choose : (x ≡ zeroH m) ⊎ (x ≡ S.u j m) → PT.∥ fiber value x ∥₁
      choose (inl h) = PT.∣ false , sym h ∣₁
      choose (inr h) = PT.∣ true , sym h ∣₁

module Above (j k r : ℕ) (positive : 1 ≤ r)
  (short : suc r < 2 + k) (low : r < pow2 (suc j)) where
  private
    m : ℕ
    m = 2 + k
    n : ℕ
    n = m + r
    a : EM∙ ℤ/2 m →∙ (S.B j m , S.b₀ j m)
    a = S.primary j m , S.primary₀ j m
    module C = FC.EMComparison j m a
    mono : (x y : S.H n (S.F j m))
      → S.restrict j m n x ≡ S.restrict j m n y → x ≡ y
    mono = Uniqueness.At.restriction-mono j m (suc r)
      (suc-≤-suc positive) low (≤-trans ≤-sucℕ short)
    module K = Kernel.At (EM∙ ℤ/2 m) (S.B j m , S.b₀ j m) a (suc (k + r))
    module I = K.Injective mono

    stable : suc (suc n) ≤ m + m
    stable = subst (_≤ m + m)
      (+-suc m (suc r) ∙ cong suc (+-suc m r)) (≤-+ˡ {k = m} short)

    opaque
      finite-loops : isFinSet (S.H n (S.ΩB j m))
      finite-loops = LoopsFinite.finite j m n zero-<suc
        (suc-≤-suc (suc-≤-suc zero-≤)) (≤-trans ≤-sucℕ stable)

      finite-cofiber : isFinSet (S.H (suc n) (cofib (S.ell j m)))
      finite-cofiber = EquivPresIsFinSet
        (isoToEquiv (C.range (suc n) (suc-≤-suc stable) zero-<suc))
        (EMFinite.finite m (suc n) zero-<suc zero-<suc stable)

  opaque
    finite : isFinSet (S.H n (S.F j m))
    finite = EquivPresIsFinSet (isoToEquiv (invIso I.cohomology))
      (isFinSetFiberDisc (_ , finite-loops) _ (isFinSet→Discrete finite-cofiber)
        K.T.δ (zeroH (suc n)))

-- Exactly the rows required for the bounded cup-coordinate construction.
opaque
  finite : (j m r : ℕ) → 2 ≤ m → suc r < m → r < pow2 (suc j)
    → isFinSet (S.H (m + r) (S.F j m))
  finite j zero r bad short low = Empty.rec (¬-<-zero bad)
  finite j (suc zero) r bad short low = Empty.rec (¬-<-zero (pred-≤-pred bad))
  finite j (suc (suc k)) zero mp short low =
    subst (λ n → isFinSet (S.H n (S.F j (2 + k)))) (sym (+-zero (2 + k))) (bottom j k)
  finite j (suc (suc k)) (suc r) mp short low = Above.finite j k (suc r) zero-<suc short low
