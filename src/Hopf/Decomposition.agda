module Hopf.Decomposition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; +-assoc; +-comm; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.Cohomology.EilenbergMacLane.Base as EMH
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Hopf.Algebra as Alg using (pow2)
open import Hopf.Dimensions using (pow2-positive; positive-pred)
import Hopf.Secondary as S
import Hopf.FiberRestriction as R
import Hopf.BarLinearity as BL
import Hopf.ScalarDecomposition as Scalars
import Hopf.TestCoefficient as Coefficient
import Hopf.LowValuesProductDescent as Descent
import Hopf.LowValuesGeometry as Geometry
import Hopf.SuspendedDetectorParity as Parity
open import Hopf.DetectorCartan using (even-row)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST

private
  align : ∀ M b v d → b + suc v ≡ suc d → (M + v) + b ≡ M + d
  align M b v d path = sym (+-assoc M v b) ∙ cong (M +_)
    (+-comm v b ∙ cong predℕ (sym (+-suc b v) ∙ path))

module At (k : ℕ) (high : 3 ≤ k) where
  d = pow2 (suc k)
  M = suc d
  X = S.F k M
  target = M + d
  baseSquare : S.H target X
  baseSquare = S.pull target (S.p k M) (S.rho M d (Alg.Sq d))

  intermediate : (t : Alg.J k) → S.H (M + predℕ (Alg.weight t)) X
  intermediate t = S.pull (M + predℕ (Alg.weight t)) (S.forget (Alg.jOf t) k M (Alg.j≤k t))
    (S.φ (Alg.iOf t) (Alg.jOf t) M (Alg.i≤j t) (Alg.gap t) bound)
    where
    bound : Alg.weight t ≤ M
    bound = Alg.bDegree k t , Alg.balance k t

  term-degree : (t : Alg.J k) → (M + predℕ (Alg.weight t)) + Alg.bDegree k t ≡ target
  term-degree t = align M (Alg.bDegree k t) (predℕ (Alg.weight t)) d
    (cong (Alg.bDegree k t +_) (positive-pred _ (≤-trans (pow2-positive (Alg.iOf t)) ≤SumLeft)) ∙ Alg.balance k t)

  rhsTerm : Alg.J k → S.H target X
  rhsTerm t = subst (λ n → S.H n X) (term-degree t)
    (S.act (M + predℕ (Alg.weight t)) (Alg.bDegree k t) (Alg.coefficients k high t) (intermediate t))

  zeroH : S.H target X
  zeroH = EMH.0ₕ target {G = ℤ/2}

  rhs : S.H target X
  rhs = Alg.foldJ k zeroH (EMH._+ₕ_ {n = target} {G = ℤ/2}) rhsTerm

  -- D1: B's relation kills the restriction to ΩB, not rhs itself.
  restrict-zero : S.restrict k M target rhs ≡ S.restrict k M target zeroH
  restrict-zero = FR.restrict-rhs-evaluate term-degree
    ∙ BL.action-sum-zero k M (BL.loopClasses k M) Alg.normalizedCycles
        (Alg.coefficients k high) term-degree (Alg.vanishes (Alg.theoremB Alg.normalizedCycles k high))
    where module FR = R.At k high

  -- D2: fiber exactness at 2M−1, then A′ (d < M) and the low ideal.
  scalar : S.restrict k M target rhs ≡ S.restrict k M target zeroH
         → PT.∥ (rhs ≡ zeroH) ⊎ (rhs ≡ baseSquare) ∥₁
  scalar = Scalars.Fiber.scalar k rhs

  -- D3: test on ΣK(ℤ,2); V_k, C at t=1 and B's distinguished
  -- coefficient give σ(y^(2h)) ≠ 0, so λ cannot be zero.
  private
    k≥2 : 2 ≤ k
    k≥2 = ≤-trans ≤-sucℕ high
    module Test = S.C₁ k 1 k≥2

    -- V_k is independent of the critical evaluation; don't use C recursively.
    module Bottom = S.C₁ k 0 k≥2
    LowValues : Type
    LowValues = (g : S.P → S.F k Bottom.m) → S.pull Bottom.m g (S.u k Bottom.m) ≡ Bottom.input
      → (e : ℕ) → 0 < e → e < pow2 k → (η : S.H (Bottom.m + e) (S.F k Bottom.m))
      → S.pull (Bottom.m + e) g η ≡ EMH.0ₕ (Bottom.m + e) {G = ℤ/2}

    -- The finite product geometry has three independently typed inputs.
    -- Their checked assembly and the entire descent live outside D.
    product-rows : Descent.ProductRows
    product-rows = Geometry.product-rows

    low-values : LowValues
    low-values = Geometry.low-values k

    test-coefficient : LowValues → Test.CriticalValue → ¬ (rhs ≡ zeroH)
    test-coefficient low critical = Coefficient.At.test-coefficient k high
      Row.pairs Row.small Row.nonzero low critical
      (λ t → Alg.bDegree k t , Alg.balance k t) term-degree
      where module Row = Parity.FromRow.At even-row k high

  detected : ¬ (rhs ≡ zeroH)
  detected = test-coefficient low-values Test.C

  D : baseSquare ≡ rhs
  D = PT.rec (ST.squash₂ baseSquare rhs) select (scalar restrict-zero)
    where
    select : (rhs ≡ zeroH) ⊎ (rhs ≡ baseSquare) → baseSquare ≡ rhs
    select (inl vanishes) = Empty.rec (detected vanishes)
    select (inr equal) = sym equal
