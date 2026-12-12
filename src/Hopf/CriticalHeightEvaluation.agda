{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.AdemPresentation using (Op)
open import Hopf.Dimensions using (pow2-positive)
open import Hopf.LoopingAction using (Gr; tag)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalHeightDetection as Height
import Hopf.SuspendedDetectorLift as Lifts
import Hopf.LiftIndependenceSuspension as Independence
import Hopf.HeightInductionSupport as Support

module At (j : ℕ) (large : 2 ≤ j) where
  module H = Height.At j large
  open H using (h; h₂; t; m; n; positive; output)
  module Old = Core.Critical j t large
  module Build = Lifts.At j m positive (Core.SuspP t , Core.baseP t)

  drop : typ H.M.ExtendedFiber → Core.F j m
  drop (x , p) = x , (λ i → fst (p i))

  -- No pointedness of the chosen extended lift is assumed. Pointed
  -- replacement and lift independence transfer the actual C_j value.
  old-value : ((s : ℕ) → Core.CriticalValue j s large)
    → (g : Core.SuspP t → typ H.M.ExtendedFiber)
    → Core.pull m g H.S.Lift.u ≡ H.S.input
    → Core.pull (m + h) (λ x → drop (g x)) Old.operation ≡ Old.output
  old-value previous g covers = PT.rec (ST.squash₂ _ _)
    (λ { ((g′ , based) , covers′) → Independence.Polynomial.independent j t h (pow2-positive j)
      h (pow2-positive j) Old.stable (≤-+-≤ (pow2-positive j) ≤-refl)
      Old.operation (λ x → drop (g x)) g′ covers covers′
      ∙ previous t g′ based covers′ })
    (Build.pointed-lift H.S.input H.S.small)

  gamma-degree = h + h₂
  run : Op gamma-degree → Gr (Core.SuspP t) → Gr (Core.SuspP t)
  run a (d , v) = tag (d + gamma-degree) (Core.act d gamma-degree a v)

  -- All terms other than Gamma_(0,j) have vanished before this equality:
  -- lower old classes by V_j, the new excess-h class by V_(j+1), the
  -- diagonal class by odd degree, and the primary remainder by its gap.
  ReducedComparison : Op gamma-degree → Type
  ReducedComparison gamma = (D : H.M.Diagram.Diagram)
    → (g : Core.SuspP t → typ H.M.ExtendedFiber)
    → Core.pull m g H.S.Lift.u ≡ H.S.input
    → tag (n + h₂) (Core.pull (n + h₂) (λ x → fst (H.M.Chosen.T D) (g x)) H.standard)
      ≡ run gamma (tag (m + h) (Core.pull (m + h) (λ x → drop (g x)) Old.operation))

  module WithCertificate (cert : Support.Height.FiniteAdem j) where
    module Pair = Support.Height.Certified j cert

    ComparisonData : Type
    ComparisonData = Σ[ gamma ∈ Op gamma-degree ]
      (ReducedComparison gamma × (Pair.gammaBit gamma ≡ true))

    -- A statement solely about the actual primary action on the known
    -- suspended polynomial. The six-state pairing chooses its bit.
    PolynomialPairing : Type
    PolynomialPairing = (gamma : Op gamma-degree) → Pair.gammaBit gamma ≡ true
      → run gamma (tag (m + h) Old.output) ≡ output

    value : ComparisonData → PolynomialPairing → H.Value
    value (gamma , comparison , bit) polynomial previous D g covers = comparison D g covers
      ∙ cong (run gamma) (cong (tag (m + h)) (old-value previous g covers))
      ∙ polynomial gamma bit
