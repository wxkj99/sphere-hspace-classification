module Hopf.CriticalGeometryInputs where

open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Hopf.RelationRows using (Colon; RowExact)
open import Hopf.LowValues using (V)
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalBaseDetection as Base
import Hopf.CriticalBaseRemainder as Remainder
import Hopf.CriticalBockstein as Bockstein
import Hopf.CriticalBaseNormalization as Normalization
import Hopf.CriticalBaseComparison as Comparison
import Hopf.CriticalHeightNormalization as HeightNormalization
import Hopf.CriticalFullRelation as FullRelation
import Hopf.CriticalLowerRows as LowerRows
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightEvaluation as Evaluation
import Hopf.HeightInductionSupport as Support
import Hopf.RelationTopRow as TopRow
import Hopf.HeightAdemCertificate as Certificate
import Hopf.CriticalHeightPolynomialPairing as Polynomial
import Hopf.CriticalHeightComparison as HeightComparison
import Hopf.CriticalHeightAlgebra as HeightAlgebra
import Hopf.CriticalHeightGamma as Gamma
import Hopf.CriticalIntegralPrimitiveValue as PrimitiveValue
open import Hopf.Algebra using (normalizedCycles)
open import Cubical.Foundations.Prelude using (_,_)

-- C2.1: Sq¹ of the specified integral reduction is zero. The checked
-- proof uses H^(n+1)(K(ℤ,n);F₂)=0, propagated from the K(ℤ,2) row.
bockstein : Integral.Bockstein
bockstein = Bockstein.bockstein

-- C2.2: the finite integral-fiber/primitive-coproduct calculation. The
-- map lands in the explicit IntegralFiber 12 and carries both required
-- values. The Bockstein family is an explicit input to this calculation.
primitive-value : Integral.PrimitiveValue
primitive-value = PrimitiveValue.primitive-value

-- C2.3: cofiber exactness for E₁₂ after the already checked matrix-column
-- identities. The remaining term is an actual operation in A₁₀.
base-comparison : Base.Comparison
base-comparison = Comparison.comparison

-- C2.4: the finite primary calculation A₁₀(σ¹⁰y)=0.
base-primary-remainder : Base.PrimaryRemainder
base-primary-remainder = Remainder.vanishes

-- C2.5: change from the explicit cycle to the chosen normalized z₀₂.
-- Its difference is a degree-5 cycle over the first two coordinates;
-- relation generation and odd-degree vanishing give the comparison.
base-normalization : Base.Normalization
base-normalization = Normalization.normalization

-- CH.1: the six-state Adem certificate is proved at every height by
-- the checked height-zero table and the low-bit doubling theorem.
six-state-adem : (j : ℕ) → 2 ≤ j → Support.Height.FiniteAdem j
six-state-adem j large = Certificate.certificate j

-- CH.2: form Z′, expand it by G, perform the six-term coefficient
-- pairing, and compare the corresponding secondary classes. All terms
-- besides Gamma₀ⱼ are removed using the two supplied low-value theorems.
height-comparison : (j : ℕ) (large : 2 ≤ j) → Colon (suc j) → V j → V (suc j)
  → Evaluation.At.WithCertificate.ComparisonData j large (six-state-adem j large)
height-comparison j large col low next-low =
  HeightAlgebra.At.Expansion.Gamma j large normalizedCycles col ,
  HeightComparison.At.comparison j large col low next-low ,
  Gamma.At.gamma-on j large normalizedCycles (six-state-adem j large) col

-- CH.3: identify the six-state bit with the actual primary action on
-- the specified suspended polynomial class.
height-polynomial-pairing : (j : ℕ) (large : 2 ≤ j)
  → Evaluation.At.WithCertificate.PolynomialPairing j large (six-state-adem j large)
height-polynomial-pairing j large = Polynomial.polynomial j large (six-state-adem j large)

-- CH.4: the top G row in total degree 2^(j+1)+1 is now proved directly
-- by admissible spanning and the last-letter degree bound. Together
-- with the preceding rows it closes the normalization consumer.
height-top-row : (j : ℕ) → 2 ≤ j → RowExact j j
height-top-row = TopRow.top-row

height-normalization : (j : ℕ) (large : 2 ≤ j) → V (suc j) → Height.At.Normalization j large
height-normalization j large = HeightNormalization.At.normalization j large
  (FullRelation.complete (LowerRows.prefix j) (height-top-row j large))
