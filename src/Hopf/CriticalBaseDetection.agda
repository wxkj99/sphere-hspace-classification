module Hopf.CriticalBaseDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Hopf.AdemPresentation using (Op)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-pull)
open import Hopf.SquareStability using (sqClass)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBaseCycle as Cycle
import Hopf.CriticalBasePolynomial as Poly
import Hopf.CriticalDetection as Detection

u : Core.H 12 (typ Aux.E)
u = ST.∣ fst ∣₂

standard : Core.H 22 (Core.F 2 18)
standard = Core.L 2 5 18 Cycle.standard (3 , refl) (3 , refl) (13 , refl) .fst .fst

module Target = Core.Critical 2 10 ≤-refl

-- The geometric primitive-coproduct calculation has exactly these two
-- outputs on the same map into the explicit E₁₂.
PsiValue : Type
PsiValue = (p : Aux.Psi.Extension) → PT.∥ Σ[ g ∈ (Core.SuspP 10 → typ Aux.E) ]
  ((Core.pull 12 g u ≡ Poly.input) × (Core.pull 16 g (fst p) ≡ Poly.psi-output)) ∥₁

-- A comparison on E₁₂, before evaluating on P. The correction is a
-- primary operation of degree 10, supplied only under truncation.
Comparison : Type
Comparison = (D : Aux.Diagram.Diagram) (p : Aux.Psi.Extension)
  → PT.∥ Σ[ a ∈ Op 10 ]
    (Core.pull 22 (fst (Aux.Chosen.T D)) standard
      ≡ plusH 22 (sqClass 16 6 (fst p)) (Core.act 12 10 a u)) ∥₁

PrimaryRemainder : Type
PrimaryRemainder = (a : Op 10) → Core.act 12 10 a Poly.input ≡ zeroH 22

-- This is the low-degree change from the explicit cycle to the fixed
-- normalized cycle. It asserts equality of the two secondary values,
-- independently of either value's being nonzero.
Normalization : Type
Normalization = (g : Core.SuspP 10 → Core.F 2 18)
  → Core.pull 18 g (Core.u 2 18) ≡ Poly.next-input
  → Core.pull 22 g Target.operation ≡ Core.pull 22 g standard

private
  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : Core.H n Z)
    → Core.pull n f (Core.pull n g a) ≡ Core.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  square-pull : ∀ {X Y : Type} m r (f : X → Y) (a : Core.H m Y)
    → Core.pull (m Cubical.Data.Nat.+ r) f (sqClass m r a) ≡ sqClass m r (Core.pull m f a)
  square-pull m r f = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

-- All lifts, matrix representatives, and comparison representatives are
-- eliminated under the observation's propositional truncation.
detect : PsiValue → Comparison → PrimaryRemainder → Normalization → Detection.At.Observation 2 ≤-refl
detect psiValue compare remainder normalize = PT.rec2 PT.squash₁
  (λ D p → PT.rec PT.squash₁ (λ { (g , covers , value) →
    PT.map (finish D p g covers value) (compare D p) }) (psiValue p)) Aux.maps Aux.auxiliary
  where
  finish : (D : Aux.Diagram.Diagram) (p : Aux.Psi.Extension) (g : Core.SuspP 10 → typ Aux.E)
    → Core.pull 12 g u ≡ Poly.input → Core.pull 16 g (fst p) ≡ Poly.psi-output
    → Σ[ a ∈ Op 10 ] (Core.pull 22 (fst (Aux.Chosen.T D)) standard
        ≡ plusH 22 (sqClass 16 6 (fst p)) (Core.act 12 10 a u))
    → Σ ℕ (Detection.At.Witness 2 ≤-refl)
  finish D p g covers value (a , comparison) = 10 , tg , next-covers , λ killed →
    Poly.output-nonzero (sym evaluation ∙ killed)
    where
    tg : Core.SuspP 10 → Core.F 2 18
    tg x = fst (Aux.Chosen.T D) (g x)
    next-covers : Core.pull 18 tg (Core.u 2 18) ≡ Poly.next-input
    next-covers = cong (λ x → sqClass 14 4 (sqClass 12 2 x)) covers ∙ Poly.theta-input
    standard-value : Core.pull 22 tg standard ≡ Poly.output
    standard-value = sym (pull-comp 22 g (fst (Aux.Chosen.T D)) standard)
      ∙ cong (Core.pull 22 g) comparison
      ∙ sym (pull-plus 22 g (sqClass 16 6 (fst p)) (Core.act 12 10 a u))
      ∙ cong₂ (plusH 22) (square-pull 16 6 g (fst p) ∙ cong (sqClass 16 6) value ∙ Poly.psi-square)
        (sym (act-pull 12 10 a g u) ∙ cong (Core.act 12 10 a) covers ∙ remainder a)
      ∙ Coh.rUnitₕ 22 {G = ℤ/2} Poly.output
    evaluation : Core.pull 22 tg Target.operation ≡ Poly.output
    evaluation = normalize tg next-covers ∙ standard-value
