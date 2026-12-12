module Hopf.CriticalBaseIntegral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
open import Hopf.SquareStability using (sqClass)
open import Hopf.ActionLaws using (zeroH)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBasePolynomial as Poly
import Hopf.CriticalBaseDetection as Base

Kℤ : ℕ → Type
Kℤ = EM ℤAbGroup

reduction : (n : ℕ) → Kℤ n → Core.K n
reduction n = inducedFun-EM {G' = ℤAbGroup} {H' = ℤ/2} (ℤ→Fin 1 , isHomℤ→Fin 1) n

Bockstein : Type
Bockstein = (n : ℕ) → 2 ≤ n → sqClass n 1 ST.∣ reduction n ∣₂ ≡ zeroH (n + 1)

-- Only the two higher squares are included over the integral EM space.
IntegralFiber : ℕ → Type
IntegralFiber n = Σ[ x ∈ Kℤ n ]
  ((Core.s 3 n .fst (reduction n x) ≡ 0ₖ (n + 3))
   × (Core.s 4 n .fst (reduction n x) ≡ 0ₖ (n + 4)))

Null : Type
Null = (x : Kℤ 12) → Core.s 1 12 .fst (reduction 12 x) ≡ 0ₖ {G = ℤ/2} 13

into : Null → IntegralFiber 12 → typ Aux.E
into h (x , p , q) .fst = reduction 12 x
into h (x , p , q) .snd i Aux.one = h x i
into h (x , p , q) .snd i Aux.three = p i
into h (x , p , q) .snd i Aux.four = q i

integral-input : Core.H 12 (IntegralFiber 12)
integral-input = ST.∣ (λ z → reduction 12 (fst z)) ∣₂

-- The remaining calculation concerns the loop multiplication on the
-- integral fiber. The two named values are on one finite adjoint map.
-- It can use the same Bockstein family in constructing the finite loop
-- comparisons, without making Bockstein an implicit extra assumption.
PrimitiveValue : Type
PrimitiveValue = Bockstein → (h : Null) (p : Aux.Psi.Extension)
  → PT.∥ Σ[ f ∈ (Core.SuspP 10 → IntegralFiber 12) ]
    ((Core.pull 12 f integral-input ≡ Poly.input)
     × (Core.pull 16 f (Core.pull 16 (into h) (fst p)) ≡ Poly.psi-output)) ∥₁

private
  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : Core.H n Z)
    → Core.pull n f (Core.pull n g a) ≡ Core.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

psi-value : Bockstein → PrimitiveValue → Base.PsiValue
psi-value beta calculation p = PT.rec PT.squash₁
  (λ null → PT.map (λ { (f , covers , value) → (λ x → into (funExt⁻ null) (f x)) , covers ,
    sym (pull-comp 16 f (into (funExt⁻ null)) (fst p)) ∙ value })
    (calculation beta (funExt⁻ null) p))
  (Iso.fun ST.PathIdTrunc₀Iso (beta 12 (10 , refl)))
