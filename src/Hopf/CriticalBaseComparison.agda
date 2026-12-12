{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalBaseComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Data.Nat using (ℕ; _+_; +-suc; isSetℕ)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Hopf.AdemPresentation using (Op; Sq)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-pull)
open import Hopf.SquareStability using (sqClass)
open import Hopf.CriticalLoopBoundary using (include)
open import Hopf.LoopingAction using (τ; τ-pull)
import Hopf.PrimaryFiber as S
import Hopf.SecondaryExistence as Ext
import Hopf.LoopClassEvaluation as Loop
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBaseCycle as Cycle
import Hopf.CriticalBaseDetection as Base
import Hopf.CriticalBaseCoefficients as Coeff
import Hopf.CriticalBaseExactness as Exact

private
  X = typ Aux.E
  B : Pointed₀
  B = Aux.Column.Column
  B′ : Pointed₀
  B′ = Aux.Product.Product

  ell : (Aux.Column.Column .snd ≡ Aux.Column.Column .snd) → X
  ell = include Aux.Column.primary

  pull-comp : ∀ {U V W : Type} n (f : U → V) (g : V → W) (a : S.H n W)
    → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  fixed : ∀ {W : Type} {n} (p : n ≡ n) (x : S.H n W)
    → subst (λ d → S.H d W) p x ≡ x
  fixed {W} {n} p x = cong (λ e → subst (λ d → S.H d W) e x) (isSetℕ _ _ p refl)
    ∙ substRefl {B = λ d → S.H d W} x

  standard-restriction : S.restrict 2 18 22 Base.standard
    ≡ τ B′ 22 (Ext.βClass 2 5 18 Cycle.vector)
  standard-restriction = Core.L 2 5 18 Cycle.standard (3 , refl) (3 , refl) (13 , refl) .fst .snd
    ∙ sym (Loop.Calculation.trans-total 2 18 4 Cycle.vector)
    ∙ cong (τ B′ 22) (fixed (+-suc 18 4) (Ext.βClass 2 5 18 Cycle.vector))

module Restricted (D : Aux.Diagram.Diagram) (p : Aux.Psi.Extension) where
  private
    β : B →∙ B′
    β = Aux.Diagram.matrix D
    T : X → S.F 2 18
    T = fst (Aux.Chosen.T D)

  left : S.H 22 X
  left = S.pull 22 T Base.standard
  right : S.H 22 X
  right = sqClass 16 6 (fst p)

  -- The actual fiber map restricts to the loop of its actual matrix.
  -- Naturality of transgression then turns the three Adem column
  -- identities into equality of the two restrictions.
  opaque
    same-restriction : S.pull 22 ell left ≡ S.pull 22 ell right
    same-restriction = left-restriction ∙ sym right-restriction
      where
      left-restriction : S.pull 22 ell left
        ≡ S.act 16 6 (Sq 6) (τ B 16 (Aux.Column.eval Aux.psi-row))
      left-restriction = pull-comp 22 ell T Base.standard
        ∙ cong (λ f → S.pull 22 f Base.standard) (funExt (Aux.Chosen.restrict D))
        ∙ sym (pull-comp 22 (fst (Ω→ β)) (S.ell 2 18) Base.standard)
        ∙ cong (S.pull 22 (fst (Ω→ β))) standard-restriction
        ∙ sym (τ-pull β 22 (Ext.βClass 2 5 18 Cycle.vector))
        ∙ cong (τ B 22) (Coeff.matrix-coefficients D)
        ∙ Loop.τ-act B 16 6 (Sq 6) (Aux.Column.eval Aux.psi-row)

      right-restriction : S.pull 22 ell right
        ≡ S.act 16 6 (Sq 6) (τ B 16 (Aux.Column.eval Aux.psi-row))
      right-restriction = sym (act-pull 16 6 (Sq 6) ell (fst p))
        ∙ cong (S.act 16 6 (Sq 6)) (snd p)

  difference : S.H 22 X
  difference = plusH 22 left right

  opaque
    difference-in-kernel : S.pull 22 ell difference ≡ zeroH 22
    difference-in-kernel = sym (pull-plus 22 ell left right)
      ∙ cong (λ y → plusH 22 (S.pull 22 ell left) y) (sym same-restriction)
      ∙ Coh.+ₕ≡id-ℤ/2 22 (S.pull 22 ell left)

private
  recover : (x y z : S.H 22 X) → z ≡ plusH 22 x y → x ≡ plusH 22 y z
  recover x y z p = sym (Coh.lUnitₕ 22 {G = ℤ/2} x)
    ∙ cong (λ t → plusH 22 t x) (sym (Coh.+ₕ≡id-ℤ/2 22 y))
    ∙ sym (Coh.assocₕ 22 {G = ℤ/2} y y x)
    ∙ cong (plusH 22 y) (Coh.commₕ 22 {G = ℤ/2} y x ∙ sym p)

-- Exactness first produces an actual class on K₁₂. Stable recognition
-- identifies that class with a degree-ten primary operation. All choices
-- stay inside the required propositional truncation.
opaque
  comparison : Base.Comparison
  comparison D p = PT.rec PT.squash₁ from-base
    (Exact.exact R.difference R.difference-in-kernel)
    where
    module R = Restricted D p
    from-base : Σ[ θ ∈ S.H 22 (S.K 12) ] (S.pull 22 fst θ ≡ R.difference)
      → PT.∥ Σ[ a ∈ Op 10 ] (R.left ≡ plusH 22 R.right (S.act 12 10 a Base.u)) ∥₁
    from-base (θ , image) = PT.map finish (S.A′ 12 10 (11 , refl) (1 , refl) θ)
      where
      finish : Σ[ a ∈ Op 10 ] (S.rho 12 10 a ≡ θ)
        → Σ[ a ∈ Op 10 ] (R.left ≡ plusH 22 R.right (S.act 12 10 a Base.u))
      finish (a , represents) = a , recover R.left R.right (S.act 12 10 a Base.u)
        (act-pull 12 10 a fst (S.ι 12)
          ∙ cong (S.pull 22 fst) represents ∙ image)
