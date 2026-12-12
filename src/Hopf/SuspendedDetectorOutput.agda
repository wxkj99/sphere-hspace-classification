module Hopf.SuspendedDetectorOutput where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ; predℕ)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp.Base using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Hopf.CriticalEvaluationCore as S
import Hopf.TestCoefficientInputs as Inputs
open import Hopf.ActionLaws using (zeroH)
open import Hopf.SquareStability using (sqClass)
open import Hopf.SuspendedDetectorSquare using (suspend-square)
open import Hopf.LoopingAction using (Gr; tag; tag-cast)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Sphere.WhiteheadSquareStability using (suspend-zero; suspend-reflects-zero)

private
  P∙ : Pointed₀
  P∙ = S.P , S.baseP 0

  -- Use the project's explicit suspension representative, including its
  -- meridian, rather than assuming a definitional equality of HIT recursors.
  same-susp : ∀ n (x : S.H n S.P) → S.σ 1 n x ≡ suspend-class n x
  same-susp n = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ where
    north → refl
    south → refl
    (merid a i) → refl)

  square-zero : ∀ {X} → ℕ → Gr X → Type
  square-zero r (n , x) = sqClass n r x ≡ zeroH (n + r)

  -- Both directions are needed: the inverse direction uses injection in
  -- the *target* degree n+r, not in the input degree n.
  forward : ∀ n → 1 ≤ n → ∀ r → r ≤ n → (x : S.H n S.P)
    → square-zero r (tag n x) → square-zero r (tag (suc n) (suspend-class n x))
  forward zero b = Empty.rec (¬-<-zero b)
  forward (suc n) b r le x eq = suspend-square n r le P∙ x
    ∙ cong (suspend-class (suc n + r)) eq ∙ suspend-zero (n + r) P∙

  backward : ∀ n → 1 ≤ n → ∀ r → r ≤ n → (x : S.H n S.P)
    → square-zero r (tag (suc n) (suspend-class n x)) → square-zero r (tag n x)
  backward zero b = Empty.rec (¬-<-zero b)
  backward (suc n) b r le x eq = suspend-reflects-zero (n + r) P∙ (sqClass (suc n) r x)
    (sym (suspend-square n r le P∙ x) ∙ eq)

module At (k : ℕ) (high : 3 ≤ k) where
  private
    module I = Inputs.At k high
    module T = S.Critical k 1 I.k≥2
    module B = S.Critical k 0 I.k≥2
    h = pow2 k
  t = h + pow2 (predℕ k)
  d = doubleℕ t

  private
    h≤d : h ≤ d
    h≤d = subst (h ≤_) (sym B.output-degree) ≤SumRight
    pos : 1 ≤ d
    pos = ≤-trans (pow2-positive k) h≤d
    -- 1+d ≡ (1+2h)+h. This path is the actual cast in T.output.
    align : tag I.n T.output ≡ tag (suc d) (suspend-class d (S.yPow t))
    align = tag-cast T.output-degree (S.σ 1 d (S.yPow t)) ∙ cong (tag _) (same-susp d (S.yPow t))

  BottomSmall : Type
  BottomSmall = (l : ℕ) → pow2 l < h → sqClass d (pow2 l) (S.yPow t) ≡ zeroH (d + pow2 l)
  BottomNonzero : Type
  BottomNonzero = ¬ (sqClass d h (S.yPow t) ≡ zeroH (d + h))

  small : BottomSmall → I.Small
  small bottom l lt = subst (square-zero (pow2 l)) (sym align)
    (forward d pos (pow2 l) (≤-trans (<-weaken lt) h≤d) (S.yPow t) (bottom l lt))

  nonzero : BottomNonzero → I.Nonzero
  nonzero bottom eq = bottom (backward d pos h h≤d (S.yPow t) (subst (square-zero h) align eq))
