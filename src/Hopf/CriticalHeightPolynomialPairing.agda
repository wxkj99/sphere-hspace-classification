{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightPolynomialPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-assoc; +-comm; inj-+m; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.AdemPresentation using (Op; Sq; zeroOp; _*A_)
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.LowIdeal using (scalar₀)
open import Hopf.LoopingAction using (Gr; tag; tag-cast)
open import Hopf.ActionLaws using (zeroH; act-zero)
open import Hopf.CriticalHeightPolynomialAction using (run; scaled; zero-path; run-cast; run-mul; run-unit; killed-product)
import Hopf.CriticalHeightPolynomialAction as Action
import Hopf.CriticalHeightPolynomialValues as Values
import Hopf.CriticalPrimaryRows as Primary
import Hopf.HeightInductionAction as Model
import Hopf.HeightInductionSupport as Support
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalHeightEvaluation as Evaluation

private
  half< : ∀ k → pow2 k < pow2 (suc k)
  half< k = ≤-+-≤ (pow2-positive k) ≤-refl

-- The first rightmost expansion has degree 3h; its sole surviving
-- branch has right factor Sq^(2h). A second expansion of degree h
-- then leaves Sq^h. The two degree-h states in the finite module
-- cancel exactly on the other branch.
module At (k t : ℕ) (cert : Support.Height.FiniteAdem (suc k)) where
  module P = Values.At k t
  open P
  module M = Model.Certified (suc k) cert
  q = h + h₂

  private
    out = tag m₆ x₆
    degree₃₄ : m₃ + h ≡ m₄
    degree₃₄ = cong fst hop₃₄
    degree₃₅ : m₃ + h₂ ≡ m₅
    degree₃₅ = cong fst hop₃₅
    degree₅₆ : m₅ + h ≡ m₆
    degree₅₆ = cong fst hop₅₆
    degree₃₆ : m₃ + q ≡ m₆
    degree₃₆ = cong (m₃ +_) (+-comm h h₂) ∙ +-assoc m₃ h₂ h
      ∙ cong (_+ h) degree₃₅ ∙ degree₅₆
    degree₄₆ : m₄ + h₂ ≡ m₆
    degree₄₆ = cong (_+ h₂) (sym degree₃₄) ∙ sym (+-assoc m₃ h h₂) ∙ degree₃₆

    setGr : isSet (Gr X)
    setGr = isSetΣ isSetℕ (λ _ → ST.squash₂)

    module R₄ = Primary.At m₄ (suc (suc k)) h₂ x₄
    kill₄ : ∀ a → Core.act m₄ h₂ a x₄ ≡ zeroH (m₄ + h₂)
    kill₄ = R₄.kill (pow2-positive (suc (suc k))) (half< (suc (suc k)))
      (λ l le d p a → cong (Core.act (m₄ + pow2 l) d a) (small₄ l le)
        ∙ act-zero (m₄ + pow2 l) d a)

    module C₂ = Action.Compare (suc k) m₅ h m₆ degree₅₆ x₅ x₆ M.next
      (M.next-zero h) M.next-add

    scalar-result : (a : Op 0) → run (a *A Sq h) (tag m₅ x₅)
      ≡ scaled (M.next (a *A Sq h)) out
    scalar-result a = PT.rec (setGr _ _) choose (scalar₀ a)
      where
      R : Op 0 → Type
      R a = run (a *A Sq h) (tag m₅ x₅) ≡ scaled (M.next (a *A Sq h)) out
      nil : R zeroOp
      nil = run-mul zeroOp (Sq h) (tag m₅ x₅) ∙ cong (run zeroOp) hop₅₆ ∙ zero-path (+-zero m₆)
      unit : R (Sq 0)
      unit = run-mul (Sq 0) (Sq h) (tag m₅ x₅) ∙ run-unit (run (Sq h) (tag m₅ x₅))
        ∙ hop₅₆ ∙ sym (cong (λ b → scaled b out) M.next-unit-top)
      choose : (a ≡ zeroOp) ⊎ (a ≡ Sq 0) → R a
      choose (inl p) = subst R (sym p) nil
      choose (inr p) = subst R (sym p) unit

    top₂-zero : (p : 0 + h ≡ h) → (a : Op 0)
      → C₂.Result (subst Op p (a *A Sq h))
    top₂-zero p a = run-cast p (a *A Sq h) (tag m₅ x₅) ∙ scalar-result a
      ∙ cong (λ b → scaled b out) (sym (M.next-cast p (a *A Sq h)))

    top₂ : ∀ d → (p : d + h ≡ h) → (a : Op d)
      → C₂.Result (subst Op p (a *A Sq h))
    top₂ d p a = subst
      (λ d → (p : d + h ≡ h) → (a : Op d) → C₂.Result (subst Op p (a *A Sq h)))
      (sym (inj-+m {m = h} p)) top₂-zero p a

    rows₂ : C₂.Rows
    rows₂ l le d p a = choose (≤-split le)
      where
      choose : (l < suc k) ⊎ (l ≡ suc k) → C₂.Result (subst Op p (a *A Sq (pow2 l)))
      choose (inl below) = killed-product m₅ (pow2 l) d h m₆ p degree₅₆ a x₅
          (small₅ l (pred-≤-pred below))
        ∙ sym (cong (λ b → scaled b out) (M.next-cast p (a *A Sq (pow2 l))
          ∙ M.next-right-low (pow2 l) (pow2-positive l)
            (≤<-trans (pow2-mono (pred-≤-pred below)) (half< k)) a))
      choose (inr same) = subst
        (λ l → ∀ d → (p : d + pow2 l ≡ h) → (a : Op d) → C₂.Result (subst Op p (a *A Sq (pow2 l))))
        (sym same) top₂ d p a

    stage₂ : (a : Op h) → run a (tag m₅ x₅) ≡ scaled (M.next a) out
    stage₂ = C₂.all (pow2-positive (suc k)) (half< (suc k)) rows₂

    module C₃ = Action.Compare (suc (suc k)) m₃ q m₆ degree₃₆ x₃ x₆ M.bit
      (M.bit-zero q) M.bit-add

    middle₃ : ∀ d → (p : d + h ≡ q) → (a : Op d)
      → C₃.Result (subst Op p (a *A Sq h))
    middle₃ d p a = run-cast p (a *A Sq h) (tag m₃ x₃)
      ∙ run-mul a (Sq h) (tag m₃ x₃) ∙ cong (run a) hop₃₄
      ∙ killed ∙ sym (cong (λ b → scaled b out) (M.bit-cast p (a *A Sq h) ∙ M.bit-right-middle a))
      where
      left-degree : d ≡ h₂
      left-degree = inj-+m {m = h} (p ∙ +-comm h h₂)
      killed : run a (tag m₄ x₄) ≡ Action.zero m₆
      killed = subst (λ d → (a : Op d) → run a (tag m₄ x₄) ≡ Action.zero m₆)
        (sym left-degree) (λ a → cong (tag (m₄ + h₂)) (kill₄ a) ∙ zero-path degree₄₆) a

    upper₃ : ∀ d → (p : d + h₂ ≡ q) → (a : Op d)
      → C₃.Result (subst Op p (a *A Sq h₂))
    upper₃ d p a = run-cast p (a *A Sq h₂) (tag m₃ x₃)
      ∙ run-mul a (Sq h₂) (tag m₃ x₃) ∙ cong (run a) hop₃₅
      ∙ subst (λ d → (a : Op d) → run a (tag m₅ x₅) ≡ scaled (M.next a) out)
          (sym (inj-+m {m = h₂} p)) stage₂ a
      ∙ cong (λ b → scaled b out) (sym (M.bit-cast p (a *A Sq h₂) ∙ M.bit-right-upper a))

    lower₃ : ∀ l → l ≤ suc k → ∀ d → (p : d + pow2 l ≡ q) → (a : Op d)
      → C₃.Result (subst Op p (a *A Sq (pow2 l)))
    lower₃ l le d p a = choose (≤-split le)
      where
      choose : (l < suc k) ⊎ (l ≡ suc k) → C₃.Result (subst Op p (a *A Sq (pow2 l)))
      choose (inl below) = killed-product m₃ (pow2 l) d q m₆ p degree₃₆ a x₃
          (small₃ l (pred-≤-pred below))
        ∙ sym (cong (λ b → scaled b out) (M.bit-cast p (a *A Sq (pow2 l))
          ∙ M.bit-right-low (pow2 l) (pow2-positive l)
            (≤<-trans (pow2-mono (pred-≤-pred below)) (half< k)) a))
      choose (inr same) = subst
        (λ l → ∀ d → (p : d + pow2 l ≡ q) → (a : Op d) → C₃.Result (subst Op p (a *A Sq (pow2 l))))
        (sym same) middle₃ d p a

    rows₃ : C₃.Rows
    rows₃ l le d p a = choose (≤-split le)
      where
      choose : (l < suc (suc k)) ⊎ (l ≡ suc (suc k)) → C₃.Result (subst Op p (a *A Sq (pow2 l)))
      choose (inl below) = lower₃ l (pred-≤-pred below) d p a
      choose (inr same) = subst
        (λ l → ∀ d → (p : d + pow2 l ≡ q) → (a : Op d) → C₃.Result (subst Op p (a *A Sq (pow2 l))))
        (sym same) upper₃ d p a

  result : (a : Op q) → run a (tag m₃ x₃) ≡ scaled (M.bit a) (tag m₆ x₆)
  result = C₃.all (≤-trans (pow2-positive (suc k)) ≤SumLeft)
    (≤-+-≤ (half< (suc k)) ≤-refl) rows₃

-- The native polynomial input is the previously established C_j value.
-- Its displayed degree differs only by the explicit critical-degree path.
polynomial : ∀ j → (large : 2 ≤ j) → (cert : Support.Height.FiniteAdem j)
  → Evaluation.At.WithCertificate.PolynomialPairing j large cert
polynomial zero large cert = Empty.rec (¬-<-zero (≤-trans ≤-sucℕ large))
polynomial (suc k) large cert gamma bit =
  cong (run gamma) (tag-cast Old.output-degree (Core.σ t (Cubical.Data.Nat.doubleℕ P.e₃) (Core.yPow P.e₃)))
  ∙ D.result gamma ∙ cong (λ b → scaled b (tag P.m₆ P.x₆)) bit
  where
  h₂ = pow2 (suc (suc k))
  t = 2 + h₂
  module Old = Core.Critical (suc k) t large
  module P = Values.At k t
  module D = At k t cert
