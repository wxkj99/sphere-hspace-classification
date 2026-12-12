module Hopf.LiftIndependenceCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; doubleℕ; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.PrimaryFiber as S
import Hopf.SecondaryUniqueness as U
open import Hopf.LiftIndependence
open import Hopf.ActionLaws using (zeroH)
open import Hopf.FiniteLifts using (finite-choice)
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
open import Hopf.DegreeLemmas using (double-as-sum)

private
  Loop : ℕ → Type
  Loop n = 0ₖ {G = ℤ/2} n ≡ 0ₖ {G = ℤ/2} n
  upper : ℕ → ℕ
  upper l = suc (doubleℕ (predℕ (pow2 l)))
  degree : ℕ → ℕ → ℕ
  degree m zero = m
  degree m (suc l) = m + upper l
  align : ∀ m l → suc (degree m l) ≡ m + pow2 l
  align m zero = cong suc (sym (+-zero m)) ∙ sym (+-suc m 0)
  align m (suc l) = sym (+-suc m (upper l)) ∙ cong (m +_) (double-as-sum (suc k) ∙ cong₂ _+_ e e)
    where k = predℕ (pow2 l); e = positive-pred (pow2 l) (pow2-positive l)
  coord : ∀ m l → Iso (S.K (degree m l)) (Loop (m + pow2 l))
  coord m l = subst (λ n → Iso (S.K (degree m l)) (Loop n)) (align m l) (Iso-EM-ΩEM+1 {G = ℤ/2} (degree m l))

-- No Künneth presentation is required on the test spaces: actual loops
-- there are merely supported on the bottom axis. Finitely many homotopies
-- are combined *under* truncation before taking a path of functions.
module Test (j m : ℕ) (X : Type) (v : S.H m X)
  (rank-one : (a : S.H m X) → (a ≡ zeroH m) ⊎ (a ≡ v))
  (odd : ∀ l → suc l ≤ j → (a : S.H (m + upper l) X) → a ≡ zeroH (m + upper l)) where
  open Evaluation j m
  private
    axis : S.K m → ΩB
    axis x i zero _ = Iso.fun (coord m 0) x i
    axis x i (suc l) _ = Iso.fun (coord m (suc l)) (0ₖ {G = ℤ/2} (m + upper l)) i
    bottom : (X → ΩB) → X → S.K m
    bottom γ x = Iso.inv (coord m 0) (λ i → γ x i 0 zero-≤)

    collapse : (γ : X → ΩB) → PT.∥ γ ≡ (λ x → axis (bottom γ x)) ∥₁
    collapse γ = PT.map (λ C i x k l b → C l b b i x k) (finite-choice j P each)
      where
      cell : ∀ l → l ≤ j → X → Loop (m + pow2 l)
      cell l b x i = γ x i l b
      P : ℕ → Type
      P l = (b : l ≤ j) → cell l b ≡ (λ x i → axis (bottom γ x) i l b)
      each : (l : ℕ) → l ≤ j → PT.∥ P l ∥₁
      each zero _ = PT.∣ (λ b → (λ i → cell 0 (isProp≤ b zero-≤ i)) ∙
        funExt (λ x → sym (Iso.sec (coord m 0) (cell 0 zero-≤ x)))) ∣₁
      each (suc l) b = PT.map (λ path b′ → (λ i → cell (suc l) (isProp≤ b′ b i)) ∙ h path)
        (Iso.fun ST.PathIdTrunc₀Iso (odd l b ST.∣ (λ x → Iso.inv e (cell (suc l) b x)) ∣₂))
        where
        e = coord m (suc l)
        h : ((λ x → Iso.inv e (cell (suc l) b x)) ≡ (λ _ → 0ₖ {G = ℤ/2} (m + upper l))) → _
        h path = funExt λ x → sym (Iso.sec e _) ∙ cong (Iso.fun e) (funExt⁻ path x)

  independent : ∀ d → 0 < d → d < m → d < pow2 (suc j) → (η : S.H (m + d) F)
    → (g g′ : X → F) → S.pull m g (S.u j m) ≡ v → S.pull m g′ (S.u j m) ≡ v
    → S.pull (m + d) g η ≡ S.pull (m + d) g′ η
  independent d dp dm short η g g′ covers covers′ = same-values d dp dm η g g′ (covers ∙ sym covers′) kill
    where
    n = m + d
    β = S.restrict j m n η
    θ = S.pull n axis β
    pos : 1 ≤ m
    pos = ≤-trans dp (≤-trans ≤-sucℕ dm)
    eval : (f : X → S.K m) → S.pull n f θ ≡ zeroH n
    eval f with rank-one ST.∣ f ∣₂
    ... | inl z = PT.rec (ST.squash₂ _ _) (λ path → cong (λ t → S.pull n t θ) path
      ∙ const-zero n (≤-trans dp ≤SumRight) (0ₖ {G = ℤ/2} m) θ) (Iso.fun ST.PathIdTrunc₀Iso z)
    ... | inr v′ = PT.rec (ST.squash₂ _ _) (λ path → cong (λ t → S.pull n t θ) path
      ∙ sym (pull-comp n g (S.p j m) θ) ∙ cong (S.pull n g) (U.At.killBase j m d pos dp dm short θ))
      (Iso.fun ST.PathIdTrunc₀Iso (v′ ∙ sym covers))
    kill : (γ : X → ΩB) → S.pull n γ β ≡ zeroH n
    kill γ = PT.rec (ST.squash₂ _ _) (λ p → cong (λ f → S.pull n f β) p
      ∙ sym (pull-comp n (bottom γ) axis β) ∙ eval (bottom γ)) (collapse γ)
