module Hopf.LowValues where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; doubleℕ; +-zero; +-suc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Bott.Coh.K2 as K2
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
import Hopf.CycleModule as A
import Hopf.PrimaryFiber as F
import Hopf.CriticalEvaluationCore as S using (P; yPow; L; bar)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
import Hopf.SecondaryUniqueness as U
open import Hopf.ActionLaws using (zeroH; plusH)

m : ℕ → ℕ
m j = doubleℕ (pow2 j)

Lift : (j b : ℕ) → F.H b S.P → Type
Lift j b x = Σ[ g ∈ (S.P → F.F j b) ] (F.pull b g (F.u j b) ≡ x)

V : ℕ → Type
V j = (g : S.P → F.F j (m j)) → F.pull (m j) g (F.u j (m j)) ≡ S.yPow (pow2 j)
    → (e : ℕ) → 0 < e → e < pow2 j → (η : F.H (m j + e) (F.F j (m j)))
    → F.pull (m j + e) g η ≡ zeroH (m j + e)

private
  compose-pull : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (x : F.H n Z)
    → F.pull n f (F.pull n g x) ≡ F.pull n (λ t → g (f t)) x
  compose-pull n f g = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

-- This is a restriction statement, not a supposition that η is zero on P.
-- The step consumes only *surjectivity onto restrictions*, not a chosen basis.
module Step (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  k = suc j
  h = pow2 k
  b = m k
  q = suc e
  n = b + e
  x = S.yPow h
  drop = F.forget j k b ≤-sucℕ
  πB : F.B k b → F.B j b
  πB f l bound = f l (≤-trans bound ≤-sucℕ)
  loops : F.ΩB k b → F.ΩB j b
  loops = cong πB

  private
    restrict-drop : (x : F.H n (F.F j b)) → F.restrict k b n (F.pull n drop x) ≡ F.pull n loops (F.restrict j b n x)
    restrict-drop = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f i →
      ST.∣ (λ γ → f (F.f₀ k b .fst , cong-∙ πB (F.primary₀ k b) γ i)) ∣₂

  private
    lo = suc-≤-suc positive
    hi = <-weaken short
    st : q ≤ b
    st = ≤-trans hi (subst (h ≤_) (sym (double-as-sum h)) ≤SumLeft)

  φ : A.Cycle j q → F.H n (F.F j b)
  φ c = S.L j q b c lo hi st .fst .fst

  Restriction : F.H n (F.F k b) → Type
  Restriction η = PT.∥ Σ[ c ∈ A.Cycle j q ]
    (F.restrict k b n η ≡ F.pull n loops (S.bar j q b c)) ∥₁

  classify : (η : F.H n (F.F k b)) → Restriction η
    → PT.∥ Σ[ c ∈ A.Cycle j q ] (η ≡ F.pull n drop (φ c)) ∥₁
  classify η = PT.map λ { (c , p) → c , U.At.restriction-mono k b q lo (≤-trans hi ≤SumLeft) st
    η (F.pull n drop (φ c)) (p ∙ sym (restrict-drop (φ c)
      ∙ cong (F.pull n loops) (S.L j q b c lo hi st .fst .snd))) }

  same-lift : Type
  same-lift = (c : A.Cycle j q) (g f : Lift j b x) → F.pull n (g .fst) (φ c) ≡ F.pull n (f .fst) (φ c)

  -- After a calculation on one product lift the passage to *every* given
  -- g uses independence at index j with power 2·2^j, not at index k.
  compare-product : (η : F.H n (F.F k b)) → Restriction η → same-lift
    → (g : Lift k b x) → ((c : A.Cycle j q) → PT.∥ Σ[ f ∈ Lift j b x ]
        (F.pull n (f .fst) (φ c) ≡ zeroH n) ∥₁)
    → F.pull n (g .fst) η ≡ zeroH n
  compare-product η res indep g product = PT.rec (ST.squash₂ _ _) (λ { (c , class-path) →
    cong (F.pull n (g .fst)) class-path ∙ compose-pull n (g .fst) drop (φ c)
    ∙ PT.rec (ST.squash₂ _ _) (λ { (f , van) → indep c ((λ t → drop (g .fst t)) , g .snd) f ∙ van })
        (product c) }) (classify η res)

private
  double-add : ∀ a b → doubleℕ (a + b) ≡ doubleℕ a + doubleℕ b
  double-add zero _ = refl
  double-add (suc a) b = cong (2 +_) (double-add a b)

-- No hypothesis about lifts is needed for any odd excess, including V₁.
odd-value : ∀ j t (a : F.H (m j + suc (doubleℕ t)) S.P) → a ≡ zeroH (m j + suc (doubleℕ t))
odd-value j t = subst (λ n → (a : F.H n S.P) → a ≡ zeroH n) (sym deg) (K2.K2-odd ℤ/2CommRing (h + t))
  where
  h = pow2 j
  z = h + t
  deg : m j + suc (doubleℕ t) ≡ suc (2 · z)
  deg = +-suc (m j) (doubleℕ t) ∙ cong suc (sym (double-add h t) ∙ double-as-sum z ∙ cong (z +_) (sym (+-zero z)))

base : V 1
base g covers zero pos lo = Empty.rec (¬-<-zero pos)
base g covers (suc zero) pos lo η = odd-value 1 0 (F.pull 5 g η)
base g covers (suc (suc e)) pos lo = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred lo)))
