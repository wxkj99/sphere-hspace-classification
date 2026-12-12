module Hopf.CriticalSuspensionAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Sphere.WhiteheadSquareStability using (suspend-reflects-zero)
open import Hopf.CriticalEvaluationCore using (H; P; SuspP; baseP; σ)
open import Hopf.CriticalEvaluationSuspension using (up; up-zero)
open import Hopf.SuspendedDetectorSquare using (suspend-square)
open import Hopf.SquareStability using (sqClass)
open import Hopf.LoopingAction using (Gr; tag)
open import Hopf.ActionLaws using (zeroH)

private
  same-susp : ∀ {X : Type} n (a : H n X) → up n a ≡ suspend-class n a
  same-susp n = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ where
    north → refl
    south → refl
    (merid x i) → refl)

up-square : (X : Pointed₀) (n r : ℕ) → 1 ≤ n → r ≤ n → (a : H n (typ X))
  → sqClass (suc n) r (up n a) ≡ up (n + r) (sqClass n r a)
up-square X zero r positive le a = Empty.rec (¬-<-zero positive)
up-square X (suc n) r positive le a = cong (sqClass (suc (suc n)) r) (same-susp (suc n) a)
  ∙ suspend-square n r le X a ∙ sym (same-susp (suc n + r) (sqClass (suc n) r a))

square : ∀ {X : Type} → ℕ → Gr X → Gr X
square r (n , a) = tag (n + r) (sqClass n r a)

raise : ∀ {X : Type} → Gr X → Gr (Susp X)
raise (n , a) = tag (suc n) (up n a)

suspend : (t : ℕ) → Gr P → Gr (SuspP t)
suspend t (n , a) = tag (t + n) (σ t n a)

-- Work with the actual graded classes so all arithmetic transports are
-- retained through finite suspension.
sigma-square : ∀ t n r → 1 ≤ n → r ≤ n → (a : H n P)
  → square r (suspend t (tag n a)) ≡ suspend t (square r (tag n a))
sigma-square zero n r positive le a = refl
sigma-square (suc t) n r positive le a = cong (tag (suc ((t + n) + r)))
    (up-square (SuspP t , baseP t) (t + n) r (≤-trans positive ≤SumRight) (≤-trans le ≤SumRight) (σ t n a))
  ∙ cong raise (sigma-square t n r positive le a)

sigma-zero : ∀ t n → σ t n (zeroH n) ≡ zeroH (t + n)
sigma-zero zero n = refl
sigma-zero (suc t) n = cong (up (t + n)) (sigma-zero t n) ∙ up-zero (t + n)

private
  reflect-up : (X : Pointed₀) (n : ℕ) → 1 ≤ n → (a : H n (typ X)) → up n a ≡ zeroH (suc n) → a ≡ zeroH n
  reflect-up X zero positive a e = Empty.rec (¬-<-zero positive)
  reflect-up X (suc n) positive a e = suspend-reflects-zero n X a (sym (same-susp (suc n) a) ∙ e)

sigma-reflects-zero : ∀ t n → 1 ≤ n → (a : H n P) → σ t n a ≡ zeroH (t + n) → a ≡ zeroH n
sigma-reflects-zero zero n positive a e = e
sigma-reflects-zero (suc t) n positive a e = sigma-reflects-zero t n positive a
  (reflect-up (SuspP t , baseP t) (t + n) (≤-trans positive ≤SumRight) (σ t n a) e)
