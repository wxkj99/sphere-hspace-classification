{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalSuspensionUnstable where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import LW.CohBase using (cupH; SqH-top)
open import Sphere.SuspCup using (SuspCupVanish)
open import Hopf.LocalSquares using (pointedSquare)
open import Hopf.SuspendedDetectorSquare using (native)
open import Hopf.SquareStability using (sqClass)
open import Hopf.CriticalEvaluationCore using (H; P; SuspP; baseP; σ; suspendRep)
open import Hopf.CriticalEvaluationSuspension using (up; up-zero)
open import Hopf.CriticalSuspensionAction using (square; raise; suspend; up-square; sigma-zero)
open import Hopf.LoopingAction using (tag; untag)
open import Hopf.ActionLaws using (zeroH)

private
  opaque
    unfolding pointedSquare
    outside-map : ∀ m r → ¬ r ≤ m → pointedSquare r m ≡ ((λ _ → 0ₖ {G = ℤ/2} (m + r)) , refl)
    outside-map m r high with ≤Dec r m
    ... | yes p = Empty.rec (high p)
    ... | no _ = refl

outside : ∀ {X : Type} m r → ¬ r ≤ m → (a : H m X) → sqClass m r a ≡ zeroH (m + r)
outside m r high = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
  cong ST.∣_∣₂ (λ i x → outside-map m r high i .fst (f x))

private
  suspended-cup-zero : ∀ {X : Type} n (a : H n X)
    → cupH (suc n) (suc n) (up n a) (up n a) ≡ zeroH (suc n +' suc n)
  suspended-cup-zero n = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (SuspCupVanish ℤ/2Ring (suc n) (suc n) (suspendRep n f) (suspendRep n f) refl refl)

  top-zero : ∀ {X : Type} n (a : H n X)
    → sqClass (suc n) (suc n) (up n a) ≡ zeroH (suc n + suc n)
  top-zero n a = untag _ (native (suc n) (suc n) ≤-refl (up n a)
    ∙ cong (tag (suc n +' suc n)) (SqH-top (suc n) (up n a) ∙ suspended-cup-zero n a)
    ∙ (λ i → tag (+'≡+ (suc n) (suc n) i) (zeroH (+'≡+ (suc n) (suc n) i))))

  boundary : ∀ {X : Type} n (a : H n X)
    → sqClass (suc n) (suc n) (up n a) ≡ up (n + suc n) (sqClass n (suc n) a)
  boundary n a = top-zero n a
    ∙ sym (cong (up (n + suc n)) (outside n (suc n) <-irrefl a) ∙ up-zero (n + suc n))

-- Including the boundary square is necessary: after a suspension it
-- enters the native range, and its value is the zero suspension cup.
up-square-all : (X : Pointed₀) (n r : ℕ) → 1 ≤ n → (a : H n (typ X))
  → sqClass (suc n) r (up n a) ≡ up (n + r) (sqClass n r a)
up-square-all X n r positive a with r ≟ suc n
... | lt p = up-square X n r positive (pred-≤-pred p) a
... | eq e = subst (λ r → sqClass (suc n) r (up n a) ≡ up (n + r) (sqClass n r a)) (sym e) (boundary n a)
... | gt p = outside (suc n) r (λ q → <-irrefl (≤-trans p q)) (up n a)
  ∙ sym (cong (up (n + r)) (outside n r (λ q → <-irrefl (≤-trans p (≤-suc q))) a) ∙ up-zero (n + r))

sigma-square-all : ∀ t n r → 1 ≤ n → (a : H n P)
  → square r (suspend t (tag n a)) ≡ suspend t (square r (tag n a))
sigma-square-all zero n r positive a = refl
sigma-square-all (suc t) n r positive a = cong (tag (suc ((t + n) + r)))
    (up-square-all (SuspP t , baseP t) (t + n) r (≤-trans positive ≤SumRight) (σ t n a))
  ∙ cong raise (sigma-square-all t n r positive a)

suspend-killed : ∀ t n r → 1 ≤ n → (a : H n P)
  → sqClass n r a ≡ zeroH (n + r)
  → sqClass (t + n) r (σ t n a) ≡ zeroH ((t + n) + r)
suspend-killed t n r positive a killed = subst IsZero
  (sym (sigma-square-all t n r positive a))
  (cong (σ t (n + r)) killed ∙ sigma-zero t (n + r))
  where
  IsZero : Hopf.LoopingAction.Gr (SuspP t) → Type
  IsZero (d , a) = a ≡ zeroH d
