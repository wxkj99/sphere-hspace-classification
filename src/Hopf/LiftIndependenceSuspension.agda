module Hopf.LiftIndependenceSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Transport using (pathToIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; doubleℕ; _·_; _+_; +-assoc; +-suc; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Fin.Properties using (Iso-Bool-Fin2)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (north; south; merid; Susp)
import Cubical.HITs.SetTruncation as ST
import Sphere.WhiteheadSquareStability as W
import Sphere.WhiteheadSquareAxioms as W0
import Hopf.CriticalEvaluationCore as S
import Hopf.DetectorSpace as D
open import Hopf.DetectorPowers using (powers-nonzero)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.Dimensions using (pow2)
import Hopf.LiftIndependenceCoordinates as C
open import Hopf.ActionLaws using (zeroH)
open import Hopf.SuspensionGap using (desuspend)

private
  pointed : ℕ → Pointed₀
  pointed s = S.SuspP s , S.baseP s
  twice : ∀ t → doubleℕ t ≡ 2 · t
  twice t = double-as-sum t ∙ cong (t +_) (sym (+-zero t))
  double-add : ∀ t k → doubleℕ (t + k) ≡ doubleℕ t + doubleℕ k
  double-add zero k = refl
  double-add (suc t) k = cong (2 +_) (double-add t k)

  step : ∀ s n → 1 ≤ n → Iso (S.H (suc n) (S.SuspP (suc s))) (S.H n (S.SuspP s))
  step s zero pos = Empty.rec (¬-<-zero pos)
  step s (suc n) _ = desuspend (pointed s) n

  down : ∀ s n → 1 ≤ n → Iso (S.H (s + n) (S.SuspP s)) (S.H n S.P)
  down zero n _ = idIso
  down (suc s) n pos = compIso (step s (s + n) (≤-trans pos ≤SumRight)) (down s n pos)

  classify : (z v a : Bool) → ¬ (v ≡ z) → (a ≡ z) ⊎ (a ≡ v)
  classify false false a neq = Empty.rec (neq refl)
  classify true true a neq = Empty.rec (neq refl)
  classify false true false _ = inl refl
  classify false true true _ = inr refl
  classify true false false _ = inr refl
  classify true false true _ = inl refl

  zero-reflect : ∀ s n → 1 ≤ n → (a : S.H n (S.SuspP s)) → ST.map (S.suspendRep n) a ≡ zeroH (suc n) → a ≡ zeroH n
  zero-reflect s zero pos = Empty.rec (¬-<-zero pos)
  zero-reflect s (suc n) _ a p = W.suspend-reflects-zero n (pointed s) a (compare a ∙ p)
    where
    compare : (b : S.H (suc n) (S.SuspP s)) → W0.suspend-class (suc n) b ≡ ST.map (S.suspendRep (suc n)) b
    compare = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f → cong ST.∣_∣₂
      (funExt λ { north → refl ; south → refl ; (merid x i) → refl })

  σ-reflect : ∀ s n → 1 ≤ n → (a : S.H n S.P) → S.σ s n a ≡ zeroH (s + n) → a ≡ zeroH n
  σ-reflect zero n _ a p = p
  σ-reflect (suc s) n pos a p = σ-reflect s n pos a (zero-reflect s (s + n) (≤-trans pos ≤SumRight) (S.σ s n a) p)

  double-pos : ∀ t → 1 ≤ t → 1 ≤ doubleℕ t
  double-pos zero p = Empty.rec (¬-<-zero p)
  double-pos (suc t) _ = zero-<suc

-- t is the full exponent of y; in the manuscript write t = 2^j · t′.
-- No divisibility assumption is necessary: the two supplied lifts already
-- witness that the primary bottom class vanishes after the requisite squares.
module Polynomial (j s t : ℕ) (tpos : 1 ≤ t) where
  m = s + doubleℕ t
  X = S.SuspP s
  v = S.σ s (doubleℕ t) (S.yPow t)
  private
    bits : Iso (S.H m X) Bool
    bits = compIso (down s (doubleℕ t) (double-pos t tpos)) (compIso
      (pathToIso (cong (λ n → S.H n S.P) (twice t))) (compIso (invIso (equivToIso (D.E.evenEquiv t .fst))) (invIso Iso-Bool-Fin2)))
    rank : (a : S.H m X) → (a ≡ zeroH m) ⊎ (a ≡ v)
    rank a with classify (Iso.fun bits (zeroH m)) (Iso.fun bits v) (Iso.fun bits a)
      (λ h → powers-nonzero t (σ-reflect s (doubleℕ t) (double-pos t tpos) (S.yPow t) (isoFunInjective bits v (zeroH m) h)))
    ... | inl p = inl (isoFunInjective bits a (zeroH m) p)
    ... | inr p = inr (isoFunInjective bits a v p)

    odd : ∀ l → suc l ≤ j → (a : S.H (m + suc (doubleℕ (predℕ (pow2 l)))) X) → a ≡ zeroH (m + suc (doubleℕ (predℕ (pow2 l))))
    odd l _ = subst (λ n → (a : S.H n X) → a ≡ zeroH n) (sym sign) vanish
      where
      k = predℕ (pow2 l)
      o = suc (2 · (t + k))
      sign : m + suc (doubleℕ k) ≡ s + o
      sign = sym (+-assoc s (doubleℕ t) (suc (doubleℕ k))) ∙ cong (s +_)
        (+-suc (doubleℕ t) (doubleℕ k) ∙ cong suc (sym (double-add t k) ∙ twice (t + k)))
      e = down s o zero-<suc
      vanish : (a : S.H (s + o) X) → a ≡ zeroH (s + o)
      vanish a = isoFunInjective e _ _ (D.odd-zero (t + k) (Iso.fun e a) ∙ sym (D.odd-zero (t + k) (Iso.fun e (zeroH (s + o)))))

  bottom-rank : (a : S.H m X) → (a ≡ zeroH m) ⊎ (a ≡ v)
  bottom-rank = rank

  odd-vanishes : ∀ l → suc l ≤ j
    → (a : S.H (m + suc (doubleℕ (predℕ (pow2 l)))) X)
    → a ≡ zeroH (m + suc (doubleℕ (predℕ (pow2 l))))
  odd-vanishes = odd

  independent = C.Test.independent j m X v rank odd
