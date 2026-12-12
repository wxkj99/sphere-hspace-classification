{-# OPTIONS --lossy-unification #-}
module Hopf.DetectorPowers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; doubleℕ)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Cohomology.EilenbergMacLane.Base as C
import Hopf.CriticalEvaluationCore as S
import Hopf.DetectorSpace as D
open import Hopf.DetectorPowersGeneric using (module Generic)

open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Nat using (zero; suc; _+_; snotz)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Data.Fin using (isSetFin)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Bott.Coh.K2 as K2

private
  H : ℕ → Type
  H n = S.H n S.P
  z : ∀ n → H n
  z n = C.0ₕ n {G = ℤ/2}
  mul : ∀ n → H 2 → H n → H (2 +' n)
  mul n b x = Cup._⌣_ {G'' = ℤ/2Ring} {n = 2} {m = n} b x

  opaque
    inject : ∀ n (b : H 2) → b ≡ D.E.e → (x y : H n) → mul n b x ≡ mul n b y → x ≡ y
    inject n b eq x y = Generic.cup-inj ℤ/2CommRing b eq n x y

    cancel : ∀ n (x : H n) → subst H (+'≡+ 2 n) (mul n S.y x) ≡ z (2 + n) → x ≡ z n
    cancel n x p = inject n S.y D.y≡e x (z n)
      (sym (subst⁻Subst H e (mul n S.y x)) ∙ cong (subst H (sym e)) p
       ∙ fromPathP {A = λ i → H (e (~ i))} (λ i → z (e (~ i))) ∙ sym (Cup.⌣-0ₕ {G'' = ℤ/2Ring} 2 n S.y))
      where e : 2 +' n ≡ 2 + n
            e = +'≡+ 2 n

powers-nonzero : (t : ℕ) → ¬ (S.yPow t ≡ z (doubleℕ t))
powers-nonzero zero p = snotz (cong (λ x → fst (ST.rec (isSetFin {k = 2}) (λ f → f K2.k₂) x)) p)
powers-nonzero (suc t) p = powers-nonzero t (cancel (doubleℕ t) (S.yPow t) p)
