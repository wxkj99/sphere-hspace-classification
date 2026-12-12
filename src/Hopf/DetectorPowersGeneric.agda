{-# OPTIONS --safe #-}
module Hopf.DetectorPowersGeneric where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Data.Nat using (ℕ; _+_; doubleℕ)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+; +'-comm)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.CommRing using (CommRingStr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.CommRing using (CommRing; CommRing→AbGroup; CommRing→Ring)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Cohomology.EilenbergMacLane.Base as C
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Bott.Coh.K2 as K2
import Bott.Coh.K2Powers as KP

module Generic (R : CommRing ℓ-zero) where
  private
    G = CommRing→AbGroup R
    H : ℕ → Type
    H n = C.coHom n G K2.K₂
    right : (n : ℕ) → H 2 → H n → H (n +' 2)
    right n b x = Cup._⌣_ {G'' = CommRing→Ring R} {n = n} {m = 2} x b

  left : (n : ℕ) → H 2 → H n → H (2 + n)
  left n b x = subst H (+'≡+ 2 n) (Cup._⌣_ {G'' = CommRing→Ring R} {n = 2} {m = n} b x)

  private
    opaque
      swap : (n : ℕ) (b : H 2) → isEquiv (right n b) → isEquiv (left n b)
      swap n b er = subst (λ f → isEquiv {A = H n} {B = H (2 + n)} f)
        (sym (funExt compare))
        (compEquiv (right n b , er)
          (compEquiv (substEquiv H (+'-comm n 2)) (substEquiv H (+'≡+ 2 n))) .snd)
        where
        compare : (x : H n) → left n b x ≡ subst H (+'≡+ 2 n) (subst H (+'-comm n 2) (right n b x))
        compare x = cong (subst H (+'≡+ 2 n))
          (Cup.comm⌣ {G'' = R} {A = K2.K₂} 2 n b x
           ∙ cong (subst H (+'-comm n 2))
               (Cup.-ₕ^[_·_]-even {G' = G} {A = K2.K₂} 2 n {k = n +' 2} (inl tt) (right n b x)))

  opaque
    left-equiv : (b : H 2) → b ≡ KP.EulerPowers.e R → (n : ℕ) → isEquiv (left n b)
    left-equiv b p n = swap n b (subst (λ a → isEquiv (right n a)) (sym p) (K2.cup-e-isEquiv R n))

    cup-inj : (b : H 2) → b ≡ KP.EulerPowers.e R → (n : ℕ) (x y : H n)
      → Cup._⌣_ {G'' = CommRing→Ring R} {n = 2} {m = n} b x ≡ Cup._⌣_ {G'' = CommRing→Ring R} {n = 2} {m = n} b y
      → x ≡ y
    cup-inj b p n x y q = sym (retEq e x) ∙ cong (invEq e) (cong (subst H (+'≡+ 2 n)) q) ∙ retEq e y
      where
      e : H n ≃ H (2 + n)
      e = left n b , left-equiv b p n
