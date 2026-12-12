{-# OPTIONS --safe #-}
module Hopf.ConeGap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero; snotz)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt; isContrUnit*)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (isContr-Hⁿ⁺¹[Unit,G])
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Cubical.HITs.Pushout.Base using (Pushout)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariantPush)
open import Hopf.Invariant using (AttachingMap)

private
  -- Hⁿ(C) → Hⁿ⁺¹(A ⊔_C B) → Hⁿ⁺¹(A) × Hⁿ⁺¹(B).
  -- Eliminating a merely existing preimage is legitimate in the path set.
  module MVGap (G : AbGroup ℓ-zero) (A B C : Type) (f : C → A) (g : C → B) where
    module M = MV G A B C f g
    vanish : (n : ℕ) → isProp (coHom n G C)
           → isProp (coHom (suc n) G A) → isProp (coHom (suc n) G B)
           → (x : coHom (suc n) G (Pushout f g)) → x ≡ 0ₕ (suc n) {G = G}
    vanish n c a b x = PT.rec (ST.squash₂ _ _) fromPreimage (M.Ker-i⊂Im-d n x ker)
      where
      ker : isInKer (M.i (suc n)) x
      ker i = a (M.i (suc n) .fst x .fst) (0ₕ (suc n) {G = G}) i ,
              b (M.i (suc n) .fst x .snd) (0ₕ (suc n) {G = G}) i
      fromPreimage : Σ[ y ∈ coHom n G C ] (M.d n .fst y ≡ x) → x ≡ 0ₕ (suc n) {G = G}
      fromPreimage (y , p) = sym p ∙ cong (M.d n .fst) (c y (0ₕ n {G = G})) ∙ IsGroupHom.pres1 (M.d n .snd)

  sphere-off : (G : AbGroup ℓ-zero) (n m : ℕ) → ¬ (suc n ≡ suc m)
             → isProp (coHom (suc n) G (S₊ (suc m)))
  sphere-off G n m neq = isContr→isProp (isOfHLevelRespectEquiv 0
    (invEquiv (Hⁿ[Sᵐ,G]Full G (suc n) m .snd (snotz , neq) .fst)) isContrUnit*)

-- The reduced cells occur only in degrees d and 2d. For a degree d+v
-- strictly between them, the two sphere groups adjacent in MV are off-diagonal.
cone-gap : (k : ℕ) (f : AttachingMap k) (v : ℕ) → 0 < v → v < 2 + k
         → (x : coHom (2 + k + v) ℤ/2 (HopfInvariantPush k (fst f))) → x ≡ 0ₕ (2 + k + v) {G = ℤ/2}
cone-gap k f v positive below = MVGap.vanish ℤ/2 Unit (S₊ (2 + k)) (S₊ (3 + k + k)) (λ _ → tt) (fst f) n
  (sphere-off ℤ/2 (k + v) (2 + k + k) (<→≢ left-lt))
  (isContr→isProp (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} n))
  (sphere-off ℤ/2 n (1 + k) (λ p → <→≢ right-lt (sym p)))
  where
  n = 1 + k + v
  left-lt : n < 3 + k + k
  left-lt = subst (n <_) (cong suc (+-suc k (suc k) ∙ cong suc (+-suc k k)))
            (suc-≤-suc (<-+ˡ {k = k} below))
  right-lt : 2 + k < 2 + k + v
  right-lt = subst (_< 2 + k + v) (+-zero (2 + k)) (<-+ˡ {k = 2 + k} positive)
