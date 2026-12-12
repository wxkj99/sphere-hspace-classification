{-# OPTIONS --safe #-}
module Hopf.CupExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; ua∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels using (isOfHLevel; isOfHLevelPath)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isOfHLevel↑∙; isHomogeneousEM)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Truncation as T
import Cubical.ZCohomology.Base as ZH
open import Hopf.IntegerModel using (integer-model; integer-model-point)

RightMaps : ℕ → ℕ → Type
RightMaps n m = ZH.coHomK-ptd (suc m) →∙ EM∙ ℤ/2 (suc n +' suc m)

-- The connectivity of the right operand lowers the truncation level of
-- this *pointed* mapping space. Pointwise comparison in the unreduced
-- target alone would not have the h-level needed for truncation elimination.
opaque
  right-level : (n m : ℕ) → isOfHLevel (3 + n) (RightMaps n m)
  right-level n m = subst (λ A → isOfHLevel (3 + n) (A →∙ EM∙ ℤ/2 (suc n +' suc m)))
    (sym (ua∙ {A = ZH.coHomK-ptd (suc m)} {B = EM∙ ℤAbGroup (suc m)}
              (integer-model (suc m)) (integer-model-point (suc m))))
    (isOfHLevel↑∙ {G = ℤAbGroup} {H = ℤ/2} (suc n) m)

extend-cup : (n m : ℕ) (F G : ZH.coHomK (suc n) → RightMaps n m)
  → ((a : S₊ (suc n)) (y : ZH.coHomK (suc m)) → F T.∣ a ∣ₕ .fst y ≡ G T.∣ a ∣ₕ .fst y)
  → (x : ZH.coHomK (suc n)) (y : ZH.coHomK (suc m)) → F x .fst y ≡ G x .fst y
extend-cup n m F G raw x y = cong (λ f → f .fst y) (all x)
  where
  all : (x : ZH.coHomK (suc n)) → F x ≡ G x
  all = T.elim {B = λ x → F x ≡ G x}
    (λ x → isOfHLevelPath (3 + n) (right-level n m) (F x) (G x))
    (λ a → →∙Homogeneous≡ {f∙ = F T.∣ a ∣ₕ} {g∙ = G T.∣ a ∣ₕ}
            (isHomogeneousEM {G = ℤ/2} (suc n +' suc m)) (funExt (raw a)))
