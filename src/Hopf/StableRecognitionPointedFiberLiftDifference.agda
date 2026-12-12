{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionPointedFiberLiftDifference where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionPointedFiberAction as Action

-- The projections of the lifts need only be connected by a specified
-- pointed path.  Its underlying homotopy is retained in the formula;
-- equality of the two unpointed projection functions is insufficient.
module At (A B : Type) (a₀ : A) (f : A → B) (D : Pointed₀)
  (left right : D →∙ Action.At.F A B a₀ f)
  (projection : Action.At.Maps.forget A B a₀ f D left
    ≡ Action.At.Maps.forget A B a₀ f D right) where

  module F = Action.At A B a₀ f
  module M = F.Maps D

  private
    p = snd (Iso.fun M.nullhomotopyIso left)
    q = snd (Iso.fun M.nullhomotopyIso right)
    adjusted = cong M.post projection ∙ q
    module C = M.Difference (M.forget left) p adjusted

  difference : D →∙ Ω F.B∙
  difference = C.difference

  opaque
    adjusted-right : C.right ≡ right
    adjusted-right = cong (Iso.inv M.nullhomotopyIso)
      (λ i → projection i , compPath-filler' (cong M.post projection) q (~ i))
      ∙ Iso.ret M.nullhomotopyIso right

    action-equation : isHomogeneous F.F
      → F.action ∘∙ M.pair left difference ≡ right
    action-equation homogeneous = C.action-equation homogeneous ∙ adjusted-right

  value : (d : typ D)
    → fst difference d ≡ sym (snd (fst left d))
      ∙ (cong f (λ i → fst (projection i) d) ∙ snd (fst right d))
  value d = C.value d
    ∙ cong (sym (snd (fst left d)) ∙_)
      (cong-∙ (λ v → fst v d) (cong M.post projection) q)

