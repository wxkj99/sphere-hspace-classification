{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberChangeProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.FunExt using (funExt∙⁻)
open import Cubical.Foundations.GroupoidLaws
  using (cong-∙; assoc; lCancel; rCancel; lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-iso-snd)
import Hopf.StableRecognitionPointedFiberSquare as Square
open import Hopf.StableRecognitionFiberwiseIsoProjection using (sigma-retract-first)
import Hopf.StableRecognitionFiberwiseIsoProjection as Projection

module Change {A B : Pointed₀} {f g : A →∙ B} (h : f ∙∼ g) where
  -- This is exactly the fiberwise iso used by fiber∙-respects-∙∼.
  at : (a : typ A) → Iso (fst f a ≡ pt B) (fst g a ≡ pt B)
  Iso.fun (at a) p = sym (fst h a) ∙ p
  Iso.inv (at a) q = fst h a ∙ q
  Iso.sec (at a) q = assoc _ _ _
    ∙ cong (_∙ q) (lCancel _) ∙ sym (lUnit _) ∙ refl
  Iso.ret (at a) p = assoc _ _ _
    ∙ cong (_∙ p) (rCancel _) ∙ sym (lUnit _) ∙ refl

  opaque
    inverse-point-first : cong fst (snd (invEquiv∙ (fiber∙-respects-∙∼ h))) ≡ refl
    inverse-point-first = Projection.Vertical.inverse-point-first at
      (pt A) (snd f) (snd g) (λ i → snd (snd (fiber∙-respects-∙∼ h) i))

