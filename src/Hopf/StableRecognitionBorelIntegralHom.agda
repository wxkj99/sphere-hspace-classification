{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelIntegralHom where

-- Any additive map between actual integer modules is linear.  This
-- lets geometric GroupIso coordinates act on the original modules,
-- without replacing their existing scalar operations by a new module.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; GroupIso→GroupHom; invGroupIso)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import Hopf.StableRecognitionIntegralModules using (ℤRing)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)

scalar-formula : (A : LeftModule ℤRing ℓ-zero) (r : ℤ) (x : fst A)
  → LeftModuleStr._⋆_ (snd A) r x ≡ r ℤ[ LeftModule→Group A ]· x
scalar-formula A r x = cong (fst scalar) (sym (rUnitℤ·ℤ r))
  ∙ homPresℤ· scalar (pos 1) r ∙ cong (r ℤ[ LeftModule→Group A ]·_) (M.⋆IdL x)
  where
  module M = LeftModuleStr (snd A)
  scalar : GroupHom ℤGroup (LeftModule→Group A)
  scalar = (λ z → z M.⋆ x) , makeIsGroupHom (λ r s → M.⋆DistL+ r s x)

linear : {A B : LeftModule ℤRing ℓ-zero}
  → GroupHom (LeftModule→Group A) (LeftModule→Group B) → LeftModuleHom A B
fst (linear f) = fst f
IsLeftModuleHom.pres0 (snd (linear f)) = IsGroupHom.pres1 (snd f)
IsLeftModuleHom.pres+ (snd (linear f)) = IsGroupHom.pres· (snd f)
IsLeftModuleHom.pres- (snd (linear f)) = IsGroupHom.presinv (snd f)
IsLeftModuleHom.pres⋆ (snd (linear {A} {B} f)) r x =
  cong (fst f) (scalar-formula A r x) ∙ homPresℤ· f x r
    ∙ sym (scalar-formula B r (fst f x))

coordinates : {A B : LeftModule ℤRing ℓ-zero}
  → GroupIso (LeftModule→Group A) (LeftModule→Group B) → LinearIso A B
coordinates e .LinearIso.forward = linear (GroupIso→GroupHom e)
coordinates e .LinearIso.backward = linear (GroupIso→GroupHom (invGroupIso e))
coordinates e .LinearIso.section = Iso.sec (fst e)
coordinates e .LinearIso.retract = Iso.ret (fst e)
