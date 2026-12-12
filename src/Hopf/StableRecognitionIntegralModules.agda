{-# OPTIONS --safe --cubical #-}
module Hopf.StableRecognitionIntegralModules where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.CommRing using (CommRing→Ring)
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Algebra.Module

ℤRing = CommRing→Ring ℤCommRing

-- Every abelian group has its canonical integral module structure.
-- This is deliberately not a characteristic-two assertion.
integral : (A : AbGroup ℓ-zero) → LeftModule ℤRing ℓ-zero
fst (integral A) = fst A
LeftModuleStr.0m (snd (integral A)) = AbGroupStr.0g (snd A)
LeftModuleStr._+_ (snd (integral A)) = AbGroupStr._+_ (snd A)
LeftModuleStr.-_ (snd (integral A)) = AbGroupStr.-_ (snd A)
LeftModuleStr._⋆_ (snd (integral A)) r x = r ℤ[ AbGroup→Group A ]· x
IsLeftModule.+IsAbGroup (LeftModuleStr.isLeftModule (snd (integral A))) =
  AbGroupStr.isAbGroup (snd A)
IsLeftModule.⋆Assoc (LeftModuleStr.isLeftModule (snd (integral A))) r s x =
  cong (_ℤ[ AbGroup→Group A ]· x) (ℤ·≡· r s)
  ∙ homPresℤ· scalar s r
  where
  scalar : GroupHom ℤGroup (AbGroup→Group A)
  scalar = (λ z → z ℤ[ AbGroup→Group A ]· x) ,
    makeIsGroupHom (distrℤ· (AbGroup→Group A) x)
IsLeftModule.⋆DistR+ (LeftModuleStr.isLeftModule (snd (integral A))) r x y =
  ℤ·isHom r A x y
IsLeftModule.⋆DistL+ (LeftModuleStr.isLeftModule (snd (integral A))) r s x =
  distrℤ· (AbGroup→Group A) x r s
IsLeftModule.⋆IdL (LeftModuleStr.isLeftModule (snd (integral A))) x =
  AbGroupStr.+IdR (snd A) x

linear : {A B : AbGroup ℓ-zero} → AbGroupHom A B
  → LeftModuleHom (integral A) (integral B)
fst (linear f) = fst f
IsLeftModuleHom.pres0 (snd (linear f)) = IsGroupHom.pres1 (snd f)
IsLeftModuleHom.pres+ (snd (linear f)) = IsGroupHom.pres· (snd f)
IsLeftModuleHom.pres- (snd (linear f)) = IsGroupHom.presinv (snd f)
IsLeftModuleHom.pres⋆ (snd (linear f)) r x = homPresℤ· f x r
