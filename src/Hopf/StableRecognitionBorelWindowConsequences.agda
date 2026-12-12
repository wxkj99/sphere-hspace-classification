{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelWindowConsequences where

-- Consequences for the actual kernel/image quotient used by the pages.
-- A zero cokernel gives merely existing preimages, which suffices to
-- determine a homomorphism between the two-element coefficient groups.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup using (AbGroupHom; AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparison as Comparison

group-hom : ∀ {ℓ} {R : Ring ℓ} {A B : LeftModule R ℓ}
  → LeftModuleHom A B → GroupHom (LeftModule→Group A) (LeftModule→Group B)
fst (group-hom f) = fst f
snd (group-hom f) = makeIsGroupHom (IsLeftModuleHom.pres+ (snd f))

group-iso : ∀ {ℓ} {R : Ring ℓ} {A B : LeftModule R ℓ}
  → LinearIso A B → GroupIso (LeftModule→Group A) (LeftModule→Group B)
fst (group-iso e) = iso (fst (LinearIso.forward e)) (fst (LinearIso.backward e))
  (LinearIso.section e) (LinearIso.retract e)
snd (group-iso e) = snd (group-hom (LinearIso.forward e))

surjective-from-zero-homology : ∀ {ℓ} {R : Ring ℓ} (W : Window {R = R})
  → isContr (fst (Window.lower W)) → isContr (Homology.H W)
  → isSurjection (fst (Window.up W))
surjective-from-zero-homology W lower-small homology-small y = PT.map
  (λ { (x , boundary) → x , (sym (C.+IdR (fst (Window.up W) x)) ∙ cong fst boundary) })
  (Comparison.Boundary.equality→boundary H.boundary-complex H.Cycles.cycle-zero cycle
    (isContr→isProp homology-small _ _))
  where
  module H = Homology W
  module C = LeftModuleStr (snd (Window.center W))
  cycle : H.Cycles.H₁
  cycle = y , isContr→isProp lower-small _ _

field-surjective-one : (f : AbGroupHom ℤ/2 ℤ/2)
  → isSurjection (fst f) → fst f one2 ≡ one2
field-surjective-one f onto = PT.rec (AbGroupStr.is-set (snd ℤ/2) _ _) witness (onto one2)
  where
  cases : (x : fst ℤ/2) → fst f x ≡ one2 → fst f one2 ≡ one2
  cases = ℤ/2-elim
    (λ equality → Empty.rec (snotz (sym (cong fst
      (sym (IsGroupHom.pres1 (snd f)) ∙ equality)))))
    (λ equality → equality)
  witness : fiber (fst f) one2 → fst f one2 ≡ one2
  witness (x , equality) = cases x equality
