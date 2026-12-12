{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionWindowMapInverse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionFiniteComparison as Comparison
import Hopf.StableRecognitionWindowMapComposition as Composition

-- An inverse of the SPECIFIED linear equivalence, rather than an
-- independently chosen isomorphism of its source and target modules.
module Linear {ℓ : Level} {R : Ring ℓ} {A B : LeftModule R ℓ}
  (f : LeftModuleHom A B) (equivalence : isEquiv (fst f)) where
  private
    module A = LeftModuleStr (snd A)
    module B = LeftModuleStr (snd B)
    module f = IsLeftModuleHom (snd f)

  carrier : fst A ≃ fst B
  carrier = fst f , equivalence

  injective : {x y : fst A} → fst f x ≡ fst f y → x ≡ y
  injective {x} {y} = Comparison.equiv-injective equivalence x y

  inverse : LeftModuleHom B A
  fst inverse = invEq carrier
  snd inverse .IsLeftModuleHom.pres0 = injective
    (secEq carrier B.0m ∙ sym f.pres0)
  snd inverse .IsLeftModuleHom.pres+ x y = injective
    (secEq carrier (B._+_ x y)
     ∙ sym (cong₂ B._+_ (secEq carrier x) (secEq carrier y))
     ∙ sym (f.pres+ (invEq carrier x) (invEq carrier y)))
  snd inverse .IsLeftModuleHom.pres- x = injective
    (secEq carrier (B.- x) ∙ sym (cong B.-_ (secEq carrier x))
     ∙ sym (f.pres- (invEq carrier x)))
  snd inverse .IsLeftModuleHom.pres⋆ r x = injective
    (secEq carrier (B._⋆_ r x) ∙ sym (cong (B._⋆_ r) (secEq carrier x))
     ∙ sym (f.pres⋆ r (invEq carrier x)))

  section : ∀ x → fst f (fst inverse x) ≡ x
  section = secEq carrier

  retract : ∀ x → fst inverse (fst f x) ≡ x
  retract = retEq carrier

  coordinates : LinearIso A B
  coordinates .LinearIso.forward = f
  coordinates .LinearIso.backward = inverse
  coordinates .LinearIso.section = section
  coordinates .LinearIso.retract = retract

module At {ℓ : Level} {R : Ring ℓ} {W V : Window {R = R}}
  (f : WindowMap W V) (e : Composition.IsEquivalence f) where
  private
    module W = Window W
    module V = Window V
    module f = WindowMap f
    module U = Linear f.upper-map (Composition.IsEquivalence.upper e)
    module C = Linear f.center-map (Composition.IsEquivalence.center e)
    module L = Linear f.lower-map (Composition.IsEquivalence.lower e)

  backward : WindowMap V W
  backward .WindowMap.upper-map = U.inverse
  backward .WindowMap.center-map = C.inverse
  backward .WindowMap.lower-map = L.inverse
  backward .WindowMap.upper-square x = C.injective
    (C.section (fst V.up x)
      ∙ cong (fst V.up) (sym (U.section x))
      ∙ sym (f.upper-square (fst U.inverse x)))
  backward .WindowMap.lower-square x = L.injective
    (L.section (fst V.down x)
      ∙ cong (fst V.down) (sym (C.section x))
      ∙ sym (f.lower-square (fst C.inverse x)))

  module Forward = InducedWindow f
  module Backward = InducedWindow backward

  homology-coordinates : LinearIso Forward.HW.H-module Forward.HV.H-module
  homology-coordinates .LinearIso.forward = Forward.homology-map
  homology-coordinates .LinearIso.backward = Backward.homology-map
  homology-coordinates .LinearIso.section = SQ.elimProp (λ _ → SQ.squash/ _ _)
    (λ x → cong Forward.HV.cycle-class (Forward.HV.Cycles.cycle-path (C.section (fst x))))
  homology-coordinates .LinearIso.retract = SQ.elimProp (λ _ → SQ.squash/ _ _)
    (λ x → cong Forward.HW.cycle-class (Forward.HW.Cycles.cycle-path (C.retract (fst x))))

  -- The quotient action of the actual inverse window is precisely the
  -- inverse of the already specified forward homology equivalence.
  homology-inverse-value : (x : Forward.HV.H)
    → fst Backward.homology-map x
      ≡ invEq (fst (Composition.homology-equivalence f e)) x
  homology-inverse-value x = Comparison.equiv-injective
    (snd (fst (Composition.homology-equivalence f e))) _ _
    (LinearIso.section homology-coordinates x
      ∙ sym (secEq (fst (Composition.homology-equivalence f e)) x))

  on-cycle : (x : Forward.HV.Cycles.H₁)
    → fst Backward.homology-map (Forward.HV.cycle-class x)
      ≡ Forward.HW.cycle-class (fst Backward.cycle-map x)
  on-cycle x = refl
