{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelComparisonAssembly where

-- The algebraic comparison loop: a checked equality on the model basis
-- gives the full linear differential square; equality on the specified
-- remaining cycles gives the entire next-page quotient square.
-- The concrete model below supplies its own representatives and inverse
-- coordinates. Only the actual geometric product identities remain.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear using (Linear; run; single)
open import Hopf.StableRecognitionBorelGradedHomology using (freeModule; module-map)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedExponentTwo using (ExponentTwo)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionBorelIntegralHom as IntegralHom
import Hopf.StableRecognitionBorelPageExtension as Extend
import Hopf.StableRecognitionBorelRepresentatives as Representatives
import Hopf.StableRecognitionBorelCountdown as Count

coordinates : {A B : LeftModule Integral.ℤRing ℓ-zero}
  → LeftModuleEquiv A B → LinearIso A B
coordinates {A} {B} e = IntegralHom.coordinates {A = A} {B = B}
  (equivToIso (fst e) , makeIsGroupHom (IsLeftModuleHom.pres+ (snd e)))

module Chain {X Y : Type} (d : Linear X Y)
  (A B : LeftModule Integral.ℤRing ℓ-zero) (twoA : ExponentTwo A) (twoB : ExponentTwo B)
  (delta : LeftModuleHom A B) (x-value : X → fst A) (y-value : Y → fst B) where
  private
    module X = Extend.On X A twoA x-value
    module Y = Extend.On Y B twoB y-value

  from-basis : ((x : X) → fst delta (x-value x) ≡ Y.map (run d (single x)))
    → (v : F₂ X) → fst delta (X.map v) ≡ Y.map (run d v)
  from-basis given = Extend.linear-ext
    (compLeftModuleHom X.hom delta) (compLeftModuleHom (module-map d) Y.hom)
    (λ x → cong (fst delta) (X.on-single x) ∙ given x)

module Next (W V : Window {R = Integral.ℤRing}) (X : Type)
  (A : LeftModule Integral.ℤRing ℓ-zero)
  (source-next : LeftModuleEquiv (Homology.H-module W) (freeModule X))
  (target-next : LeftModuleEquiv (Homology.H-module V) A)
  (current : WindowMap W V) (two : ExponentTwo A) (value : X → fst A)
  (representative : X → Homology.Cycles.H₁ W)
  (inverse-basis : (x : X) → invEq (fst source-next) (single x)
    ≡ Homology.cycle-class W (representative x))
  (on-representative : (x : X)
    → fst (fst target-next)
      (Homology.cycle-class V (fst (InducedWindow.cycle-map current) (representative x)))
      ≡ value x) where
  private
    module F = InducedWindow current
    S = coordinates source-next
    T = coordinates target-next
    module E = Extend.On X A two value

    after : LeftModuleHom (freeModule X) A
    after = compLeftModuleHom (LinearIso.backward S)
      (compLeftModuleHom F.homology-map (LinearIso.forward T))

    after-single : (x : X) → fst after (single x) ≡ value x
    after-single x = cong (λ z → fst (LinearIso.forward T) (fst F.homology-map z)) (inverse-basis x)
      ∙ cong (fst (LinearIso.forward T)) (F.on-class (representative x))
      ∙ on-representative x

    after-evaluation : (v : F₂ X) → fst after v ≡ E.map v
    after-evaluation = Extend.linear-ext after E.hom
      (λ x → after-single x ∙ sym (E.on-single x))

  map : LeftModuleHom (freeModule X) A
  map = E.hom

  on-single : (x : X) → fst map (single x) ≡ value x
  on-single = E.on-single

  next-square : (z : Homology.H W)
    → fst map (fst (fst source-next) z)
      ≡ fst (fst target-next) (fst F.homology-map z)
  next-square z = sym (after-evaluation (fst (LinearIso.forward S) z))
    ∙ cong (λ w → fst (LinearIso.forward T) (fst F.homology-map w)) (LinearIso.retract S z)

-- No hypothesis is needed for the model's homology coordinates or its
-- representatives: these are exactly the previously proved actual ones.
module ModelStep (pool : Count.Pool) (k p q : ℕ) where
  private
    module R = Representatives.Step pool k p q

  module Into (V : Window {R = Integral.ℤRing}) (A : LeftModule Integral.ℤRing ℓ-zero)
    (target-next : LeftModuleEquiv (Homology.H-module V) A)
    (current : WindowMap R.C.actual-window V) (two : ExponentTwo A)
    (value : R.A.Next.C.Basis → fst A)
    (on-representative : (b : R.A.Next.C.Basis)
      → fst (fst target-next) (Homology.cycle-class V
        (fst (InducedWindow.cycle-map current) (R.remaining-basis-cycle b))) ≡ value b) where
    private
      module Result = Next R.C.actual-window V R.A.Next.C.Basis A
        (R.M.Step.next-page-equivalence k p q) target-next current two value
        R.remaining-basis-cycle (λ b → R.next-inverse (single b)) on-representative
    open Result public using (map; on-single; next-square)
