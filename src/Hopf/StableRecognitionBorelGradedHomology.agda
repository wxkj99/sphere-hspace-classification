{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelGradedHomology where

-- The homology object is exactly Bott.ModuleHomologyWindow's native
-- kernel/image quotient, so the finite comparison theorem can consume
-- it.  Integral module structure merely packages the abelian F₂ sums;
-- it neither changes their coefficients nor assumes characteristic 2
-- for an arbitrary target.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.SetQuotients as Q
open import Bott.Algebra.ModuleHomologyWindow using (Window)
import Bott.Algebra.ModuleHomologyWindow as Native
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
open import Hopf.StableRecognitionBorelGrading using (Labels)
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionIntegralModules as Integral

freeModule : (A : Type) → LeftModule Integral.ℤRing ℓ-zero
freeModule A = Integral.integral (freeGroup A)

module-map : {A B : Type} → Linear A B → LeftModuleHom (freeModule A) (freeModule B)
module-map f = Integral.linear (run f , makeIsGroupHom (add-law f))

module At (t : ℕ) (ls : Labels) (p q : ℕ) where
  module W = Graded.At t ls p q

  window : Window {R = Integral.ℤRing}
  Window.upper window = freeModule W.L.Basis
  Window.center window = freeModule W.C.Basis
  Window.lower window = freeModule W.R.Basis
  Window.up window = module-map W.d-in
  Window.down window = module-map W.d-out
  Window.consecutive-zero window = W.d-squared

  module H = Native.Homology window

  private
    π = run W.projection
    ι = run W.insertion

    respects : (a b : H.Cycles.H₁) → H.Quotient.BoundaryRelated a b → π (fst a) ≡ π (fst b)
    respects a b (w , boundary) = sym (cong (_⊕ π (fst a)) (W.projection-d w))
      ∙ sym (add-law W.projection (run W.d-in w) (fst a))
      ∙ cong π (cong fst boundary)

  coordinates : H.H → F₂ W.B.Basis
  coordinates = Q.rec Q.squash/ (λ a → π (fst a)) respects

  inserted-cycle : F₂ W.B.Basis → H.Cycles.H₁
  inserted-cycle v = ι v , W.d-insertion v

  from-remaining : F₂ W.B.Basis → H.H
  from-remaining v = H.cycle-class (inserted-cycle v)

  coordinates-from : ∀ v → coordinates (from-remaining v) ≡ v
  coordinates-from = W.projection-insertion

  from-coordinates : ∀ v → from-remaining (coordinates v) ≡ v
  from-coordinates = Q.elimProp (λ _ → Q.squash/ _ _) λ { (v , closed) →
    Q.eq/ _ _ (run W.h-in v , H.Cycles.cycle-path
      (cong (_⊕ ι (π v)) (W.cycle-normalization v closed)
        ∙ assoc v (ι (π v)) (ι (π v))
        ∙ cong (v ⊕_) (double (ι (π v))) ∙ runit v)) }

  homology-iso : Iso H.H (F₂ W.B.Basis)
  Iso.fun homology-iso = coordinates
  Iso.inv homology-iso = from-remaining
  Iso.sec homology-iso = coordinates-from
  Iso.ret homology-iso = from-coordinates

  coordinates-linear : LeftModuleHom H.H-module (freeModule W.B.Basis)
  fst coordinates-linear = coordinates
  IsLeftModuleHom.pres0 (snd coordinates-linear) = zero-law W.projection
  IsLeftModuleHom.pres+ (snd coordinates-linear) = Q.elimProp2 (λ _ _ → Q.squash/ _ _)
    (λ x y → add-law W.projection (fst x) (fst y))
  IsLeftModuleHom.pres- (snd coordinates-linear) = Q.elimProp (λ _ → Q.squash/ _ _)
    (λ x → IsLeftModuleHom.pres- (snd (module-map W.projection)) (fst x))
  IsLeftModuleHom.pres⋆ (snd coordinates-linear) r = Q.elimProp (λ _ → Q.squash/ _ _)
    (λ x → IsLeftModuleHom.pres⋆ (snd (module-map W.projection)) r (fst x))

  homology-module-equivalence : LeftModuleEquiv H.H-module (freeModule W.B.Basis)
  fst homology-module-equivalence = isoToEquiv homology-iso
  snd homology-module-equivalence = snd coordinates-linear

  -- The specified representatives are used to identify H(Phi_r)
  -- with Phi_(r+1), rather than choosing an arbitrary vector-space iso.
  remaining-basis-cycle : W.B.Basis → H.Cycles.H₁
  remaining-basis-cycle b = inserted-cycle (single b)

  remaining-basis-value : (b : W.B.Basis)
    → coordinates (H.cycle-class (remaining-basis-cycle b)) ≡ single b
  remaining-basis-value b = coordinates-from (single b)
