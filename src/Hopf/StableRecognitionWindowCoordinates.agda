{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionWindowCoordinates where

-- Conjugate a genuine three-term window by specified linear isomorphisms.
-- The resulting homology equivalence is the actual induced quotient map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

linear-equivalence : ∀ {ℓ} {R : Ring ℓ} {A B : LeftModule R ℓ}
  → LinearIso A B → LeftModuleEquiv A B
fst (linear-equivalence e) = isoToEquiv record
  { fun = fst (LinearIso.forward e)
  ; inv = fst (LinearIso.backward e)
  ; sec = LinearIso.section e
  ; ret = LinearIso.retract e }
snd (linear-equivalence e) = snd (LinearIso.forward e)

compose : ∀ {ℓ} {R : Ring ℓ} {A B C : LeftModule R ℓ}
  → LinearIso A B → LinearIso B C → LinearIso A C
compose e f .LinearIso.forward = compLeftModuleHom (LinearIso.forward e) (LinearIso.forward f)
compose e f .LinearIso.backward = compLeftModuleHom (LinearIso.backward f) (LinearIso.backward e)
compose e f .LinearIso.section x = cong (fst (LinearIso.forward f))
  (LinearIso.section e (fst (LinearIso.backward f) x)) ∙ LinearIso.section f x
compose e f .LinearIso.retract x = cong (fst (LinearIso.backward e))
  (LinearIso.retract f (fst (LinearIso.forward e) x)) ∙ LinearIso.retract e x

module Over {ℓ : Level} (R : Ring ℓ) where
  module G = Grid.FiniteGrid {ℓ = ℓ} R

  module At (s : ℕ) (E : G.Grid) (p q : ℕ) (W : Window {R = R})
    (u : LinearIso (G.incoming s E p q) (Window.upper W))
    (c : LinearIso (E p q) (Window.center W))
    (l : LinearIso (G.outgoing s E p q) (Window.lower W)) where
    private
      module W = Window W
      module u = LinearIso u
      module c = LinearIso c
      module l = LinearIso l

    differential : G.Differential s E p q
    differential .G.Differential.up = compLeftModuleHom u.forward
      (compLeftModuleHom W.up c.backward)
    differential .G.Differential.down = compLeftModuleHom c.forward
      (compLeftModuleHom W.down l.backward)
    differential .G.Differential.consecutive-zero x =
      cong (λ z → fst l.backward (fst W.down z))
        (c.section (fst W.up (fst u.forward x)))
      ∙ cong (fst l.backward) (W.consecutive-zero (fst u.forward x))
      ∙ IsLeftModuleHom.pres0 (snd l.backward)

    actual-window : Window {R = R}
    actual-window = G.Differential.window differential

    to-native : WindowMap actual-window W
    to-native .WindowMap.upper-map = u.forward
    to-native .WindowMap.center-map = c.forward
    to-native .WindowMap.lower-map = l.forward
    to-native .WindowMap.upper-square x = c.section (fst W.up (fst u.forward x))
    to-native .WindowMap.lower-square x = l.section (fst W.down (fst c.forward x))

    from-native : WindowMap W actual-window
    from-native .WindowMap.upper-map = u.backward
    from-native .WindowMap.center-map = c.backward
    from-native .WindowMap.lower-map = l.backward
    from-native .WindowMap.upper-square x = sym
      (cong (λ z → fst c.backward (fst W.up z)) (u.section x))
    from-native .WindowMap.lower-square x = sym
      (cong (λ z → fst l.backward (fst W.down z)) (c.section x))

    module Forward = InducedWindow to-native
    module Backward = InducedWindow from-native

    homology-coordinates : LinearIso Forward.HW.H-module Forward.HV.H-module
    homology-coordinates .LinearIso.forward = Forward.homology-map
    homology-coordinates .LinearIso.backward = Backward.homology-map
    homology-coordinates .LinearIso.section = SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong Forward.HV.cycle-class (Forward.HV.Cycles.cycle-path (c.section (fst x))))
    homology-coordinates .LinearIso.retract = SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong Forward.HW.cycle-class (Forward.HW.Cycles.cycle-path (c.retract (fst x))))

    homology-equivalence : LeftModuleEquiv Forward.HW.H-module Forward.HV.H-module
    homology-equivalence = linear-equivalence homology-coordinates
