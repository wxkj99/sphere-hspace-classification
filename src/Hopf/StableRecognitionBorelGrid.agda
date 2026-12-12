{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelGrid where

-- Actual Borel pages in the exact FiniteComparisonGrid interface.
-- The decisions at the first-quadrant boundary give genuine zero
-- modules.  Both incoming and outgoing maps come from the same
-- already checked global differential.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; inj-+m)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetQuotients as Q
open import Cubical.Algebra.Module
open import Bott.Algebra.LinearMapOperations using (zeroHom)
import Bott.Algebra.ModuleHomologyWindow as Native
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
import Hopf.StableRecognitionBorelFinite as Finite
open import Hopf.StableRecognitionBorelGrading using (Labels; marks)
import Hopf.StableRecognitionBorelGrading as Grading
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelGradedHomology as Homology
import Hopf.StableRecognitionBorelBasisEquivalence as Reindex
import Hopf.StableRecognitionBorelEmpty as EmptyBasis
import Hopf.StableRecognitionBorelPages as Pages
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionFiniteComparisonGrid as Comparison
import Hopf.StableRecognitionBorelGridDecisions as Decisions

module Grid = Comparison.FiniteGrid {ℓ = ℓ-zero} Integral.ℤRing
module Decision = Decisions.Over Integral.ℤRing

module At (k : ℕ) (ls : Labels) where
  private
    t = suc k
    r = suc t
    module G = Grading.At t

  module Cell (p q : ℕ) = Graded.At t ls p q

  page : Grid.Grid
  page p q = Homology.freeModule (Cell.C.Basis p q)

  module Coordinate (p q : ℕ) where
    module W = Cell p q

    in-basis-iso : (a : ℕ) → a + r ≡ p
      → Iso (Cell.C.Basis a (q + t)) W.L.Basis
    Iso.fun (in-basis-iso a position) (x , hp , hq) = x , (cong (_+ r) hp ∙ position) , hq
    Iso.inv (in-basis-iso a position) (x , hp , hq) = x , inj-+m {m = r} (hp ∙ sym position) , hq
    Iso.sec (in-basis-iso a position) (x , h) = Σ≡Prop
      (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) refl
    Iso.ret (in-basis-iso a position) (x , h) = Σ≡Prop
      (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) refl

    out-basis-iso : (b : ℕ) → b + t ≡ q
      → Iso (Cell.C.Basis (p + r) b) W.R.Basis
    Iso.fun (out-basis-iso b position) (x , hp , hq) = x , hp , (cong (_+ t) hq ∙ position)
    Iso.inv (out-basis-iso b position) (x , hp , hq) = x , hp , inj-+m {m = t} (hq ∙ sym position)
    Iso.sec (out-basis-iso b position) (x , h) = Σ≡Prop
      (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) refl
    Iso.ret (out-basis-iso b position) (x , h) = Σ≡Prop
      (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) refl

    in-empty : ¬ (r ≤ p) → W.L.Basis → Empty.⊥
    in-empty bad (x , hp , hq) = bad (G.p ls x , hp)

    out-empty : ¬ (t ≤ q) → W.R.Basis → Empty.⊥
    out-empty bad (x , hp , hq) = bad (G.q ls x , hq)

    private
      in-positive : (a : ℕ) → a + r ≡ p → LeftModuleHom {R = Integral.ℤRing}
        (page a (q + t)) (Homology.freeModule W.L.Basis)
      in-positive a position = Homology.module-map (Reindex.On.forward (in-basis-iso a position))

      in-positive-inverse : (a : ℕ) → a + r ≡ p → LeftModuleHom {R = Integral.ℤRing}
        (Homology.freeModule W.L.Basis) (page a (q + t))
      in-positive-inverse a position = Homology.module-map (Reindex.On.backward (in-basis-iso a position))

      in-negative : LeftModuleHom {R = Integral.ℤRing} Grid.Zero (Homology.freeModule W.L.Basis)
      in-negative = zeroHom {R = Integral.ℤRing}

      in-negative-inverse : LeftModuleHom {R = Integral.ℤRing} (Homology.freeModule W.L.Basis) Grid.Zero
      in-negative-inverse = zeroHom {R = Integral.ℤRing}

      out-positive : (b : ℕ) → b + t ≡ q → LeftModuleHom {R = Integral.ℤRing}
        (page (p + r) b) (Homology.freeModule W.R.Basis)
      out-positive b position = Homology.module-map (Reindex.On.forward (out-basis-iso b position))

      out-positive-inverse : (b : ℕ) → b + t ≡ q → LeftModuleHom {R = Integral.ℤRing}
        (Homology.freeModule W.R.Basis) (page (p + r) b)
      out-positive-inverse b position = Homology.module-map (Reindex.On.backward (out-basis-iso b position))

      out-negative : LeftModuleHom {R = Integral.ℤRing} Grid.Zero (Homology.freeModule W.R.Basis)
      out-negative = zeroHom {R = Integral.ℤRing}

      out-negative-inverse : LeftModuleHom {R = Integral.ℤRing} (Homology.freeModule W.R.Basis) Grid.Zero
      out-negative-inverse = zeroHom {R = Integral.ℤRing}

    in-forward : LeftModuleHom {R = Integral.ℤRing} (Grid.incoming k page p q) (Homology.freeModule W.L.Basis)
    in-forward = Decision.incoming-to k page p q (Homology.freeModule W.L.Basis) in-positive in-negative

    in-backward : LeftModuleHom {R = Integral.ℤRing} (Homology.freeModule W.L.Basis) (Grid.incoming k page p q)
    in-backward = Decision.incoming-from k page p q (Homology.freeModule W.L.Basis) in-positive-inverse in-negative-inverse

    out-forward : LeftModuleHom {R = Integral.ℤRing} (Grid.outgoing k page p q) (Homology.freeModule W.R.Basis)
    out-forward = Decision.outgoing-to k page p q (Homology.freeModule W.R.Basis) out-positive out-negative

    out-backward : LeftModuleHom {R = Integral.ℤRing} (Homology.freeModule W.R.Basis) (Grid.outgoing k page p q)
    out-backward = Decision.outgoing-from k page p q (Homology.freeModule W.R.Basis) out-positive-inverse out-negative-inverse

    in-to-from : ∀ v → fst in-forward (fst in-backward v) ≡ v
    in-to-from = Decision.incoming-section k page p q (Homology.freeModule W.L.Basis)
      in-positive in-positive-inverse in-negative in-negative-inverse
      (λ a position → Reindex.On.forward-backward (in-basis-iso a position))
      (λ bad v → sym (EmptyBasis.collapse (in-empty bad) v))

    in-from-to : ∀ v → fst in-backward (fst in-forward v) ≡ v
    in-from-to = Decision.incoming-retraction k page p q (Homology.freeModule W.L.Basis)
      in-positive in-positive-inverse in-negative in-negative-inverse
      (λ a position → Reindex.On.backward-forward (in-basis-iso a position))
      (λ bad v → refl)

    out-to-from : ∀ v → fst out-forward (fst out-backward v) ≡ v
    out-to-from = Decision.outgoing-section k page p q (Homology.freeModule W.R.Basis)
      out-positive out-positive-inverse out-negative out-negative-inverse
      (λ b position → Reindex.On.forward-backward (out-basis-iso b position))
      (λ bad v → sym (EmptyBasis.collapse (out-empty bad) v))

    out-from-to : ∀ v → fst out-backward (fst out-forward v) ≡ v
    out-from-to = Decision.outgoing-retraction k page p q (Homology.freeModule W.R.Basis)
      out-positive out-positive-inverse out-negative out-negative-inverse
      (λ b position → Reindex.On.backward-forward (out-basis-iso b position))
      (λ bad v → refl)

    differential : Grid.Differential k page p q
    Grid.Differential.up differential = compLeftModuleHom in-forward (Homology.module-map W.d-in)
    Grid.Differential.down differential = compLeftModuleHom {R = Integral.ℤRing} (Homology.module-map W.d-out) out-backward
    Grid.Differential.consecutive-zero differential v = cong (fst out-backward) (W.d-squared (fst in-forward v))
      ∙ IsLeftModuleHom.pres0 (snd out-backward)

    module Current = Homology.At t ls p q

    actual-window = Grid.Differential.window differential

    to-native : Native.WindowMap actual-window Current.window
    Native.WindowMap.upper-map to-native = in-forward
    Native.WindowMap.center-map to-native = idLeftModuleHom {R = Integral.ℤRing} (page p q)
    Native.WindowMap.lower-map to-native = out-forward
    Native.WindowMap.upper-square to-native v = refl
    Native.WindowMap.lower-square to-native v = out-to-from (run W.d-out v)

    from-native : Native.WindowMap Current.window actual-window
    Native.WindowMap.upper-map from-native = in-backward
    Native.WindowMap.center-map from-native = idLeftModuleHom {R = Integral.ℤRing} (page p q)
    Native.WindowMap.lower-map from-native = out-backward
    Native.WindowMap.upper-square from-native v = sym (cong (run W.d-in) (in-to-from v))
    Native.WindowMap.lower-square from-native v = refl

    module Forward = Native.InducedWindow to-native
    module Backward = Native.InducedWindow from-native

    private
      forward-backward : ∀ x → fst Forward.homology-map (fst Backward.homology-map x) ≡ x
      forward-backward = Q.elimProp (λ _ → Q.squash/ _ _) λ x →
        cong Current.H.cycle-class (Current.H.Cycles.cycle-path refl)

      backward-forward : ∀ x → fst Backward.homology-map (fst Forward.homology-map x) ≡ x
      backward-forward = Q.elimProp (λ _ → Q.squash/ _ _) λ x →
        cong Forward.HW.cycle-class (Forward.HW.Cycles.cycle-path refl)

    homology-native-iso : Iso Forward.HW.H Current.H.H
    Iso.fun homology-native-iso = fst Forward.homology-map
    Iso.inv homology-native-iso = fst Backward.homology-map
    Iso.sec homology-native-iso = forward-backward
    Iso.ret homology-native-iso = backward-forward

    homology-native-equivalence : LeftModuleEquiv {R = Integral.ℤRing} Forward.HW.H-module Current.H.H-module
    fst homology-native-equivalence = isoToEquiv homology-native-iso
    snd homology-native-equivalence = snd Forward.homology-map

    up-forget : ∀ v → run W.C.inclusion (fst (Grid.Differential.up differential) v)
      ≡ run (Finite.differential (marks ls)) (run W.L.inclusion (fst in-forward v))
    up-forget v = W.d-in-commutes (fst in-forward v)

    down-forget : ∀ v → run W.R.inclusion (fst out-forward (fst (Grid.Differential.down differential) v))
      ≡ run (Finite.differential (marks ls)) (run W.C.inclusion v)
    down-forget v = cong (run W.R.inclusion) (out-to-from (run W.d-out v)) ∙ W.d-out-commutes v

    -- The incoming arrow and its source's outgoing arrow are the same
    -- global differential under explicit subbasis coordinate isos.
    incoming-target-iso : (a : ℕ) → a + r ≡ p
      → Iso (Cell.R.Basis a (q + t)) W.C.Basis
    Iso.fun (incoming-target-iso a position) (x , hp , hq) = x , (hp ∙ position) , inj-+m {m = t} hq
    Iso.inv (incoming-target-iso a position) (x , hp , hq) = x , (hp ∙ sym position) , cong (_+ t) hq
    Iso.sec (incoming-target-iso a position) (x , h) = Σ≡Prop
      (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) refl
    Iso.ret (incoming-target-iso a position) (x , h) = Σ≡Prop
      (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) refl

    incoming-is-source-outgoing : ∀ a position v
      → run W.d-in (run (Reindex.On.forward (in-basis-iso a position)) v)
        ≡ run (Reindex.On.forward (incoming-target-iso a position)) (run (Cell.d-out a (q + t)) v)
    incoming-is-source-outgoing a position v = W.C.injective
      (W.d-in-commutes (run (Reindex.On.forward (in-basis-iso a position)) v)
        ∙ cong (run (Finite.differential (marks ls)))
          (Reindex.On.forget-commutes (in-basis-iso a position) fst fst (λ _ → refl) v)
        ∙ sym (Cell.d-out-commutes a (q + t) v)
        ∙ sym (Reindex.On.forget-commutes (incoming-target-iso a position) fst fst (λ _ → refl)
          (run (Cell.d-out a (q + t)) v)))

module Model (pool : Pages.Pool) where
  module Page (k : ℕ) = At k (Pages.labels (suc k) (Pages.advance k pool))

  page : ℕ → Grid.Grid
  page k = Page.page k

  differential : (k p q : ℕ) → Grid.Differential k (page k) p q
  differential k p q = Page.Coordinate.differential k p q

  module Step (k p q : ℕ) where
    module Coordinate = Page.Coordinate k p q
    module Algebra = Pages.Step (suc k) (Pages.advance k pool) p q

    next-page-equivalence : LeftModuleEquiv {R = Integral.ℤRing} Coordinate.Forward.HW.H-module (page (suc k) p q)
    fst next-page-equivalence = compEquiv (fst Coordinate.homology-native-equivalence)
      (fst Algebra.next-page-equivalence)
    snd next-page-equivalence = snd (compLeftModuleHom Coordinate.Forward.homology-map
      (fst (fst Algebra.next-page-equivalence) , snd Algebra.next-page-equivalence))
