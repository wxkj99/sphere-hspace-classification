{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedLongRelativeDifferential where

-- At length t=s+1 the raw differential is the actual long J after the
-- actual long K, with specified stage/degree coordinates. It covers
-- the actual d_(s+2). Thus signed raw relative identities can be
-- transferred along an actual surjective WindowMap.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCouple using (ExactAt)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
import Hopf.StableRecognitionDerivedLongRelativePages as BridgeAPI
import Hopf.StableRecognitionLongRelativeCycles as Diagram
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionLinearRepresentativeNaturality as Representative
import Hopf.StableRecognitionDerivedLongRelativeJValue as JValue
open import Cubical.Functions.Surjection using (isSurjection)

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  private
    module Bridge = BridgeAPI.Sections B F M
    module P = Bridge.P

  module Differential (s a k : ℕ) where
    private
      c = suc (s + a)
    private
      module U = Bridge.At s a (suc k)
      module V = Bridge.At s c k
      module J = JValue.Sections.At B F M s c k

    root-source-coordinate : LinearIso (Bridge.Root.Raw.Source s c k)
      (Bridge.Root.Root.Source s c (suc k))
    root-source-coordinate = path-iso (Bridge.Root.source-coordinate s c k)

    boundary-coordinate : LinearIso U.Diagram.A V.Diagram.P
    boundary-coordinate = compose (inverse U.source-coordinate)
      (compose (inverse root-source-coordinate) J.source-coordinate)

    after : LeftModuleHom U.Diagram.A V.Diagram.L
    after = compLeftModuleHom (LinearIso.forward boundary-coordinate) V.Diagram.long-j

    map : LeftModuleHom U.Diagram.L V.Diagram.L
    map = compLeftModuleHom U.Diagram.long-k after

    chosen : fst U.Diagram.L → fst (Bridge.Root.Raw.Source s c k)
    chosen x = fst (LinearIso.backward root-source-coordinate)
      (fst (LinearIso.backward U.source-coordinate) (fst U.Diagram.long-k x))

    chosen-value : ∀ x
      → fst (LinearIso.forward U.source-coordinate)
          (fst (LinearIso.forward root-source-coordinate) (chosen x))
        ≡ fst U.Diagram.long-k x
    chosen-value x = cong (fst (LinearIso.forward U.source-coordinate))
        (LinearIso.section root-source-coordinate
          (fst (LinearIso.backward U.source-coordinate) (fst U.Diagram.long-k x)))
      ∙ LinearIso.section U.source-coordinate (fst U.Diagram.long-k x)

    lifting : (x : fst U.Diagram.L)
      → fst (Bridge.Flat.cross-transition s a k) (chosen x)
        ≡ fst (Bridge.Root.Raw.root-k s a (suc k)) (fst (fst U.representative x))
    lifting x = Raw.value x
      where
      module Raw = Representative.LiftRepresentative
        (Bridge.Flat.cross-transition s a k) (Bridge.Root.Raw.root-k s a (suc k))
        U.Diagram.transition U.Diagram.short-k U.Diagram.long-k U.Diagram.restrict
        (compLeftModuleHom U.representative U.Page.Z.inclusion)
        (compose root-source-coordinate U.source-coordinate) U.target-coordinate U.middle-coordinate
        (λ v → U.transition-square (fst (LinearIso.forward root-source-coordinate) v))
        U.k-square U.original-class U.Diagram.k-square chosen chosen-value

    page-square : (x : fst U.Diagram.L)
      → fst (P.differential s a k) (fst U.to-page x) ≡ fst V.to-page (fst map x)
    page-square x = Bridge.Flat.differential-on-lift s a k
        (fst U.representative x) (chosen x) (lifting x)
      ∙ sym (J.j-value (fst (LinearIso.forward J.source-coordinate) (chosen x))
        ∙ cong (λ v → fst V.Page.page (fst V.Page.j-cycle v))
            (LinearIso.retract J.source-coordinate (chosen x)))

  module WindowAt (s a k : ℕ) where
    private
      c = suc (s + a)
      n = suc (s + c)
    private
      module U = Bridge.At s a (suc (suc k))
      module V = Bridge.At s c (suc k)
      module L = Bridge.At s n k
      module Up = Differential s a (suc k)
      module Down = Differential s c k

    raw : Window {R = Integral.ℤRing}
    raw .Window.upper = U.Diagram.L
    raw .Window.center = V.Diagram.L
    raw .Window.lower = L.Diagram.L
    raw .Window.up = Up.map
    raw .Window.down = Down.map
    raw .Window.consecutive-zero x = cong (fst Down.after)
        (V.Long.Actual.F.S.Im-B→fib⊂Ker-fib→A (suc V.h) _
          PT.∣ fst (LinearIso.forward Up.boundary-coordinate) (fst U.Diagram.long-k x) , refl ∣₁)
      ∙ IsLeftModuleHom.pres0 (snd Down.after)

    cover : WindowMap raw (P.window s a k)
    cover .WindowMap.upper-map = U.to-page
    cover .WindowMap.center-map = V.to-page
    cover .WindowMap.lower-map = L.to-page
    cover .WindowMap.upper-square x = sym (Up.page-square x)
    cover .WindowMap.lower-square x = sym (Down.page-square x)

    upper-onto : isSurjection (fst (WindowMap.upper-map cover))
    upper-onto = U.onto

    center-onto : isSurjection (fst (WindowMap.center-map cover))
    center-onto = V.onto

    lower-onto : isSurjection (fst (WindowMap.lower-map cover))
    lower-onto = L.onto
