{-# OPTIONS --safe --cubical #-}
module Bott.Algebra.ModuleHomologyWindow where

-- Homology of C+ -> C -> C- is the actual image quotient of the actual
-- kernel module. Both constructions are reused from TwoTermHomology;
-- no coordinates, vanishing differential, or resolution independence.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology
open import Bott.Algebra.TwoTermChainComparison

module _ {ℓ : Level} {R : Ring ℓ} where
  record Window : Type (ℓ-suc ℓ) where
    field
      upper center lower : LeftModule R ℓ
      down : LeftModuleHom center lower
      up : LeftModuleHom upper center
      consecutive-zero : (x : fst upper) → fst down (fst up x)
        ≡ LeftModuleStr.0m (snd lower)

  module Homology (W : Window) where
    open Window W

    lower-complex : TwoTerm R
    lower-complex .TwoTerm.C₁ = center
    lower-complex .TwoTerm.C₀ = lower
    lower-complex .TwoTerm.differential = down

    module Cycles = NativeHomology lower-complex

    boundary-to-cycles : LeftModuleHom upper Cycles.H₁-module
    fst boundary-to-cycles x = fst up x , consecutive-zero x
    snd boundary-to-cycles .IsLeftModuleHom.pres0 = Cycles.cycle-path (IsLeftModuleHom.pres0 (snd up))
    snd boundary-to-cycles .IsLeftModuleHom.pres+ x y = Cycles.cycle-path (IsLeftModuleHom.pres+ (snd up) x y)
    snd boundary-to-cycles .IsLeftModuleHom.pres- x = Cycles.cycle-path (IsLeftModuleHom.pres- (snd up) x)
    snd boundary-to-cycles .IsLeftModuleHom.pres⋆ r x = Cycles.cycle-path (IsLeftModuleHom.pres⋆ (snd up) r x)

    boundary-complex : TwoTerm R
    boundary-complex .TwoTerm.C₁ = upper
    boundary-complex .TwoTerm.C₀ = Cycles.H₁-module
    boundary-complex .TwoTerm.differential = boundary-to-cycles

    module Quotient = NativeHomology boundary-complex

    H : Type ℓ
    H = Quotient.H₀

    H-module : LeftModule R ℓ
    H-module = Quotient.H₀-module

    cycle-class : Cycles.H₁ → H
    cycle-class = Quotient.class₀

  record WindowMap (W V : Window) : Type ℓ where
    private
      module W = Window W
      module V = Window V
    field
      upper-map : LeftModuleHom W.upper V.upper
      center-map : LeftModuleHom W.center V.center
      lower-map : LeftModuleHom W.lower V.lower
      lower-square : (x : fst W.center)
        → fst lower-map (fst W.down x) ≡ fst V.down (fst center-map x)
      upper-square : (x : fst W.upper)
        → fst center-map (fst W.up x) ≡ fst V.up (fst upper-map x)

  module InducedWindow {W V : Window} (f : WindowMap W V) where
    module HW = Homology W
    module HV = Homology V

    lower-chain : ChainMap HW.lower-complex HV.lower-complex
    lower-chain .ChainMap.map₁ = WindowMap.center-map f
    lower-chain .ChainMap.map₀ = WindowMap.lower-map f
    lower-chain .ChainMap.square = WindowMap.lower-square f

    cycle-map : LeftModuleHom HW.Cycles.H₁-module HV.Cycles.H₁-module
    cycle-map = Induced.H₁-map lower-chain

    boundary-chain : ChainMap HW.boundary-complex HV.boundary-complex
    boundary-chain .ChainMap.map₁ = WindowMap.upper-map f
    boundary-chain .ChainMap.map₀ = cycle-map
    boundary-chain .ChainMap.square x = HV.Cycles.cycle-path (WindowMap.upper-square f x)

    homology-map : LeftModuleHom HW.H-module HV.H-module
    homology-map = Induced.H₀-map boundary-chain

    on-class : (x : HW.Cycles.H₁)
      → fst homology-map (HW.cycle-class x) ≡ HV.cycle-class (fst cycle-map x)
    on-class x = refl

  -- Only the two adjacent homotopy components are supplied. No infinite
  -- chain homotopy, nor a choice of such a homotopy, is required.
  record WindowHomotopy {W V : Window} (f g : WindowMap W V) : Type ℓ where
    private
      module W = Window W
      module V = Window V
      module C = LeftModuleStr (snd V.center)
    field
      lower-homotopy : LeftModuleHom W.lower V.center
      upper-homotopy : LeftModuleHom W.center V.upper
      center-equation : (x : fst W.center) → fst (WindowMap.center-map f) x
        ≡ C._+_
          (C._+_ (fst V.up (fst upper-homotopy x)) (fst lower-homotopy (fst W.down x)))
          (fst (WindowMap.center-map g) x)

  window-homotopic : {W V : Window} {f g : WindowMap W V}
    → WindowHomotopy f g
    → InducedWindow.homology-map f ≡ InducedWindow.homology-map g
  window-homotopic {V = V} {f} {g} h = moduleHomPath
    (SQ.elimProp (λ _ → SQ.squash/ _ _) λ x →
      sym (SQ.eq/ _ _ (fst (WindowHomotopy.upper-homotopy h) (fst x) ,
        HV.Cycles.cycle-path (sym (at-cycle x)))))
    where
    module HV = Homology V
    module C = LeftModuleStr (snd (Window.center V))
    module FW = InducedWindow f
    module GW = InducedWindow g

    at-cycle : (x : FW.HW.Cycles.H₁)
      → fst (WindowMap.center-map f) (fst x)
        ≡ C._+_ (fst (Window.up V) (fst (WindowHomotopy.upper-homotopy h) (fst x)))
          (fst (WindowMap.center-map g) (fst x))
    at-cycle (x , p) = WindowHomotopy.center-equation h x
      ∙ cong (λ z → C._+_ (C._+_
        (fst (Window.up V) (fst (WindowHomotopy.upper-homotopy h) x))
        (fst (WindowHomotopy.lower-homotopy h) z))
        (fst (WindowMap.center-map g) x)) p
      ∙ cong (λ z → C._+_ (C._+_
        (fst (Window.up V) (fst (WindowHomotopy.upper-homotopy h) x)) z)
        (fst (WindowMap.center-map g) x))
        (IsLeftModuleHom.pres0 (snd (WindowHomotopy.lower-homotopy h)))
      ∙ cong (λ z → C._+_ z (fst (WindowMap.center-map g) x))
        (C.+IdR (fst (Window.up V) (fst (WindowHomotopy.upper-homotopy h) x)))
