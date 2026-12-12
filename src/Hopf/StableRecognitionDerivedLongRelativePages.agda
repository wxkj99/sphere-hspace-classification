{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedLongRelativePages where

-- Actual long relative homotopy classes present the actual iterated
-- section-tower pages. All LES maps, transition maps, coordinate
-- squares, cycle conditions, and boundary kernels are constructed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (πHom)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCouple using (ExactAt)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (source-stage; target-stage; homotopy-index)
import Hopf.StableRecognitionDerivedTowerPages as Tower
import Hopf.StableRecognitionIndexedRootCycleQuotient as FlatAPI
import Hopf.StableRecognitionIndexedRootCycleCoordinates as RootCoordinates
import Hopf.StableRecognitionIndexedRootInitialCoordinates as InitialAPI
import Hopf.StableRecognitionIndexedRootPathCoherence as Coherence
import Hopf.StableRecognitionDerivedRootCoverMaps as CoverRoot
import Hopf.StableRecognitionWhiteheadCoverMaps as Covers
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionLongRestrictionCoordinates as RestrictionCoordinates
import Hopf.StableRecognitionLongRelativeCycles as LongAPI
import Hopf.StableRecognitionImagePullbackCoordinates as PullbackCoordinates
import Hopf.StableRecognitionIntegralModules as Integral

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module P = Tower.Sections B F M
  module Flat = FlatAPI.Pages P.initial
  module Root = RootCoordinates.Coordinates P.initial
  module Initial = InitialAPI.Coordinates P.initial
  module Coherent = Coherence.Coherence P.initial
  module Canonical = CoverRoot.Sections B F M
  module Cover = Covers.Sections B F M
  module Move = Root.Move

  module CoverNaturality (k : ℕ) where
    Index : Type
    Index = Σ[ p ∈ (ℕ × ℕ) ] (fst p ≤ snd p)

    Source Target : Index → LeftModule Integral.ℤRing ℓ-zero
    Source p = P.D zero (snd (fst p)) k
    Target p = P.D zero (fst (fst p)) k

    map : (p : Index) → LeftModuleHom (Source p) (Target p)
    map ((a , b) , ab) = Integral.linear (πHom (suc k) (Cover.map a b ab))

    module Natural = Reindex Source Target map

    square : {a b a' b' : ℕ} (pa : a ≡ a') (pb : b ≡ b')
      (ab : a ≤ b) (ab' : a' ≤ b') (x : fst (P.D zero b k))
      → Move.move (cong (λ t → P.D zero t k) pa) (fst (map ((a , b) , ab)) x)
        ≡ fst (map ((a' , b') , ab')) (Move.move (cong (λ t → P.D zero t k) pb) x)
    square pa pb ab ab' x = sym (Natural.forward-natural
      (Σ≡Prop (λ _ → isProp≤) (λ i → pa i , pb i)) x)

  module At (s a k : ℕ) where
    A : ℕ
    A = source-stage s a

    h : ℕ
    h = homotopy-index s k

    module Page = Flat.At s a k
    module Long = Restriction.Sections B F M A s h
    module LongCoordinates = RestrictionCoordinates.Sections B F M A s h
    module Diagram = LongAPI.LongDiagram Long.diagram
    module Naturality = CoverNaturality h

    source-coordinate : LinearIso (Root.Root.Source s (suc (s + a)) k) Diagram.A
    source-coordinate = path-iso
      (cong (λ t → P.D zero t h) (InitialAPI.cycle-source-stage s a))

    target-coordinate : LinearIso (Root.Raw.Target s a k) Diagram.B
    target-coordinate = path-iso (Initial.target s a k)

    middle-coordinate : LinearIso (Root.Raw.Middle s a k) Diagram.E
    middle-coordinate = path-iso (Initial.middle s a k)

    transition-square : (x : fst (Root.Root.Source s (suc (s + a)) k))
      → fst Diagram.transition (fst (LinearIso.forward source-coordinate) x)
        ≡ fst (LinearIso.forward target-coordinate) (fst (Root.cycle-transition s a k) x)
    transition-square x = sym
      (Move.composite (Root.target-coordinate s a k) (Initial.target s a k)
          (fst (Root.Root.transition s (suc (s + a)) k) x)
        ∙ cong (λ p → Move.move p (fst (Root.Root.transition s (suc (s + a)) k) x))
            (Coherent.target-composite s a k)
        ∙ cong (Move.move (cong (λ t → P.D zero t h) (Coherence.target-path s a)))
            (Canonical.canonical-transition-value s (suc (s + a)) k x)
        ∙ Naturality.square (Coherence.target-path s a) (InitialAPI.cycle-source-stage s a)
            (CoverRoot.stage-bound s (suc (s + a)))
            (suc-≤-suc (≤SumRight {n = A} {k = s})) x
        ∙ sym (LongCoordinates.transition-value (fst (LinearIso.forward source-coordinate) x)))

    k-square : (x : fst (Root.Raw.Middle s a k))
      → fst Diagram.short-k (fst (LinearIso.forward middle-coordinate) x)
        ≡ fst (LinearIso.forward target-coordinate) (fst (Root.Raw.root-k s a k) x)
    k-square x = sym (Initial.k-square s a k x)

    module Cycles = PullbackCoordinates.Change
      (Root.cycle-transition s a k) (Root.Raw.root-k s a k)
      Diagram.transition Diagram.short-k
      source-coordinate target-coordinate middle-coordinate transition-square k-square

    cycle-coordinates : LinearIso Page.Z.module-of Long.Actual.Z.module-of
    cycle-coordinates = Cycles.coordinate

    representative : LeftModuleHom Diagram.L Page.Z.module-of
    representative = compLeftModuleHom Long.to-cycles (LinearIso.backward cycle-coordinates)

    to-page : LeftModuleHom Diagram.L (P.E s a k)
    to-page = compLeftModuleHom representative Page.page

    onto : isSurjection (fst to-page)
    onto y = PT.rec PT.isPropPropTrunc from-cycle (Page.onto y)
      where
      from-cycle : fiber (fst Page.page) y → PT.∥ fiber (fst to-page) y ∥₁
      from-cycle (x , px) = PT.map
        (λ { (v , pv) → v , cong (fst Page.page)
          (cong (fst (LinearIso.backward cycle-coordinates)) pv
            ∙ LinearIso.retract cycle-coordinates x) ∙ px })
        (Long.onto (fst (LinearIso.forward cycle-coordinates) x))

    original-class : (x : fst Diagram.L)
      → fst (LinearIso.forward middle-coordinate) (fst (fst representative x))
        ≡ fst Diagram.restrict x
    original-class x = LinearIso.section middle-coordinate (fst Diagram.restrict x)

    kernel : (x : fst Diagram.L)
      → (fst to-page x ≡ LeftModuleStr.0m (snd (P.E s a k)))
        ≃ PT.∥ fiber (fst Page.boundary) (fst representative x) ∥₁
    kernel x = propBiimpl→Equiv
      (LeftModuleStr.is-set (snd (P.E s a k)) _ _) PT.isPropPropTrunc
      (ExactAt.preimage Page.exact (fst representative x))
      (PT.rec (LeftModuleStr.is-set (snd (P.E s a k)) _ _)
        (λ { (b , pb) → sym (cong (fst Page.page) pb) ∙ ExactAt.zero Page.exact b }))
