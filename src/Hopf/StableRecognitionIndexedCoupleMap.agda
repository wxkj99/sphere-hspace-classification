{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedCoupleMap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionIndexedCouple
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionExactCoupleImageMap as ImageMap
import Hopf.StableRecognitionDerivedWindowMap as LocalMap

record IndexedMap {ℓ : Level} {R : Ring ℓ} {s : ℕ}
  (C T : IndexedCouple R s) : Type ℓ where
  private
    module C = IndexedCouple C
    module T = IndexedCouple T
  field
    D-map : (a b : ℕ) → LeftModuleHom (C.D a b) (T.D a b)
    E-map : (a b : ℕ) → LeftModuleHom (C.E a b) (T.E a b)
    i-square : (a b : ℕ) (x : fst (C.D (suc a) b))
      → fst (D-map a b) (fst (C.i a b) x) ≡ fst (T.i a b) (fst (D-map (suc a) b) x)
    j-square : (a b : ℕ) (x : fst (C.D a (suc b)))
      → fst (E-map a b) (fst (C.j a b) x) ≡ fst (T.j a b) (fst (D-map a (suc b)) x)
    k-square : (a b : ℕ) (x : fst (C.E a b))
      → fst (D-map (suc (s + a)) b) (fst (C.k a b) x)
        ≡ fst (T.k a b) (fst (E-map a b) x)

module OnMap {ℓ : Level} {R : Ring ℓ} {s : ℕ} {C T : IndexedCouple R s}
  (f : IndexedMap C T) where
  private
    module C = IndexedCouple C
    module T = IndexedCouple T
    module f = IndexedMap f
  module C' = At C
  module T' = At T

  module Images (a b : ℕ) = ImageMap.OnSquare (C.i a b) (T.i a b)
    (f.D-map (suc a) b) (f.D-map a b) (f.i-square a b)

  diagram-map : (a b : ℕ) → LocalMap.DiagramMap (C'.diagram a b) (T'.diagram a b)
  diagram-map a b .LocalMap.DiagramMap.U-map = f.E-map a (suc (suc b))
  diagram-map a b .LocalMap.DiagramMap.V-map = f.E-map (suc (s + a)) (suc b)
  diagram-map a b .LocalMap.DiagramMap.W-map = f.E-map (suc (s + suc (s + a))) b
  diagram-map a b .LocalMap.DiagramMap.DL-map = f.D-map (s + a) (suc (suc b))
  diagram-map a b .LocalMap.DiagramMap.D-map = f.D-map (suc (s + a)) (suc (suc b))
  diagram-map a b .LocalMap.DiagramMap.DN-map = f.D-map (suc (s + suc (s + a))) (suc b)
  diagram-map a b .LocalMap.DiagramMap.DF-map = f.D-map (suc (suc (s + suc (s + a)))) (suc b)
  diagram-map a b .LocalMap.DiagramMap.iL-square = f.i-square (s + a) (suc (suc b))
  diagram-map a b .LocalMap.DiagramMap.iN-square = f.i-square (suc (s + suc (s + a))) (suc b)
  diagram-map a b .LocalMap.DiagramMap.j-square = f.j-square (suc (s + a)) (suc b)
  diagram-map a b .LocalMap.DiagramMap.kL-square = f.k-square a (suc (suc b))
  diagram-map a b .LocalMap.DiagramMap.k-square = f.k-square (suc (s + a)) (suc b)
  diagram-map a b .LocalMap.DiagramMap.jN-square = f.j-square (suc (s + suc (s + a))) b

  module Next (a b : ℕ) = LocalMap.OnMap (diagram-map a b)

  D'-map : (a b : ℕ) → LeftModuleHom (C'.D' a b) (T'.D' a b)
  D'-map a b = Images.map (s + a) (suc b)

  E'-map : (a b : ℕ) → LeftModuleHom (C'.E' a b) (T'.E' a b)
  E'-map a b = Next.E'-map a b

  before-square : (a b : ℕ) (x : C'.Im.Image (suc (s + a)) (suc b))
    → fst (D'-map a b) (fst (C'.before a b) x)
      ≡ fst (T'.before a b) (fst (Images.map (suc (s + a)) (suc b)) x)
  before-square a b x = T'.Im.path (s + a) (suc b) (f.i-square (s + a) (suc b) (fst x))

  module Shift (b : ℕ) = Reindex
    (λ a → C'.Im.image-module a (suc b))
    (λ a → T'.Im.image-module a (suc b))
    (λ a → Images.map a (suc b))

  derived-map : IndexedMap C'.derived T'.derived
  derived-map .IndexedMap.D-map = D'-map
  derived-map .IndexedMap.E-map = E'-map
  derived-map .IndexedMap.i-square a b x =
    before-square a b (fst (LinearIso.forward (C'.step-coordinate a b)) x)
    ∙ cong (fst (T'.before a b)) (Shift.forward-natural b (+-suc s a) x)
  derived-map .IndexedMap.j-square = Next.j-square
  derived-map .IndexedMap.k-square a b x =
    Shift.backward-natural b (+-suc s (suc (s + a))) (fst (C'.Next.k' a b) x)
    ∙ cong (fst (LinearIso.backward (T'.step-coordinate (suc (s + a)) b)))
        (Next.k-square a b x)

derive-map : ∀ {ℓ} {R : Ring ℓ} {s} {C T : IndexedCouple R s}
  → IndexedMap C T → IndexedMap (derive C) (derive T)
derive-map = OnMap.derived-map

iterate-map : ∀ {ℓ} {R : Ring ℓ} {C T : IndexedCouple R zero} (s : ℕ)
  → IndexedMap C T → IndexedMap (iterate s C) (iterate s T)
iterate-map zero f = f
iterate-map (suc s) f = derive-map (iterate-map s f)
