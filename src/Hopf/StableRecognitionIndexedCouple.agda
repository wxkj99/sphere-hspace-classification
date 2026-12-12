{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedCouple where

-- A first-quadrant array of actual exact couples. The page offset s
-- means r=s+2 and h=r-1=s+1. Both coordinates remain natural numbers.
-- D(a,k) and E(a,k) retain the extra homotopy degree k+2, so every
-- actual group used in the geometric instance is abelian.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCouple
open import Hopf.StableRecognitionExactCoupleImage
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionDerivedWindow as Local

record IndexedCouple {ℓ : Level} (R : Ring ℓ) (s : ℕ) : Type (ℓ-suc ℓ) where
  field
    D E : (a k : ℕ) → LeftModule R ℓ
    i : (a k : ℕ) → LeftModuleHom (D (suc a) k) (D a k)
    j : (a k : ℕ) → LeftModuleHom (D a (suc k)) (E a k)
    k : (a b : ℕ) → LeftModuleHom (E a b) (D (suc (s + a)) b)
    i-j : (a b : ℕ) → ExactAt (i a (suc b)) (j a b)
    j-k : (a b : ℕ) → ExactAt (j a b) (k a b)
    k-i : (a b : ℕ) → ExactAt (k a b) (i (s + a) b)

module At {ℓ : Level} {R : Ring ℓ} {s : ℕ} (C : IndexedCouple R s) where
  open IndexedCouple C

  differential : (a b : ℕ) → LeftModuleHom (E a (suc b)) (E (suc (s + a)) b)
  differential a b = compLeftModuleHom (k a (suc b)) (j (suc (s + a)) b)

  diagram : (a b : ℕ) → Local.ExactDiagram R
  diagram a b .Local.ExactDiagram.U = E a (suc (suc b))
  diagram a b .Local.ExactDiagram.V = E (suc (s + a)) (suc b)
  diagram a b .Local.ExactDiagram.W = E (suc (s + suc (s + a))) b
  diagram a b .Local.ExactDiagram.DL = D (s + a) (suc (suc b))
  diagram a b .Local.ExactDiagram.D = D (suc (s + a)) (suc (suc b))
  diagram a b .Local.ExactDiagram.DR = D (suc (suc (s + a))) (suc (suc b))
  diagram a b .Local.ExactDiagram.DP = D (s + suc (s + a)) (suc b)
  diagram a b .Local.ExactDiagram.DN = D (suc (s + suc (s + a))) (suc b)
  diagram a b .Local.ExactDiagram.DF = D (suc (suc (s + suc (s + a)))) (suc b)
  diagram a b .Local.ExactDiagram.iL = i (s + a) (suc (suc b))
  diagram a b .Local.ExactDiagram.iR = i (suc (s + a)) (suc (suc b))
  diagram a b .Local.ExactDiagram.kL = k a (suc (suc b))
  diagram a b .Local.ExactDiagram.j = j (suc (s + a)) (suc b)
  diagram a b .Local.ExactDiagram.k = k (suc (s + a)) (suc b)
  diagram a b .Local.ExactDiagram.jN = j (suc (s + suc (s + a))) b
  diagram a b .Local.ExactDiagram.iN = i (suc (s + suc (s + a))) (suc b)
  diagram a b .Local.ExactDiagram.iP = i (s + suc (s + a)) (suc b)
  diagram a b .Local.ExactDiagram.iR-j = i-j (suc (s + a)) (suc b)
  diagram a b .Local.ExactDiagram.j-k = j-k (suc (s + a)) (suc b)
  diagram a b .Local.ExactDiagram.kL-iL = k-i a (suc (suc b))
  diagram a b .Local.ExactDiagram.iN-jN = i-j (suc (s + suc (s + a))) b
  diagram a b .Local.ExactDiagram.k-iP = k-i (suc (s + a)) (suc b)

  module Next (a b : ℕ) = Local.Derived (diagram a b)
  module Im (a b : ℕ) = Image (i a b)

  window : (a b : ℕ) → Window {R = R}
  window a b = Next.window a b

  D' E' : (a b : ℕ) → LeftModule R ℓ
  D' a b = Im.image-module (s + a) (suc b)
  E' a b = Next.E' a b

  -- A natural-number successor normalization, with actual inverse
  -- linear maps. Only this coordinate equivalence is used in i' and k'.
  step-coordinate : (a b : ℕ) → LinearIso (D' (suc a) b)
    (Im.image-module (suc (s + a)) (suc b))
  step-coordinate a b = path-iso
    (cong (λ t → Im.image-module t (suc b)) (+-suc s a))

  before : (a b : ℕ) → LeftModuleHom
    (Im.image-module (suc (s + a)) (suc b)) (D' a b)
  before a b = compLeftModuleHom (Im.inclusion (suc (s + a)) (suc b))
    (Im.factor (s + a) (suc b))

  i' : (a b : ℕ) → LeftModuleHom (D' (suc a) b) (D' a b)
  i' a b = compLeftModuleHom (LinearIso.forward (step-coordinate a b)) (before a b)

  j' : (a b : ℕ) → LeftModuleHom (D' a (suc b)) (E' a b)
  j' a b = Next.j' a b

  k' : (a b : ℕ) → LeftModuleHom (E' a b) (D' (suc (suc s + a)) b)
  k' a b = compLeftModuleHom (Next.k' a b)
    (LinearIso.backward (step-coordinate (suc (s + a)) b))

  derived : IndexedCouple R (suc s)
  derived .IndexedCouple.D = D'
  derived .IndexedCouple.E = E'
  derived .IndexedCouple.i = i'
  derived .IndexedCouple.j = j'
  derived .IndexedCouple.k = k'
  derived .IndexedCouple.i-j a b =
    Change.source (Next.before a b) (Next.j' a b) (Next.before-j a b)
      (step-coordinate a (suc b))
  derived .IndexedCouple.j-k a b =
    Change.target (Next.j' a b) (Next.k' a b) (Next.j-k-derived a b)
      (inverse (step-coordinate (suc (s + a)) b))
  derived .IndexedCouple.k-i a b =
    Change.middle (Next.k' a b) (Next.after a b) (Next.k-after a b)
      (inverse (step-coordinate (suc (s + a)) b))

derive : ∀ {ℓ} {R : Ring ℓ} {s} → IndexedCouple R s → IndexedCouple R (suc s)
derive = At.derived

iterate : ∀ {ℓ} {R : Ring ℓ} → (s : ℕ) → IndexedCouple R zero → IndexedCouple R s
iterate zero C = C
iterate (suc s) C = derive (iterate s C)

-- The actual next-page group is the actual three-term kernel/image
-- quotient. This equality is definitional, for every finite page.
next-page-module : ∀ {ℓ} {R : Ring ℓ} (s : ℕ) (C : IndexedCouple R zero) (a b : ℕ)
  → IndexedCouple.E (iterate (suc s) C) a b
    ≡ Homology.H-module (At.window (iterate s C) a b)
next-page-module s C a b = refl
