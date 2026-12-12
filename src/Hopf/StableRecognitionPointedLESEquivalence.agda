{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedLESEquivalence where

-- A specified equivalence square of pointed arrows induces a specified
-- equivalence of their actual homotopy long exact sequences.  The two
-- D maps are the actual pi maps of the supplied pointed equivalences.
-- Pointed equivalence induction retains all basepoint paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Group.Base using (π; πHom)
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionLongRelativeLES as Identity

record Coordinates {A B A' B' : Pointed₀}
  (f : A →∙ B) (g : A' →∙ B') (upper : A ≃∙ A') (lower-map : B ≃∙ B') : Type where
  private
    module S = LES.πLES f
    module T = LES.πLES g
  field
    fiber-coordinate : fiber∙ f ≃∙ fiber∙ g
    descend-square : (n : ℕ) (x : π (suc n) A)
      → fst (πHom n (≃∙map lower-map)) (fst (S.A→B n) x)
        ≡ fst (T.A→B n) (fst (πHom n (≃∙map upper)) x)
    include-square : (n : ℕ) (x : π (suc n) (fiber∙ f))
      → fst (πHom n (≃∙map upper)) (fst (S.fib→A n) x)
        ≡ fst (T.fib→A n) (fst (πHom n (≃∙map fiber-coordinate)) x)
    boundary-square : (n : ℕ) (x : π (suc (suc n)) B)
      → fst (πHom n (≃∙map fiber-coordinate)) (fst (S.B→fib n) x)
        ≡ fst (T.B→fib n) (fst (πHom (suc n) (≃∙map lower-map)) x)

private
  same : {A B : Pointed₀} (f : A →∙ B)
    → Coordinates f f (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)
  same {A} {B} f .Coordinates.fiber-coordinate = idEquiv _ , refl
  same {A} {B} f .Coordinates.descend-square n x =
    Identity.π-identity n B (fst (LES.πLES.A→B f n) x)
    ∙ sym (cong (fst (LES.πLES.A→B f n)) (Identity.π-identity n A x))
  same {A} f .Coordinates.include-square n x =
    Identity.π-identity n A (fst (LES.πLES.fib→A f n) x)
    ∙ sym (cong (fst (LES.πLES.fib→A f n)) (Identity.π-identity n (fiber∙ f) x))
  same {B = B} f .Coordinates.boundary-square n x =
    Identity.π-identity n (fiber∙ f) (fst (LES.πLES.B→fib f n) x)
    ∙ sym (cong (fst (LES.πLES.B→fib f n)) (Identity.π-identity (suc n) B x))

  arrow-path : {A B : Pointed₀} {f g : A →∙ B} → f ≡ g
    → Coordinates f g (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)
  arrow-path {A} {B} {f} = J
    (λ g _ → Coordinates f g (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)) (same f)

  identities : {A B : Pointed₀} (f g : A →∙ B)
    → g ∘∙ idfun∙ A ≡ idfun∙ B ∘∙ f
    → Coordinates f g (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)
  identities f g square = arrow-path (sym (∘∙-idʳ f) ∙ sym square ∙ ∘∙-idˡ g)

equivalence-square : {A B A' B' : Pointed₀}
  (upper : A ≃∙ A') (lower-map : B ≃∙ B') (f : A →∙ B) (g : A' →∙ B')
  → g ∘∙ ≃∙map upper ≡ ≃∙map lower-map ∘∙ f
  → Coordinates f g upper lower-map
equivalence-square {B = B} {A' = A'} {B' = B'} upper lower-map f g square = Equiv∙J
  (λ A upper → {B : Pointed₀} (lower-map : B ≃∙ B')
    (f : A →∙ B) (g : A' →∙ B')
    → g ∘∙ ≃∙map upper ≡ ≃∙map lower-map ∘∙ f
    → Coordinates f g upper lower-map)
  (Equiv∙J
    (λ B lower-map → (f : A' →∙ B) (g : A' →∙ B')
      → g ∘∙ idfun∙ A' ≡ ≃∙map lower-map ∘∙ f
      → Coordinates f g (idEquiv (typ A') , refl) lower-map)
    identities) upper {B = B} lower-map f g square
