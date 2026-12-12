{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedLESFiberValue where

-- Normalize the fiber map of the EXISTING Equiv∙J-defined LES square.
-- The full fiber value, including its path coordinate, is retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (suc)
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionPointedLESEquivalence as Original
import Hopf.StableRecognitionPointedEquivalenceInduction as Induction
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedRowBasicNaturality as Row

private
  -- These are definitionally the private base cases of Original.  They
  -- expose its computation rule, without replacing its selected maps.
  same : {A B : Pointed₀} (f : A →∙ B)
    → Original.Coordinates f f (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)
  same {A} {B} f .Original.Coordinates.fiber-coordinate = idEquiv _ , refl
  same {A} {B} f .Original.Coordinates.descend-square n x =
    Identity.π-identity n B (fst (LES.πLES.A→B f n) x)
    ∙ sym (cong (fst (LES.πLES.A→B f n)) (Identity.π-identity n A x))
  same {A} f .Original.Coordinates.include-square n x =
    Identity.π-identity n A (fst (LES.πLES.fib→A f n) x)
    ∙ sym (cong (fst (LES.πLES.fib→A f n)) (Identity.π-identity n (fiber∙ f) x))
  same {B = B} f .Original.Coordinates.boundary-square n x =
    Identity.π-identity n (fiber∙ f) (fst (LES.πLES.B→fib f n) x)
    ∙ sym (cong (fst (LES.πLES.B→fib f n)) (Identity.π-identity (suc n) B x))

  arrow-path : {A B : Pointed₀} {f g : A →∙ B} → f ≡ g
    → Original.Coordinates f g (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)
  arrow-path {A} {B} {f} = J
    (λ g _ → Original.Coordinates f g
      (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)) (same f)

  identities : {A B : Pointed₀} (f g : A →∙ B)
    → g ∘∙ idfun∙ A ≡ idfun∙ B ∘∙ f
    → Original.Coordinates f g (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)
  identities f g square = arrow-path (sym (∘∙-idʳ f) ∙ sym square ∙ ∘∙-idˡ g)

  identity-computation : {A B : Pointed₀} (f g : A →∙ B)
    (square : g ∘∙ idfun∙ A ≡ idfun∙ B ∘∙ f)
    → Original.equivalence-square (idEquiv (typ A) , refl)
        (idEquiv (typ B) , refl) f g square ≡ identities f g square
  identity-computation {A} {B} f g square =
    cong (λ h → h {B' = B} (idEquiv (typ B) , refl) f g square)
      (Induction.pointed-refl
        (λ A' upper → {B' : Pointed₀} (lower-map : B' ≃∙ B)
          (f' : A' →∙ B') (g' : A →∙ B)
          → g' ∘∙ ≃∙map upper ≡ ≃∙map lower-map ∘∙ f'
          → Original.Coordinates f' g' upper lower-map)
        (Equiv∙J
          (λ B' lower-map → (f' : A →∙ B') (g' : A →∙ B)
            → g' ∘∙ idfun∙ A ≡ ≃∙map lower-map ∘∙ f'
            → Original.Coordinates f' g' (idEquiv (typ A) , refl) lower-map)
          identities))
    ∙ cong (λ h → h f g square)
      (Induction.pointed-refl
        (λ B' lower-map → (f' : A →∙ B') (g' : A →∙ B)
          → g' ∘∙ idfun∙ A ≡ ≃∙map lower-map ∘∙ f'
          → Original.Coordinates f' g' (idEquiv (typ A) , refl) lower-map)
        identities)

  arrow-value : {A B : Pointed₀} (f : A →∙ B) {g : A →∙ B}
    (p : f ≡ g) (z : typ (fiber∙ f))
    → fst (≃∙map (Original.Coordinates.fiber-coordinate (arrow-path p))) z
      ≡ (fst z , sym (λ i → fst (p i) (fst z)) ∙ snd z)
  arrow-value {A} {B} f = J
    (λ g p → (z : typ (fiber∙ f))
      → fst (≃∙map (Original.Coordinates.fiber-coordinate (arrow-path p))) z
        ≡ (fst z , sym (λ i → fst (p i) (fst z)) ∙ snd z))
    (λ z → cong (λ c → fst (≃∙map (Original.Coordinates.fiber-coordinate c)) z)
        (JRefl (λ g _ → Original.Coordinates f g
          (idEquiv (typ A) , refl) (idEquiv (typ B) , refl)) (same f))
      ∙ ΣPathP (refl , lUnit (snd z)))

  path-value : {A B : Pointed₀} (f g : A →∙ B)
    (square : g ∘∙ idfun∙ A ≡ idfun∙ B ∘∙ f) (a : typ A)
    → (λ i → fst ((sym (∘∙-idʳ f) ∙ sym square ∙ ∘∙-idˡ g) i) a)
      ≡ sym (λ i → fst (square i) a)
  path-value f g square a =
    cong-∙ (λ h → fst h a) (sym (∘∙-idʳ f)) (sym square ∙ ∘∙-idˡ g)
    ∙ cong (refl ∙_) (cong-∙ (λ h → fst h a) (sym square) (∘∙-idˡ g))
    ∙ sym (lUnit _)
    ∙ sym (rUnit _)

  identity-value : {A B : Pointed₀} (f g : A →∙ B)
    (square : g ∘∙ idfun∙ A ≡ idfun∙ B ∘∙ f) (z : typ (fiber∙ f))
    → fst (≃∙map (Original.Coordinates.fiber-coordinate
        (Original.equivalence-square (idEquiv (typ A) , refl)
          (idEquiv (typ B) , refl) f g square))) z
      ≡ (fst z , (λ i → fst (square i) (fst z)) ∙ (snd z ∙ refl))
  identity-value f g square z =
    cong (λ c → fst (≃∙map (Original.Coordinates.fiber-coordinate c)) z)
      (identity-computation f g square)
    ∙ arrow-value f (sym (∘∙-idʳ f) ∙ sym square ∙ ∘∙-idˡ g) z
    ∙ ΣPathP (refl , cong₂ _∙_ (cong sym (path-value f g square (fst z))) (rUnit (snd z)))

Value : {A B A' B' : Pointed₀}
  (upper : A ≃∙ A') (lower-map : B ≃∙ B') (f : A →∙ B) (g : A' →∙ B')
  (square : g ∘∙ ≃∙map upper ≡ ≃∙map lower-map ∘∙ f) → Type
Value upper lower-map f g square = (z : typ (fiber∙ f))
  → fst (≃∙map (Original.Coordinates.fiber-coordinate
      (Original.equivalence-square upper lower-map f g square))) z
    ≡ fst (Square.On.row-map
      (Row.square f g (≃∙map upper) (≃∙map lower-map) square)) z

value : {A B A' B' : Pointed₀}
  (upper : A ≃∙ A') (lower-map : B ≃∙ B') (f : A →∙ B) (g : A' →∙ B')
  (square : g ∘∙ ≃∙map upper ≡ ≃∙map lower-map ∘∙ f)
  → Value upper lower-map f g square
value {B = B} {A' = A'} {B' = B'} upper lower-map f g square = Equiv∙J
  (λ A upper → {B : Pointed₀} (lower-map : B ≃∙ B')
    (f : A →∙ B) (g : A' →∙ B')
    (square : g ∘∙ ≃∙map upper ≡ ≃∙map lower-map ∘∙ f)
    → Value upper lower-map f g square)
  (Equiv∙J
    (λ B lower-map → (f : A' →∙ B) (g : A' →∙ B')
      (square : g ∘∙ idfun∙ A' ≡ ≃∙map lower-map ∘∙ f)
      → Value (idEquiv (typ A') , refl) lower-map f g square)
    identity-value) upper {B = B} lower-map f g square

module Post {A B A' B' Z : Pointed₀}
  (upper : A ≃∙ A') (lower-map : B ≃∙ B') (f : A →∙ B) (g : A' →∙ B')
  (square : g ∘∙ ≃∙map upper ≡ ≃∙map lower-map ∘∙ f)
  (out : fiber∙ g →∙ Z) (homogeneous : isHomogeneous Z) where

  comparison : out ∘∙ ≃∙map (Original.Coordinates.fiber-coordinate
      (Original.equivalence-square upper lower-map f g square))
    ≡ out ∘∙ Square.On.row-map
      (Row.square f g (≃∙map upper) (≃∙map lower-map) square)
  comparison = →∙Homogeneous≡ homogeneous
    (funExt λ z → cong (fst out) (value upper lower-map f g square z))
