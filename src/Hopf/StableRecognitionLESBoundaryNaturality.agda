{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionLESBoundaryNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
  using (lUnit; rUnit; lCancel; rCancel; assoc)
open import Cubical.Foundations.Path using (sym≡flipSquare)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace
  using (Ω; Ω^_; Ω→; Ω^→; Ω→pres∙; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πHom)
import Cubical.Homotopy.Group.LES as LES
import Cubical.HITs.SetTruncation as ST
import Cubical.Functions.Morphism as Morphism
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionWhiteheadTower as Tower

inverse-loop : (X : Pointed₀) → Ω X →∙ Ω X
inverse-loop X = sym , refl

inverse-natural : {X Y : Pointed₀} (f : X →∙ Y)
  → inverse-loop Y ∘∙ Ω→ f ≡ Ω→ f ∘∙ inverse-loop X
inverse-natural {Y = Y} f = →∙Homogeneous≡ (isHomogeneousPath (typ Y) refl)
  (funExt λ p → sym (Morphism.morphLemmas.distrMinus _∙_ _∙_
    (fst (Ω→ f)) (Ω→pres∙ f) refl refl sym sym
    (λ q → sym (lUnit q)) (λ q → sym (rUnit q)) lCancel rCancel assoc
    (snd (Ω→ f)) p))

basic : {X Y : Pointed₀} (f : X →∙ Y) → Ω Y →∙ fiber∙ f
basic f = LES.ΩLES.ΩB→fibΩ^f f zero

module Strict (A B : Type) (a₀ : A) (f : A → B) where
  arrow : (A , a₀) →∙ (B , f a₀)
  arrow = f , refl

  simple : Ω (B , f a₀) →∙ fiber∙ arrow
  simple = (λ p → a₀ , p) , refl

  -- The unit homotopy includes the basepoint face.  At refl, the
  -- library's lUnit and rUnit fillers coincide definitionally.
  basic-normalization : basic arrow ≡ simple
  fst (basic-normalization i) p = a₀ , lUnit p (~ i)
  snd (basic-normalization i) j = a₀ , lUnit refl (~ i ∧ ~ j)

  direct-loop : Ω (Ω (B , f a₀)) →∙ Ω (fiber∙ arrow)
  direct-loop = cong (fst simple) , refl

  loop-basic-normalization : Ω→ (basic arrow) ≡ direct-loop
  loop-basic-normalization = cong Ω→ basic-normalization
    ∙ →∙Homogeneous≡ (isHomogeneousPath (typ (fiber∙ arrow)) refl)
      (funExt λ p → sym (rUnit (cong (fst simple) p)))

atomic : {X Y : Pointed₀} (f : X →∙ Y)
  → Ω (Ω Y) →∙ Ω (fiber∙ f)
atomic f = (Iso.inv (LES.ΩFibreIso f) , LES.ΩFibreIso⁻∙ f)
  ∘∙ basic (Ω→ f)

-- The inverse loop/fiber comparison transposes the two interval
-- coordinates.  The resulting inverse is retained; it is not erased
-- by prematurely treating all homotopy groups as F₂-vector spaces.
atomic-step : {X Y : Pointed₀} (f : X →∙ Y)
  → atomic f ≡ Ω→ (basic f) ∘∙ inverse-loop (Ω Y)
atomic-step {X = X} {Y = Y} = →∙J
  (λ y f → atomic f ≡ Ω→ (basic f) ∘∙ inverse-loop (Ω (typ Y , y)))
  (λ f → →∙Homogeneous≡ (isHomogeneousPath _ refl)
    (funExt λ p →
      (λ r i → pt X , LES.←∙∙lCancel-refl-refl p r i)
      ∙ cong (fst (Strict.direct-loop (typ X) (typ Y) (pt X) f))
          (sym (sym≡flipSquare p))
      ∙ sym (funExt⁻ (cong fst
        (Strict.loop-basic-normalization (typ X) (typ Y) (pt X) f)) (sym p))))

boundary : {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ)
  → (Ω^ (suc n)) Y →∙ (Ω^ n) (fiber∙ f)
boundary f n = LES.ΩLES.ΩB→Ω^fibf f n

boundary-step : {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ)
  → boundary f (suc n)
    ≡ Ω→ (boundary f n) ∘∙ inverse-loop ((Ω^ (suc n)) Y)
boundary-step {Y = Y} f n =
    ∘∙-assoc (Ω→ fiber-lift) inverse-fiber (basic (Ω→ (Ω^→ n f)))
  ∙ cong (Ω→ fiber-lift ∘∙_) (atomic-step (Ω^→ n f))
  ∙ sym (∘∙-assoc (Ω→ fiber-lift) (Ω→ (basic (Ω^→ n f)))
      (inverse-loop ((Ω^ (suc n)) Y)))
  ∙ cong (_∘∙ inverse-loop ((Ω^ (suc n)) Y))
      (sym (Ω→∘∙ fiber-lift (basic (Ω^→ n f))))
  where
  fiber-lift = ≃∙map (LES.Ω^Fibre≃∙⁻ n f)
  inverse-fiber = Iso.inv (LES.ΩFibreIso (Ω^→ n f)) , LES.ΩFibreIso⁻∙ (Ω^→ n f)

-- The specified normal-form square is already instantiated for the
-- actual tower maps in StableRecognitionFiberNaturality.
module Square (A B A' B' : Type) (a₀ : A)
  (f : A → B) (g : A' → B') (u : A → A') (v : B → B')
  (comm : (a : A) → g (u a) ≡ v (f a)) where
  module N = Fiber.Square A B A' B' a₀ f g u v comm

  boundary-zero : N.pointed-map ∘∙ boundary N.source zero
    ≡ boundary N.target zero ∘∙ Ω→ N.lower-map
  boundary-zero = cong (N.pointed-map ∘∙_)
    (∘∙-idʳ (basic N.source) ∙ Strict.basic-normalization A B a₀ f)
    ∙ N.connect-square
    ∙ cong (_∘∙ Ω→ N.lower-map) (sym (∘∙-idʳ (basic N.target)))

  boundary-square : (n : ℕ)
    → Ω^→ n N.pointed-map ∘∙ boundary N.source n
      ≡ boundary N.target n ∘∙ Ω^→ (suc n) N.lower-map
  boundary-square zero = boundary-zero
  boundary-square (suc n) =
      cong (Ω^→ (suc n) N.pointed-map ∘∙_) (boundary-step N.source n)
    ∙ sym (∘∙-assoc (Ω^→ (suc n) N.pointed-map) (Ω→ (boundary N.source n))
        (inverse-loop ((Ω^ (suc n)) N.source-lower)))
    ∙ cong (_∘∙ inverse-loop ((Ω^ (suc n)) N.source-lower))
        (sym (Ω→∘∙ (Ω^→ n N.pointed-map) (boundary N.source n)))
    ∙ cong (λ h → Ω→ h ∘∙ inverse-loop ((Ω^ (suc n)) N.source-lower))
        (boundary-square n)
    ∙ cong (_∘∙ inverse-loop ((Ω^ (suc n)) N.source-lower))
        (Ω→∘∙ (boundary N.target n) (Ω^→ (suc n) N.lower-map))
    ∙ ∘∙-assoc (Ω→ (boundary N.target n)) (Ω^→ (suc (suc n)) N.lower-map)
        (inverse-loop ((Ω^ (suc n)) N.source-lower))
    ∙ cong (Ω→ (boundary N.target n) ∘∙_)
        (sym (inverse-natural (Ω^→ (suc n) N.lower-map)))
    ∙ sym (∘∙-assoc (Ω→ (boundary N.target n))
        (inverse-loop ((Ω^ (suc n)) N.target-lower))
        (Ω^→ (suc (suc n)) N.lower-map))
    ∙ cong (_∘∙ Ω^→ (suc (suc n)) N.lower-map)
        (sym (boundary-step N.target n))

  abstract
    homotopy-boundary-square : (n : ℕ) (x : π (suc (suc n)) N.source-lower)
      → fst (πHom n N.pointed-map) (fst (N.S.B→fib n) x)
        ≡ fst (N.T.B→fib n) (fst (πHom (suc n) N.lower-map) x)
    homotopy-boundary-square n = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (boundary-square (suc n))) p))

module Precompose (A B : Type) (h : B → A) (M a : ℕ) where
  module P = Tower.Precompose A B h M
  module Natural = Square (P.S.Space (suc a)) (P.S.Space a)
    (P.T.Space (suc a)) (P.T.Space a) (P.S.point (suc a))
    (P.S.transition a) (P.T.transition a)
    (P.map (suc a)) (P.map a) (P.transition-natural a)
  open Natural public

module FamilyMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (M a : ℕ) where
  module P = Tower.FamilyMap B B' F F' base on-fiber M
  module Natural = Square (P.S.Stage (suc a)) (P.S.Stage a)
    (P.T.Stage (suc a)) (P.T.Stage a) (P.S.point (suc a))
    (P.S.transition a) (P.T.transition a)
    (P.pull (suc a)) (P.pull a) (P.transition-natural a)
  open Natural public
