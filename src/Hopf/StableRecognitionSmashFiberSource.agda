{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionSmashFiberSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Unit using (Unit*; Unit*∙; tt*; isContrUnit*)
open import Cubical.Data.Sigma using (Σ-contractSnd; ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀∙→refl_; SmashAdjIso)
import Hopf.StableRecognitionWhiteheadLifting as Lifting
import Hopf.StableRecognitionPointedFiberSquare as Square

-- The adjunction includes both collapsed axes and their common face.
-- Contractibility here therefore supplies based maps, not merely maps
-- that vanish separately on the two axes.
contractible-target-maps : (A B : Pointed₀)
  → isContr (typ B) → isContr (A →∙ B)
contractible-target-maps A B c = isContrΣ (isContrΠ (λ _ → c))
  (λ f → isContr→isContrPath c (f (pt A)) (pt B))

smash-right-unit-contractible : (A : Pointed₀) → isContr (A ⋀ Unit*∙)
smash-right-unit-contractible A = pt T , λ z → cong (λ f → fst f z) maps-equal
  where
  T : Pointed₀
  T = A ⋀∙ Unit*∙

  maps-contractible : isContr (T →∙ T)
  maps-contractible = isOfHLevelRetractFromIso 0 SmashAdjIso
    (contractible-target-maps A (Unit*∙ →∙ T ∙)
      (Lifting.contractible-domain-maps Unit*∙ T isContrUnit*))

  maps-equal : ((λ _ → pt T) , refl) ≡ idfun∙ T
  maps-equal = isContr→isProp maps-contractible _ _

smash-left-unit-contractible : (A : Pointed₀) → isContr (Unit*∙ ⋀ A)
smash-left-unit-contractible A = pt T , λ z → cong (λ f → fst f z) maps-equal
  where
  T : Pointed₀
  T = Unit*∙ ⋀∙ A

  maps-contractible : isContr (T →∙ T)
  maps-contractible = isOfHLevelRetractFromIso 0 SmashAdjIso
    (Lifting.contractible-domain-maps Unit*∙ (A →∙ T ∙) isContrUnit*)

  maps-equal : ((λ _ → pt T) , refl) ≡ idfun∙ T
  maps-equal = isContr→isProp maps-contractible _ _

-- With three contractible corners, the actual iterated fiber projects
-- equivalently onto the remaining corner.  No replacement zero object
-- is imposed on the original square.
module ContractibleCorners {A B C D : Pointed₀}
  (S : Square.PointedSquare A B C D)
  (cB : isContr (typ B)) (cC : isContr (typ C)) (cD : isContr (typ D)) where
  open Square.PointedSquare S
  module T = Square.On S

  bottom-fiber-contractible : isContr (typ (fiber∙ bottom))
  bottom-fiber-contractible = isContrΣ cC
    (λ c → isContr→isContrPath cD (fst bottom c) (pt D))

  row-projection-equivalence : typ T.total-fiber ≃ typ (fiber∙ top)
  row-projection-equivalence = Σ-contractSnd
    (λ z → isContr→isContrPath bottom-fiber-contractible
      (fst T.row-map z) (pt (fiber∙ bottom)))

  top-projection-equivalence : typ (fiber∙ top) ≃ typ A
  top-projection-equivalence = Σ-contractSnd
    (λ a → isContr→isContrPath cB (fst top a) (pt B))

  equivalence : T.total-fiber ≃∙ A
  equivalence = compEquiv row-projection-equivalence top-projection-equivalence , refl

-- The actual fiber provides its own specified based null homotopy.
-- At the basepoint every face computes to refl; the final adjustment
-- records the unit path introduced by ordinary pointed composition.
module StrictFiber (A : Pointed₀) (X : Type) (f : typ A → X) where
  X∙ : Pointed₀
  X∙ = X , f (pt A)

  f∙ : A →∙ X∙
  f∙ = f , refl

  F : Pointed₀
  F = fiber∙ f∙

  inclusion : F →∙ A
  inclusion = fst , refl

  raw-composite constant : F →∙ X∙
  raw-composite = (λ x → f (fst x)) , refl
  constant = (λ _ → f (pt A)) , refl

  null-homotopy : raw-composite ≡ constant
  null-homotopy t = (λ x → snd x t) , refl

  null-composite : f∙ ∘∙ inclusion ≡ constant
  null-composite = ΣPathP (refl , sym (rUnit refl)) ∙ null-homotopy

-- The commutative square is the actual smash square, with its common
-- collapsed-axis face retained.  All arrows preserve their point by
-- computation, so its interchange is a literal HIT computation.
module StrictSquare (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  X∙ Y∙ : Pointed₀
  X∙ = X , f (pt A)
  Y∙ = Y , g (pt B)

  U V W T : Pointed₀
  U = A ⋀∙ B
  V = A ⋀∙ Y∙
  W = X∙ ⋀∙ B
  T = X∙ ⋀∙ Y∙

  av : U →∙ V
  av = idfun (typ A) ⋀∙→refl g

  bh : U →∙ W
  bh = f ⋀∙→refl idfun (typ B)

  α : V →∙ T
  α = f ⋀∙→refl idfun Y

  β : W →∙ T
  β = idfun X ⋀∙→refl g

  interchange : (z : typ U) → fst β (fst bh z) ≡ fst α (fst av z)
  interchange (inl _) = refl
  interchange (inr _) = refl
  interchange (push (inl _) _) = refl
  interchange (push (inr _) _) = refl
  interchange (push (push _ _) _) = refl

  square : Square.PointedSquare U V W T
  Square.PointedSquare.top square = av
  Square.PointedSquare.bottom square = β
  Square.PointedSquare.left square = bh
  Square.PointedSquare.right square = α
  Square.PointedSquare.commutes square = ΣPathP (funExt interchange , refl)

module UnitSquare (A B : Pointed₀) where
  module S = StrictSquare A B Unit* Unit* (λ _ → tt*) (λ _ → tt*)
  module C = ContractibleCorners S.square
    (smash-right-unit-contractible A)
    (smash-left-unit-contractible B)
    (smash-right-unit-contractible Unit*∙)

  abstract
    into-total-fiber : (A ⋀∙ B) →∙ Square.On.total-fiber S.square
    into-total-fiber = ≃∙map (invEquiv∙ C.equivalence)

    into-vertex : (z : A ⋀ B) → fst (fst (fst into-total-fiber z)) ≡ z
    into-vertex z = secEq (fst C.equivalence) z

    into-top : (z : A ⋀ B)
      → fst (fst into-total-fiber z) ≡ invEq C.top-projection-equivalence z
    into-top z = sym (retEq C.top-projection-equivalence (fst (fst into-total-fiber z)))
      ∙ cong (invEq C.top-projection-equivalence) (into-vertex z)

-- Null homotopies are applied to the entire square at once.  Their
-- common two-cell is then part of a path of squares, rather than an
-- extra unverified compatibility imposed on four independent paths.
module FiberSquarePath (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module F = StrictFiber A X f
  module G = StrictFiber B Y g
  module Before = StrictSquare F.F G.F X Y
    (λ x → f (fst x)) (λ y → g (fst y))
  module After = StrictSquare F.F G.F X Y
    (λ _ → f (pt A)) (λ _ → g (pt B))

  squares : Before.square ≡ After.square
  squares t = StrictSquare.square F.F G.F X Y
    (λ x → snd x t) (λ y → snd y t)

  abstract
    total-fibers : Square.On.total-fiber Before.square
      ≃∙ Square.On.total-fiber After.square
    total-fibers = Square.pointed-path-equivalence (cong Square.On.total-fiber squares)

    total-fibers-definition : total-fibers
      ≡ Square.pointed-path-equivalence (cong Square.On.total-fiber squares)
    total-fibers-definition = refl
