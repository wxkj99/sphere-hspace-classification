{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLoopLESCoordinates where

-- The actual LES of Omega f is the degree-shifted actual LES of f.
-- Its fiber coordinate is the library's explicit Omega/fiber inverse.
-- The boundary square is proved through the full recursive boundary,
-- including the inverse-loop factor in every successor step.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso; GroupIso→GroupHom; compGroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; πIso)
import Cubical.Homotopy.Group.LES as LES
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionFiberNaturality as Natural

module At {A B : Pointed₀} (f : A →∙ B) where
  private
    module S = LES.πLES (Ω→ f)
    module T = LES.πLES f

  fiber-coordinate : fiber∙ (Ω→ f) ≃∙ Ω (fiber∙ f)
  fiber-coordinate = isoToEquiv (invIso (LES.ΩFibreIso f)) , LES.ΩFibreIso⁻∙ f

  fiber-map : fiber∙ (Ω→ f) →∙ Ω (fiber∙ f)
  fiber-map = ≃∙map fiber-coordinate

  projection : fiber∙ f →∙ A
  projection = fst , refl

  loop-projection : fiber∙ (Ω→ f) →∙ Ω A
  loop-projection = fst , refl

  projection-square : Ω→ projection ∘∙ fiber-map ≡ loop-projection
  projection-square = →∙Homogeneous≡ (isHomogeneousPath (typ A) refl)
    (funExt λ z → sym (rUnit (fst z)))

  lift : (n : ℕ) → (Ω^ n) (fiber∙ (Ω→ f)) →∙ (Ω^ (suc n)) (fiber∙ f)
  lift n = Reassociate.map n (fiber∙ f) ∘∙ Ω^→ n fiber-map

  lift-step : (n : ℕ) → lift (suc n) ≡ Ω→ (lift n)
  lift-step n = sym (Ω→∘∙ (Reassociate.map n (fiber∙ f)) (Ω^→ n fiber-map))

  first-boundary : Boundary.boundary f 1 ≡ Boundary.atomic f
  first-boundary = cong (λ h → (h ∘∙ fiber-map) ∘∙ Boundary.basic (Ω→ f))
      (Identity.loop-identity (fiber∙ f))
    ∙ cong (_∘∙ Boundary.basic (Ω→ f)) (∘∙-idʳ fiber-map)

  boundary-loop : (n : ℕ)
    → lift n ∘∙ Boundary.boundary (Ω→ f) n
      ≡ Boundary.boundary f (suc n) ∘∙ Reassociate.map (suc n) B
  boundary-loop zero =
    cong₂ _∘∙_ (∘∙-idʳ fiber-map) (∘∙-idʳ (Boundary.basic (Ω→ f)))
    ∙ sym (cong₂ _∘∙_ first-boundary (Identity.loop-identity (Ω B))
      ∙ ∘∙-idˡ (Boundary.atomic f))
  boundary-loop (suc n) =
    cong₂ _∘∙_ (lift-step n) (Boundary.boundary-step (Ω→ f) n)
    ∙ sym (∘∙-assoc (Ω→ (lift n)) (Ω→ (Boundary.boundary (Ω→ f) n))
      (Boundary.inverse-loop ((Ω^ (suc n)) (Ω B))))
    ∙ cong (_∘∙ Boundary.inverse-loop ((Ω^ (suc n)) (Ω B)))
      (sym (Ω→∘∙ (lift n) (Boundary.boundary (Ω→ f) n)))
    ∙ cong (λ h → Ω→ h ∘∙ Boundary.inverse-loop ((Ω^ (suc n)) (Ω B))) (boundary-loop n)
    ∙ cong (_∘∙ Boundary.inverse-loop ((Ω^ (suc n)) (Ω B)))
      (Ω→∘∙ (Boundary.boundary f (suc n)) (Reassociate.map (suc n) B))
    ∙ ∘∙-assoc (Ω→ (Boundary.boundary f (suc n))) (Ω→ (Reassociate.map (suc n) B))
      (Boundary.inverse-loop ((Ω^ (suc n)) (Ω B)))
    ∙ cong (Ω→ (Boundary.boundary f (suc n)) ∘∙_)
      (sym (Boundary.inverse-natural (Reassociate.map (suc n) B)))
    ∙ sym (∘∙-assoc (Ω→ (Boundary.boundary f (suc n)))
      (Boundary.inverse-loop ((Ω^ (suc (suc n))) B)) (Ω→ (Reassociate.map (suc n) B)))
    ∙ cong (_∘∙ Ω→ (Reassociate.map (suc n) B))
      (sym (Boundary.boundary-step f (suc n)))

  upper-coordinate : (n : ℕ) → GroupIso (πGr n (Ω A)) (πGr (suc n) A)
  upper-coordinate n = Reassociate.group-coordinate n A

  lower-coordinate : (n : ℕ) → GroupIso (πGr n (Ω B)) (πGr (suc n) B)
  lower-coordinate n = Reassociate.group-coordinate n B

  layer-coordinate : (n : ℕ)
    → GroupIso (πGr n (fiber∙ (Ω→ f))) (πGr (suc n) (fiber∙ f))
  layer-coordinate n = compGroupIso (GroupEquiv→GroupIso (πIso fiber-coordinate n))
    (Reassociate.group-coordinate n (fiber∙ f))

  descend-square : (n : ℕ) (x : π (suc n) (Ω A))
    → fst (GroupIso→GroupHom (lower-coordinate n)) (fst (S.A→B n) x)
      ≡ fst (T.A→B (suc n)) (fst (GroupIso→GroupHom (upper-coordinate n)) x)
  descend-square n = Reassociate.group-natural n f

  include-square : (n : ℕ) (x : π (suc n) (fiber∙ (Ω→ f)))
    → fst (GroupIso→GroupHom (upper-coordinate n)) (fst (S.fib→A n) x)
      ≡ fst (T.fib→A (suc n)) (fst (GroupIso→GroupHom (layer-coordinate n)) x)
  include-square n x =
    cong decode (funExt⁻ (cong ST.map (cong fst (LES.Ω^fibf→A≡ (suc n) (Ω→ f)))) x)
    ∙ cong (λ h → decode (fst (πHom n h) x)) (sym projection-square)
    ∙ cong decode (Natural.π-compose n (Ω→ projection) fiber-map x)
    ∙ Reassociate.group-natural n projection (fst (πHom n fiber-map) x)
    ∙ sym (funExt⁻ (cong ST.map (cong fst (LES.Ω^fibf→A≡ (suc (suc n)) f)))
      (fst (GroupIso→GroupHom (layer-coordinate n)) x))
    where
    decode = fst (GroupIso→GroupHom (upper-coordinate n))

  boundary-square : (n : ℕ) (x : π (suc (suc n)) (Ω B))
    → fst (GroupIso→GroupHom (layer-coordinate n)) (fst (S.B→fib n) x)
      ≡ fst (T.B→fib (suc n)) (fst (GroupIso→GroupHom (lower-coordinate (suc n))) x)
  boundary-square n = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (boundary-loop (suc n))) p))
