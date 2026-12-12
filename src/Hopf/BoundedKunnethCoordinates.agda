{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethCoordinates where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as G
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
open import Hopf.BoundedKunnethEvaluation using (K; MapK)
open import Hopf.BoundedKunnethConnectivity using (module Cover)
import Hopf.BoundedKunnethCover as CoverMap

private
  weaken : ∀ {u v} {X : Type} → u ≤ v → isConnected v X → isConnected u X
  weaken {u} {X = X} (d , p) c = isConnectedSubtr u d (subst (λ n → isConnected n X) (sym p) c)
  head-tail : ∀ n (P : Fin (suc n) → Type) → Iso ((i : Fin (suc n)) → P i) (P fz × ((i : Fin n) → P (fs i)))
  head-tail n P .Iso.fun f = f fz , λ i → f (fs i)
  head-tail n P .Iso.inv (x , f) fz = x
  head-tail n P .Iso.inv (x , f) (fs i) = f i
  head-tail n P .Iso.sec _ = refl
  head-tail n P .Iso.ret f = funExt λ { fz → refl ; (fs i) → refl }

finite-connected : ∀ k n (P : Fin n → Type) → (∀ i → isConnected k (P i)) → isConnected k ((i : Fin n) → P i)
finite-connected k zero P each = Tr.isContr→isContr∥ k ((λ ()) , λ f → funExt λ ())
finite-connected k (suc n) P each = isConnectedRetractFromIso k (head-tail n P)
  (isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso k)
    (isOfHLevel× 0 (each fz) (finite-connected k n (λ i → P (fs i)) (λ i → each (fs i)))))

sum : ∀ N n → (Fin n → EM ℤ/2 N) → EM ℤ/2 N
sum N zero f = 0ₖ N
sum N (suc n) f = G._+ₖ_ (f fz) (sum N n (λ i → f (fs i)))
sum-zero : ∀ N n → sum N n (λ i → 0ₖ N) ≡ 0ₖ N
sum-zero N zero = refl
sum-zero N (suc n) = cong (G._+ₖ_ (0ₖ N)) (sum-zero N n) ∙ G.lUnitₖ N (0ₖ N)

module Model (B : Pointed₀) (N a count : ℕ)
  (left right : Fin count → ℕ)
  (grade : ∀ i → left i +' right i ≡ N)
  (lower : ∀ i → a ≤ left i)
  (β : (i : Fin count) → B →∙ K (right i)) where

  Y = MapK B N
  module Z = Cover (suc a) Y
  Coordinates : Pointed₀
  Coordinates = ((i : Fin count) → EM ℤ/2 (left i)) , (λ i → 0ₖ (left i))

  connected : isConnected (suc a) (typ Coordinates)
  connected = finite-connected (suc a) count _ λ i → weaken (suc-≤-suc (lower i)) (isConnectedEM {G' = ℤ/2} (left i))

  private
    cast-zero : ∀ {m n} (p : m ≡ n) → subst (EM ℤ/2) p (0ₖ m) ≡ 0ₖ n
    cast-zero p = fromPathP λ i → 0ₖ (p i)

  term : (i : Fin count) → K (left i) →∙ Y
  term i .fst x .fst b = subst (EM ℤ/2) (grade i)
    (Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = left i} {m = right i} x (β i .fst b))
  term i .fst x .snd = cong (subst (EM ℤ/2) (grade i))
    (cong (Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = left i} {m = right i} x) (β i .snd)
      ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} (left i) (right i) x) ∙ cast-zero (grade i)
  term i .snd = →∙Homogeneous≡ (isHomogeneousEM N) (funExt λ b →
    cong (subst (EM ℤ/2) (grade i)) (Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} (left i) (right i) (β i .fst b)) ∙ cast-zero (grade i))

  sum-maps : ∀ n → (Fin n → typ Y) → typ Y
  sum-maps n f .fst b = sum N n (λ i → f i .fst b)
  sum-maps n f .snd = cong (sum N n) (funExt λ i → f i .snd) ∙ sum-zero N n

  sum-maps-zero : ∀ n → sum-maps n (λ i → pt Y) ≡ pt Y
  sum-maps-zero n = →∙Homogeneous≡ (isHomogeneousEM N) (funExt λ b → sum-zero N n)

  cup-model : Coordinates →∙ Y
  cup-model .fst x = sum-maps count (λ i → term i .fst (x i))
  cup-model .snd = cong (sum-maps count) (funExt λ i → term i .snd) ∙ sum-maps-zero count

  module LiftModel = CoverMap.Lift a Coordinates Y connected

  opaque
    comparison : Coordinates →∙ Z.space
    comparison = LiftModel.lift cup-model
  
    comparison-projects : Z.projection ∘∙ comparison ≡ cup-model
    comparison-projects = LiftModel.covers cup-model

  -- Finite Whitehead is applied to this specified map, not to an
  -- unspecified equivalence of the source and target types.
  Comparison : Type
  Comparison = isEquiv (comparison .fst)

  module Decompose (equivalent : Comparison) (A : Pointed₀)
    (connectedA : isConnected (suc a) (typ A)) where
    module LiftA = CoverMap.Lift a A Y connectedA
    private
      actual : Coordinates ≃∙ Z.space
      actual = (comparison .fst , equivalent) , comparison .snd
      mapping : Iso (A →∙ Coordinates) (A →∙ Z.space)
      mapping = pre∘∙equiv actual

    opaque
      tuple : (A →∙ Y) → A →∙ Coordinates
      tuple f = Iso.inv mapping (LiftA.lift f)

    coefficients : (A →∙ Y) → (i : Fin count) → A →∙ K (left i)
    coefficients f i .fst x = tuple f .fst x i
    coefficients f i .snd = cong (λ t → t i) (tuple f .snd)

    opaque
      unfolding tuple
      reconstruct : (f : A →∙ Y) → cup-model ∘∙ tuple f ≡ f
      reconstruct f = sym (cong (_∘∙ tuple f) comparison-projects)
        ∙ ∘∙-assoc Z.projection comparison (tuple f)
        ∙ cong (Z.projection ∘∙_) (Iso.sec mapping (LiftA.lift f)) ∙ LiftA.covers f

    opaque
      external-formula : (f : A →∙ Y) (x : typ A) (y : typ B)
        → f .fst x .fst y ≡ sum N count (λ i → subst (EM ℤ/2) (grade i)
          (Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = left i} {m = right i}
            (coefficients f i .fst x) (β i .fst y)))
      external-formula f x y = sym (cong (λ g → g .fst x .fst y) (reconstruct f))
