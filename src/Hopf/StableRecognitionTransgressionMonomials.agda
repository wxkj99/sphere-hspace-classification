{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionTransgressionMonomials where

-- Extend the actual J-word bijection to polynomial monomials and finite
-- F2 sums.  The order on the source indices is pulled back from the
-- specified order on Gen (suc n); no new choice of a cohomology basis is
-- made.  All degree transports and actual cup-product values are kept.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-refl; ≤-trans; ≤SumLeft; ≤SumRight; isProp≤)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH)
open import LW.AdemRows using (doubleH)
import Hopf.StableRecognitionIndices as Indices
open import Hopf.StableRecognition using (K; generator; monClass; classOf; χ)
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under; relabel; relabelIso)
import Hopf.StableRecognitionTransgression as Words
import Hopf.StableRecognitionTransgressionGenerators as Generators
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionCohomologyTotal as Total

module Successor (n : ℕ) (positive : 0 < n) where
  private
    module W = Words.Successor n positive
    module G = Generators.Successor n positive
    module P = Powers.Successor n positive
    module T = Total.On (K (suc n))

  Index : Type
  Index = G.Index

  weight : Index → ℕ
  weight = G.higher-degree

  degree : List Index → ℕ
  degree [] = zero
  degree (x ∷ []) = weight x
  degree (x ∷ y ∷ xs) = weight x + degree (y ∷ xs)

  forward-list : List Index → List (Indices.Gen (suc n))
  forward-list = map W.forward

  backward-list : List (Indices.Gen (suc n)) → List Index
  backward-list = map (Iso.inv W.J-index-iso)

  private
    list-section : (xs : List (Indices.Gen (suc n)))
      → forward-list (backward-list xs) ≡ xs
    list-section [] = refl
    list-section (x ∷ xs) = cong₂ _∷_ (Iso.sec W.J-index-iso x) (list-section xs)

    list-retraction : (xs : List Index)
      → backward-list (forward-list xs) ≡ xs
    list-retraction [] = refl
    list-retraction (x ∷ xs) = cong₂ _∷_ (Iso.ret W.J-index-iso x) (list-retraction xs)

  degree-forward : (xs : List Index)
    → Indices.degree (forward-list xs) ≡ degree xs
  degree-forward [] = refl
  degree-forward (x ∷ []) = G.degree x
  degree-forward (x ∷ y ∷ xs) = cong₂ _+_ (G.degree x) (degree-forward (y ∷ xs))

  Ordered : List Index → Type
  Ordered xs = Indices.Sorted (forward-list xs)

  Monomial : ℕ → Type
  Monomial d = Σ[ xs ∈ List Index ] (Ordered xs × (degree xs ≡ d))

  monomial : (d : ℕ) → Monomial d → Indices.Mon (suc n) d
  monomial d (xs , ordered , deg) = forward-list xs , ordered , degree-forward xs ∙ deg

  monomial-iso : (d : ℕ) → Iso (Monomial d) (Indices.Mon (suc n) d)
  Iso.fun (monomial-iso d) = monomial d
  Iso.inv (monomial-iso d) (ys , ordered , deg) = backward-list ys ,
    subst Indices.Sorted (sym (list-section ys)) ordered ,
    sym (degree-forward (backward-list ys)) ∙ cong Indices.degree (list-section ys) ∙ deg
  Iso.sec (monomial-iso d) (ys , ordered , deg) =
    Σ≡Prop (λ xs → isProp× (Indices.sortedProp xs) (isSetℕ _ _)) (list-section ys)
  Iso.ret (monomial-iso d) (xs , ordered , deg) =
    Σ≡Prop (λ ys → isProp× (Indices.sortedProp (forward-list ys)) (isSetℕ _ _)) (list-retraction xs)

  -- Every generator occurring in a degree-d monomial is bounded by d.
  -- Thus restricting the index set to weights <= D loses no monomials
  -- of degree d <= D.  The argument includes the empty monomial.
  Within : ℕ → List Index → Type
  Within D [] = Unit
  Within D (x ∷ xs) = (weight x ≤ D) × Within D xs

  within-prop : ∀ D xs → isProp (Within D xs)
  within-prop D [] = isPropUnit
  within-prop D (x ∷ xs) = isProp× isProp≤ (within-prop D xs)

  within-weaken : ∀ {D E} → D ≤ E → (xs : List Index) → Within D xs → Within E xs
  within-weaken bound [] all = tt
  within-weaken bound (x ∷ xs) all = ≤-trans (fst all) bound , within-weaken bound xs (snd all)

  within-degree : (xs : List Index) → Within (degree xs) xs
  within-degree [] = tt
  within-degree (x ∷ []) = ≤-refl , tt
  within-degree (x ∷ y ∷ xs) = ≤SumLeft ,
    within-weaken ≤SumRight (y ∷ xs) (within-degree (y ∷ xs))

  bounded : ∀ {D d} → d ≤ D → (m : Monomial d) → Within D (fst m)
  bounded range (xs , ordered , deg) = within-weaken
    (subst (_≤ _) (sym deg) range) xs (within-degree xs)

  BoundedMonomial : (D d : ℕ) → Type
  BoundedMonomial D d = Σ[ m ∈ Monomial d ] Within D (fst m)

  forget-bound-iso : ∀ D d → d ≤ D → Iso (BoundedMonomial D d) (Monomial d)
  Iso.fun (forget-bound-iso D d range) = fst
  Iso.inv (forget-bound-iso D d range) m = m , bounded range m
  Iso.sec (forget-bound-iso D d range) m = refl
  Iso.ret (forget-bound-iso D d range) (m , bound) =
    Σ≡Prop (λ m → within-prop D (fst m)) refl

  bounded-monomial-iso : ∀ D d → d ≤ D
    → Iso (BoundedMonomial D d) (Indices.Mon (suc n) d)
  bounded-monomial-iso D d range = compIso (forget-bound-iso D d range) (monomial-iso d)

  index-value : (x : Index) → H (weight x) (K (suc n))
  index-value (s , x) = P.higher-class s x

  product-value : (xs : List Index) → H (degree xs) (K (suc n))
  product-value [] = Cup.1ₕ {G'' = ℤ/2Ring}
  product-value (x ∷ []) = index-value x
  product-value (x ∷ y ∷ xs) = subst (λ d → H d (K (suc n)))
    (+'≡+ (weight x) (degree (y ∷ xs)))
    (cupH (weight x) (degree (y ∷ xs)) (index-value x) (product-value (y ∷ xs)))

  monomial-value : ∀ {d} → Monomial d → H d (K (suc n))
  monomial-value (xs , ordered , deg) = subst (λ d → H d (K (suc n))) deg (product-value xs)

  private
    index-total : (x : Index) → T.embed (index-value x) ≡ T.embed (generator (W.forward x))
    index-total (s , x) = sym (cong T.embed (G.generator-value s x))
      ∙ T.embed-cast (G.degree (s , x)) (generator (W.forward (s , x)))

    product-total : (xs : List Index)
      → T.embed (product-value xs) ≡ T.embed (monClass (forward-list xs))
    product-total [] = refl
    product-total (x ∷ []) = index-total x
    product-total (x ∷ y ∷ xs) =
      T.embed-cast (+'≡+ (weight x) (degree (y ∷ xs)))
        (cupH (weight x) (degree (y ∷ xs)) (index-value x) (product-value (y ∷ xs)))
      ∙ cong₂ T._⊗_ (index-total x) (product-total (y ∷ xs))
      ∙ sym (T.embed-cast (+'≡+ (Indices.gdegree (W.forward x))
          (Indices.degree (forward-list (y ∷ xs))))
        (cupH (Indices.gdegree (W.forward x)) (Indices.degree (forward-list (y ∷ xs)))
          (generator (W.forward x)) (monClass (forward-list (y ∷ xs)))))

  opaque
    index-generator-total : (x : Index)
      → T.embed (index-value x) ≡ T.embed (generator (W.forward x))
    index-generator-total = index-total

    monomial-alignment : ∀ {d} (m : Monomial d)
      → monomial-value m ≡ classOf (monomial d m)
    monomial-alignment (xs , ordered , deg) = T.injective
      (T.embed-cast deg (product-value xs)
      ∙ product-total xs
      ∙ sym (T.embed-cast (degree-forward xs ∙ deg) (monClass (forward-list xs))))

  module At (d : ℕ) where
    private
      plus : H d (K (suc n)) → H d (K (suc n)) → H d (K (suc n))
      plus = E._+ₕ_ {n = d} {G = ℤ/2}

      sum : List (Monomial d) → H d (K (suc n))
      sum [] = E.0ₕ d {G = ℤ/2}
      sum (m ∷ ms) = plus (monomial-value m) (sum ms)

      respects : ∀ {xs ys} → Move xs ys → sum xs ≡ sum ys
      respects (swap x y xs) = E.assocₕ d {G = ℤ/2} a b v
        ∙ cong (λ z → plus z v) (E.commₕ d {G = ℤ/2} a b)
        ∙ sym (E.assocₕ d {G = ℤ/2} b a v)
        where a = monomial-value x; b = monomial-value y; v = sum xs
      respects (twice x xs) = E.assocₕ d {G = ℤ/2} a a v
        ∙ cong (λ z → plus z v) (doubleH d a) ∙ E.lUnitₕ d {G = ℤ/2} v
        where a = monomial-value x; v = sum xs
      respects (under x move) = cong (plus (monomial-value x)) (respects move)

    evaluate : F₂ (Monomial d) → H d (K (suc n))
    evaluate = Q.rec ST.squash₂ sum (λ _ _ → respects)

    basis-iso : Iso (F₂ (Monomial d)) (F₂ (Indices.Mon (suc n) d))
    basis-iso = relabelIso (monomial-iso d)

    triangle : (v : F₂ (Monomial d))
      → evaluate v ≡ χ (suc n) d (Iso.fun basis-iso v)
    triangle = Q.elimProp (λ _ → ST.squash₂ _ _) on-list
      where
      on-list : (xs : List (Monomial d))
        → sum xs ≡ χ (suc n) d Q.[ map (monomial d) xs ]
      on-list [] = refl
      on-list (x ∷ xs) = cong₂ plus (monomial-alignment x) (on-list xs)

    -- A subsequent Borel comparison may establish equivalence of this
    -- actual evaluation.  This lemma transfers it to precisely chi;
    -- it does not supply that missing equivalence as an axiom.
    recognition : isEquiv evaluate → isEquiv (χ (suc n) d)
    recognition is-equivalence = subst isEquiv (funExt aligned) (snd composite)
      where
      composite : F₂ (Indices.Mon (suc n) d) ≃ H d (K (suc n))
      composite = compEquiv (isoToEquiv (invIso basis-iso)) (evaluate , is-equivalence)
      aligned : ∀ v → fst composite v ≡ χ (suc n) d v
      aligned v = triangle (Iso.inv basis-iso v) ∙ cong (χ (suc n) d) (Iso.sec basis-iso v)
