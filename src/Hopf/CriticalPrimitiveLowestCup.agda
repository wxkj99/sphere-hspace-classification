{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveLowestCup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Pushout.Base renaming (inr to product)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; SmashAdjIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.BoundedKunnethEvaluation using (K; MapK; cupWith)
import Hopf.BoundedKunnethCohomologyBasis as Basis
import Hopf.BoundedKunnethSingleton as Singleton
import Hopf.BoundedKunnethSingletonExternal as External
import Hopf.CriticalPrimitiveBasis as Binary
open import Hopf.SmashCohomology using (restriction-injective)

module At (A B : Pointed₀) (connectedA : isConnected 3 (typ A))
  (connectedB : isConnected 3 (typ B)) (α : A →∙ K 2) (β : B →∙ K 2)
  (rankA : (x : H 2 (typ A)) → (x ≡ E.0ₕ 2) ⊎ (x ≡ ST.∣ α .fst ∣₂))
  (rankB : (x : H 2 (typ B)) → (x ≡ E.0ₕ 2) ⊎ (x ≡ ST.∣ β .fst ∣₂))
  (nonzeroB : ¬ ST.∣ β .fst ∣₂ ≡ E.0ₕ 2) where

  generator-map : (A ⋀∙ B) →∙ K 4
  generator-map = Iso.inv SmashAdjIso (cupWith B 2 2 β ∘∙ α)
  generator : H 4 (A ⋀ B)
  generator = ST.∣ generator-map .fst ∣₂
  external : H 4 (typ A × typ B)
  external = cupH 2 2 (pullH 2 fst ST.∣ α .fst ∣₂) (pullH 2 snd ST.∣ β .fst ∣₂)

  opaque
    restriction : pullH 4 product generator ≡ external
    restriction = refl

  private
    module Model = External.At B 2 2 4 refl β
    opaque
      basis-equivalent : isEquiv (Basis.At.L.sum B 2 1 (λ _ → ST.∣ β .fst ∣₂))
      basis-equivalent = Basis.At.PointedBasis.equivalent
        (Binary.Singleton.basis B 2 β rankB nonzeroB)
      comparison : Model.Model.M.Comparison
      comparison = Singleton.At.comparison B 2 2 (1 , refl) (1 , refl)
        connectedB β basis-equivalent

    Result : H 4 (A ⋀ B) → Type
    Result x = (x ≡ E.0ₕ 4) ⊎ (x ≡ generator)

  opaque
    rank : (x : H 4 (A ⋀ B)) → PT.∥ Result x ∥₁
    rank = E.coHomPointedElim 3 (pt (A ⋀∙ B)) (λ _ → PT.squash₁) on-pointed
      where
      on-pointed : (f : A ⋀ B → typ (K 4)) → f (pt (A ⋀∙ B)) ≡ pt (K 4)
        → PT.∥ Result ST.∣ f ∣₂ ∥₁
      on-pointed f based = PT.∣ choose (rankA (answer .fst)) ∣₁
        where
        curried : A →∙ MapK B 4
        curried = Iso.fun SmashAdjIso (f , based)
        answer : Σ[ c ∈ H 2 (typ A) ]
          (ST.∣ (λ ab → curried .fst (ab .fst) .fst (ab .snd)) ∣₂
            ≡ subst (λ n → H n (typ A × typ B)) refl
              (cupH 2 2 (pullH 2 fst c) (pullH 2 snd ST.∣ β .fst ∣₂)))
        answer = External.At.Apply.decompose B 2 2 4 refl β comparison A connectedA curried
        uncast : pullH 4 product ST.∣ f ∣₂
          ≡ cupH 2 2 (pullH 2 fst (answer .fst)) (pullH 2 snd ST.∣ β .fst ∣₂)
        uncast = answer .snd ∙ substRefl {B = λ n → H n (typ A × typ B)} _
        choose : (answer .fst ≡ E.0ₕ 2) ⊎ (answer .fst ≡ ST.∣ α .fst ∣₂)
          → Result ST.∣ f ∣₂
        choose (inl z) = inl (restriction-injective A B 4 _ _
          (uncast ∙ cong (λ c → cupH 2 2 (pullH 2 fst c) (pullH 2 snd ST.∣ β .fst ∣₂)) z
            ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 2 (pullH 2 snd ST.∣ β .fst ∣₂)))
        choose (inr g) = inr (restriction-injective A B 4 _ _
          (uncast ∙ cong (λ c → cupH 2 2 (pullH 2 fst c) (pullH 2 snd ST.∣ β .fst ∣₂)) g
            ∙ sym restriction))
