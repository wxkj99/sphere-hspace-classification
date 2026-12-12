{-# OPTIONS --safe --lossy-unification #-}
module Hopf.SphereSmashCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substCommSlice; pathToIso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; SmashAdjIso)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; pullH; cupH)
open import Hopf.BoundedKunnethEvaluation using (K; sphereCup; fund)
open import Hopf.GradedFamily using (map-path)
open import Hopf.SmashCohomology using (restriction-injective)

forget : (n : ℕ) → 1 ≤ n → (B : Pointed₀)
  → Iso (E.coHomRed n ℤ/2 B) (H n (typ B))
forget zero bad B = Empty.rec (¬-<-zero bad)
forget (suc n) _ B = invIso (equivToIso (E.coHom≅coHomRed n ℤ/2 B .fst))

forget-formula : (n : ℕ) (pos : 1 ≤ n) (B : Pointed₀) (x : E.coHomRed n ℤ/2 B)
  → Iso.fun (forget n pos B) x ≡ ST.map fst x
forget-formula zero bad B x = Empty.rec (¬-<-zero bad)
forget-formula (suc n) _ B x = refl

module At (B : Pointed₀) (i : ℕ) where
  Domain : Type
  Domain = B ⋀ S₊∙ i
  domain : Pointed₀
  domain = B ⋀∙ S₊∙ i

  quotient : typ B × S₊ i → Domain
  quotient = inr

  raw : (q : ℕ) → Iso (B →∙ K q) (domain →∙ K (i +' q))
  raw q = compIso (pre∘∙equiv (sphereCup i q)) (invIso SmashAdjIso)

  positive : ∀ q → 1 ≤ q → 1 ≤ i +' q
  positive q pos = subst (1 ≤_) (sym (+'≡+ i q)) (≤-trans pos ≤SumRight)

  opaque
    cohomology : (q : ℕ) (pos : 1 ≤ q) → Iso (H q (typ B)) (H (i +' q) Domain)
    cohomology q pos = compIso (invIso (forget q pos B))
      (compIso (ST.setTruncIso (raw q)) (forget (i +' q) (positive q pos) domain))

  up : (q : ℕ) → 1 ≤ q → H q (typ B) → H (i +' q) Domain
  up q pos = Iso.fun (cohomology q pos)

  external : (q : ℕ) → H q (typ B) → H (i +' q) (typ B × S₊ i)
  external q x = cupH i q (pullH i snd ST.∣ fund i .fst ∣₂) (pullH q fst x)

  opaque
    unfolding cohomology
    raw-restriction : (q : ℕ) (f : B →∙ K q) →
      Path (typ B × S₊ i → typ (K (i +' q)))
        (λ xy → Iso.fun (raw q) f .fst (quotient xy))
        (λ xy → sphereCup i q .fst .fst (f .fst (xy .fst)) .fst (xy .snd))
    raw-restriction q f = funExt λ xy →
      cong (λ h → h .fst (xy .fst) .fst (xy .snd))
        (Iso.sec SmashAdjIso (Iso.fun (pre∘∙equiv (sphereCup i q)) f))

    up-pointed : (q : ℕ) (pos : 1 ≤ q) (f : B →∙ K q)
      → up q pos ST.∣ f .fst ∣₂ ≡ ST.∣ Iso.fun (raw q) f .fst ∣₂
    up-pointed q pos f = map-path
      (λ x → Iso.fun (forget (i +' q) (positive q pos) domain) (ST.map (Iso.fun (raw q)) x))
      (map-path (Iso.inv (forget q pos B))
        (sym (forget-formula q pos B ST.∣ f ∣₂)) ∙ Iso.ret (forget q pos B) ST.∣ f ∣₂)
      ∙ forget-formula (i +' q) (positive q pos) domain ST.∣ Iso.fun (raw q) f ∣₂

    restriction : (q : ℕ) (pos : 1 ≤ q) (x : H q (typ B))
      → pullH (i +' q) quotient (up q pos x) ≡ external q x
    restriction zero bad x = Empty.rec (¬-<-zero bad)
    restriction (suc q) pos = E.coHomPointedElim q (pt B) (λ _ → ST.squash₂ _ _)
      (λ f based → map-path (pullH (i +' suc q) quotient) (up-pointed (suc q) pos (f , based))
        ∙ map-path ST.∣_∣₂ (raw-restriction (suc q) (f , based)))

  module Degree (q n : ℕ) (pos : 1 ≤ q) (grade : i +' q ≡ n) where
    cohomology-in-degree : Iso (H q (typ B)) (H n Domain)
    cohomology-in-degree = compIso (cohomology q pos)
      (pathToIso (cong (λ k → H k Domain) grade))

    up-in-degree : H q (typ B) → H n Domain
    up-in-degree = Iso.fun cohomology-in-degree

    external-in-degree : H q (typ B) → H n (typ B × S₊ i)
    external-in-degree x = subst (λ k → H k (typ B × S₊ i)) grade (external q x)

    opaque
      restriction-in-degree : (x : H q (typ B))
        → pullH n quotient (up-in-degree x) ≡ external-in-degree x
      restriction-in-degree x = sym (substCommSlice
        (λ k → H k Domain) (λ k → H k (typ B × S₊ i)) (λ k → pullH k quotient)
        grade (up q pos x))
        ∙ map-path (subst (λ k → H k (typ B × S₊ i)) grade) (restriction q pos x)

      up-zero : up-in-degree (E.0ₕ q {G = ℤ/2}) ≡ E.0ₕ n {G = ℤ/2}
      up-zero = restriction-injective B (S₊∙ i) n _ _
        (restriction-in-degree (E.0ₕ q {G = ℤ/2})
          ∙ map-path (subst (λ k → H k (typ B × S₊ i)) grade)
            (Cup.⌣-0ₕ {G'' = ℤ/2Ring} i q (pullH i snd ST.∣ fund i .fst ∣₂))
          ∙ fromPathP (λ t → E.0ₕ (grade t) {G = ℤ/2}))
