{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethEvaluationLinear where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as G
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Hopf.BoundedKunnethEvaluation using (K; MapK; fund; cupWith; module Evaluation)
import Hopf.BoundedKunnethCoordinates as RawSum
open import Hopf.BoundedKunnethExternal using (sumH)

zero-map : (A : Pointed₀) (n : ℕ) → A →∙ K n
zero-map A n = (λ _ → pt (K n)) , refl

plus-map : (A : Pointed₀) (n : ℕ) → (A →∙ K n) → (A →∙ K n) → A →∙ K n
plus-map A n f g .fst x = G._+ₖ_ (f .fst x) (g .fst x)
plus-map A n f g .snd = cong₂ G._+ₖ_ (f .snd) (g .snd) ∙ G.rUnitₖ n (pt (K n))

module Mapping (A B : Pointed₀) (n : ℕ) where
  zeroM : A →∙ MapK B n
  zeroM = (λ _ → pt (MapK B n)) , refl
  plus : (A →∙ MapK B n) → (A →∙ MapK B n) → A →∙ MapK B n
  plus f g .fst x = plus-map B n (f .fst x) (g .fst x)
  plus f g .snd = →∙Homogeneous≡ (isHomogeneousEM n) (funExt λ b →
    cong₂ G._+ₖ_ (cong (λ h → h .fst b) (f .snd))
      (cong (λ h → h .fst b) (g .snd)) ∙ G.rUnitₖ n (pt (K n)))

  sum : (count : ℕ) → (Fin count → A →∙ MapK B n) → A →∙ MapK B n
  sum zero f = zeroM
  sum (suc count) f = plus (f fz) (sum count (λ i → f (fs i)))

  sum-value : (count : ℕ) (f : Fin count → A →∙ MapK B n) (x : typ A) (b : typ B)
    → sum count f .fst x .fst b ≡ RawSum.sum n count (λ i → f i .fst x .fst b)
  sum-value zero f x b = refl
  sum-value (suc count) f x b = cong (G._+ₖ_ (f fz .fst x .fst b))
    (sum-value count (λ i → f (fs i)) x b)

module At (B : Pointed₀) (k q : ℕ) where
  module C = Evaluation B k q
  module M = Mapping (S₊∙ k) B (k +' q)

  plus : π' k (MapK B (k +' q)) → π' k (MapK B (k +' q)) → π' k (MapK B (k +' q))
  plus = ST.rec2 ST.squash₂ λ f g → ST.∣ M.plus f g ∣₂

  sumπ : (count : ℕ) → (Fin count → π' k (MapK B (k +' q))) → π' k (MapK B (k +' q))
  sumπ zero f = 1π' k
  sumπ (suc count) f = plus (f fz) (sumπ count (λ i → f (fs i)))

  class-sum : (count : ℕ) (f : Fin count → S₊∙ k →∙ MapK B (k +' q))
    → ST.∣ M.sum count f ∣₂ ≡ sumπ count (λ i → ST.∣ f i ∣₂)
  class-sum zero f = refl
  class-sum (suc count) f = cong (plus ST.∣ f fz ∣₂) (class-sum count (λ i → f (fs i)))

  private
    raw-zero : Iso.fun C.raw (zero-map B q) ≡ M.zeroM
    raw-zero = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM (k +' q)))
      (funExt λ z → →∙Homogeneous≡ (isHomogeneousEM (k +' q))
        (funExt λ b → Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} k q (fund k .fst z)))
    raw-plus : (β γ : B →∙ K q)
      → Iso.fun C.raw (plus-map B q β γ) ≡ M.plus (Iso.fun C.raw β) (Iso.fun C.raw γ)
    raw-plus β γ = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM (k +' q)))
      (funExt λ z → →∙Homogeneous≡ (isHomogeneousEM (k +' q))
        (funExt λ b → Cup.distrL⌣ₖ {G'' = ℤ/2Ring} k q (fund k .fst z) (β .fst b) (γ .fst b)))

    inverse-zero : Iso.inv C.raw M.zeroM ≡ zero-map B q
    inverse-zero = isoFunInjective C.raw _ _ (Iso.sec C.raw M.zeroM ∙ sym raw-zero)
    inverse-plus : (f g : S₊∙ k →∙ MapK B (k +' q))
      → Iso.inv C.raw (M.plus f g) ≡ plus-map B q (Iso.inv C.raw f) (Iso.inv C.raw g)
    inverse-plus f g = isoFunInjective C.raw _ _
      (Iso.sec C.raw (M.plus f g)
        ∙ sym (raw-plus (Iso.inv C.raw f) (Iso.inv C.raw g)
          ∙ cong₂ M.plus (Iso.sec C.raw f) (Iso.sec C.raw g)))

  opaque
    coordinates-zero : Iso.fun C.coordinates (1π' k) ≡ E.0ₕ∙ q
    coordinates-zero = cong ST.∣_∣₂ inverse-zero
    coordinates-plus : (x y : π' k (MapK B (k +' q)))
      → Iso.fun C.coordinates (plus x y)
      ≡ E._+ₕ∙_ {n = q} {G = ℤ/2} (Iso.fun C.coordinates x) (Iso.fun C.coordinates y)
    coordinates-plus = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      λ f g → cong ST.∣_∣₂ (inverse-plus f g)

  coordinateH : π' k (MapK B (k +' q)) → E.coHom q ℤ/2 (typ B)
  coordinateH x = ST.map fst (Iso.fun C.coordinates x)

  opaque
    coordinateH-equivalent : 1 ≤ q → isEquiv coordinateH
    coordinateH-equivalent positive = compEquiv (isoToEquiv C.coordinates) (_ , post q positive) .snd
      where
      post : (r : ℕ) → 1 ≤ r → isEquiv
        (λ (x : E.coHomRed r ℤ/2 B) → ST.map fst x)
      post zero bad = Empty.rec (¬-<-zero bad)
      post (suc r) rp = invEquiv (E.coHom≅coHomRed r ℤ/2 B .fst) .snd

    coordinateH-zero : coordinateH (1π' k) ≡ E.0ₕ q
    coordinateH-zero = cong (ST.map fst) coordinates-zero

    coordinateH-plus : (x y : π' k (MapK B (k +' q)))
      → coordinateH (plus x y) ≡ E._+ₕ_ {n = q} {G = ℤ/2} (coordinateH x) (coordinateH y)
    coordinateH-plus x y = cong (ST.map fst) (coordinates-plus x y) ∙ forget-plus _ _
      where
      forget-plus : (x y : E.coHomRed q ℤ/2 B)
        → ST.map fst (E._+ₕ∙_ {n = q} {G = ℤ/2} x y)
        ≡ E._+ₕ_ {n = q} {G = ℤ/2} (ST.map fst x) (ST.map fst y)
      forget-plus = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl

    coordinateH-generator : (β : B →∙ K q)
      → coordinateH ST.∣ cupWith B k q β ∘∙ fund k ∣₂ ≡ ST.∣ β .fst ∣₂
    coordinateH-generator β = cong (ST.map fst) (C.generator-coordinate β)

    coordinateH-sum : (count : ℕ) (f : Fin count → π' k (MapK B (k +' q)))
      → coordinateH (sumπ count f) ≡ sumH q count (λ i → coordinateH (f i))
    coordinateH-sum zero f = coordinateH-zero
    coordinateH-sum (suc count) f = coordinateH-plus (f fz) (sumπ count (λ i → f (fs i)))
      ∙ cong (E._+ₕ_ {n = q} {G = ℤ/2} (coordinateH (f fz)))
        (coordinateH-sum count (λ i → f (fs i)))

    actual-sum : (count : ℕ) (f : S₊∙ k →∙ MapK B (k +' q))
      (terms : Fin count → S₊∙ k →∙ MapK B (k +' q))
      → ((z : typ (S₊∙ k)) (b : typ B)
        → f .fst z .fst b ≡ RawSum.sum (k +' q) count (λ i → terms i .fst z .fst b))
      → coordinateH ST.∣ f ∣₂ ≡ sumH q count (λ i → coordinateH ST.∣ terms i ∣₂)
    actual-sum count f terms formula = cong coordinateH
      (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM (k +' q)))
        (funExt λ z → →∙Homogeneous≡ (isHomogeneousEM (k +' q))
          (funExt λ b → formula z b ∙ sym (M.sum-value count terms z b))))
        ∙ class-sum count terms) ∙ coordinateH-sum count (λ i → ST.∣ terms i ∣₂)
