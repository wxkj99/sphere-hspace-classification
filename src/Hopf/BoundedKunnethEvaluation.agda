{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.BoundedKunnethEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring; ℤ/2CommRing)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw; gen-HⁿSⁿ-raw↦1)
import Cubical.Cohomology.EilenbergMacLane.Gysin as Gysin

K = EM∙ ℤ/2
module G = Gysin.⌣Eq ℤ/2CommRing

MapK : Pointed₀ → ℕ → Pointed₀
MapK B n = B →∙ K n ∙

-- The choice of sphere-loop coordinates is geometric: its forward map
-- cups with the normalized fundamental cocycle, not an abstract EM iso.
fund = gen-HⁿSⁿ-raw ℤ/2Ring
fund-unit = gen-HⁿSⁿ-raw↦1 ℤ/2Ring

sphereCup : (i q : ℕ) → K q ≃∙ MapK (S₊∙ i) (i +' q)
sphereCup i q .fst = G.g-comm i q , G.isEquivBiImpl i q .snd (G.g-cute-equiv q i)
sphereCup i q .snd = →∙Homogeneous≡ (isHomogeneousEM (i +' q))
  (funExt λ z → Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} i q (fund i .fst z))

cupWith : (B : Pointed₀) (i q : ℕ) → B →∙ K q → K i →∙ MapK B (i +' q)
cupWith B i q β .fst x = ((λ y → Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = i} {m = q} x y)
  , Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} i q x) ∘∙ β
cupWith B i q β .snd = →∙Homogeneous≡ (isHomogeneousEM (i +' q))
  (funExt λ b → Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} i q (β .fst b))

module Evaluation (B : Pointed₀) (i q : ℕ) where
  raw : Iso (B →∙ K q) (S₊∙ i →∙ MapK B (i +' q))
  raw = compIso (pre∘∙equiv (sphereCup i q)) flip→∙∙Iso

  coordinates : Iso (π' i (MapK B (i +' q))) ST.∥ B →∙ K q ∥₂
  coordinates = ST.setTruncIso (invIso raw)

  -- Equality before taking classes; both pointing paths are retained.
  cup-generator : (β : B →∙ K q) → cupWith B i q β ∘∙ fund i ≡ Iso.fun raw β
  cup-generator β = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM (i +' q)))
    (funExt λ z → →∙Homogeneous≡ (isHomogeneousEM (i +' q)) refl)

  generator-coordinate : (β : B →∙ K q) → Iso.fun coordinates ST.∣ cupWith B i q β ∘∙ fund i ∣₂ ≡ ST.∣ β ∣₂
  generator-coordinate β = cong ST.∣_∣₂ (cong (Iso.inv raw) (cup-generator β) ∙ Iso.ret raw β)
