{-# OPTIONS --safe #-}
module Hopf.CriticalIntegralSplittingFiberSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; compIso)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Hopf.FiberNullSplitting using (product-iso; module Split)
open import Hopf.CriticalLoopBoundary using (Fib)

opaque
  second : (A B : Pointed₀) (P C : Type) (f : A →∙ B)
    (null : (p : typ (Ω A)) → fst (Ω→ f) p ≡ refl)
    (base : Iso (typ (Ω A)) P) (fiber : typ (Ω (Ω B)) ≃ C)
    (g : typ (Ω (Fib f)))
    → snd (Iso.fun (compIso (ΩFibreIso f)
        (compIso (Split.split (typ (Ω A)) (typ (Ω B)) refl (fst (Ω→ f)) null)
          (product-iso base (equivToIso fiber)))) g)
      ≡ fst fiber (snd (Iso.fun (Split.split (typ (Ω A)) (typ (Ω B)) refl (fst (Ω→ f)) null)
          (Iso.fun (ΩFibreIso f) g)))
  second A B P C f null base fiber g = refl

module Coordinates (A B : Pointed₀) (P C : Type) (f : A →∙ B)
  (null : (p : typ (Ω A)) → fst (Ω→ f) p ≡ refl)
  (base : Iso (typ (Ω A)) P) (fiber : typ (Ω (Ω B)) ≃ C) where
  opaque
    total : Iso (typ (Ω (Fib f))) (P × C)
    total = compIso (ΩFibreIso f)
      (compIso (Split.split (typ (Ω A)) (typ (Ω B)) refl (fst (Ω→ f)) null)
        (product-iso base (equivToIso fiber)))
  coordinate : typ (Ω (Fib f)) → typ (Ω (Ω B))
  coordinate q = snd (Iso.fun (Split.split (typ (Ω A)) (typ (Ω B)) refl (fst (Ω→ f)) null)
    (Iso.fun (ΩFibreIso f) q))
  opaque
    unfolding total
    first-value : (q : typ (Ω (Fib f)))
      → fst (Iso.fun total q) ≡ Iso.fun base (cong fst q)
    first-value q = refl
    value : (q : typ (Ω (Fib f))) → snd (Iso.fun total q) ≡ fst fiber (coordinate q)
    value q = refl
  opaque
    pull : (W : Type) (q : W → typ (Ω (Fib f)))
      → Path ST.∥ (W → C) ∥₂ ST.∣ (λ w → snd (Iso.fun total (q w))) ∣₂
          ST.∣ (λ w → fst fiber (coordinate (q w))) ∣₂
    pull W q = cong ST.∣_∣₂ (funExt λ w → value (q w))
