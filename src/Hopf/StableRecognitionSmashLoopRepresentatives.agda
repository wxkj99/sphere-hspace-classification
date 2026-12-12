{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopRepresentatives where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; π'∘∙Hom; π'Gr≅πGr)
import Cubical.HITs.SetTruncation as ST
import Sphere.EMEval as Sphere
import Hopf.StableRecognitionSmashIntegralPairing as Pairing

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) (n m : ℕ) where
  private
    module P = Pairing.At X Y Z μ n m
    k = suc (suc n)

  opaque
    raw-on-first : (p : typ ((Ω^ k) X)) (y : fst P.R.Second)
      → P.R.product ST.∣ p ∣₂ y
        ≡ fst (π'∘∙Hom (suc m) (fst (P.R.M.adjoint k) p)) y
    raw-on-first p = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

    on-first : (p : typ ((Ω^ k) X)) (y : fst (πGr (suc m) Y))
      → P.product ST.∣ p ∣₂ y
        ≡ Iso.fun (fst (Pairing.loop-coordinate Z k m))
          (fst (πHom (suc m) (fst (P.R.M.adjoint k) p)) y)
    on-first p y = cong (fst P.target-map) (raw-on-first p (fst P.source-coordinate y))
      ∙ cong (Iso.fun (fst (Pairing.loop-coordinate Z k m)))
        (Sphere.π-sphere-natural (suc m) (fst (P.R.M.adjoint k) p) (fst P.source-coordinate y)
         ∙ cong (fst (πHom (suc m) (fst (P.R.M.adjoint k) p)))
             (Iso.sec (fst (π'Gr≅πGr (suc m) Y)) y))

    on-loops : (p : typ ((Ω^ k) X)) (q : typ ((Ω^ (suc (suc m))) Y))
      → P.product ST.∣ p ∣₂ ST.∣ q ∣₂
        ≡ Iso.fun (fst (Pairing.loop-coordinate Z k m))
          ST.∣ fst (Ω^→ (suc (suc m)) (fst (P.R.M.adjoint k) p)) q ∣₂
    on-loops p q = on-first p ST.∣ q ∣₂
