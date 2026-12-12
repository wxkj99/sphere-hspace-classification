{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopSecondProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionSmashLoopRepresentatives as Representatives
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLoopCoordinateSuccessor as Coordinates
import Hopf.StableRecognitionPiLoopNaturality as Natural
import Hopf.StableRecognitionFiberNaturality as Compose
import Hopf.StableRecognitionLoopSigns as Loops
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionLoopSignHomotopy as Signs

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) (n m : ℕ) where
  private
    k = suc (suc n)
    module S = Second.At X Y Z μ
    module L = Relative.At X (Ω Y) Z S.loop-second n m
    module P = Integral.At X Y Z μ n (suc m)
    module RL = Representatives.At X (Ω Y) (Ω Z) S.loop-second n m
    module RP = Representatives.At X Y Z μ n (suc m)
    module C = Coordinates.At Z
    T = πGr (suc m) ((Ω^ (suc k)) Z)
    coord = Integral.loop-coordinate Z (suc k) m

  opaque
    moved : (z : fst (πGr (suc m) ((Ω^ k) (Ω Z))))
      → fst (πHom (suc m) (Second.move k Z)) z
        ≡ Sign.sign (Second.odd k) T (fst (πHom (suc m) (Reassociate.map k Z)) z)
    moved z = cong (λ h → fst (πHom (suc m) h) z) (Second.move-sign k Z)
      ∙ Compose.π-compose (suc m) (Loops.signed (Second.odd k) ((Ω^ k) Z))
          (Reassociate.map k Z) z
      ∙ Signs.homotopy (Second.odd k) (suc m) ((Ω^ k) Z)
          (fst (πHom (suc m) (Reassociate.map k Z)) z)

    target : (z : fst (πGr (suc m) ((Ω^ k) (Ω Z))))
      → fst L.shift (Iso.fun (fst (Integral.loop-coordinate (Ω Z) k m)) z)
        ≡ C.convert k m
          (Sign.sign (Second.odd k) (πGr (suc P.degree) Z)
            (Iso.fun (fst coord) (fst (πHom (suc m) (Second.move k Z)) z)))
    target z = C.value k m z
      ∙ cong (C.convert k m)
        (cong (Iso.fun (fst coord))
          (sym (Signs.involutive (Second.odd k) T
            (fst (πHom (suc m) (Reassociate.map k Z)) z))
           ∙ cong (Sign.sign (Second.odd k) T) (sym (moved z)))
         ∙ Signs.homomorphic (Second.odd k) (GroupIso→GroupHom coord)
             (fst (πHom (suc m) (Second.move k Z)) z))

    moved-product : (p : typ ((Ω^ k) X)) (y : fst (Integral.π-module (Ω Y) m))
      → Iso.fun (fst coord)
          (fst (πHom (suc m) (Second.move k Z))
            (fst (πHom (suc m) (fst (L.P.R.M.adjoint k) p)) y))
        ≡ P.product ST.∣ p ∣₂ (Iso.fun (fst (GrIso-πΩ-π {A = Y} (suc m))) y)
    moved-product p y = cong (Iso.fun (fst coord))
        (sym (Compose.π-compose (suc m) (Second.move k Z)
          (fst (L.P.R.M.adjoint k) p) y)
         ∙ cong (λ h → fst (πHom (suc m) h) y)
             (cong (λ h → fst h p) (S.adjoint k)))
      ∙ cong (Iso.fun (fst (Integral.loop-coordinate Z k (suc m))))
          (Natural.one (suc m) (fst (P.R.M.adjoint k) p) y)
      ∙ sym (RP.on-first p (Iso.fun (fst (GrIso-πΩ-π {A = Y} (suc m))) y))

    on-first : (p : typ ((Ω^ k) X)) (y : fst (Integral.π-module (Ω Y) m))
      → L.product ST.∣ p ∣₂ y
        ≡ C.convert k m
          (Sign.sign (Second.odd k) (πGr (suc P.degree) Z)
            (P.product ST.∣ p ∣₂ (Iso.fun (fst (GrIso-πΩ-π {A = Y} (suc m))) y)))
    on-first p y = cong (fst L.shift) (RL.on-first p y)
      ∙ target (fst (πHom (suc m) (fst (L.P.R.M.adjoint k) p)) y)
      ∙ cong (λ z → C.convert k m (Sign.sign (Second.odd k) (πGr (suc P.degree) Z) z))
          (moved-product p y)

  -- The first input has k=n+2 loop coordinates.  Moving the new right
  -- loop past this block contributes (-1)^k, before the specified Nat
  -- degree transport.  All groups here are still integral.
  product : (x : fst (Integral.π-module X n))
    (y : fst (Integral.π-module (Ω Y) m))
    → L.product x y
      ≡ C.convert k m
        (Sign.sign (Second.odd k) (πGr (suc P.degree) Z)
          (P.product x (Iso.fun (fst (GrIso-πΩ-π {A = Y} (suc m))) y)))
  product x y = ST.elim
    {B = λ x → L.product x y ≡ C.convert k m
      (Sign.sign (Second.odd k) (πGr (suc P.degree) Z)
        (P.product x (Iso.fun (fst (GrIso-πΩ-π {A = Y} (suc m))) y)))}
    (λ _ → ST.isSetPathImplicit) (λ p → on-first p y) x
