{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingProductCoordinates where

-- The ORIGINAL integral smash product, after undoing its specified
-- loop-coordinate and decoding the first loop block, acts on the right
-- input by the genuine fixed-left cochain cup map. Representatives are
-- exposed only for computation; the final formula covers every class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; GroupIso→GroupHom; invGroupIso)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionPointedMappingLoops as Adjoint
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashLoopRepresentatives as Representatives
import Hopf.StableRecognitionFiberNaturality as Compose
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingSmashSecond as Second

module At (A : Type) (m n j q : ℕ) where
  private
    k = suc (suc n)
    module S = Native.At A (Mapping.height k q) (suc m)
    module P = Pairing.At S.X S.Y S.Z S.smash n j
    module R = Representatives.At S.X S.Y S.Z S.smash n j
    module Adj = Adjoint.Smash S.X S.Y S.Z S.smash
    module C = Second.At A m
    module V = C.InDegree k q
    coordinate = Pairing.loop-coordinate S.Z k j
    decode = πHom (suc j) (C.target-decode k q)

  decoder : GroupHom (πGr (suc P.degree) S.Z)
    (πGr (suc j) (Mapping.Mapping A (q +' suc m)))
  decoder = compGroupHom (GroupIso→GroupHom (invGroupIso coordinate)) decode

  opaque
    on-first : (p : typ ((Ω^ k) S.X)) (y : fst (Pairing.π-module S.Y j))
      → fst decoder (P.product ST.∣ p ∣₂ y)
        ≡ fst (πHom (suc j) (V.cup-left p)) y
    on-first p y = cong (fst decoder) (R.on-first p y)
      ∙ cong (fst decode) (Iso.ret (fst coordinate)
          (fst (πHom (suc j) (fst (Adj.adjoint k) p)) y))
      ∙ sym (Compose.π-compose (suc j) (C.target-decode k q) (fst (Adj.adjoint k) p) y)
      ∙ cong (λ h → fst (πHom (suc j) h) y) (V.pointed p)

    on-loops : (p : typ ((Ω^ k) S.X)) (r : typ ((Ω^ (suc (suc j))) S.Y))
      → fst decoder (P.product ST.∣ p ∣₂ ST.∣ r ∣₂)
        ≡ ST.∣ fst (Ω^→ (suc (suc j)) (V.cup-left p)) r ∣₂
    on-loops p r = on-first p ST.∣ r ∣₂

  cup-action : fst (Pairing.π-module S.X n) → fst (Pairing.π-module S.Y j)
    → fst (πGr (suc j) (Mapping.Mapping A (q +' suc m)))
  cup-action x y = ST.rec ST.squash₂
    (λ p → fst (πHom (suc j) (V.cup-left p)) y) x

  product : (x : fst (Pairing.π-module S.X n)) (y : fst (Pairing.π-module S.Y j))
    → fst decoder (P.product x y) ≡ cup-action x y
  product x y = ST.elim
    {B = λ x → fst decoder (P.product x y) ≡ cup-action x y}
    (λ _ → ST.isSetPathImplicit) (λ p → on-first p y) x
