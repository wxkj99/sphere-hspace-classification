{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalPureCup where

-- Only the single operation needed by pure insertions is constructed.
-- Its local-to-ordinary comparison uses the SAME actual coefficient
-- trivializations as FirstPageOrdinary, and preserves the fiber cup.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalTrivialization as Trivialization
import Hopf.StableRecognitionBorelCoefficientCup as Coefficient
import Hopf.StableRecognitionBorelLocalCupTrivialization as Compatibility
import Hopf.StableRecognitionBorelPureCoefficientCup as Pure

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (q r : ℕ) where
  private
    module Fiber (b : typ B) = Coefficient.Coefficients (F b) q r
    module C = Local.At (typ B) Fiber.C
    module D = Local.At (typ B) Fiber.D
    module E = Local.At (typ B) Fiber.E
    module TC = Trivialization.Trivialize B connected Fiber.C
    module TD = Trivialization.Trivialize B connected Fiber.D
    module TE = Trivialization.Trivialize B connected Fiber.E
    module Square = Compatibility.At B F connected q r
    module Ordinary = Pure.Operation (typ B) (Fiber.C (pt B))
      (Fiber.D (pt B)) (Fiber.E (pt B)) (Fiber.tensor-hom (pt B))

  cup : (p s : ℕ) → C.H p → D.H s → E.H (p +' s)
  cup p s = ST.rec2 ST.squash₂
    (λ x y → ST.∣ (λ b → Fiber.Operation.cup b p s (x b) (y b)) ∣₂)

  opaque
    normalization : (p s : ℕ) (x : C.H p) (y : D.H s)
      → Iso.fun (fst (TE.cohomology (p +' s))) (cup p s x y)
        ≡ Ordinary.cup p s
          (Iso.fun (fst (TC.cohomology p)) x) (Iso.fun (fst (TD.cohomology s)) y)
    normalization p s = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ x y → cong ST.∣_∣₂ (Square.cochains-square p s x y))

  module Insert (c : Cohomology.coHom q ℤ/2 (F (pt B)))
    (d : Cohomology.coHom r ℤ/2 (F (pt B))) where
    private
      module P = Pure.Fibers (typ B) (F (pt B)) q r c d

    left : (p : ℕ) → Cohomology.coHom p ℤ/2 (typ B) → C.H p
    left p x = Iso.inv (fst (TC.cohomology p)) (P.insert-left p x)

    right : (s : ℕ) → Cohomology.coHom s ℤ/2 (typ B) → D.H s
    right s y = Iso.inv (fst (TD.cohomology s)) (P.insert-right s y)

    opaque
      formula : (p s : ℕ) (x : Cohomology.coHom p ℤ/2 (typ B))
        (y : Cohomology.coHom s ℤ/2 (typ B))
        → Iso.fun (fst (TE.cohomology (p +' s))) (cup p s (left p x) (right s y))
          ≡ P.insert-target (p +' s) (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} x y)
      formula p s x y = normalization p s (left p x) (right s y)
        ∙ cong₂ (Ordinary.cup p s)
            (Iso.sec (fst (TC.cohomology p)) (P.insert-left p x))
            (Iso.sec (fst (TD.cohomology s)) (P.insert-right s y))
        ∙ P.formula p s x y
