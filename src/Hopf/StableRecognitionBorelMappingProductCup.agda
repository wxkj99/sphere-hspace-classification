{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingProductCup where

-- Decode BOTH loop blocks of the original integral smash product.
-- The resulting operation is the ordinary F2 cohomology cup, on all
-- classes. No representatives are selected, no loop blocks are swapped,
-- and the right high degree is changed only by the displayed equality.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionFiberNaturality as Compose
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingSmashSecond as First
import Hopf.StableRecognitionBorelMappingProductCoordinates as Product
import Hopf.StableRecognitionBorelMappingCupPositiveLeft as Positive
import Hopf.StableRecognitionBorelMappingCupSelected as Selected
import Hopf.StableRecognitionBorelMappingCupLeft as Left

module Degrees (A : Type) where
  private
    module S = Selected.At A
    module L = Left.At A

  opaque
    cup-cast : (d : ℕ) (c : A → EM ℤ/2 d) {q r : ℕ} (degree : q ≡ r)
      → S.cast (cong (d +'_) degree) ∘∙ L.cup d c q
        ≡ L.cup d c r ∘∙ S.cast degree
    cup-cast d c {q = q} = J (λ r degree →
      S.cast (cong (d +'_) degree) ∘∙ L.cup d c q
        ≡ L.cup d c r ∘∙ S.cast degree)
      (cong (_∘∙ L.cup d c q) (S.cast-refl (d +' q))
       ∙ ∘∙-idʳ (L.cup d c q)
       ∙ sym (cong (L.cup d c q ∘∙_) (S.cast-refl q) ∙ ∘∙-idˡ (L.cup d c q)))

module At (A : Type) (m n j p q : ℕ)
  (right-degree : suc m ≡ Mapping.height (suc (suc j)) q) where
  private
    k = suc (suc n)
    l = suc (suc j)
    module M = Mapping.At A
    module S = Native.At A (Mapping.height k p) (suc m)
    module P = Pairing.At S.X S.Y S.Z S.smash n j
    module C = First.At A m
    module Original = Product.At A m n j p
    module L = Left.At A
    module Degree = Degrees A
    module Cast = Selected.At A

    move-right = πHom (suc j) (Cast.cast right-degree)
    move-target = πHom (suc j) (Cast.cast (cong (p +'_) right-degree))

    finish : GroupHom (πGr (suc j) (Mapping.Mapping A (p +' suc m)))
      (AbGroup→Group (Cohomology.coHomGr (p +' q) ℤ/2 A))
    finish = compGroupHom move-target (L.coefficient-hom p j q)

  left-coordinate : GroupHom (πGr (suc n) S.X)
    (AbGroup→Group (Cohomology.coHomGr p ℤ/2 A))
  left-coordinate = GroupIso→GroupHom (M.coefficientGroupIso (suc n) p)

  right-coordinate : GroupHom (πGr (suc j) S.Y)
    (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
  right-coordinate = compGroupHom move-right
    (GroupIso→GroupHom (M.coefficientGroupIso (suc j) q))

  decoder : GroupHom (πGr (suc P.degree) S.Z)
    (AbGroup→Group (Cohomology.coHomGr (p +' q) ℤ/2 A))
  decoder = compGroupHom Original.decoder finish

  private
    fixed-left : (c : A → EM ℤ/2 p) (y : fst (πGr (suc j) S.Y))
      → fst finish (fst (πHom (suc j) (L.cup p c (suc m))) y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
            ST.∣ c ∣₂ (fst right-coordinate y)
    fixed-left c y = cong (fst (L.coefficient-hom p j q))
        (sym (Compose.π-compose (suc j) (Cast.cast (cong (p +'_) right-degree))
          (L.cup p c (suc m)) y)
         ∙ cong (λ f → fst (πHom (suc j) f) y) (Degree.cup-cast p c right-degree)
         ∙ Compose.π-compose (suc j) (L.cup p c (Mapping.height l q))
             (Cast.cast right-degree) y)
      ∙ L.hom-cup p c j q (fst move-right y)

    source-selected : C.source-decode k p ≡ ≃∙map (M.coordinates∙ k p)
    source-selected = Positive.At.source-selected A m (λ _ → 0ₖ (suc m)) k p

  opaque
    on-first : (x : typ ((Ω^ k) S.X)) (y : fst (πGr (suc j) S.Y))
      → fst decoder (P.product ST.∣ x ∣₂ y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
            (fst left-coordinate ST.∣ x ∣₂) (fst right-coordinate y)
    on-first x y = cong (fst finish) (Original.on-first x y)
      ∙ fixed-left (fst (C.source-decode k p) x) y
      ∙ cong (λ z → Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
           z (fst right-coordinate y))
          (cong ST.∣_∣₂ (funExt⁻ (cong fst source-selected) x))

    product : (x : fst (πGr (suc n) S.X)) (y : fst (πGr (suc j) S.Y))
      → fst decoder (P.product x y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
            (fst left-coordinate x) (fst right-coordinate y)
    product x y = ST.elim
      {B = λ x → fst decoder (P.product x y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
            (fst left-coordinate x) (fst right-coordinate y)}
      (λ _ → ST.isSetPathImplicit) (λ r → on-first r y) x

height-successor : (k q : ℕ) → Mapping.height k (suc q) ≡ suc (Mapping.height k q)
height-successor zero q = refl
height-successor (suc k) q = height-successor k (suc q)

-- A concrete instance exists for EVERY two nonnegative output degrees;
-- the required positive right high degree is computed, not assumed.
module Canonical (A : Type) (n j p q : ℕ) where
  private
    m = Mapping.height (suc j) q
    module Actual = At A m n j p q (sym (height-successor (suc j) q))
  open Actual public using (left-coordinate; right-coordinate; decoder; on-first; product)
