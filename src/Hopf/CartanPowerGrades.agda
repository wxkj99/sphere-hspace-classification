{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanPowerGrades where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH)
open import Hopf.CartanCoefficientGrades using (module Gr)
open import Hopf.GeometricAdemExtension using (plus)

opaque
  map-path : ∀ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') (f : A → B) (a b : A)
    → a ≡ b → f a ≡ f b
  map-path A B f a b p t = f (p t)

-- Make the graded argument before instantiating the particular cup
-- expressions. This keeps their large representatives opaque.
module Addition (Z : Type) where
  module B = Gr Z
  opaque
    combine : ∀ i j n (a b : H i Z) (c d : H j Z) (x : H n Z)
      → B.tag i a B.• B.tag n x ≡ B.tag j c
      → B.tag i b B.• B.tag n x ≡ B.tag j d
      → B.tag i (plus i a b) B.• B.tag n x ≡ B.tag j (plus j c d)
    combine i j n a b c d x l r = cong (B.tag (i +' n))
      (Cup.distrR⌣ {G'' = ℤ/2Ring} i n a b x)
      ∙ combine-tag (cong fst l) (cupH i n a x) (cupH i n b x) c d l r
      where
      combine-tag : ∀ {i j} (p : i ≡ j) (a b : H i Z) (c d : H j Z)
        → B.tag i a ≡ B.tag j c → B.tag i b ≡ B.tag j d
        → B.tag i (plus i a b) ≡ B.tag j (plus j c d)
      combine-tag p a b c d l r =
        (λ t → B.tag (p t) (plus (p t) (subst-filler (λ j → H j Z) p a t) (subst-filler (λ j → H j Z) p b t)))
        ∙ cong (B.tag _) (cong₂ (plus _) (B.read-grade p l) (B.read-grade p r))

    congruent-product : ∀ i n (a b : H i Z) (x : H n Z)
      → a ≡ b → B.tag i a B.• B.tag n x ≡ B.tag i b B.• B.tag n x
    congruent-product i n a b x p t = B.tag i (p t) B.• B.tag n x
