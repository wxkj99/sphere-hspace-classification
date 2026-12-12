{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelOrdinaryDegreeTransport where

-- Changing the two cohomological degree expressions changes the actual
-- ordinary decoder by precisely that transport.  The native offset,
-- stage, loop index, and input element are fixed.  Both proofs in the
-- valid Coordinates record remain present throughout the path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; _+_; isSetℕ)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Module using (LeftModule→Group)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Ordinary

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (M a k : ℕ) where
  private
    Source = Pages.Sections.E (typ B) F M zero a k

  Target : ℕ → ℕ → Group ℓ-zero
  Target p q = AbGroup→Group (Cohomology.coHomGr p
    (Cohomology.coHomGr q ℤ/2 (F (pt B))) (typ B))

  coordinate : (p q : ℕ) → (a + zero) + q ≡ M → (k + zero) + (p + q + 3) ≡ M
    → GroupIso (LeftModule→Group Source) (Target p q)
  coordinate p q stage degree = Ordinary.At.ordinary B F connected p q
    (M , record { a = a ; k = k ; stage = stage ; degree = degree })

  module Along (p q p' q' : ℕ) (base-degree : p ≡ p') (fiber-degree : q ≡ q')
    (stage : (a + zero) + q ≡ M) (degree : (k + zero) + (p + q + 3) ≡ M)
    (stage' : (a + zero) + q' ≡ M) (degree' : (k + zero) + (p' + q' + 3) ≡ M) where

    cast : fst (Target p q) → fst (Target p' q')
    cast = transport (λ i → fst (Target (base-degree i) (fiber-degree i)))

    private
      stage-path : PathP (λ i → (a + zero) + fiber-degree i ≡ M) stage stage'
      stage-path = isProp→PathP (λ i → isSetℕ _ _) _ _

      degree-path : PathP
        (λ i → (k + zero) + (base-degree i + fiber-degree i + 3) ≡ M) degree degree'
      degree-path = isProp→PathP (λ i → isSetℕ _ _) _ _

    coordinate-path : PathP (λ i → GroupIso (LeftModule→Group Source)
        (Target (base-degree i) (fiber-degree i)))
      (coordinate p q stage degree) (coordinate p' q' stage' degree')
    coordinate-path i = coordinate (base-degree i) (fiber-degree i) (stage-path i) (degree-path i)

    value : (z : fst Source)
      → Iso.fun (fst (coordinate p' q' stage' degree')) z
        ≡ cast (Iso.fun (fst (coordinate p q stage degree)) z)
    value z = sym (fromPathP (λ i → Iso.fun (fst (coordinate-path i)) z))
