{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelNamedCoordinates where

-- Keep named-point coordinate algebra abstract before substituting the
-- large actual geometric page groups.  All three coordinate maps are
-- supplied genuine GroupIso values; no conclusion about a differential
-- or page is assumed here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)

module Through {ℓ : Level} {A B C D : Group ℓ}
  (e : GroupIso A B) (u : GroupIso B C) (f : GroupIso C D) (c : fst C) where
  opaque
    coordinates : GroupIso A D
    coordinates = compGroupIso e (compGroupIso u f)

    point : fst A
    point = Iso.inv (fst e) (Iso.inv (fst u) c)

    point-value : Iso.fun (fst coordinates) point ≡ Iso.fun (fst f) c
    point-value = cong (Iso.fun (fst f))
      (cong (Iso.fun (fst u)) (Iso.sec (fst e) _) ∙ Iso.sec (fst u) c)

    point-ordinary : Iso.fun (fst e) point ≡ Iso.inv (fst u) c
    point-ordinary = Iso.sec (fst e) _
