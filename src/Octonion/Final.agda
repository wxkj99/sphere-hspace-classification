{-# OPTIONS --cubical --safe --guardedness #-}
{-# OPTIONS --cubical --safe #-}
{-
  The H-space structure on S⁷ and the octonionic Hopf fibration,
  from the uniform quaternionic multiplication on S³' = Q 0 0,
  relative to ONE remaining hypothesis: associativity of S³'.
-}
module Octonion.Final where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)

open import Quaternion.Instance using (S³' ; _⋆_ ; one ; µ-lUnit ; µ-rUnit)
open import Quaternion.Sphere using (joinIso ; ΩK2IsoS¹)
open import Quaternion.Q0 using (isEquiv-lmul ; isEquiv-rmul)
open import Octonion.Double hiding (joinIso)

ψS³ : S³' ≃ S₊ 3
ψS³ = isoToEquiv (compIso (joinIso ΩK2IsoS¹ ΩK2IsoS¹) (IsoSphereJoin 1 1))

AssocS³ : Type
AssocS³ = (x y z : S³') → (x ⋆ y) ⋆ z ≡ x ⋆ (y ⋆ z)

module S7 (assoc : AssocS³) =
  Octonionic S³' one _⋆_ µ-lUnit µ-rUnit assoc isEquiv-lmul isEquiv-rmul ψS³
