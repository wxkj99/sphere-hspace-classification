{-# OPTIONS --cubical --safe #-}
-- the fibre of the uniform construction over the base point is S³
module Quaternion.Sphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.HITs.S1
open import Cubical.HITs.S3
open import Cubical.HITs.Join
open import Cubical.HITs.Truncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties
open import Cubical.ZCohomology.GroupStructure

open import Quaternion.Diamond
open import Quaternion.Instance

joinIso : ∀ {ℓ ℓ' ℓ'' ℓ'''} {A : Type ℓ} {C : Type ℓ'} {A' : Type ℓ''} {C' : Type ℓ'''}
        → Iso A A' → Iso C C' → Iso (join A C) (join A' C')
Iso.fun (joinIso f h) = jmap (Iso.fun f) (Iso.fun h)
Iso.inv (joinIso f h) = jmap (Iso.inv f) (Iso.inv h)
Iso.sec (joinIso f h) (inl a) = cong inl (Iso.sec f a)
Iso.sec (joinIso f h) (inr c) = cong inr (Iso.sec h c)
Iso.sec (joinIso f h) (push a c i) t = push (Iso.sec f a t) (Iso.sec h c t) i
Iso.ret (joinIso f h) (inl a) = cong inl (Iso.ret f a)
Iso.ret (joinIso f h) (inr c) = cong inr (Iso.ret h c)
Iso.ret (joinIso f h) (push a c i) t = push (Iso.ret f a t) (Iso.ret h c t) i

ΩK2IsoS¹ : Iso (Path K2 (0ₖ 2) (0ₖ 2)) S¹
ΩK2IsoS¹ = compIso (invIso (Iso-Kn-ΩKn+1 1)) (truncIdempotentIso 3 isGroupoidS¹)

joinS¹S¹IsoS³ : Iso (join S¹ S¹) S³
Iso.fun joinS¹S¹IsoS³ = joinS¹S¹→S³
Iso.inv joinS¹S¹IsoS³ = S³→joinS¹S¹
Iso.sec joinS¹S¹IsoS³ = S³→joinS¹S¹→S³
Iso.ret joinS¹S¹IsoS³ = joinS¹S¹→S³→joinS¹S¹

S³'≃S³ : S³' ≃ S³
S³'≃S³ = isoToEquiv (compIso (joinIso ΩK2IsoS¹ ΩK2IsoS¹) joinS¹S¹IsoS³)
