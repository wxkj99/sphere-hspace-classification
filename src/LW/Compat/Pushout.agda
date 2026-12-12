-- Upstream: aljungstrom/cubical, branch silly_steen (commit date 2026-10-07).
-- Source: Cubical/HITs/Pushout/Base.agda
-- Adapted to our library version.
{-# OPTIONS --safe #-}
module LW.Compat.Pushout where

open import Cubical.Foundations.Prelude

-- relational pushout
module _ {ℓ ℓ' ℓ'' : Level} (A : Type ℓ) (B : Type ℓ') (R : A → B → Type ℓ'') where
  data PushoutR : Type (ℓ-max ℓ (ℓ-max ℓ' ℓ'')) where
    inlR : A → PushoutR
    inrR : B → PushoutR
    pushR : (a : A) (b : B) → R a b → inlR a ≡ inrR b
