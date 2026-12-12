{-# OPTIONS --safe #-}
module Hopf.StableRecognitionCoordinateArrows where

-- Reindexing an actual arrow is independent of the proofs of its
-- discrete coordinates. The equality of arrow indices is used by path
-- induction; no equality of arbitrary module automorphisms is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates

module Over {ℓ ℓI ℓJ : Level} {R : Ring ℓ} {I : Type ℓI} {K : Type ℓJ}
  (discrete : isSet I) (A : I → LeftModule R ℓ)
  (source target : K → I) (d : (j : K) → LeftModuleHom (A (source j)) (A (target j)))
  (u v : I) where

  arrow : (j : K) → u ≡ source j → v ≡ target j → LeftModuleHom (A u) (A v)
  arrow j p q = compLeftModuleHom (LinearIso.forward (path-iso (cong A p)))
    (compLeftModuleHom (d j) (LinearIso.backward (path-iso (cong A q))))

  independent : (x y : K) → x ≡ y
    → (p : u ≡ source x) (q : v ≡ target x)
    → (p' : u ≡ source y) (q' : v ≡ target y)
    → arrow x p q ≡ arrow y p' q'
  independent x y same p q = J
    (λ y same → (p' : u ≡ source y) (q' : v ≡ target y) → arrow x p q ≡ arrow y p' q')
    (λ p' q' → cong₂ (arrow x) (discrete _ _ p p') (discrete _ _ q q')) same
