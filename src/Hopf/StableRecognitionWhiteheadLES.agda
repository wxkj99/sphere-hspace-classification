{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLES where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; isInIm)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.Homotopy.Group.LES as LES
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLayers as Layers

-- πGr n X is π_(n+1)(X).  All three maps below belong to the actual
-- fiber sequence of the actual section-tower transition.  In particular
-- no exactness record is supplied as an assumption.
module Sections (B : Type) (F : B → Type) (M a : ℕ) where
  module T = Tower.Sections B F M
  module L = Layers.Sections B F M a

  upper : Pointed₀
  upper = T.Stage (suc a) , T.point (suc a)

  lower-stage : Pointed₀
  lower-stage = T.Stage a , T.point a

  layer : Pointed₀
  layer = L.Layer , L.layer-point

  transition : upper →∙ lower-stage
  transition = T.transition a , refl

  projection : layer →∙ upper
  projection = fst , refl

  module Actual = LES.πLES transition

  upper-group : ℕ → Group ℓ-zero
  upper-group n = πGr n upper

  lower-group : ℕ → Group ℓ-zero
  lower-group n = πGr n lower-stage

  layer-group : ℕ → Group ℓ-zero
  layer-group n = πGr n layer

  include : (n : ℕ) → GroupHom (layer-group n) (upper-group n)
  include = Actual.fib→A

  descend : (n : ℕ) → GroupHom (upper-group n) (lower-group n)
  descend = Actual.A→B

  boundary : (n : ℕ) → GroupHom (lower-group (suc n)) (layer-group n)
  boundary = Actual.B→fib

  -- Normalization of the maps is fixed, not just their isomorphism type.
  descend-is-transition : (n : ℕ) → fst (descend n) ≡ fst (πHom n transition)
  descend-is-transition n = refl

  include-is-projection : (n : ℕ) → fst (include n) ≡ fst (πHom n projection)
  include-is-projection n = cong ST.map
    (cong fst (LES.Ω^fibf→A≡ (suc n) transition))

  kernel-descend-to-image-include : (n : ℕ) (x : fst (upper-group n))
    → isInKer (descend n) x → isInIm (include n) x
  kernel-descend-to-image-include = Actual.Ker-A→B⊂Im-fib→A

  image-include-to-kernel-descend : (n : ℕ) (x : fst (upper-group n))
    → isInIm (include n) x → isInKer (descend n) x
  image-include-to-kernel-descend = Actual.Im-fib→A⊂Ker-A→B

  kernel-include-to-image-boundary : (n : ℕ) (x : fst (layer-group n))
    → isInKer (include n) x → isInIm (boundary n) x
  kernel-include-to-image-boundary = Actual.Ker-fib→A⊂Im-B→fib

  image-boundary-to-kernel-include : (n : ℕ) (x : fst (layer-group n))
    → isInIm (boundary n) x → isInKer (include n) x
  image-boundary-to-kernel-include = Actual.Im-B→fib⊂Ker-fib→A

  kernel-boundary-to-image-descend : (n : ℕ) (x : fst (lower-group (suc n)))
    → isInKer (boundary n) x → isInIm (descend (suc n)) x
  kernel-boundary-to-image-descend = Actual.Ker-B→fib⊂Im-A→B

  image-descend-to-kernel-boundary : (n : ℕ) (x : fst (lower-group (suc n)))
    → isInIm (descend (suc n)) x → isInKer (boundary n) x
  image-descend-to-kernel-boundary = Actual.Im-A→B⊂Ker-B→fib
