{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadConvergence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (idGroupHom; compGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^≃∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; hLevΩ+)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.BoundedKunnethHomotopyGroups as Vanishing
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionWhiteheadLES as LES
import Hopf.StableRecognitionWhiteheadCoefficients as Coefficients
import Hopf.StableRecognitionMappingCoefficients as Mapping

-- This covers the boundary degree too: a type at h-level a+1 has
-- vanishing pi_(n+1) as soon as a <= n+1.  At the boundary its loop
-- type is a proposition, and the specified point contracts it.
above-layer : (a n : ℕ) (X : Pointed₀)
  → isOfHLevel (suc a) (typ X) → a ≤ suc n
  → isContr (π (suc n) X)
above-layer a n X truncated bound = ST.isContr→isContrSetTrunc
  (pt ((Ω^ suc n) X) , λ z → loop-prop (pt ((Ω^ suc n) X)) z)
  where
  loop-prop : isProp (typ ((Ω^ suc n) X))
  loop-prop = hLevΩ+ 1 (suc n)
    (subst (λ h → isOfHLevel h (typ X)) (sym (+-comm (suc n) 1))
      (Vanishing.raise (suc-≤-suc bound) truncated))

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module T = Tower.Sections B F M

  stage∙ : ℕ → Pointed₀
  stage∙ a = T.Stage a , T.point a

  groups : (n a : ℕ) → Group ℓ-zero
  groups n a = πGr n (stage∙ a)

  layer-vanishes : (a n : ℕ) → a ≤ suc n
    → isContr (π (suc n)
      (Layers.Sections.Layer B F M a , Layers.Sections.layer-point B F M a))
  layer-vanishes a n = above-layer a n _
    (Layers.Sections.layer-truncated B F M a)

  -- The morphism in this isomorphism is precisely the LES transition.
  -- Only the already proved truncation of the actual layer is used.
  transition-iso : (a k : ℕ) → a ≤ suc k
    → GroupIso (groups (suc k) (suc a)) (groups (suc k) a)
  transition-iso a k bound = Coefficients.exact-groupIso
    (L.include (suc k)) (L.descend (suc k)) (L.boundary k)
    (L.kernel-descend-to-image-include (suc k))
    (L.kernel-boundary-to-image-descend k)
    (layer-vanishes a (suc k) (≤-trans bound ≤-sucℕ))
    (layer-vanishes a k bound)
    where
    module L = LES.Sections B F M a

  down : (n a : ℕ) → GroupHom (groups n a) (groups n zero)
  down n zero = idGroupHom
  down n (suc a) = compGroupHom (LES.Sections.descend B F M a n) (down n a)

  down-isEquiv : (k a : ℕ) → a ≤ suc (suc k)
    → isEquiv (fst (down (suc k) a))
  down-isEquiv k zero bound = snd (idEquiv _)
  down-isEquiv k (suc a) bound = snd (compEquiv
    (isoToEquiv (fst (transition-iso a k (pred-≤-pred bound))))
    (fst (down (suc k) a) ,
      down-isEquiv k a (≤-trans (pred-≤-pred bound) ≤-sucℕ)))

  -- In particular T_k -> T_0 is an equivalence on pi_k, k >= 2.
  -- Hence the starting image in the finite abutment filtration is full.
  starting-image : (k : ℕ)
    → isEquiv (fst (down (suc k) (suc (suc k))))
  starting-image k = down-isEquiv k (suc (suc k)) ≤-refl

  terminal-groups : (n : ℕ) → isContr (π n (stage∙ (suc M)))
  terminal-groups n = ST.isContr→isContrSetTrunc
    (hLevΩ+ zero n (isOfHLevelPlus n T.terminal))

  initial∙ : stage∙ zero ≃∙ Mapping.Mapping (Σ B F) M
  initial∙ = T.initial , refl

-- The actual abutment at the bottom of the tower, with the selected EM
-- loop coordinates.  The higher-page associated-graded identification
-- is a separate derived-couple theorem, not assumed by this module.
module Abutment (B : Type) (F : B → Type) (k q : ℕ) where
  module S = Sections B F (Mapping.height k q)

  coordinates : Iso (π k (S.stage∙ zero)) (E.coHom q ℤ/2 (Σ B F))
  coordinates = compIso
    (ST.setTruncIso (equivToIso (fst (Ω^≃∙ k S.initial∙))))
    (Mapping.At.coordinates (Σ B F) k q)

