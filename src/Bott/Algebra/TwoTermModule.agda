{-# OPTIONS --safe --cubical #-}
module Bott.Algebra.TwoTermModule where

-- Minimal module-level complexes.  Cubical's ChainComplex has AbGroup,
-- not module, terms.  No derived functor or Tor is defined in this file.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private variable ℓ : Level

module Regular (R : CommRing ℓ) where
  private module R = CommRingStr (snd R)

  moduleStr : LeftModuleStr (CommRing→Ring R) (fst R)
  moduleStr .LeftModuleStr.0m = R.0r
  moduleStr .LeftModuleStr._+_ = R._+_
  moduleStr .LeftModuleStr.-_ = R.-_
  moduleStr .LeftModuleStr._⋆_ = R._·_
  moduleStr .LeftModuleStr.isLeftModule = makeIsLeftModule
    R.is-set R.+Assoc R.+IdR R.+InvR R.+Comm
    (λ a b c → sym (R.·Assoc a b c)) R.·DistR+ R.·DistL+ R.·IdL

  regular : LeftModule (CommRing→Ring R) ℓ
  regular = fst R , moduleStr

  -- An explicit coefficient coordinate system, including both linear maps.
  -- Unlike a dimension assertion, this is an actual rank-one basis.
  basis : fst regular
  basis = R.1r

  coordinates : LeftModuleHom regular regular
  coordinates = idLeftModuleHom regular

  fromCoordinates : LeftModuleHom regular regular
  fromCoordinates = idLeftModuleHom regular

  reconstruct : (a : fst R) → R._·_ a basis ≡ fst fromCoordinates a
  reconstruct = R.·IdR

  coordinate-left-inverse : (a : fst R)
    → fst coordinates (fst fromCoordinates a) ≡ a
  coordinate-left-inverse a = refl

  coordinate-right-inverse : (x : fst regular)
    → fst fromCoordinates (fst coordinates x) ≡ x
  coordinate-right-inverse x = refl

module _ {R : CommRing ℓ} (N : LeftModule (CommRing→Ring R) ℓ) where
  private
    module R = CommRingStr (snd R)
    module N = LeftModuleStr (snd N)
    module T = ModuleTheory (CommRing→Ring R) N

  fromElement : fst N → LeftModuleHom (Regular.regular R) N
  fst (fromElement v) a = N._⋆_ a v
  snd (fromElement v) .IsLeftModuleHom.pres0 = T.⋆AnnihilL v
  snd (fromElement v) .IsLeftModuleHom.pres+ a b = N.⋆DistL+ a b v
  snd (fromElement v) .IsLeftModuleHom.pres- a =
    IsGroupHom.presinv additive a
    where
    additive : IsGroupHom
      (snd (Ring→Group (CommRing→Ring R))) (λ a → N._⋆_ a v)
      (snd (LeftModule→Group N))
    additive = makeIsGroupHom (λ a b → N.⋆DistL+ a b v)
  snd (fromElement v) .IsLeftModuleHom.pres⋆ a b = N.⋆Assoc a b v

  fromElement-at-one : (v : fst N) → fst (fromElement v) R.1r ≡ v
  fromElement-at-one = N.⋆IdL

  linear-from-one : (f : LeftModuleHom (Regular.regular R) N)
    → (a : fst R) → fst f a ≡ N._⋆_ a (fst f R.1r)
  linear-from-one f a =
    cong (fst f) (sym (R.·IdR a)) ∙ IsLeftModuleHom.pres⋆ (snd f) a R.1r

module _ {S : Ring ℓ} {M N : LeftModule S ℓ} where
  isPropModuleHom : (f : fst M → fst N)
    → isProp (IsLeftModuleHom (snd M) f (snd N))
  isPropModuleHom f h k i .IsLeftModuleHom.pres0 =
    LeftModuleStr.is-set (snd N) _ _ (IsLeftModuleHom.pres0 h) (IsLeftModuleHom.pres0 k) i
  isPropModuleHom f h k i .IsLeftModuleHom.pres+ x y =
    LeftModuleStr.is-set (snd N) _ _ (IsLeftModuleHom.pres+ h x y) (IsLeftModuleHom.pres+ k x y) i
  isPropModuleHom f h k i .IsLeftModuleHom.pres- x =
    LeftModuleStr.is-set (snd N) _ _ (IsLeftModuleHom.pres- h x) (IsLeftModuleHom.pres- k x) i
  isPropModuleHom f h k i .IsLeftModuleHom.pres⋆ a x =
    LeftModuleStr.is-set (snd N) _ _ (IsLeftModuleHom.pres⋆ h a x) (IsLeftModuleHom.pres⋆ k a x) i

  moduleHomPath : {f g : LeftModuleHom M N}
    → ((x : fst M) → fst f x ≡ fst g x) → f ≡ g
  moduleHomPath h = Σ≡Prop isPropModuleHom (funExt h)

module Restrict {A K : CommRing ℓ} (ε : CommRingHom A K) where
  private
    module A = CommRingStr (snd A)
    module K = CommRingStr (snd K)
    module ε = IsCommRingHom (snd ε)

  restrict : LeftModule (CommRing→Ring K) ℓ
    → LeftModule (CommRing→Ring A) ℓ
  fst (restrict N) = fst N
  snd (restrict N) .LeftModuleStr.0m = LeftModuleStr.0m (snd N)
  snd (restrict N) .LeftModuleStr._+_ = LeftModuleStr._+_ (snd N)
  snd (restrict N) .LeftModuleStr.-_ = LeftModuleStr.-_ (snd N)
  snd (restrict N) .LeftModuleStr._⋆_ a x = LeftModuleStr._⋆_ (snd N) (fst ε a) x
  snd (restrict N) .LeftModuleStr.isLeftModule .IsLeftModule.+IsAbGroup =
    LeftModuleStr.+IsAbGroup (snd N)
  snd (restrict N) .LeftModuleStr.isLeftModule .IsLeftModule.⋆Assoc a b x =
    cong (λ z → LeftModuleStr._⋆_ (snd N) z x) (ε.pres· a b)
    ∙ LeftModuleStr.⋆Assoc (snd N) (fst ε a) (fst ε b) x
  snd (restrict N) .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistR+ a x y =
    LeftModuleStr.⋆DistR+ (snd N) (fst ε a) x y
  snd (restrict N) .LeftModuleStr.isLeftModule .IsLeftModule.⋆DistL+ a b x =
    cong (λ z → LeftModuleStr._⋆_ (snd N) z x) (ε.pres+ a b)
    ∙ LeftModuleStr.⋆DistL+ (snd N) (fst ε a) (fst ε b) x
  snd (restrict N) .LeftModuleStr.isLeftModule .IsLeftModule.⋆IdL x =
    cong (λ z → LeftModuleStr._⋆_ (snd N) z x) ε.pres1
    ∙ LeftModuleStr.⋆IdL (snd N) x

-- Only C₁ and C₀ are nonzero; all higher terms are specified to be zero
-- by the meaning of this structure, not arbitrary missing chain data.
record TwoTerm (R : Ring ℓ) : Type (ℓ-suc ℓ) where
  field
    C₁ C₀ : LeftModule R ℓ
    differential : LeftModuleHom C₁ C₀

record AugmentedTwoTerm (R : Ring ℓ) : Type (ℓ-suc ℓ) where
  field
    complex : TwoTerm R
    target : LeftModule R ℓ
    augmentation : LeftModuleHom (TwoTerm.C₀ complex) target
    composite-zero : (x : fst (TwoTerm.C₁ complex))
      → fst augmentation (fst (TwoTerm.differential complex) x)
        ≡ LeftModuleStr.0m (snd target)

-- Exactness is proved data about the actual maps, not a Tor conclusion.
record ExactAugmented {R : Ring ℓ} (C : AugmentedTwoTerm R) : Type ℓ where
  open AugmentedTwoTerm C
  open TwoTerm complex
  field
    injective : (x y : fst C₁)
      → fst differential x ≡ fst differential y → x ≡ y
    kernel-unique-preimage : (x : fst C₀)
      → fst augmentation x ≡ LeftModuleStr.0m (snd target)
      → isContr (Σ[ y ∈ fst C₁ ] fst differential y ≡ x)
    augmentation-section : fst target → fst C₀
    section-law : (z : fst target) → fst augmentation (augmentation-section z) ≡ z
