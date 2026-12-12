{-# OPTIONS --safe #-}
module Hopf.StableRecognitionFiniteComparison where

-- The local algebra used by the two-region comparison argument.
-- Kernels and homology below are the actual kernel and image quotient
-- already used by Bott.Algebra.ModuleHomologyWindow. No page, convergence,
-- basis, choice, or spectral-sequence axiom is introduced here.

open import Cubical.Foundations.Prelude hiding (lower; lift)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection
open import Cubical.Relation.Binary
open BinaryRelation using (isEquivRel)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology
open import Bott.Algebra.TwoTermChainComparison
open import Bott.Algebra.ModuleHomologyWindow

Injective : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → (A → B) → Type (ℓ-max ℓ ℓ')
Injective f = ∀ x y → f x ≡ f y → x ≡ y

equiv-injective : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} {f : A → B}
  → isEquiv f → Injective f
equiv-injective e = isEmbedding→Inj (isEquiv→isEmbedding e)

module Boundary {ℓ : Level} {R : Ring ℓ} (C : TwoTerm R) where
  private
    module C = TwoTerm C
    module M = LeftModuleStr (snd C.C₁)
    module N = LeftModuleStr (snd C.C₀)
    module d = IsLeftModuleHom (snd C.differential)
  module H = NativeHomology C

  -- Boundary witnesses need not be propositions. Their relation is an
  -- equivalence relation, so a quotient equality recovers a merely
  -- existing boundary witness, which is all comparison ever consumes.
  equivalence-relation : isEquivRel H.BoundaryRelated
  equivalence-relation .isEquivRel.reflexive x = M.0m ,
    (cong (λ z → N._+_ z x) d.pres0 ∙ N.+IdL x)
  equivalence-relation .isEquivRel.symmetric x y (a , e) = M.- a ,
    (cong (λ z → N._+_ z y) (d.pres- a)
      ∙ cong (N._+_ (N.- (fst C.differential a))) (sym e)
      ∙ N.+Assoc (N.- (fst C.differential a)) (fst C.differential a) x
      ∙ cong (λ z → N._+_ z x) (N.+InvL (fst C.differential a))
      ∙ N.+IdL x)
  equivalence-relation .isEquivRel.transitive x y z (a , e) (b , h) = M._+_ b a ,
    (cong (λ t → N._+_ t x) (d.pres+ b a)
      ∙ sym (N.+Assoc (fst C.differential b) (fst C.differential a) x)
      ∙ cong (N._+_ (fst C.differential b)) e ∙ h)

  equality→boundary : (x y : fst C.C₀)
    → H.class₀ x ≡ H.class₀ y → PT.∥ H.BoundaryRelated x y ∥₁
  equality→boundary x y = Iso.fun (SQ.isEquivRel→TruncIso equivalence-relation x y)

module TwoTermComparison {ℓ : Level} {R : Ring ℓ}
  {C D : TwoTerm R} (f : ChainMap C D) where
  private
    module C = TwoTerm C
    module D = TwoTerm D
    module C₀ = LeftModuleStr (snd C.C₀)
    module D₀ = LeftModuleStr (snd D.C₀)
    module D₀T = GroupTheory (LeftModule→Group D.C₀)
    module f₀ = IsLeftModuleHom (snd (ChainMap.map₀ f))
    f₁ = fst (ChainMap.map₁ f)
    f₀ = fst (ChainMap.map₀ f)
  module HC = NativeHomology C
  module HD = NativeHomology D
  module F = Induced f

  kernel-injective : Injective f₁ → Injective (fst F.H₁-map)
  kernel-injective inj x y p = HC.cycle-path (inj (fst x) (fst y) (cong fst p))

  kernel-surjective : isSurjection f₁ → Injective f₀
    → isSurjection (fst F.H₁-map)
  kernel-surjective sur inj (y , cycle) = PT.rec PT.isPropPropTrunc lift (sur y)
    where
    lift : fiber f₁ y → PT.∥ fiber (fst F.H₁-map) (y , cycle) ∥₁
    lift (x , p) = PT.∣ (x , zero) , HD.cycle-path p ∣₁
      where
      zero : fst C.differential x ≡ C₀.0m
      zero = inj (fst C.differential x) C₀.0m
        (ChainMap.square f x ∙ cong (fst D.differential) p ∙ cycle ∙ sym f₀.pres0)

  quotient-surjective : isSurjection f₀ → isSurjection (fst F.H₀-map)
  quotient-surjective sur = SQ.elimProp (λ _ → PT.isPropPropTrunc) λ y →
    PT.map (λ { (x , p) → HC.class₀ x , cong HD.class₀ p }) (sur y)

  quotient-injective : Injective f₀ → isSurjection f₁
    → Injective (fst F.H₀-map)
  quotient-injective inj sur = SQ.elimProp2
    (λ x y → isPropΠ (λ _ → SQ.squash/ x y)) on-representatives
    where
    lift-boundary : (x y : fst C.C₀)
      → HD.BoundaryRelated (f₀ x) (f₀ y) → HC.class₀ x ≡ HC.class₀ y
    lift-boundary x y (b , e) = PT.rec (SQ.squash/ _ _) lift (sur b)
      where
      lift : fiber f₁ b → HC.class₀ x ≡ HC.class₀ y
      lift (a , p) = SQ.eq/ x y (a , inj (C₀._+_ (fst C.differential a) x) y
        (f₀.pres+ (fst C.differential a) x
          ∙ cong (λ z → D₀._+_ z (f₀ x))
              (ChainMap.square f a ∙ cong (fst D.differential) p)
          ∙ e))

    on-representatives : (x y : fst C.C₀)
      → HD.class₀ (f₀ x) ≡ HD.class₀ (f₀ y) → HC.class₀ x ≡ HC.class₀ y
    on-representatives x y p = PT.rec (SQ.squash/ _ _) (lift-boundary x y)
      (Boundary.equality→boundary D (f₀ x) (f₀ y) p)

  -- Surjectivity descends a right exact row. This is the extra cycle
  -- lifting step required at the unknown bottom-row comparison: lifting
  -- the ambient term alone would not ensure that its lift is a cycle.
  middle-surjective : isSurjection f₁ → isSurjection (fst F.H₀-map)
    → isSurjection f₀
  middle-surjective upper-sur quotient-sur y = PT.rec PT.isPropPropTrunc
    (λ { (x , e) → by-class x e }) (quotient-sur (HD.class₀ y))
    where
    by-relation : (x : fst C.C₀) → HD.BoundaryRelated (f₀ x) y
      → PT.∥ fiber f₀ y ∥₁
    by-relation x (b , e) = PT.map
      (λ { (a , p) → C₀._+_ (fst C.differential a) x ,
        (f₀.pres+ (fst C.differential a) x
          ∙ cong (λ z → D₀._+_ z (f₀ x))
              (ChainMap.square f a ∙ cong (fst D.differential) p)
          ∙ e) }) (upper-sur b)

    by-class : (x : HC.H₀) → fst F.H₀-map x ≡ HD.class₀ y
      → PT.∥ fiber f₀ y ∥₁
    by-class = SQ.elimProp (λ _ → isPropΠ (λ _ → PT.isPropPropTrunc))
      (λ x e → PT.rec PT.isPropPropTrunc (by-relation x)
        (Boundary.equality→boundary D (f₀ x) y e))

  -- This is the bottom-row injectivity step. The kernel lift is a
  -- separate premise, obtained by the finite descent above; an ambient
  -- isomorphism alone cannot replace it.
  middle-injective : Injective f₁ → isSurjection (fst F.H₁-map)
    → Injective (fst F.H₀-map) → Injective f₀
  middle-injective upper-inj kernel-sur quotient-inj x y p =
    PT.rec (C₀.is-set x y) by-relation
      (Boundary.equality→boundary C x y
        (quotient-inj (HC.class₀ x) (HC.class₀ y) (cong HD.class₀ p)))
    where
    by-relation : HC.BoundaryRelated x y → x ≡ y
    by-relation (a , e) = PT.rec (C₀.is-set x y) by-cycle
      (kernel-sur (f₁ a , target-cycle))
      where
      target-cycle : fst D.differential (f₁ a) ≡ D₀.0m
      target-cycle = D₀T.·CancelR (f₀ x)
        (cong (λ z → D₀._+_ z (f₀ x)) (sym (ChainMap.square f a))
          ∙ sym (f₀.pres+ (fst C.differential a) x)
          ∙ cong f₀ e ∙ sym p ∙ sym (D₀.+IdL (f₀ x)))

      by-cycle : fiber (fst F.H₁-map) (f₁ a , target-cycle) → x ≡ y
      by-cycle ((b , zero-b) , q) = sym (C₀.+IdL x)
        ∙ cong (λ z → C₀._+_ z x) (sym zero-a) ∙ e
        where
        zero-a : fst C.differential a ≡ C₀.0m
        zero-a = sym (cong (fst C.differential) (upper-inj b a (cong fst q))) ∙ zero-b

  middle-equivalence : isEquiv f₁ → isSurjection (fst F.H₁-map)
    → isEquiv (fst F.H₀-map) → LeftModuleEquiv C.C₀ D.C₀
  fst (middle-equivalence eq kernel-sur quotient-eq) = f₀ ,
    isEmbedding×isSurjection→isEquiv
      (injEmbedding D₀.is-set
        (middle-injective (equiv-injective eq) kernel-sur (equiv-injective quotient-eq) _ _)
        , middle-surjective (isEquiv→isSurjection eq) (isEquiv→isSurjection quotient-eq))
  snd (middle-equivalence eq kernel-sur quotient-eq) = snd (ChainMap.map₀ f)

  quotient-equivalence : isEquiv f₀ → isSurjection f₁
    → LeftModuleEquiv HC.H₀-module HD.H₀-module
  fst (quotient-equivalence e sur) = fst F.H₀-map , isEmbedding×isSurjection→isEquiv
    (injEmbedding SQ.squash/ (quotient-injective (equiv-injective e) sur _ _)
      , quotient-surjective (isEquiv→isSurjection e))
  snd (quotient-equivalence e sur) = snd F.H₀-map

module WindowComparison {ℓ : Level} {R : Ring ℓ}
  {W V : Window {R = R}} (f : WindowMap W V) where
  module F = InducedWindow f
  private
    module L = TwoTermComparison F.lower-chain
    module B = TwoTermComparison F.boundary-chain
    up = fst (WindowMap.upper-map f)
    center = fst (WindowMap.center-map f)
    down = fst (WindowMap.lower-map f)

  -- The mono region only needs the incoming comparison to be onto.
  -- No property of the outgoing comparison is used in this proof.
  homology-injective : Injective center → isSurjection up
    → Injective (fst F.homology-map)
  homology-injective inj sur = B.quotient-injective (L.kernel-injective inj) sur

  -- The epi region only needs the outgoing comparison to be one-to-one.
  -- Incoming surjectivity is irrelevant to lifting a homology class.
  homology-surjective : isSurjection center → Injective down
    → isSurjection (fst F.homology-map)
  homology-surjective sur inj = B.quotient-surjective (L.kernel-surjective sur inj)

  homology-equivalence : isEquiv center → isSurjection up → Injective down
    → LeftModuleEquiv F.HW.H-module F.HV.H-module
  fst (homology-equivalence eq sur inj) = fst F.homology-map ,
    isEmbedding×isSurjection→isEquiv
      (injEmbedding SQ.squash/ (homology-injective (equiv-injective eq) sur _ _)
        , homology-surjective (isEquiv→isSurjection eq) inj)
  snd (homology-equivalence eq sur inj) = snd F.homology-map
