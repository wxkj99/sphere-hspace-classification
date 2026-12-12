{-# OPTIONS --safe #-}
module Hopf.StableRecognitionQuotientPresentation where

-- A surjective linear map with an actual kernel presentation induces
-- an equivalence from the actual native image quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.LinearMapDifference using (subtract-reassemble)
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology
open import Hopf.StableRecognitionExactCouple
open import Hopf.StableRecognitionFiniteComparison using (Injective)

module Presentation {ℓ : Level} {R : Ring ℓ}
  {A B E : LeftModule R ℓ}
  (b : LeftModuleHom A B) (f : LeftModuleHom B E)
  (exact : ExactAt b f) (onto : isSurjection (fst f)) where
  private
    module B = LeftModuleStr (snd B)
    module E = LeftModuleStr (snd E)
    module f = IsLeftModuleHom (snd f)

  complex : TwoTerm R
  complex .TwoTerm.C₁ = A
  complex .TwoTerm.C₀ = B
  complex .TwoTerm.differential = b

  module Q = NativeHomology complex

  respects : ∀ x y → Q.BoundaryRelated x y → fst f x ≡ fst f y
  respects x y (a , p) = sym (E.+IdL (fst f x))
    ∙ cong (λ z → E._+_ z (fst f x)) (sym (ExactAt.zero exact a))
    ∙ sym (f.pres+ (fst b a) x) ∙ cong (fst f) p

  map : LeftModuleHom Q.H₀-module E
  fst map = SQ.rec E.is-set (fst f) respects
  snd map .IsLeftModuleHom.pres0 = f.pres0
  snd map .IsLeftModuleHom.pres+ = SQ.elimProp2 (λ _ _ → E.is-set _ _) f.pres+
  snd map .IsLeftModuleHom.pres- = SQ.elimProp (λ _ → E.is-set _ _) f.pres-
  snd map .IsLeftModuleHom.pres⋆ r = SQ.elimProp (λ _ → E.is-set _ _) (f.pres⋆ r)

  map-onto : isSurjection (fst map)
  map-onto y = PT.map (λ { (x , p) → Q.class₀ x , p }) (onto y)

  map-injective : Injective (fst map)
  map-injective = SQ.elimProp2 (λ x y → isPropΠ (λ _ → SQ.squash/ x y)) on-classes
    where
    on-classes : ∀ x y → fst f x ≡ fst f y → Q.class₀ x ≡ Q.class₀ y
    on-classes x y same = PT.rec (SQ.squash/ _ _)
      (λ { (a , p) → SQ.eq/ x y (a ,
        cong (λ z → B._+_ z x) p ∙ subtract-reassemble B y x) })
      (ExactAt.preimage exact (B._+_ y (B.- x))
        (f.pres+ y (B.- x)
          ∙ cong (E._+_ (fst f y)) (f.pres- x ∙ cong E.-_ same)
          ∙ E.+InvR (fst f y)))

  equivalence : LeftModuleEquiv Q.H₀-module E
  fst equivalence = fst map , isEmbedding×isSurjection→isEquiv
    (injEmbedding E.is-set (map-injective _ _) , map-onto)
  snd equivalence = snd map

  on-class : ∀ x → fst map (Q.class₀ x) ≡ fst f x
  on-class x = refl
