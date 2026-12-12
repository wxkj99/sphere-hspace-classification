{-# OPTIONS --safe --cubical #-}
module Bott.Algebra.TwoTermNativeHomology where

-- Native module structures on exactly TwoTermHomology's kernel and
-- image quotient, for an arbitrary differential, not just the zero map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.TwoTermModule
import Bott.Algebra.TwoTermHomology as Existing

module NativeHomology {ℓ : Level} {R : Ring ℓ} (C : TwoTerm R) where
  open TwoTerm C
  module H = Existing.Homology C
  open H using (H₁; H₀; BoundaryRelated; class₀) public
  private
    module M = LeftModuleStr (snd C₁)
    module N = LeftModuleStr (snd C₀)
    module d = IsLeftModuleHom (snd differential)
    module NT = ModuleTheory R C₀

  H₁-set : isSet H₁
  H₁-set = isSetΣSndProp M.is-set (λ _ → N.is-set _ _)

  cycle-path : {x y : H₁} → fst x ≡ fst y → x ≡ y
  cycle-path = Σ≡Prop (λ _ → N.is-set _ _)

  cycle-zero : H₁
  cycle-zero = M.0m , d.pres0

  cycle-add : H₁ → H₁ → H₁
  cycle-add (x , px) (y , py) = M._+_ x y ,
    (d.pres+ x y ∙ cong₂ N._+_ px py ∙ N.+IdR N.0m)

  cycle-neg : H₁ → H₁
  cycle-neg (x , px) = M.- x ,
    (d.pres- x ∙ cong N.-_ px ∙ GroupTheory.inv1g (LeftModule→Group C₀))

  cycle-scale : fst R → H₁ → H₁
  cycle-scale a (x , px) = M._⋆_ a x ,
    (d.pres⋆ a x ∙ cong (N._⋆_ a) px ∙ NT.⋆AnnihilR a)

  H₁-module : LeftModule R ℓ
  fst H₁-module = H₁
  snd H₁-module .LeftModuleStr.0m = cycle-zero
  snd H₁-module .LeftModuleStr._+_ = cycle-add
  snd H₁-module .LeftModuleStr.-_ = cycle-neg
  snd H₁-module .LeftModuleStr._⋆_ = cycle-scale
  snd H₁-module .LeftModuleStr.isLeftModule = makeIsLeftModule H₁-set
    (λ x y z → cycle-path (M.+Assoc (fst x) (fst y) (fst z)))
    (λ x → cycle-path (M.+IdR (fst x)))
    (λ x → cycle-path (M.+InvR (fst x)))
    (λ x y → cycle-path (M.+Comm (fst x) (fst y)))
    (λ a b x → cycle-path (M.⋆Assoc a b (fst x)))
    (λ a x y → cycle-path (M.⋆DistR+ a (fst x) (fst y)))
    (λ a b x → cycle-path (M.⋆DistL+ a b (fst x)))
    (λ x → cycle-path (M.⋆IdL (fst x)))

  cycle-inclusion : LeftModuleHom H₁-module C₁
  fst cycle-inclusion = fst
  snd cycle-inclusion .IsLeftModuleHom.pres0 = refl
  snd cycle-inclusion .IsLeftModuleHom.pres+ x y = refl
  snd cycle-inclusion .IsLeftModuleHom.pres- x = refl
  snd cycle-inclusion .IsLeftModuleHom.pres⋆ a x = refl

  translate-boundary : (x y z : fst C₀) → BoundaryRelated x y
    → BoundaryRelated (N._+_ x z) (N._+_ y z)
  translate-boundary x y z (a , e) = a ,
    (N.+Assoc (fst differential a) x z ∙ cong (λ t → N._+_ t z) e)

  negate-boundary : (x y : fst C₀) → BoundaryRelated x y
    → BoundaryRelated (N.- x) (N.- y)
  negate-boundary x y (a , e) = M.- a ,
    (cong (λ t → N._+_ t (N.- x)) (d.pres- a)
      ∙ sym (AbGroupTheory.invDistrAb (LeftModule→AbGroup C₀) (fst differential a) x)
      ∙ cong N.-_ e)

  scale-boundary : (r : fst R) (x y : fst C₀) → BoundaryRelated x y
    → BoundaryRelated (N._⋆_ r x) (N._⋆_ r y)
  scale-boundary r x y (a , e) = M._⋆_ r a ,
    (cong (λ t → N._+_ t (N._⋆_ r x)) (d.pres⋆ r a)
      ∙ sym (N.⋆DistR+ r (fst differential a) x)
      ∙ cong (N._⋆_ r) e)

  quotient-add : H₀ → H₀ → H₀
  quotient-add = SQ.rec2 SQ.squash/ (λ x y → class₀ (N._+_ x y))
    (λ x y z r → SQ.eq/ _ _ (translate-boundary x y z r))
    (λ x y z r → cong class₀ (N.+Comm x y)
      ∙ SQ.eq/ _ _ (translate-boundary y z x r)
      ∙ cong class₀ (N.+Comm z x))

  quotient-neg : H₀ → H₀
  quotient-neg = SQ.rec SQ.squash/ (λ x → class₀ (N.- x))
    (λ x y r → SQ.eq/ _ _ (negate-boundary x y r))

  quotient-scale : fst R → H₀ → H₀
  quotient-scale a = SQ.rec SQ.squash/ (λ x → class₀ (N._⋆_ a x))
    (λ x y r → SQ.eq/ _ _ (scale-boundary a x y r))

  H₀-module : LeftModule R ℓ
  fst H₀-module = H₀
  snd H₀-module .LeftModuleStr.0m = class₀ N.0m
  snd H₀-module .LeftModuleStr._+_ = quotient-add
  snd H₀-module .LeftModuleStr.-_ = quotient-neg
  snd H₀-module .LeftModuleStr._⋆_ = quotient-scale
  snd H₀-module .LeftModuleStr.isLeftModule = makeIsLeftModule SQ.squash/
    (SQ.elimProp3 (λ _ _ _ → SQ.squash/ _ _)
      (λ x y z → cong class₀ (N.+Assoc x y z)))
    (SQ.elimProp (λ _ → SQ.squash/ _ _) (λ x → cong class₀ (N.+IdR x)))
    (SQ.elimProp (λ _ → SQ.squash/ _ _) (λ x → cong class₀ (N.+InvR x)))
    (SQ.elimProp2 (λ _ _ → SQ.squash/ _ _)
      (λ x y → cong class₀ (N.+Comm x y)))
    (λ a b → SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong class₀ (N.⋆Assoc a b x)))
    (λ a → SQ.elimProp2 (λ _ _ → SQ.squash/ _ _)
      (λ x y → cong class₀ (N.⋆DistR+ a x y)))
    (λ a b → SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong class₀ (N.⋆DistL+ a b x)))
    (SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong class₀ (N.⋆IdL x)))

  class-map : LeftModuleHom C₀ H₀-module
  fst class-map = class₀
  snd class-map .IsLeftModuleHom.pres0 = refl
  snd class-map .IsLeftModuleHom.pres+ x y = refl
  snd class-map .IsLeftModuleHom.pres- x = refl
  snd class-map .IsLeftModuleHom.pres⋆ a x = refl
