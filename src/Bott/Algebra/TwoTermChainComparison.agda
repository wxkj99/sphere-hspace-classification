{-# OPTIONS --safe --cubical #-}
module Bott.Algebra.TwoTermChainComparison where

-- Bounded chain comparison on the existing actual H1 kernel / H0 image
-- quotient. No assertion about comparison of arbitrary resolutions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology

module _ {ℓ : Level} {R : Ring ℓ} where
  record ChainMap (C D : TwoTerm R) : Type ℓ where
    private
      module C = TwoTerm C
      module D = TwoTerm D
    field
      map₁ : LeftModuleHom C.C₁ D.C₁
      map₀ : LeftModuleHom C.C₀ D.C₀
      square : (x : fst C.C₁)
        → fst map₀ (fst C.differential x) ≡ fst D.differential (fst map₁ x)

  identity-chain : (C : TwoTerm R) → ChainMap C C
  identity-chain C .ChainMap.map₁ = idLeftModuleHom (TwoTerm.C₁ C)
  identity-chain C .ChainMap.map₀ = idLeftModuleHom (TwoTerm.C₀ C)
  identity-chain C .ChainMap.square x = refl

  compose-chain : {C D E : TwoTerm R} → ChainMap C D → ChainMap D E → ChainMap C E
  compose-chain f g .ChainMap.map₁ = compLeftModuleHom (ChainMap.map₁ f) (ChainMap.map₁ g)
  compose-chain f g .ChainMap.map₀ = compLeftModuleHom (ChainMap.map₀ f) (ChainMap.map₀ g)
  compose-chain f g .ChainMap.square x =
    cong (fst (ChainMap.map₀ g)) (ChainMap.square f x)
    ∙ ChainMap.square g (fst (ChainMap.map₁ f) x)

  -- F-G = d h + h d in the only two nonzero degrees. We state
  -- F = (boundary term) + G, so no subtraction convention is hidden.
  record ChainHomotopy {C D : TwoTerm R} (f g : ChainMap C D) : Type ℓ where
    private
      module C = TwoTerm C
      module D = TwoTerm D
      module D₁ = LeftModuleStr (snd D.C₁)
      module D₀ = LeftModuleStr (snd D.C₀)
    field
      homotopy : LeftModuleHom C.C₀ D.C₁
      degree₁ : (x : fst C.C₁) → fst (ChainMap.map₁ f) x
        ≡ D₁._+_ (fst homotopy (fst C.differential x)) (fst (ChainMap.map₁ g) x)
      degree₀ : (x : fst C.C₀) → fst (ChainMap.map₀ f) x
        ≡ D₀._+_ (fst D.differential (fst homotopy x)) (fst (ChainMap.map₀ g) x)

  record ChainHomotopyEquivalence (C D : TwoTerm R) : Type ℓ where
    field
      forward : ChainMap C D
      backward : ChainMap D C
      retraction : ChainHomotopy (compose-chain forward backward) (identity-chain C)
      section-homotopy : ChainHomotopy (compose-chain backward forward) (identity-chain D)

  module Induced {C D : TwoTerm R} (f : ChainMap C D) where
    module HC = NativeHomology C
    module HD = NativeHomology D
    private
      module C = TwoTerm C
      module D = TwoTerm D
      module D₀ = LeftModuleStr (snd D.C₀)
      module f₁ = IsLeftModuleHom (snd (ChainMap.map₁ f))
      module f₀ = IsLeftModuleHom (snd (ChainMap.map₀ f))

    on-cycle : HC.H₁ → HD.H₁
    on-cycle (x , p) = fst (ChainMap.map₁ f) x ,
      (sym (ChainMap.square f x) ∙ cong (fst (ChainMap.map₀ f)) p ∙ f₀.pres0)

    H₁-map : LeftModuleHom HC.H₁-module HD.H₁-module
    fst H₁-map = on-cycle
    snd H₁-map .IsLeftModuleHom.pres0 = HD.cycle-path f₁.pres0
    snd H₁-map .IsLeftModuleHom.pres+ x y = HD.cycle-path (f₁.pres+ (fst x) (fst y))
    snd H₁-map .IsLeftModuleHom.pres- x = HD.cycle-path (f₁.pres- (fst x))
    snd H₁-map .IsLeftModuleHom.pres⋆ a x = HD.cycle-path (f₁.pres⋆ a (fst x))

    on-boundary : (x y : fst C.C₀) → HC.BoundaryRelated x y
      → HD.BoundaryRelated (fst (ChainMap.map₀ f) x) (fst (ChainMap.map₀ f) y)
    on-boundary x y (a , e) = fst (ChainMap.map₁ f) a ,
      (cong (λ z → D₀._+_ z (fst (ChainMap.map₀ f) x)) (sym (ChainMap.square f a))
        ∙ sym (f₀.pres+ (fst C.differential a) x)
        ∙ cong (fst (ChainMap.map₀ f)) e)

    on-quotient : HC.H₀ → HD.H₀
    on-quotient = SQ.rec SQ.squash/ (λ x → HD.class₀ (fst (ChainMap.map₀ f) x))
      (λ x y r → SQ.eq/ _ _ (on-boundary x y r))

    H₀-map : LeftModuleHom HC.H₀-module HD.H₀-module
    fst H₀-map = on-quotient
    snd H₀-map .IsLeftModuleHom.pres0 = cong HD.class₀ f₀.pres0
    snd H₀-map .IsLeftModuleHom.pres+ = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _)
      (λ x y → cong HD.class₀ (f₀.pres+ x y))
    snd H₀-map .IsLeftModuleHom.pres- = SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong HD.class₀ (f₀.pres- x))
    snd H₀-map .IsLeftModuleHom.pres⋆ a = SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong HD.class₀ (f₀.pres⋆ a x))

    cycle-computation : (x : HC.H₁)
      → fst (fst H₁-map x) ≡ fst (ChainMap.map₁ f) (fst x)
    cycle-computation x = refl

    class-computation : (x : fst C.C₀)
      → fst H₀-map (HC.class₀ x) ≡ HD.class₀ (fst (ChainMap.map₀ f) x)
    class-computation x = refl

  H₁-identity : (C : TwoTerm R)
    → Induced.H₁-map (identity-chain C) ≡ idLeftModuleHom (NativeHomology.H₁-module C)
  H₁-identity C = moduleHomPath (λ x → NativeHomology.cycle-path C refl)

  H₀-identity : (C : TwoTerm R)
    → Induced.H₀-map (identity-chain C) ≡ idLeftModuleHom (NativeHomology.H₀-module C)
  H₀-identity C = moduleHomPath (SQ.elimProp (λ _ → SQ.squash/ _ _) (λ _ → refl))

  H₁-composition : {C D E : TwoTerm R} (f : ChainMap C D) (g : ChainMap D E)
    → Induced.H₁-map (compose-chain f g)
      ≡ compLeftModuleHom (Induced.H₁-map f) (Induced.H₁-map g)
  H₁-composition {E = E} f g = moduleHomPath (λ x → NativeHomology.cycle-path E refl)

  H₀-composition : {C D E : TwoTerm R} (f : ChainMap C D) (g : ChainMap D E)
    → Induced.H₀-map (compose-chain f g)
      ≡ compLeftModuleHom (Induced.H₀-map f) (Induced.H₀-map g)
  H₀-composition f g = moduleHomPath (SQ.elimProp (λ _ → SQ.squash/ _ _) (λ _ → refl))

  H₁-homotopic : {C D : TwoTerm R} {f g : ChainMap C D}
    → ChainHomotopy f g → Induced.H₁-map f ≡ Induced.H₁-map g
  H₁-homotopic {D = D} {g = g} h = moduleHomPath λ { (x , p) → HD.cycle-path
    (ChainHomotopy.degree₁ h x
      ∙ cong (λ z → D₁._+_ (fst (ChainHomotopy.homotopy h) z) (fst (ChainMap.map₁ g) x)) p
      ∙ cong (λ z → D₁._+_ z (fst (ChainMap.map₁ g) x))
        (IsLeftModuleHom.pres0 (snd (ChainHomotopy.homotopy h)))
      ∙ D₁.+IdL (fst (ChainMap.map₁ g) x)) }
    where
    module HD = NativeHomology D
    module D₁ = LeftModuleStr (snd (TwoTerm.C₁ D))

  H₀-homotopic : {C D : TwoTerm R} {f g : ChainMap C D}
    → ChainHomotopy f g → Induced.H₀-map f ≡ Induced.H₀-map g
  H₀-homotopic {f = f} {g = g} h = moduleHomPath
    (SQ.elimProp (λ _ → SQ.squash/ _ _) λ x →
      sym (SQ.eq/ (fst (ChainMap.map₀ g) x) (fst (ChainMap.map₀ f) x)
        (fst (ChainHomotopy.homotopy h) x , sym (ChainHomotopy.degree₀ h x))))

  module HomologyEquivalence {C D : TwoTerm R} (e : ChainHomotopyEquivalence C D) where
    open ChainHomotopyEquivalence e
    module HC = NativeHomology C
    module HD = NativeHomology D

    inverse₁ : compLeftModuleHom (Induced.H₁-map forward) (Induced.H₁-map backward)
      ≡ idLeftModuleHom HC.H₁-module
    inverse₁ = sym (H₁-composition forward backward) ∙ H₁-homotopic retraction ∙ H₁-identity C

    section₁ : compLeftModuleHom (Induced.H₁-map backward) (Induced.H₁-map forward)
      ≡ idLeftModuleHom HD.H₁-module
    section₁ = sym (H₁-composition backward forward) ∙ H₁-homotopic section-homotopy ∙ H₁-identity D

    inverse₀ : compLeftModuleHom (Induced.H₀-map forward) (Induced.H₀-map backward)
      ≡ idLeftModuleHom HC.H₀-module
    inverse₀ = sym (H₀-composition forward backward) ∙ H₀-homotopic retraction ∙ H₀-identity C

    section₀ : compLeftModuleHom (Induced.H₀-map backward) (Induced.H₀-map forward)
      ≡ idLeftModuleHom HD.H₀-module
    section₀ = sym (H₀-composition backward forward) ∙ H₀-homotopic section-homotopy ∙ H₀-identity D

    H₁-iso : Iso HC.H₁ HD.H₁
    H₁-iso = iso (fst (Induced.H₁-map forward)) (fst (Induced.H₁-map backward))
      (λ y → cong (λ f → fst f y) section₁)
      (λ x → cong (λ f → fst f x) inverse₁)

    H₀-iso : Iso HC.H₀ HD.H₀
    H₀-iso = iso (fst (Induced.H₀-map forward)) (fst (Induced.H₀-map backward))
      (λ y → cong (λ f → fst f y) section₀)
      (λ x → cong (λ f → fst f x) inverse₀)

    H₁-module-equivalence : LeftModuleEquiv HC.H₁-module HD.H₁-module
    fst H₁-module-equivalence = isoToEquiv H₁-iso
    snd H₁-module-equivalence = snd (Induced.H₁-map forward)

    H₀-module-equivalence : LeftModuleEquiv HC.H₀-module HD.H₀-module
    fst H₀-module-equivalence = isoToEquiv H₀-iso
    snd H₀-module-equivalence = snd (Induced.H₀-map forward)
