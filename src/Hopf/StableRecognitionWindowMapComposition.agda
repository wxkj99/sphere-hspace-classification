{-# OPTIONS --safe #-}
module Hopf.StableRecognitionWindowMapComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
import Hopf.StableRecognitionFiniteComparison as Comparison

identity : ∀ {ℓ} {R : Ring ℓ} (W : Window {R = R}) → WindowMap W W
identity W .WindowMap.upper-map = idLeftModuleHom _
identity W .WindowMap.center-map = idLeftModuleHom _
identity W .WindowMap.lower-map = idLeftModuleHom _
identity W .WindowMap.upper-square x = refl
identity W .WindowMap.lower-square x = refl

compose : ∀ {ℓ} {R : Ring ℓ} {W V T : Window {R = R}}
  → WindowMap W V → WindowMap V T → WindowMap W T
compose f g .WindowMap.upper-map = compLeftModuleHom (WindowMap.upper-map f) (WindowMap.upper-map g)
compose f g .WindowMap.center-map = compLeftModuleHom (WindowMap.center-map f) (WindowMap.center-map g)
compose f g .WindowMap.lower-map = compLeftModuleHom (WindowMap.lower-map f) (WindowMap.lower-map g)
compose f g .WindowMap.upper-square x = cong (fst (WindowMap.center-map g)) (WindowMap.upper-square f x)
  ∙ WindowMap.upper-square g (fst (WindowMap.upper-map f) x)
compose f g .WindowMap.lower-square x = cong (fst (WindowMap.lower-map g)) (WindowMap.lower-square f x)
  ∙ WindowMap.lower-square g (fst (WindowMap.center-map f) x)

record IsEquivalence {ℓ : Level} {R : Ring ℓ} {W V : Window {R = R}} (f : WindowMap W V) : Type ℓ where
  field
    upper : isEquiv (fst (WindowMap.upper-map f))
    center : isEquiv (fst (WindowMap.center-map f))
    lower : isEquiv (fst (WindowMap.lower-map f))

identity-equivalence : ∀ {ℓ} {R : Ring ℓ} (W : Window {R = R}) → IsEquivalence (identity W)
identity-equivalence W .IsEquivalence.upper = snd (idEquiv _)
identity-equivalence W .IsEquivalence.center = snd (idEquiv _)
identity-equivalence W .IsEquivalence.lower = snd (idEquiv _)

compose-equivalence : ∀ {ℓ} {R : Ring ℓ} {W V T : Window {R = R}}
  (f : WindowMap W V) (g : WindowMap V T) → IsEquivalence f → IsEquivalence g → IsEquivalence (compose f g)
compose-equivalence f g ef eg .IsEquivalence.upper = snd (compEquiv
  (fst (WindowMap.upper-map f) , IsEquivalence.upper ef) (fst (WindowMap.upper-map g) , IsEquivalence.upper eg))
compose-equivalence f g ef eg .IsEquivalence.center = snd (compEquiv
  (fst (WindowMap.center-map f) , IsEquivalence.center ef) (fst (WindowMap.center-map g) , IsEquivalence.center eg))
compose-equivalence f g ef eg .IsEquivalence.lower = snd (compEquiv
  (fst (WindowMap.lower-map f) , IsEquivalence.lower ef) (fst (WindowMap.lower-map g) , IsEquivalence.lower eg))

homology-equivalence : ∀ {ℓ} {R : Ring ℓ} {W V : Window {R = R}}
  (f : WindowMap W V) → IsEquivalence f → LeftModuleEquiv (Homology.H-module W) (Homology.H-module V)
homology-equivalence f e = Comparison.WindowComparison.homology-equivalence f (IsEquivalence.center e)
  (isEquiv→isSurjection (IsEquivalence.upper e)) (Comparison.equiv-injective (IsEquivalence.lower e))
