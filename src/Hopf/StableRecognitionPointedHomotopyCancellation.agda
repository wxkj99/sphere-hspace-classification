{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedHomotopyCancellation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; lUnit)
import Hopf.StableRecognitionHomogeneousPathRetraction as Retraction

cancel : ∀ {ℓ ℓ'} {X : Type ℓ} {Y : Type ℓ'} {f g h : X → Y}
  (q : (x : X) → h x ≡ f x) (p : f ≡ g)
  → (funExt λ x → sym (q x) ∙ (q x ∙ cong (λ k → k x) p)) ≡ p
cancel q p j i x =
  (assoc (sym (q x)) (q x) (cong (λ k → k x) p)
    ∙ cong (_∙ cong (λ k → k x) p) (lCancel (q x))
    ∙ sym (lUnit (cong (λ k → k x) p))) j i

pointed : ∀ {ℓ ℓ'} {X : Pointed ℓ} {Y : Pointed ℓ'}
  {f g : X →∙ Y} {h : typ X → typ Y}
  (homogeneous : isHomogeneous Y) (p : f ≡ g)
  (q : (x : typ X) → h x ≡ fst f x)
  → →∙Homogeneous≡ homogeneous
      (funExt λ x → sym (q x) ∙ (q x ∙ cong (λ k → fst k x) p)) ≡ p
pointed homogeneous p q =
  cong (→∙Homogeneous≡ homogeneous) (cancel q (cong fst p))
  ∙ Retraction.retraction homogeneous p
