{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberCollapseNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberPasting as Pasting

-- The underlying path-induced fiber equivalence carries a path q by
-- PREPENDING the inverse of the supplied map homotopy.  Retaining this
-- inverse is essential for the later relative boundary sign.
fiber-path-value : {A B : Pointed₀} (f : A →∙ B) {g : A →∙ B}
  (h : f ≡ g) (z : typ (fiber∙ f))
  → fst (≃∙map (Square.pointed-path-equivalence (cong fiber∙ h))) z
    ≡ (fst z , sym (λ i → fst (h i) (fst z)) ∙ snd z)
fiber-path-value {A} {B} f = J {x = f}
  (λ g h → (z : typ (fiber∙ f))
    → fst (≃∙map (Square.pointed-path-equivalence (cong fiber∙ h))) z
      ≡ (fst z , sym (λ i → fst (h i) (fst z)) ∙ snd z))
  (λ z → cong (λ e → fst (≃∙map e) z)
      (JRefl (λ Q _ → fiber∙ f ≃∙ Q) (idEquiv (typ (fiber∙ f)) , refl))
    ∙ ΣPathP (refl , lUnit (snd z)))

fiber-inverse-path-value : {A B : Pointed₀} (f : A →∙ B) {g : A →∙ B}
  (h : f ≡ g) (z : typ (fiber∙ g))
  → fst (≃∙map (invEquiv∙ (Square.pointed-path-equivalence (cong fiber∙ h)))) z
    ≡ (fst z , (λ i → fst (h i) (fst z)) ∙ snd z)
fiber-inverse-path-value {A} {B} f = J {x = f}
  (λ g h → (z : typ (fiber∙ g))
    → fst (≃∙map (invEquiv∙ (Square.pointed-path-equivalence (cong fiber∙ h)))) z
      ≡ (fst z , (λ i → fst (h i) (fst z)) ∙ snd z))
  (λ z → cong (λ e → fst (≃∙map (invEquiv∙ e)) z)
      (JRefl (λ Q _ → fiber∙ f ≃∙ Q) (idEquiv (typ (fiber∙ f)) , refl))
    ∙ ΣPathP (refl , lUnit (snd z)))

module Contractible (A B : Pointed₀) (f : A →∙ B)
  (contractible : isContr (typ A)) where
  module C = Square.ContractibleSource A B f contractible

  homotopy-value : (a : typ A) (p : a ≡ pt A)
    → (λ i → fst (C.contracts i) a) ≡ Pasting.action f p
  homotopy-value a p = sym
    (Pasting.action-path C.contracts p
      ∙ cong ((λ i → fst (C.contracts i) a) ∙_) (sym (rUnit refl))
      ∙ sym (rUnit (λ i → fst (C.contracts i) a)))

  -- This normalizes the EXACT equivalence used by PointedFiberSquare.
  -- Any supplied path to the source point may be used; the existing
  -- contraction of the based function space is not replaced by a new
  -- unspecified equivalence.
  collapse-value : (a : typ A) (q : fst f a ≡ pt B) (p : a ≡ pt A)
    → fst (≃∙map C.equivalence) (a , q)
      ≡ sym (Pasting.action f p) ∙ q
  collapse-value a q p = cong snd (fiber-path-value f C.contracts (a , q))
    ∙ cong (λ h → sym h ∙ q) (homotopy-value a p)
