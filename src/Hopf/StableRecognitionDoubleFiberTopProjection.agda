{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionDoubleFiberTopProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
import Hopf.StableRecognitionPointedFiberSquare as Square

top-fiber : {A B C D : Pointed₀} → Square.PointedSquare A B C D → Pointed₀
top-fiber S = fiber∙ (Square.PointedSquare.top S)

top-path : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  {T : Square.PointedSquare A B C D} (p : S ≡ T)
  (z : typ (Square.On.total-fiber S))
  → fst (fst (≃∙map (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ fst (≃∙map (Square.pointed-path-equivalence (cong top-fiber p))) (fst z)
top-path S = J {x = S} (λ T p → (z : typ (Square.On.total-fiber S))
  → fst (fst (≃∙map (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ fst (≃∙map (Square.pointed-path-equivalence (cong top-fiber p))) (fst z))
  (λ z → cong (λ e → fst (fst (≃∙map e) z))
      (JRefl (λ Q _ → Square.On.total-fiber S ≃∙ Q)
        (idEquiv (typ (Square.On.total-fiber S)) , refl))
    ∙ sym (cong (λ e → fst (≃∙map e) (fst z))
      (JRefl (λ Q _ → top-fiber S ≃∙ Q) (idEquiv (typ (top-fiber S)) , refl))))

top-inverse-path : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  {T : Square.PointedSquare A B C D} (p : S ≡ T)
  (z : typ (Square.On.total-fiber T))
  → fst (invEq (fst (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ invEq (fst (Square.pointed-path-equivalence (cong top-fiber p))) (fst z)
top-inverse-path S {T} p z =
  sym (retEq (fst e) (fst (invEq (fst d) z)))
    ∙ cong (invEq (fst e))
      (sym (top-path S p (invEq (fst d) z)) ∙ cong fst (secEq (fst d) z))
  where
  d = Square.pointed-path-equivalence (cong Square.On.total-fiber p)
  e = Square.pointed-path-equivalence (cong top-fiber p)
