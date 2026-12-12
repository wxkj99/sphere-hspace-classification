{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionDoubleFiberLeftProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
import Hopf.StableRecognitionPointedFiberSquare as Square

left-fiber : {A B C D : Pointed₀} → Square.PointedSquare A B C D → Pointed₀
left-fiber S = fiber∙ (Square.PointedSquare.left S)

coordinate : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  → typ (Square.On.total-fiber S) → typ (left-fiber S)
coordinate S ((a , p) , q) = a , cong fst q

left-path : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  {T : Square.PointedSquare A B C D} (p : S ≡ T)
  (z : typ (Square.On.total-fiber S))
  → coordinate T (fst (≃∙map (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ fst (≃∙map (Square.pointed-path-equivalence (cong left-fiber p))) (coordinate S z)
left-path S = J {x = S} (λ T p → (z : typ (Square.On.total-fiber S))
  → coordinate T (fst (≃∙map (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ fst (≃∙map (Square.pointed-path-equivalence (cong left-fiber p))) (coordinate S z))
  (λ z → cong (λ e → coordinate S (fst (≃∙map e) z))
      (JRefl (λ Q _ → Square.On.total-fiber S ≃∙ Q)
        (idEquiv (typ (Square.On.total-fiber S)) , refl))
    ∙ sym (cong (λ e → fst (≃∙map e) (coordinate S z))
      (JRefl (λ Q _ → left-fiber S ≃∙ Q) (idEquiv (typ (left-fiber S)) , refl))))

left-inverse-path : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  {T : Square.PointedSquare A B C D} (p : S ≡ T)
  (z : typ (Square.On.total-fiber T))
  → coordinate S (invEq (fst (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ invEq (fst (Square.pointed-path-equivalence (cong left-fiber p))) (coordinate T z)
left-inverse-path S {T} p z =
  sym (retEq (fst e) (coordinate S (invEq (fst d) z)))
    ∙ cong (invEq (fst e))
      (sym (left-path S p (invEq (fst d) z)) ∙ cong (coordinate T) (secEq (fst d) z))
  where
  d = Square.pointed-path-equivalence (cong Square.On.total-fiber p)
  e = Square.pointed-path-equivalence (cong left-fiber p)
