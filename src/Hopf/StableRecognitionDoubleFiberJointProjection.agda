{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDoubleFiberJointProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma using (_×_)
import Hopf.StableRecognitionPointedFiberSquare as Square

joint-maps : {A B C : Pointed₀} → ((A →∙ B) × (A →∙ C)) → Pointed₀
joint-maps {A} {B} {C} (f , g) =
  (Σ[ a ∈ typ A ] ((fst f a ≡ pt B) × (fst g a ≡ pt C))) , pt A , snd f , snd g

joint : {A B C D : Pointed₀} → Square.PointedSquare A B C D → Pointed₀
joint S = joint-maps (Square.PointedSquare.top S , Square.PointedSquare.left S)

coordinate : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  → typ (Square.On.total-fiber S) → typ (joint S)
coordinate S ((a , p) , q) = a , p , cong fst q

joint-path : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  {T : Square.PointedSquare A B C D} (p : S ≡ T)
  (z : typ (Square.On.total-fiber S))
  → coordinate T (fst (≃∙map (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ fst (≃∙map (Square.pointed-path-equivalence (cong joint p))) (coordinate S z)
joint-path S = J {x = S} (λ T p → (z : typ (Square.On.total-fiber S))
  → coordinate T (fst (≃∙map (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ fst (≃∙map (Square.pointed-path-equivalence (cong joint p))) (coordinate S z))
  (λ z → cong (λ e → coordinate S (fst (≃∙map e) z))
      (JRefl (λ Q _ → Square.On.total-fiber S ≃∙ Q)
        (idEquiv (typ (Square.On.total-fiber S)) , refl))
    ∙ sym (cong (λ e → fst (≃∙map e) (coordinate S z))
      (JRefl (λ Q _ → joint S ≃∙ Q) (idEquiv (typ (joint S)) , refl))))

joint-inverse-path : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  {T : Square.PointedSquare A B C D} (p : S ≡ T)
  (z : typ (Square.On.total-fiber T))
  → coordinate S (invEq (fst (Square.pointed-path-equivalence (cong Square.On.total-fiber p))) z)
    ≡ invEq (fst (Square.pointed-path-equivalence (cong joint p))) (coordinate T z)
joint-inverse-path S {T} p z =
  sym (retEq (fst e) (coordinate S (invEq (fst d) z)))
    ∙ cong (invEq (fst e))
      (sym (joint-path S p (invEq (fst d) z)) ∙ cong (coordinate T) (secEq (fst d) z))
  where
  d = Square.pointed-path-equivalence (cong Square.On.total-fiber p)
  e = Square.pointed-path-equivalence (cong joint p)

maps-inverse-value : {A B C : Pointed₀}
  (x : (A →∙ B) × (A →∙ C)) {y : (A →∙ B) × (A →∙ C)} (h : x ≡ y)
  (z : typ (joint-maps y))
  → invEq (fst (Square.pointed-path-equivalence (cong joint-maps h))) z
    ≡ (fst z , (λ i → fst (fst (h i)) (fst z)) ∙ fst (snd z) ,
      (λ i → fst (snd (h i)) (fst z)) ∙ snd (snd z))
maps-inverse-value {A} {B} {C} x = J {x = x}
  (λ y h → (z : typ (joint-maps y))
    → invEq (fst (Square.pointed-path-equivalence (cong joint-maps h))) z
      ≡ (fst z , (λ i → fst (fst (h i)) (fst z)) ∙ fst (snd z) ,
        (λ i → fst (snd (h i)) (fst z)) ∙ snd (snd z)))
  (λ z → cong (λ e → invEq (fst e) z)
      (JRefl (λ Q _ → joint-maps x ≃∙ Q) (idEquiv (typ (joint-maps x)) , refl))
    ∙ (λ i → fst z , lUnit (fst (snd z)) i , lUnit (snd (snd z)) i))
