{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionRawFiberSquares where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberSquare as Square

-- This record describes an unpointed map of actual fibers.  In
-- particular it does not silently assert the missing basepoint face.
record Data {A B C D : Pointed₀} (f : A →∙ B) (g : C →∙ D) : Type where
  field
    upper : typ A → typ C
    lower : B →∙ D
    homotopy : (a : typ A) → fst g (upper a) ≡ fst lower (fst f a)

map : {A B C D : Pointed₀} {f : A →∙ B} {g : C →∙ D}
  → Data f g → typ (fiber∙ f) → typ (fiber∙ g)
map S (a , p) = Data.upper S a ,
  Data.homotopy S a ∙ (cong (fst (Data.lower S)) p ∙ snd (Data.lower S))

of-square : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  → Data (Square.PointedSquare.top S) (Square.PointedSquare.bottom S)
Data.upper (of-square S) = fst (Square.PointedSquare.left S)
Data.lower (of-square S) = Square.PointedSquare.right S
Data.homotopy (of-square S) = Square.On.homotopy S

of-square-value : {A B C D : Pointed₀} (S : Square.PointedSquare A B C D)
  (z : typ (fiber∙ (Square.PointedSquare.top S)))
  → map (of-square S) z ≡ fst (Square.On.row-map S) z
of-square-value S z = refl

compose : {A B C D E F : Pointed₀} {f : A →∙ B} {g : C →∙ D} {h : E →∙ F}
  → Data f g → Data g h → Data f h
Data.upper (compose S T) a = Data.upper T (Data.upper S a)
Data.lower (compose S T) = Data.lower T ∘∙ Data.lower S
Data.homotopy (compose S T) a = Data.homotopy T (Data.upper S a)
  ∙ cong (fst (Data.lower T)) (Data.homotopy S a)

private
  five : {X : Type} {a b c d e f : X}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → (p ∙ q) ∙ (r ∙ (s ∙ t)) ≡ p ∙ ((q ∙ (r ∙ s)) ∙ t)
  five p q r s t = sym (assoc p q (r ∙ (s ∙ t)))
    ∙ cong (p ∙_) (cong (q ∙_) (assoc r s t) ∙ assoc q (r ∙ s) t)

composition : {A B C D E F : Pointed₀} {f : A →∙ B} {g : C →∙ D} {h : E →∙ F}
  (S : Data f g) (T : Data g h) (z : typ (fiber∙ f))
  → map (compose S T) z ≡ map T (map S z)
composition S T (a , p) = ΣPathP (refl ,
  five (Data.homotopy T (Data.upper S a))
    (cong (fst (Data.lower T)) (Data.homotopy S a))
    (cong (fst (Data.lower T)) (cong (fst (Data.lower S)) p))
    (cong (fst (Data.lower T)) (snd (Data.lower S))) (snd (Data.lower T))
  ∙ cong (λ q → Data.homotopy T (Data.upper S a) ∙ (q ∙ snd (Data.lower T)))
      (sym (cong-∙ (fst (Data.lower T)) (Data.homotopy S a)
          (cong (fst (Data.lower S)) p ∙ snd (Data.lower S))
        ∙ cong (cong (fst (Data.lower T)) (Data.homotopy S a) ∙_)
            (cong-∙ (fst (Data.lower T))
              (cong (fst (Data.lower S)) p) (snd (Data.lower S))))))
