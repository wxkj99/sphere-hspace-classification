{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFiberConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (idfun)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀∙→refl_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberPasting as Pasting
import Hopf.StableRecognitionPointedRowConnect as Row
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionSmashFiberStrength as Strength
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionBorelTransposeEvaluation as Evaluate

-- This is the actual one-fiber strength, followed by the actual row
-- map of a fully pointed square.  Its connecting formula is an
-- equality of pointed maps and therefore is uniform in all parameters.
module At (A B : Pointed₀) (Y : Type) (g : typ B → Y)
  (C D : Type) (c₀ : C) (s : C → D)
  (upper : A ⋀∙ B →∙ (C , c₀))
  (lower : A ⋀∙ (Y , g (pt B)) →∙ (D , s c₀))
  (face : (s , refl) ∘∙ upper
    ≡ lower ∘∙ (idfun (typ A) ⋀∙→refl g))
  (homogeneous : isHomogeneous (D , s c₀))
  (fiber-homogeneous : isHomogeneous (fiber∙ (s , refl))) where

  Y∙ D∙ U V : Pointed₀
  Y∙ = Y , g (pt B)
  D∙ = D , s c₀
  U = A ⋀∙ B
  V = A ⋀∙ Y∙

  β : U →∙ V
  β = idfun (typ A) ⋀∙→refl g

  module F = Boundary.Strict (typ B) Y (pt B) g
  module T = Boundary.Strict C D c₀ s
  module R = Strength.Right A B Y g
  module Q = Row.At (typ U) (typ V) C D (pt U) c₀
    (fst β) s upper lower face
  module L = Mapping.Smash A Y∙ D∙ lower

  low : A ⋀∙ fiber∙ F.arrow →∙ fiber∙ T.arrow
  low = Square.On.row-map Q.square ∘∙ R.map

  insert : (a : typ A) → Y∙ →∙ V
  insert a = (λ y → inr (a , y)) , sym (push (inl a))

  strength-connect : (a : typ A) (q : typ (Ω Y∙))
    → fst R.map (inr (a , fst F.simple q))
      ≡ fst Q.F.simple (fst (Ω→ (insert a)) q)
  strength-connect a q = R.generator a (fst F.simple q)
    ∙ Pasting.fiber-path (fst β) (sym (push (inl a))) relation
    where
    axis : pt V ≡ inr (a , pt Y∙)
    axis = push (inl a)

    middle : inr (a , pt Y∙) ≡ inr (a , pt Y∙)
    middle = cong (λ y → inr (a , y)) q

    relation : middle ∙ sym axis
      ≡ sym axis ∙ (axis ∙∙ middle ∙∙ sym axis)
    relation = sym (cong (sym axis ∙_)
      (doubleCompPath≡compPath axis middle (sym axis))
      ∙ Pasting.cancel-left-tail axis (middle ∙ sym axis))

  fixed : (a : typ A) → lower ∘∙ insert a ≡ fst L.curried a
  fixed a = →∙Homogeneous≡ homogeneous refl

  value : (a : typ A) (q : typ (Ω Y∙))
    → fst low (inr (a , fst F.simple q))
      ≡ fst T.simple
        (fst (Second.At.loop-second A Y∙ D∙ lower) (inr (a , q)))
  value a q = cong (fst (Square.On.row-map Q.square)) (strength-connect a q)
    ∙ Q.value (fst (Ω→ (insert a)) q)
    ∙ cong (fst T.simple)
      (sym (cong (λ h → fst h q) (Ω→∘∙ lower (insert a)))
       ∙ cong (λ h → fst (Ω→ h) q) (fixed a))

  connect-input : low ∘∙ (idfun∙ A ⋀→∙ F.simple)
    ≡ T.simple ∘∙ Second.At.loop-second A Y∙ D∙ lower
  connect-input = ⋀→∙Homogeneous≡ fiber-homogeneous value

module Left (A B : Pointed₀) (X : Type) (f : typ A → X)
  (C D : Type) (c₀ : C) (s : C → D)
  (upper : A ⋀∙ B →∙ (C , c₀))
  (lower : (X , f (pt A)) ⋀∙ B →∙ (D , s c₀))
  (face : (s , refl) ∘∙ upper
    ≡ lower ∘∙ (f ⋀∙→refl idfun (typ B)))
  (homogeneous : isHomogeneous (D , s c₀))
  (fiber-homogeneous : isHomogeneous (fiber∙ (s , refl))) where

  X∙ D∙ U V : Pointed₀
  X∙ = X , f (pt A)
  D∙ = D , s c₀
  U = A ⋀∙ B
  V = X∙ ⋀∙ B

  α : U →∙ V
  α = f ⋀∙→refl idfun (typ B)

  module F = Boundary.Strict (typ A) X (pt A) f
  module T = Boundary.Strict C D c₀ s
  module R = Strength.Left A B X f
  module Q = Row.At (typ U) (typ V) C D (pt U) c₀
    (fst α) s upper lower face
  module E = Evaluate.Smash X∙ B D∙ lower

  low : fiber∙ F.arrow ⋀∙ B →∙ fiber∙ T.arrow
  low = Square.On.row-map Q.square ∘∙ R.map

  insert : (b : typ B) → X∙ →∙ V
  insert b = (λ x → inr (x , b)) , sym (push (inr b))

  strength-connect : (p : typ (Ω X∙)) (b : typ B)
    → fst R.map (inr (fst F.simple p , b))
      ≡ fst Q.F.simple (fst (Ω→ (insert b)) p)
  strength-connect p b = R.generator (fst F.simple p) b
    ∙ Pasting.fiber-path (fst α) (sym (push (inr b))) relation
    where
    axis : pt V ≡ inr (pt X∙ , b)
    axis = push (inr b)

    middle : inr (pt X∙ , b) ≡ inr (pt X∙ , b)
    middle = cong (λ x → inr (x , b)) p

    relation : middle ∙ sym axis
      ≡ sym axis ∙ (axis ∙∙ middle ∙∙ sym axis)
    relation = sym (cong (sym axis ∙_)
      (doubleCompPath≡compPath axis middle (sym axis))
      ∙ Pasting.cancel-left-tail axis (middle ∙ sym axis))

  fixed : (b : typ B) → lower ∘∙ insert b ≡ E.fixed-right b
  fixed b = →∙Homogeneous≡ homogeneous refl

  value : (p : typ (Ω X∙)) (b : typ B)
    → fst low (inr (fst F.simple p , b))
      ≡ fst T.simple
        (fst (First.At.loop-first X∙ B D∙ lower) (inr (p , b)))
  value p b = cong (fst (Square.On.row-map Q.square)) (strength-connect p b)
    ∙ Q.value (fst (Ω→ (insert b)) p)
    ∙ cong (fst T.simple)
      (sym (cong (λ h → fst h p) (Ω→∘∙ lower (insert b)))
       ∙ cong (λ h → fst (Ω→ h) p) (fixed b)
       ∙ sym (E.value 1 b p))

  connect-input : low ∘∙ (F.simple ⋀→∙ idfun∙ B)
    ≡ T.simple ∘∙ First.At.loop-first X∙ B D∙ lower
  connect-input = ⋀→∙Homogeneous≡ fiber-homogeneous value
