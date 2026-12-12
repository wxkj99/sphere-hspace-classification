{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionKanPathOperations where

open import Cubical.Foundations.Prelude hiding (comp; fill)
import Cubical.Foundations.GroupoidLaws as Laws

-- The Kan-operation parameter is strict data.  Its carrier C remains
-- an ordinary fibrant Type throughout; no SSet is passed as a Type.
HComp : Type → SSet ℓ-zero
HComp C = {φ : I} (u : I → Partial φ C) (a : C [ φ ↦ u i0 ])
  → C [ φ ↦ u i1 ]

native : (C : Type) → HComp C
native C u a = inS (hcomp u (outS a))

fill : {C : Type} (hc : HComp C) {φ : I}
  (u : I → Partial φ C) (a : C [ φ ↦ u i0 ]) → I → C
fill hc {φ} u a r = outS (hc
  (λ j → λ { (φ = i1) → u (r ∧ j) 1=1 ; (r = i0) → outS a })
  (inS (outS a)))

path-hcomp : {C : Type} (hc : HComp C) (x y : C) → HComp (x ≡ y)
path-hcomp hc x y {φ} u a = inS λ j → outS (hc
  (λ i → λ { (φ = i1) → u i 1=1 j ; (j = i0) → x ; (j = i1) → y })
  (inS (outS a j)))

module At (C : Type) (hc : HComp C) where
  comp : {x y z : C} → x ≡ y → y ≡ z → x ≡ z
  comp {x} p q i = outS (hc
    (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (inS (p i)))

  filler : {x y z : C} (p : x ≡ y) (q : y ≡ z)
    → PathP (λ j → x ≡ q j) p (comp p q)
  filler {x} p q j i = fill hc
    (λ k → λ { (i = i0) → x ; (i = i1) → q k }) (inS (p i)) j

  filler' : {x y z : C} (p : x ≡ y) (q : y ≡ z)
    → PathP (λ j → p (~ j) ≡ z) q (comp p q)
  filler' p q j i = outS (hc
    (λ k → λ { (i = i0) → p (~ j)
               ; (i = i1) → q k
               ; (j = i0) → q (i ∧ k) })
    (inS (p (i ∨ ~ j))))

  runit : {x y : C} (p : x ≡ y) → p ≡ comp p refl
  runit p j i = filler p refl j i

  lunit-filler : {x y : C} (p : x ≡ y) → I → I → I → C
  lunit-filler {x} p j k i = fill hc
    (λ r → λ { (i = i0) → x ; (i = i1) → p (~ k ∨ r) ; (k = i0) → p i })
    (inS (p (~ k ∧ i))) j

  lunit : {x y : C} (p : x ≡ y) → p ≡ comp refl p
  lunit p j i = lunit-filler p i1 j i

  assoc : {x y z w : C} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
    → comp p (comp q r) ≡ comp (comp p q) r
  assoc p q r k = comp (filler p q k) (filler' q r (~ k))

module Cong (X Y : Type) (hx : HComp X) (hy : HComp Y) (f : X → Y) where
  private
    module S = At X hx
    module T = At Y hy

  comp : {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → cong f (S.comp p q) ≡ T.comp (cong f p) (cong f q)
  comp {x} p q j i = fill hy
    (λ k → λ { (j = i1) → T.filler (cong f p) (cong f q) k i
               ; (j = i0) → f (S.filler p q k i)
               ; (i = i0) → f x
               ; (i = i1) → f (q k) })
    (inS (f (p i))) i1

module Native (C : Type) where
  private module O = At C (native C)

  comp : {x y z : C} (p : x ≡ y) (q : y ≡ z) → O.comp p q ≡ p ∙ q
  comp p q = refl

  lunit : {x y : C} (p : x ≡ y) → O.lunit p ≡ Laws.lUnit p
  lunit p = refl

  runit : {x y : C} (p : x ≡ y) → O.runit p ≡ Laws.rUnit p
  runit p = refl

  assoc : {x y z w : C} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
    → O.assoc p q r ≡ Laws.assoc p q r
  assoc p q r = refl

native-cong : (X Y : Type) (f : X → Y) {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → Cong.comp X Y (native X) (native Y) f p q ≡ Laws.cong-∙ f p q
native-cong X Y f p q = refl

native-path-comp : (C : Type) (x y : C) {p q r : x ≡ y}
  (h : p ≡ q) (k : q ≡ r)
  → At.comp (x ≡ y) (path-hcomp (native C) x y) h k ≡ h ∙ k
native-path-comp C x y h k = refl
