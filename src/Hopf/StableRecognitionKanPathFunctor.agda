{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionKanPathFunctor where

open import Cubical.Foundations.Prelude
import Hopf.StableRecognitionKanPathOperations as Kan
import Hopf.StableRecognitionPathFunctorComposition as Original

higher : {C : Type} (hc : Kan.HComp C) {x y : C} {p q r : x ≡ y}
  → p ≡ q → q ≡ r → p ≡ r
higher hc {x} {y} = Kan.At.comp (x ≡ y) (Kan.path-hcomp hc x y)

module Action (X Y : Type) (hx : Kan.HComp X) (hy : Kan.HComp Y) (f : X → Y) where
  private
    module S = Kan.At X hx
    module T = Kan.At Y hy
    module F = Kan.Cong X Y hx hy f

  action : {x y : X} → x ≡ y → f x ≡ f y
  action p = T.comp refl (T.comp (cong f p) refl)

  normal : {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → action (S.comp p q) ≡ T.comp (cong f p) (cong f q)
  normal p q = higher hy (sym (T.lunit _))
    (higher hy (sym (T.runit _)) (F.comp p q))

module Five (Z : Type) (hz : Kan.HComp Z) where
  private module T = Kan.At Z hz

  five : {a b c d e f : Z}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → T.comp (T.comp p q) (T.comp r (T.comp s t))
      ≡ T.comp p (T.comp (T.comp q (T.comp r s)) t)
  five p q r s t = higher hz (sym (T.assoc p q (T.comp r (T.comp s t))))
    (cong (T.comp p)
      (higher hz (cong (T.comp q) (T.assoc r s t)) (T.assoc q (T.comp r s) t)))

module At (X Y Z : Type)
  (hx : Kan.HComp X) (hy : Kan.HComp Y) (hz : Kan.HComp Z)
  (f : X → Y) (g : Y → Z) where
  private
    module S = Kan.At X hx
    module T = Kan.At Y hy
    module U = Kan.At Z hz
    module F = Action X Y hx hy f
    module G = Action Y Z hy hz g
    module C = Action X Z hx hz (λ x → g (f x))
    module GF = Kan.Cong Y Z hy hz g
    module P₅ = Five Z hz

  composition : {x y : X} (p : x ≡ y)
    → C.action p ≡ G.action (F.action p)
  composition p = higher hz
    (λ i → U.comp (U.runit refl i)
      (U.comp (cong (λ x → g (f x)) p) (U.runit refl i)))
    (higher hz (P₅.five refl refl (cong g (cong f p)) refl refl)
      (cong (λ q → U.comp refl (U.comp q refl))
        (sym (higher hz (GF.comp refl (T.comp (cong f p) refl))
          (cong (U.comp refl) (GF.comp (cong f p) refl))))))

  left : {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → C.action (S.comp p q) ≡ U.comp (cong (λ x → g (f x)) p) (cong (λ x → g (f x)) q)
  left p q = higher hz (composition (S.comp p q))
    (higher hz (cong G.action (F.normal p q)) (G.normal (cong f p) (cong f q)))

  right : {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → C.action (S.comp p q) ≡ U.comp (cong (λ x → g (f x)) p) (cong (λ x → g (f x)) q)
  right = C.normal

module Native (X Y Z : Type) (f : X → Y) (g : Y → Z) where
  private module K = At X Y Z (Kan.native X) (Kan.native Y) (Kan.native Z) f g

  left : {x y z : X} (p : x ≡ y) (q : y ≡ z) → K.left p q ≡ Original.left f g p q
  left p q = refl

  right : {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → K.right p q ≡ Original.normal (λ x → g (f x)) p q
  right p q = refl
