{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPageExtension where

-- Extend basis evaluation from the original F2 list quotient to the
-- ACTUAL exponent-two integer module of a page.  No ring-homomorphism
-- property or new scalar structure is required.

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under)
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionBorelGradedHomology using (freeModule)
import Hopf.StableRecognitionParity as Parity
import Hopf.StableRecognitionBorelFreeGroupExt as Ext
import Hopf.StableRecognitionBorelIntegralHom as IntegralHom
import Hopf.StableRecognitionIntegralModules as Integral
open import Hopf.StableRecognitionDerivedExponentTwo using (ExponentTwo)
open import Hopf.StableRecognitionDerivedIndices using (offset)
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionDerivedTowerExponentTwo as Characteristic

module On (X : Type) (A : LeftModule Integral.ℤRing ℓ-zero)
  (two : ExponentTwo A) (value : X → fst A) where
  private
    module A = LeftModuleStr (snd A)

  sum : List X → fst A
  sum [] = A.0m
  sum (x ∷ xs) = A._+_ (value x) (sum xs)

  private
    respects : ∀ {xs ys} → Move xs ys → sum xs ≡ sum ys
    respects (swap x y xs) = A.+Assoc (value x) (value y) (sum xs)
      ∙ cong (λ z → A._+_ z (sum xs)) (A.+Comm (value x) (value y))
      ∙ sym (A.+Assoc (value y) (value x) (sum xs))
    respects (twice x xs) = A.+Assoc (value x) (value x) (sum xs)
      ∙ cong (λ z → A._+_ z (sum xs)) (two (value x)) ∙ A.+IdL (sum xs)
    respects (under x rel) = cong (A._+_ (value x)) (respects rel)

    append : (xs ys : List X) → sum (xs ++ ys) ≡ A._+_ (sum xs) (sum ys)
    append [] ys = sym (A.+IdL (sum ys))
    append (x ∷ xs) ys = cong (A._+_ (value x)) (append xs ys)
      ∙ A.+Assoc (value x) (sum xs) (sum ys)

  map : F₂ X → fst A
  map = Q.rec A.is-set sum (λ _ _ → respects)

  map-add : (u v : F₂ X) → map (Parity.Free._⊕F_ X u v) ≡ A._+_ (map u) (map v)
  map-add = Q.elimProp2 (λ _ _ → A.is-set _ _) (λ xs ys →
    cong map (Parity.Free.add-on X xs ys) ∙ append xs ys)

  hom : LeftModuleHom (freeModule X) A
  hom = IntegralHom.linear {A = freeModule X} {B = A} (map , makeIsGroupHom map-add)

  on-single : (x : X) → fst hom (single x) ≡ value x
  on-single x = A.+IdR (value x)

linear-ext : {X : Type} {A : LeftModule Integral.ℤRing ℓ-zero}
  (f g : LeftModuleHom (freeModule X) A)
  → ((x : X) → fst f (single x) ≡ fst g (single x))
  → (v : F₂ X) → fst f v ≡ fst g v
linear-ext {X} {A} f g = Ext.on-singles
  {X = X} {G = LeftModule→AbGroup A}
  (fst f , makeIsGroupHom (IsLeftModuleHom.pres+ (snd f)))
  (fst g , makeIsGroupHom (IsLeftModuleHom.pres+ (snd g)))

-- This is the actual page instance: exponent two is already proved
-- for every derived E term independently of the recognition theorem.
module Geometric (B : Type) (F : B → Type) (D r p q : ℕ) (X : Type)
  (value : X → fst (Pages.At.page B F D r p q)) where
  private
    A = Pages.At.page B F D r p q
    two : ExponentTwo A
    two = Characteristic.Sections.all-pages B F (offset D) r
      (Coordinates.stage-index D r p q) (Coordinates.loop-index D r p q)
  module Extension = On X A two value
  open Extension public using (map; hom; on-single; map-add)
