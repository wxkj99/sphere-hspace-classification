{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBasedSquareNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (PathPIsoPath; symIso; compPathl-isEquiv)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-iso-snd)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
import Cubical.HITs.Truncation as Tr
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionBasedSquareCompletion as Based

-- For fixed ordinary homotopy and fixed upper pointed map, the lower
-- point AND its compatibility face form a contractible type.  Thus
-- the explicitly solved correction in BasedSquareCompletion has no
-- unaccounted freedom once that ordinary homotopy is specified.
module Complete {A B C D : Pointed₀}
  (f : A →∙ B) (g : C →∙ D) (upper : A →∙ C)
  (v : typ B → typ D)
  (h : (a : typ A) → fst g (fst upper a) ≡ v (fst f a)) where
  module E = Based.Complete f g upper v h

  Face : v (pt B) ≡ pt D → Type
  Face p = PathP (λ i → E.function-path i (pt A) ≡ pt D)
    (snd (g ∘∙ upper)) (cong v (snd f) ∙ p)

  Choice : Type
  Choice = Σ[ p ∈ (v (pt B) ≡ pt D) ] Face p

  choice-iso : Iso Choice
    (fiber (λ p → cong v (snd f) ∙ p) E.transported-point)
  choice-iso = Σ-cong-iso-snd λ p → compIso
    (PathPIsoPath (λ i → E.function-path i (pt A) ≡ pt D)
      (snd (g ∘∙ upper)) (cong v (snd f) ∙ p)) symIso

  choice-contractible : isContr Choice
  choice-contractible = isOfHLevelRetractFromIso 0 choice-iso
    (equiv-proof (compPathl-isEquiv (cong v (snd f))) E.transported-point)

  canonical-choice : Choice
  canonical-choice = E.correction , toPathP (sym E.correction-equation)

  square : Choice → Square.PointedSquare A B C D
  Square.PointedSquare.top (square x) = f
  Square.PointedSquare.bottom (square x) = g
  Square.PointedSquare.left (square x) = upper
  Square.PointedSquare.right (square x) = v , fst x
  Square.PointedSquare.commutes (square x) = ΣPathP (E.function-path , snd x)

  square-normalization : (x : Choice) → E.square ≡ square x
  square-normalization x = cong square
    (isContr→isProp choice-contractible canonical-choice x)

  map-normalization : (x : Choice)
    → E.map ≡ Square.On.row-map (square x)
  map-normalization x = cong Square.On.row-map (square-normalization x)

  -- Only one finite face is eliminated, in a proposition-valued goal.
  -- The ordinary homotopy h was supplied before this elimination.
  prescribed-point : isConnected 3 (typ D)
    → (p : v (pt B) ≡ pt D) → {R : Type} → isProp R
    → ((face : Face p)
        → E.map ≡ Square.On.row-map (square (p , face)) → R)
    → R
  prescribed-point connected p prop use = Tr.rec prop
    (λ face → use face (map-normalization (p , face)))
    (fst (isConnectedPathP 1
      (isConnectedPath 2 connected (v (fst f (pt A))) (pt D))
      (snd (g ∘∙ upper)) (cong v (snd f) ∙ p)))
