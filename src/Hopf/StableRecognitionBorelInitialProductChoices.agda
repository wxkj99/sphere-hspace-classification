{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialProductChoices where

-- A positive Nat stage has at most one specified predecessor.  The
-- original P0 product therefore agrees for the actual finite-range
-- predecessor and the normalized FirstPage predecessor, including
-- both supplied stage paths.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ; injSuc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Hopf.StableRecognitionBilinear using (Bilinear)
import Hopf.StableRecognitionDerivedPositiveCoordinates as Positive
import Hopf.StableRecognitionDerivedInitialProduct as Initial
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionIntegralModules as Integral

Predecessor : ℕ → Type
Predecessor a = Σ[ w ∈ ℕ ] (suc w ≡ a)

predecessor-prop : (a : ℕ) → isProp (Predecessor a)
predecessor-prop a x y = Σ≡Prop (λ w → isSetℕ (suc w) a)
  (injSuc (snd x ∙ sym (snd y)))

module At (B : Type) (F : B → Type) (M N a b k l : ℕ) where
  private
    product : Predecessor a → Predecessor b
      → Bilinear {R = Integral.ℤRing}
        (Pages.Sections.E B F M zero a k) (Pages.Sections.E B F N zero b l)
        (Pages.Sections.E B F (M + N) zero (a + b + zero) (k + l + zero + 3))
    product x y = Initial.At.product B F M N a b k l
      (fst x) (fst y) (snd x) (snd y)

  choices : (w w' v v' : ℕ) (left : suc w ≡ a) (left' : suc w' ≡ a)
    (right : suc v ≡ b) (right' : suc v' ≡ b)
    → Initial.At.product B F M N a b k l w v left right
      ≡ Initial.At.product B F M N a b k l w' v' left' right'
  choices w w' v v' left left' right right' = cong₂ product
    (predecessor-prop a (w , left) (w' , left'))
    (predecessor-prop b (v , right) (v' , right'))

  actual : (large-a : 3 ≤ a) (large-b : 3 ≤ b)
    (w v : ℕ) (left : suc w ≡ a) (right : suc v ≡ b)
    → Initial.At.product B F M N a b k l
        (Positive.predecessor a large-a) (Positive.predecessor b large-b)
        (Positive.successor a large-a) (Positive.successor b large-b)
      ≡ Initial.At.product B F M N a b k l w v left right
  actual large-a large-b w v left right = choices
    (Positive.predecessor a large-a) w (Positive.predecessor b large-b) v
    (Positive.successor a large-a) left (Positive.successor b large-b) right
