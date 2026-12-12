{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedPhysicalWindowCoordinates where

-- Physical product coordinates chosen to have exactly the native
-- target window's a and k.  The two retained index paths compare them
-- with the independently specified next-page product coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedPairingCoordinates as Products
import Hopf.StableRecognitionDerivedPairingIndices as Indices

module At {M N s p q r u : ℕ}
  (left : Coordinates M (suc s) p q) (right : Coordinates N (suc s) r u) where
  private
    module I = Indices.Window s (Coordinates.a left) (Coordinates.a right)
      (Coordinates.k left) (Coordinates.k right)
    original = Products.product-coordinates left right

  target : Coordinates (M + N) (suc s) (p + r) (q + u)
  target .Coordinates.a = I.c
  target .Coordinates.k = I.m
  target .Coordinates.stage = cong (λ a → (a + triangle (suc s)) + (q + u))
    (sym I.next-stage) ∙ Coordinates.stage original
  target .Coordinates.degree = cong (λ k → (k + suc s) + ((p + r) + (q + u) + 3))
    (sym I.next-degree) ∙ Coordinates.degree original

  next-stage = I.next-stage
  next-degree = I.next-degree
