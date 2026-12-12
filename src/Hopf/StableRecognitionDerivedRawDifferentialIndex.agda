{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedRawDifferentialIndex where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionDerivedLongRelativePages as Pages
import Hopf.StableRecognitionDerivedLongRelativeDifferential as Differential
import Hopf.StableRecognitionIndexedBoundaryPathCoherence as Paths
import Hopf.StableRecognitionDerivedProductCoordinates as Family
import Hopf.StableRecognitionWhiteheadLongLESCoordinates as Coordinates
import Hopf.StableRecognitionWhiteheadLongDifferential as Literal

-- Before any long-fiber equivalence, the actual indexed raw map is
-- the literal long J after long K, with the actual two Nat coordinates.
-- This complements the strict-space comparison and is useful for
-- transporting a complete integral Leibniz equation at once.
module At (B : Type) (F : B → Type) (M s a k : ℕ) where
  private
    module P = Pages.Sections B F M
    module U = P.At s a (suc k)
    module V = P.At s (suc (s + a)) k
    module Raw = Differential.Sections.Differential B F M s a k
    module N = Paths.At P.P.initial s a k
    module X = Family.Family B F M s
    module L = Literal.At B F M s
    module C (a n : ℕ) = Coordinates.At B F M a s n

  source-index normalized-source target-index normalized-target : Family.Index
  source-index = U.A , U.h
  normalized-source = U.A , suc V.h
  target-index = V.A , V.h
  normalized-target = N.high , V.h

  input-path : Path Family.Index source-index normalized-source
  input-path i = U.A , N.degree i

  output-path : Path Family.Index target-index normalized-target
  output-path i = N.stage i , V.h

  input-coordinate : LinearIso (X.original source-index) (X.original normalized-source)
  input-coordinate = path-iso (cong X.original input-path)

  output-coordinate : LinearIso (X.original target-index) (X.original normalized-target)
  output-coordinate = path-iso (cong X.original output-path)

  private
    module J = Reindex (λ h → P.P.D zero h (suc V.h))
      (λ h → X.original (h , V.h)) (λ h → C.D.long-j h V.h)
    module K = Reindex (λ n → X.original (U.A , n))
      (λ n → P.P.D zero N.high n) (λ n → C.D.long-k U.A n)

  opaque
    value : (x : fst (X.original source-index))
      → fst (LinearIso.forward output-coordinate) (fst Raw.map x)
        ≡ fst (L.differential U.A V.h) (fst (LinearIso.forward input-coordinate) x)
    value x = sym (J.forward-natural N.stage
        (fst (LinearIso.forward Raw.boundary-coordinate) (fst U.Diagram.long-k x)))
      ∙ cong (fst (C.D.long-j N.high V.h)) (N.after-stage (fst U.Diagram.long-k x))
      ∙ cong (fst (C.D.long-j N.high V.h)) (sym (K.forward-natural N.degree x))
