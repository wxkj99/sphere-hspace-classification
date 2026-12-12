{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedRawDifferentialTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; suc; predℕ; _+_; isSetℕ)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionDerivedProductCoordinates as Family
import Hopf.StableRecognitionDerivedRawDifferentialIndex as Index
import Hopf.StableRecognitionDerivedLongRelativeDifferential as Raw
import Hopf.StableRecognitionWhiteheadLongDifferential as Literal
import Hopf.StableRecognitionSetLinearCoordinates as Coordinates

-- Move an actual native differential to any specified literal
-- positive-degree coordinate.  All comparisons take place in the
-- genuine index set Nat × Nat, never in the universe of modules.
module At (B : Type) (F : B → Type) (M s a k : ℕ) where
  private
    module P = Family.Family B F M s
    module I = Index.At B F M s a k
    module D = Literal.At B F M s
    module R = Raw.Sections.Differential B F M s a k
    module C = Coordinates.On (isSet× isSetℕ isSetℕ) P.original

  module Into (A n : ℕ)
    (input : Path Family.Index I.source-index (A , suc n)) where

    private
      base-path : Path Family.Index
        (fst I.normalized-source , predℕ (snd I.normalized-source)) (A , n)
      base-path i = fst ((sym I.input-path ∙ input) i) ,
        predℕ (snd ((sym I.input-path ∙ input) i))

      source-path : Path Family.Index I.normalized-source (A , suc n)
      source-path i = fst (base-path i) , suc (snd (base-path i))

      target-path : Path Family.Index I.normalized-target (suc (s + A) , n)
      target-path i = suc (s + fst (base-path i)) , snd (base-path i)

    output : Path Family.Index I.target-index (suc (s + A) , n)
    output = I.output-path ∙ target-path

    opaque
      value : (q : Path Family.Index I.target-index (suc (s + A) , n))
        (x : fst (P.original I.source-index))
        → C.forward q (fst R.map x)
          ≡ fst (D.differential A n) (C.forward input x)
      value q x = sym (C.composite I.output-path target-path q (fst R.map x))
        ∙ cong (C.forward target-path) (I.value x)
        ∙ sym (D.Natural.forward-natural base-path (C.forward I.input-path x))
        ∙ cong (fst (D.differential A n))
            (C.composite I.input-path source-path input x)
