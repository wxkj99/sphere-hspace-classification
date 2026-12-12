{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup using (Group→AbGroup)
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (πHom; πGr; π-comm)
import Cubical.Homotopy.Group.LES as LES
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedProductCoordinates as Family
import Hopf.StableRecognitionWhiteheadLongLESCoordinates as Coordinates

-- Literal long J after literal long K at positive homotopy degrees.
-- The only change here is the actual long-fiber coordinate, whose LES
-- normalization was proved separately for the specified equivalence.
module At (B : Type) (F : B → Type) (M s : ℕ) where
  module P = Family.Family B F M s
  private module C (a n : ℕ) = Coordinates.At B F M a s n

  differential : (a n : ℕ)
    → LeftModuleHom (P.original (a , suc n)) (P.original (suc (s + a) , n))
  differential a n = compLeftModuleHom (C.D.long-k a (suc n))
    (C.D.long-j (suc (s + a)) n)

  strict-differential : (a n : ℕ)
    → LeftModuleHom (P.strict (a , suc n)) (P.strict (suc (s + a) , n))
  strict-differential a n = compLeftModuleHom
    (Integral.linear
      {B = Group→AbGroup (πGr (suc (suc n)) (C.R.Actual.F.source-upper a (suc n))) (π-comm (suc n))}
      (πHom (suc (suc n)) (C.include a (suc n))))
    (Integral.linear (LES.πLES.B→fib (C.S.section-transition (suc (s + a)) n) (suc n)))

  opaque
    square : (a n : ℕ) (x : fst (P.original (a , suc n)))
      → fst (P.map (suc (s + a) , n)) (fst (differential a n) x)
        ≡ fst (strict-differential a n) (fst (P.map (a , suc n)) x)
    square a n x = C.j-forward (suc (s + a)) n (fst (C.D.long-k a (suc n)) x)
      ∙ cong (fst (LES.πLES.B→fib (C.S.section-transition (suc (s + a)) n) (suc n)))
          (sym (C.k-forward a (suc n) x))

  module Natural = Reindex {I = Family.Index}
    (λ i → P.original (fst i , suc (snd i)))
    (λ i → P.original (suc (s + fst i) , snd i))
    (λ i → differential (fst i) (snd i))
