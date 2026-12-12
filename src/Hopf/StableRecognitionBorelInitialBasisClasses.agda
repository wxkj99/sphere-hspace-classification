{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialBasisClasses where

-- The SAME initial tensor basis and its actual named term have exactly
-- the specified original base/fibre monomial classes.  Both original
-- degree paths are retained.  No recognition hypothesis is used here.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import LW.CohBase using (H)
open import Hopf.StableRecognition using (K; classOf)
open import Hopf.StableRecognitionIndices using (Mon)
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelActualBasis as Basis
import Hopf.StableRecognitionBorelInitialBasis as Coordinates
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelNamedFactors as Names
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelInitialNamedProducts as Values
import Hopf.StableRecognitionBorelFiberPoolProduct as Fiber

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    module A = Pool.At m positive Q
    module Y = Basis.At m positive Q
    module I = Coordinates.At m positive Q
    module N = Named.At m positive Q
    module NF = Names.At m positive Q
    module V = Values.At m positive Q
    module F = Fiber.At m positive Q
    module TB = Total.On (K (suc m))
    module TF = Total.On (K m)

  module Pair (p q : ℕ) (bound : q ≤ Q) where
    private module B = Y.AnyDegree p

    source : A.BottomBasis p → Mon m q → Graded.At.C.Basis 1 (Count.labels 1 A.B.pool) p q
    source b z = Iso.inv (I.initial-basis-iso p q bound) (b , z)

    horizontal : (b : A.BottomBasis p) (z : Mon m q)
      → N.T.p (N.actual 0 (fst (source b z))) ≡ p
    horizontal b z = N.expression-p 0 A.B.pool (NF.remaining 0) (fst (source b z))
      ∙ fst (snd (source b z))

    vertical : (b : A.BottomBasis p) (z : Mon m q)
      → N.T.q (N.actual 0 (fst (source b z))) ≡ q
    vertical b z = N.expression-q 0 A.B.pool (NF.remaining 0) (fst (source b z))
      ∙ snd (snd (source b z))

    base-class : (b : A.BottomBasis p) (z : Mon m q)
      → subst (λ d → H d (K (suc m))) (horizontal b z)
          (V.base (N.actual 0 (fst (source b z))))
        ≡ classOf (B.original-monomial b)
    base-class b z = TB.injective
      (TB.embed-cast (horizontal b z) _
        ∙ V.base-value (fst e) (fst c)
        ∙ sym (B.actual-y-powers b)
        ∙ cong TB.embed (Y.Y.monomial-alignment (B.y-monomial b))
        ∙ cong (λ x → TB.embed (classOf x))
          (Iso.sec (Y.Y.monomial-iso p) (B.original-monomial b)))
      where
      e = Iso.fun (A.B.bottom-exponent-iso p) b
      c = Iso.inv (I.fiber-basis-iso q bound) z

    fiber-class : (b : A.BottomBasis p) (z : Mon m q)
      → subst (λ d → H d (K m)) (vertical b z)
          (V.fiber (N.actual 0 (fst (source b z))))
        ≡ classOf z
    fiber-class b z = TF.injective
      (TF.embed-cast (vertical b z) _
        ∙ V.fiber-value (fst e) (fst c)
        ∙ sym (F.class-product q bound c)
        ∙ cong (λ x → TF.embed (classOf x)) (Iso.sec (I.fiber-basis-iso q bound) z))
      where
      e = Iso.fun (A.B.bottom-exponent-iso p) b
      c = Iso.inv (I.fiber-basis-iso q bound) z
