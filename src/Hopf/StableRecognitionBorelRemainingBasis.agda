{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelRemainingBasis where

-- The existing next-page representative of a basis vector is exactly
-- ONE specified current basis vector: insert the units at the deleted
-- factors after applying the original remaining-basis inverse.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Hopf.StableRecognitionBorelLinear using (run; single)
open import Hopf.StableRecognitionBorelFinite using (Output; insert)
open import Hopf.StableRecognitionBorelGrading using (marks)
import Hopf.StableRecognitionBorelGrading as Grading
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelRepresentatives as Representatives

module At (pool : Count.Pool) (k p q : ℕ) where
  private
    module R = Representatives.Step pool k p q
    module W = R.A.Current.W
    module G = Grading.At (suc k)
    es = Count.advance k pool
    ls = Count.labels (suc k) es

  remaining : R.A.Next.C.Basis → W.B.Basis
  remaining = Iso.inv R.A.remaining-next-iso

  inserted : W.B.Basis → W.C.Basis
  fst (inserted b) = G.insert-basis ls (fst b)
  snd (inserted b) =
    (fst (G.insert-grade ls (fst b)) ∙ fst (snd b))
    , (snd (G.insert-grade ls (fst b)) ∙ snd (snd b))

  insertion-single : (b : W.B.Basis)
    → run W.insertion (single b) ≡ single (inserted b)
  insertion-single b = cong (run W.C.project)
      (cong (run (insert (marks ls))) (W.B.include-single b) ∙ G.insert-value ls (fst b))
    ∙ W.C.project-single (fst (inserted b)) (snd (inserted b))

  basis : R.A.Next.C.Basis → W.C.Basis
  basis b = inserted (remaining b)

  source-value : (b : R.A.Next.C.Basis)
    → fst (R.remaining-basis-cycle b) ≡ single (basis b)
  source-value b = cong (run W.insertion) (R.A.Renaming.backward-basis b)
    ∙ insertion-single (remaining b)

  output : R.A.Next.C.Basis → Output (marks ls)
  output b = fst (remaining b)

  inserted-value : (b : R.A.Next.C.Basis)
    → fst (basis b) ≡ G.insert-basis ls (output b)
  inserted-value b = refl

  next-value : (b : R.A.Next.C.Basis)
    → Count.next-basis (suc k) es (output b) ≡ fst b
  next-value b = cong fst (Iso.sec R.A.remaining-next-iso b)
