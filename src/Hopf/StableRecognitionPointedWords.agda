{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionPointedWords where

-- Actual pointed representatives of the words needed for transgression.
-- This constructs maps, rather than selecting a representative from the
-- set truncation defining cohomology.  The source and target classes are
-- identified with the existing RC.eval and dyadic cup powers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import LW.CohBase using (H; pullH)
open import Hopf.StableRecognition using (K; ι; generator)
open import Hopf.StableRecognitionIndices using (Weight; rawWord; Gen; gdegree)
open import Hopf.LocalSquares using (pointedSquare)
open import Hopf.LoopingAction using (τ; τ-pointed; τ-raw)
open import Hopf.Dimensions using (pow2)
import Hopf.RawCompatibility as RC
import Hopf.AdemPresentation as A
import Hopf.StableRecognitionStep as Step
import Hopf.StableRecognitionTransgression as Words
import Hopf.StableRecognitionTransgressionPower as Powers

private
  align : ∀ m i j → (m + j) + i ≡ m + (i + j)
  align m i j = sym (+-assoc m j i) ∙ cong (m +_) (+-comm j i)

pointed-word : (m : ℕ) (w : List ℕ) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 (m + Weight w)
pointed-word m [] = pointedSquare 0 m
pointed-word m (a ∷ w) = subst (λ d → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d)
  (align m a (Weight w)) (pointedSquare a (m + Weight w) ∘∙ pointed-word m w)

private
  class-cast : ∀ m {d e} (p : d ≡ e) (f : EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d)
    → ST.∣ fst (subst (λ j → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 j) p f) ∣₂
      ≡ subst (λ j → H j (K m)) p ST.∣ fst f ∣₂
  class-cast m p f = sym (substCommSlice
    (λ j → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 j) (λ j → H j (K m))
    (λ j g → ST.∣ fst g ∣₂) p f)

opaque
  word-class : (m : ℕ) (w : List ℕ)
    → ST.∣ fst (pointed-word m w) ∣₂ ≡ RC.eval m (rawWord w) (ι m)
  word-class m [] = refl
  word-class m (a ∷ w) = class-cast m (align m a (Weight w))
      (pointedSquare a (m + Weight w) ∘∙ pointed-word m w)
    ∙ cong (subst (λ j → H j (K m)) (align m a (Weight w)))
      (cong (RC.eval (m + Weight w) (A.sq a)) (word-class m w))

module Successor (n : ℕ) (positive : 0 < n) where
  private
    module W = Words.Successor n positive
    module P = Powers.Successor n positive
    module V = Powers.At (K n) n positive (ι n)
    module D = Powers.Powers (K n)
    module C = Step.Comparison n

  fibre-degree : (s : ℕ) → Gen n → ℕ
  fibre-degree s x = pow2 s · gdegree x

  opaque
    theta : (s : ℕ) (x : Gen n)
      → EM∙ ℤ/2 (suc n) →∙ EM∙ ℤ/2 (suc (fibre-degree s x))
    theta s x = subst (λ j → EM∙ ℤ/2 (suc n) →∙ EM∙ ℤ/2 j)
      (cong suc (W.transgression-degree s (fst x)))
      (pointed-word (suc n) (W.Jword s (fst x)))

    theta-class : ∀ s x → ST.∣ fst (theta s x) ∣₂ ≡ P.higher-class s x
    theta-class s x = class-cast (suc n)
        (cong suc (W.transgression-degree s (fst x)))
        (pointed-word (suc n) (W.Jword s (fst x)))
      ∙ cong (subst (λ j → H j (K (suc n)))
          (cong suc (W.transgression-degree s (fst x))))
        (word-class (suc n) (W.Jword s (fst x)))

  -- This is the actual map on path-fibration fibres after the fixed
  -- EM-to-loop and loop-to-EM identifications, including theta's base path.
  fibre-map : (s : ℕ) (x : Gen n) → K n → K (fibre-degree s x)
  fibre-map s x z = ΩEM+1→EM {G = ℤ/2} (fibre-degree s x)
    (fst (Ω→ (theta s x)) (C.enc z))

  private
    loop-class : (d : ℕ) → H (suc d) (K (suc n)) → H d (K n)
    loop-class d a = pullH d C.enc (τ C.Y d a)

    loop-cast : ∀ {d e} (p : d ≡ e) (a : H (suc d) (K (suc n)))
      → loop-class e (subst (λ j → H j (K (suc n))) (cong suc p) a)
        ≡ subst (λ j → H j (K n)) p (loop-class d a)
    loop-cast p a = sym (substCommSlice
      (λ j → H (suc j) (K (suc n))) (λ j → H j (K n)) loop-class p a)

    word-loop : (w : List ℕ)
      → loop-class (n + Weight w) (RC.eval (suc n) (rawWord w) (ι (suc n)))
        ≡ RC.eval n (rawWord w) (ι n)
    word-loop w = cong (pullH (n + Weight w) C.enc)
        (τ-raw C.Y n (rawWord w) (ι (suc n)))
      ∙ sym (C.natural n (rawWord w) (τ C.Y n (ι (suc n))))
      ∙ cong (RC.eval n (rawWord w)) C.identity

  opaque
    fibre-class : ∀ s x
      → pullH (fibre-degree s x) (fibre-map s x) (ι (fibre-degree s x))
        ≡ D.dyadic s (gdegree x) (generator x)
    fibre-class s x = sym (cong (pullH (fibre-degree s x) C.enc)
        (τ-pointed C.Y (fibre-degree s x) (theta s x)))
      ∙ cong (loop-class (fibre-degree s x)) (theta-class s x)
      ∙ loop-cast (W.transgression-degree s (fst x))
          (RC.eval (suc n) (rawWord (W.Jword s (fst x))) (ι (suc n)))
      ∙ cong (subst (λ j → H j (K n)) (W.transgression-degree s (fst x)))
          (word-loop (W.Jword s (fst x)))
      ∙ V.power-value s (fst x)
