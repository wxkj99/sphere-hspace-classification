{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelIndexedOrdinaryCoordinates where

-- An ordinary coordinate is a genuine family on the valid indices.
-- Compare two routes through a SET of numerical indices; the module
-- universe is never assumed to be a set.  The statement is for every
-- element, independently of any coefficient basis or pure insertion.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionSetLinearCoordinates as Coordinates

module At {ℓ ℓI ℓJ ℓT : Level} {R : Ring ℓ}
  {I : Type ℓI} (set : isSet I) (A : I → LeftModule R ℓ)
  (Valid : Type ℓJ) (index : Valid → I) (T : Type ℓT)
  (ordinary : (j : Valid) → fst (A (index j)) → T) where
  private module C = Coordinates.On set A

  natural : {j k : Valid} (p : j ≡ k) (x : fst (A (index j)))
    → ordinary k (C.forward (cong index p) x) ≡ ordinary j x
  natural {j} p = J
    (λ k p → (x : fst (A (index j)))
      → ordinary k (C.forward (cong index p) x) ≡ ordinary j x)
    (λ x → cong (ordinary j) (C.forward-refl x)) p

  compare : {i : I} {j k : Valid} (p : i ≡ index j) (q : i ≡ index k)
    (r : j ≡ k) (x : fst (A i))
    → ordinary j (C.forward p x) ≡ ordinary k (C.forward q x)
  compare p q r x = sym (natural r (C.forward p x))
    ∙ cong (ordinary _) (C.composite p (cong index r) q x)
