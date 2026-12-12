{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelDoubleLoopProduct where

-- Decode BOTH target loops of the actual first(second(mu)) smash
-- pairing.  This is an integral identity: the right-loop sign and
-- the exact height transport are retained in the statement.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substCommSlice; substComposite)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionSmashLoopFirstProduct as FirstProduct
import Hopf.StableRecognitionSmashLoopSecondProduct as SecondProduct
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionLoopCoordinateSuccessor as Coordinates
import Hopf.StableRecognitionLESBasicSign as Sign

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) (n j : ℕ) where
  private
    k = suc (suc n)
    module R = Second.At X Y Z μ
    module F = First.At X (Ω Y) (Ω Z) R.loop-second
    module P = Integral.At (Ω X) (Ω Y) (Ω (Ω Z)) F.loop-first n j
    module Q = Integral.At X (Ω Y) (Ω Z) R.loop-second (suc n) j
    module O = Integral.At X Y Z μ (suc n) (suc j)
    module One = FirstProduct.At X (Ω Y) (Ω Z) R.loop-second n j
    module Two = SecondProduct.At X Y Z μ (suc n) j

  degree ordinary-degree : ℕ
  degree = P.degree
  ordinary-degree = O.degree

  degree-path : ordinary-degree ≡ suc (suc degree)
  degree-path = Coordinates.height-successor (suc k) j
    ∙ cong suc (Coordinates.height-successor k j)

  pairing : Ω X ⋀∙ Ω Y →∙ Ω (Ω Z)
  pairing = F.loop-first

  product : fst (πGr (suc n) (Ω X)) → fst (πGr (suc j) (Ω Y))
    → fst (πGr (suc degree) (Ω (Ω Z)))
  product = P.product

  target : fst (πGr (suc degree) (Ω (Ω Z)))
    → fst (πGr (suc (suc (suc degree))) Z)
  target x = Iso.fun (fst (GrIso-πΩ-π {A = Z} (suc (suc degree))))
    (Iso.fun (fst (GrIso-πΩ-π {A = Ω Z} (suc degree))) x)

  ordinary : fst (πGr (suc n) (Ω X)) → fst (πGr (suc j) (Ω Y))
    → fst (πGr (suc ordinary-degree) Z)
  ordinary x y = O.product
    (Iso.fun (fst (GrIso-πΩ-π {A = X} (suc n))) x)
    (Iso.fun (fst (GrIso-πΩ-π {A = Y} (suc j))) y)

  private
    middle : fst (πGr (suc n) (Ω X)) → fst (πGr (suc j) (Ω Y))
      → fst (πGr (suc Q.degree) (Ω Z))
    middle x y = Q.product (Iso.fun (fst (GrIso-πΩ-π {A = X} (suc n))) x) y

  opaque
    formula : (x : fst (πGr (suc n) (Ω X))) (y : fst (πGr (suc j) (Ω Y)))
      → target (product x y)
        ≡ subst (λ d → fst (πGr (suc d) Z)) degree-path
          (Sign.sign (Second.odd (suc k)) (πGr (suc ordinary-degree) Z) (ordinary x y))
    formula x y =
        cong (Iso.fun (fst (GrIso-πΩ-π {A = Z} (suc (suc degree))))) (One.product x y)
      ∙ sym (substCommSlice
          (λ d → fst (πGr (suc d) (Ω Z)))
          (λ d → fst (πGr (suc (suc d)) Z))
          (λ d → Iso.fun (fst (GrIso-πΩ-π {A = Z} (suc d))))
          (Coordinates.height-successor k j) (middle x y))
      ∙ cong (subst (λ d → fst (πGr (suc (suc d)) Z))
          (Coordinates.height-successor k j))
          (Two.product (Iso.fun (fst (GrIso-πΩ-π {A = X} (suc n))) x) y)
      ∙ sym (substComposite (λ d → fst (πGr (suc d) Z))
          (Coordinates.height-successor (suc k) j)
          (cong suc (Coordinates.height-successor k j))
          (Sign.sign (Second.odd (suc k)) (πGr (suc ordinary-degree) Z) (ordinary x y)))
