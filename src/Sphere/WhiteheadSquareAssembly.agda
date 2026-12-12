{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareAssembly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Sphere.Endgame using (w; WhiteheadSquareNotEven)
open import Sphere.WhiteheadSquareAxioms using (SqAxioms)
open import Sphere.WhiteheadSquareMoore
open import Sphere.WhiteheadSquareDetection
open import Sphere.WhiteheadSquareThreeCell

-- The three-cell argument is modular in cup detection.  The final
-- module discharges this input using the EM-only mod-2 Hopf invariant.
opaque
  WhiteheadSquare-from-A5-and-HopfCup : SqAxioms → OddHopfCupDetection → WhiteheadSquareNotEven
  WhiteheadSquare-from-A5-and-HopfCup ops bridge = PT.rec Empty.isProp⊥
    (λ { (x , even) → no-half x even })
    where
    no-pointed-half : (f : S₊∙ 7 →∙ S₊∙ 4)
      → w ≡ ·π' 6 ST.∣ f ∣₂ ST.∣ f ∣₂ → ⊥
    no-pointed-half f even = PT.rec Empty.isProp⊥
      (λ { (g , restriction) → PT.rec Empty.isProp⊥
        (λ { (x , nz) → ThreeCellOperations.no-nonzero-Sq⁴ ops g
          (Subcomplex.lift-class f g restriction x)
          (Subcomplex.WithSquares.nonzero-lifts f g restriction ops x nz) })
        (Detection.odd-Hopf-detects-Sq⁴ ops bridge f (half-Hopf-abs ST.∣ f ∣₂ even)) })
      (half-extends f even)

    no-half : (x : π' 7 (S₊∙ 4)) → w ≡ ·π' 6 x x → ⊥
    no-half = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → Empty.isProp⊥))) no-pointed-half
