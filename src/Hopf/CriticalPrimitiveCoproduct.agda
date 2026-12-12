{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveCoproduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.ActionLaws using (zeroH; plusH)
open import Hopf.LoopingAction using (τ)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveDegreeFour as Four
import Hopf.CriticalPrimitiveFourTransport as FourTransport
import Hopf.HopfCoproductRecognition as Recognition

-- The equivalence is only used for the H⁴ basis. All coproducts are
-- computed using the actual loop multiplication on X.
module At (X : Pointed₀) (connected : isConnected 4 (typ X))
  (f : typ X → EM ℤ/2 3) (equivalence : typ (Ω X) ≃ Four.G) where
  module R = Recognition.At X connected f
  module T = FourTransport.At (typ (Ω X)) equivalence
  G : Type
  G = typ (Ω X)
  multiply : G × G → G
  multiply = R.R.opposite

  private
    scale-path : (bit : Bool) (z : H 4 G) → T.scale bit z ≡ R.scale bit z
    scale-path false z = refl
    scale-path true z = refl

  module Identify (bottom : T.x ≡ R.x) where
    opaque
      square-coordinate : T.x² ≡ R.x²
      square-coordinate = cong₂ (cupH 2 2) bottom bottom

    opaque
      coordinates : (z : H 4 G) → Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
        (z ≡ plusH 4 (R.scale λ₂ R.x²) (R.scale η T.a))
      coordinates z = choose (T.coordinates z)
        where
        choose : (Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
            (z ≡ plusH 4 (T.scale λ₂ T.x²) (T.scale η T.a)))
          → Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
            (z ≡ plusH 4 (R.scale λ₂ R.x²) (R.scale η T.a))
        choose (λ₂ , η , eq) = λ₂ , η , eq
          ∙ cong₂ (plusH 4) (scale-path λ₂ T.x² ∙ cong (R.scale λ₂) square-coordinate)
            (scale-path η T.a)

      square-nonzero : ¬ (R.x² ≡ zeroH 4)
      square-nonzero killed = T.square-nonzero (square-coordinate ∙ killed)

    opaque
      middle-coproduct : cupH 3 3 R.u R.u ≡ zeroH 6
        → pullH 4 multiply T.a ≡ plusH 4 (pullH 4 fst T.a)
          (plusH 4 (pullH 4 snd T.a) (cupH 2 2 (pullH 2 fst T.x) (pullH 2 snd T.x)))
      middle-coproduct square-zero = R.solve T.a (R.recognize T.a coordinates square-zero square-nonzero)
        ∙ cong (λ z → plusH 4 (pullH 4 fst T.a) (plusH 4 (pullH 4 snd T.a) z))
          (cong₂ (cupH 2 2) (cong (pullH 2 fst) (sym bottom)) (cong (pullH 2 snd) (sym bottom)))
