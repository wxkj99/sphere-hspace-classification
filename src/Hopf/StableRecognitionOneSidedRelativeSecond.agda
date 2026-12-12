{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOneSidedRelativeSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; ⋀CommIso; ⋀comm→∙; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionOneSidedRelativePairing as First
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionSmashLoopSwap as Swap

-- The right-hand one-sided construction has its own verified input
-- formula.  Agreement with the original two-fiber product, including
-- its orientation, must still be established separately.
module At (A : Pointed₀) (B : Type) (f : typ A → B) (X Z : Pointed₀)
  (low : X ⋀∙ (B , f (pt A)) →∙ Z)
  (contractible : isContr (X ⋀∙ A →∙ Z))
  (homogeneous : isHomogeneous Z) where

  B∙ : Pointed₀
  B∙ = B , f (pt A)

  swap : X ⋀∙ A ≃∙ A ⋀∙ X
  swap = isoToEquiv ⋀CommIso , refl

  swapped-contractible : isContr (A ⋀∙ X →∙ Z)
  swapped-contractible = isOfHLevelRetractFromIso 0
    (invIso (post∘∙equiv swap)) contractible

  module F = First.At A B f X Z (low ∘∙ ⋀comm→∙) swapped-contractible

  pairing : X ⋀∙ fiber∙ F.arrow →∙ Ω Z
  pairing = F.pairing ∘∙ ⋀comm→∙

  opaque
    connect-input : pairing ∘∙ (idfun∙ X ⋀→∙ F.C.F.simple)
      ≡ Second.At.loop-second X B∙ Z low
    connect-input =
      (⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ _ _ → refl)
      ∙ cong (_∘∙ ⋀comm→∙) F.connect-input
      ∙ Swap.At.loop-swap X B∙ Z low homogeneous
