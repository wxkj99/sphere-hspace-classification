{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneSidedRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (suc-≤-suc; zero-≤)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Pairing
import Hopf.StableRecognitionWhiteheadDoubleConnect as Connect
import Hopf.StableRecognitionWhiteheadOneFiberConnect as OneConnect
import Hopf.StableRecognitionWhiteheadCanonicalRestriction as Restriction
import Hopf.StableRecognitionWhiteheadDoubleConnectExtensionality as Ext

-- Both stages are positive, as they are in the guarded finite window.
-- This does not assert an unrestricted a=b=0 geometric product law.
-- The maps L/R/T are the original composite-arrow restrictions, with
-- their specified long and adjacent-arrow fiber coordinates retained.
module At (A : Type) (M N w v u : ℕ) where
  a b : ℕ
  a = suc w
  b = suc v

  module Long = Pairing.First A M N a v u
  module Short = Pairing.First A M N a v 0
  module DL = Connect.At A M N a v u
  module DS = Connect.At A M N a v 0
  module CL = OneConnect.Right A M N a v u
  module CS = OneConnect.Right A M N a v 0
  module L = Restriction.At (Mapping.Mapping A M) a u
  module R = Restriction.At (Mapping.Mapping A N) b u
  module T = Restriction.At (Mapping.Mapping A (M + N)) (a + b) u
  module E = Ext.At (Mapping.Mapping A M) (Mapping.Mapping A N)
    (Mapping.Mapping A (M + N)) w v u 0 (suc-≤-suc zero-≤)

  compatibility : Ω→ T.map ∘∙ Long.pairing
    ≡ Short.pairing ∘∙ (L.map ⋀→∙ R.map)
  compatibility = E.maps _ _
    (⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p q →
      cong (fst (Ω→ T.map))
        (cong (λ h → fst h (inr (p , q))) DL.double-connect)
      ∙ sym (cong (λ h → fst h (fst DL.double-loop (inr (p , q))))
          (Ω→∘∙ T.map CL.target-connect))
      ∙ cong (λ h → fst (Ω→ h) (fst DL.double-loop (inr (p , q)))) T.connect
      ∙ sym (cong (λ h → fst h (inr (p , q))) DS.double-connect)
      ∙ cong (λ xy → fst Short.pairing (inr xy))
          (sym (cong₂ _,_ (L.connect-value p) (R.connect-value q))))
