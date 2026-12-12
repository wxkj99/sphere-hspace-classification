{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; module PlusBis)
open PlusBis using (+'≡+)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; ⋀→Smash)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Hopf.SmashCup as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLifting as Lifting
import Hopf.StableRecognitionSmashConnectivity as Connectivity

module At (A : Type) (M N a b : ℕ) where
  module Left = Tower.At (Mapping.Mapping A M)
  module Right = Tower.At (Mapping.Mapping A N)
  module Target = Tower.At (Mapping.Mapping A (M + N))

  Domain : Pointed₀
  Domain = Left.space∙ a ⋀∙ Right.space∙ b

  evaluate-left : (x : A) → Left.space∙ a →∙ EM∙ ℤ/2 M
  evaluate-left x = (λ z → fst z x) , refl

  evaluate-right : (x : A) → Right.space∙ b →∙ EM∙ ℤ/2 N
  evaluate-right x = (λ z → fst z x) , refl

  module External (x : A) = Cup.External (Left.space∙ a) (Right.space∙ b)
    M N (M + N) (+'≡+ M N) (evaluate-left x) (evaluate-right x)

  ordinary : Domain →∙ Mapping.Mapping A (M + N)
  fst ordinary z x = External.representative x (⋀→Smash z)
  snd ordinary = refl

  module Lifted = Lifting.Lifting Domain (Mapping.Mapping A (M + N)) (a + b)
    (Connectivity.smash-connected a b (Left.space∙ a) (Right.space∙ b)
      (Left.connected a) (Right.connected b))

  -- A concrete center of the contractible fiber includes the equality
  -- to the prescribed cup product.  It is not an unspecified pairing.
  pairing : Domain →∙ Target.space∙ (a + b)
  pairing = fst (fst (Lifted.unique-lift ordinary))

  projects : Lifted.forget pairing ≡ ordinary
  projects = snd (fst (Lifted.unique-lift ordinary))

  product-value : (u : Left.Space a) (v : Right.Space b) (x : A)
    → fst (fst pairing (inr (u , v))) x
      ≡ subst (EM ℤ/2) (+'≡+ M N)
        (Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = M} {m = N} (fst u x) (fst v x))
  product-value u v x = cong (λ g → g x)
    (funExt⁻ (cong fst projects) (inr (u , v)))

module Sections (B : Type) (F : B → Type) (M N a b : ℕ) where
  module S = Tower.Sections B F M
  module T = Tower.Sections B F N
  module U = Tower.Sections B F (M + N)

  product : S.Stage a → T.Stage b → U.Stage (a + b)
  product s t z = fst (At.pairing (F z) M N a b) (inr (s z , t z))

  total-value : (s : S.Stage a) (t : T.Stage b) (z : Σ B F)
    → U.total-map (a + b) (product s t) z
      ≡ subst (EM ℤ/2) (+'≡+ M N)
        (Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = M} {m = N}
          (S.total-map a s z) (T.total-map b t z))
  total-value s t (z , x) = At.product-value (F z) M N a b (s z) (t z) x

