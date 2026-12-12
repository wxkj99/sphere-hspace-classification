{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelWhiteheadOrdinaryProduct where

-- The actual cover-valued Whitehead pairing projects to the original
-- mapping-space smash cup.  The full pointed square is followed by
-- naturality of the implemented integral product in all three maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadPairing as Whitehead
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Post
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingCupSelected as Cast

module At (A : Type) (M N a b : ℕ) where
  private
    module W = Whitehead.At A M N a b
    module S = Native.At A M N
    module C = Cast.At A

  Left Right Target : Pointed₀
  Left = W.Left.space∙ a
  Right = W.Right.space∙ b
  Target = W.Target.space∙ (a + b)

  left : Left →∙ S.X
  left = fst , refl

  right : Right →∙ S.Y
  right = fst , refl

  output : Target →∙ Mapping.Mapping A (M + N)
  output = fst , refl

  degree-cast : S.Z →∙ Mapping.Mapping A (M + N)
  degree-cast = C.cast (+'≡+ M N)

  native-sum : S.X ⋀∙ S.Y →∙ Mapping.Mapping A (M + N)
  native-sum = degree-cast ∘∙ S.smash

  private
    homogeneous : isHomogeneous (Mapping.Mapping A (M + N))
    homogeneous = isHomogeneousPi (λ _ → isHomogeneousEM (M + N))
    first = native-sum ∘∙ (left ⋀→∙ id∙ S.Y)
    crossed = first ∘∙ (id∙ Left ⋀→∙ right)

  opaque
    square : output ∘∙ W.pairing ≡ native-sum ∘∙ (left ⋀→∙ right)
    square = ⋀→∙Homogeneous≡ homogeneous (λ x y → funExt λ z →
      W.product-value x y z
        ∙ sym (cong (subst (EM ℤ/2) (+'≡+ M N)) (S.value (fst x) (fst y) z)))

  private
    assembled : crossed ≡ native-sum ∘∙ (left ⋀→∙ right)
    assembled = ⋀→∙Homogeneous≡ homogeneous (λ _ _ → refl)

  module InDegree (n j : ℕ) where
    private
      module P = Pairing.At Left Right Target W.pairing n j
      module Q = Pairing.At S.X S.Y S.Z S.smash n j
      module O = Post.At.InDegree Left Right Target (Mapping.Mapping A (M + N))
        W.pairing output homogeneous n j
      module I = Input.First.InDegree Left S.X S.Y (Mapping.Mapping A (M + N))
        left native-sum homogeneous n j
      module J = Input.Second.InDegree Left Right S.Y (Mapping.Mapping A (M + N))
        right first homogeneous n j
      module K = Post.At.InDegree S.X S.Y S.Z (Mapping.Mapping A (M + N))
        S.smash degree-cast homogeneous n j

    opaque
      formula : (x : fst (πGr (suc n) Left)) (y : fst (πGr (suc j) Right))
        → fst (πHom (suc P.degree) output) (P.product x y)
          ≡ fst (πHom (suc Q.degree) degree-cast)
            (Q.product (fst (πHom (suc n) left) x) (fst (πHom (suc j) right) y))
      formula x y = sym (O.product x y)
        ∙ cong (λ μ → Pairing.At.product Left Right (Mapping.Mapping A (M + N)) μ n j x y)
            (square ∙ sym assembled)
        ∙ J.product x y
        ∙ I.product x (fst (πHom (suc j) right) y)
        ∙ K.product (fst (πHom (suc n) left) x) (fst (πHom (suc j) right) y)
