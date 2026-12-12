{-# OPTIONS --safe --lossy-unification #-}
module Hopf.HopfConnectingNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as PO
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import LW.CohBase using (H; cupH; pullH)
open import LW.AdemAlgebra using (pull-cup)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.LoopingAction using (τ)
import Hopf.HopfUniversalSquare as Universal
import Hopf.CriticalPrimitiveUniversalSmash as Lowest
import Hopf.HopfCofiberSequence as Sequence
import Hopf.HopfCofiberNaturality as Naturality

module At (b : EM ℤ/2 3) where
  module L = Lowest.At b
  module S = Sequence.At (EM ℤ/2 3 , b) (isConnectedEM {G' = ℤ/2} 3)

  loop-class : τ (EM ℤ/2 3 , b) 2 Universal.ι ≡ L.x
  loop-class = refl

  opaque
    normalization : S.δ L.generator ≡ Universal.square-class
    normalization = PT.rec (ST.squash₂ _ _) choose
      (S.kernel-suspension Universal.square-class (Universal.suspension-zero-at b))
      where
      choose : Σ[ z ∈ H 4 (L.G ⋀ L.G) ] (S.δ z ≡ Universal.square-class)
        → S.δ L.generator ≡ Universal.square-class
      choose (z , image) = PT.rec (ST.squash₂ _ _) use (L.rank z)
        where
        use : (z ≡ zeroH 4) ⊎ (z ≡ L.generator) → S.δ L.generator ≡ Universal.square-class
        use (inl killed) = Empty.rec (Universal.nonzero
          (sym image ∙ cong S.δ killed ∙ S.δ-zero))
        use (inr generator) = cong S.δ (sym generator) ∙ image

    generator-nonzero : ¬ (L.generator ≡ zeroH 4)
    generator-nonzero killed = Universal.nonzero
      (sym normalization ∙ cong S.δ killed ∙ S.δ-zero)

-- This is the normalized cup cross class for an actual representative
-- of u in H³(X). Its boundary is the actual cup square u², and its
-- product restriction is τu on both factors.
module ForMap (X : Pointed₀) (connected : isConnected 4 (typ X))
  (f : typ X → EM ℤ/2 3) where
  module N = Naturality.At X connected f
  module U = At (f (pt X))
  G = Ω X
  u : H 3 (typ X)
  u = ST.∣ f ∣₂
  x : H 2 (typ G)
  x = τ X 2 u
  cross : H 4 (G ⋀ G)
  cross = pullH 4 N.smash-map U.L.generator

  opaque
    boundary : N.SX.δ cross ≡ cupH 3 3 u u
    boundary = sym (N.δ-natural U.L.generator) ∙ cong (pullH 6 f) U.normalization

    restriction : pullH 4 PO.inr cross
      ≡ cupH 2 2 (pullH 2 fst x) (pullH 2 snd x)
    restriction = exchange U.L.generator ∙ cong (pullH 4 pair-map) U.L.restriction
      ∙ pull-cup 2 2 pair-map (pullH 2 fst U.L.x) (pullH 2 snd U.L.x)
      ∙ cong₂ (cupH 2 2) (first U.L.x) (second U.L.x)
      ∙ cong₂ (cupH 2 2)
        (cong (pullH 2 fst) (sym loop-class)) (cong (pullH 2 snd) (sym loop-class))
      where
      pair-map : typ G × typ G → typ N.GY × typ N.GY
      pair-map (a , b) = N.loop-map a , N.loop-map b
      exchange : (z : H 4 (N.GY ⋀ N.GY))
        → pullH 4 PO.inr (pullH 4 N.smash-map z) ≡ pullH 4 pair-map (pullH 4 PO.inr z)
      exchange = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
      first : (z : H 2 (typ N.GY))
        → pullH 2 pair-map (pullH 2 fst z) ≡ pullH 2 fst (pullH 2 N.loop-map z)
      first = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
      second : (z : H 2 (typ N.GY))
        → pullH 2 pair-map (pullH 2 snd z) ≡ pullH 2 snd (pullH 2 N.loop-map z)
      second = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
      loop-class : x ≡ pullH 2 N.loop-map U.L.x
      loop-class = N.loop-natural 2 Universal.ι ∙ cong (pullH 2 N.loop-map) U.loop-class
