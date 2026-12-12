{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveDegreeFour where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.LiftIndependence using (pull-comp)
open import Hopf.BoundedKunnethEvaluation using (K)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveProduct as Product
import Hopf.CriticalPrimitiveRanks as Ranks
import Hopf.FiberBottomRecognition as Bottom
import Hopf.FiberFiniteEM as Vanishing

G : Type
G = Core.P × (Core.K 4 × Core.K 5)
p : G → Core.P
p = fst
a : G → Core.K 4
a g = g .snd .fst

scale : ∀ {X : Type} → Bool → H 4 X → H 4 X
scale false x = zeroH 4
scale true x = x
normal : Bool → Bool → H 4 G
normal λ₂ η = plusH 4 (pullH 4 p (scale λ₂ (Core.yPow 2))) (pullH 4 a (scale η (Core.ι 4)))

private
  P : Pointed₀
  P = Core.P , Core.baseP 0
  B : Pointed₀
  B = K 4 ×∙ K 5
  cb : isConnected 5 (typ B)
  cb = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso 5)
    (isOfHLevel× 0 (isConnectedEM {G' = ℤ/2} 4) (isConnectedSubtr 5 1 (isConnectedEM {G' = ℤ/2} 5)))
  lP : Core.P → G
  lP x = x , pt B
  rB : typ B → G
  rB z = pt P , z
  lA : Core.K 4 → typ B
  lA x = x , pt (K 5)
  rC : Core.K 5 → typ B
  rC x = pt (K 4) , x
  L : H 4 G → H 4 Core.P
  L x = pullH 4 lP x
  T : H 4 G → H 4 (typ B)
  T x = pullH 4 rB x
  R : H 4 G → H 4 (Core.K 4)
  R x = pullH 4 lA (T x)

  zero-five : (x : H 4 (Core.K 5)) → x ≡ zeroH 4
  zero-five = Vanishing.connected-zero 3 5 (K 5) (isConnectedEM 5) ≤-refl
  pull-zero : ∀ {X Y : Type} n (f : X → Y) → pullH n f (zeroH n) ≡ zeroH n
  pull-zero n f = refl

  right-formula : (x : H 4 G) → T x ≡ pullH 4 fst (R x)
  right-formula x = Product.Axes.formula 4 5 4 (4 , refl) (2 , refl)
      (K 4) (K 5) (isConnectedEM 4) (isConnectedEM 5) (T x)
    ∙ cong₂ (plusH 4) (sym (pull-comp 4 fst lA (T x)))
        (sym (pull-comp 4 snd rC (T x))
          ∙ cong (pullH 4 snd) (zero-five (pullH 4 rC (T x))) ∙ pull-zero 4 snd)
    ∙ E.rUnitₕ 4 (pullH 4 fst (R x))

opaque
  formula : (x : H 4 G) → x ≡ plusH 4 (pullH 4 p (L x)) (pullH 4 a (R x))
  formula x = Product.Axes.formula 2 4 4 (1 , refl) (2 , refl)
      P B (isConnectedEM {G' = ℤAbGroup} 2) cb x
    ∙ cong₂ (plusH 4) (sym (pull-comp 4 fst lP x))
      (sym (pull-comp 4 snd rB x)
        ∙ cong (pullH 4 snd) (right-formula x) ∙ pull-comp 4 snd fst (R x))

  coordinates : (x : H 4 G) → Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ] (x ≡ normal λ₂ η)
  coordinates x = choose (Ranks.rank-P4 (L x)) (Bottom.At.rank 4 (3 , refl) (R x))
    where
    choose : (L x ≡ zeroH 4) ⊎ (L x ≡ Core.yPow 2)
      → (R x ≡ zeroH 4) ⊎ (R x ≡ Core.ι 4)
      → Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ] (x ≡ normal λ₂ η)
    choose (inl l) (inl r) = false , false , formula x ∙ cong₂ (plusH 4) (cong (pullH 4 p) l) (cong (pullH 4 a) r)
    choose (inl l) (inr r) = false , true , formula x ∙ cong₂ (plusH 4) (cong (pullH 4 p) l) (cong (pullH 4 a) r)
    choose (inr l) (inl r) = true , false , formula x ∙ cong₂ (plusH 4) (cong (pullH 4 p) l) (cong (pullH 4 a) r)
    choose (inr l) (inr r) = true , true , formula x ∙ cong₂ (plusH 4) (cong (pullH 4 p) l) (cong (pullH 4 a) r)
