{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (Bool; false; true)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.ActionLaws using (zeroH; plusH)
open import Hopf.LiftIndependence using (pull-comp)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BoundedKunnethCohomologyBasis using (space)
open import Hopf.BoundedKunnethEvaluation using (K)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveCross as Cross
import Hopf.CriticalPrimitiveProduct as Product
import Hopf.CriticalPrimitiveKunneth as Kunneth
import Hopf.CriticalPrimitiveRanks as Ranks
import Hopf.CriticalPrimitiveBasis as Binary
import Hopf.DetectorSpace as Detector
import Hopf.DetectorPowers as Powers

G : Type
G = Core.P × (Core.K 4 × Core.K 5)
p : G → Core.P
p = fst
a : G → Core.K 4
a g = g .snd .fst
b : G → Core.K 5
b g = g .snd .snd

scale : ∀ {X : Type} (n : ℕ) → Bool → H n X → H n X
scale n false x = zeroH n
scale n true x = x

classes : H 6 Core.P → H 6 (Core.K 4) → H 2 Core.P → H 6 (Core.K 5) → H 6 G
classes l r c z = plusH 6 (pullH 6 p l)
  (plusH 6 (cupH 2 4 (pullH 2 p c) (pullH 4 a (Core.ι 4)))
    (plusH 6 (pullH 6 a r) (pullH 6 b z)))

normal : Bool → Bool → Bool → Bool → H 6 G
normal λ₃ η ξ ζ = classes (scale 6 λ₃ (Core.yPow 3)) (scale 6 ξ Ranks.sq2-ι4)
  (scale 2 η Core.y) (scale 6 ζ Ranks.sq1-ι5)

private
  P-connected : isConnected 3 Core.P
  P-connected = isConnectedEM {G' = ℤAbGroup} 2
  Pair : Pointed₀
  Pair = (Core.P × Core.K 4) , (Core.baseP 0 , pt (K 4))
  Pair-connected : isConnected 3 (typ Pair)
  Pair-connected = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso 3)
    (isOfHLevel× 0 P-connected (isConnectedSubtr 3 2 (isConnectedEM {G' = ℤ/2} 4)))
  G′ : Type
  G′ = typ Pair × Core.K 5
  reassoc : G′ → G
  reassoc ((x , u) , v) = x , u , v
  unassoc : G → G′
  unassoc (x , u , v) = (x , u) , v
  left : typ Pair → G′
  left xy = xy , pt (K 5)
  right : Core.K 5 → G′
  right v = pt Pair , v
  module Axes = Product.Axes 2 5 6 ≤-refl (4 , refl) Pair (K 5) Pair-connected (isConnectedEM 5)
  module PairClasses = Kunneth.At Cross.P∙ P-connected
  module V = Space (space 6 G)

  pairClass : H 6 Core.P → H 6 (Core.K 4) → H 2 Core.P → H 6 (typ Pair)
  pairClass l r c = plusH 6 (pullH 6 fst l)
    (plusH 6 (pullH 6 snd r) (cupH 2 4 (pullH 2 fst c) (pullH 4 snd (Core.ι 4))))

  reassoc-id : (x : H 6 G) → pullH 6 unassoc (pullH 6 reassoc x) ≡ x
  reassoc-id = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  reindex : (l : H 6 Core.P) (r : H 6 (Core.K 4)) (c : H 2 Core.P) (z : H 6 (Core.K 5))
    → pullH 6 unassoc (plusH 6 (pullH 6 fst (pairClass l r c)) (pullH 6 snd z))
    ≡ plusH 6 (plusH 6 (pullH 6 p l)
        (plusH 6 (pullH 6 a r) (cupH 2 4 (pullH 2 p c) (pullH 4 a (Core.ι 4)))))
      (pullH 6 b z)
  reindex = ST.elim4 (λ _ _ _ _ → ST.isSetPathImplicit) λ _ _ _ _ → refl

  reorder : (l r c z : H 6 G) → plusH 6 (plusH 6 l (plusH 6 r c)) z
    ≡ plusH 6 l (plusH 6 c (plusH 6 r z))
  reorder l r c z = sym (V.assoc l (plusH 6 r c) z)
    ∙ cong (plusH 6 l) (sym (V.assoc r c z) ∙ V.exchange r c z)

ClassData : H 6 G → Type
ClassData x = Σ[ l ∈ H 6 Core.P ] Σ[ r ∈ H 6 (Core.K 4) ]
  Σ[ c ∈ H 2 Core.P ] Σ[ z ∈ H 6 (Core.K 5) ] (x ≡ classes l r c z)
module ClassData {x : H 6 G} (d : ClassData x) where
  p-class : H 6 Core.P
  p-class = d .fst
  a-class : H 6 (Core.K 4)
  a-class = d .snd .fst
  cross-class : H 2 Core.P
  cross-class = d .snd .snd .fst
  b-class : H 6 (Core.K 5)
  b-class = d .snd .snd .snd .fst
  formula : x ≡ classes p-class a-class cross-class b-class
  formula = d .snd .snd .snd .snd

opaque
  decompose-classes : (x : H 6 G) → PT.∥ ClassData x ∥₁
  decompose-classes x = PT.map build (PairClasses.decompose y)
    where
    x′ : H 6 G′
    x′ = pullH 6 reassoc x
    y : H 6 (typ Pair)
    y = pullH 6 left x′
    z : H 6 (Core.K 5)
    z = pullH 6 right x′
    axes : x′ ≡ plusH 6 (pullH 6 fst y) (pullH 6 snd z)
    axes = Axes.formula x′ ∙ cong₂ (plusH 6)
      (sym (pull-comp 6 fst left x′)) (sym (pull-comp 6 snd right x′))
    build : PairClasses.Data y → ClassData x
    build d = PairClasses.left d , PairClasses.right d , PairClasses.coefficient d , z ,
      sym (reassoc-id x)
      ∙ cong (pullH 6 unassoc) (axes ∙ cong (λ t → plusH 6 (pullH 6 fst t) (pullH 6 snd z))
        (PairClasses.formula d))
      ∙ reindex (PairClasses.left d) (PairClasses.right d) (PairClasses.coefficient d) z
      ∙ reorder (pullH 6 p (PairClasses.left d)) (pullH 6 a (PairClasses.right d))
          (cupH 2 4 (pullH 2 p (PairClasses.coefficient d)) (pullH 4 a (Core.ι 4))) (pullH 6 b z)

private
  module P6 = Binary.Binary (zeroH 6) (Core.yPow 3) Ranks.rank-P6 (Powers.powers-nonzero 3)
  module P2 = Binary.Binary (zeroH 2) Core.y Ranks.rank-P2 Detector.y-nonzero
  module K4 = Binary.Binary (zeroH 6) Ranks.sq2-ι4 Ranks.rank-K4 Ranks.sq2-ι4-nonzero
  module K5 = Binary.Binary (zeroH 6) Ranks.sq1-ι5 Ranks.rank-K5 Ranks.sq1-ι5-nonzero
  scale-P6 : ∀ b → P6.scalar b ≡ scale 6 b (Core.yPow 3)
  scale-P6 false = refl
  scale-P6 true = refl
  scale-P2 : ∀ b → P2.scalar b ≡ scale 2 b Core.y
  scale-P2 false = refl
  scale-P2 true = refl
  scale-K4 : ∀ b → K4.scalar b ≡ scale 6 b Ranks.sq2-ι4
  scale-K4 false = refl
  scale-K4 true = refl
  scale-K5 : ∀ b → K5.scalar b ≡ scale 6 b Ranks.sq1-ι5
  scale-K5 false = refl
  scale-K5 true = refl

Coordinates : H 6 G → Type
Coordinates x = Σ[ λ₃ ∈ Bool ] Σ[ η ∈ Bool ] Σ[ ξ ∈ Bool ] Σ[ ζ ∈ Bool ] (x ≡ normal λ₃ η ξ ζ)
module Coordinates {x : H 6 G} (d : Coordinates x) where
  λ₃ η ξ ζ : Bool
  λ₃ = d .fst
  η = d .snd .fst
  ξ = d .snd .snd .fst
  ζ = d .snd .snd .snd .fst
  formula : x ≡ normal λ₃ η ξ ζ
  formula = d .snd .snd .snd .snd

opaque
  coordinates : (x : H 6 G) → PT.∥ Coordinates x ∥₁
  coordinates x = PT.map build (decompose-classes x)
    where
    build : ClassData x → Coordinates x
    build d = Iso.inv P6.equivalence (ClassData.p-class d) ,
      Iso.inv P2.equivalence (ClassData.cross-class d) ,
      Iso.inv K4.equivalence (ClassData.a-class d) ,
      Iso.inv K5.equivalence (ClassData.b-class d) ,
      ClassData.formula d ∙ λ i → classes
        ((sym (Iso.sec P6.equivalence (ClassData.p-class d)) ∙ scale-P6 _) i)
        ((sym (Iso.sec K4.equivalence (ClassData.a-class d)) ∙ scale-K4 _) i)
        ((sym (Iso.sec P2.equivalence (ClassData.cross-class d)) ∙ scale-P2 _) i)
        ((sym (Iso.sec K5.equivalence (ClassData.b-class d)) ∙ scale-K5 _) i)
