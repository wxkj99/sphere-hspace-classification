{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; pullH; cupH)
open import Hopf.ActionLaws using (zeroH; plusH)
open import Hopf.LiftIndependence using (pull-comp; const-zero)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveRanks as Ranks
open import Hopf.CriticalPrimitiveCoordinates

inc-a : Core.K 4 → G
inc-a u = Core.baseP 0 , u , 0ₖ 5
inc-b : Core.K 5 → G
inc-b v = Core.baseP 0 , 0ₖ 4 , v

private
  id-pull : ∀ {X : Type} n (x : H n X) → pullH n (λ x → x) x ≡ x
  id-pull n = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
  pull-classes : ∀ {X : Type} (f : X → G) l r c z
    → pullH 6 f (classes l r c z)
    ≡ plusH 6 (pullH 6 f (pullH 6 p l))
      (plusH 6 (pullH 6 f (cupH 2 4 (pullH 2 p c) (pullH 4 a (Core.ι 4))))
        (plusH 6 (pullH 6 f (pullH 6 a r)) (pullH 6 f (pullH 6 b z))))
  pull-classes f = ST.elim4 (λ _ _ _ _ → ST.isSetPathImplicit) λ _ _ _ _ → refl
  cross-a : (c : H 2 Core.P)
    → pullH 6 inc-a (cupH 2 4 (pullH 2 p c) (pullH 4 a (Core.ι 4))) ≡ zeroH 6
  cross-a c = natural c
    ∙ cong (λ t → cupH 2 4 t (Core.ι 4)) (const-zero 2 (1 , refl) (Core.baseP 0) c)
    ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 (Core.ι 4)
    where
    natural : (c : H 2 Core.P)
      → pullH 6 inc-a (cupH 2 4 (pullH 2 p c) (pullH 4 a (Core.ι 4)))
      ≡ cupH 2 4 (pullH 2 (λ _ → Core.baseP 0) c) (Core.ι 4)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
  cross-b : (c : H 2 Core.P)
    → pullH 6 inc-b (cupH 2 4 (pullH 2 p c) (pullH 4 a (Core.ι 4))) ≡ zeroH 6
  cross-b c = natural c ∙ Cup.⌣-0ₕ {G'' = ℤ/2Ring} 2 4 _
    where
    natural : (c : H 2 Core.P)
      → pullH 6 inc-b (cupH 2 4 (pullH 2 p c) (pullH 4 a (Core.ι 4)))
      ≡ cupH 2 4 (pullH 2 (λ _ → Core.baseP 0) c) (zeroH 4)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

opaque
  along-a : ∀ l r c z → pullH 6 inc-a (classes l r c z) ≡ r
  along-a l r c z = pull-classes inc-a l r c z
    ∙ (λ i → plusH 6
      ((pull-comp 6 inc-a p l ∙ const-zero 6 (5 , refl) (Core.baseP 0) l) i)
      (plusH 6 (cross-a c i)
        (plusH 6 ((pull-comp 6 inc-a a r ∙ id-pull 6 r) i)
          ((pull-comp 6 inc-a b z ∙ const-zero 6 (5 , refl) (0ₖ 5) z) i))))
    ∙ E.lUnitₕ 6 _ ∙ E.lUnitₕ 6 _ ∙ E.rUnitₕ 6 r

  along-b : ∀ l r c z → pullH 6 inc-b (classes l r c z) ≡ z
  along-b l r c z = pull-classes inc-b l r c z
    ∙ (λ i → plusH 6
      ((pull-comp 6 inc-b p l ∙ const-zero 6 (5 , refl) (Core.baseP 0) l) i)
      (plusH 6 (cross-b c i)
        (plusH 6 ((pull-comp 6 inc-b a r ∙ const-zero 6 (5 , refl) (0ₖ 4) r) i)
          ((pull-comp 6 inc-b b z ∙ id-pull 6 z) i))))
    ∙ E.lUnitₕ 6 _ ∙ E.lUnitₕ 6 _ ∙ E.lUnitₕ 6 z

private
  detect-a : (ξ : Bool) → scale 6 ξ Ranks.sq2-ι4 ≡ Ranks.sq2-ι4 → ξ ≡ true
  detect-a false h = Empty.rec (Ranks.sq2-ι4-nonzero (sym h))
  detect-a true h = refl
  detect-b : (ζ : Bool) → scale 6 ζ Ranks.sq1-ι5 ≡ Ranks.sq1-ι5 → ζ ≡ true
  detect-b false h = Empty.rec (Ranks.sq1-ι5-nonzero (sym h))
  detect-b true h = refl

FiberCoordinates : H 6 G → Type
FiberCoordinates x = Σ[ λ₃ ∈ Bool ] Σ[ η ∈ Bool ] (x ≡ normal λ₃ η true true)
module FiberCoordinates {x : H 6 G} (d : FiberCoordinates x) where
  λ₃ η : Bool
  λ₃ = d .fst
  η = d .snd .fst
  formula : x ≡ normal λ₃ η true true
  formula = d .snd .snd

opaque
  fiber-coordinates : (x : H 6 G)
    → pullH 6 inc-a x ≡ Ranks.sq2-ι4 → pullH 6 inc-b x ≡ Ranks.sq1-ι5
    → PT.∥ FiberCoordinates x ∥₁
  fiber-coordinates x at-a at-b = PT.map build (coordinates x)
    where
    build : Coordinates x → FiberCoordinates x
    build d = Coordinates.λ₃ d , Coordinates.η d , Coordinates.formula d
      ∙ cong₂ (normal (Coordinates.λ₃ d) (Coordinates.η d)) fix-a fix-b
      where
      fix-a : Coordinates.ξ d ≡ true
      fix-a = detect-a (Coordinates.ξ d)
        (sym (along-a _ _ _ _) ∙ cong (pullH 6 inc-a) (sym (Coordinates.formula d)) ∙ at-a)
      fix-b : Coordinates.ζ d ≡ true
      fix-b = detect-b (Coordinates.ζ d)
        (sym (along-b _ _ _ _) ∙ cong (pullH 6 inc-b) (sym (Coordinates.formula d)) ∙ at-b)
