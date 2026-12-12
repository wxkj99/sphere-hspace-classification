{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralInitialRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Foundations.Pointed using (typ; pt; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; +-comm)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Hopf.AdemPresentation using (Sq)
open import Hopf.LoopingAction using (τ; τ-pull)
open import Hopf.CriticalLoopBoundary using (include)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.FiberComparison using (lower-connectivity)
import Hopf.CriticalHeightCoefficientTotal as Total
import Hopf.CriticalHeightRestrictionLinear as Linear
import Hopf.CriticalIntegralAdjunction as Adjunction
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.CriticalIntegralRestrictionLinear as Rows
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBaseExactness as Exactness
import Hopf.PrimaryFiber as S

insert : Maps.Column 12 →∙ Aux.Column.Column
insert .fst (x , y) Aux.one = 0ₖ 13
insert .fst (x , y) Aux.three = x
insert .fst (x , y) Aux.four = y
insert .snd i Aux.one = 0ₖ 13
insert .snd i Aux.three = 0ₖ 15
insert .snd i Aux.four = 0ₖ 16

private
  connected : isConnected 2 (typ Aux.E)
  connected = isConnectedFun→isConnected 2
    (isConnectedComp (λ _ → tt) fst 2
      (isConnected→isConnectedFun 2 (lower-connectivity (11 , refl) (isConnectedEM {G' = ℤ/2} 12)))
      (λ x → isConnectedRetractFromIso 2
        (invIso (fiberProjIso (S.K 12) (λ x → fst Aux.Column.primary x ≡ pt Aux.Column.Column) x))
        (isConnectedPath 2 (lower-connectivity (11 , refl) Exactness.column-connected) _ _)))

  action : typ Aux.E → typ (Ω Aux.Column.Column) → typ Aux.E
  action (x , p) g = x , p ∙ g

  translated : ∀ n z (a : S.H n (typ Aux.E))
    → S.pull n (action z) a ≡ S.pull n (include Aux.Column.primary) a
  translated n z a = PT.rec (ST.squash₂ _ _)
    (λ p → cong (λ z → S.pull n (action z) a) p)
    (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPath 1 connected z (pt Aux.E))))

  loop-insert : typ (Ω (Maps.Column 12)) → typ (Ω Aux.Column.Column)
  loop-insert g i Aux.one = 0ₖ 13
  loop-insert g i Aux.three = fst (g i)
  loop-insert g i Aux.four = snd (g i)

  loop-insert-pointed : ∀ g → loop-insert g ≡ fst (Ω→ insert) g
  loop-insert-pointed g i j Aux.one = doubleCompPath-filler
    (refl {x = 0ₖ {G = ℤ/2} 13}) refl refl i j
  loop-insert-pointed g i j Aux.three = doubleCompPath-filler refl (cong fst g) refl i j
  loop-insert-pointed g i j Aux.four = doubleCompPath-filler refl (cong snd g) refl i j

  into-action : (h : Integral.Null) (g : typ (Ω (Maps.Column 12)))
    → Integral.into h (Maps.include 12 g)
      ≡ action (Integral.into h (pt (Loop.Space 12))) (loop-insert g)
  into-action h g i .fst = Integral.reduction 12 (fst (pt (Loop.Space 12)))
  into-action h g i .snd j Aux.one = rUnit (h (fst (pt (Loop.Space 12)))) i j
  into-action h g i .snd j Aux.three = cong-∙ fst (snd (Maps.primary 12)) g i j
  into-action h g i .snd j Aux.four = cong-∙ snd (snd (Maps.primary 12)) g i j

opaque
  initial : (h : Integral.Null) (p : Aux.Psi.Extension)
    → S.pull 16 (Maps.include 12) (S.pull 16 (Integral.into h) (fst p))
      ≡ τ (Maps.Column 12) 16 (S.pull 17 (fst insert) (Aux.Column.eval Aux.psi-row))
  initial h p = Adjunction.pull-comp 16 (Maps.include 12) (Integral.into h) (fst p)
    ∙ cong (λ f → S.pull 16 f (fst p)) (funExt (into-action h))
    ∙ sym (Adjunction.pull-comp 16 loop-insert (action z) (fst p))
    ∙ cong (S.pull 16 loop-insert) (translated 16 z (fst p) ∙ snd p)
    ∙ cong (λ f → S.pull 16 f (τ Aux.Column.Column 16 (Aux.Column.eval Aux.psi-row)))
        (funExt loop-insert-pointed)
    ∙ sym (τ-pull insert 16 (Aux.Column.eval Aux.psi-row))
    where
    z : typ Aux.E
    z = Integral.into h (pt (Loop.Space 12))

private
  module A = Total.On (typ Aux.Column.Column)
  module B = Rows.Row.H 12

  align : ∀ m a b → (m + b) + a ≡ m + (a + b)
  align m a b = sym (+-assoc m b a) ∙ cong (m +_) (+-comm b a)

  normal : A.embed (Aux.Column.eval Aux.psi-row) ≡
    (A.apply (Sq 4) (A.embed (Aux.Column.eval (Aux.Column.coordinate Aux.one))) A.⊞
     A.apply (Sq 2) (A.embed (Aux.Column.eval (Aux.Column.coordinate Aux.three)))) A.⊞
     A.apply (Sq 1) (A.embed (Aux.Column.eval (Aux.Column.coordinate Aux.four)))
  normal = A.embed-add 17 _ _ ∙ cong₂ A._⊞_
    (A.embed-add 17 _ _ ∙ cong₂ A._⊞_
      (A.embed-cast (align 12 4 1) _) (A.embed-cast (align 12 2 3) _))
    (A.embed-cast (align 12 1 4) _)

opaque
  row : Rows.map (fst insert) (A.embed (Aux.Column.eval Aux.psi-row)) ≡ Rows.Row.value 12
  row = cong (Rows.map (fst insert)) normal
    ∙ cong₂ B._⊞_ (cong₂ B._⊞_
        (Linear.Pull.map-action (fst insert) 13 4 (Sq 4) _
          ∙ cong (B.apply (Sq 4)) (B.embed-zero 13))
        (Linear.Pull.map-action (fst insert) 15 2 (Sq 2) _))
      (Linear.Pull.map-action (fst insert) 16 1 (Sq 1) _)
    ∙ cong (B._⊞ B.apply (Sq 1) (B.embed (Rows.Row.four 12)))
        (B.unit (B.apply (Sq 2) (B.embed (Rows.Row.three 12))))

  restriction : (h : Integral.Null) (p : Aux.Psi.Extension)
    → Rows.map (Maps.include 12)
        (Total.On.embed (typ (Loop.Space 12)) (S.pull 16 (Integral.into h) (fst p)))
      ≡ Rows.lower (Maps.Column 12) (Rows.Row.value 12)
  restriction h p = cong (Total.On.embed (typ (Ω (Maps.Column 12)))) (initial h p)
    ∙ cong (Rows.lower (Maps.Column 12)) row
