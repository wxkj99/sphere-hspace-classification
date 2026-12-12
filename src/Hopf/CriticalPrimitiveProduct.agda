{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.WedgeConnectivity using (module WedgeConnectivity)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as G
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BoundedKunnethCohomologyBasis using (space)
open import Hopf.BoundedKunnethEvaluation using (MapK)

private
  weaken : ∀ {u v} {X : Type} → u ≤ v → isConnected v X → isConnected u X
  weaken {u} {X = X} (d , p) c = isConnectedSubtr u d (subst (λ n → isConnected n X) (sym p) c)
  raise : ∀ {u v} {X : Type} → u ≤ v → isOfHLevel u X → isOfHLevel v X
  raise {X = X} (d , p) h = subst (λ n → isOfHLevel n X) p (isOfHLevelPlus d h)

-- Below the first cross degree the two axes determine the entire class.
-- The unequal connectivity bounds are needed for (P × K4) × K5.
module Axes (u v n : ℕ) (range : suc n ≤ u + v) (positive : 2 ≤ n)
  (A B : Pointed₀) (ca : isConnected (suc u) (typ A)) (cb : isConnected (suc v) (typ B)) where
  private
    z : EM ℤ/2 n
    z = 0ₖ n
    plus : EM ℤ/2 n → EM ℤ/2 n → EM ℤ/2 n
    plus = G._+ₖ_
    bound : 3 ≤ suc n
    bound = suc-≤-suc positive
    connected : isConnected (suc n) (EM ℤ/2 n)
    connected = isConnectedEM {G' = ℤ/2} n

  opaque
    formula : (x : H n (typ A × typ B))
      → x ≡ E._+ₕ_ {G = ℤ/2}
        (pullH n (λ ab → ab .fst , pt B) x)
        (pullH n (λ ab → pt A , ab .snd) x)
    formula = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      Tr.rec {n = 1} (ST.squash₂ _ _) (axis f)
        (isConnectedPath 1 (weaken (≤-trans ≤-sucℕ bound) connected) _ _ .fst)
      where
      Result : (typ A × typ B → EM ℤ/2 n) → Type
      Result f = ST.∣ f ∣₂ ≡ E._+ₕ_ {G = ℤ/2}
        ST.∣ (λ ab → f (ab .fst , pt B)) ∣₂ ST.∣ (λ ab → f (pt A , ab .snd)) ∣₂
      axis : (f : typ A × typ B → EM ℤ/2 n) → f (pt A , pt B) ≡ z → Result f
      axis f h = Tr.rec {n = 1} (ST.squash₂ _ _) glue
        (isConnectedPath 1 (isConnectedPath 2 (weaken bound connected) _ _) _ _ .fst)
        where
        T : typ A → typ B → Type
        T a b = f (a , b) ≡ plus (f (a , pt B)) (f (pt A , b))
        left : ∀ a → T a (pt B)
        left a = sym (G.rUnitₖ n (f (a , pt B))) ∙ cong (plus (f (a , pt B))) (sym h)
        right : ∀ b → T (pt A) b
        right b = sym (G.lUnitₖ n (f (pt A , b))) ∙ cong (λ t → plus t (f (pt A , b))) (sym h)
        glue : left (pt A) ≡ right (pt B) → Result f
        glue p = cong ST.∣_∣₂ (funExt λ ab → W.extension (ab .fst) (ab .snd))
          where
          module W = WedgeConnectivity u v A ca B cb
            (λ a b → T a b , raise range (isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _)) left right p

-- A positive class is the sum of its two axis classes and one genuinely
-- based curried map. No choice of a reduced diagonal is used here.
module Cross (A B : Pointed₀) (r : ℕ) where
  n : ℕ
  n = suc r
  private
    plus : EM ℤ/2 n → EM ℤ/2 n → EM ℤ/2 n
    plus = G._+ₖ_
    module V = Space (space n (typ A × typ B))

  record Data (x : H n (typ A × typ B)) : Type where
    field
      left : H n (typ A)
      right : H n (typ B)
      cross : A →∙ MapK B n
      formula : x ≡ E._+ₕ_ {G = ℤ/2} (pullH n fst left)
        (E._+ₕ_ {G = ℤ/2} (pullH n snd right)
          ST.∣ (λ ab → cross .fst (ab .fst) .fst (ab .snd)) ∣₂)

  private
    build : (f : typ A × typ B → EM ℤ/2 n) → f (pt A , pt B) ≡ 0ₖ n → Data ST.∣ f ∣₂
    build f pointed = answer
      where
      raw : typ A → typ B → EM ℤ/2 n
      raw a b = plus (f (a , b)) (plus (f (a , pt B)) (f (pt A , b)))
      inner : ∀ a → raw a (pt B) ≡ 0ₖ n
      inner a = cong (plus (f (a , pt B)))
        (cong (plus (f (a , pt B))) pointed ∙ G.rUnitₖ n (f (a , pt B)))
        ∙ +ₖ≡id-ℤ/2 n (f (a , pt B))
      outer : ∀ b → raw (pt A) b ≡ 0ₖ n
      outer b = cong (plus (f (pt A , b)))
        (cong (λ x → plus x (f (pt A , b))) pointed ∙ G.lUnitₖ n (f (pt A , b)))
        ∙ +ₖ≡id-ℤ/2 n (f (pt A , b))
      h : A →∙ MapK B n
      h .fst a = raw a , inner a
      h .snd = →∙Homogeneous≡ (isHomogeneousEM n) (funExt outer)
      ax : H n (typ A × typ B)
      ax = ST.∣ (λ ab → f (ab .fst , pt B)) ∣₂
      bx : H n (typ A × typ B)
      bx = ST.∣ (λ ab → f (pt A , ab .snd)) ∣₂
      answer : Data ST.∣ f ∣₂
      Data.left answer = ST.∣ (λ a → f (a , pt B)) ∣₂
      Data.right answer = ST.∣ (λ b → f (pt A , b)) ∣₂
      Data.cross answer = h
      Data.formula answer = sym (V.assoc ax bx (ST.∣ f ∣₂ V.⊞ (ax V.⊞ bx))
        ∙ V.exchange (ax V.⊞ bx) ST.∣ f ∣₂ (ax V.⊞ bx)
        ∙ cong (ST.∣ f ∣₂ V.⊞_) (V.double (ax V.⊞ bx)) ∙ V.runit ST.∣ f ∣₂)

  opaque
    decompose : (x : H n (typ A × typ B)) → PT.∥ Data x ∥₁
    decompose = E.coHomPointedElim r (pt A , pt B) (λ _ → PT.squash₁)
      (λ f p → PT.∣ build f p ∣₁)
