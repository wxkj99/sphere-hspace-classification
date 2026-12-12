{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveKunneth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.BoundedKunnethEvaluation using (K; MapK)
import Hopf.BoundedKunnethExternal as External
import Hopf.BoundedKunnethSingletonExternal as SingletonExternal
import Hopf.CriticalPrimitiveProduct as Product

open import Hopf.CriticalPrimitiveK4Comparison using (ι4; comparison; module Model)

module At (A : Pointed₀) (connectedA : isConnected 3 (typ A)) where
  Pair : Type
  Pair = typ A × typ (K 4)
  cross-term : H 2 (typ A) → H 6 Pair
  cross-term c = cupH {Z = Pair} 2 4
    (pullH {Z = typ A} {W = Pair} 2 fst c)
    (pullH {Z = typ (K 4)} {W = Pair} 4 snd ι4)
  formula-value : H 6 (typ A) → H 6 (typ (K 4)) → H 2 (typ A) → H 6 Pair
  formula-value l r c = E._+ₕ_ {n = 6} {G = ℤ/2} {A = Pair}
    (pullH {Z = typ A} {W = Pair} 6 fst l)
    (E._+ₕ_ {n = 6} {G = ℤ/2} {A = Pair}
      (pullH {Z = typ (K 4)} {W = Pair} 6 snd r) (cross-term c))

  Data : H 6 Pair → Type
  Data x = Σ[ l ∈ H 6 (typ A) ] Σ[ r ∈ H 6 (typ (K 4)) ] Σ[ c ∈ H 2 (typ A) ]
    (x ≡ formula-value l r c)
  left : ∀ {x} → Data x → H 6 (typ A)
  left d = d .fst
  right : ∀ {x} → Data x → H 6 (typ (K 4))
  right d = d .snd .fst
  coefficient : ∀ {x} → Data x → H 2 (typ A)
  coefficient d = d .snd .snd .fst
  formula : ∀ {x} (d : Data x) → x ≡ formula-value (left d) (right d) (coefficient d)
  formula d = d .snd .snd .snd

  opaque
    cross-data : (f : A →∙ MapK (K 4) 6)
      → Σ[ c ∈ H 2 (typ A) ]
        (ST.∣ (λ ab → f .fst (ab .fst) .fst (ab .snd)) ∣₂
          ≡ cupH 2 4 (pullH 2 fst c) (pullH 4 snd ι4))
    cross-data f = result .fst , result .snd ∙ substRefl
      {B = λ d → H d (typ A × typ (K 4))}
      (cupH 2 4 (pullH 2 fst (result .fst)) (pullH 4 snd ι4))
      where
      result : Σ[ c ∈ H 2 (typ A) ]
        (ST.∣ (λ ab → f .fst (ab .fst) .fst (ab .snd)) ∣₂
          ≡ subst (λ d → H d (typ A × typ (K 4))) refl
              (cupH 2 4 (pullH 2 fst c) (pullH 4 snd ι4)))
      result = SingletonExternal.At.Apply.decompose (K 4) 2 4 6 refl (idfun∙ (K 4))
        comparison A connectedA f

    decompose : (x : H 6 (typ A × typ (K 4))) → PT.∥ Data x ∥₁
    decompose x = PT.map build (Product.Cross.decompose A (K 4) 5 x)
      where
      build : Product.Cross.Data A (K 4) 5 x → Data x
      build d = Product.Cross.Data.left d , Product.Cross.Data.right d ,
        cross-data (Product.Cross.Data.cross d) .fst ,
        Product.Cross.Data.formula d ∙ cong
          (λ y → E._+ₕ_ {n = 6} {G = ℤ/2} (pullH 6 fst (Product.Cross.Data.left d))
            (E._+ₕ_ {n = 6} {G = ℤ/2} (pullH 6 snd (Product.Cross.Data.right d)) y))
          (cross-data (Product.Cross.Data.cross d) .snd)
