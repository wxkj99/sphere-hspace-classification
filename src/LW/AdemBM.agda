{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBM where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax ; 0ₕ ; rUnitₕ)
open import LW.CohBase
open import LW.CohKunneth using (Coeffsˣ)
open import LW.CohCartan using (T-Cartan ; Cartan-degree)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemFinite
open import LW.AdemParameters
open import LW.AdemExpansion
open import LW.AdemFinish
open PlusBis

open import LW.AdemBMCore using (module Core)
import LW.AdemBM6 as B6
import LW.AdemBM7 as B7
import LW.AdemBM8 as B8
import LW.AdemBM9 as B9
import LW.AdemBM10 as B10
import LW.AdemBM11 as B11
import LW.AdemBM12 as B12

open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.AdemBMInduction
open import LW.AdemBMSemantics using (module Semantics)
open import LW.AdemBMSources using (module Sources ; eval-at)
open import LW.AdemBMCartanData using (tvH)

module BMProof {ℓ : Level}
  (vanishing : Vanishing ℓ) (zeroOne : ZeroOne ℓ) (additivity : Additive ℓ) where
  module E = Expansion {ℓ = ℓ} vanishing zeroOne additivity
  open Core {ℓ = ℓ} vanishing zeroOne additivity using (T-raise6 ; T-raise7 ; T-raise8 ; T-raise9 ; T-raise10 ; T-raise11)

  module For {W : Type ℓ} (x : H 6 W) where
    module C = ForClass {ℓ = ℓ} {W = W} x
    open Sources {ℓ = ℓ} {W = W} (SqH 6 0 (6 , refl) x) (SqH 6 1 (5 , refl) x) (SqH 6 2 (4 , refl) x) (SqH 6 3 (3 , refl) x) (SqH 6 4 (2 , refl) x) (SqH 6 5 (1 , refl) x) (SqH 6 6 (0 , refl) x) using (source0 ; source1 ; source2 ; source3 ; source4 ; source5 ; source6 ; sourceUnfold0 ; sourceUnfold1 ; sourceUnfold2 ; sourceUnfold3 ; sourceUnfold4 ; sourceUnfold5 ; sourceUnfold6 ; sourceVec6 ; sourcePath6)
    open B6.Inner {ℓ = ℓ} vanishing zeroOne additivity {W = W} x using (innerExpansion0)
    open B7.Inner {ℓ = ℓ} vanishing zeroOne additivity {W = W} x using (innerExpansion1)
    open B8.Inner {ℓ = ℓ} vanishing zeroOne additivity {W = W} x using (innerExpansion2)
    open B9.Inner {ℓ = ℓ} vanishing zeroOne additivity {W = W} x using (innerExpansion3)
    open B10.Inner {ℓ = ℓ} vanishing zeroOne additivity {W = W} x using (innerExpansion4)
    open B11.Inner {ℓ = ℓ} vanishing zeroOne additivity {W = W} x using (innerExpansion5)
    open B12.Inner {ℓ = ℓ} vanishing zeroOne additivity {W = W} x using (innerExpansion6)

    opaque
      square-vector-path : E.squares6 {Y = W} x ≡ sourceVec6
      square-vector-path = refl

    opaque
      source-expansion : T 6 x ≡ source6
      source-expansion = E.expansion6 {Y = W} x
        ∙ᵒ eval-at {W = W} 12 (E.squares6 {Y = W} x)
        ∙ᵒ map-path (At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) 12) square-vector-path
        ∙ᵒ sourcePath6

    part0 : Polynomial 12
    part0 = E₀

    opaque
      partPath0 : (E₀) ≡ part0
      partPath0 = refl

    opaque
      sourceTotal0 : T 6 source0 ≡ C.interpret part0
      sourceTotal0 = map-path (T {Z = RP × W} 6) sourceUnfold0
        ∙ᵒ innerExpansion0 ∙ᵒ map-path (C.interpret {n = 12}) partPath0

    part1 : Polynomial 14
    part1 = tv part0 ⊞ E₁

    opaque
      partPath1 : (tv part0 ⊞ E₁) ≡ part1
      partPath1 = refl

    opaque
      sourceTotal1 : T 7 source1 ≡ C.interpret part1
      sourceTotal1 = map-path (T {Z = RP × W} 7) sourceUnfold1
        ∙ᵒ additive-Cartan-step
            (H 6 (RP × W)) (H 7 (RP × W))
            (H 12 (RP × (RP × W))) (H 14 (RP × (RP × W)))
            (T {Z = RP × W} 6) (T {Z = RP × W} 7)
            (_+ₕ_ {n = 7} {G = ℤ/2} {A = RP × W})
            (_+ₕ_ {n = 14} {G = ℤ/2} {A = RP × (RP × W)})
            (raise {W = RP × W} 6 (uH {W = W}))
            (tvH {Z = RP × (RP × W)} 12 (uH {W = RP × W}) C.vH)
            (E.T-add7 {Y = RP × W})
            (T-raise6 {Y = RP × W} (uH {W = W}))
            source0 (C.interpret part0)
            (pullH {Z = W} {W = RP × W} 7 snd (SqH 6 1 (5 , refl) x)) (C.interpret E₁)
            sourceTotal0 innerExpansion1
        ∙ᵒ Semantics.semantic-step {ℓ = ℓ} {W = W} C.cs part0 E₁
        ∙ᵒ map-path (C.interpret {n = 14}) partPath1

    part2 : Polynomial 16
    part2 = tv part1 ⊞ E₂

    opaque
      partPath2 : (tv part1 ⊞ E₂) ≡ part2
      partPath2 = refl

    opaque
      sourceTotal2 : T 8 source2 ≡ C.interpret part2
      sourceTotal2 = map-path (T {Z = RP × W} 8) sourceUnfold2
        ∙ᵒ additive-Cartan-step
            (H 7 (RP × W)) (H 8 (RP × W))
            (H 14 (RP × (RP × W))) (H 16 (RP × (RP × W)))
            (T {Z = RP × W} 7) (T {Z = RP × W} 8)
            (_+ₕ_ {n = 8} {G = ℤ/2} {A = RP × W})
            (_+ₕ_ {n = 16} {G = ℤ/2} {A = RP × (RP × W)})
            (raise {W = RP × W} 7 (uH {W = W}))
            (tvH {Z = RP × (RP × W)} 14 (uH {W = RP × W}) C.vH)
            (E.T-add8 {Y = RP × W})
            (T-raise7 {Y = RP × W} (uH {W = W}))
            source1 (C.interpret part1)
            (pullH {Z = W} {W = RP × W} 8 snd (SqH 6 2 (4 , refl) x)) (C.interpret E₂)
            sourceTotal1 innerExpansion2
        ∙ᵒ Semantics.semantic-step {ℓ = ℓ} {W = W} C.cs part1 E₂
        ∙ᵒ map-path (C.interpret {n = 16}) partPath2

    part3 : Polynomial 18
    part3 = tv part2 ⊞ E₃

    opaque
      partPath3 : (tv part2 ⊞ E₃) ≡ part3
      partPath3 = refl

    opaque
      sourceTotal3 : T 9 source3 ≡ C.interpret part3
      sourceTotal3 = map-path (T {Z = RP × W} 9) sourceUnfold3
        ∙ᵒ additive-Cartan-step
            (H 8 (RP × W)) (H 9 (RP × W))
            (H 16 (RP × (RP × W))) (H 18 (RP × (RP × W)))
            (T {Z = RP × W} 8) (T {Z = RP × W} 9)
            (_+ₕ_ {n = 9} {G = ℤ/2} {A = RP × W})
            (_+ₕ_ {n = 18} {G = ℤ/2} {A = RP × (RP × W)})
            (raise {W = RP × W} 8 (uH {W = W}))
            (tvH {Z = RP × (RP × W)} 16 (uH {W = RP × W}) C.vH)
            (E.T-add9 {Y = RP × W})
            (T-raise8 {Y = RP × W} (uH {W = W}))
            source2 (C.interpret part2)
            (pullH {Z = W} {W = RP × W} 9 snd (SqH 6 3 (3 , refl) x)) (C.interpret E₃)
            sourceTotal2 innerExpansion3
        ∙ᵒ Semantics.semantic-step {ℓ = ℓ} {W = W} C.cs part2 E₃
        ∙ᵒ map-path (C.interpret {n = 18}) partPath3

    part4 : Polynomial 20
    part4 = tv part3 ⊞ E₄

    opaque
      partPath4 : (tv part3 ⊞ E₄) ≡ part4
      partPath4 = refl

    opaque
      sourceTotal4 : T 10 source4 ≡ C.interpret part4
      sourceTotal4 = map-path (T {Z = RP × W} 10) sourceUnfold4
        ∙ᵒ additive-Cartan-step
            (H 9 (RP × W)) (H 10 (RP × W))
            (H 18 (RP × (RP × W))) (H 20 (RP × (RP × W)))
            (T {Z = RP × W} 9) (T {Z = RP × W} 10)
            (_+ₕ_ {n = 10} {G = ℤ/2} {A = RP × W})
            (_+ₕ_ {n = 20} {G = ℤ/2} {A = RP × (RP × W)})
            (raise {W = RP × W} 9 (uH {W = W}))
            (tvH {Z = RP × (RP × W)} 18 (uH {W = RP × W}) C.vH)
            (E.T-add10 {Y = RP × W})
            (T-raise9 {Y = RP × W} (uH {W = W}))
            source3 (C.interpret part3)
            (pullH {Z = W} {W = RP × W} 10 snd (SqH 6 4 (2 , refl) x)) (C.interpret E₄)
            sourceTotal3 innerExpansion4
        ∙ᵒ Semantics.semantic-step {ℓ = ℓ} {W = W} C.cs part3 E₄
        ∙ᵒ map-path (C.interpret {n = 20}) partPath4

    part5 : Polynomial 22
    part5 = tv part4 ⊞ E₅

    opaque
      partPath5 : (tv part4 ⊞ E₅) ≡ part5
      partPath5 = refl

    opaque
      sourceTotal5 : T 11 source5 ≡ C.interpret part5
      sourceTotal5 = map-path (T {Z = RP × W} 11) sourceUnfold5
        ∙ᵒ additive-Cartan-step
            (H 10 (RP × W)) (H 11 (RP × W))
            (H 20 (RP × (RP × W))) (H 22 (RP × (RP × W)))
            (T {Z = RP × W} 10) (T {Z = RP × W} 11)
            (_+ₕ_ {n = 11} {G = ℤ/2} {A = RP × W})
            (_+ₕ_ {n = 22} {G = ℤ/2} {A = RP × (RP × W)})
            (raise {W = RP × W} 10 (uH {W = W}))
            (tvH {Z = RP × (RP × W)} 20 (uH {W = RP × W}) C.vH)
            (E.T-add11 {Y = RP × W})
            (T-raise10 {Y = RP × W} (uH {W = W}))
            source4 (C.interpret part4)
            (pullH {Z = W} {W = RP × W} 11 snd (SqH 6 5 (1 , refl) x)) (C.interpret E₅)
            sourceTotal4 innerExpansion5
        ∙ᵒ Semantics.semantic-step {ℓ = ℓ} {W = W} C.cs part4 E₅
        ∙ᵒ map-path (C.interpret {n = 22}) partPath5

    part6 : Polynomial 24
    part6 = tv part5 ⊞ E₆

    opaque
      partPath6 : (tv part5 ⊞ E₆) ≡ part6
      partPath6 = refl

    opaque
      sourceTotal6 : T 12 source6 ≡ C.interpret part6
      sourceTotal6 = map-path (T {Z = RP × W} 12) sourceUnfold6
        ∙ᵒ additive-Cartan-step
            (H 11 (RP × W)) (H 12 (RP × W))
            (H 22 (RP × (RP × W))) (H 24 (RP × (RP × W)))
            (T {Z = RP × W} 11) (T {Z = RP × W} 12)
            (_+ₕ_ {n = 12} {G = ℤ/2} {A = RP × W})
            (_+ₕ_ {n = 24} {G = ℤ/2} {A = RP × (RP × W)})
            (raise {W = RP × W} 11 (uH {W = W}))
            (tvH {Z = RP × (RP × W)} 22 (uH {W = RP × W}) C.vH)
            (E.T-add12 {Y = RP × W})
            (T-raise11 {Y = RP × W} (uH {W = W}))
            source5 (C.interpret part5)
            (pullH {Z = W} {W = RP × W} 12 snd (SqH 6 6 (0 , refl) x)) (C.interpret E₆)
            sourceTotal5 innerExpansion6
        ∙ᵒ Semantics.semantic-step {ℓ = ℓ} {W = W} C.cs part5 E₆
        ∙ᵒ map-path (C.interpret {n = 24}) partPath6

    opaque
      final-polynomial : part6 ≡ BM
      final-polynomial = refl

    opaque
      BM-expansion : T 12 (T 6 x) ≡ C.interpret BM
      BM-expansion = map-path (T {Z = RP × W} 12) source-expansion
        ∙ᵒ sourceTotal6 ∙ᵒ map-path (C.interpret {n = 24}) final-polynomial
