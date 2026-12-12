{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareSqOne where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Susp
open import Cubical.HITs.RPn using (RP²)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Sphere.MooreSqSuspension using (P; P∙; double-cofibre-suspension)
open import Sphere.MooreSqGeometryBase using (P→RP²)
open import Sphere.MooreFinalRP using (RP-unpointed-maps-isEquiv)
open import Sphere.MooreSqProduct using (a; a²-nonzero)
open import Sphere.WhiteheadSquareAxioms
open import Sphere.WhiteheadSquareMoore using (M; M∙)
open import Sphere.WhiteheadSquareStability

opaque
  RP-cohom-Iso : (n : ℕ) → Iso (H n RP²) (H n P)
  RP-cohom-Iso n = ST.setTruncIso (equivToIso
    ((λ (f : RP² → EM ℤ/2 n) → f ∘ P→RP²) , RP-unpointed-maps-isEquiv (EM ℤ/2 n)))

  RP-cohom-formula : (n : ℕ) (x : H n RP²)
    → Iso.fun (RP-cohom-Iso n) x ≡ coHomFun n P→RP² x
  RP-cohom-formula n x = refl

  RP-pullback-reflects-zero : (n : ℕ) (x : H n RP²)
    → coHomFun n P→RP² x ≡ 0ₕ n → x ≡ 0ₕ n
  RP-pullback-reflects-zero n x p = isoFunInjective (RP-cohom-Iso n) x (0ₕ n)
    (RP-cohom-formula n x ∙ p
      ∙ sym (IsGroupHom.pres1 (snd (coHomHom {G = ℤ/2} n P→RP²)))
      ∙ sym (RP-cohom-formula n (0ₕ n)))

module MooreSqOne (ops : SqAxioms) where
  open SqAxioms ops
  open Laws ops
  open Stable ops

  aM : (n : ℕ) → H (suc n) (M n)
  aM zero = coHomFun 1 P→RP² a
  aM (suc n) = coHomFun (suc (suc n)) (fst (fst (double-cofibre-suspension n)))
    (suspend-class (suc n) (aM n))

  opaque
    aM-square-nonzero : (n : ℕ)
      → Sq (suc n) 1 (one≤ n) (aM n) ≡ 0ₕ (suc (suc n)) → ⊥
    aM-square-nonzero zero p = a²-nonzero
      (sym (top-at 1 a)
        ∙ sym (Sq-proof 1 1 (one≤ 0) ≤-refl a)
        ∙ RP-pullback-reflects-zero 2 (Sq 1 1 (one≤ 0) a)
          (natural P→RP² 1 1 (one≤ 0) a ∙ p))
    aM-square-nonzero (suc n) =
      equiv-nonzero (suc (suc n)) 1 (suc (suc (suc n))) (one≤ (suc n)) refl
        (fst (double-cofibre-suspension n)) (suspend-class (suc n) (aM n))
        (Sq¹-suspension-nonzero n (M∙ n) (aM n) (aM-square-nonzero n))

  yΣM : H 10 (Susp (M 8))
  yΣM = suspend-class 9 (aM 8)

  opaque
    Sq¹-yΣM-nonzero : Sq 10 1 (9 , refl) yΣM ≡ 0ₕ 11 {G = ℤ/2} → ⊥
    Sq¹-yΣM-nonzero p = Sq¹-suspension-nonzero 8 (M∙ 8) (aM 8) (aM-square-nonzero 8)
      (Sq-proof 10 1 (one≤ 9) (9 , refl) yΣM ∙ p)
