{-# OPTIONS --safe #-}
module Hopf.SuspensionGap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)

-- In positive degrees, pass to reduced cohomology, desuspend, and
-- forget the basepoint again. No chosen cochain contraction is needed.
desuspend : (A : Pointed₀) (n : ℕ)
  → Iso (coHom (suc (suc n)) ℤ/2 (Susp∙ (fst A) .fst)) (coHom (suc n) ℤ/2 (fst A))
desuspend A n = compIso (equivToIso (coHom≅coHomRed (suc n) ℤ/2 (Susp∙ (fst A)) .fst))
  (compIso (coHomRedℤ.suspMapIso {G = ℤ/2} (pos (suc n)) {A = A} .fst)
           (invIso (equivToIso (coHom≅coHomRed n ℤ/2 A .fst))))

suspend-zero-group : (A : Pointed₀) (n : ℕ)
  → ((x : coHom (suc n) ℤ/2 (fst A)) → x ≡ 0ₕ (suc n))
  → (y : coHom (suc (suc n)) ℤ/2 (Susp∙ (fst A) .fst)) → y ≡ 0ₕ (suc (suc n))
suspend-zero-group A n vanishes y = isoFunInjective e y z
  (vanishes (Iso.fun e y) ∙ sym (vanishes (Iso.fun e z)))
  where
  e = desuspend A n
  z = 0ₕ (suc (suc n)) {G = ℤ/2} {A = Susp∙ (fst A) .fst}
