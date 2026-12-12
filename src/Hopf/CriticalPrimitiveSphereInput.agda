{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveSphereInput where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.HITs.EilenbergMacLane1 using (emloop)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (inducedFun-EM; inducedFun-EM0ₖ; EM→ΩEM+1; EMFun-EM→ΩEM+1)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.BoundedKunnethEvaluation using (fund)

private
  reduction : AbGroupHom ℤAbGroup ℤ/2
  reduction = ℤ→Fin 1 , isHomℤ→Fin 1
  integer-circle : S¹ → EM ℤAbGroup 1
  integer-circle base = 0ₖ 1
  integer-circle (loop i) = emloop (pos 1) i
  circle-reduction : (z : S¹) → inducedFun-EM reduction 1 (integer-circle z) ≡ fund 1 .fst z
  circle-reduction base = refl
  circle-reduction (loop i) = refl

sphere : S₊∙ 2 →∙ EM∙ ℤAbGroup 2
sphere .fst north = 0ₖ 2
sphere .fst south = 0ₖ 2
sphere .fst (merid z i) = EM→ΩEM+1 {G = ℤAbGroup} 1 (integer-circle z) i
sphere .snd = refl

opaque
  reduction-normalized : (z : S₊ 2) → inducedFun-EM reduction 2 (sphere .fst z) ≡ fund 2 .fst z
  reduction-normalized north = refl
  reduction-normalized south = refl
  reduction-normalized (merid z i) j =
    (sym (EMFun-EM→ΩEM+1 {ϕ = reduction} 1 (integer-circle z))
      ∙ cong (EM→ΩEM+1 {G = ℤ/2} 1) (circle-reduction z)) j i

  bottom : pullH 2 (sphere .fst) ST.∣ inducedFun-EM reduction 2 ∣₂ ≡ ST.∣ fund 2 .fst ∣₂
  bottom = cong ST.∣_∣₂ (funExt reduction-normalized)

  degree-three-zero : (x : H 3 (S₊ 2)) → x ≡ E.0ₕ 3
  degree-three-zero x = sym (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 1 0 .snd x)
  degree-four-zero : (x : H 4 (S₊ 2)) → x ≡ E.0ₕ 4
  degree-four-zero x = sym (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 1 1 .snd x)
  degree-six-zero : (x : H 6 (S₊ 2)) → x ≡ E.0ₕ 6
  degree-six-zero x = sym (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 1 3 .snd x)
