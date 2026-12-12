{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareMoore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.Nat as N
open import Cubical.Data.Int using (abs; pos)
import Cubical.Data.Int as Z
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMapπ'; suspMapπ'Hom; suspMap)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant-π')
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Sphere.Endgame using (w; whitehead-Hopf-abs)
open import Sphere.LInput using (L2; suspMap≡suspFun)
open import Sphere.MooreSqSuspension using (sphere-double)

-- M n has cells in dimensions n+1 and n+2; M 8 is S⁹ ∪₂ e¹⁰.
M : ℕ → Type₀
M n = cofib (fst (sphere-double n))

M∙ : ℕ → Pointed₀
M∙ n = cofib∙ (fst (sphere-double n))

opaque
  double-precompose : (n : ℕ) (Y : Pointed₀) (f : S₊∙ (suc n) →∙ Y)
    → ST.∣ f ∘∙ sphere-double n ∣₂ ≡ ·π' n ST.∣ f ∣₂ ST.∣ f ∣₂
  double-precompose n Y f =
    IsGroupHom.pres· (snd (π'∘∙Hom n f))
      ST.∣ idfun∙ (S₊∙ (suc n)) ∣₂ ST.∣ idfun∙ (S₊∙ (suc n)) ∣₂
    ∙ cong₂ (·π' n) (cong ST.∣_∣₂ (∘∙-idˡ f)) (cong ST.∣_∣₂ (∘∙-idˡ f))

extend-null : (n : ℕ) (Y : Pointed₀) (f : S₊∙ (suc n) →∙ Y)
  → f ∘∙ sphere-double n ≡ const∙ (S₊∙ (suc n)) Y → M∙ n →∙ Y
fst (extend-null n Y f h) (inl _) = pt Y
fst (extend-null n Y f h) (inr a) = fst f a
fst (extend-null n Y f h) (push a j) = fst (h (~ j)) a
snd (extend-null n Y f h) = refl

opaque
  -- Only the underlying restriction is needed for the induced cofibre
  -- map, so no choice of a pointing correction is necessary.
  extend-double-zero : (n : ℕ) (Y : Pointed₀) (f : S₊∙ (suc n) →∙ Y)
    → ·π' n ST.∣ f ∣₂ ST.∣ f ∣₂ ≡ 1π' (suc n)
    → PT.∥ Σ[ g ∈ (M∙ n →∙ Y) ] (fst g ∘ inr ≡ fst f) ∥₁
  extend-double-zero n Y f doubled = PT.map
    (λ h → extend-null n Y f h , refl)
    (Iso.fun ST.PathIdTrunc₀Iso (double-precompose n Y f ∙ doubled))

E² : GroupHom (π'Gr 6 (S₊∙ 4)) (π'Gr 8 (S₊∙ 6))
E² = compGroupHom (suspMapπ'Hom 6) (suspMapπ'Hom 7)

opaque
  half-Hopf-abs : (x : fst (π'Gr 6 (S₊∙ 4)))
    → w ≡ ·π' 6 x x → abs (HopfInvariant-π' 2 x) ≡ 1
  half-Hopf-abs x even = N.inj-sm· {m = 1} {l = abs h} {n = 1}
    (sym (Z.abs· (pos 2) h)
      ∙ cong abs (sym doubled)
      ∙ whitehead-Hopf-abs)
    where
    h : Z.ℤ
    h = HopfInvariant-π' 2 x
    H : GroupHom (π'Gr 6 (S₊∙ 4)) ℤGroup
    H = GroupHom-HopfInvariant-π' 2
    doubled : HopfInvariant-π' 2 w ≡ Z._+_ h h
    doubled = cong (fst H) even ∙ IsGroupHom.pres· (snd H) x x

  half-Hopf-sign : (x : fst (π'Gr 6 (S₊∙ 4))) → w ≡ ·π' 6 x x
    → (HopfInvariant-π' 2 x ≡ pos 1) ⊎ (HopfInvariant-π' 2 x ≡ Z.negsuc 0)
  half-Hopf-sign x even = Z.abs→⊎ (HopfInvariant-π' 2 x) 1 (half-Hopf-abs x even)

  suspended-half-two-torsion : (x : fst (π'Gr 6 (S₊∙ 4)))
    → w ≡ ·π' 6 x x → ·π' 8 (fst E² x) (fst E² x) ≡ 1π' 9
  suspended-half-two-torsion x even =
    sym (IsGroupHom.pres· (snd E²) x x)
    ∙ cong (fst E²) (sym even)
    ∙ cong (suspMapπ' 7) L2
    ∙ IsGroupHom.pres1 (snd (suspMapπ'Hom {A = S₊∙ 5} 7))

-- Ordinary double suspension is used for the cofibre/suspension
-- comparison; the library suspension map has the same pointed class.
v : (S₊∙ 7 →∙ S₊∙ 4) → S₊∙ 9 →∙ S₊∙ 6
v f = suspFun∙ (fst (suspFun∙ (fst f)))

opaque
  v-class : (f : S₊∙ 7 →∙ S₊∙ 4) → fst E² ST.∣ f ∣₂ ≡ ST.∣ v f ∣₂
  v-class f = cong ST.∣_∣₂
    (suspMap≡suspFun 7 (suspMap 6 f)
      ∙ cong (λ g → suspFun∙ (fst g)) (suspMap≡suspFun 6 f))

  half-extends : (f : S₊∙ 7 →∙ S₊∙ 4)
    → w ≡ ·π' 6 ST.∣ f ∣₂ ST.∣ f ∣₂
    → PT.∥ Σ[ g ∈ (M∙ 8 →∙ S₊∙ 6) ] (fst g ∘ inr ≡ fst (v f)) ∥₁
  half-extends f even = extend-double-zero 8 (S₊∙ 6) (v f)
    (sym (cong₂ (·π' 8) (v-class f) (v-class f))
      ∙ suspended-half-two-torsion ST.∣ f ∣₂ even)
