{-# OPTIONS --safe --lossy-unification #-}
module Sphere.Suspension where

open import Cohomology
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.Data.Int using (pos)
open import Cubical.Algebra.AbGroup.Base using (AbGroupEquiv)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (coHomRedℤ)

private variable X Y : Type

suspend-representative : ∀ n {Z : Type} → (Z → K n) → Susp Z → K (suc n)
suspend-representative n f = suspFun↑ (0ₖ (suc n)) (λ x → EM→ΩEM+1 n (f x))

σ : ∀ n {Z : Type} → H n Z → H (suc n) (Susp Z)
σ n = ST.map (suspend-representative n)

σ-pull : ∀ n (f : X → Y) (x : H n Y) → σ n (pull n f x) ≡ pull (suc n) (suspFun f) (σ n x)
σ-pull n f = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
  (funExt λ { north → refl ; south → refl ; (merid x i) → refl })

private
  suspensionEquiv : (n : ℕ) (Z : Pointed₀)
    → AbGroupEquiv (coHomGr (suc n) ℤ/2 (typ Z))
        (coHomGr (suc (suc n)) ℤ/2 (Susp (typ Z)))
  suspensionEquiv n Z = compGroupEquiv (coHom≅coHomRed n ℤ/2 Z)
    (compGroupEquiv
      (GroupIso→GroupEquiv (invGroupIso (coHomRedℤ.suspMapIso {G = ℤ/2} (pos (suc n)) {A = Z})))
      (invGroupEquiv (coHom≅coHomRed (suc n) ℤ/2 (Susp∙ (typ Z)))))

  suspensionEquiv-formula : (n : ℕ) (Z : Pointed₀) (x : H (suc n) (typ Z))
    → fst (fst (suspensionEquiv n Z)) x ≡ σ (suc n) x
  suspensionEquiv-formula n Z x =
    ST.elim {B = λ y → ST.map fst (Iso.inv (fst (coHomRedℤ.suspMapIso
        {G = ℤ/2} (pos (suc n)) {A = Z})) y) ≡ σ (suc n) (ST.map fst y)}
      (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid a j) → refl }))
      (fst (fst (coHom≅coHomRed n ℤ/2 Z)) x)
    ∙ cong (σ (suc n)) (retEq (fst (coHom≅coHomRed n ℤ/2 Z)) x)

  group : ∀ n → 0 < n → (x : X)
    → Σ[ e ∈ AbGroupEquiv (coHomGr n ℤ/2 X) (coHomGr (suc n) ℤ/2 (Susp X)) ]
        (fst (fst e) ≡ σ n)
  group zero p x = Empty.rec (¬-<-zero p)
  group (suc n) p x = suspensionEquiv n (_ , x) , funExt (suspensionEquiv-formula n (_ , x))

opaque
  σ-equiv : ∀ n → 0 < n → X → isEquiv (σ n {Z = X})
  σ-equiv n p x = subst isEquiv (snd (group n p x)) (snd (fst (fst (group n p x))))

  σ-zero : ∀ n → 0 < n → X → σ n (zeroH {X} n) ≡ zeroH (suc n)
  σ-zero n p x = sym (funExt⁻ (snd (group n p x)) _) ∙ IsGroupHom.pres1 (snd (fst (group n p x)))

  σ-add : ∀ n → 0 < n → X → ∀ a b → σ n (plus {X} n a b) ≡ plus (suc n) (σ n a) (σ n b)
  σ-add n p x a b = let e , q = group n p x in
    subst (λ f → f (plus n a b) ≡ plus (suc n) (f a) (f b)) q (IsGroupHom.pres· (snd e) a b)

susp : ∀ n {X : Type} → X → Iso (H (suc n) X) (H (suc (suc n)) (Susp X))
susp n x = equivToIso (σ (suc n) , σ-equiv (suc n) zero-<suc x)

σ-reflect : ∀ n → 0 < n → X → (a : H n X) → σ n a ≡ zeroH (suc n) → a ≡ zeroH n
σ-reflect n p x a e = isoFunInjective (equivToIso (σ n , σ-equiv n p x)) a _
  (e ∙ sym (σ-zero n p x))
