{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquarePinch where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Nat
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Unit
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Group.Base using (∙Π)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (θ)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (coHomRedℤ)
open import Sphere.WhiteheadSquareAxioms using (H)

opaque
  co-H-add-reduced : (n : ℕ) (A : Pointed₀)
    (f g : Susp∙ (typ A) →∙ EM∙ ℤ/2 (suc n))
    → ST.∣ ·Susp A f g ∣₂ ≡ (ST.∣ f ∣₂ +ₕ∙ ST.∣ g ∣₂)
  co-H-add-reduced n A f g = isoFunInjective (fst down)
    ST.∣ ·Susp A f g ∣₂ (ST.∣ f ∣₂ +ₕ∙ ST.∣ g ∣₂)
    (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n)
      (funExt λ a → cong (ΩEM+1→EM n) (·Suspσ' f g a)
        ∙ ΩEM+1→EM-hom n (fst (Ω→ f) (toSusp A a)) (fst (Ω→ g) (toSusp A a))))
      ∙ sym (IsGroupHom.pres· (snd down) ST.∣ f ∣₂ ST.∣ g ∣₂))
    where
    down : Cubical.Algebra.Group.Morphisms.GroupIso
      (Cubical.Algebra.AbGroup.Base.AbGroup→Group (coHomRedGr (suc n) ℤ/2 (Susp∙ (typ A))))
      (Cubical.Algebra.AbGroup.Base.AbGroup→Group (coHomRedGr n ℤ/2 A))
    down = coHomRedℤ.suspMapIso {G = ℤ/2} (pos n) {A = A}

  co-H-add : (n : ℕ) (A : Pointed₀)
    (f g : Susp∙ (typ A) →∙ EM∙ ℤ/2 (suc n))
    → ST.∣ fst (·Susp A f g) ∣₂ ≡ (ST.∣ fst f ∣₂ +ₕ ST.∣ fst g ∣₂)
  co-H-add n A f g = cong (ST.map fst) (co-H-add-reduced n A f g)

-- The stock pinch calculation is independent of the target sphere.
pinch-decomposes : (n : ℕ) {Y : Pointed₀} → (f g : S₊∙ (3 + n) →∙ Y)
     → (x : _) → ∙Π f g .fst x ≡ (f ∨→ g) (θ {A = S₊∙ (2 + n)} x)
pinch-decomposes n f g north = sym (snd f)
pinch-decomposes n f g south = sym (snd g)
pinch-decomposes n f g (merid a i₁) j = main j i₁
  where
  help : cong (f ∨→ g) (cong (θ {A = S₊∙ (2 + n)}) (merid a))
       ≡ (refl ∙∙ cong (fst f) (merid a ∙ sym (merid north)) ∙∙ snd f)
       ∙ (sym (snd g) ∙∙ cong (fst g) (merid a ∙ sym (merid north)) ∙∙ refl)
  help = cong-∙∙ (f ∨→ g) ((λ i → inl ((merid a ∙ sym (merid north)) i)))
                           (push tt)
                           (λ i → inr ((merid a ∙ sym (merid north)) i))
      ∙∙ doubleCompPath≡compPath _ _ _
      ∙∙ cong (cong (f ∨→ g)
              (λ i₂ → inl ((merid a ∙ (λ i₃ → merid north (~ i₃))) i₂)) ∙_)
              (sym (assoc _ _ _))
      ∙∙ assoc _ _ _
      ∙∙ cong₂ _∙_ refl (compPath≡compPath' _ _)

  main : PathP (λ i → snd f (~ i)
                    ≡ snd g (~ i)) (λ i₁ → ∙Π f g .fst (merid a i₁))
               λ i₁ → (f ∨→ g) (θ {A = S₊∙ (2 + n)} (merid a i₁))
  main = (λ i → ((λ j → snd f (~ i ∧ ~ j))
               ∙∙ cong (fst f) (merid a ∙ sym (merid north))
               ∙∙ snd f)
       ∙ (sym (snd g)
         ∙∙ cong (fst g) (merid a ∙ sym (merid north))
         ∙∙ λ j → snd g (~ i ∧ j)))
       ▷ sym help

opaque
  pinch-cohomology : (k n : ℕ) (x : H (suc n) (S₊∙ (3 + k) ⋁ S₊∙ (3 + k)))
    → coHomFun (suc n) (θ {A = S₊∙ (2 + k)}) x
      ≡ _+ₕ_ {n = suc n} {G = ℤ/2}
          (coHomFun (suc n) inl x) (coHomFun (suc n) inr x)
  pinch-cohomology k n = coHomPointedElim n (inl north) (λ _ → ST.squash₂ _ _)
    λ h h₀ → cong ST.∣_∣₂ (cong (λ u → u ∘ θ {A = S₊∙ (2 + k)}) (sym (eta h h₀)))
      ∙ cong ST.∣_∣₂ (funExt λ a → sym (pinch-decomposes k (left h h₀) (right h h₀) a))
      ∙ co-H-add n (S₊∙ (2 + k)) (left h h₀) (right h h₀)
    where
    W : Type₀
    W = S₊∙ (3 + k) ⋁ S₊∙ (3 + k)
    left : (h : W → EM ℤ/2 (suc n)) → h (inl north) ≡ 0ₖ (suc n)
      → S₊∙ (3 + k) →∙ EM∙ ℤ/2 (suc n)
    left h p = h ∘ inl , p
    right : (h : W → EM ℤ/2 (suc n)) → h (inl north) ≡ 0ₖ (suc n)
      → S₊∙ (3 + k) →∙ EM∙ ℤ/2 (suc n)
    right h p = h ∘ inr , sym (cong h (push tt)) ∙ p
    correction : {A : Type₀} {a b c : A} (r : a ≡ b) (p : a ≡ c)
      → p ∙ sym (sym r ∙ p) ≡ r
    correction r p = cong (p ∙_) (symDistr (sym r) p ∙ cong (sym p ∙_) (sym (symInvo r)))
      ∙ assoc p (sym p) r ∙ cong (_∙ r) (rCancel p) ∙ sym (lUnit r)
    eta : (h : W → EM ℤ/2 (suc n)) (p : h (inl north) ≡ 0ₖ (suc n))
      → left h p ∨→ right h p ≡ h
    eta h p = funExt λ
      { (inl a) → refl
      ; (inr a) → refl
      ; (push a j) i → correction (cong h (push tt)) p i j }
