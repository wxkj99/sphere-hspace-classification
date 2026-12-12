{-# OPTIONS --safe --lossy-unification #-}
module Hopf.LoopSuspensionEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Hopf.LoopingAction using (τ; τ-pointed)
open import Hopf.CriticalLoopBoundary using (reverse)

adj : {X : Type} (Y : Pointed₀) → (X → typ (Ω Y)) → Susp X → typ Y
adj Y f north = pt Y
adj Y f south = pt Y
adj Y f (merid x i) = f x i

opaque
  adj-evaluation : ∀ {X : Type} (Y : Pointed₀) (e : X → typ (Ω Y)) n
    (a : E.coHom (suc n) ℤ/2 (typ Y))
    → E.coHomFun (suc n) (adj Y e) a
      ≡ suspend-class n (E.coHomFun n e (τ Y n a))
  adj-evaluation {X} Y e n = E.coHomPointedElim n (pt Y)
    (λ _ → ST.squash₂ _ _) λ f p → representative (f , p)
    where
    representative : (f : Y →∙ EM∙ ℤ/2 (suc n))
      → E.coHomFun (suc n) (adj Y e) ST.∣ fst f ∣₂
        ≡ suspend-class n (E.coHomFun n e (τ Y n ST.∣ fst f ∣₂))
    representative (f , p) = cong ST.∣_∣₂
      (funExt {g = adj (EM∙ ℤ/2 (suc n)) (λ x → fst (Ω→ (f , p)) (e x))} λ where
        north → p
        south → p
        (merid x i) j → doubleCompPath-filler (sym p) (cong f (e x)) p j i)
      ∙ cong ST.∣_∣₂ (funExt λ where
          north → refl
          south → refl
          (merid x i) j → Iso.sec (Iso-EM-ΩEM+1 {G = ℤ/2} n) (fst (Ω→ (f , p)) (e x)) (~ j) i)
      ∙ cong (λ c → suspend-class n (E.coHomFun n e c)) (sym (τ-pointed Y n (f , p)))

  reversal : (Y : Pointed₀) (n : ℕ) (a : E.coHom (suc n) ℤ/2 (typ Y))
    → E.coHomFun n sym (τ Y n a) ≡ τ Y n a
  reversal Y n = E.coHomPointedElim n (pt Y)
    (λ _ → ST.squash₂ _ _) λ f p → representative (f , p)
    where
    representative : (f : Y →∙ EM∙ ℤ/2 (suc n))
      → E.coHomFun n sym (τ Y n ST.∣ fst f ∣₂) ≡ τ Y n ST.∣ fst f ∣₂
    representative f = cong (E.coHomFun n sym) (τ-pointed Y n f)
      ∙ cong ST.∣_∣₂ (funExt λ γ → cong (Iso.inv (Iso-EM-ΩEM+1 {G = ℤ/2} n))
        (reverse f γ ∙ sym (symConst-ℤ/2 (suc n) _ (fst (Ω→ f) γ))))
      ∙ sym (τ-pointed Y n f)

  inverse-counit : (Y : Pointed₀) (n : ℕ) (a : E.coHom (suc n) ℤ/2 (typ Y))
    → E.coHomFun (suc n) (adj Y sym) a ≡ suspend-class n (τ Y n a)
  inverse-counit Y n a = adj-evaluation Y sym n a ∙ cong (suspend-class n) (reversal Y n a)
