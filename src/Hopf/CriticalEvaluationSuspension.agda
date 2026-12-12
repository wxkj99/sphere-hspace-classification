module Hopf.CriticalEvaluationSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Equiv using (_≃_; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.CriticalEvaluationCore using (H; pull; suspendRep)
open import Hopf.LoopingAction using (τ; τ-pointed)

adj : {X : Type} (Y : Pointed₀) → (X → typ (Ω Y)) → Susp X → typ Y
adj Y e north = pt Y
adj Y e south = pt Y
adj Y e (merid x i) = e x i

up : ∀ {X : Type} n → H n X → H (suc n) (Susp X)
up n = ST.map (suspendRep n)

opaque
  up-zero : ∀ {X : Type} n → up {X} n (E.0ₕ n {G = ℤ/2}) ≡ E.0ₕ (suc n)
  up-zero n = cong ST.∣_∣₂ (funExt λ where
    north → refl
    south → refl
    (merid x i) j → EM→ΩEM+1-0ₖ {G = ℤ/2} n j i)

  adj-evaluation : ∀ {X : Type} (Y : Pointed₀) (e : X → typ (Ω Y)) n (a : H (suc n) (typ Y))
    → pull (suc n) (adj Y e) a ≡ up n (pull n e (τ Y n a))
  adj-evaluation {X} Y e n a = subst P (retEq equiv a)
    (ST.elim {B = λ z → P (ST.map fst z)} (λ _ → ST.isSetPathImplicit) rep (fst equiv a))
    where
    P : H (suc n) (typ Y) → Type
    P = λ a → pull (suc n) (adj Y e) a ≡ up n (pull n e (τ Y n a))
    equiv : H (suc n) (typ Y) ≃ E.coHomRed (suc n) ℤ/2 Y
    equiv = fst (E.coHom≅coHomRed n ℤ/2 Y)
    rep : (f : Y →∙ EM∙ ℤ/2 (suc n)) → P ST.∣ fst f ∣₂
    rep (f , p) = cong ST.∣_∣₂ (funExt {g = adj (EM∙ ℤ/2 (suc n)) (λ x → fst (Ω→ (f , p)) (e x))} λ where
      north → p
      south → p
      (merid x i) j → doubleCompPath-filler (sym p) (cong f (e x)) p j i)
      ∙ cong ST.∣_∣₂ (funExt (λ where
          north → refl
          south → refl
          (merid x i) j → Iso.sec (Iso-EM-ΩEM+1 {G = ℤ/2} n) (fst (Ω→ (f , p)) (e x)) (~ j) i))
      ∙ cong (λ c → up n (pull n e c)) (sym (τ-pointed Y n (f , p)))
