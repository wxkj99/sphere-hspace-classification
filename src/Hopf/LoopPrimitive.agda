{-# OPTIONS --safe --lossy-unification #-}
module Hopf.LoopPrimitive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM; ΩEM+1→EM-hom)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.LoopingAction using (τ; τ-pointed)

module At (X : Pointed₀) where
  G = typ (Ω X)
  multiply : G × G → G
  multiply (p , q) = p ∙ q

  Primitive : (n : ℕ) → E.coHom n ℤ/2 G → Type
  Primitive n a = E.coHomFun n multiply a ≡ E._+ₕ_ {n = n} {G = ℤ/2}
    (E.coHomFun n fst a) (E.coHomFun n snd a)

  opaque
    suspension-primitive : (n : ℕ) (u : E.coHom (suc n) ℤ/2 (typ X))
      → Primitive n (τ X n u)
    suspension-primitive n = E.coHomPointedElim n (pt X)
      (λ _ → ST.squash₂ _ _) λ f p → representative (f , p)
      where
      representative : (f : X →∙ EM∙ ℤ/2 (suc n)) → Primitive n (τ X n ST.∣ fst f ∣₂)
      representative f = cong (E.coHomFun n multiply) (τ-pointed X n f)
        ∙ cong ST.∣_∣₂ (funExt λ pq →
          cong (ΩEM+1→EM {G = ℤ/2} n) (Ω→pres∙ f (fst pq) (snd pq))
            ∙ ΩEM+1→EM-hom n (fst (Ω→ f) (fst pq)) (fst (Ω→ f) (snd pq)))
        ∙ cong₂ (E._+ₕ_ {n = n} {G = ℤ/2})
          (sym (cong (E.coHomFun n fst) (τ-pointed X n f)))
          (sym (cong (E.coHomFun n snd) (τ-pointed X n f)))
