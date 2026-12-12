{-# OPTIONS --safe --lossy-unification #-}
module Hopf.FiberBottomConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (assoc; rUnit; lUnit; rCancel; cong-∙; doubleCompPath-elim')
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM; EM→ΩEM+1; Iso-EM-ΩEM+1)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as G
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import LW.AdemRows using (zero-sum-equal)
import Hopf.FiberComparison as Fiber
open import Hopf.LoopingAction using (τ; τ-pointed)

private
  H : ℕ → Type → Type
  H n = E.coHom n ℤ/2
  zeroH : ∀ {W : Type} n → H n W
  zeroH n = E.0ₕ n {G = ℤ/2}
  pull : ∀ {U W : Type} n → (U → W) → H n W → H n U
  pull n = E.coHomFun n

  zero-minus : ∀ {W : Type} n (x : H n W)
    → E._-ₕ_ {n = n} {G = ℤ/2} (zeroH n) x ≡ x
  zero-minus n x = first x ∙ zero-sum-equal n (E.-ₕ x) x (E.lCancelₕ n x)
    where
    first : (x : H n _) → E._-ₕ_ {n = n} {G = ℤ/2} (zeroH n) x ≡ E.-ₕ x
    first = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (funExt λ w → G.lUnitₖ n (G.-ₖ (f w))))

  conjugate-square : ∀ {W : Type} {x y z : W} (p : x ≡ y) (q : y ≡ y) (r : y ≡ z)
    → Square refl (sym r ∙∙ q ∙∙ r) (p ∙ r) ((p ∙ q) ∙ r)
  conjugate-square p q r = compPath→Square
    (cong ((p ∙ r) ∙_) (doubleCompPath-elim' (sym r) q r)
      ∙ assoc (p ∙ r) (sym r) (q ∙ r)
      ∙ cong (_∙ (q ∙ r)) (sym (assoc p r (sym r))
          ∙ cong (p ∙_) (rCancel r) ∙ sym (rUnit p))
      ∙ assoc p q r ∙ lUnit ((p ∙ q) ∙ r))

-- This is the specified Mayer--Vietoris connecting map for the actual
-- cofiber of the loop inclusion. No transgression formula is assumed.
module At (X B : Pointed₀) (a : X →∙ B) (n : ℕ) where
  module C = Fiber.Comparison X B a
  module M = MV ℤ/2 Unit C.F C.ΩB (λ _ → tt) C.ell

  δ : H n C.ΩB → H (suc n) (cofib C.ell)
  δ = M.d n .fst

  opaque
    difference-zero : (x : H n C.F)
      → M.Δ n .fst (zeroH n , x) ≡ pull n C.ell x
    difference-zero x = zero-minus n (pull n C.ell x)

    restriction-zero : (x : H n C.F) → δ (pull n C.ell x) ≡ zeroH (suc n)
    restriction-zero x = M.Im-Δ⊂Ker-d n (pull n C.ell x)
      PT.∣ (zeroH n , x) , difference-zero x ∣₁

  module Representative (β : B →∙ EM∙ ℤ/2 (suc n)) where
    looped : H n C.ΩB
    looped = ST.∣ (λ γ → ΩEM+1→EM {G = ℤ/2} n (Ω→ β .fst γ)) ∣₂

    private
      base : β .fst (a .fst (X .snd)) ≡ 0ₖ {G = ℤ/2} (suc n)
      base = cong (β .fst) (a .snd) ∙ β .snd
      null : (f : C.F) → β .fst (a .fst (f .fst)) ≡ 0ₖ {G = ℤ/2} (suc n)
      null f = cong (β .fst) (f .snd) ∙ β .snd
      square : (γ : C.ΩB)
        → Square refl (EM→ΩEM+1 {G = ℤ/2} n (ΩEM+1→EM n (Ω→ β .fst γ)))
            base (null (C.ell γ))
      square γ = subst (λ p → Square refl p base (null (C.ell γ)))
        (sym (Iso.sec (Iso-EM-ΩEM+1 {G = ℤ/2} n) (Ω→ β .fst γ)))
        (subst (λ p → Square refl (Ω→ β .fst γ) base (p ∙ β .snd))
          (sym (cong-∙ (β .fst) (a .snd) γ))
          (conjugate-square (cong (β .fst) (a .snd)) (cong (β .fst) γ) (β .snd)))

      comparison : (z : cofib C.ell)
        → β .fst (a .fst (C.compare z))
        ≡ M.d-pre n (λ γ → ΩEM+1→EM n (Ω→ β .fst γ)) z
      comparison (inl _) = base
      comparison (inr f) = null f
      comparison (push γ i) j = square γ j i

    opaque
      connecting : δ looped ≡ pull (suc n) C.compare ST.∣ (λ x → β .fst (a .fst x)) ∣₂
      connecting = sym (cong ST.∣_∣₂ (funExt comparison))

  opaque
    transgression : (β : B →∙ EM∙ ℤ/2 (suc n))
      → δ (τ B n ST.∣ β .fst ∣₂)
      ≡ pull (suc n) C.compare ST.∣ (λ x → β .fst (a .fst x)) ∣₂
    transgression β = cong δ (τ-pointed B n β) ∙ Representative.connecting β
