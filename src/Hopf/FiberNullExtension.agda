{-# OPTIONS --safe #-}
module Hopf.FiberNullExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; assoc)
open import Cubical.Foundations.Pointed using (Pointed; _→∙_; _∘∙_)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT

module Extension {ℓX ℓB ℓK : Level} (X : Pointed ℓX) (B : Pointed ℓB) (K : Pointed ℓK)
                 (a : X →∙ B) (β : B →∙ K) where
  F = fiber (a .fst) (B .snd)
  F∙ : Pointed _
  F∙ = F , (X .snd , a .snd)

  p : F∙ →∙ X
  p = fst , refl

  ell : Ω B →∙ F∙
  ell .fst γ = X .snd , a .snd ∙ γ
  ell .snd = cong (X .snd ,_) (sym (rUnit (a .snd)))

  Null = (x : X .fst) → β .fst (a .fst x) ≡ K .snd
  -- In a pointed nullhomotopy the value at x₀ is the composite base path.
  Based : Null → Type _
  Based H = H (X .snd) ≡ (β ∘∙ a) .snd

  extend : Null → F → Ω K .fst
  extend H t = sym (H (p .fst t)) ∙∙ cong (β .fst) (t .snd) ∙∙ β .snd

  restrict-extend : (H : Null) → Based H → (γ : Ω B .fst)
                  → extend H (ell .fst γ) ≡ Ω→ β .fst γ
  restrict-extend H based γ = cong (λ h → sym h ∙∙ cong (β .fst) (a .snd ∙ γ) ∙∙ β .snd) based
    ∙ (λ i → sym (compPath-filler' (cong (β .fst) (a .snd)) (β .snd) (~ i))
             ∙∙ cong (β .fst) (compPath-filler' (a .snd) γ (~ i)) ∙∙ β .snd)

  extend∙ : (H : Null) → Based H → F∙ →∙ Ω K
  extend∙ H based .fst = extend H
  extend∙ H based .snd = cong (extend H) (sym (ell .snd)) ∙ restrict-extend H based refl ∙ Ω→ β .snd

  restrict-extend∙ : (H : Null) (based : Based H) → extend∙ H based ∘∙ ell ≡ Ω→ β
  restrict-extend∙ H based = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (restrict-extend H based))

  -- Equality of ordinary cohomology classes yields merely an *unbased*
  -- nullhomotopy. Correct its constant endpoint by one loop, uniformly in x.
  normalize : Null → Σ Null Based
  normalize H .fst x = H x ∙ sym (H (X .snd)) ∙ (β ∘∙ a) .snd
  normalize H .snd = assoc h (sym h) b ∙ cong (_∙ b) (rCancel h) ∙ sym (lUnit b)
    where
    h = H (X .snd)
    b = (β ∘∙ a) .snd

  -- Postcomposition e may in particular be ΩKₙ₊₁ → Kₙ. No choice of
  -- an actual representative for the truncated nullhomotopy is required.
  class-extension : ∀ {ℓ} {Y : Type ℓ} (e : Ω K .fst → Y)
    → ST.∣ (λ x → β .fst (a .fst x)) ∣₂ ≡ ST.∣ (λ _ → K .snd) ∣₂
    → PT.∥ Σ[ η ∈ ST.∥ (F → Y) ∥₂ ]
          (ST.map {B = Ω B .fst → Y} (λ f γ → f (ell .fst γ)) η ≡ ST.∣ (λ γ → e (Ω→ β .fst γ)) ∣₂) ∥₁
  class-extension e eq = PT.map liftClass (Iso.fun ST.PathIdTrunc₀Iso eq)
    where
    liftClass : ((λ x → β .fst (a .fst x)) ≡ (λ _ → K .snd)) → _
    liftClass h = ST.∣ (λ t → e (extend (n .fst) t)) ∣₂ ,
      cong ST.∣_∣₂ (funExt λ γ → cong e (restrict-extend (n .fst) (n .snd) γ))
      where n = normalize (funExt⁻ h)
