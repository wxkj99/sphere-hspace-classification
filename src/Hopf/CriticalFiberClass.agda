module Hopf.CriticalFiberClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; typ; pt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM)
open import Hopf.PrimaryFiber using (H; pull)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.CriticalLoopBoundary using (Fib; include)
open import Hopf.LoopingAction using (τ; τ-pointed)
import Hopf.FiberNullExtension as Null

module At (X B : Pointed₀) (a : X →∙ B) (n : ℕ) (κ : H (suc n) (typ B)) where
  Extension : Type
  Extension = Σ[ η ∈ H n (typ (Fib a)) ] (pull n (include a) η ≡ τ B n κ)

  -- This is the nullhomotopy construction for a general primary column,
  -- including columns with nondyadic squares such as (Sq¹,Sq³,Sq⁴).
  extend : pull (suc n) (fst a) κ ≡ zeroH (suc n) → PT.∥ Extension ∥₁
  extend killed = PT.rec PT.squash₁ from-representative (represent κ)
    where
    represent : ∀ {U : Type} (u : ST.∥ U ∥₂) → PT.∥ Σ[ f ∈ U ] (ST.∣ f ∣₂ ≡ u) ∥₁
    represent = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ f → PT.∣ f , refl ∣₁)

    from-representative : Σ[ f ∈ (typ B → typ (EM∙ ℤ/2 (suc n))) ] (ST.∣ f ∣₂ ≡ κ)
      → PT.∥ Extension ∥₁
    from-representative (f , represents) = PT.rec PT.squash₁ from-null
      (Iso.fun ST.PathIdTrunc₀Iso (cong (pull (suc n) (fst a)) represents ∙ killed))
      where
      from-null : ((λ x → f (fst a x)) ≡ (λ _ → pt (EM∙ ℤ/2 (suc n)))) → PT.∥ Extension ∥₁
      from-null h = PT.map (λ { (η , restricts) → η , restricts
          ∙ sym (τ-pointed B n β) ∙ cong (τ B n) represents })
        (E.class-extension (ΩEM+1→EM {G = ℤ/2} n)
          (cong (pull (suc n) (fst a)) represents ∙ killed))
        where
        β : B →∙ EM∙ ℤ/2 (suc n)
        β = f , sym (cong f (snd a)) ∙ funExt⁻ h (pt X)
        module E = Null.Extension X B (EM∙ ℤ/2 (suc n)) a β
