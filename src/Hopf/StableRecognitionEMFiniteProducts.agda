{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionEMFiniteProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivFromIsContr)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.WhiteheadsLemma using (ΩEquiv→Equiv)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; EM→Prop)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM0ₖ; EMFun-EM→ΩEM+1;
         EM≃ΩEM+1; EM→ΩEM+1)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionFiniteProducts as Finite

components : {X : Type} (x₀ : X) → ((x : X) → PT.∥ x₀ ≡ x ∥₁)
  → isContr ST.∥ X ∥₂
components x₀ paths = ST.∣ x₀ ∣₂ , ST.elim
  (λ _ → ST.isSetPathImplicit)
  (λ x → PT.rec (ST.squash₂ _ _) (cong ST.∣_∣₂) (paths x))

em-components : (C : AbGroup ℓ-zero) (n : ℕ)
  → isContr ST.∥ EM C (suc n) ∥₂
em-components C n = components (0ₖ (suc n))
  (EM→Prop C n (λ _ → PT.squash₁) PT.∣ refl ∣₁)

module At (N : ℕ) (C : Fin N → AbGroup ℓ-zero) where
  Product : AbGroup ℓ-zero
  Product = ΠAbGroup C

  projection : (i : Fin N) → AbGroupHom Product (C i)
  projection i = (λ f → f i) , makeIsGroupHom (λ _ _ → refl)

  Target : ℕ → Pointed₀
  Target n = ((i : Fin N) → EM (C i) n) , (λ i → 0ₖ n)

  project : (n : ℕ) → EM Product n → typ (Target n)
  project n x i = inducedFun-EM (projection i) n x

  pointed : (n : ℕ) → EM∙ Product n →∙ Target n
  pointed n = project n , funExt (λ i → inducedFun-EM0ₖ {ϕ = projection i} n)

  loop-section : (n : ℕ)
    → Iso (typ (Ω (Target n))) ((i : Fin N) → typ (Ω (EM∙ (C i) n)))
  Iso.fun (loop-section n) p i j = p j i
  Iso.inv (loop-section n) p j i = p i j
  Iso.sec (loop-section n) p = refl
  Iso.ret (loop-section n) p = refl

  target-loop : (n : ℕ) → typ (Target n) ≃ typ (Ω (Target (suc n)))
  target-loop n = compEquiv (equivΠCod (λ i → EM≃ΩEM+1 {G = C i} n))
    (isoToEquiv (invIso (loop-section (suc n))))

  loop-square : (n : ℕ) (x : EM Product n)
    → fst (target-loop n) (project n x)
      ≡ fst (Ω→ (pointed (suc n))) (EM→ΩEM+1 n x)
  loop-square zero x = (λ j k i →
    EMFun-EM→ΩEM+1 {G = Product} {H = C i} {ϕ = projection i} zero x j k) ∙ rUnit _
  loop-square (suc n) x = (λ j k i →
    EMFun-EM→ΩEM+1 {G = Product} {H = C i} {ϕ = projection i} (suc n) x j k) ∙ rUnit _

  loop-equivalence : (n : ℕ) → isEquiv (project n)
    → isEquiv (fst (Ω→ (pointed (suc n))))
  loop-equivalence n h = subst isEquiv (funExt λ p →
    loop-square n (invEq (EM≃ΩEM+1 {G = Product} n) p)
    ∙ cong (fst (Ω→ (pointed (suc n)))) (secEq (EM≃ΩEM+1 {G = Product} n) p))
    (snd (compEquiv (invEquiv (EM≃ΩEM+1 {G = Product} n))
      (compEquiv (project n , h) (target-loop n))))

  target-components : (n : ℕ) → isContr ST.∥ typ (Target (suc n)) ∥₂
  target-components n = isOfHLevelRetractFromIso 0 (Finite.finite-truncation N _)
    (isOfHLevelΠ 0 (λ i → em-components (C i) n))

  unloop : (n : ℕ) → isEquiv (fst (Ω→ (pointed (suc n))))
    → isEquiv (project (suc n))
  unloop n h = ΩEquiv→Equiv (project (suc n))
    (isEquivFromIsContr _ (em-components Product n) (target-components n))
    (EM→Prop Product n (λ _ → isPropIsEquiv _)
      (transport (λ t → isEquiv (fst (Ω→
        {A = EM∙ Product (suc n)}
        {B = (typ (Target (suc n)) , snd (pointed (suc n)) (~ t))}
        (project (suc n) , λ j → snd (pointed (suc n)) (~ t ∧ j))))) h))

  project-isEquiv : (n : ℕ) → isEquiv (project n)
  project-isEquiv zero = snd (idEquiv _)
  project-isEquiv (suc n) = unloop n (loop-equivalence n (project-isEquiv n))

  equivalence : (n : ℕ) → EM∙ Product n ≃∙ Target n
  equivalence n = (project n , project-isEquiv n) , snd (pointed n)

