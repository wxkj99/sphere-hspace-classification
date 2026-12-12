{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalCoefficientTransport where

-- The specified Local finite decoder, with its actual pointwise high-
-- degree cast, is natural for coefficient homomorphism families.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω→; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.Group.Base using (π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCohomologyNaturality as Coefficients
import Hopf.StableRecognitionBorelMappingCoefficientTransport as MappingTransport

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module L = Local.At B C

  cast : {d e : ℕ} → d ≡ e → L.Cochains d →∙ L.Cochains e
  fst (cast p) f b = subst (EM (C b)) p (f b)
  snd (cast p) = funExt λ b → Cohomology.subst-EM-0ₖ p

  cast-refl : (d : ℕ) → cast (refl {x = d}) ≡ id∙ (L.Cochains d)
  cast-refl d = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousEM {G = C b} d))
    (funExt λ f → funExt λ b → transportRefl (f b))

  cast-compose : {d e f : ℕ} (p : d ≡ e) (q : e ≡ f)
    → cast q ∘∙ cast p ≡ cast (p ∙ q)
  cast-compose {f = f} p q = →∙Homogeneous≡
    (isHomogeneousPi (λ b → isHomogeneousEM {G = C b} f))
    (funExt λ x → funExt λ b → sym (substComposite (EM (C b)) p q (x b)))

  loops-cast-compose : (k : ℕ) {d e f : ℕ} (p : d ≡ e) (q : e ≡ f)
    → Ω^→ k (cast q) ∘∙ Ω^→ k (cast p) ≡ Ω^→ k (cast (p ∙ q))
  loops-cast-compose k p q = sym (Ω^→∘∙ k (cast q) (cast p))
    ∙ cong (Ω^→ k) (cast-compose p q)

  value : (k q H : ℕ) → H ≡ Mapping.height k q → π k (L.Cochains H) → L.H q
  value k q H degree x = Iso.fun (L.coordinates k q)
    (ST.map (fst (Ω^→ k (cast degree))) x)

  same-degree : (k q H : ℕ) (p t : H ≡ Mapping.height k q)
    (x : π k (L.Cochains H)) → value k q H p x ≡ value k q H t x
  same-degree k q H p t x = cong (λ e → value k q H e x) (isSetℕ _ _ p t)

  cast-value : (k q H U : ℕ) (first : H ≡ U) (second : U ≡ Mapping.height k q)
    (x : π k (L.Cochains H))
    → value k q U second (ST.map (fst (Ω^→ k (cast first))) x)
      ≡ value k q H (first ∙ second) x
  cast-value k q H U first second = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (cong (fst (≃∙map (L.coordinates∙ k q)))
      (funExt⁻ (cong fst (loops-cast-compose k first second)) p)))

  index : (k q H : ℕ) (first : H ≡ Mapping.height k q)
    {l : ℕ} (e : k ≡ l) (second : H ≡ Mapping.height l q)
    (x : π k (L.Cochains H))
    → value l q H second (subst (λ n → π n (L.Cochains H)) e x)
      ≡ value k q H first x
  index k q H first = J
    (λ l e → (second : H ≡ Mapping.height l q) (x : π k (L.Cochains H))
      → value l q H second (subst (λ n → π n (L.Cochains H)) e x)
        ≡ value k q H first x)
    (λ second x → cong (value k q H second) (transportRefl x)
      ∙ same-degree k q H second first x)

module Natural (B : Type) (C D : B → AbGroup ℓ-zero)
  (φ : (b : B) → AbGroupHom (C b) (D b)) where
  private
    module S = At B C
    module T = At B D
    module Source = Local.At B C
    module Target = Local.At B D
    module F = Coefficients.FamilyMap B B C D (λ b → b) φ

  cast-square : {d e : ℕ} (p : d ≡ e)
    → T.cast p ∘∙ F.cochains d ≡ F.cochains e ∘∙ S.cast p
  cast-square {d} = J
    (λ e p → T.cast p ∘∙ F.cochains d ≡ F.cochains e ∘∙ S.cast p)
    (cong (_∘∙ F.cochains d) (T.cast-refl d) ∙ ∘∙-idʳ (F.cochains d)
      ∙ sym (cong (F.cochains d ∘∙_) (S.cast-refl d) ∙ ∘∙-idˡ (F.cochains d)))

  loops-cast-square : (k : ℕ) {d e : ℕ} (p : d ≡ e)
    → Ω^→ k (T.cast p) ∘∙ Ω^→ k (F.cochains d)
      ≡ Ω^→ k (F.cochains e) ∘∙ Ω^→ k (S.cast p)
  loops-cast-square k {d} {e} p = sym (Ω^→∘∙ k (T.cast p) (F.cochains d))
    ∙ cong (Ω^→ k) (cast-square p) ∙ Ω^→∘∙ k (F.cochains e) (S.cast p)

  opaque
    coefficient : (k q H : ℕ) (degree : H ≡ Mapping.height k q)
      (x : π k (Source.Cochains H))
      → T.value k q H degree (ST.map (fst (Ω^→ k (F.cochains H))) x)
        ≡ fst (F.cohomology q) (S.value k q H degree x)
    coefficient k q H degree = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ x → cong ST.∣_∣₂
        (cong (fst (≃∙map (Target.coordinates∙ k q)))
            (funExt⁻ (cong fst (loops-cast-square k degree)) x)
         ∙ funExt⁻ (cong fst (F.coordinates-natural∙ k q))
             (fst (Ω^→ k (S.cast degree)) x)))

module Constant (B : Type) where
  private
    module L = Local.At B (λ _ → ℤ/2)
    module M = Mapping.At B
    module T = At B (λ _ → ℤ/2)
    module S = MappingTransport.At B

  decoder : (k q : ℕ) → ≃∙map (L.coordinates∙ k q) ≡ ≃∙map (M.coordinates∙ k q)
  decoder zero q = refl
  decoder (suc k) q = cong (≃∙map (M.step q) ∘∙_) (cong Ω→ (decoder k (suc q)))

  coefficient : (k q : ℕ) (x : π k (Mapping.Mapping B (Mapping.height k q)))
    → Iso.fun (L.coordinates k q) x ≡ Iso.fun (M.coordinates k q) x
  coefficient k q = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ x → cong ST.∣_∣₂ (cong (λ f → fst f x) (decoder k q)))

  value : (k q H : ℕ) (degree : H ≡ Mapping.height k q) (x : π k (Mapping.Mapping B H))
    → T.value k q H degree x ≡ S.value k q H degree x
  value k q H degree = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ x → cong ST.∣_∣₂ (cong (λ f → fst f (fst (Ω^→ k (T.cast degree)) x)) (decoder k q)))
