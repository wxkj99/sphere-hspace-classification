{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLESBasicSign where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Algebra.Group using (Group; GroupStr)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLoopReassociationNormalization as Normalize
import Hopf.StableRecognitionLoopSigns as Signs

-- The actual B→fib n uses n+1 loops of the basic connecting map.
-- Each recursive fiber/loop comparison contributes one inversion.
odd : ℕ → Bool
odd zero = true
odd (suc n) = not (odd n)

sign : (negative : Bool) (G : Group ℓ-zero) → fst G → fst G
sign false G x = x
sign true G x = GroupStr.inv (snd G) x

truncate-sign : (negative : Bool) (n : ℕ) (X : Pointed₀)
  (p : typ ((Ω^ (suc n)) X))
  → ST.∣ fst (Signs.signed negative ((Ω^ n) X)) p ∣₂
    ≡ sign negative (πGr n X) ST.∣ p ∣₂
truncate-sign false n X p = refl
truncate-sign true n X p = refl

module At {A B : Pointed₀} (f : A →∙ B) where
  private
    F = fiber∙ f

  recursive : (n : ℕ)
    → Boundary.boundary f (suc n) ∘∙ Reassociate.map (suc n) B
      ≡ Ω→ (Boundary.boundary f n ∘∙ Reassociate.map n B)
        ∘∙ Boundary.inverse-loop ((Ω^ n) (Ω B))
  recursive n =
    cong (_∘∙ Reassociate.map (suc n) B) (Boundary.boundary-step f n)
    ∙ ∘∙-assoc (Ω→ (Boundary.boundary f n))
        (Boundary.inverse-loop ((Ω^ (suc n)) B)) (Ω→ (Reassociate.map n B))
    ∙ cong (Ω→ (Boundary.boundary f n) ∘∙_)
        (Boundary.inverse-natural (Reassociate.map n B))
    ∙ sym (∘∙-assoc (Ω→ (Boundary.boundary f n)) (Ω→ (Reassociate.map n B))
        (Boundary.inverse-loop ((Ω^ n) (Ω B))))
    ∙ cong (_∘∙ Boundary.inverse-loop ((Ω^ n) (Ω B)))
        (sym (Ω→∘∙ (Boundary.boundary f n) (Reassociate.map n B)))

  zero-normalization : Boundary.boundary f zero ∘∙ Reassociate.map zero B
    ≡ Boundary.basic f
  zero-normalization = ∘∙-idˡ (Boundary.boundary f zero)
    ∙ ∘∙-idʳ (Boundary.basic f)

  opaque
    normalized : (n : ℕ)
      → Boundary.boundary f (suc n) ∘∙ Reassociate.map (suc n) B
        ≡ Signs.signed (odd n) ((Ω^ n) F) ∘∙ Ω^→ (suc n) (Boundary.basic f)
    normalized zero = recursive zero
      ∙ cong (λ h → Ω→ h ∘∙ Boundary.inverse-loop (Ω B)) zero-normalization
      ∙ sym (Boundary.inverse-natural (Boundary.basic f))
    normalized (suc n) = recursive (suc n)
      ∙ cong (λ h → Ω→ h ∘∙ Boundary.inverse-loop ((Ω^ (suc n)) (Ω B)))
          (normalized n)
      ∙ Signs.step (odd n) (Ω^→ (suc n) (Boundary.basic f))

  private
    represented : (n : ℕ) (x : fst (πGr n (Ω B)))
      → fst (LES.πLES.B→fib f n)
          (Iso.fun (fst (Reassociate.group-coordinate n B)) x)
        ≡ sign (odd n) (πGr n F) (fst (πHom n (Boundary.basic f)) x)
    represented n = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (normalized n)) p)
        ∙ truncate-sign (odd n) n F (fst (Ω^→ (suc n) (Boundary.basic f)) p))

  -- This uses the original library GrIso-πΩ-π, after proving that the
  -- recursively transparent coordinate agrees with it.
  boundary-coordinate : (n : ℕ) (x : fst (πGr n (Ω B)))
    → fst (LES.πLES.B→fib f n) (Iso.fun (fst (GrIso-πΩ-π {A = B} n)) x)
      ≡ sign (odd n) (πGr n F) (fst (πHom n (Boundary.basic f)) x)
  boundary-coordinate n x = cong (fst (LES.πLES.B→fib f n))
      (sym (Normalize.group-coordinate n B x))
    ∙ represented n x
