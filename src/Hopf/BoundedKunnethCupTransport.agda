{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethCupTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.BoundedKunnethEvaluation using (K)
open import Hopf.BoundedKunnethCupEvaluation using (Data; term; post-zero)
open import Hopf.BoundedKunnethSphereGroups using (generator-at)

-- Coordinate paths transport both the sphere input and the resulting
-- cohomology class. This is the exact dependent transport used by the
-- sparse coordinate inverse.
module At (B : Pointed₀) (S : Type) (left right : S → ℕ) (N : ℕ)
  (grade : ∀ s → left s +' right s ≡ N) (s₀ : S)
  (D : Data B (left s₀) (right s₀) N (grade s₀)) where
  k = left s₀
  q = right s₀

  T : S → Type
  T s = π' k (K (left s))

  scalar : Bool → E.coHom q ℤ/2 (typ B) → E.coHom q ℤ/2 (typ B)
  scalar false x = E.0ₕ q
  scalar true x = x

  matching : (s : S) (p : s ≡ s₀) (β : B →∙ K (right s)) (b : Bool)
    → Data.evaluate D
        (ST.map (term B (left s) (right s) N (grade s) β ∘∙_)
          (subst T (sym p) (generator-at k b)))
      ≡ scalar b
        (subst (λ n → E.coHom n ℤ/2 (typ B)) (cong right p) ST.∣ β .fst ∣₂)
  matching s p = J
    (λ s p → (β : B →∙ K (right s)) (b : Bool)
      → Data.evaluate D
          (ST.map (term B (left s) (right s) N (grade s) β ∘∙_)
            (subst T p (generator-at k b)))
        ≡ scalar b
          (subst (λ n → E.coHom n ℤ/2 (typ B)) (cong right (sym p)) ST.∣ β .fst ∣₂))
    initial (sym p)
    where
    initial : (β : B →∙ K q) (b : Bool)
      → Data.evaluate D
          (ST.map (term B k q N (grade s₀) β ∘∙_)
            (subst T refl (generator-at k b)))
        ≡ scalar b
          (subst (λ n → E.coHom n ℤ/2 (typ B)) refl ST.∣ β .fst ∣₂)
    initial β false = cong
      (λ x → Data.evaluate D (ST.map (term B k q N (grade s₀) β ∘∙_) x))
      (transportRefl (generator-at k false))
      ∙ cong (Data.evaluate D) (post-zero (K k) B k N (term B k q N (grade s₀) β))
      ∙ Data.at-zero D
    initial β true = cong
      (λ x → Data.evaluate D (ST.map (term B k q N (grade s₀) β ∘∙_) x))
      (transportRefl (generator-at k true))
      ∙ Data.at-generator D β ∙ sym (transportRefl ST.∣ β .fst ∣₂)
