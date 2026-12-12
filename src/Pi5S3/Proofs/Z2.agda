{-

Group isomorphisms into ℤ/2 are unique (Aut(ℤ/2) is trivial).

-}
module Pi5S3.Proofs.Z2 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels

open import Cubical.Data.Fin.Base
open import Cubical.Data.Empty as ⊥

open import Cubical.Relation.Nullary

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod

open IsGroupHom

private
  ≠0→≡1 : (z : Fin 2) → ¬ z ≡ fzero → z ≡ fone
  ≠0→≡1 = ℤ/2-elim (λ p → ⊥.rec (p refl)) (λ _ → refl)

  fone≠fzero : ¬ Path (Fin 2) fone fzero
  fone≠fzero p = fzero≠fone (sym p)

module _ {ℓ} {G : Group ℓ} (e₁ e₂ : GroupEquiv G (ℤGroup/ 2)) where
  private
    ψ : Fin 2 → Fin 2
    ψ y = fst (fst e₂) (invEq (fst e₁) y)

    ψ-inj : (y y' : Fin 2) → ψ y ≡ ψ y' → y ≡ y'
    ψ-inj y y' p =
        sym (secEq (fst e₁) y)
      ∙ cong (fst (fst e₁)) (invEq (congEquiv (fst e₂)) p)
      ∙ secEq (fst e₁) y'

    ψ0 : ψ fzero ≡ fzero
    ψ0 = cong (fst (fst e₂))
              (sym (cong (invEq (fst e₁)) (pres1 (snd e₁)))
              ∙ retEq (fst e₁) _)
       ∙ pres1 (snd e₂)

    ψ1 : ψ fone ≡ fone
    ψ1 = ≠0→≡1 (ψ fone) (λ p → fone≠fzero (ψ-inj _ _ (p ∙ sym ψ0)))

    ψ≡id : (y : Fin 2) → ψ y ≡ y
    ψ≡id = ℤ/2-elim ψ0 ψ1

  GroupEquivℤ/2≡ : e₁ ≡ e₂
  GroupEquivℤ/2≡ = GroupEquiv≡ (equivEq (funExt λ x →
    sym (ψ≡id (fst (fst e₁) x) ∙ refl)
    ∙ cong (fst (fst e₂)) (retEq (fst e₁) x)))

isPropGroupEquivℤ/2 : ∀ {ℓ} (G : Group ℓ) → isProp (GroupEquiv G (ℤGroup/ 2))
isPropGroupEquivℤ/2 G = GroupEquivℤ/2≡
