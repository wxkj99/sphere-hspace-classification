{-

PLAN section C.

- [id,W]≡0  : [id_S², [id_S², id_S²]] = 0 in π₄(S²)
- π₄C₁≅ℤ/2  : π₄(C_[id,[id,id]]) ≅ ℤ/2   (replaces the postulate C₁≃S⁵∨S²)

plus auxiliary lemmas used in Pi5S3.Proofs.Number:
- 2-torsion of groups isomorphic to ℤ/2
- ∣ W ∣₂ ≡ k + k  for some k : π₃(S²)  (W = [id,id] ↦ -2 under π₃(S²) ≅ ℤ)

Results depending on facts proved elsewhere take them as module parameters:
  e₂     : π₄(S²) ≅ ℤ/2            (from isEquiv-η* and π₄(S³) ≅ ℤ/2)
  π₄∨    : π₄(S⁵ ∨ S²) ≅ π₄(S²)
  isPropGE : isProp (GroupEquiv G (ℤ/2))

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.Whitehead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Structure using (⟨_⟩)

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc)
open import Cubical.Data.Nat.Order.Inductive using (isProp<ᵗ)
open import Cubical.Data.Sigma
open import Cubical.Data.Int.Base using (ℤ ; pos ; negsuc) renaming (_+_ to _+ℤ_)
open import Cubical.Data.Fin.Base using (Fin ; fzero)
open import Cubical.Data.Empty as ⊥

open import Cubical.HITs.Susp
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin ; sphere→Join ; join→Sphere)
open import Cubical.HITs.Join
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
open import Cubical.HITs.Wedge.Properties using (cofibConst-⋁-Iso)
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; PathIdTrunc₀Iso)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)

open import Cubical.Homotopy.Group.Base hiding (π)
open import Cubical.Homotopy.WhiteheadProducts.Base
open import Cubical.Homotopy.WhiteheadProducts.Properties using ([∣]π'-distrR)
open import Cubical.Homotopy.Group.Pi4S3.BrunerieNumber using (fold∘W≡Whitehead)
open import Cubical.Homotopy.Group.Pi4S3.DirectProof using (π₃'S²≅ℤ ; η↦-2)

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.Group.Instances.IntMod

open import Pi5S3.Base
open import Pi5S3.Instance

open GroupStr using (1g ; _·_)

------------------------------------------------------------------------
-- 2-torsion

ℤ/2-double : (a : Fin 2) → _·_ (snd (ℤGroup/ 2)) a a ≡ 1g (snd (ℤGroup/ 2))
ℤ/2-double (zero , t) = Σ≡Prop (λ a → isProp<ᵗ {n = a} {m = 2}) refl
ℤ/2-double (suc zero , t) = Σ≡Prop (λ a → isProp<ᵗ {n = a} {m = 2}) refl
ℤ/2-double (suc (suc k) , ())

torsion2 : {G : Group₀} → GroupEquiv G (ℤGroup/ 2)
  → (x : ⟨ G ⟩) → _·_ (snd G) x x ≡ 1g (snd G)
torsion2 {G = G} e x =
  invEq (congEquiv (fst e))
    (IsGroupHom.pres· (snd e) x x
    ∙ ℤ/2-double (fst (fst e) x)
    ∙ sym (IsGroupHom.pres1 (snd e)))

------------------------------------------------------------------------
-- W = [id,id] is k + k in π₃(S²)

opaque
  unfolding W
  ∣W∣≡[id∣id] : ∣ W ∣₂ ≡ ∣ [ idfun∙ (S₊∙ 2) ∣ idfun∙ (S₊∙ 2) ] ∣₂
  ∣W∣≡[id∣id] = refl

private
  φ₃ : GroupEquiv (π'Gr 2 (S₊∙ 2)) ℤGroup
  φ₃ = π₃'S²≅ℤ

-- a "half" of W
k : π' 3 (S₊∙ 2)
k = invEq (fst φ₃) (negsuc 0)

W≡k+k : ∣ W ∣₂ ≡ ·π' 2 k k
W≡k+k = sym (retEq (fst φ₃) ∣ W ∣₂)
      ∙ cong (invEq (fst φ₃)) (φW ∙ sym φkk)
      ∙ retEq (fst φ₃) (·π' 2 k k)
  where
  φW : fst (fst φ₃) ∣ W ∣₂ ≡ negsuc 1
  φW = cong (fst (fst φ₃)) (∣W∣≡[id∣id] ∙ sym fold∘W≡Whitehead) ∙ η↦-2

  φkk : fst (fst φ₃) (·π' 2 k k) ≡ negsuc 1
  φkk = IsGroupHom.pres· (snd φ₃) k k
      ∙ cong₂ _+ℤ_ (secEq (fst φ₃) (negsuc 0)) (secEq (fst φ₃) (negsuc 0))

------------------------------------------------------------------------
-- [id_S² , W] = 0

module _ (e₂ : GroupEquiv (π 4 (𝕊 2)) (ℤGroup/ 2)) where

  [id,W]≡0 : ∣ [ idfun∙ (𝕊 2) ∣ W ] ∣₂ ≡ 1g (snd (π 4 (𝕊 2)))
  [id,W]≡0 = cong ([ ∣ idfun∙ (S₊∙ 2) ∣₂ ∣_]π') W≡k+k
           ∙ [∣]π'-distrR ∣ idfun∙ (S₊∙ 2) ∣₂ k k
           ∙ torsion2 e₂ _

  -- W' = [id , W] (join version) is null
  W'≡const : ∥ fst W' ≡ (λ _ → north) ∥₁
  W'≡const = PT.map main (Iso.fun PathIdTrunc₀Iso [id,W]≡0)
    where
    main : [ idfun∙ (𝕊 2) ∣ W ] ≡ 1Π → fst W' ≡ (λ _ → north)
    main p = funExt λ x →
        cong (fst W') (sym (Iso.ret (IsoSphereJoin 1 2) x))
      ∙ funExt⁻ (cong fst p) (join→Sphere 1 2 x)

------------------------------------------------------------------------
-- π₄(C₁) ≅ ℤ/2

private
  J₁₂ : Pointed₀
  J₁₂ = join∙ (S₊∙ 1) (S₊∙ 2)

  SuspJ≡S⁵ : Susp∙ (typ J₁₂) ≡ 𝕊 5
  SuspJ≡S⁵ = ua∙ (isoToEquiv (congSuspIso (IsoSphereJoin 1 2))) refl

module _ (e₂ : GroupEquiv (π 4 (𝕊 2)) (ℤGroup/ 2))
         (π₄S⁵∨S²≅π₄S² : GroupEquiv (π 4 (𝕊 5 ⋁∙ₗ 𝕊 2)) (π 4 (𝕊 2)))
         (isPropGE : isProp (GroupEquiv (π 4 C₁) (ℤGroup/ 2))) where

  private
    -- the cofibre of the constant map
    Cconst : Pointed₀
    Cconst = C∙ (const∙ J₁₂ (𝕊 2) .fst)

    πCconst : GroupEquiv (π 4 Cconst) (ℤGroup/ 2)
    πCconst =
      compGroupEquiv
        (GroupIso→GroupEquiv
          (π'GrIso {A = Cconst} {B = Susp∙ (typ J₁₂) ⋁∙ₗ 𝕊 2} 3
            (isoToEquiv (cofibConst-⋁-Iso {A = J₁₂} {B = 𝕊 2}) , refl)))
        (subst (λ X → GroupEquiv (π 4 (X ⋁∙ₗ 𝕊 2)) (ℤGroup/ 2))
               (sym SuspJ≡S⁵)
               (compGroupEquiv π₄S⁵∨S²≅π₄S² e₂))

  π₄C₁≅ℤ/2 : GroupEquiv (π 4 C₁) (ℤGroup/ 2)
  π₄C₁≅ℤ/2 = PT.rec isPropGE
    (λ q → subst (λ g → GroupEquiv (π 4 (C∙ g)) (ℤGroup/ 2)) (sym q) πCconst)
    (W'≡const e₂)
