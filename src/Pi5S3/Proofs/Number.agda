{-

PLAN section E: the new Brunerie number vanishes.

- precompSusp   : precomposition with a suspension respects ·Susp
- W∘Σ≡0         : [id,id] ∘ Σh = 0 in π₄(S²) for every h : S³ →∙ S²
- brunerie-gen  : ϕ([id,id] ∘ Ση) = 0 for every hom ϕ : π₄(S²) → ℤ/2
                  (gives brunerie₅≡0)
- f₁-trivial    : the connecting map π₅(S⁴) → π₄(F) of F → C₀ → S⁴ is trivial
- d₁≡0          : hence d(1) = 0 for any choice of isomorphisms eA, eB

Module parameter:
  e₂ : π₄(S²) ≅ ℤ/2   (only used for 2-torsion; any iso will do)

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.Number where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels using (isSetΠ)

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Fin.Base using (fone)

open import Cubical.HITs.Susp
open import Cubical.HITs.Susp.Properties using (·Susp ; Ω∘∙σ-comp)
open import Cubical.HITs.Sn
open import Cubical.HITs.Pushout
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂ ; squash₂ ; PathIdTrunc₀Iso)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁)

open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base hiding (π)
open import Cubical.Homotopy.Group.LES
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap ; suspMapπ' ; isSurjectiveSuspMap)

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod

open import Pi5S3.Base
open import Pi5S3.Instance
open import Pi5S3.Proofs.Whitehead using (torsion2 ; k ; W≡k+k)

open GroupStr using (1g)

------------------------------------------------------------------------
-- Precomposition with a suspension

precompSusp : ∀ {ℓ ℓ' ℓ''} (A : Pointed ℓ) (C : Pointed ℓ'') {B : Pointed ℓ'}
  (f g : Susp∙ (typ A) →∙ B) (h : C →∙ A)
  → ·Susp A f g ∘∙ suspFun∙ (fst h)
   ≡ ·Susp C (f ∘∙ suspFun∙ (fst h)) (g ∘∙ suspFun∙ (fst h))
precompSusp A C {B} f g h = ΣPathP (funExt pw , sym (rUnit refl))
  where
  L : (f : Susp∙ (typ A) →∙ B) (c : typ C)
    → Ω→ f .fst (toSusp A (fst h c))
     ≡ Ω→ (f ∘∙ suspFun∙ (fst h)) .fst (toSusp C c)
  L f c = funExt⁻ (cong fst (Ω∘∙σ-comp f h)) c

  pw : (x : Susp (typ C)) → _ ≡ _
  pw north = refl
  pw south = refl
  pw (merid c i) j = cong₂ _∙_ (L f c) (L g c) j i

-- The σ-based suspension map agrees with suspFun
suspMap≡suspFun : ∀ {ℓ} {A : Pointed ℓ} (n : ℕ) (f : S₊∙ (suc n) →∙ A)
  → suspMap n f ≡ suspFun∙ (fst f)
suspMap≡suspFun {A = A} n f = ΣPathP (funExt pw , refl)
  where
  pw : (x : S₊ (suc (suc n))) → fst (suspMap n f) x ≡ suspFun (fst f) x
  pw north = refl
  pw south = merid (pt A)
  pw (merid a i) j =
    compPath-filler (merid (fst f a)) (sym (merid (pt A))) (~ j) i

------------------------------------------------------------------------
-- [id,id] ∘ Σh = 0

module _ (h : S₊∙ 3 →∙ S₊∙ 2) where
  preΣh : π' 3 (S₊∙ 2) → π' 4 (S₊∙ 2)
  preΣh = ST.map (_∘∙ suspFun∙ (fst h))

  preΣh-hom : (a b : π' 3 (S₊∙ 2))
    → preΣh (·π' 2 a b) ≡ ·π' 3 (preΣh a) (preΣh b)
  preΣh-hom = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    λ f g → cong ∣_∣₂ (precompSusp (S₊∙ 2) (S₊∙ 3) f g h)

module _ (e₂ : GroupEquiv (π 4 (𝕊 2)) (ℤGroup/ 2)) where

  W∘Σ≡0 : (h : S₊∙ 3 →∙ S₊∙ 2)
    → ∣ W ∘∙ suspFun∙ (fst h) ∣₂ ≡ 1g (snd (π 4 (𝕊 2)))
  W∘Σ≡0 h = cong (preΣh h) W≡k+k ∙ preΣh-hom h k k ∙ torsion2 e₂ _

  -- The new Brunerie number vanishes, for any ϕ : π₄(S²) → ℤ/2
  brunerie-gen : (ϕ : GroupHom (π 4 (𝕊 2)) (ℤGroup/ 2))
    → fst (fst ϕ ∣ W ∘∙ Ση ∣₂) ≡ 0
  brunerie-gen ϕ = cong (λ x → fst (fst ϕ x)) (W∘Σ≡0 η)
                 ∙ cong fst (IsGroupHom.pres1 (snd ϕ))

  ----------------------------------------------------------------------
  -- The connecting map π₅(S⁴) → π₄(F) is trivial

  open π'LES pinchW

  private
    -- given a null-homotopy of W ∘ x, Σx lifts through pinch
    liftΣ : (x : S₊∙ 4 →∙ S₊∙ 3)
      → ((z : S₊ 4) → fst W (fst x z) ≡ north)
      → isInKer (B→fib 3) (suspMapπ' 3 ∣ x ∣₂)
    liftΣ x H = Im-A→B⊂Ker-B→fib 3 _ ∣ ∣ ℓ ∣₂ , cong ∣_∣₂ (pinch∘ℓ ∙ sym (suspMap≡suspFun 3 x)) ∣₁
      where
      ℓ : S₊∙ 5 →∙ C₀
      fst ℓ north = inl tt
      fst ℓ south = inr north
      fst ℓ (merid z i) = (push (fst x z) ∙ cong inr (H z)) i
      snd ℓ = refl

      pinch∘ℓ : pinchW ∘∙ ℓ ≡ suspFun∙ (fst x)
      pinch∘ℓ = ΣPathP (funExt pw , sym (rUnit refl))
        where
        pw : (y : S₊ 5) → pinch (fst W) (fst ℓ y) ≡ suspFun (fst x) y
        pw north = refl
        pw south = refl
        pw (merid z i) j =
          (cong-∙ (pinch (fst W)) (push (fst x z)) (cong inr (H z))
          ∙ sym (rUnit (merid (fst x z)))) j i

    step : (x : π' 4 (S₊∙ 3)) → isInKer (B→fib 3) (suspMapπ' 3 x)
    step = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      λ x → PT.rec (squash₂ _ _)
        (λ (h , q) → ST.elim {B = λ h → suspMapπ' 2 h ≡ ∣ x ∣₂
                                        → isInKer (B→fib 3) (suspMapπ' 3 ∣ x ∣₂)}
          (λ _ → isSetΠ λ _ → isProp→isSet (squash₂ _ _))
          (λ h q → PT.rec (squash₂ _ _)
            (λ r → liftΣ x (funExt⁻ (cong fst r)))
            (Iso.fun PathIdTrunc₀Iso
              (cong (ST.map (W ∘∙_)) (sym q)
              ∙ cong (λ z → ∣ W ∘∙ z ∣₂) (suspMap≡suspFun 2 h)
              ∙ W∘Σ≡0 h)))
          h q)
        (isSurjectiveSuspMap 0 ∣ x ∣₂)

  f₁-trivial : (y : π' 5 (𝕊 4)) → fst (B→fib 3) y ≡ 1g (snd (π'Gr 3 fib))
  f₁-trivial y = PT.rec (squash₂ _ _)
    (λ (x , p) → subst (isInKer (B→fib 3)) p (step x))
    (isSurjectiveSuspMap 1 y)

  -- d(1) = 0, for any choice of the isomorphisms with ℤ/2
  d₁≡0 : (eA : GroupEquiv (π 5 (𝕊 4)) (ℤGroup/ 2))
         (eB : GroupEquiv (π 4 F) (ℤGroup/ 2))
    → fst (fst (fst eB) (fst (B→fib 3) (invEq (fst eA) fone))) ≡ 0
  d₁≡0 eA eB = cong (λ z → fst (fst (fst eB) z)) (f₁-trivial _)
             ∙ cong fst (IsGroupHom.pres1 (snd eB))
