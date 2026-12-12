-- Upstream: aljungstrom/cubical, branch silly_steen (commit date 2026-10-07).
-- Source: Cubical/Foundations/Univalence.agda
-- Source: Cubical/Foundations/Isomorphism.agda
-- Source: Cubical/Foundations/Equiv/HalfAdjoint.agda
-- Adapted to our library version.
{-# OPTIONS --safe #-}
module LW.Compat where

open import LW.Compat.Bool public
open import LW.Compat.Pushout public
open import LW.Compat.RPn public

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence

-- From Cubical.Foundations.Univalence (silly_steen).
EquivJ>_ : ∀ {ℓ ℓ'} {A : Type ℓ} {P : (B : Type ℓ) → A ≃ B → Type ℓ'}
           → P A (idEquiv A)
           → (B : Type ℓ) (e : A ≃ B) → P B e
EquivJ>_ {A = A} {P = P} p∙ B e =
  subst (P B)
    (λ i → fst e , isPropIsEquiv _ (snd (invEquiv (invEquiv e))) (snd e) i)
    (EquivJ (λ A e → P A (invEquiv e))
      (subst (P A)
        (λ i → (idfun A)
              , isPropIsEquiv _
                  (idIsEquiv A) (snd (invEquiv (idEquiv A))) i) p∙)
      (invEquiv e))

open import LW.Compat.Nat public using (¬m<m)
open import LW.Compat.DepFinVec public

open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism

-- From Cubical.Foundations.Isomorphism (silly_steen).
private
  variable
    ℓ ℓ′ : Level
    A : Type ℓ

DomainContrIso : {B : A → Type ℓ′}
  → (c : isContr A) → Iso ((x : A) → B x) (B (c .fst))
Iso.fun (DomainContrIso c) f = f (fst c)
Iso.inv (DomainContrIso {B = B} c) pt x =
  subst B (snd c x) pt
Iso.sec (DomainContrIso {B = B} c) pt =
    (λ j → subst B
      (isProp→isSet (isContr→isProp c) _ _
        (snd c (fst c)) refl j) pt)
  ∙ transportRefl pt
Iso.ret (DomainContrIso {B = B} c) f =
  funExt λ x → subst (λ x → subst B (snd c x) (f (fst c)) ≡ f x) (snd c x)
    ((λ j → subst B (isProp→isSet (isContr→isProp c) _ _
                      (snd c (fst c)) refl j) (f (fst c)))
    ∙ transportRefl _)

open import Cubical.Foundations.Equiv.HalfAdjoint

-- From Cubical.Foundations.Equiv.HalfAdjoint (silly_steen).
module _ {ℓ ℓ' ℓ'' ℓ''' : Level} {A : Type ℓ} {A' : Type ℓ'}
  {B : A → Type ℓ''} {B' : A' → Type ℓ'''}
  (e : Iso A A') (f : (x : A) → Iso (B x) (B' (Iso.fun e x))) where
  e' = iso→HAEquiv e

  ΠIso : Iso ((x : A) → B x) ((x : A') → B' x)
  Iso.fun ΠIso g x =
    subst B' (isHAEquiv.rinv (snd e') x) (Iso.fun (f _) (g (Iso.inv e x)))
  Iso.inv ΠIso g x = Iso.inv (f _) (g (Iso.fun e x))
  Iso.sec ΠIso g =
    funExt λ x
    → cong (subst B' (isHAEquiv.rinv (snd e') x))
              (Iso.sec (f (Iso.inv e x)) _)
     ∙ (λ j → transp (λ k → B' (isHAEquiv.rinv (snd e') x (k ∨ j))) j
                 (g (isHAEquiv.rinv (snd e') x j)))
  Iso.ret ΠIso g =
    funExt λ x
     → cong (Iso.inv (f x))
         ((λ j → subst B' (isHAEquiv.com (snd e') x (~ j))
                   (Iso.fun (f (Iso.inv e (Iso.fun e x)))
                     (g (Iso.inv e (Iso.fun e x)))))
        ∙ λ j → transp (λ k → B' (fst e' (isHAEquiv.linv (snd e') x (j ∨ k)))) j
                        (Iso.fun (f (isHAEquiv.linv (snd e') x j))
                          (g (isHAEquiv.linv (snd e') x j))))
     ∙ Iso.ret (f x) (g x)

open import LW.Compat.EMRPn public

open import LW.Compat.Connected public

open import LW.Compat.Smash public
