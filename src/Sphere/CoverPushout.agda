{-# OPTIONS --safe --cubical --no-import-sorts --guardedness #-}
module Sphere.CoverPushout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Transport using (substInPathsR)
open import Cubical.Foundations.GroupoidLaws using (assoc; symDistr; congFunct)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Pushout.Properties
  using (ΣPushout≃PushoutΣ; PushoutΣL; PushoutΣR; pushoutEquiv)
open import Cubical.HITs.Truncation.Base using (∣_∣ₕ)
open import Cubical.ZCohomology.Base using (coHomK)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_; _+ₖ_)
open import Cubical.ZCohomology.Properties
  using (Iso-Kn-ΩKn+1; Kn→ΩKn+1; ΩKn+1→Kn;
         ΩKn+1→Kn-hom; Kn→ΩKn+1-ₖ)

-- Suspension flattening, obtained from the library's arbitrary-family
-- pushout flattening theorem. The two contractible corners are Unit.
private
  module SuspensionFlattening {ℓ ℓ'} (A : Type ℓ)
                             (Q : Susp A → Type ℓ') where
    c : A → Unit
    c _ = tt

    suspensionIso : Iso (Pushout c c) (Susp A)
    Iso.fun suspensionIso (inl _) = north
    Iso.fun suspensionIso (inr _) = south
    Iso.fun suspensionIso (push a i) = merid a i
    Iso.inv suspensionIso north = inl tt
    Iso.inv suspensionIso south = inr tt
    Iso.inv suspensionIso (merid a i) = push a i
    Iso.sec suspensionIso north = refl
    Iso.sec suspensionIso south = refl
    Iso.sec suspensionIso (merid a i) = refl
    Iso.ret suspensionIso (inl tt) = refl
    Iso.ret suspensionIso (inr tt) = refl
    Iso.ret suspensionIso (push a i) = refl

    X : Pushout c c → Type ℓ'
    X = Q ∘ Iso.fun suspensionIso

    transition : A × Q north → Q south
    transition (a , p) = transport (λ i → Q (merid a i)) p

    abstract
      flatten : Σ (Susp A) Q ≃ Pushout snd transition
      flatten = compEquiv
        (invEquiv (Σ-cong-equiv-fst {B = Q} (isoToEquiv suspensionIso)))
        (compEquiv (ΣPushout≃PushoutΣ c c X)
          (pushoutEquiv (PushoutΣL c c X) (PushoutΣR c c X)
            snd transition
            (idEquiv (A × Q north))
            (ΣUnit (λ _ → Q north)) (ΣUnit (λ _ → Q south))
            refl refl))

-- This is the only transport/path-algebra calculation. It is generic so
-- typechecking it never unfolds the cohomology-space constructions.
private
  abstract
    based-transport : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
      (f : A → B) {x y : A} (r q : x ≡ y) (p : f x ≡ f x)
      → cong f r ∙ subst (λ z → f z ≡ f x) q p
        ≡ sym (cong f (q ∙ sym r)) ∙ p
    based-transport f r q p =
      cong (cong f r ∙_) (substInPathsR (cong f q) p)
      ∙ assoc (cong f r) (sym (cong f q)) p
      ∙ cong (_∙ p) (sym (symDistr (cong f q) (sym (cong f r))))
      ∙ cong (λ t → sym t ∙ p) (sym (congFunct f q (sym r)))

P : S₊ 3 → Type
P x = ∣ x ∣ₕ ≡ 0ₖ 3

E : Type
E = Σ (S₊ 3) P

μ : S₊ 2 × coHomK 2 → coHomK 2
μ (s , y) = (-ₖ ∣ s ∣ₕ) +ₖ y

private
  truncation : S₊ 3 → coHomK 3
  truncation x = ∣ x ∣ₕ

  meridian : (a : S₊ 2) → truncation north ≡ truncation south
  meridian a = cong truncation (merid a)

  σ : S₊ 2 → 0ₖ 3 ≡ 0ₖ 3
  σ a = cong truncation (merid a ∙ sym (merid north))

  transition : S₊ 2 × P north → P south
  transition (a , p) = transport (λ i → P (merid a i)) p

  -- Using the inverse Iso gives precisely ΩKn+1→Kn as the forward map.
  leftCorner : P north ≃ coHomK 2
  leftCorner = isoToEquiv (invIso (Iso-Kn-ΩKn+1 2))

  rightCorner : P south ≃ coHomK 2
  rightCorner = compEquiv (compPathlEquiv (meridian north)) leftCorner

  topCorner : (S₊ 2 × P north) ≃ (S₊ 2 × coHomK 2)
  topCorner = Σ-cong-equiv-snd (λ _ → leftCorner)

  abstract
    σ-computation : (a : S₊ 2) → Kn→ΩKn+1 2 ∣ a ∣ₕ ≡ σ a
    σ-computation a = refl

    transport-computation : (a : S₊ 2) (p : P north)
      → meridian north ∙ transition (a , p) ≡ sym (σ a) ∙ p
    transport-computation a p =
      based-transport truncation (merid north) (merid a) p

    inverse-negative : (x : coHomK 2)
      → ΩKn+1→Kn 2 (sym (Kn→ΩKn+1 2 x)) ≡ -ₖ x
    inverse-negative x =
      cong (ΩKn+1→Kn 2) (sym (Kn→ΩKn+1-ₖ 2 x))
      ∙ Iso.ret (Iso-Kn-ΩKn+1 2) (-ₖ x)

    inverse-σ : (a : S₊ 2)
      → ΩKn+1→Kn 2 (sym (σ a)) ≡ -ₖ ∣ a ∣ₕ
    inverse-σ a =
      cong (λ q → ΩKn+1→Kn 2 (sym q)) (sym (σ-computation a))
      ∙ inverse-negative ∣ a ∣ₕ

    right-square : (z : S₊ 2 × P north)
      → equivFun rightCorner (transition z) ≡ μ (equivFun topCorner z)
    right-square (a , p) =
      cong (ΩKn+1→Kn 2) (transport-computation a p)
      ∙ ΩKn+1→Kn-hom 2 (sym (σ a)) p
      ∙ cong (_+ₖ ΩKn+1→Kn 2 p) (inverse-σ a)

    change-corners : Pushout snd transition ≃ Pushout snd μ
    change-corners = pushoutEquiv snd transition snd μ
      topCorner leftCorner rightCorner refl (funExt right-square)

abstract
  E≃Pushout : E ≃ Pushout {A = S₊ 2 × coHomK 2} snd μ
  E≃Pushout = compEquiv (SuspensionFlattening.flatten (S₊ 2) P)
                       change-corners
