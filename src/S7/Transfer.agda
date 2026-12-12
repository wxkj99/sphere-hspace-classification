{-# OPTIONS --cubical --safe --guardedness #-}
{-# OPTIONS --cubical --safe #-}
{-
  Generic end of the S⁷ pipeline.

  Input: an H-space (S, e, _·_) with both unit laws, at ANY universe level, together with
  an equivalence ψ : S ≃ S₊ 3.  No division is needed as input: left and right
  multiplications are equivalences automatically (S₊ 3 is connected and isEquiv is a
  proposition).

  Output:
    ToS3       : the structure transported to S₊ 3 (a Type₀), with isEqL₃ / isEqR₃,
                 and associativity transported (actual or mere);
    S7From     : given actual associativity, the octonionic structure on S₊ 7
                 (Octonion.Double.Octonionic: HSpaceS7, HopfO, TotalSpaceO≅S15);
    ∥HSpaceS7∥ : given mere associativity, mere existence of an H-space structure on S₊ 7.
-}
module S7.Transfer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)
open import Cubical.Homotopy.HSpace using (HSpace)

open import Octonion.Double using (module Octonionic)

module ToS3 {ℓ} (S : Type ℓ) (e : S) (_·_ : S → S → S)
  (lu : ∀ x → e · x ≡ x) (ru : ∀ x → x · e ≡ x) (ψ : S ≃ S₊ 3) where

  private
    to : S → S₊ 3
    to = fst ψ
    from : S₊ 3 → S
    from = invEq ψ

  e₃ : S₊ 3
  e₃ = to e

  _·₃_ : S₊ 3 → S₊ 3 → S₊ 3
  x ·₃ y = to (from x · from y)

  lu₃ : ∀ x → e₃ ·₃ x ≡ x
  lu₃ x = cong to (cong (_· from x) (retEq ψ e) ∙ lu (from x)) ∙ secEq ψ x

  ru₃ : ∀ x → x ·₃ e₃ ≡ x
  ru₃ x = cong to (cong (from x ·_) (retEq ψ e) ∙ ru (from x)) ∙ secEq ψ x

  Assoc : Type ℓ
  Assoc = ∀ x y z → (x · y) · z ≡ x · (y · z)

  Assoc₃ : Type
  Assoc₃ = ∀ x y z → (x ·₃ y) ·₃ z ≡ x ·₃ (y ·₃ z)

  assoc₃ : Assoc → Assoc₃
  assoc₃ a x y z =
    cong to ( cong (_· from z) (retEq ψ (from x · from y))
            ∙ a (from x) (from y) (from z)
            ∙ cong (from x ·_) (sym (retEq ψ (from y · from z))))

  -- connectivity of S₊ 3
  conn : (y : S₊ 3) → ∥ north ≡ y ∥₁
  conn = sphereToPropElim 2 (λ _ → squash₁) ∣ refl ∣₁

  path∥ : (a b : S₊ 3) → ∥ a ≡ b ∥₁
  path∥ a b = PT.map2 (λ p q → sym p ∙ q) (conn a) (conn b)

  isEqL₃ : ∀ a → isEquiv (a ·₃_)
  isEqL₃ a = PT.rec (isPropIsEquiv _) (λ p → subst (λ b → isEquiv (b ·₃_)) p base) (path∥ e₃ a)
    where
    base : isEquiv (e₃ ·₃_)
    base = subst isEquiv (sym (funExt lu₃)) (idIsEquiv _)

  isEqR₃ : ∀ a → isEquiv (_·₃ a)
  isEqR₃ a = PT.rec (isPropIsEquiv _) (λ p → subst (λ b → isEquiv (_·₃ b)) p base) (path∥ e₃ a)
    where
    base : isEquiv (_·₃ e₃)
    base = subst isEquiv (sym (funExt ru₃)) (idIsEquiv _)

  -- the octonionic structure, from actual associativity
  module S7From (a : Assoc) =
    Octonionic (S₊ 3) e₃ _·₃_ lu₃ ru₃ (assoc₃ a) isEqL₃ isEqR₃ (idEquiv _)

  -- mere version
  HS7 : Type
  HS7 = Σ[ p ∈ S₊ 7 ] HSpace (S₊ 7 , p)

  hs7 : Assoc → HS7
  hs7 a = _ , S7From.HSpaceS7 a

  ∥HSpaceS7∥ : ∥ Assoc ∥₁ → ∥ HS7 ∥₁
  ∥HSpaceS7∥ = PT.map hs7
