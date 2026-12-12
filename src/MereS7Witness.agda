{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}
module MereS7Witness where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereToPropElim)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Quaternion.Instance using (S³' ; _⋆_ ; one ; µ-lUnit ; µ-rUnit)
open import Octonion.Final using (ψS³)
open import Sphere.AssocFinal using (CD-associator)
open import S7.Transfer

module T = ToS3 S³' one _⋆_ µ-lUnit µ-rUnit ψS³

path∥₇ : (p : S₊ 7) → ∥ ptSn 7 ≡ p ∥₁
path∥₇ = sphereToPropElim 6 (λ _ → squash₁) ∣ refl ∣₁

canonicalize : T.HS7 → ∥ HSpace (S₊∙ 7) ∥₁
canonicalize (p , h) = PT.rec squash₁ step (path∥₇ p)
  where
  step : (q : ptSn 7 ≡ p) → ∥ HSpace (S₊∙ 7) ∥₁
  step q = ∣ subst (λ x → HSpace (S₊ 7 , x)) (sym q) h ∣₁

mere-S7 : ∥ HSpace (S₊∙ 7) ∥₁
mere-S7 = PT.rec squash₁ (λ x → canonicalize x) (T.∥HSpaceS7∥ CD-associator)
