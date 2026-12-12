{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTConstant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Vec.Base using (Vec; _∷_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialTShift as Shift

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)

module At (N : ℕ) where
  open Shift.At N public

  private
    base-multiply : ∀ k rs a l ss b → slice 0 (baseT (k ∷ rs) a R.· baseT (l ∷ ss) b)
      ≡ slice 0 (baseT (k ∷ rs) a) P.⊗ slice 0 (baseT (l ∷ ss) b)
    base-multiply zero rs a zero ss b = refl
    base-multiply zero rs a (suc l) ss b = sym (RP.0RightAnnihilates (baseP rs a))
    base-multiply (suc k) rs a l ss b = sym (RP.0LeftAnnihilates (slice 0 (baseT (l ∷ ss) b)))

  opaque
    multiplicative : ∀ p q → slice 0 (p R.· q) ≡ slice 0 p P.⊗ slice 0 q
    multiplicative = DS.DS-Ind-Prop.f (Vec ℕ (suc N)) (λ _ → C) (λ _ → str)
      (λ p → ∀ q → slice 0 (p R.· q) ≡ slice 0 p P.⊗ slice 0 q)
      (λ _ → isPropΠ λ _ → P.setP _ _)
      (λ q → sym (RP.0LeftAnnihilates (slice 0 q)))
      (λ { (k ∷ rs) a → DS.DS-Ind-Prop.f (Vec ℕ (suc N)) (λ _ → C) (λ _ → str)
        (λ q → slice 0 (baseT (k ∷ rs) a R.· q) ≡ slice 0 (baseT (k ∷ rs) a) P.⊗ slice 0 q)
        (λ _ → P.setP _ _)
        (sym (RP.0RightAnnihilates (slice 0 (baseT (k ∷ rs) a))))
        (λ { (l ∷ ss) b → base-multiply k rs a l ss b })
        (λ {p} {q} hp hq → cong₂ P._⊞_ hp hq ∙ sym (S.·DistR+ (slice 0 (baseT (k ∷ rs) a)) (slice 0 p) (slice 0 q))) })
      (λ {p} {q} hp hq u → cong₂ P._⊞_ (hp u) (hq u) ∙ sym (S.·DistL+ (slice 0 p) (slice 0 q) (slice 0 u)))

  hom : CommRingHom T.ring P.ring
  fst hom = slice 0
  snd hom = makeIsCommRingHom refl (λ p q → refl) multiplicative
