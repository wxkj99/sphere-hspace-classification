{-# OPTIONS --safe #-}
module Hopf.TopReduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.HLevels
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
open import Cubical.Data.Fin.Base using (fone; fzero≠fone)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.S1.Base using (base; loop)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (merid; toSusp)
open import Cubical.HITs.Pushout.Base
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Cubical.Homotopy.HopfInvariant.Base using (Hopfβ; HopfInvariantPush)
import Cubical.ZCohomology.Base as Z
open import Hopf.Invariant using (AttachingMap)
open import Hopf.IntegerModel using (integer-model; integer-raw)

private
  red : (n : ℕ) → Z.coHomK n → EM ℤ/2 n
  red n x = inducedFun-EM {G' = ℤAbGroup} {H' = ℤ/2} (ℤ→Fin 1 , isHomℤ→Fin 1) n (integer-model n .fst x)

  raw : (n : ℕ) → S₊ (suc n) → EM-raw ℤ/2 (suc n)
  raw n x = inducedFun-EM-raw {G' = ℤAbGroup} {H' = ℤ/2} (ℤ→Fin 1 , isHomℤ→Fin 1) (suc n) (Iso.fun (integer-raw n) x)

  base-raw : (n : ℕ) → raw n (ptSn (suc n)) ≡ ptEM-raw {n = suc n} {G = ℤ/2}
  base-raw zero = refl
  base-raw (suc n) = refl

  F : (n : ℕ) → S₊ (suc n) → EM ℤ/2 (suc n)
  F n x = EM-raw→EM ℤ/2 (suc n) (raw n x)

  -- Applying the suspended coefficient map to the clutching loop is
  -- the EM delooping of the coefficient map one degree lower.
  clutch : (n : ℕ) (x : S₊ (suc n))
    → cong (F (suc n)) (toSusp (S₊∙ (suc n)) x) ≡ EM→ΩEM+1 {G = ℤ/2} (suc n) (F n x)
  clutch n x = cong-∙ (F (suc n)) (merid x) (sym (merid (ptSn (suc n))))
    ∙ cong (λ t → cong (EM-raw→EM ℤ/2 (2 + n)) (merid (raw n x)) ∙ sym (cong (EM-raw→EM ℤ/2 (2 + n)) (merid t))) (base-raw n)
    ∙ sym (cong-∙ (EM-raw→EM ℤ/2 (2 + n)) (merid (raw n x)) (sym (merid (ptEM-raw {n = suc n} {G = ℤ/2}))))
    ∙ sym (EM→ΩEM+1∘EM-raw→EM {G = ℤ/2} n (raw n x))

  down : (n : ℕ) → HⁿSⁿ↓ ℤ/2 n ST.∣ F (suc n) ∣₂ ≡ ST.∣ F n ∣₂
  down n = cong ST.∣_∣₂ (funExt λ x → cong (ΩEM+1→EM {G = ℤ/2} (suc n)) (clutch n x)
                            ∙ Iso.ret (Iso-EM-ΩEM+1 {G = ℤ/2} (suc n)) (F n x))

  detects-one : (n : ℕ) → Hⁿ[Sⁿ,G]≅G ℤ/2 n .fst .fst ST.∣ F n ∣₂ ≡ fone
  detects-one zero = Iso.ret (Iso-EM-ΩEM+1 {G = ℤ/2} 0) fone
  detects-one (suc n) = cong (Hⁿ[Sⁿ,G]≅G ℤ/2 n .fst .fst) (down n) ∙ detects-one n

  nonzero : ∀ n → ¬ (ST.∣ F n ∣₂ ≡ 0ₕ (suc n) {G = ℤ/2})
  nonzero n p = fzero≠fone (sym (IsGroupHom.pres1 (Hⁿ[Sⁿ,G]≅G ℤ/2 n .snd))
    ∙ cong (Hⁿ[Sⁿ,G]≅G ℤ/2 n .fst .fst) (sym p) ∙ detects-one n)

change-coeff : (n : ℕ) → Z.coHomK n → EM ℤ/2 n
change-coeff = red

-- Naturality of delooping on the raw sphere generators.
raw-sphere-clutch : (n : ℕ) (x : S₊ (suc n)) →
  cong (λ a → red (2 + n) (TR.∣ a ∣ₕ)) (toSusp (S₊∙ (suc n)) x)
  ≡ EM→ΩEM+1 {G = ℤ/2} (suc n) (red (suc n) TR.∣ x ∣ₕ)
raw-sphere-clutch zero x = clutch zero x
raw-sphere-clutch (suc n) x = clutch (suc n) x

module ConeTop (k : ℕ) (f : AttachingMap k) where
  private
    n = 3 + k + k
    t = 2 + k + k
    C = HopfInvariantPush k (fst f)
    module M = MV ℤ/2 Unit (S₊ (2 + k)) (S₊ n) (λ _ → tt) (fst f)
    β : coHom (suc n) ℤ/2 C
    β = ST.map (λ h x → red (suc n) (h x)) (Hopfβ k f)

    -- Translate the two connecting maps on the actual pushout constructors.
    agrees : β ≡ M.d n .fst ST.∣ F t ∣₂
    agrees = cong ST.∣_∣₂ (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a i) j → clutch t a j i })

    mid-zero : isProp (coHom n ℤ/2 (S₊ (2 + k)))
    mid-zero = isContr→isProp (subst (λ d → isContr (coHom d ℤ/2 (S₊ (2 + k)))) grade
      (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 (suc k) k))
      where
      grade : suc k + (2 + k) ≡ n
      grade = cong suc (+-suc k (suc k) ∙ cong suc (+-suc k k))

    ker : (a : coHom n ℤ/2 (S₊ n)) → M.d n .fst a ≡ 0ₕ (suc n) {G = ℤ/2} → a ≡ 0ₕ n {G = ℤ/2}
    ker a e = PT.rec (ST.squash₂ _ _) (λ { ((l , r) , p) → sym p ∙ cong (M.Δ n .fst)
        (λ i → isContr→isProp (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} t) l (0ₕ n {G = ℤ/2}) i , mid-zero r (0ₕ n {G = ℤ/2}) i)
        ∙ IsGroupHom.pres1 (M.Δ n .snd) }) (M.Ker-d⊂Im-Δ n a e)

  reduced-β-nonzero : ¬ (β ≡ 0ₕ (suc n) {G = ℤ/2})
  reduced-β-nonzero e = nonzero t (ker ST.∣ F t ∣₂ (sym agrees ∙ e))

  -- The cup-product statement may write the top degree as d+d instead.
  top-nonzero : ∀ m (index : suc n ≡ m) → ¬ (subst (λ h → coHom h ℤ/2 C) index β ≡ 0ₕ m {G = ℤ/2})
  top-nonzero m = J {x = suc n} (λ m index → ¬ (subst (λ h → coHom h ℤ/2 C) index β ≡ 0ₕ m {G = ℤ/2}))
    (λ e → reduced-β-nonzero (sym (substRefl {B = λ h → coHom h ℤ/2 C} {x = suc n} β) ∙ e))
