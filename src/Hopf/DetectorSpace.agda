module Hopf.DetectorSpace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; doubleℕ; snotz)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+; +'-comm)
open import Cubical.Data.Fin using (Fin; fone; fzero; isSetFin)
open import Cubical.Data.Int using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as ⊥
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing using (CommRing; CommRing→Ring; CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring; ℤ/2CommRing)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM0ₖ; EMFun-EM→ΩEM+1; Iso-EM-ΩEM+1;
    EM→ΩEM+1; ΩEM+1→EM-gen; ΩEM+1-gen→EM-0ₖ; ΩEM+1→EM-gen-refl)
import Cubical.Cohomology.EilenbergMacLane.Base as EMH
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Bott.Coh.K2 as K2
import Bott.Coh.K2Powers as KP
import Hopf.CriticalEvaluationCore as S

private
  H : ℕ → Type
  H n = S.H n S.P
  z : (n : ℕ) → H n
  z n = EMH.0ₕ n {G = ℤ/2}
  reduction : AbGroupHom ℤAbGroup ℤ/2
  reduction = ℤ→Fin 1 , isHomℤ→Fin 1
  ρ = inducedFun-EM {G' = ℤAbGroup} {H' = ℤ/2} reduction

  -- Unbased maps suffice: the generalized loop decoder uses f(0) as base,
  -- so this measurement is invariant under free homotopies of f.
  Ω-map : (n : ℕ) → (EM ℤAbGroup (suc n) → EM ℤ/2 (suc n))
        → EM ℤAbGroup n → EM ℤ/2 n
  Ω-map n f a = ΩEM+1→EM-gen {G = ℤ/2} n (f (0ₖ {G = ℤAbGroup} (suc n)))
    (cong f (EM→ΩEM+1 {G = ℤAbGroup} n a))

  Ω-reduction : (n : ℕ) → Ω-map n (ρ (suc n)) ≡ ρ n
  Ω-reduction n = funExt λ a →
    (λ i → ΩEM+1→EM-gen {G = ℤ/2} n (inducedFun-EM0ₖ {ϕ = reduction} (suc n) i)
      (EMFun-EM→ΩEM+1 {ϕ = reduction} n a (~ i)))
    ∙ ΩEM+1-gen→EM-0ₖ {G = ℤ/2} n _ ∙ Iso.ret (Iso-EM-ΩEM+1 {G = ℤ/2} n) (ρ n a)

  Ω-zero : (n : ℕ) → Ω-map n (λ _ → 0ₖ {G = ℤ/2} (suc n)) ≡ (λ _ → 0ₖ {G = ℤ/2} n)
  Ω-zero n = funExt λ a → ΩEM+1→EM-gen-refl {G = ℤ/2} n _

-- Evaluate π₂(f) on +1; in contrast to an abstract dimension count this
-- detects the specific coefficient-reduction representative used by S.y.
measure : H 2 → Fin 2
measure = ST.rec (isSetFin {k = 2}) (λ f → Ω-map 0 (Ω-map 1 f) (pos 1))

opaque
  measure-y : measure S.y ≡ fone
  measure-y = cong (λ f → Ω-map 0 f (pos 1)) (Ω-reduction 1)
            ∙ funExt⁻ (Ω-reduction 0) (pos 1)

  measure-zero : measure (z 2) ≡ fzero
  measure-zero = cong (λ f → Ω-map 0 f (pos 1)) (Ω-zero 1)
               ∙ funExt⁻ (Ω-zero 0) (pos 1)

  y-nonzero : ¬ (S.y ≡ z 2)
  y-nonzero p = snotz (cong fst (sym measure-y ∙ cong measure p ∙ measure-zero))

module E = KP.EulerPowers ℤ/2CommRing

opaque
  -- The nonzero mod-2 element in H² is unique. This identifies the two
  -- actual classes, without requiring a separately chosen sign of the Euler class.
  y≡e : S.y ≡ E.e
  y≡e = sym (E.class-coefficient 1 S.y) ∙ classify (E.coefficient 1 S.y)
    (λ p → y-nonzero (sym (E.class-coefficient 1 S.y) ∙ p))
    where
    classify : (a : Fin 2) → ¬ (E.coefficientClass 1 a ≡ z 2) → E.coefficientClass 1 a ≡ E.e
    classify = ℤ/2-elim (λ nz → ⊥.rec (nz (IsGroupHom.pres1 (E.evenEquiv 1 .snd))))
                         (λ _ → E.ePower-one)

  odd-zero : (k : ℕ) (x : H (suc (2 · k))) → x ≡ z (suc (2 · k))
  odd-zero = K2.K2-odd ℤ/2CommRing

private
  step : (n : ℕ) → H n → H (2 + n)
  step n a = subst H (+'≡+ 2 n) (Cup._⌣_ {G'' = ℤ/2Ring} {n = 2} {m = n} S.y a)

  right : (n : ℕ) → H 2 → H n → H (n +' 2)
  right n b a = Cup._⌣_ {G'' = ℤ/2Ring} {n = n} {m = 2} a b

  left : (n : ℕ) → H 2 → H n → H (2 + n)
  left n b a = subst H (+'≡+ 2 n) (Cup._⌣_ {G'' = ℤ/2Ring} {n = 2} {m = n} b a)

  opaque
    swap : (n : ℕ) (b : H 2) → isEquiv (right n b) → isEquiv (left n b)
    swap n b er = subst (λ f → isEquiv {A = H n} {B = H (2 + n)} f)
      (sym (funExt λ a → cong (subst H (+'≡+ 2 n)) (Cup.comm⌣ℤ/2 2 n b a)))
      (compEquiv (right n b , er)
        (compEquiv (substEquiv H (+'-comm n 2)) (substEquiv H (+'≡+ 2 n))) .snd)

    -- Make the conversion from Bott's cup-e before specializing R. With
    -- R concrete, unfolding the constructed Gysin orientation is costly.
    right-is-equiv : (R : CommRing ℓ-zero) (n : ℕ)
      → isEquiv {A = EMH.coHom n (CommRing→AbGroup R) K2.K₂}
                {B = EMH.coHom (n +' 2) (CommRing→AbGroup R) K2.K₂}
        (λ x → Cup._⌣_ {G'' = CommRing→Ring R} {A = K2.K₂} {n = n} {m = 2} x (K2.eK₂ R))
    right-is-equiv R n = K2.cup-e-isEquiv R n

  step-zero : (n : ℕ) → step n (z n) ≡ z (2 + n)
  step-zero n = cong (subst H (+'≡+ 2 n)) (Cup.⌣-0ₕ {G'' = ℤ/2Ring} 2 n S.y)
              ∙ fromPathP (λ i → z (+'≡+ 2 n i))

-- Checked reduction to the left-cup Gysin equivalence. Keeping this
-- premise explicit avoids claiming a checked specialization of the
-- transported Gysin map to these exact degree conventions.
module FromCupEquiv (step-equiv : (n : ℕ) → isEquiv (step n)) where
  powers-nonzero : (t : ℕ) → ¬ (S.yPow t ≡ z (doubleℕ t))
  powers-nonzero zero p = snotz (cong (λ x → fst (ST.rec (isSetFin {k = 2}) (λ f → f K2.k₂) x)) p)
  powers-nonzero (suc t) p = powers-nonzero t
    (inj (step (doubleℕ t) , step-equiv (doubleℕ t)) (p ∙ sym (step-zero (doubleℕ t))))
    where
    inj : {A B : Type} (e : A ≃ B) {a b : A} → e .fst a ≡ e .fst b → a ≡ b
    inj e {a} {b} q = sym (retEq e a) ∙ cong (invEq e) q ∙ retEq e b
