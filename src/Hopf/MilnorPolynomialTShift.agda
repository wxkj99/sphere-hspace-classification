{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTShift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; discreteℕ; inj-m+)
open import Cubical.Data.Nat.Order using (_<_; ≤SumLeft; <≤-trans; <-irrefl)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup; module RingTheory)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import Hopf.MilnorDyadicTrajectories using (equal; equal-hit; equal-miss)
import Hopf.MilnorPolynomialReindex as Reindex
import Hopf.MilnorPolynomialSlice as Slicing

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

equal-add : ∀ h r k → equal (h + r) (h + k) ≡ equal r k
equal-add h r k = choose (discreteℕ r k)
  where
  choose : Dec (r ≡ k) → equal (h + r) (h + k) ≡ equal r k
  choose (yes same) = subst (λ k → equal (h + r) (h + k) ≡ equal r k) same
    (equal-hit (h + r) ∙ sym (equal-hit r))
  choose (no apart) = equal-miss (h + r) (h + k) (λ e → apart (inj-m+ {m = h} e))
    ∙ sym (equal-miss r k apart)

equal-below : ∀ r h k → r < h → equal r (h + k) ≡ false
equal-below r h k small = equal-miss r (h + k) λ same →
  <-irrefl (subst (r <_) (sym same) (<≤-trans small ≤SumLeft))

module At (N : ℕ) where
  open Slicing.At N public using (module P; module T; slice; pick; pick-zero; pick-add)
  module R = CommRingStr (snd T.ring)
  module S = CommRingStr (snd P.ring)
  module RT = RingTheory (CommRing→Ring T.ring)
  module RP = RingTheory (CommRing→Ring P.ring)
  module Include = Reindex.Linear N (suc N) (0 ∷_)

  embed : P.P → T.P
  embed = Include.map
  embedHom : CommRingHom P.ring T.ring
  embedHom = Include.ringHom refl (λ rs ss → refl)

  shifted : ℕ → Vec ℕ (suc N) → Vec ℕ (suc N)
  shifted h (k ∷ rs) = (h + k) ∷ rs
  shift : ℕ → T.P → T.P
  shift h = Reindex.Linear.map (suc N) (suc N) (shifted h)

  powerT : ℕ → T.P
  powerT h = T.monomial (h ∷ replicate 0)

  baseT : Vec ℕ (suc N) → C → T.P
  baseT = DS.base
  baseP : Vec ℕ N → C → P.P
  baseP = DS.base

  opaque
    shift-multiply : ∀ h p → shift h p ≡ powerT h R.· p
    shift-multiply h = DS.DS-Ind-Prop.f (Vec ℕ (suc N)) (λ _ → C) (λ _ → str)
      (λ p → shift h p ≡ powerT h R.· p) (λ _ → R.is-set _ _)
      (sym (RT.0RightAnnihilates (powerT h)))
      (λ { (k ∷ rs) a → sym (cong₂ baseT (cong ((h + k) ∷_) (+n-vec-lid rs)) (F.·IdL a)) })
      (λ {p} {q} hp hq → cong₂ R._+_ hp hq ∙ sym (R.·DistR+ (powerT h) p q))

    shift-compose : ∀ h k p → shift h (shift k p) ≡ shift (h + k) p
    shift-compose h k p = Reindex.Composition.compose (suc N) (suc N) (suc N) (shifted k) (shifted h) p
      ∙ cong (λ f → Reindex.Linear.map (suc N) (suc N) f p)
        (funExt λ { (l ∷ rs) → cong (_∷ rs) (+-assoc h k l) })

    slice-shift : ∀ h r p → slice (h + r) (shift h p) ≡ slice r p
    slice-shift h r = DS.DS-Ind-Prop.f (Vec ℕ (suc N)) (λ _ → C) (λ _ → str)
      (λ p → slice (h + r) (shift h p) ≡ slice r p) (λ _ → P.setP _ _) refl
      (λ { (k ∷ rs) a → cong (λ b → pick b (baseP rs a)) (equal-add h r k) })
      (λ p q → cong₂ P._⊞_ p q)

    slice-below : ∀ r h → r < h → ∀ p → slice r (shift h p) ≡ P.z
    slice-below r h small = DS.DS-Ind-Prop.f (Vec ℕ (suc N)) (λ _ → C) (λ _ → str)
      (λ p → slice r (shift h p) ≡ P.z) (λ _ → P.setP _ _) refl
      (λ { (k ∷ rs) a → cong (λ b → pick b (baseP rs a)) (equal-below r h k small) })
      (λ p q → cong₂ P._⊞_ p q ∙ P.add-unit P.z)

    slice-embed : ∀ r p → slice r (embed p) ≡ pick (equal r 0) p
    slice-embed r = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → slice r (embed p) ≡ pick (equal r 0) p) (λ _ → P.setP _ _)
      (sym (pick-zero (equal r 0))) (λ rs a → refl)
      (λ {p} {q} hp hq → cong₂ P._⊞_ hp hq ∙ pick-add (equal r 0) p q)

  private
    pick-product : ∀ b p q → pick b (p P.⊗ q) ≡ p P.⊗ pick b q
    pick-product false p q = sym (RP.0RightAnnihilates p)
    pick-product true p q = refl

  opaque
    constant-multiply : ∀ r p q → slice r (embed p R.· q) ≡ p P.⊗ slice r q
    constant-multiply r = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → ∀ q → slice r (embed p R.· q) ≡ p P.⊗ slice r q)
      (λ _ → isPropΠ λ _ → P.setP _ _)
      (λ q → sym (RP.0LeftAnnihilates (slice r q)))
      (λ rs a → DS.DS-Ind-Prop.f (Vec ℕ (suc N)) (λ _ → C) (λ _ → str)
        (λ q → slice r (embed (baseP rs a) R.· q) ≡ baseP rs a P.⊗ slice r q)
        (λ _ → P.setP _ _)
        (sym (RP.0RightAnnihilates (baseP rs a)))
        (λ { (k ∷ ss) b → pick-product (equal r k) (baseP rs a) (baseP ss b) })
        (λ {p} {q} hp hq → cong₂ P._⊞_ hp hq ∙ sym (S.·DistR+ (baseP rs a) (slice r p) (slice r q))))
      (λ {p} {q} hp hq u → cong₂ P._⊞_ (hp u) (hq u) ∙ sym (S.·DistL+ p q (slice r u)))
