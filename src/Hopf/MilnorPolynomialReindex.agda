{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialReindex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Vec.Base using (Vec; replicate)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup; module RingTheory)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (Poly; PolyCommRing)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module Linear (N M : ℕ) (code : Vec ℕ N → Vec ℕ M) where
  P = Poly ℤ/2CommRing N
  Q = Poly ℤ/2CommRing M
  source = PolyCommRing ℤ/2CommRing N
  target = PolyCommRing ℤ/2CommRing M
  module S = CommRingStr (snd source)
  module T = CommRingStr (snd target)

  base : Vec ℕ M → C → Q
  base = DS.base

  map : P → Q
  map = DS.DS-Rec-Set.f (Vec ℕ N) (λ _ → C) (λ _ → str) Q T.is-set T.0r
    (λ rs a → base (code rs) a) T._+_ T.+Assoc T.+IdR T.+Comm
    (λ rs → DS.base-neutral (code rs)) (λ rs a b → DS.base-add (code rs) a b)

  zero : map S.0r ≡ T.0r
  zero = refl
  add : ∀ p q → map (p S.+ q) ≡ map p T.+ map q
  add p q = refl

  opaque
    multiply : (∀ rs ss → code (rs +n-vec ss) ≡ code rs +n-vec code ss)
      → ∀ p q → map (p S.· q) ≡ map p T.· map q
    multiply code-add = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → ∀ q → map (p S.· q) ≡ map p T.· map q)
      (λ _ → isPropΠ λ _ → T.is-set _ _)
      (λ q → sym (Cubical.Algebra.Ring.RingTheory.0LeftAnnihilates (CommRing→Ring target) (map q)))
      (λ rs a → DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
        (λ q → map (DS.base rs a S.· q) ≡ base (code rs) a T.· map q)
        (λ _ → T.is-set _ _)
        (sym (Cubical.Algebra.Ring.RingTheory.0RightAnnihilates (CommRing→Ring target) (base (code rs) a)))
        (λ ss b → cong (λ v → base v (a F.· b)) (code-add rs ss))
        (λ {p} {q} hp hq → cong₂ T._+_ hp hq ∙ sym (T.·DistR+ (base (code rs) a) (map p) (map q))))
      (λ {p} {q} hp hq r → cong₂ T._+_ (hp r) (hq r) ∙ sym (T.·DistL+ (map p) (map q) (map r)))

  ringHom : code (replicate 0) ≡ replicate 0
    → (∀ rs ss → code (rs +n-vec ss) ≡ code rs +n-vec code ss) → CommRingHom source target
  fst (ringHom code-zero code-add) = map
  snd (ringHom code-zero code-add) = makeIsCommRingHom
    (cong (λ v → base v F.1r) code-zero) add (multiply code-add)

module Composition (N M K : ℕ) (f : Vec ℕ N → Vec ℕ M) (g : Vec ℕ M → Vec ℕ K) where
  module A = Linear N M f
  module B = Linear M K g
  module C = Linear N K (λ rs → g (f rs))

  opaque
    compose : ∀ p → B.map (A.map p) ≡ C.map p
    compose = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → fst ℤ/2CommRing) (λ _ → str)
      (λ p → B.map (A.map p) ≡ C.map p) (λ _ → B.T.is-set _ _)
      refl (λ rs a → refl) (λ p q → cong₂ B.T._+_ p q)

module Identity (N : ℕ) where
  module A = Linear N N (λ rs → rs)

  opaque
    identity : ∀ p → A.map p ≡ p
    identity = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → A.map p ≡ p) (λ _ → A.T.is-set _ _) refl
      (λ rs a → refl) (λ p q → cong₂ A.T._+_ p q)
