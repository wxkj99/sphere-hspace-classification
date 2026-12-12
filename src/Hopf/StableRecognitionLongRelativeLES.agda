{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLongRelativeLES where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup using (Group→AbGroup)
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; π-comm)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionLongRelativeCycles as Cycles
open import Hopf.StableRecognitionExactCouple using (ExactAt)

loop-identity : (X : Pointed₀) → Ω→ (idfun∙ X) ≡ idfun∙ (Ω X)
loop-identity X = →∙Homogeneous≡ (isHomogeneousPath _ refl)
  (funExt λ p → sym (rUnit p))

loops-identity : (n : ℕ) (X : Pointed₀)
  → Ω^→ n (idfun∙ X) ≡ idfun∙ ((Ω^ n) X)
loops-identity zero X = refl
loops-identity (suc n) X = cong Ω→ (loops-identity n X)
  ∙ loop-identity ((Ω^ n) X)

π-identity : (n : ℕ) (X : Pointed₀) (x : π (suc n) X)
  → fst (πHom n (idfun∙ X)) x ≡ x
π-identity n X = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (loops-identity (suc n) X)) p))

module Composite (A B C : Type) (a₀ : A) (f : A → B) (g : B → C) (n : ℕ) where
  module F = Fiber.Square A C B C a₀ (λ a → g (f a)) g f (λ c → c) (λ _ → refl)
  module N = Boundary.Square A C B C a₀ (λ a → g (f a)) g f (λ c → c) (λ _ → refl)

  transition : F.source-upper →∙ F.target-upper
  transition = f , refl

  down : F.target-upper →∙ F.target-lower
  down = g , refl

  composite-normalization : down ∘∙ transition ≡ F.source
  composite-normalization = ΣPathP (refl , sym (rUnit refl))

  module-of : (k : ℕ) (X : Pointed₀) → LeftModule Integral.ℤRing ℓ-zero
  module-of k X = Integral.integral (Group→AbGroup (πGr (suc k) X) (π-comm k))

  composed-value : (x : π (suc (suc n)) F.source-upper)
    → fst (F.S.A→B (suc n)) x
      ≡ fst (πHom (suc n) down) (fst (πHom (suc n) transition) x)
  composed-value x = cong (λ h → fst (πHom (suc n) h) x)
      (sym composite-normalization)
    ∙ Fiber.π-compose (suc n) down transition x

  -- Every field comes from the actual two long exact sequences and
  -- their actual noninvertible fiber-square map.  No exactness or
  -- naturality field is supplied as an external assumption.
  diagram : Cycles.LongDiagram Integral.ℤRing
  Cycles.LongDiagram.A diagram = module-of n F.source-upper
  Cycles.LongDiagram.B diagram = module-of n F.target-upper
  Cycles.LongDiagram.C diagram = module-of n F.target-lower
  Cycles.LongDiagram.P diagram = module-of (suc n) F.source-lower
  Cycles.LongDiagram.L diagram = module-of n F.source-fiber
  Cycles.LongDiagram.E diagram = module-of n F.target-fiber
  Cycles.LongDiagram.transition diagram = Integral.linear (πHom (suc n) transition)
  Cycles.LongDiagram.down diagram = Integral.linear (πHom (suc n) down)
  Cycles.LongDiagram.short-j diagram = Integral.linear (F.T.B→fib (suc n))
  Cycles.LongDiagram.short-k diagram = Integral.linear (F.T.fib→A (suc n))
  Cycles.LongDiagram.long-j diagram = Integral.linear (F.S.B→fib (suc n))
  Cycles.LongDiagram.long-k diagram = Integral.linear (F.S.fib→A (suc n))
  Cycles.LongDiagram.restrict diagram = Integral.linear (πHom (suc n) F.pointed-map)
  Cycles.LongDiagram.short-j-k diagram .ExactAt.zero x =
    F.T.Im-B→fib⊂Ker-fib→A (suc n) _ PT.∣ x , refl ∣₁
  Cycles.LongDiagram.short-j-k diagram .ExactAt.preimage =
    F.T.Ker-fib→A⊂Im-B→fib (suc n)
  Cycles.LongDiagram.short-k-down diagram .ExactAt.zero x =
    F.T.Im-fib→A⊂Ker-A→B (suc n) _ PT.∣ x , refl ∣₁
  Cycles.LongDiagram.short-k-down diagram .ExactAt.preimage =
    F.T.Ker-A→B⊂Im-fib→A (suc n)
  Cycles.LongDiagram.long-k-down diagram .ExactAt.zero x =
    sym (composed-value (fst (F.S.fib→A (suc n)) x))
    ∙ F.S.Im-fib→A⊂Ker-A→B (suc n) _ PT.∣ x , refl ∣₁
  Cycles.LongDiagram.long-k-down diagram .ExactAt.preimage x h =
    F.S.Ker-A→B⊂Im-fib→A (suc n) x (composed-value x ∙ h)
  Cycles.LongDiagram.j-square diagram x = N.homotopy-boundary-square (suc n) x
    ∙ cong (fst (F.T.B→fib (suc n))) (π-identity (suc (suc n)) F.source-lower x)
  Cycles.LongDiagram.k-square diagram = F.include-square (suc n)

  module Actual = Cycles.Presentation diagram
  open Actual public
