{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadFirstDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; Group→AbGroup; AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Module using (LeftModule)
open import Cubical.Homotopy.Group.Base using (π-comm)
import Cubical.HITs.PropositionalTruncation as PT
import Bott.Algebra.ModuleHomologyWindow as HomologyWindow
import Hopf.StableRecognitionWhiteheadLES as Actual
import Hopf.StableRecognitionIntegralModules as Integral

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module Sequence (a : ℕ) = Actual.Sections B F M a

  -- E₂(a,k) is π_(k+2) fib(T_(a+1)→T_a), equivalently the
  -- relative group π_(k+3)(T_a,T_(a+1)).  These are abelian by EH.
  E₂ : (a k : ℕ) → AbGroup ℓ-zero
  E₂ a k = Group→AbGroup (Sequence.layer-group a (suc k)) (π-comm k)

  -- In (p,q) coordinates this actual composite has degree (+2,-1).
  d₂ : (a k : ℕ) → AbGroupHom (E₂ a (suc k)) (E₂ (suc a) k)
  d₂ a k = compGroupHom (Sequence.include a (suc (suc k)))
    (Sequence.boundary (suc a) (suc k))

  d₂-square-zero : (a k : ℕ) (x : fst (E₂ a (suc (suc k))))
    → fst (d₂ (suc a) k) (fst (d₂ a (suc k)) x)
      ≡ AbGroupStr.0g (snd (E₂ (suc (suc a)) k))
  d₂-square-zero a k x =
    cong (fst (Sequence.boundary (suc (suc a)) (suc k)))
      (Sequence.image-boundary-to-kernel-include (suc a) (suc (suc k)) _
        PT.∣ fst (Sequence.include a (suc (suc (suc k)))) x , refl ∣₁)
    ∙ IsGroupHom.pres1 (snd (Sequence.boundary (suc (suc a)) (suc k)))

  -- A concrete adjacent three-term window of the geometric differential.
  -- Integral module structure is canonical for every abelian group.
  window : (a k : ℕ) → HomologyWindow.Window {R = Integral.ℤRing}
  HomologyWindow.Window.upper (window a k) = Integral.integral (E₂ a (suc (suc k)))
  HomologyWindow.Window.center (window a k) = Integral.integral (E₂ (suc a) (suc k))
  HomologyWindow.Window.lower (window a k) = Integral.integral (E₂ (suc (suc a)) k)
  HomologyWindow.Window.up (window a k) = Integral.linear (d₂ a (suc k))
  HomologyWindow.Window.down (window a k) = Integral.linear (d₂ (suc a) k)
  HomologyWindow.Window.consecutive-zero (window a k) = d₂-square-zero a k

  module Next (a k : ℕ) = HomologyWindow.Homology (window a k)

  -- This is the actual kernel/image quotient at the middle bidegree.
  -- It is an E₃ term, not yet an implementation of the derived d₃.
  E₃ : (a k : ℕ) → LeftModule Integral.ℤRing ℓ-zero
  E₃ a k = Next.H-module a k

  cycle-class : (a k : ℕ) → Next.Cycles.H₁ a k → fst (E₃ a k)
  cycle-class a k = Next.cycle-class a k
