{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberAssemblyTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ)
import Hopf.StableRecognitionDependentFiberPairing as Dependent

-- An actual family of pointed fiber maps is assembled before any
-- truncation.  The change of the target index transports the maps and
-- all their point paths together.
module At (B : Type) (X Y : ℕ → B → Pointed₀)
  (f : (h : ℕ) (b : B) → X h b →∙ Y h b) where
  private module D (h : ℕ) = Dependent.Map B (X h) (Y h) (f h)

  target : ℕ → Pointed₀
  target h = fiber∙ (D.sections h)

  point-target : ℕ → B → Pointed₀
  point-target h b = fiber∙ (f h b)

  assemble : (h : ℕ) (A : Pointed₀)
    → ((b : B) → A →∙ point-target h b) → A →∙ target h
  fst (assemble h A maps) x = fst (D.assemble h) (λ b → fst (maps b) x)
  snd (assemble h A maps) i = fst (D.assemble h) (λ b → snd (maps b) i)

  cast : {h k : ℕ} (p : h ≡ k) (A : Pointed₀)
    (maps : (b : B) → A →∙ point-target h b)
    → assemble k A (λ b → subst (λ n → A →∙ point-target n b) p (maps b))
      ≡ subst (λ n → A →∙ target n) p (assemble h A maps)
  cast p A maps = sym (fromPathP (λ i → assemble (p i) A
    (λ b → subst-filler (λ n → A →∙ point-target n b) p (maps b) i)))
