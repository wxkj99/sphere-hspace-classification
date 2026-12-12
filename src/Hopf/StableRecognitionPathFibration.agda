{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionPathFibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (doubleCompPath-elim)
open import Cubical.Foundations.Transport using (substInPathsL)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionWhiteheadTower as Tower

module At (B : Pointed₀) where
  Fiber : typ B → Type
  Fiber b = pt B ≡ b

  Total : Type
  Total = Σ (typ B) Fiber

  total-contractible : isContr Total
  total-contractible = isContrSingl (pt B)

  based-fiber : (Fiber (pt B) , refl) ≡ Ω B
  based-fiber = refl

  module Sections (M : ℕ) = Tower.Sections (typ B) Fiber M

module Map {A B : Pointed₀} (f : A →∙ B) where
  module S = At A
  module T = At B

  on-fiber : (a : typ A) → S.Fiber a → T.Fiber (fst f a)
  on-fiber a p = sym (snd f) ∙ cong (fst f) p

  total : S.Total → T.Total
  total (a , p) = fst f a , on-fiber a p

  total-projects : (z : S.Total) → fst (total z) ≡ fst f (fst z)
  total-projects z = refl

  -- The fiber above f(a0) must first be transported along f's supplied
  -- basepoint path.  Omitting this would replace Omega f by the wrong
  -- map whenever the pointed map does not preserve its point strictly.
  fiber-coordinate : typ (Ω A) → typ (Ω B)
  fiber-coordinate p = subst T.Fiber (snd f) (on-fiber (pt A) p)

  fiber-is-loop : (p : typ (Ω A)) → fiber-coordinate p ≡ fst (Ω→ f) p
  fiber-is-loop p =
    substInPathsL (snd f) (sym (snd f) ∙ cong (fst f) p)
    ∙ sym (doubleCompPath-elim (sym (snd f)) (cong (fst f) p) (snd f))

  based-fiber-map : Ω A →∙ Ω B
  based-fiber-map = fiber-coordinate , fiber-is-loop refl ∙ snd (Ω→ f)

  based-fiber-map-is-loop : based-fiber-map ≡ Ω→ f
  based-fiber-map-is-loop = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt fiber-is-loop)

  -- These are concrete maps of the actual finite section towers.
  -- Their transition and total-map squares are already proved in
  -- Tower.FamilyMap; no hypothetical naturality input is introduced.
  module Towers (M : ℕ) = Tower.FamilyMap
    (typ B) (typ A) T.Fiber S.Fiber (fst f) on-fiber M

  tower-total-is-actual : (M : ℕ) → Towers.total M ≡ total
  tower-total-is-actual M = refl

