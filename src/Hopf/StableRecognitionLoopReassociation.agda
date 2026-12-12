{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLoopReassociation where

-- Reassociation of finite loops with its specified recursive map.
-- The successor is literally Omega of the preceding equivalence, so
-- compatibility with the recursive actual LES boundary can be proved
-- without erasing a loop-coordinate path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupIso→GroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω≃∙; Ω→∘∙; Ω→pres∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom)
import Cubical.HITs.SetTruncation as ST

unroll : (n : ℕ) (X : Pointed₀) → (Ω^ n) (Ω X) ≃∙ (Ω^ (suc n)) X
unroll zero X = idEquiv _ , refl
unroll (suc n) X = Ω≃∙ (unroll n X)

map : (n : ℕ) (X : Pointed₀) → (Ω^ n) (Ω X) →∙ (Ω^ (suc n)) X
map n X = ≃∙map (unroll n X)

natural : {X Y : Pointed₀} (n : ℕ) (f : X →∙ Y)
  → map n Y ∘∙ Ω^→ n (Ω→ f) ≡ Ω^→ (suc n) f ∘∙ map n X
natural zero f = ∘∙-idʳ (Ω→ f) ∙ sym (∘∙-idˡ (Ω→ f))
natural {X} {Y} (suc n) f = sym (Ω→∘∙ (map n Y) (Ω^→ n (Ω→ f)))
  ∙ cong Ω→ (natural n f)
  ∙ Ω→∘∙ (Ω^→ (suc n) f) (map n X)

group-coordinate : (n : ℕ) (X : Pointed₀) → GroupIso (πGr n (Ω X)) (πGr (suc n) X)
fst (group-coordinate n X) = ST.setTruncIso (equivToIso (fst (unroll (suc n) X)))
snd (group-coordinate n X) = makeIsGroupHom
  (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ p q → cong ST.∣_∣₂ (Ω→pres∙ (map n X) p q)))

group-natural : {X Y : Pointed₀} (n : ℕ) (f : X →∙ Y) (x : π (suc n) (Ω X))
  → fst (GroupIso→GroupHom (group-coordinate n Y)) (fst (πHom n (Ω→ f)) x)
    ≡ fst (πHom (suc n) f) (fst (GroupIso→GroupHom (group-coordinate n X)) x)
group-natural n f = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (natural (suc n) f)) p))
