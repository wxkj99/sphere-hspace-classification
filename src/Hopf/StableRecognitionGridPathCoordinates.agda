{-# OPTIONS --safe #-}
module Hopf.StableRecognitionGridPathCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

-- A single path of grids gives the same module coordinates at the
-- center and at either actual first-quadrant neighbor.
module Over {ℓ : Level} (R : Ring ℓ) where
  module G = Grid.FiniteGrid R

  map : {E F : G.Grid} → E ≡ F → G.GridMap E F
  map e p q = LinearIso.forward (path-iso (cong (λ H → H p q) e))

  private
    incoming-refl : (E : G.Grid) (s p q : ℕ) (x : fst (G.incoming s E p q))
      → fst (G.incoming-map s (map (refl {x = E})) p q) x ≡ x
    incoming-refl E s p q x with ≤Dec (suc (suc s)) p
    ... | yes (a , position) = cong (λ e → fst (LinearIso.forward e) x)
      (path-iso-refl (E a (q + suc s)))
    ... | no _ = refl

    outgoing-refl : (E : G.Grid) (s p q : ℕ) (x : fst (G.outgoing s E p q))
      → fst (G.outgoing-map s (map (refl {x = E})) p q) x ≡ x
    outgoing-refl E s p q x with ≤Dec (suc s) q
    ... | yes (b , position) = cong (λ e → fst (LinearIso.forward e) x)
      (path-iso-refl (E (p + suc (suc s)) b))
    ... | no _ = refl

  incoming-value : {E F : G.Grid} (e : E ≡ F) (s p q : ℕ)
    (x : fst (G.incoming s E p q))
    → fst (LinearIso.forward (path-iso (cong (λ H → G.incoming s H p q) e))) x
      ≡ fst (G.incoming-map s (map e) p q) x
  incoming-value {E} = J
    (λ F e → (s p q : ℕ) (x : fst (G.incoming s E p q))
      → fst (LinearIso.forward (path-iso (cong (λ H → G.incoming s H p q) e))) x
        ≡ fst (G.incoming-map s (map e) p q) x)
    (λ s p q x → cong (λ e → fst (LinearIso.forward e) x)
      (path-iso-refl (G.incoming s E p q)) ∙ sym (incoming-refl E s p q x))

  outgoing-value : {E F : G.Grid} (e : E ≡ F) (s p q : ℕ)
    (x : fst (G.outgoing s E p q))
    → fst (LinearIso.forward (path-iso (cong (λ H → G.outgoing s H p q) e))) x
      ≡ fst (G.outgoing-map s (map e) p q) x
  outgoing-value {E} = J
    (λ F e → (s p q : ℕ) (x : fst (G.outgoing s E p q))
      → fst (LinearIso.forward (path-iso (cong (λ H → G.outgoing s H p q) e))) x
        ≡ fst (G.outgoing-map s (map e) p q) x)
    (λ s p q x → cong (λ e → fst (LinearIso.forward e) x)
      (path-iso-refl (G.outgoing s E p q)) ∙ sym (outgoing-refl E s p q x))

  incoming-compose : (s : ℕ) {E F H : G.Grid}
    (f : G.GridMap E F) (g : G.GridMap F H) (p q : ℕ)
    (x : fst (G.incoming s E p q))
    → fst (G.incoming-map s (λ a b → compLeftModuleHom (f a b) (g a b)) p q) x
      ≡ fst (G.incoming-map s g p q) (fst (G.incoming-map s f p q) x)
  incoming-compose s f g p q x with ≤Dec (suc (suc s)) p
  ... | yes _ = refl
  ... | no _ = refl

  outgoing-compose : (s : ℕ) {E F H : G.Grid}
    (f : G.GridMap E F) (g : G.GridMap F H) (p q : ℕ)
    (x : fst (G.outgoing s E p q))
    → fst (G.outgoing-map s (λ a b → compLeftModuleHom (f a b) (g a b)) p q) x
      ≡ fst (G.outgoing-map s g p q) (fst (G.outgoing-map s f p q) x)
  outgoing-compose s f g p q x with ≤Dec (suc s) q
  ... | yes _ = refl
  ... | no _ = refl
