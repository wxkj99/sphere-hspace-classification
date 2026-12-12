{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionGridUpperFromLower where

-- The actual same-arrow laws turn a global outgoing square into the
-- incoming square.  The positive source has total degree one smaller;
-- negative incoming terms are the genuine zero module.  All selected
-- module coordinates and all bound proofs are retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonReverse as Reverse
import Hopf.StableRecognitionGridPositiveCoordinates as Positive

module Over {ℓ : Level} (R : Ring ℓ) (D s : ℕ)
  (E F : Grid.FiniteGrid.Grid R)
  (f : Grid.FiniteGrid.GridMap R E F)
  (source : (p q : ℕ) → Grid.FiniteGrid.Differential R s E p q)
  (target : (p q : ℕ) → p + q ≤ D → Grid.FiniteGrid.Differential R s F p q) where
  private
    module G = Grid.FiniteGrid R
    module P = Positive.Over R
    module V = Reverse.Reverse R

  SourceArrow : Type ℓ
  SourceArrow = (a b : ℕ) (x : fst (G.incoming s E (a + suc (suc s)) b))
    → fst (G.Differential.up (source (a + suc (suc s)) b)) x
      ≡ fst (LinearIso.forward (P.outgoing s E a (b + suc s) (b , refl)))
        (fst (G.Differential.down (source a (b + suc s)))
          (fst (LinearIso.forward (P.incoming s E (a + suc (suc s)) b (a , refl))) x))

  TargetArrow : Type ℓ
  TargetArrow = (a b : ℕ) (total : (a + suc (suc s)) + b ≤ D)
    (below : a + (b + suc s) ≤ D) (x : fst (G.incoming s F (a + suc (suc s)) b))
    → fst (G.Differential.up (target (a + suc (suc s)) b total)) x
      ≡ fst (LinearIso.forward (P.outgoing s F a (b + suc s) (b , refl)))
        (fst (G.Differential.down (target a (b + suc s) below))
          (fst (LinearIso.forward (P.incoming s F (a + suc (suc s)) b (a , refl))) x))

  LowerSquare : Type ℓ
  LowerSquare = (p q : ℕ) → suc (p + q) ≤ D → (bound : p + q ≤ D)
    → (x : fst (E p q))
    → fst (G.outgoing-map s f p q) (fst (G.Differential.down (source p q)) x)
      ≡ fst (G.Differential.down (target p q bound)) (fst (f p q) x)

  module FromArrows (source-arrow : SourceArrow) (target-arrow : TargetArrow)
    (lower-square : LowerSquare) where
    private
      SourceTotal : (a b : ℕ) → suc (a + (b + suc s)) ≡ (a + suc (suc s)) + b
      SourceTotal a b = solveℕ!

      canonical : (a b : ℕ) (total : (a + suc (suc s)) + b ≤ D)
        (x : fst (G.incoming s E (a + suc (suc s)) b))
        → fst (f (a + suc (suc s)) b) (fst (G.Differential.up (source (a + suc (suc s)) b)) x)
          ≡ fst (G.Differential.up (target (a + suc (suc s)) b total))
            (fst (G.incoming-map s f (a + suc (suc s)) b) x)
      canonical a b total x = cong (fst (f (a + suc (suc s)) b)) (source-arrow a b x)
        ∙ P.outgoing-natural s E F f a (b + suc s) (b , refl)
          (fst (G.Differential.down (source a (b + suc s)))
            (fst (LinearIso.forward input) x))
        ∙ cong (fst (LinearIso.forward output))
          (lower-square a (b + suc s) strict below (fst (LinearIso.forward input) x))
        ∙ cong (λ z → fst (LinearIso.forward output)
            (fst (G.Differential.down (target a (b + suc s) below)) z))
          (P.incoming-natural s E F f (a + suc (suc s)) b (a , refl) x)
        ∙ sym (target-arrow a b total below (fst (G.incoming-map s f (a + suc (suc s)) b) x))
        where
        strict = subst (_≤ D) (sym (SourceTotal a b)) total
        below = <-weaken strict
        input = P.incoming s E (a + suc (suc s)) b (a , refl)
        output = P.outgoing s F a (b + suc s) (b , refl)

      Formula : (q : ℕ) → Σ[ p ∈ ℕ ] p + q ≤ D → Type ℓ
      Formula q (p , total) = (x : fst (G.incoming s E p q))
        → fst (f p q) (fst (G.Differential.up (source p q)) x)
          ≡ fst (G.Differential.up (target p q total)) (fst (G.incoming-map s f p q) x)

      positive : (p q : ℕ) (total : p + q ≤ D) → suc (suc s) ≤ p → Formula q (p , total)
      positive p q total (a , position) = subst (Formula q)
        (Σ≡Prop (λ _ → isProp≤) position)
        (canonical a q (subst (λ t → t + q ≤ D) (sym position) total))

      negative : (p q : ℕ) (total : p + q ≤ D) → ¬ (suc (suc s) ≤ p) → Formula q (p , total)
      negative p q total outside x =
        cong (λ z → fst (f p q) (fst (G.Differential.up (source p q)) z))
          (isContr→isProp (V.incoming-contractible s E p q outside) x _)
        ∙ cong (fst (f p q)) (IsLeftModuleHom.pres0 (snd (G.Differential.up (source p q))))
        ∙ IsLeftModuleHom.pres0 (snd (f p q))
        ∙ sym (IsLeftModuleHom.pres0 (snd (G.Differential.up (target p q total))))
        ∙ cong (fst (G.Differential.up (target p q total)))
          (isContr→isProp (V.incoming-contractible s F p q outside) _
            (fst (G.incoming-map s f p q) x))

    upper-square : (p q : ℕ) (total : p + q ≤ D) → Formula q (p , total)
    upper-square p q total = decide (≤Dec (suc (suc s)) p)
      where
      decide : Dec (suc (suc s) ≤ p) → Formula q (p , total)
      decide (yes inside) = positive p q total inside
      decide (no outside) = negative p q total outside
