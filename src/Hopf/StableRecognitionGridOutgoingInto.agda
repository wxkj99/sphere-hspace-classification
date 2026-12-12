{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionGridOutgoingInto where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridPositiveCoordinates as Positive

module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid R
    module P = Positive.Over R

  into : (s : ℕ) (E : G.Grid) (p q p' q' : ℕ)
    → p' ≡ p + suc (suc s) → q' + suc s ≡ q
    → LeftModuleHom (E p' q') (G.outgoing s E p q)
  into s E p q p' q' column row =
    compLeftModuleHom
      (LinearIso.forward (path-iso (cong (λ c → E c q') column)))
      (LinearIso.backward (P.outgoing s E p q (q' , row)))

  natural : (s : ℕ) (E F : G.Grid) (f : G.GridMap E F) (p q p' q' : ℕ)
    (column : p' ≡ p + suc (suc s)) (row : q' + suc s ≡ q) (x : fst (E p' q'))
    → fst (G.outgoing-map s f p q) (fst (into s E p q p' q' column row) x)
      ≡ fst (into s F p q p' q' column row) (fst (f p' q') x)
  natural s E F f p q p' q' column row x =
    sym (LinearIso.retract target _)
    ∙ cong (fst (LinearIso.backward target))
      (sym (P.outgoing-natural s E F f p q (q' , row) _)
        ∙ cong (fst (f (p + suc (suc s)) q')) (LinearIso.section source _)
        ∙ N.forward-natural column x)
    where
    source = P.outgoing s E p q (q' , row)
    target = P.outgoing s F p q (q' , row)
    module N = Reindex (λ c → E c q') (λ c → F c q') (λ c → f c q')

  same-column : (s : ℕ) (E : G.Grid) (p q b : ℕ) (row : b + suc s ≡ q)
    (x : fst (E (p + suc (suc s)) b))
    → fst (into s E p q (p + suc (suc s)) b refl row) x
      ≡ fst (LinearIso.backward (P.outgoing s E p q (b , row))) x
  same-column s E p q b row x = cong (fst (LinearIso.backward (P.outgoing s E p q (b , row))))
    (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (E (p + suc (suc s)) b)))
