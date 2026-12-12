{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionGridOutgoingCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridPositiveCoordinates as Positive
import Hopf.StableRecognitionBorelGridDecisions as Decisions

module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid R
    module P = Positive.Over R
    module D = Decisions.Over R

  coordinate : (s : ℕ) (E : G.Grid) (p q p' q' : ℕ)
    → p' ≡ p + suc (suc s) → q' + suc s ≡ q
    → LinearIso (G.outgoing s E p q) (E p' q')
  coordinate s E p q p' q' column row = compose (P.outgoing s E p q (q' , row))
    (path-iso (cong (λ c → E c q') (sym column)))

  module Natural (s : ℕ) (E F : G.Grid) (f : G.GridMap E F) (p q p' q' : ℕ)
    (column : p' ≡ p + suc (suc s)) (row : q' + suc s ≡ q) where
    private
      left = coordinate s E p q p' q' column row
      right = coordinate s F p q p' q' column row
      module C = Reindex (λ c → E c q') (λ c → F c q') (λ c → f c q')

    forward : ∀ x → fst (f p' q') (fst (LinearIso.forward left) x)
      ≡ fst (LinearIso.forward right) (fst (G.outgoing-map s f p q) x)
    forward x = C.forward-natural (sym column) (fst (LinearIso.forward (P.outgoing s E p q (q' , row))) x)
      ∙ cong (fst (LinearIso.forward (path-iso (cong (λ c → F c q') (sym column)))))
        (P.outgoing-natural s E F f p q (q' , row) x)

    backward : ∀ x → fst (G.outgoing-map s f p q) (fst (LinearIso.backward left) x)
      ≡ fst (LinearIso.backward right) (fst (f p' q') x)
    backward x = sym (LinearIso.retract right
        (fst (G.outgoing-map s f p q) (fst (LinearIso.backward left) x)))
      ∙ cong (fst (LinearIso.backward right))
        (sym (forward (fst (LinearIso.backward left) x))
          ∙ cong (fst (f p' q')) (LinearIso.section left x))

  to-positive : (s : ℕ) (E : G.Grid) (p q : ℕ) (N : LeftModule R ℓ)
    (positive : (b : ℕ) → b + suc s ≡ q → LeftModuleHom (E (p + suc (suc s)) b) N)
    (negative : LeftModuleHom G.Zero N) (w : suc s ≤ q)
    (x : fst (G.outgoing s E p q))
    → fst (positive (fst w) (snd w)) (fst (LinearIso.forward (P.outgoing s E p q w)) x)
      ≡ fst (D.outgoing-to s E p q N positive negative) x
  to-positive s E p q N positive negative w x with ≤Dec (suc s) q
  ... | yes v = C.forward-natural (isProp≤ v w) x
    ∙ cong (λ e → fst (LinearIso.forward e) (fst (positive (fst v) (snd v)) x)) (path-iso-refl N)
    where
    module C = Reindex (λ v → E (p + suc (suc s)) (fst v)) (λ _ → N)
      (λ v → positive (fst v) (snd v))
  ... | no bad = Empty.rec (bad w)
