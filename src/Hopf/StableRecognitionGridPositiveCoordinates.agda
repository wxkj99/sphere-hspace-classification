{-# OPTIONS --safe #-}
module Hopf.StableRecognitionGridPositiveCoordinates where

-- Positive grid neighbors retain their literal decision-selected
-- coordinates.  Naturality follows from the same witness path in the
-- proposition n <= m; no module-universe path is erased.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionBorelGridDecisions as Decisions

module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid R
    module D = Decisions.Over R

  incoming-shape : (s : ℕ) (E : G.Grid) (p q : ℕ) (w : suc (suc s) ≤ p)
    → G.incoming s E p q ≡ E (fst w) (q + suc s)
  incoming-shape s E p q w with ≤Dec (suc (suc s)) p
  ... | yes v = cong (λ v → E (fst v) (q + suc s)) (isProp≤ v w)
  ... | no bad = Empty.rec (bad w)

  outgoing-shape : (s : ℕ) (E : G.Grid) (p q : ℕ) (w : suc s ≤ q)
    → G.outgoing s E p q ≡ E (p + suc (suc s)) (fst w)
  outgoing-shape s E p q w with ≤Dec (suc s) q
  ... | yes v = cong (λ v → E (p + suc (suc s)) (fst v)) (isProp≤ v w)
  ... | no bad = Empty.rec (bad w)

  incoming : (s : ℕ) (E : G.Grid) (p q : ℕ) (w : suc (suc s) ≤ p)
    → LinearIso (G.incoming s E p q) (E (fst w) (q + suc s))
  incoming s E p q w = path-iso (incoming-shape s E p q w)

  outgoing : (s : ℕ) (E : G.Grid) (p q : ℕ) (w : suc s ≤ q)
    → LinearIso (G.outgoing s E p q) (E (p + suc (suc s)) (fst w))
  outgoing s E p q w = path-iso (outgoing-shape s E p q w)

  incoming-natural : (s : ℕ) (E F : G.Grid) (f : G.GridMap E F)
    (p q : ℕ) (w : suc (suc s) ≤ p) (x : fst (G.incoming s E p q))
    → fst (f (fst w) (q + suc s)) (fst (LinearIso.forward (incoming s E p q w)) x)
      ≡ fst (LinearIso.forward (incoming s F p q w)) (fst (G.incoming-map s f p q) x)
  incoming-natural s E F f p q w x with ≤Dec (suc (suc s)) p
  ... | yes v = N.forward-natural (isProp≤ v w) x
    where
    module N = Reindex (λ v → E (fst v) (q + suc s)) (λ v → F (fst v) (q + suc s))
      (λ v → f (fst v) (q + suc s))
  ... | no bad = Empty.rec (bad w)

  outgoing-natural : (s : ℕ) (E F : G.Grid) (f : G.GridMap E F)
    (p q : ℕ) (w : suc s ≤ q) (x : fst (G.outgoing s E p q))
    → fst (f (p + suc (suc s)) (fst w)) (fst (LinearIso.forward (outgoing s E p q w)) x)
      ≡ fst (LinearIso.forward (outgoing s F p q w)) (fst (G.outgoing-map s f p q) x)
  outgoing-natural s E F f p q w x with ≤Dec (suc s) q
  ... | yes v = N.forward-natural (isProp≤ v w) x
    where
    module N = Reindex (λ v → E (p + suc (suc s)) (fst v)) (λ v → F (p + suc (suc s)) (fst v))
      (λ v → f (p + suc (suc s)) (fst v))
  ... | no bad = Empty.rec (bad w)

  incoming-to-positive : (s : ℕ) (E : G.Grid) (p q : ℕ) (N : LeftModule R ℓ)
    (positive : (a : ℕ) → a + suc (suc s) ≡ p → LeftModuleHom (E a (q + suc s)) N)
    (negative : LeftModuleHom G.Zero N) (w : suc (suc s) ≤ p)
    (x : fst (G.incoming s E p q))
    → fst (positive (fst w) (snd w)) (fst (LinearIso.forward (incoming s E p q w)) x)
      ≡ fst (D.incoming-to s E p q N positive negative) x
  incoming-to-positive s E p q N positive negative w x with ≤Dec (suc (suc s)) p
  ... | yes v = Natural.forward-natural (isProp≤ v w) x
    ∙ cong (λ e → fst (LinearIso.forward e) (fst (positive (fst v) (snd v)) x)) (path-iso-refl N)
    where
    module Natural = Reindex (λ v → E (fst v) (q + suc s)) (λ _ → N)
      (λ v → positive (fst v) (snd v))
  ... | no bad = Empty.rec (bad w)

  outgoing-from-positive : (s : ℕ) (E : G.Grid) (p q : ℕ) (N : LeftModule R ℓ)
    (positive : (b : ℕ) → b + suc s ≡ q → LeftModuleHom N (E (p + suc (suc s)) b))
    (negative : LeftModuleHom N G.Zero) (w : suc s ≤ q) (x : fst N)
    → fst (LinearIso.forward (outgoing s E p q w))
        (fst (D.outgoing-from s E p q N positive negative) x)
      ≡ fst (positive (fst w) (snd w)) x
  outgoing-from-positive s E p q N positive negative w x with ≤Dec (suc s) q
  ... | yes v = sym (Natural.forward-natural (isProp≤ v w) x)
    ∙ cong (fst (positive (fst w) (snd w)))
      (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl N))
    where
    module Natural = Reindex (λ _ → N) (λ v → E (p + suc (suc s)) (fst v))
      (λ v → positive (fst v) (snd v))
  ... | no bad = Empty.rec (bad w)
