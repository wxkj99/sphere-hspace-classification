{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelOrdinaryCellTransport where

-- An indexed ordinary coordinate map commutes with the actual
-- two-degree transport of a cell.  The complete finite-range proof
-- varies along the same path; only its propositionhood is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion

module On (B F : Type) (A : ℕ → ℕ → Type) (cap : ℕ)
  (ordinary : (p q : ℕ) → p + q ≤ cap → A p q
    → Cohomology.coHom p (Cohomology.coHomGr q ℤ/2 F) B) where
  private module I = Insertion.On B F

  natural : {p q p' q' : ℕ} (horizontal : p ≡ p') (vertical : q ≡ q')
    (bound : p + q ≤ cap) (bound' : p' + q' ≤ cap) (z : A p q)
    → ordinary p' q' bound' (subst2 A horizontal vertical z)
      ≡ I.cast horizontal vertical (ordinary p q bound z)
  natural {p} {q} horizontal vertical bound bound' z = sym (fromPathP λ i →
    ordinary (horizontal i) (vertical i) (range i) (subst2-filler A horizontal vertical z i))
    where
    range : PathP (λ i → horizontal i + vertical i ≤ cap) bound bound'
    range = isProp→PathP (λ _ → isProp≤) bound bound'

  pure : {p q p' q' : ℕ} (horizontal : p ≡ p') (vertical : q ≡ q')
    (bound : p + q ≤ cap) (bound' : p' + q' ≤ cap) (z : A p q)
    (c : Cohomology.coHom q ℤ/2 F) (u : Cohomology.coHom p ℤ/2 B)
    → ordinary p q bound z ≡ I.insert p q c u
    → ordinary p' q' bound' (subst2 A horizontal vertical z)
      ≡ I.insert p' q' (subst (λ n → Cohomology.coHom n ℤ/2 F) vertical c)
        (subst (λ n → Cohomology.coHom n ℤ/2 B) horizontal u)
  pure horizontal vertical bound bound' z c u given = natural horizontal vertical bound bound' z
    ∙ cong (I.cast horizontal vertical) given ∙ I.cast-insert horizontal vertical c u
