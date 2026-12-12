{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialConjugation where

-- Transport an actual initial comparison and its coefficient formula
-- through specified cell coordinates, within a finite collar.  This
-- pure grid algebra is checked before substituting large page modules.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonBounded as Bounded

module Choose {ℓ ℓ' : Level} (A : Type ℓ) (P : Type ℓ') (proposition : isProp P)
  (inside : P → A) (outside : A) where
  value : Dec P → A
  value (yes p) = inside p
  value (no _) = outside

  bounded : (decision : Dec P) (p : P) → value decision ≡ inside p
  bounded (yes q) p = cong inside (proposition q p)
  bounded (no impossible) p = Empty.rec (impossible p)

module Over {ℓ : Level} (R : Ring ℓ) where
  module G = Grid.FiniteGrid R
  module B = Bounded.Bounded R

  module At (D cap : ℕ) (bound : D ≤ cap)
    (C : G.Comparison) (T : G.Grid) (old : B.InitialCoordinates D C)
    (old-zero : isEquiv (fst (G.Comparison.map C 0 0)))
    (coordinate : (p q : ℕ) → p + q ≤ cap → LinearIso (T p q) (G.Comparison.target C p q)) where
    module C = G.Comparison C
    module Old = B.InitialCoordinates old

    inside : (p q : ℕ) → p + q ≤ cap → LeftModuleHom (C.source p q) (T p q)
    inside p q total = compLeftModuleHom (C.map p q) (LinearIso.backward (coordinate p q total))

    module Extension (p q : ℕ) = Choose (LeftModuleHom (C.source p q) (T p q))
      (p + q ≤ cap) isProp≤ (inside p q) zeroHom

    map : G.GridMap C.source T
    map p q = Extension.value p q (≤Dec (p + q) cap)

    map-bounded : (p q : ℕ) (total : p + q ≤ cap) (v : fst (C.source p q))
      → fst (map p q) v ≡ fst (LinearIso.backward (coordinate p q total)) (fst (C.map p q) v)
    map-bounded p q total v = cong (λ f → fst f v)
      (Extension.bounded p q (≤Dec (p + q) cap) total)

    ordinary-map : (p q : ℕ) (total : p + q ≤ cap) (v : fst (C.source p q))
      → fst (LinearIso.forward (coordinate p q total)) (fst (map p q) v) ≡ fst (C.map p q) v
    ordinary-map p q total v = cong (fst (LinearIso.forward (coordinate p q total)))
      (map-bounded p q total v) ∙ LinearIso.section (coordinate p q total) _

    comparison : G.Comparison
    G.Comparison.source comparison = C.source
    G.Comparison.target comparison = T
    G.Comparison.map comparison = map

    collar : ∀ {p q} → p + q ≤ D → p + q ≤ cap
    collar total = ≤-trans total bound

    bottom-collar : ∀ {p q} → p + q ≤ D → p + 0 ≤ cap
    bottom-collar {p} total = subst (_≤ cap) (sym (+-zero p)) (≤-trans (≤-+-transʳ total) bound)

    target-coordinates : (p q : ℕ) (total : p + q ≤ D) (height : q < D)
      → fst (T p q) ≃ (Fin (Old.rank q height) → fst (T p 0))
    target-coordinates p q total height = compEquiv (fst (linear-equivalence (coordinate p q (collar total))))
      (compEquiv (Old.target-coordinates p q total height)
        (equivΠCod (λ i → fst (linear-equivalence (inverse (coordinate p 0 (bottom-collar total)))))))

    initial-coordinates : B.InitialCoordinates D comparison
    B.InitialCoordinates.rank initial-coordinates = Old.rank
    B.InitialCoordinates.source-coordinates initial-coordinates = Old.source-coordinates
    B.InitialCoordinates.target-coordinates initial-coordinates = target-coordinates
    B.InitialCoordinates.comparison-formula initial-coordinates p q total height v =
      funExt (λ i → map-bounded p 0 (bottom-collar total) (fst (Old.source-coordinates p q total height) v i))
      ∙ cong (λ (f : Fin (Old.rank q height) → fst (C.target p 0)) (i : Fin (Old.rank q height))
          → fst (LinearIso.backward (coordinate p 0 (bottom-collar total))) (f i))
        (Old.comparison-formula p q total height v)
      ∙ cong (λ (w : fst (C.target p q)) (i : Fin (Old.rank q height))
          → fst (LinearIso.backward (coordinate p 0 (bottom-collar total)))
        (fst (Old.target-coordinates p q total height) w i))
        (sym (ordinary-map p q (collar total) v))

    zero-equivalence : isEquiv (fst (map 0 0))
    zero-equivalence = subst isEquiv (sym (funExt (map-bounded 0 0 zero-≤)))
      (snd (compEquiv (fst (C.map 0 0) , old-zero)
        (fst (linear-equivalence (inverse (coordinate 0 0 zero-≤))))))
