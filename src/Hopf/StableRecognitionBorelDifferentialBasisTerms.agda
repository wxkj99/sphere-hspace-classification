{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelDifferentialBasisTerms where

-- The actual graded differential on a basis element is the ordered
-- d-terms list with its actual outgoing bidegrees attached.  This is
-- an equality in the original free F₂ quotient, before applying Φ.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Algebra.Module using (LeftModuleHom)
open import Bott.Algebra.LinearMapOperations using (zeroHom)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelFinite using (Input; differential)
open import Hopf.StableRecognitionBorelGrading using (Labels; marks)
open import Hopf.StableRecognitionBorelSubbasis using (All)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionBorelGrading as Grading
import Hopf.StableRecognitionBorelGradedWindow as Window
import Hopf.StableRecognitionBorelGradedHomology as Homology
import Hopf.StableRecognitionBorelBasisEquivalence as Reindex
import Hopf.StableRecognitionBorelGrid as Grid
import Hopf.StableRecognitionGridPositiveCoordinates as Positive
import Hopf.StableRecognitionIntegralModules as Integral

module At (k : ℕ) (ls : Labels) (p q : ℕ) where
  private
    module W = Window.At (suc k) ls p q
    module G = Grading.At (suc k)
    module M = Grid.At k ls
    module C = M.Coordinate p q
    module Pos = Positive.Over Integral.ℤRing

  outgoing : (b : W.C.Basis) (y : Input (marks ls))
    → G.Up ls (fst b) y → W.Outgoing y
  outgoing b y up =
    (fst up ∙ cong (_+ suc (suc k)) (fst (snd b))) ,
    (sym (snd up) ∙ snd (snd b))

  annotate : (b : W.C.Basis) (xs : List (Input (marks ls)))
    → All (G.Up ls (fst b)) xs → List W.R.Basis
  annotate b [] up = []
  annotate b (y ∷ ys) up =
    (y , outgoing b y (fst up)) ∷ annotate b ys (snd up)

  underlying : (b : W.C.Basis) (xs : List (Input (marks ls)))
    (up : All (G.Up ls (fst b)) xs)
    → map fst (annotate b xs up) ≡ xs
  underlying b [] up = refl
  underlying b (y ∷ ys) up = cong (y ∷_) (underlying b ys (snd up))

  private
    project-list : (b : W.C.Basis) (xs : List (Input (marks ls)))
      (up : All (G.Up ls (fst b)) xs)
      → run W.R.project Q.[ xs ] ≡ Q.[ annotate b xs up ]
    project-list b [] up = zero-law W.R.project
    project-list b (y ∷ ys) up =
      add-law W.R.project (single y) Q.[ ys ]
      ∙ cong₂ _⊕_ (W.R.project-single y (outgoing b y (fst up)))
        (project-list b ys (snd up))

  terms : W.C.Basis → List W.R.Basis
  terms b = annotate b (G.d-terms ls (fst b)) (G.d-grade ls (fst b))

  terms-underlying : (b : W.C.Basis)
    → map fst (terms b) ≡ G.d-terms ls (fst b)
  terms-underlying b = underlying b (G.d-terms ls (fst b)) (G.d-grade ls (fst b))

  value : (b : W.C.Basis) → run W.d-out (single b) ≡ Q.[ terms b ]
  value b = cong (run W.R.project)
    (cong (run (differential (marks ls))) (W.C.include-single b)
      ∙ G.d-value ls (fst b))
    ∙ project-list b (G.d-terms ls (fst b)) (G.d-grade ls (fst b))

  target-row : W.R.Basis → ℕ
  target-row z = G.q ls (fst z)

  row-position : (z : W.R.Basis) → target-row z + suc k ≡ q
  row-position z = snd (snd z)

  positive : (z : W.R.Basis) → suc k ≤ q
  positive z = target-row z , row-position z

  target : (z : W.R.Basis) → M.Cell.C.Basis (p + suc (suc k)) (target-row z)
  target z = Iso.inv (C.out-basis-iso (target-row z) (row-position z)) z

  private
    from-positive : (b : ℕ) → b + suc k ≡ q
      → LeftModuleHom {R = Integral.ℤRing}
        (Homology.freeModule W.R.Basis) (M.page (p + suc (suc k)) b)
    from-positive b position = Homology.module-map
      (Reindex.On.backward (C.out-basis-iso b position))

    from-negative : LeftModuleHom {R = Integral.ℤRing}
      (Homology.freeModule W.R.Basis) Grid.Grid.Zero
    from-negative = zeroHom {R = Integral.ℤRing}

  outgoing-coordinate : (z : W.R.Basis)
    → fst C.out-backward (single z)
      ≡ fst (LinearIso.backward (Pos.outgoing k M.page p q (positive z)))
          (single (target z))
  outgoing-coordinate z = sym (LinearIso.retract coordinate (fst C.out-backward (single z)))
    ∙ cong (fst (LinearIso.backward coordinate))
      (Pos.outgoing-from-positive k M.page p q (Homology.freeModule W.R.Basis)
        from-positive from-negative (positive z) (single z)
        ∙ Reindex.On.backward-basis (C.out-basis-iso (target-row z) (row-position z)) z)
    where
    coordinate = Pos.outgoing k M.page p q (positive z)
