{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiniteFiberCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ; discreteℕ)
open import Cubical.Data.Nat.Order using (_<_; _≤_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.SumFin.Properties using (SumFin2≃Bool)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΠ; isFinOrdΣ)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
import Cubical.Data.FinData.Base as FD
open import Cubical.Algebra.AbGroup using (AbGroupHom; AbGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; compGroupEquiv; invGroupEquiv)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognition using (K; χ; classOf; F₂)
open import Hopf.StableRecognitionBorelLinear using (single; _⊕_)
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
open import Hopf.StableRecognitionParity using (module Free)
import Hopf.StableRecognitionFiniteGenerators as Generators
import Hopf.StableRecognitionFiniteMonomials as FiniteMonomials
import Hopf.StableRecognitionBorelDyadic as Dyadic
import Hopf.StableRecognitionFreeFiniteCoordinates as FreeCoordinates
import Hopf.StableRecognitionFiniteCoefficientCoordinates as CohomologyCoordinates

module Evaluation (m q : ℕ) where
  private
    plus = E._+ₕ_ {n = q} {G = ℤ/2} {A = K m}

    append : (xs ys : List (Mon m q))
      → χ m q Q.[ xs ++ ys ] ≡ plus (χ m q Q.[ xs ]) (χ m q Q.[ ys ])
    append [] ys = sym (E.lUnitₕ q {G = ℤ/2} (χ m q Q.[ ys ]))
    append (x ∷ xs) ys = cong (plus (classOf x)) (append xs ys)
      ∙ E.assocₕ q {G = ℤ/2} (classOf x) (χ m q Q.[ xs ]) (χ m q Q.[ ys ])

  add : (x y : F₂ (Mon m q)) → χ m q (x ⊕ y) ≡ plus (χ m q x) (χ m q y)
  add = Q.elimProp2 (λ _ _ → ST.squash₂ _ _) λ xs ys →
    cong (χ m q) (Free.add-on (Mon m q) xs ys) ∙ append xs ys

  hom : AbGroupHom (freeGroup (Mon m q)) (E.coHomGr q ℤ/2 (K m))
  fst hom = χ m q
  snd hom = makeIsGroupHom add

  on-single : (x : Mon m q) → χ m q (single x) ≡ classOf x
  on-single x = E.rUnitₕ q {G = ℤ/2} (classOf x)

  equivalence : isEquiv (χ m q)
    → AbGroupEquiv (freeGroup (Mon m q)) (E.coHomGr q ℤ/2 (K m))
  fst (equivalence h) = χ m q , h
  snd (equivalence h) = snd hom

module Finite (m : ℕ) (positive : 0 < m) (Q : ℕ) = FiniteMonomials.Finite m positive Q

module At (m : ℕ) (positive : 0 < m) (Q q : ℕ) (bound : q ≤ Q)
  (recognized : isEquiv (χ m q)) where
  module F = Finite m positive Q
  module Eval = Evaluation m q

  number : ℕ
  number = fst (F.finite-monomials q bound)

  module Coordinates = FreeCoordinates.On (Mon m q) number
    (snd (F.finite-monomials q bound))

  coefficient-equivalence : AbGroupEquiv (E.coHomGr q ℤ/2 (K m))
    (ΠAbGroup (λ (_ : FD.Fin number) → ℤ/2))
  coefficient-equivalence = compGroupEquiv (invGroupEquiv (Eval.equivalence recognized))
    Coordinates.groupEquiv

  coefficient-on-evaluation : (x : F₂ (Mon m q))
    → fst (fst coefficient-equivalence) (χ m q x)
      ≡ fst (fst Coordinates.groupEquiv) x
  coefficient-on-evaluation x = cong (fst (fst Coordinates.groupEquiv))
    (retEq (χ m q , recognized) x)

  module Over (A : Type) (p : ℕ) = CohomologyCoordinates.At A p
    (E.coHomGr q ℤ/2 (K m)) number (λ _ → ℤ/2) coefficient-equivalence

  module Natural (A B : Type) (f : B → A) (p : ℕ) = CohomologyCoordinates.Natural
    A B f p (E.coHomGr q ℤ/2 (K m)) number (λ _ → ℤ/2) coefficient-equivalence
