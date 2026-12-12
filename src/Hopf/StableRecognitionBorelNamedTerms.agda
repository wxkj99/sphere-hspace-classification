{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelNamedTerms where

-- The actual remaining Borel basis is quoted as an ordered product of
-- the original factor names. Both bidegrees and the full differential
-- term list agree with the previously checked concrete model.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.List.Base using (List; []; _∷_; map; _++_)
open import Cubical.Data.List.Properties using (map-∘)
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
open import Hopf.StableRecognitionBorelFinite using (Input; Output)
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGrading as Grade
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelNamedFactors as Names
import Hopf.StableRecognitionBorelTerms as Terms

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    module P = Pool.At m positive Q
    module N = Names.At m positive Q
  module T = Terms.On P.Index P.fiber-weight

  expression : (k : ℕ) (es : Count.Pool) → N.Names.Names k es
    → Input (Grade.marks (Count.labels (suc k) es)) → T.Term
  expression k [] names b = T.one
  expression k (e ∷ es) ((a , position) , names) (b , x) =
    T.factor (Grade.mark (Count.label (suc k) e)) a b T.⊗ expression k es names x

  expression-p : (k : ℕ) (es : Count.Pool) (names : N.Names.Names k es)
    (b : Input (Grade.marks (Count.labels (suc k) es)))
    → T.p (expression k es names b) ≡ Grade.At.p (suc k) (Count.labels (suc k) es) b
  expression-p k [] names b = refl
  expression-p k (e ∷ es) ((a , position) , names) (b , x) = cong₂ _+_
    (T.p-factor (suc k) (Grade.mark (Count.label (suc k) e)) a b
      ∙ cong (λ w → Grade.At.factor-p (suc k) w b) (N.weight-agreement k e (a , position)))
    (expression-p k es names x)

  expression-q : (k : ℕ) (es : Count.Pool) (names : N.Names.Names k es)
    (b : Input (Grade.marks (Count.labels (suc k) es)))
    → T.q (expression k es names b) ≡ Grade.At.q (suc k) (Count.labels (suc k) es) b
  expression-q k [] names b = refl
  expression-q k (e ∷ es) ((a , position) , names) (b , x) = cong₂ _+_
    (T.q-factor (suc k) (Grade.mark (Count.label (suc k) e)) a b
      ∙ cong (λ w → Grade.At.factor-q (suc k) w b) (N.weight-agreement k e (a , position)))
    (expression-q k es names x)

  private
    expression-row : (k e : ℕ) (es : Count.Pool) (entry : N.Names.Entry k e)
      (names : N.Names.Names k es) (b : Basis)
      (xs : List (Input (Grade.marks (Count.labels (suc k) es))))
      → map (expression k (e ∷ es) (entry , names)) (map (b ,_) xs)
        ≡ map (T.factor (Grade.mark (Count.label (suc k) e)) (fst entry) b T.⊗_)
          (map (expression k es names) xs)
    expression-row k e es entry names b xs =
      map-∘ (expression k (e ∷ es) (entry , names)) (b ,_) xs
        ∙ sym (map-∘ (T.factor (Grade.mark (Count.label (suc k) e)) (fst entry) b T.⊗_)
          (expression k es names) xs)

  derivative-expression : (k : ℕ) (es : Count.Pool) (names : N.Names.Names k es)
    (b : Input (Grade.marks (Count.labels (suc k) es)))
    → T.d (expression k es names b)
      ≡ map (expression k es names) (Grade.At.d-terms (suc k) (Count.labels (suc k) es) b)
  derivative-expression k [] names b = refl
  derivative-expression k (suc e ∷ es) ((a , position) , names) (b , x) =
    cong (λ ds → map (λ z → z T.⊗ expression k es names x) ds
      ++ map (T.factor false a b T.⊗_) (T.d (expression k es names x))) (T.d-keep a b)
      ∙ cong (map (T.factor false a b T.⊗_)) (derivative-expression k es names x)
      ∙ sym (expression-row k (suc e) es (a , position) names b
          (Grade.At.d-terms (suc k) (Count.labels (suc k) es) x))
  derivative-expression k (zero ∷ es) ((a , position) , names) (power j , x) =
    cong (λ ds → map (λ z → z T.⊗ expression k es names x) ds
      ++ map (T.y-power a j T.⊗_) (T.d (expression k es names x))) (T.d-power a j)
      ∙ cong (map (T.y-power a j T.⊗_)) (derivative-expression k es names x)
      ∙ sym (expression-row k zero es (a , position) names (power j)
          (Grade.At.d-terms (suc k) (Count.labels (suc k) es) x))
  derivative-expression k (zero ∷ es) ((a , position) , names) (mixed j , x) =
    cong (λ ds → map (λ z → z T.⊗ expression k es names x) ds
      ++ map (T.factor true a (mixed j) T.⊗_) (T.d (expression k es names x))) (T.d-mixed a j)
      ∙ cong (T.y-power a (suc j) T.⊗ expression k es names x ∷_)
        (cong (map (T.factor true a (mixed j) T.⊗_)) (derivative-expression k es names x)
          ∙ sym (expression-row k zero es (a , position) names (mixed j)
            (Grade.At.d-terms (suc k) (Count.labels (suc k) es) x)))

  actual : (k : ℕ) → Input (Grade.marks (Count.labels (suc k) (Count.advance k P.B.pool))) → T.Term
  actual k = expression k (Count.advance k P.B.pool) (N.remaining k)

  remaining-expression : (k : ℕ) (es : Count.Pool) (names : N.Names.Names k es)
    (b : Output (Grade.marks (Count.labels (suc k) es)))
    → T.Same
      (expression k es names (Grade.At.insert-basis (suc k) (Count.labels (suc k) es) b))
      (expression (suc k) (Count.next es) (N.Names.next k es names) (Count.next-basis (suc k) es b))
  remaining-expression k [] names b = T.reflexive T.one
  remaining-expression k (zero ∷ es) (entry , names) b =
    T.transitive (T.unit-left
      (expression k es names (Grade.At.insert-basis (suc k) (Count.labels (suc k) es) b)))
      (remaining-expression k es names b)
  remaining-expression k (suc e ∷ es) ((a , position) , names) (b , x) =
    T.tensor (T.factor-flags false (Grade.mark (Count.label (suc (suc k)) e)) a b)
      (remaining-expression k es names x)

  actual-next-expression : (k : ℕ)
    (b : Output (Grade.marks (Count.labels (suc k) (Count.advance k P.B.pool))))
    → T.Same
      (actual k (Grade.At.insert-basis (suc k) (Count.labels (suc k) (Count.advance k P.B.pool)) b))
      (actual (suc k) (Count.next-basis (suc k) (Count.advance k P.B.pool) b))
  actual-next-expression k b = remaining-expression k (Count.advance k P.B.pool) (N.remaining k) b
