{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _+_; discreteℕ; isSetℕ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetQuotients as Q
open import LW.AdemRows using (doubleH)
open import Hopf.GeometricAdemExtension using (plus; zeroH)
open import Hopf.StableRecognitionIndices
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionParity using (module Free)
open import Hopf.StableRecognitionTestSpace
open import Hopf.StableRecognitionDetection using (matrix; columns; MatrixSeparates; module Linear; column)

discreteAdm : (r : ℕ) → Discrete (Adm r)
discreteAdm r (w , a , p) (v , b , q) with discreteList discreteℕ w v
... | yes e = yes (Σ≡Prop (λ xs → isProp× (admissibleProp xs) (isSetℕ _ _)) e)
... | no ne = no (λ e → ne (cong fst e))

Distinct : (r : ℕ) → List (Adm r) → Type
Distinct r = Free.Normalize.NoDup (Adm r) (discreteAdm r)

-- The witness identifies one specific monomial whose coefficient differs
-- from zero. This is the remaining finite polynomial calculation.
CoefficientWitness : (m r : ℕ) → List (Adm r) → Type
CoefficientWitness m r xs = Σ[ p ∈ Profile m (m + r) ]
  (¬ (read-coefficient m (m + r) p (matrix m r Q.[ xs ])
    ≡ read-coefficient m (m + r) p (matrix m r Q.[ [] ])))

RowSeparation : (m r : ℕ) → Type
RowSeparation m r = (x : Adm r) (xs : List (Adm r))
  → Distinct r (x ∷ xs) → CoefficientWitness m r (x ∷ xs)

module Reduction (m r : ℕ) (witness : RowSeparation m r) where
  private
    module F = Free (Adm r)
    module N = F.Normalize (discreteAdm r)
    module L = Linear (Adm r) (Space m) (m + r) (column m r)

    on-list : (xs : List (Adm r))
      → matrix m r Q.[ xs ] ≡ matrix m r F.zeroF → Q.[ xs ] ≡ F.zeroF
    on-list xs p with N.normal xs | N.normal-nodup xs | N.normal-equal xs
    ... | [] | nd | e = sym e
    ... | x ∷ ys | nd | e = Empty.rec (w .snd
      (cong (read-coefficient m (m + r) (w .fst)) (cong (matrix m r) e ∙ p)))
      where
      w : CoefficientWitness m r (x ∷ ys)
      w = witness x ys nd

    kernel : (v : F₂ (Adm r)) → matrix m r v ≡ matrix m r F.zeroF → v ≡ F.zeroF
    kernel = Q.elimProp (λ v → isPropΠ (λ _ → Q.squash/ v F.zeroF)) on-list

  separates : MatrixSeparates m r
  separates v w p = F.sum-zero v w (kernel (v F.⊕F w)
    (cong (Iso.fun (chart m (m + r)))
      (L.fold-add v w ∙ cong (λ a → plus (m + r) a (columns m r w)) classes
        ∙ doubleH (m + r) (columns m r w))))
    where
    classes : columns m r v ≡ columns m r w
    classes = isoFunInjective (chart m (m + r)) _ _ p
