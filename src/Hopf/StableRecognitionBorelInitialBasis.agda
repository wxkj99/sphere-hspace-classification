{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialBasis where

-- The actual bounded-index initial Borel page has the required tensor
-- coordinates.  Only the fibre degree q <= Q is bounded; the base
-- degree p and all polynomial exponents remain arbitrary.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _·_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.Data.SumFin as Fin
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionIndices using (Mon; gdegree)
import Hopf.StableRecognitionBorelActualPool as Actual
import Hopf.StableRecognitionBorelDyadic as Dyadic
import Hopf.StableRecognitionBorelTensorCoordinates as Tensor
import Hopf.StableRecognitionBorelSupportDegree as Degree
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelCountdown as Pages

private
  product-iso : {A B C D : Type} → Iso A B → Iso C D → Iso (A × C) (B × D)
  Iso.fun (product-iso e f) (a , c) = Iso.fun e a , Iso.fun f c
  Iso.inv (product-iso e f) (b , d) = Iso.inv e b , Iso.inv f d
  Iso.sec (product-iso e f) (b , d) = cong₂ _,_ (Iso.sec e b) (Iso.sec f d)
  Iso.ret (product-iso e f) (a , c) = cong₂ _,_ (Iso.ret e a) (Iso.ret f c)

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  module A = Actual.At m positive Q
  module D = Dyadic.At m positive Q
  module C = Tensor.Family A.Index A.number A.enumeration A.offset

  index-iso : Iso D.Index A.Index
  index-iso = A.G.bounded-index-iso (suc Q)

  to-dyadic : (A.Index → Bool) → D.Choices
  to-dyadic c z = c (Iso.fun index-iso z)

  from-dyadic : D.Choices → (A.Index → Bool)
  from-dyadic c x = c (Iso.inv index-iso x)

  to-from : ∀ c → to-dyadic (from-dyadic c) ≡ c
  to-from c = funExt λ z → cong c (Iso.ret index-iso z)

  from-to : ∀ c → from-dyadic (to-dyadic c) ≡ c
  from-to c = funExt λ x → cong c (Iso.sec index-iso x)

  support-iso : Iso D.S.Index A.Index
  support-iso = compIso D.grid-index-iso index-iso

  supported-enumeration : D.S.Index ≃ Fin.Fin A.number
  supported-enumeration = compEquiv (isoToEquiv support-iso) A.enumeration

  private
    positive-weight : (x : D.M.Index) → 0 < gdegree (fst x)
    positive-weight x = <≤-trans positive ≤SumLeft

  module S = Degree.On D.M.Index D.M.number D.M.enumeration Q
    (λ x → gdegree (fst x)) positive-weight A.number supported-enumeration

  private
    support-weight : (z : D.S.Index)
      → S.index-weight (fst z) ≡ A.fiber-weight (Iso.fun support-iso z)
    support-weight z = sym (cong (λ (w : D.Index) → pow2 (fst (fst w)) · gdegree (snd (fst w)))
      (Iso.ret index-iso (D.grid→index z)))

    target-name : (i : Fin.Fin A.number)
      → Iso.fun support-iso (invEq supported-enumeration i) ≡ A.B.name i
    target-name i = sym (retEq A.enumeration (Iso.fun support-iso (invEq supported-enumeration i)))
      ∙ cong (invEq A.enumeration) (secEq supported-enumeration i)

  opaque
    degree-dyadic : (c : A.Index → Bool) → D.degree (to-dyadic c) ≡ C.choice-degree c
    degree-dyadic c = S.supported-sum (D.to-grid (to-dyadic c))
      ∙ cong Fin.totalSum (funExt λ i → cong₂ Tensor.choose
        (cong c (target-name i))
        (support-weight (invEq supported-enumeration i)
          ∙ cong A.fiber-weight (target-name i) ∙ sym (A.offset-weight (A.B.name i))))

  homogeneous-choice-iso : (q : ℕ) → Iso (C.HomogeneousChoices q) (D.Homogeneous q)
  Iso.fun (homogeneous-choice-iso q) (c , grade) = to-dyadic c , degree-dyadic c ∙ grade
  Iso.inv (homogeneous-choice-iso q) (c , grade) = from-dyadic c ,
    sym (degree-dyadic (from-dyadic c)) ∙ cong D.degree (to-from c) ∙ grade
  Iso.sec (homogeneous-choice-iso q) (c , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (to-from c)
  Iso.ret (homogeneous-choice-iso q) (c , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (from-to c)

  fiber-basis-iso : (q : ℕ) → q ≤ Q → Iso (C.HomogeneousChoices q) (Mon m q)
  fiber-basis-iso q range = compIso (homogeneous-choice-iso q) (invIso (D.monomial-dyadic-iso q range))

  initial-basis-iso : (p q : ℕ) → q ≤ Q
    → Iso (Graded.At.C.Basis 1 (Pages.labels 1 A.B.pool) p q) (A.BottomBasis p × Mon m q)
  initial-basis-iso p q range = compIso (C.homogeneous-iso p q)
    (product-iso (invIso (A.B.bottom-exponent-iso p)) (fiber-basis-iso q range))

  zero-base-coordinate : (p : ℕ) (bound : 0 ≤ Q) (v : A.BottomBasis p)
    → fst (Iso.fun (initial-basis-iso p 0 bound) v) ≡ v
  zero-base-coordinate p bound v = cong (Iso.inv (A.B.bottom-exponent-iso p))
    (C.zero-base-exponents p v) ∙ Iso.ret (A.B.bottom-exponent-iso p) v
