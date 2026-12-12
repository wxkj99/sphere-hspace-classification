{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelFiberPoolProduct where

-- The actual pool enumeration and the original rectangular binary
-- expression have equal COHOMOLOGY PRODUCTS.  The proof first expands
-- the original bit recursion, then uses finite product Fubini and
-- extension by the genuine unit outside the supported dyadic subset.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Vec.Base using (lookup)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Cubical.Data.FinData as Digit
open import Cubical.Relation.Nullary using (decRec)
open import Hopf.StableRecognition using (K; generator; classOf)
open import Hopf.StableRecognitionIndices using (Mon; gdegree)
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelInitialBasis as Basis
import Hopf.StableRecognitionBorelDyadic as Dyadic
import Hopf.StableRecognitionBorelBitProduct as Bits
import Hopf.StableRecognitionBorelSupportEntryValues as Entries
import Hopf.StableRecognitionFiniteCommutativeProducts as Products
import Hopf.StableRecognitionFiniteCommutativeProductRestriction as Restriction
import Hopf.StableRecognitionFiniteCommutativeProductRectangle as Rectangle

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    module A = Pool.At m positive Q
    module C = Basis.At m positive Q
    module D = Dyadic.At m positive Q
    module T = Total.On (K m)
    module V = Bits.At (K m)
    module P = Powers.Powers (K m)
    module F = Products.Over T.Total T.one T._⊗_ (λ a b c → sym (T.mul-assoc a b c))
      T.mul-comm T.unit-mul T.mul-unit
    module Rect = Rectangle.Over.On T.Total T.one T._⊗_ (λ a b c → sym (T.mul-assoc a b c))
      T.mul-comm T.unit-mul T.mul-unit D.M.Index (Digit.Fin (suc Q))
      D.M.number (suc Q) (D.M.number · suc Q)
      D.M.enumeration Fin.FinData≃SumFin C.S.rectangle
    module R = Restriction.Over.On T.Total T.one T._⊗_ (λ a b c → sym (T.mul-assoc a b c))
      T.mul-comm T.unit-mul T.mul-unit C.S.Rectangle (D.M.number · suc Q) C.S.rectangle
      (λ z → C.S.index-weight z ≤ Q) (λ _ → isProp≤)
      (λ z → ≤Dec (C.S.index-weight z) Q) A.number C.supported-enumeration
    module Entry = Entries.On D.M.Index D.M.number D.M.enumeration Q
      (λ x → gdegree (fst x)) (λ x → <≤-trans positive ≤SumLeft)

    dyadic-value : D.Index → T.Total
    dyadic-value z = T.embed (P.dyadic (fst (fst z)) (gdegree (snd (fst z)))
      (generator (snd (fst z))))

  x-value : A.Index → T.Total
  x-value a = dyadic-value (A.dyadic-index a)

  choose = V.choose
  product = F.product

  pool-product : (A.Index → Bool) → T.Total
  pool-product c = product A.number (λ i → choose (c (A.B.name i)) (x-value (A.B.name i)))

  private
    grid-value : C.S.Rectangle → T.Total
    grid-value (x , j) = T.embed (P.dyadic (Digit.toℕ j) (gdegree (fst x)) (generator (fst x)))

    rectangle-value : D.S.B.Bits → C.S.Rectangle → T.Total
    rectangle-value bs (x , j) = choose (lookup j (bs x)) (grid-value (x , j))

    outer : (k : ℕ) (name : Fin.Fin k → D.M.Index) (bs : D.S.B.Bits)
      → D.F.finite-product k name bs
        ≡ product k (λ i → product (suc Q) (λ j →
          rectangle-value bs (name i , Fin.SumFin→FinData j)))
    outer zero name bs = refl
    outer (suc k) name bs = cong₂ T._⊗_
      (V.value (bs (name (inl tt))) (generator (fst (name (inl tt)))))
      (outer k (λ i → name (inr i)) bs)

    bit-rectangle : (bs : D.S.B.Bits)
      → D.F.squarefree-value bs
        ≡ product (D.M.number · suc Q) (λ i → rectangle-value bs (invEq C.S.rectangle i))
    bit-rectangle bs = outer D.M.number (invEq D.M.enumeration) bs
      ∙ Rect.rectangle-product (rectangle-value bs)

    supported-value : D.S.Choices → D.S.Index → T.Total
    supported-value c z = choose (c z) (grid-value (fst z))

    extended : (c : D.S.Choices) (z : C.S.Rectangle)
      → rectangle-value (D.S.inflate c) z ≡ R.extend (supported-value c) z
    extended c (x , j) = cong (λ bit → choose bit (grid-value (x , j)))
        (D.S.inflate-lookup c x j) ∙ entry
      where
      entry : choose (D.S.extend-entry c x j) (grid-value (x , j))
        ≡ R.extend (supported-value c) (x , j)
      entry = decRec
        (λ small → cong (λ bit → choose bit (grid-value (x , j)))
            (Entry.present c x j small)
          ∙ sym (R.extend-present (supported-value c) (x , j) small))
        (λ outside → cong (λ bit → choose bit (grid-value (x , j)))
            (Entry.absent c x j outside)
          ∙ sym (R.extend-absent (supported-value c) (x , j) outside))
        (≤Dec (C.S.index-weight (x , j)) Q)

    supported-product : (c : D.S.Choices)
      → D.F.squarefree-value (D.S.inflate c)
        ≡ product A.number (λ i → supported-value c (invEq C.supported-enumeration i))
    supported-product c = bit-rectangle (D.S.inflate c)
      ∙ cong (product (D.M.number · suc Q))
        (funExt λ i → extended c (invEq C.S.rectangle i))
      ∙ R.restriction (supported-value c)

    x-supported : (z : D.S.Index)
      → x-value (Iso.fun C.support-iso z) ≡ grid-value (fst z)
    x-supported z = cong dyadic-value (Iso.ret C.index-iso (D.grid→index z))

    target-name : (i : Fin.Fin A.number)
      → Iso.fun C.support-iso (invEq C.supported-enumeration i) ≡ A.B.name i
    target-name i = sym (retEq A.enumeration
        (Iso.fun C.support-iso (invEq C.supported-enumeration i)))
      ∙ cong (invEq A.enumeration) (secEq C.supported-enumeration i)

  opaque
    inflate-product : (c : A.Index → Bool)
      → D.F.squarefree-value (D.S.inflate (D.to-grid (C.to-dyadic c))) ≡ pool-product c
    inflate-product c = supported-product (D.to-grid (C.to-dyadic c))
      ∙ cong (product A.number) (funExt λ i → let z = invEq C.supported-enumeration i in
        cong (choose (c (Iso.fun C.support-iso z))) (sym (x-supported z))
        ∙ cong (λ a → choose (c a) (x-value a)) (target-name i))

    class-product : (q : ℕ) (bound : q ≤ Q) (c : C.C.HomogeneousChoices q)
      → T.embed (classOf (Iso.fun (C.fiber-basis-iso q bound) c)) ≡ pool-product (fst c)
    class-product q bound c = D.actual-product (Iso.fun (C.homogeneous-choice-iso q) c)
      ∙ inflate-product (fst c)
