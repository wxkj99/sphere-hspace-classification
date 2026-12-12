{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteCommutativeProductRectangle where

-- The actual nested finite monoid product agrees with the product
-- in ANY explicit enumeration of the rectangle.  The proof retains
-- the chosen inverse enumerations rather than assuming an order match.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv; ΣUnit)
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv; Σ⊎≃)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Hopf.StableRecognitionFiniteCommutativeProducts as Products
import Hopf.StableRecognitionFiniteCommutativeProductRestriction as Restriction

module Over (Y : Type) (unit : Y) (_*_ : Y → Y → Y)
  (assoc : (a b c : Y) → (a * b) * c ≡ a * (b * c))
  (comm : (a b : Y) → a * b ≡ b * a)
  (left-unit : (a : Y) → unit * a ≡ a)
  (right-unit : (a : Y) → a * unit ≡ a) where
  private
    module P = Products.Over Y unit _*_ assoc comm left-unit right-unit
    module R = Restriction.Over Y unit _*_ assoc comm left-unit right-unit
  open P public using (product)

  product-sigma : (n : ℕ) (sizes : Fin.Fin n → ℕ)
    (values : (i : Fin.Fin n) → Fin.Fin (sizes i) → Y)
    → product (Fin.totalSum sizes)
        (λ j → let z = invEq (Fin.SumFinΣ≃ n sizes) j in values (fst z) (snd z))
      ≡ product n (λ i → product (sizes i) (values i))
  product-sigma zero sizes values = refl
  product-sigma (suc n) sizes values =
    cong (product (Fin.totalSum sizes))
      (funExt (λ j → on-sum (invEq (Fin.SumFin⊎≃ head-size tail-size) j)))
    ∙ R.product-sum head-size tail-size (values (inl tt)) tail-values
    ∙ cong (product head-size (values (inl tt)) *_)
        (product-sigma n (λ i → sizes (inr i)) (λ i → values (inr i)))
    where
    head-size = sizes (inl tt)
    tail-size = Fin.totalSum (λ i → sizes (inr i))
    tail-values : Fin.Fin tail-size → Y
    tail-values j = let z = invEq (Fin.SumFinΣ≃ n (λ i → sizes (inr i))) j
      in values (inr (fst z)) (snd z)

    split : Σ (Fin.Fin (suc n)) (λ i → Fin.Fin (sizes i))
      ≃ (Fin.Fin head-size ⊎ Fin.Fin tail-size)
    split = compEquiv Σ⊎≃ (⊎-equiv (ΣUnit (λ tt → Fin.Fin head-size))
      (Fin.SumFinΣ≃ n (λ i → sizes (inr i))))

    on-sum : (z : Fin.Fin head-size ⊎ Fin.Fin tail-size)
      → values (fst (invEq split z)) (snd (invEq split z))
        ≡ R.choose (values (inl tt)) tail-values z
    on-sum (inl j) = refl
    on-sum (inr j) = refl

  module On (X Z : Type) (N M L : ℕ)
    (left : X ≃ Fin.Fin N) (right : Z ≃ Fin.Fin M)
    (rectangle : X × Z ≃ Fin.Fin L) where
    private
      size = Fin.totalSum {k = N} (λ _ → M)
      pair-iso : Iso (X × Z) (Fin.Fin N × Fin.Fin M)
      Iso.fun pair-iso (x , z) = fst left x , fst right z
      Iso.inv pair-iso (i , j) = invEq left i , invEq right j
      Iso.sec pair-iso (i , j) = cong₂ _,_ (secEq left i) (secEq right j)
      Iso.ret pair-iso (x , z) = cong₂ _,_ (retEq left x) (retEq right z)

      combined : X × Z ≃ Fin.Fin size
      combined = compEquiv (isoToEquiv pair-iso)
        (Fin.SumFinΣ≃ N (λ _ → M))

    rectangle-product : (value : X × Z → Y)
      → product N (λ i → product M (λ j → value (invEq left i , invEq right j)))
        ≡ product L (λ k → value (invEq rectangle k))
    rectangle-product value =
      sym (product-sigma N (λ _ → M) (λ i j → value (invEq left i , invEq right j)))
      ∙ P.Reindex.equal (X × Z) size L combined rectangle value
