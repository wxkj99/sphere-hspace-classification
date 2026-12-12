{-# OPTIONS --safe #-}
module Hopf.SquareOneExactness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; injSuc; znots)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.ExpansionCoordinates using (singleton; boundary-singleton)
open import Hopf.RelationPeak using (Clear)
open import Hopf.RelationRows using (Ideal)
open import Hopf.RelationDefinitions using (total)
open import Hopf.SquareOneAdem using (ademD)
open import Hopf.SquareOneDerivative using (module Descent)

-- δ(Sq^n)=Sq^(n−1) has been checked against every homogeneous Adem
-- row. Consequently δ(a Sq¹)=δ(a) Sq¹+a proves the annihilator identity.
open Descent ademD public using (derivative; kernel)

private
  along-zero : ∀ {m n} (p : m ≡ n) (x : Op m) → subst Op p x ≡ zeroOp → x ≡ zeroOp
  along-zero {m} p x = J (λ n p → subst Op p x ≡ zeroOp → x ≡ zeroOp)
    (λ e → sym (substRefl {B = Op} x) ∙ e) p

exact-positive : ∀ n (x : Op (suc n)) → x *A Sq 1 ≡ zeroOp
  → Σ[ v ∈ L 0 (suc n) ] (Clear v × (boundary v ≡ x))
exact-positive n x gone = singleton 0 n (derivative x) ,
  (λ _ _ _ _ p → E.rec (znots p)) ,
  boundary-singleton 0 n (derivative x) ≤-refl (+-comm n 1) ∙ kernel n x gone

-- This is exactly the j=0 branch consumed by RelationRows.Colon k.
right-exact : ∀ k d (p : d + 1 ≡ total k) (x : Op d)
  → Ideal 0 (subst Op p (x *A Sq 1))
  → Σ[ v ∈ L 0 d ] (Clear v × (boundary v ≡ x))
right-exact k zero p x gone = E.rec (¬-<-zero (subst (1 ≤_) (sym (injSuc p)) (pow2-positive (suc k))))
right-exact k (suc n) p x gone = exact-positive n x (along-zero p (x *A Sq 1) gone)
