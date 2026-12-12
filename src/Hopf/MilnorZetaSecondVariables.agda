{-# OPTIONS --safe #-}
module Hopf.MilnorZetaSecondVariables where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-refl; zero-≤; suc-≤-suc; ≤-antisym; ≤Dec; ≤ᵇ→≤; <ᵇ→<; ¬≤ᵇ→>ᵇ)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (weakenRespToℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.CommRing
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialSecondTail as Tail
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorZetaProfileSecondGenerators as Generators
import Hopf.MilnorZetaSecondOperator as Operator

private
  not-below : (m n : ℕ) → ¬ (m ≤ n) → n < m
  not-below m n apart = <ᵇ→< (¬≤ᵇ→>ᵇ m n (λ low → apart (≤ᵇ→≤ low)))

module At (N k : ℕ) where
  module P = Polynomial.At N
  module S = Scaling.At N
  module R = CommRingStr (snd P.ring)

  Witness : Fin N → Type
  Witness i = Σ[ q ∈ P.P ]
    ((Variables.At.profile N k q
        ≡ Operator.At.second N (suc k) (Variables.At.var N i))
      × (Σ[ t ∈ P.P ] (S.step (suc k) t ≡ q)))

  zero-witness : (i : Fin N)
    → Operator.At.second N (suc k) (Variables.At.var N i) ≡ R.0r
    → Witness i
  zero-witness i vanishes = R.0r ,
    (IsCommRingHom.pres0 (snd (Variables.At.profileHom N k)) ∙ sym vanishes) ,
    R.0r , refl

opaque
  witness : (N k : ℕ) (i : Fin N) → At.Witness N k i
  witness (suc N) k fz = At.zero-witness (suc N) k fz
    (Generators.At.on-low (suc N) (suc k) fz zero-≤)
  witness (suc N) k (fs i) = choose (≤Dec (toℕ i) k)
    where
    module A = At (suc N) k
    module V = Variables.At (suc N)

    critical : toℕ i ≡ suc k → A.Witness (fs i)
    critical same = V.var (weakenFin i) ,
      sym (Generators.Nonempty.second-next N k i (cong suc same)) ,
      V.var (weakenFin i) , Tail.At.on-variable (suc N) (suc k) (weakenFin i)
        (subst (suc k ≤_) (sym (weakenRespToℕ i ∙ same)) ≤-refl)

    above : ¬ (toℕ i ≤ k) → Dec (toℕ i ≤ suc k) → A.Witness (fs i)
    above high (yes near) = critical (≤-antisym near (not-below (toℕ i) k high))
    above high (no far) = A.zero-witness (fs i)
      (Generators.At.on-high (suc N) (suc k) (fs i)
        (suc-≤-suc (not-below (toℕ i) (suc k) far)))

    choose : Dec (toℕ i ≤ k) → A.Witness (fs i)
    choose (yes low) = A.zero-witness (fs i)
      (Generators.At.on-low (suc N) (suc k) (fs i) (suc-≤-suc low))
    choose (no high) = above high (≤Dec (toℕ i) (suc k))
