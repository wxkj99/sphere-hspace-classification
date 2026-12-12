{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.WhiteheadSquareHopfOne where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
import Cubical.Homotopy.HopfInvariant.Base as HI
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Ring using (Ring; Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Sphere.ThomSquare public
  using (B; B∙; P; T; fibreSphere; baseSphere; base-connected;
         total-connected; module WithCoefficients)

open PlusBis

module Mod2 = WithCoefficients ℤ/2CommRing
open Mod2 public

open import Cubical.Data.Fin using (fzero; fone; fzero≠fone)
open import Cubical.Data.Empty using (⊥)
open import Sphere.MooreAlgebra using (equiv-reflect-zero)

opaque
  cup-witness-iso : (R : Ring ℓ-zero) (n : ℕ) {A D : Type₀} → Iso A D
    → (Σ[ x ∈ coHom n (Ring→AbGroup R) D ]
      (_⌣_ {G'' = R} {n = n} {m = n} x x ≡ 0ₕ (n +' n) → ⊥))
    → (Σ[ x ∈ coHom n (Ring→AbGroup R) A ]
      (_⌣_ {G'' = R} {n = n} {m = n} x x ≡ 0ₕ (n +' n) → ⊥))
  cup-witness-iso R n e = subst
    (λ A → Σ[ x ∈ coHom n (Ring→AbGroup R) A ]
      (_⌣_ {G'' = R} {n = n} {m = n} x x ≡ 0ₕ (n +' n) → ⊥))
    (sym (isoToPath e))

opaque
  t-square-nonzero : _⌣_ {G'' = R} {n = 4} {m = 4} t t ≡ 0ₕ 8 {G = Z} → ⊥
  t-square-nonzero p = fzero≠fone (sym
    (equiv-reflect-zero {G = AbGroup→Group Z} {H = AbGroup→Group (coHomGr 8 Z C)}
      t-square-generator fone (t-square-generator-one ∙ p)))

  ν-map-cup-witness : Σ[ x ∈ coHom 4 Z (HI.HopfInvariantPush 2 (fst ν-map)) ]
    (_⌣_ {G'' = R} {n = 4} {m = 4} x x ≡ 0ₕ 8 {G = Z} → ⊥)
  ν-map-cup-witness = cup-witness-iso R 4 cofibreSphere (t , t-square-nonzero)
