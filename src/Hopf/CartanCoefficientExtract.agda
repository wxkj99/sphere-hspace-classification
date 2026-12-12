{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanCoefficientExtract where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ)
open import LW.CohBase using (H; T; SqH)
open import LW.CohKunneth using (Coeffsˣ; coefficient; KunnethDegree; Kunnethˣ; T-coefficient)
open import LW.CohFinite using (boundedˣIso)
open import LW.Steenrod.Base using (SqIneq)
open import LW.AdemHorner using (RP; eval; pack; bounded-pack; eval-inverse)

module Native {ℓ} (W : Type ℓ) where
  Array = (d : ℕ) → H d W
  polynomial : ∀ N → Array → H N (RP × W)
  polynomial N a = eval {W = W} N (pack {W = W} N a)

  opaque
    read : ∀ N (a : Array) d (p : d ≤ N) → coefficient N d p (polynomial N a) ≡ a d
    read N a d p = cong (coefficient N d p {W = W}) (eval-inverse {W = W} N v)
      ∙ cong (λ v → Iso.fun (boundedˣIso (λ j → H j W , 0ₕ j) N) v d p) (Iso.sec (Kunnethˣ N W) v)
      ∙ bounded-pack {W = W} N a d p
      where
      v : Coeffsˣ N W
      v = pack {W = W} N a

    detect : ∀ N (a : Array) (b : H N (RP × W)) → (∀ d p → coefficient N d p b ≡ a d) → b ≡ polynomial N a
    detect N a b agree = isoFunInjective (KunnethDegree N W) b (polynomial N a)
      (funExt λ d → funExt λ p → agree d p ∙ sym (read N a d p))

    square : ∀ n i (p : i ≤ n) (x : H n W) (a : Array)
      → T n x ≡ polynomial (n +' n) a → SqH n i p x ≡ a (i +' n)
    square n i p x a e = sym (T-coefficient n i p x) ∙ cong (coefficient (n +' n) (i +' n) (SqIneq n i p) {W = W}) e
      ∙ read (n +' n) a (i +' n) (SqIneq n i p)
