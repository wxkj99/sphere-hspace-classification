{-# OPTIONS --safe #-}
module Hopf.MilnorZetaLinearPrimitive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorPolynomialQuadraticKernel as Kernel
import Hopf.MilnorZetaProfileInjection as Injection
import Hopf.MilnorZetaLinearAction as Linear

module At (k r : ℕ) where
  module L = Linear.At k r
  module C = L.C
  module P = L.P
  module F = L.F
  module O = L.O
  module A = L.A
  open CommRingStr (snd P.ring) using (0r)

  Target : P.P → Type
  Target p = Σ[ q ∈ P.P ]
    (((i : ℕ) → i < L.m → Slice.At.action L.N (pow2 i) q ≡ 0r)
      × (L.action q ≡ p))

  from-gradient : (f : Fin (suc L.m) → P.P) (b : P.P)
    → (∀ i → C.D.derivative (C.index i) b ≡ f i)
    → Target (O.profile (C.linear f))
  from-gradient f b gradient = F.profile b ,
    (λ i small → A.lower-powers L.m i small b) ,
    L.first b ∙ cong (λ g → O.profile (C.linear g)) (funExt gradient)

  from-solution : (f : Fin (suc L.m) → P.P)
    → PT.∥ Σ[ b ∈ P.P ] ((i : Fin (suc L.m)) → C.D.derivative (C.index i) b ≡ f i) ∥₁
    → PT.∥ Target (O.profile (C.linear f)) ∥₁
  from-solution f = PT.map λ { (b , gradient) → from-gradient f b gradient }

  represent : (p : P.P) (f : Fin (suc L.m) → P.P) → O.profile (C.linear f) ≡ p
    → PT.∥ Σ[ b ∈ P.P ] ((i : Fin (suc L.m)) → C.D.derivative (C.index i) b ≡ f i) ∥₁
    → PT.∥ Target p ∥₁
  represent p f same solution = PT.map
    (λ { (q , lower , value) → q , lower , value ∙ same }) (from-solution f solution)

  integrate : (f : Fin (suc L.m) → P.P) → C.closed-expression f ≡ 0r
    → PT.∥ Target (O.profile (C.linear f)) ∥₁
  integrate f gone = from-solution f (Kernel.At.solve L.m r f gone)

  closed : (f : Fin (suc L.m) → P.P) → L.action (O.profile (C.linear f)) ≡ 0r
    → C.closed-expression f ≡ 0r
  closed f gone = Injection.At.zero-kernel L.N (suc k) (C.closed-expression f)
    (sym (L.linear f) ∙ gone)

  from-kernel : (f : Fin (suc L.m) → P.P) → L.action (O.profile (C.linear f)) ≡ 0r
    → PT.∥ Target (O.profile (C.linear f)) ∥₁
  from-kernel f gone = integrate f (closed f gone)

  of-representation : (p : P.P) (f : Fin (suc L.m) → P.P)
    → O.profile (C.linear f) ≡ p → L.action p ≡ 0r → PT.∥ Target p ∥₁
  of-representation p f same gone = PT.map
    (λ { (q , lower , value) → q , lower , value ∙ same })
    (from-kernel f (cong L.action same ∙ gone))
