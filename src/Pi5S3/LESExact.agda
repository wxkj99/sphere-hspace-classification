{-

Exactness of the library's π'LES, repackaged with Cubical.Algebra.Group.Exact.IsExact.

(Stated for an arbitrary pointed map: instantiating the library lemmas
directly at a concrete map is very slow to type check.)

-}
module Pi5S3.LESExact where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)

open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES

open import Cubical.Algebra.Group.Exact

module LESExact {A B : Pointed₀} (f : A →∙ B) where
  open π'LES f

  ex-fib : (n : ℕ) → IsExact (B→fib n) (fib→A n)
  ex-fib n x .im∈ker = Im-B→fib⊂Ker-fib→A n x
  ex-fib n x .ker∈im = Ker-fib→A⊂Im-B→fib n x

  ex-A : (n : ℕ) → IsExact (fib→A n) (A→B n)
  ex-A n x .im∈ker = Im-fib→A⊂Ker-A→B n x
  ex-A n x .ker∈im = Ker-A→B⊂Im-fib→A n x

  ex-B : (n : ℕ) → IsExact (A→B (suc n)) (B→fib n)
  ex-B n x .im∈ker = Im-A→B⊂Ker-B→fib n x
  ex-B n x .ker∈im = Ker-B→fib⊂Im-A→B n x
