{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralRestrictionChain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; suc)
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.CriticalIntegralRestrictionLinear as Rows
import Hopf.CriticalHeightCoefficientTotal as Total

-- A composable map on the actual total cohomology, carrying its proved
-- row restriction. Keeping it as a dependent pair avoids generating
-- transport operations for a large indexed datatype of loop maps.
Classes : ℕ → Type
Classes n = Total.On.Total (typ (Loop.Space n))

Restricts : ∀ n → Classes n → Type
Restricts n v = Rows.map (Maps.include n) v ≡ Rows.lower (Maps.Column n) (Rows.Row.value n)

Chain : ℕ → ℕ → Type
Chain n m = Σ[ f ∈ (Classes m → Classes n) ] ((v : Classes m) → Restricts m v → Restricts n (f v))

run : ∀ {n m} → Chain n m → Classes m → Classes n
run = fst

preserves : ∀ {n m} (es : Chain n m) (v : Classes m)
  → Restricts m v → Restricts n (run es v)
preserves es = snd es

done : ∀ n → Chain n n
done n = (λ v → v) , (λ v restriction → restriction)

next : ∀ {n m} (e : Loop.LoopMap n) → Maps.Compatible n e
  → Chain (suc n) m → Chain n m
next {n} {m} e compatible tail =
  (λ v → Rows.map (Loop.LoopMap.map e) (Rows.lower (Loop.Space (suc n)) (run tail v))) ,
  (λ v restriction → Rows.step n e compatible (run tail v) (preserves tail v restriction))
