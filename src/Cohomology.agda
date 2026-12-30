{-# OPTIONS --safe #-}
module Cohomology where

open import Topology public
import Cubical.Cohomology.EilenbergMacLane.Base as E

K : ℕ → Type
K = EM ℤ/2

O : ∀ n → K n
O = 0ₖ

H : ℕ → Type → Type
H n = E.coHom n ℤ/2

ι : ∀ n → H n (K n)
ι n = ST.∣ (λ x → x) ∣₂

pull : {X Y : Type} (n : ℕ) → (X → Y) → H n Y → H n X
pull n f = ST.map (λ a x → a (f x))

zeroH : ∀ {X : Type} n → H n X
zeroH n = E.0ₕ n {G = ℤ/2}

plus : ∀ {X : Type} n → H n X → H n X → H n X
plus n = E._+ₕ_ {n = n} {G = ℤ/2}
