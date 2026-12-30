{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HSpace.SquareGap where

open import Topology
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import LW.CohBase using (H; cupH; pullH)
open import Sphere.Suspension using (σ; σ-equiv; σ-zero)
open import Hopf.ModTwo public using (zeroH)

Gap : ℕ → ℕ → Type → Type
Gap m d X = (i : ℕ) → 0 < i → i < d → (a : H (m + i) X) → a ≡ zeroH (m + i)

gap-left : ∀ {X m d} → Gap m d X → ∀ i → 0 < i → i < d
  → (a : H (i + m) X) → a ≡ zeroH (i + m)
gap-left {X} {m} g i lo hi = subst (λ n → (a : H n X) → a ≡ zeroH n) (+-comm m i) (g i lo hi)

Plane : ℕ → Type₁
Plane d = Σ[ C ∈ Type ] Σ[ j ∈ (S₊ d → C) ]
  Σ[ a ∈ ((C , j (pt (S₊∙ d))) →∙ EM∙ ℤ/2 d) ]
    isConnectedFun (d + d) j
    × (∀ i → 0 < i → ¬ (i ≡ d) → (x : H (d + i) C) → x ≡ zeroH (d + i))
    × (¬ (pullH d j ST.∣ fst a ∣₂ ≡ zeroH d))
    × (¬ (cupH d d ST.∣ fst a ∣₂ ST.∣ fst a ∣₂ ≡ zeroH (d +' d)))

module Plane {d : ℕ} (P : Plane d) where
  C = fst P
  j = fst (snd P)
  a = fst (snd (snd P))
  private all = snd (snd (snd P))
  conn = fst all
  off = fst (snd all)
  nonzero = fst (snd (snd all))
  square = snd (snd (snd all))
  t : H d C
  t = ST.∣ fst a ∣₂
  e : H d (S₊ d)
  e = pullH d j t
  t² : H (d +' d) C
  t² = cupH d d t t

  gap : Gap d d C
  gap i lo hi = off i lo (<→≢ hi)

  Y : Type
  Y = Susp C
  v : H (suc d) Y
  v = σ d t

  suspended-gap : Gap (suc d) d Y
  suspended-gap i lo hi y = sym (secEq S y)
    ∙ cong (σ n) (gap i lo hi (invEq S y)) ∙ σ-zero n pos base
    where
    n = d + i
    pos : 0 < n
    pos = ≤-trans lo ≤SumRight
    base = j (pt (S₊∙ d))
    S : H n C ≃ H (suc n) Y
    S = σ n , σ-equiv n pos base
