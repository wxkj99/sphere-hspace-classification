{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Triple.Relation where

open import Basics
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Hopf.Triple.Degrees hiding (unit)
open import Hopf.ModTwo using (module Linear)
open import LW.CohBase using (H)
open import Hopf.Triple.Certificate
open import Hopf.Adem using (module Words; normalize)

module RowAt (k : ℕ) (side : End) (x : Label) (ps : List Cell) (ok : Line side (x , ps)) where
  a = deg k x
  d = dimension k
  e = d ∸ a

  shape-of : RowShape side x ps
  shape-of = ok 0 .snd .fst

  opaque
    a-positive : 0 < a
    a-positive = fst (interval k x (ok 0 .fst))

    a-below : a < d
    a-below = snd (interval k x (ok 0 .fst))

    e-positive : 0 < e
    e-positive = <→0<∸ d a a-below

    degree : e + a ≡ d
    degree = ≤-∸-+-cancel (<-weaken a-below)

    e-below : e < d
    e-below = subst (e <_) (+-comm a e ∙ degree) (<-+ʳ a-positive)

    grades : ∀ {p} → Shape side x p → deg k (p .fst) + deg k (p .snd) ≡ suc e
    grades {y , t} h = inj-+m {m = a}
       (+-comm (deg k y + deg k t) a ∙ balance k {side} {x} {y , t} h ∙ sym (cong suc degree))

  module _ {X : Type} (m N : ℕ) (v : H m X) (grade : m + suc e ≡ N) where
    open Linear {X} N using (V; z; _⊞_; listSum; expand; expand-zero; expand-xor)
    open Words m N v

    private
      evaluate : Cell → V
      evaluate (y , t) = pair (deg k t)

      row : List Cell → V
      row qs = expand (suc e) pair (λ t → parity (column k t) qs)

      combine : ∀ qs → RowShape side x qs → listSum evaluate qs ≡ row qs
      combine [] _ = sym (expand-zero (suc e) pair)
      combine ((y , t) ∷ qs) h = cong₂ _⊞_
        (normalize m N v (deg k y) (deg k t) (cong (m +_) (grades (h .fst)) ∙ grade)
          ∙ cong (λ n → expand n pair (λ i → column k i (y , t))) (grades (h .fst)))
        (combine qs (h .snd))
        ∙ sym (expand-xor (suc e) pair (λ i → column k i (y , t)) (λ i → parity (column k i) qs))

    opaque
      cancels : listSum (λ p → pair (deg k (p .snd))) ps ≡ z
      cancels = combine ps shape-of ∙ cong (expand (suc e) pair)
        (funExt (sound k ps (λ u → ok u .snd .snd))) ∙ expand-zero (suc e) pair
