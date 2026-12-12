{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelTermEvaluation where

-- Finite typed product evaluation.  Deleting a spent model factor only
-- removes left units and changes due flags.  A left-unit law suffices
-- to identify those expressions; no ring map, associativity or exterior
-- relation is required for this next-page normalization.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Tactics.NatSolver
import Hopf.StableRecognitionBorelTerms as Terms

private
  shuffle-total : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle-total a b c d = solveℕ!

  left-total : (a b c d : ℕ) → a + c ≤ (a + b) + (c + d)
  left-total a b c d = subst (a + c ≤_) (sym (shuffle-total a b c d)) ≤SumLeft

  right-total : (a b c d : ℕ) → b + d ≤ (a + b) + (c + d)
  right-total a b c d = subst (b + d ≤_) (sym (shuffle-total a b c d)) ≤SumRight

module On (Index : Type) (weight : Index → ℕ) (A : ℕ → ℕ → Type) (cap : ℕ)
  (unit : A 0 0) (x : (a : Index) → A 0 (weight a))
  (y : (a : Index) → A (suc (weight a)) 0)
  (product : (p q p' q' : ℕ) → (p + p') + (q + q') ≤ cap
    → A p q → A p' q' → A (p + p') (q + q')) where
  module T = Terms.On Index weight

  evaluate : (t : T.Term) → T.p t + T.q t ≤ cap → A (T.p t) (T.q t)
  evaluate T.one total = unit
  evaluate (T.X due a) total = x a
  evaluate (T.Y a) total = y a
  evaluate (u T.⊗ v) total = product (T.p u) (T.q u) (T.p v) (T.q v) total
    (evaluate u (≤-trans (left-total (T.p u) (T.p v) (T.q u) (T.q v)) total))
    (evaluate v (≤-trans (right-total (T.p u) (T.p v) (T.q u) (T.q v)) total))

  Pack : Type
  Pack = Σ (ℕ × ℕ) (λ degree → A (fst degree) (snd degree))

  packed : (t : T.Term) → T.p t + T.q t ≤ cap → Pack
  packed t total = (T.p t , T.q t) , evaluate t total

  private
    combine : (u v : Pack) → (fst (fst u) + fst (fst v)) + (snd (fst u) + snd (fst v)) ≤ cap → Pack
    combine ((p , q) , u) ((p' , q') , v) total =
      ((p + p') , (q + q')) , product p q p' q' total u v

    combine-path : {u u' v v' : Pack} (a : u ≡ u') (b : v ≡ v')
      (total : (fst (fst u) + fst (fst v)) + (snd (fst u) + snd (fst v)) ≤ cap)
      (total' : (fst (fst u') + fst (fst v')) + (snd (fst u') + snd (fst v')) ≤ cap)
      → combine u v total ≡ combine u' v' total'
    combine-path a b total total' i = combine (a i) (b i) (position i)
      where
      position : PathP (λ i → (fst (fst (a i)) + fst (fst (b i)))
        + (snd (fst (a i)) + snd (fst (b i))) ≤ cap) total total'
      position = isProp→PathP (λ i → isProp≤) total total'

  module WithUnit
    (left-unit : (p q : ℕ) (total : p + q ≤ cap) (v : A p q)
      → product 0 0 p q total unit v ≡ v) where

    packed-same : {u v : T.Term} → T.Same u v
      → (u-bound : T.p u + T.q u ≤ cap) (v-bound : T.p v + T.q v ≤ cap)
      → packed u u-bound ≡ packed v v-bound
    packed-same (T.reflexive u) u-bound v-bound = cong (packed u) (isProp≤ u-bound v-bound)
    packed-same {u} {w} (T.transitive {v = v} e f) u-bound w-bound =
      packed-same e u-bound v-bound ∙ packed-same f v-bound w-bound
      where
      v-bound = subst (_≤ cap) (cong₂ _+_ (T.same-p e) (T.same-q e)) u-bound
    packed-same (T.unit-left u) u-bound v-bound =
      cong (λ z → (T.p u , T.q u) , z)
        (left-unit (T.p u) (T.q u) u-bound _
          ∙ cong (evaluate u) (isProp≤ _ v-bound))
    packed-same (T.flag before after a) u-bound v-bound = refl
    packed-same {u T.⊗ v} {u' T.⊗ v'} (T.tensor e f) total total' =
      combine-path
        (packed-same e
          (≤-trans (left-total (T.p u) (T.p v) (T.q u) (T.q v)) total)
          (≤-trans (left-total (T.p u') (T.p v') (T.q u') (T.q v')) total'))
        (packed-same f
          (≤-trans (right-total (T.p u) (T.p v) (T.q u) (T.q v)) total)
          (≤-trans (right-total (T.p u') (T.p v') (T.q u') (T.q v')) total'))
        total total'

    same : {u v : T.Term} (relation : T.Same u v)
      (u-bound : T.p u + T.q u ≤ cap) (v-bound : T.p v + T.q v ≤ cap)
      → subst2 A (T.same-p relation) (T.same-q relation) (evaluate u u-bound)
        ≡ evaluate v v-bound
    same {u} {v} relation u-bound v-bound =
      cong₂ (λ p q → subst2 A p q (evaluate u u-bound))
        (isSetℕ _ _ (T.same-p relation) (cong (λ z → fst (fst z)) path))
        (isSetℕ _ _ (T.same-q relation) (cong (λ z → snd (fst z)) path))
      ∙ fromPathP (λ i → snd (path i))
      where
      path = packed-same relation u-bound v-bound
