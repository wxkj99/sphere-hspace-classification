{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalEvaluation where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; doubleℕ)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.CriticalEvaluationCore
open import Hopf.CriticalEvaluationFiber
open import Hopf.CriticalEvaluationSuspension
open import Hopf.LoopingAction using (τ; tag; tag-cast; untag; Gr)
open import Hopf.Algebra using (z)

-- The bound witness affects the normalized relation, so transport the
-- actual dependent conclusion rather than assuming proof irrelevance by refl.
private module Induction (P : (j : ℕ) → ℕ → 2 ≤ j → Type) where
  ind : P 2 0 ≤-refl
    → ((j : ℕ) (b : 2 ≤ j) → P j 0 b → P (suc j) 0 (≤-trans b ≤-sucℕ))
    → (j : ℕ) (b : 2 ≤ j) → P j 0 b
  ind base step zero b = Empty.rec (¬-<-zero (≤-trans ≤-sucℕ b))
  ind base step (suc zero) b = Empty.rec (<-irrefl b)
  ind base step 2 b = subst (P 2 0) (isProp≤ ≤-refl b) base
  ind base step (suc (suc (suc j))) b = subst (P (suc (suc (suc j))) 0)
    (isProp≤ (≤-trans low ≤-sucℕ) b) (step (suc (suc j)) low (ind base step (suc (suc j)) low))
    where low = suc-≤-suc (suc-≤-suc (zero-≤ {n = j}))

height-induction : CriticalValue 2 0 ≤-refl
  → ((j : ℕ) (b : 2 ≤ j) → CriticalValue j 0 b → CriticalValue (suc j) 0 (≤-trans b ≤-sucℕ))
  → (j : ℕ) (b : 2 ≤ j) → CriticalValue j 0 b
height-induction = Induction.ind CriticalValue

private
  pull-compose : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : H n Z)
    → pull n (λ x → g (f x)) a ≡ pull n f (pull n g a)
  pull-compose n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module Level (j t : ℕ) (b : 2 ≤ j) where
  module T = Critical j t b
  module N = Critical j (suc t) b
  open T using (h; m)
  Lift : Type
  Lift = Σ[ g ∈ ((SuspP t , baseP t) →∙ Space j m) ] (pull m (fst g) (u j m) ≡ T.input)

  value : Lift → H (m + h) (SuspP t)
  value l = pull (m + h) (fst (fst l)) T.operation

  Independence : Type
  Independence = (x y : Lift) → value x ≡ value y

  output-up : up (m + h) T.output ≡ N.output
  output-up = untag (suc (m + h)) (cong tagged-up (tag-cast T.output-degree a)
    ∙ sym (tag-cast N.output-degree (up (t + doubleℕ exponent) a)))
    where
    exponent = h + pow2 (predℕ j)
    a = σ t (doubleℕ exponent) (yPow exponent)
    tagged-up : Gr (SuspP t) → Gr (SuspP (suc t))
    tagged-up (n , a) = suc n , up n a

  -- This is precisely the restriction calculation in finite stability (iii).
  -- L's uniqueness turns it into equality of the actual normalized classes.
  restriction-stable : LoopMap j m → Type
  restriction-stable e = restrict j m (m + h) (pull (m + h) (LoopMap.map e) (τ (Space j (suc m)) (m + h) N.operation))
    ≡ bar j (suc h) m (z 0 j zero-≤ T.gap)

  stable-from-restriction : (e : LoopMap j m) → restriction-stable e
    → pull (m + h) (LoopMap.map e) (τ (Space j (suc m)) (m + h) N.operation) ≡ T.operation
  stable-from-restriction e eqn = sym (cong fst (unique (a , eqn)))
    where
    a = pull (m + h) (LoopMap.map e) (τ (Space j (suc m)) (m + h) N.operation)
    unique = L j (suc h) m (z 0 j zero-≤ T.gap) (≤-+-≤ (pow2-positive 0) (pow2-positive j))
               (≤-+-≤ (pow2-mono (zero-≤ {n = j})) (≤-refl {m = h})) T.stable .snd

  next : (e : LoopMap j m) (l : Lift) →
    Σ[ g ∈ ((SuspP (suc t) , baseP (suc t)) →∙ Space j (suc m)) ]
      (pull (suc m) (fst g) (u j (suc m)) ≡ N.input)
  next e ((g , _) , covers) = (adj Y path , refl) ,
    adj-evaluation Y path m (u j (suc m)) ∙ cong (up m)
      (pull-compose m g (LoopMap.map e) (τ Y m (u j (suc m))) ∙ cong (pull m g) (loop-covers j m e) ∙ covers)
    where
    Y = Space j (suc m)
    path = λ x → LoopMap.map e (g x)

  next-value : ∀ (e : LoopMap j m) (r : restriction-stable e) (l : Lift)
    → pull (suc (m + h)) (fst (fst (next e l))) N.operation ≡ up (m + h) (value l)
  next-value e r ((g , based) , covers) = adj-evaluation (Space j (suc m)) (λ x → LoopMap.map e (g x)) (m + h) N.operation
    ∙ cong (up (m + h)) (pull-compose (m + h) g (LoopMap.map e) (τ (Space j (suc m)) (m + h) N.operation) ∙ cong (pull (m + h) g) (stable-from-restriction e r))

-- Finite suspensions are performed on a chosen lift inside a proposition.
-- The final arbitrary lift need not be obtained by desuspending its map.
module Propagate (j : ℕ) (b : 2 ≤ j) where
  module T t = Level j t b
  Good : ℕ → Type
  Good t = Σ[ l ∈ T.Lift t ] (T.value t l ≡ Critical.output j t b)

  step : (t : ℕ) → PT.∥ Σ (LoopMap j (Critical.m j t b)) (T.restriction-stable t) ∥₁
    → PT.∥ Good t ∥₁ → PT.∥ Good (suc t) ∥₁
  step t cmp = PT.rec PT.squash₁ advance
    where
    Comparison = Σ (LoopMap j (Critical.m j t b)) (T.restriction-stable t)
    advance : Good t → PT.∥ Good (suc t) ∥₁
    advance (l , v) = PT.map apply cmp
      where
      apply : Comparison → Good (suc t)
      apply (e , r) = T.next t e l , (T.next-value t e r l
        ∙ cong (up (Critical.m j t b + pow2 j)) v ∙ T.output-up t)

  opaque
    initial : (t : ℕ) → CriticalValue j t b → PT.∥ T.Lift t ∥₁ → PT.∥ Good t ∥₁
    initial t correct = PT.map (λ l → l , correct (fst (fst l)) (snd (fst l)) (snd l))

    conclude : (t : ℕ) → T.Independence t → PT.∥ Good t ∥₁ → CriticalValue j t b
    conclude t ind a g point covers = PT.rec
      (ST.squash₂ (T.value t l) (Critical.output j t b))
      (λ witness → ind l (fst witness) ∙ snd witness) a
      where
      l : T.Lift t
      l = (g , point) , covers

  all-suspensions : CriticalValue j 0 b → PT.∥ T.Lift 0 ∥₁
    → (∀ t → PT.∥ Σ (LoopMap j (Critical.m j t b)) (T.restriction-stable t) ∥₁)
    → ∀ t → T.Independence t → CriticalValue j t b
  all-suspensions bottom exists finite t ind = conclude t ind
    (Cubical.Data.Nat.elim {A = λ t → PT.∥ Good t ∥₁}
      (initial 0 bottom exists) (λ s → step s (finite s)) t)
