module Hopf.LowValuesProduct where

open import Cubical.Foundations.Prelude hiding (Lift; lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ; isSetℕ)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.CriticalEvaluationCore as S
import Hopf.CycleModule as A
import Hopf.AdemPresentation as Alg
import Hopf.LowIdeal as I
import Hopf.SecondaryUniqueness as U
open import Hopf.ActionLaws using (zeroH; plusH; act-zero; act-pull; zero-plus; zero-cast)
open import Hopf.Dimensions using (pow2)
open import Hopf.LowValues using (V; m; Lift; module Step)

-- The geometric input below is a positive-degree Künneth expansion, not
-- vanishing of that expansion. Both possibly different endpoint corrections
-- are retained. Each r>0 correction acts on an arbitrary class of the
-- appropriate positive excess; the index-zero correction acts on the bottom.
module Row (j e : ℕ) (pos : 0 < e) (short : suc e < pow2 (suc j)) where
  module T = Step j e pos short
  a = m j
  b = T.b
  N = T.n
  P = S.P
  w = S.yPow (pow2 j)
  X = S.F j a
  H : ℕ → Type
  H n = S.H n P
  lower = Lift j a w
  cast : ∀ {n m} → n ≡ m → H n → H m
  cast = subst H

  data Correction : Type where
    nil : Correction
    bottom : Alg.Op e → Correction → Correction
    higher : (r v : ℕ) → 0 < r → r < pow2 j → (a + r) + v ≡ a + e
           → Alg.Op v → S.H (a + r) X → Correction → Correction

  err : lower → Correction → H (a + e)
  err f nil = zeroH (a + e)
  err f (bottom op more) = plusH (a + e) (S.act a e op w) (err f more)
  err f (higher r v _ _ deg op ν more) = plusH (a + e)
    (cast deg (S.act (a + r) v op (S.pull (a + r) (f .fst) ν))) (err f more)

  data Mixed : Type where
    nil : Mixed
    term : (r s : ℕ) → 0 < r → 0 < s → r + s ≡ e
         → (a + r) +' (a + s) ≡ N → S.H (a + r) X → S.H (a + s) X → Mixed → Mixed

  cup : ∀ r s → H r → H s → H (r +' s)
  cup r s = Cup._⌣_ {G'' = ℤ/2Ring} {n = r} {m = s}

  mixed : lower → Mixed → H N
  mixed f nil = zeroH N
  mixed f (term r s _ _ _ deg α β more) = plusH N (cast deg
    (cup (a + r) (a + s) (S.pull (a + r) (f .fst) α) (S.pull (a + s) (f .fst) β))) (mixed f more)

  record Data : Type where
    field
      f : lower
      product : Lift j b T.x
      endpoint : H (a + e)
      left right : Correction
      interior : Mixed
      grade : (a + e) +' a ≡ N
    end : Correction → H N
    end l = cast grade (cup (a + e) a (plusH (a + e) endpoint (err f l)) w)
    sum : H N
    sum = plusH N (plusH N (end left) (end right)) (mixed f interior)

  -- Keep the identity separate from its parameters, so that the record
  -- needs no computed transports through the entire cup product formula.
  ExpansionFor : S.H N (S.F j b) → Type
  ExpansionFor ν = Σ[ p ∈ Data ] (S.pull N (Data.product p .fst) ν ≡ Data.sum p)

  Expansion : A.Cycle j T.q → Type
  Expansion c = ExpansionFor (T.φ c)

  module Expansion where
    product : ∀ {c} → Expansion c → Lift j b T.x
    product p = Data.product (p .fst)

  private
    bottom-zero : (op : Alg.Op e) → S.act a e op (S.u j a) ≡ zeroH (a + e)
    bottom-zero op = PT.rec (ST.squash₂ _ _)
      (λ { (word , realizes) → cong (λ t → S.act a e t (S.u j a)) (sym realizes) ∙ U.At.killTerm j a word })
      (I.low-ideal j e pos (≤-trans ≤-sucℕ short) op)

    err-zero : V j → ∀ f l → err f l ≡ zeroH (a + e)
    err-zero ih f nil = refl
    err-zero ih f (bottom op more) = cong₂ (plusH (a + e))
      (cong (S.act a e op) (sym (f .snd)) ∙ act-pull a e op (f .fst) (S.u j a)
        ∙ cong (S.pull (a + e) (f .fst)) (bottom-zero op)) (err-zero ih f more) ∙ zero-plus (a + e)
    err-zero ih f (higher r v rp small deg op ν more) = cong₂ (plusH (a + e))
      (cong (cast deg) (cong (S.act (a + r) v op) (ih (f .fst) (f .snd) r rp small ν)
        ∙ act-zero (a + r) v op) ∙ zero-cast deg) (err-zero ih f more) ∙ zero-plus (a + e)

    split-small : ∀ r s → r + s ≡ e → (r < pow2 j) ⊎ (s < pow2 j)
    split-small r s path with splitℕ-≤ (suc r) (pow2 j) | splitℕ-≤ (suc s) (pow2 j)
    ... | inl u | _ = inl u
    ... | inr _ | inl v = inr v
    ... | inr u | inr v = Empty.rec (<-irrefl (≤-trans (≤-trans ≤-sucℕ short)
      (subst (T.h ≤_) path (≤-+-≤ (pred-≤-pred u) (pred-≤-pred v)))))

    mixed-zero : V j → ∀ f l → mixed f l ≡ zeroH N
    mixed-zero ih f nil = refl
    mixed-zero ih f (term r s rp sp split deg α β more) = cong₂ (plusH N)
      (cong (cast deg) killed ∙ zero-cast deg) (mixed-zero ih f more) ∙ zero-plus N
      where
      ar = a + r
      as = a + s
      x = S.pull ar (f .fst) α
      y = S.pull as (f .fst) β
      kill : (r < pow2 j) ⊎ (s < pow2 j) → cup ar as x y ≡ zeroH (ar +' as)
      kill (inl small) = cong (λ t → cup ar as t y) (ih (f .fst) (f .snd) r rp small α) ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} ar as y
      kill (inr small) = cong (cup ar as x) (ih (f .fst) (f .snd) s sp small β) ∙ Cup.⌣-0ₕ {G'' = ℤ/2Ring} ar as x
      killed = kill (split-small r s split)

    twice : (x : H N) → plusH N x x ≡ zeroH N
    twice = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ST.∣_∣₂ (funExt (λ t → +ₖ≡id-ℤ/2 N (f t))))

  cancel-for : V j → ∀ ν (p : ExpansionFor ν) → S.pull N (Data.product (p .fst) .fst) ν ≡ zeroH N
  cancel-for ih ν (p , formula) = formula ∙ cong₂ (plusH N) (cong₂ (plusH N) (same left) (same right) ∙ twice common)
    (mixed-zero ih f interior) ∙ zero-plus N
    where
    open Data p
    common = cast grade (cup (a + e) a endpoint w)
    same : ∀ l → end l ≡ common
    same l = cong (λ t → cast grade (cup (a + e) a t w))
      (cong (plusH (a + e) endpoint) (err-zero ih f l) ∙ E.rUnitₕ (a + e) endpoint)

  cancel : V j → ∀ c (p : Expansion c) → S.pull N (Data.product (p .fst) .fst) (T.φ c) ≡ zeroH N
  cancel ih c = cancel-for ih (T.φ c)

  step : V j → (∀ η → T.Restriction η) → T.same-lift → (∀ c → PT.∥ Expansion c ∥₁)
       → ∀ (g : Lift T.k b T.x) (η : S.H N (S.F T.k b)) → S.pull N (g .fst) η ≡ zeroH N
  step ih res indep rows g η = T.compare-product η (res η) indep g λ c →
    PT.map (λ p → Data.product (p .fst) , cancel ih c p) (rows c)
