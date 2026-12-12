{-# OPTIONS --safe #-}
module Hopf.AdmissibleNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _∸_; +-zero; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Induction.WellFounded using (module WFI)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.AdemPresentation as A
open A using (Op; Raw; Sq; zeroOp; _+A_; _*A_)
open import Hopf.StableRecognitionIndices public using
  (Weight; rawWord; Admissible; Adm; excess; excess≤weight; evalAdm; sumAdm)

Word = List ℕ

private
  -- Paths in the total graded type keep the degree and operation aligned
  -- through reassociation and the explicit subtraction cast in ademTerm.
  T = Σ ℕ Op
  pack : ∀ {n} → Op n → T
  pack {n} x = n , x
  _◇_ : T → T → T
  (i , x) ◇ (j , y) = i + j , x *A y
  infixr 7 _◇_
  wval : Word → T
  wval w = Weight w , Q.[ rawWord w ]
  tag : ∀ {n} → Raw n → T
  tag a = pack Q.[ a ]
  cast : ∀ {n m} (p : n ≡ m) (a : Raw n) → tag a ≡ tag (subst Raw p a)
  cast p a i = p i , Q.[ transport-filler (λ j → Raw (p j)) a i ]
  rassoc : ∀ {h i j} (x : Raw h) (y : Raw i) (z : Raw j)
         → tag x ◇ (tag y ◇ tag z) ≡ (tag x ◇ tag y) ◇ tag z
  rassoc {h} {i} {j} x y z = cast (+-assoc h i j) (A.mul x (A.mul y z))
    ∙ cong pack (Q.eq/ _ _ (A.mAssoc x y z))

  unit : ∀ {n} (x : Op n) → zeroOp +A x ≡ x
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (A.aUnit a))
  comm : ∀ {n} (x y : Op n) → x +A y ≡ y +A x
  comm = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ a b → Q.eq/ _ _ (A.aComm a b))
  assoc : ∀ {n} (x y z : Op n) → x +A (y +A z) ≡ (x +A y) +A z
  assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (A.aAssoc a b c))
  cancel : ∀ {n} (x : Op n) → x +A x ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (A.char2 a))
  distL : ∀ {i j} (x : Op i) (y z : Op j) → x *A (y +A z) ≡ x *A y +A x *A z
  distL = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (A.distL a b c)
  distR : ∀ {i j} (x y : Op i) (z : Op j) → (x +A y) *A z ≡ x *A z +A y *A z
  distR = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (A.distR a b c)
  annihL : ∀ {i j} (x : Op j) → zeroOp {i} *A x ≡ zeroOp
  annihL {i} x = cong (_*A x) (sym (cancel (zeroOp {i}))) ∙ distR zeroOp zeroOp x ∙ cancel (zeroOp {i} *A x)
  annihR : ∀ {i j} (x : Op i) → x *A zeroOp {j} ≡ zeroOp
  annihR {j = j} x = cong (x *A_) (sym (cancel (zeroOp {j}))) ∙ distL x zeroOp zeroOp ∙ cancel (x *A zeroOp {j})

  -- Proof-relevant finite sums; leaves carry P, no quotient elimination to data.
  data Span (P : Word → Type) : T → Type where
    nul : ∀ {n} → Span P (pack (zeroOp {n}))
    gen : (w : Word) → P w → Span P (wval w)
    add : ∀ {n} {x y : Op n} → Span P (pack x) → Span P (pack y) → Span P (pack (x +A y))

  bind : ∀ {P R t} → (∀ w → P w → Span R (wval w)) → Span P t → Span R t
  bind f nul = nul
  bind f (gen w p) = f w p
  bind f (add s t) = add (bind f s) (bind f t)

  left : ∀ {P R} (x : T) → (∀ w → P w → Span R (x ◇ wval w))
       → ∀ {y} → Span P y → Span R (x ◇ y)
  left {R = R} x f (nul {n}) = subst (Span R) (cong pack (sym (annihR {j = n} (x .snd)))) nul
  left x f (gen w p) = f w p
  left {R = R} x f (add {x = y} {z} a b) = subst (Span R) (cong pack (sym (distL (x .snd) y z))) (add (left x f a) (left x f b))

  right : ∀ {P R} (y : T) → (∀ w → P w → Span R (wval w ◇ y))
       → ∀ {x} → Span P x → Span R (x ◇ y)
  right {R = R} y f (nul {n}) = subst (Span R) (cong pack (sym (annihL {i = n} (y .snd)))) nul
  right y f (gen w p) = f w p
  right {R = R} y f (add {x = x} {z} a b) = subst (Span R) (cong pack (sym (distR x z (y .snd)))) (add (right y f a) (right y f b))

  cat : ∀ w v → wval (w ++ v) ≡ wval w ◇ wval v
  cat [] v = cong pack (sym (Q.eq/ _ _ (A.unitL (rawWord v))))
  cat (a ∷ w) v = cong (tag (A.sq a) ◇_) (cat w v) ∙ rassoc (A.sq a) (rawWord w) (rawWord v)

  All : Word → Type
  All _ = Unit
  flatten : ∀ {n} (a : Raw n) → Span All (tag a)
  flatten A.nul = nul
  flatten (A.sq a) = subst (Span All)
    (cast (+-zero a) (rawWord (a ∷ [])) ∙ cong pack (Q.eq/ _ _ (A.unitR (A.sq a)))) (gen (a ∷ []) tt)
  flatten (A.add x y) = add (flatten x) (flatten y)
  flatten (A.mul x y) = right (tag y) (λ w _ → left (wval w)
    (λ v _ → subst (Span All) (cat w v) (gen (w ++ v) tt)) (flatten y)) (flatten x)

-- A linear positional variant of the manuscript's radix rank. Each letter
-- contributes one plus the degree of its strict suffix. Replacing (a,b) by
-- (a+b-u,u) lowers the sum by b-u, even before deleting Sq^0. The extra
-- one per letter makes deleting Sq^0 strictly decreasing even at the end.
rank : Word → ℕ
rank [] = 0
rank (a ∷ w) = suc (Weight w + rank w)

-- Thus even with explicit zero letters every reduction branch lives in
-- the initial finite interval [0, length w · (1 + Weight w)].
rank-bound : ∀ w → rank w ≤ length w · suc (Weight w)
rank-bound [] = ≤-refl
rank-bound (a ∷ w) = suc-≤-suc (≤-+-≤ le (≤-trans (rank-bound w) (≤-·ˡ {k = length w} (suc-≤-suc le))))
  where le : Weight w ≤ a + Weight w
        le = ≤SumRight

private
  Smaller : Word → Word → Type
  Smaller w v = (Weight v ≡ Weight w) × (rank v < rank w)

  prefix-step : ∀ a w → Span (Smaller w) (wval w)
              → Span (Smaller (a ∷ w)) (wval (a ∷ w))
  prefix-step a w = left (tag (A.sq a)) λ v (balance , h) → gen (a ∷ v)
    (cong (a +_) balance , suc-≤-suc (subst (λ n → Weight v + rank v < n + rank w) balance (<-+ˡ h)))

  right-fold : ∀ {P m} (s : Word) (k : ℕ) (f : ∀ u → u ≤ k → Raw m)
             → (∀ u p → Span P (tag (f u p) ◇ wval s))
             → Span P (tag (A.fold≤ k A.add f) ◇ wval s)
  right-fold s zero f g = g 0 ≤-refl
  right-fold {P} s (suc k) f g = subst (Span P)
    (cong pack (sym (distR Q.[ A.fold≤ k A.add (λ u p → f u (≤-suc p)) ] Q.[ f (suc k) ≤-refl ] Q.[ rawWord s ])))
    (add (right-fold s k (λ u p → f u (≤-suc p)) (λ u p → g u (≤-suc p))) (g (suc k) ≤-refl))

  lower-index : ∀ {u a b} → u + u ≤ a → a < b + b → u < b
  lower-index {u} {b = b} d h with splitℕ-< u b
  ... | inl low = low
  ... | inr le = E.rec (<-asym h (≤-trans (≤-+-≤ le le) d))

  term-step : ∀ a b s → a < b + b → (u : ℕ) (p : u ≤ a) →
    Span (Smaller (a ∷ b ∷ s)) (tag (A.ademTerm a b u p) ◇ wval s)
  term-step a b s h u p with ≤Dec (u + u) a | A.choose₂ (b ∸ suc u) (a ∸ (u + u))
  ... | yes d | true = subst (Span (Smaller (a ∷ b ∷ s)))
    (rassoc (A.sq c) (A.sq u) (rawWord s) ∙ cong (_◇ wval s) (cast cut (A.mul (A.sq c) (A.sq u))))
    (gen (c ∷ u ∷ s) (balance , suc-≤-suc (<-+ʳ (<-+ʳ (lower-index {a = a} {b = b} d h)))))
    where
    c = (a + b) ∸ u
    cut : c + u ≡ a + b
    cut = ≤-∸-+-cancel (≤-trans p ≤SumLeft)
    balance = +-assoc c u (Weight s) ∙ cong (_+ Weight s) cut ∙ sym (+-assoc a b (Weight s))
  ... | yes _ | false = subst (Span (Smaller (a ∷ b ∷ s))) (cong pack (sym (annihL {i = a + b} Q.[ rawWord s ]))) nul
  ... | no _ | _ = subst (Span (Smaller (a ∷ b ∷ s))) (cong pack (sym (annihL {i = a + b} Q.[ rawWord s ]))) nul

  redex : ∀ a b s → 0 < a → a < b + b → Span (Smaller (a ∷ b ∷ s)) (wval (a ∷ b ∷ s))
  redex a b s pos h = subst (Span (Smaller (a ∷ b ∷ s)))
    (sym (rassoc (A.sq a) (A.sq b) (rawWord s) ∙ cong (_◇ wval s) (cong pack (Q.eq/ _ _ (A.adem a b pos h)))))
    (right-fold s a (A.ademTerm a b) (term-step a b s h))

  Scan : Word → Type
  Scan w = Admissible w ⊎ Span (Smaller w) (wval w)

  scanCons : ∀ a w → Scan (a ∷ w)
  scanCons zero w = inr (subst (Span (Smaller (0 ∷ w))) (cong pack (sym (Q.eq/ _ _ (A.unitL (rawWord w)))))
    (gen w (refl , suc-≤-suc ≤SumRight)))
  scanCons (suc a) [] = inl zero-<suc
  scanCons (suc a) (b ∷ w) with splitℕ-< (suc a) (b + b)
  ... | inl h = inr (redex (suc a) b w zero-<suc h)
  ... | inr good with scanCons b w
  ...   | inl tail = inl (good , tail)
  ...   | inr reduction = inr (prefix-step (suc a) (b ∷ w) reduction)

  scan : ∀ w → Scan w
  scan [] = inl tt
  scan (a ∷ w) = scanCons a w

  Goal : ℕ → Type
  Goal k = (w : Word) → rank w ≡ k → Span Admissible (wval w)
  step : ∀ k → (∀ j → j < k → Goal j) → Goal k
  step k ih w e with scan w
  ... | inl good = gen w good
  ... | inr reduction = bind (λ v h → ih (rank v) (subst (rank v <_) e (h .snd)) v refl) reduction

  normalize : ∀ w → Span Admissible (wval w)
  normalize w = WFI.induction <-wellfounded {P = Goal} step (rank w) w refl

  sum-append : ∀ {n} (xs ys : List (Adm n)) → sumAdm (xs ++ ys) ≡ sumAdm xs +A sumAdm ys
  sum-append [] ys = sym (unit (sumAdm ys))
  sum-append (x ∷ xs) ys = cong (evalAdm x +A_) (sum-append xs ys) ∙ assoc (evalAdm x) (sumAdm xs) (sumAdm ys)

  collect : ∀ {t} → Span Admissible t → Σ[ xs ∈ List (Adm (t .fst)) ] (sumAdm xs ≡ t .snd)
  collect nul = [] , refl
  collect (gen w p) = (entry ∷ []) , (comm (evalAdm entry) zeroOp ∙ unit (evalAdm entry) ∙ cong Q.[_] (substRefl {B = Raw} (rawWord w)))
    where entry : Adm (Weight w)
          entry = w , p , refl
  collect (add s t) = (x .fst ++ y .fst) , (sum-append (x .fst) (y .fst) ∙ cong₂ _+A_ (x .snd) (y .snd))
    where x = collect s
          y = collect t

normalizeWord : ∀ w → Σ[ xs ∈ List (Adm (Weight w)) ] (sumAdm xs ≡ Q.[ rawWord w ])
normalizeWord w = collect (normalize w)

normalizeRaw : ∀ {n} (a : Raw n) → Σ[ xs ∈ List (Adm n) ] (sumAdm xs ≡ Q.[ a ])
normalizeRaw a = collect (bind (λ w _ → normalize w) (flatten a))

coverage : ∀ {n} (x : Op n) → PT.∥ Σ[ xs ∈ List (Adm n) ] (sumAdm xs ≡ x) ∥₁
coverage = Q.elimProp (λ _ → PT.squash₁) (λ a → PT.∣ normalizeRaw a ∣₁)
