{-# OPTIONS --safe #-}
module Hopf.RelationPeak where

open import Cubical.Foundations.Prelude hiding (empty; lower)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-suc; +-zero; injSuc; inj-m+; isSetℕ)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool using (true; false; _⊕_; false≢true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-mono)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BarSplitting using (opSpace; module Act)
open import Hopf.ExpansionCoordinates
open import Hopf.RelationGenerationCore using (extend; restrict; cell-gone; split-boundary)
open import Hopf.DetectorParity using (power-interior)
open import Hopf.NormalizationParity using (power-clearance; pred-diagonal)
open import Hopf.NormalizedCycles using (Witness; module Rows)

-- h = 2^k.  To annihilate the top row in degree 2h+1 it suffices to
-- give a cycle in degree h+1 with a zero (k−1) component, whose 0-component
-- is Sq^h modulo decomposables.  The two Adem rows (4,h−3) and (1,h)
-- do this directly.
Clear : ∀ {j d} → L j d → Type
Clear {j} v = ∀ i p e s → j ≡ suc i → v i p e s ≡ zeroOp

Peak : (k h : ℕ) → Type
Peak k h = Σ[ v ∈ L k (suc h) ] ((boundary v ≡ zeroOp) × Clear v ×
  PT.∥ Σ[ xs ∈ Products h ] (v 0 zero-≤ h (+-comm h 1) +A Sq h ≡ value xs) ∥₁)

private
  low : ∀ b k u → u < pow2 k → choose₂ (b + pow2 k) u ≡ choose₂ b u
  low b k zero _ = refl
  low zero k (suc u) lt = power-interior k (suc u) zero-<suc lt
  low (suc b) k (suc u) lt = cong₂ _⊕_ (low b k u (suc-< lt)) (low b k (suc u) lt)

  -- b = h−8 is a sum of powers ≥ 8.
  periodic′ : ∀ t b → pow2 (3 + t) ≡ 8 + b → ∀ i u → u < 8
           → choose₂ (i + b) u ≡ choose₂ i u
  periodic′ zero b path i u lt =
    cong (λ z → choose₂ (i + z) u) (sym (inj-m+ {m = 8} path)) ∙ cong (λ z → choose₂ z u) (+-zero i)
  periodic′ (suc t) b path i u lt = cong (λ z → choose₂ (i + z) u) step
    ∙ cong (λ z → choose₂ z u) (Cubical.Data.Nat.+-assoc i c (pow2 k))
    ∙ low (i + c) k u (<≤-trans lt bound)
    ∙ periodic′ t c e i u lt
    where
    k = 3 + t
    bound : 8 ≤ pow2 k
    bound = pow2-mono {3} {k} (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤)))
    c = bound .fst
    e = sym (bound .snd) ∙ +-comm c 8
    step : b ≡ c + pow2 k
    step = inj-m+ {m = 8} (sym path ∙ cong (_+ pow2 k) e)

  periodic : ∀ k b → 3 ≤ k → pow2 k ≡ 8 + b → ∀ i u → u < 8
           → choose₂ (i + b) u ≡ choose₂ i u
  periodic k b (t , p) path = periodic′ t b (cong pow2 (+-comm 3 t ∙ p) ∙ path)
  diagonal : ∀ n → choose₂ n n ≡ true
  diagonal zero = refl
  diagonal (suc n) = cong₂ _⊕_ (diagonal n) (pred-diagonal (suc n) zero-<suc)

  -- (b−2)+(b−1) = h−3, for b = h/2. Both factors are below b.
  lower : ∀ j r → 2 ≤ j → pow2 (suc j) ≡ 8 + r → Witness j (Sq (5 + r))
  lower j r high eq with pow2-mono {2} {j} high
  ... | a , p = subst (λ z → Witness j (Sq z)) grade
    (Rows.alternate j (2 + a) (3 + a) zero-<suc (<≤-trans ≤-refl ≤SumLeft)
      zero-<suc (subst (4 + a ≤_) (sym e) ≤-refl) (diagonal (2 + a)))
    where
    e = sym p ∙ +-comm a 4
    grade : (2 + a) + (3 + a) ≡ 5 + r
    grade = injSuc (injSuc (injSuc
      (cong (λ z → suc (suc (suc (suc z)))) (sym (+-suc a (3 + a)))
        ∙ cong₂ _+_ (sym e) (sym e) ∙ eq)))

  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]

  sq-term : ∀ (x u n : ℕ) (p s : x + u ≡ n)
          → rep (subst Raw p (mul (sq x) (sq u))) ≡ subst Op s (Sq x *A Sq u)
  sq-term x u n p s = sym (substCommSlice Raw Op (λ _ → rep) p (mul (sq x) (sq u)))
    ∙ cong (λ z → subst Op z (Sq x *A Sq u)) (isSetℕ _ _ p s)

  -- Sq^1 Sq^h = Sq^(h+1).
  one : ∀ k h → 3 ≤ k → pow2 k ≡ h → Sq 1 *A Sq h ≡ Sq (suc h)
  one k zero high eq = E.rec (¬-<-zero (subst (8 ≤_) eq (pow2-mono {3} high)))
  one k (suc x) high eq = Q.eq/ _ _ (adem 1 (suc x) zero-<suc (suc-≤-suc (≤-trans zero-<suc ≤SumRight)))
    ∙ cong (_+A zeroOp) (hd (≤-suc ≤-refl) odd) ∙ Space.runit (opSpace _) _
    where
    odd : choose₂ x 1 ≡ true
    odd = subst (λ z → choose₂ (Cubical.Data.Nat.predℕ z) 1 ≡ true) eq
      (power-clearance k 1 (≤-trans (suc-≤-suc (suc-≤-suc zero-≤)) (pow2-mono {3} high)))
    hd : ∀ p → choose₂ x 1 ≡ true → rep (ademTerm 1 (suc x) 0 p) ≡ Sq (2 + x)
    hd p q with choose₂ x 1
    ... | false = E.rec (false≢true q)
    ... | true = Q.eq/ _ _ (unitR (sq (2 + x)))

  -- Sq^4 Sq^(h−3) = Sq^(h+1) + Sq^h Sq^1 + Sq^(h−1) Sq^2.
  four : ∀ r → choose₂ (4 + r) 4 ≡ true → choose₂ (3 + r) 2 ≡ true
       → Sq 4 *A Sq (5 + r) ≡ Sq (9 + r) +A subst Op (+-comm (8 + r) 1) (Sq (8 + r) *A Sq 1)
             +A subst Op (+-comm (7 + r) 2) (Sq (7 + r) *A Sq 2)
  four r p q = Q.eq/ _ _ (adem 4 (5 + r) zero-<suc
      (≤-trans {m = 5 + r} (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤))))) ≤SumLeft))
    ∙ Space.runit (opSpace _) _ ∙ Space.runit (opSpace _) _
    ∙ cong₂ _+A_ (cong₂ _+A_ (hd (≤-suc (≤-suc (≤-suc (≤-suc ≤-refl)))) p) (mid (≤-suc (≤-suc (≤-suc ≤-refl))) q)) (last (≤-suc (≤-suc ≤-refl)))
    where
    hd : ∀ u → choose₂ (4 + r) 4 ≡ true → rep (ademTerm 4 (5 + r) 0 u) ≡ Sq (9 + r)
    hd u t with choose₂ (4 + r) 4
    ... | false = E.rec (false≢true t)
    ... | true = Q.eq/ _ _ (unitR (sq (9 + r)))
    mid : ∀ u → choose₂ (3 + r) 2 ≡ true → rep (ademTerm 4 (5 + r) 1 u) ≡ subst Op (+-comm (8 + r) 1) (Sq (8 + r) *A Sq 1)
    mid u t with choose₂ (3 + r) 2
    ... | false = E.rec (false≢true t)
    ... | true = sq-term (8 + r) 1 (9 + r) (≤-∸-+-cancel (≤-trans u ≤SumLeft)) (+-comm (8 + r) 1)
    last : ∀ u → rep (ademTerm 4 (5 + r) 2 u) ≡ subst Op (+-comm (7 + r) 2) (Sq (7 + r) *A Sq 2)
    last u = sq-term (7 + r) 2 (9 + r) (≤-∸-+-cancel (≤-trans u ≤SumLeft)) (+-comm (7 + r) 2)

-- Add a new zero coordinate at the end.  Both identities will also be
-- used for the subsequent triangular reduction.
pad : ∀ {j q} → L j q → L (suc j) q
pad = extend (≤-suc ≤-refl)

pad-low : ∀ {j q} (v : L j q) l (p : l ≤ j) (u : l ≤ suc j) d s → pad v l u d s ≡ v l p d s
pad-low {j} v l p u d s with ≤Dec l j
... | yes t = cong (λ z → v l z d s) (isProp≤ _ _)
... | no n = E.rec (n p)

pad-high : ∀ {j q} (v : L j q) p d s → pad v (suc j) p d s ≡ zeroOp
pad-high {j} v p d s with ≤Dec (suc j) j
... | yes t = E.rec (<-irrefl t)
... | no n = refl

pad-boundary : ∀ {j q} (v : L j q) → boundary (pad v) ≡ boundary v
pad-boundary {j} {q} v = split-boundary (pad v) ∙ cong₂ _+A_
  (cong (boundary {j} {q}) (λ t l p d s → pad-low v l p (≤-suc p) d s t))
  (cell-gone (pad v) (pad-high v ≤-refl))
  ∙ Space.runit (opSpace q) (boundary v)

private
  scaled-zero : ∀ {j q a} (w : Op a) (v : L j q) l p d s
              → (∀ e r → v l p e r ≡ zeroOp) → Act.scale w v l p d s ≡ zeroOp
  scaled-zero {q = q} {a} w v l p d s van with ≤Dec (pow2 l) q
  ... | no _ = refl
  ... | yes (e , r) = cong (subst Op grade) (cong (w *A_) (van e r)
    ∙ Hopf.RelationGenerationCore.annihR {r = e} w) ∙ fromPathP (λ i → zeroOp {grade i})
    where
    grade = Cubical.Data.Nat.inj-+m {m = pow2 l} (sym (Cubical.Data.Nat.+-assoc a e (pow2 l)) ∙ cong (a +_) r ∙ sym s)

  scaled-product : ∀ {j r} (v : L j (5 + r)) → Σ[ xs ∈ Products (8 + r) ]
     (Act.scale (Sq 4) v 0 zero-≤ (8 + r) (+-comm (8 + r) 1) ≡ value xs)
  scaled-product {r = r} v = product grade (Sq 4) (v 0 zero-≤ (4 + r) s) empty ,
    (align (≤Dec 1 (5 + r)) ∙ sym (Space.runit (opSpace (8 + r)) (subst Op grade (Sq 4 *A v 0 zero-≤ (4 + r) s))))
    where
    s = +-comm (4 + r) 1
    deg : ∀ e → e + 1 ≡ 5 + r → 4 + e ≡ 8 + r
    deg e p = Cubical.Data.Nat.inj-+m {m = 1} (sym (Cubical.Data.Nat.+-assoc 4 e 1) ∙ cong (4 +_) p ∙ sym (+-comm (8 + r) 1))
    grade = deg (4 + r) s
    align : ∀ dec → Act.at (Sq 4) v 0 zero-≤ (8 + r) (+-comm (8 + r) 1) dec ≡ subst Op grade (Sq 4 *A v 0 zero-≤ (4 + r) s)
    align (no n) = E.rec (n zero-<suc)
    align (yes z) = cong (λ u → subst Op (deg (u .fst) (u .snd)) (Sq 4 *A v 0 zero-≤ (u .fst) (u .snd))) (isProp≤ z (4 + r , s))
  build : ∀ j r → 2 ≤ j → pow2 (suc j) ≡ 8 + r → Peak (suc j) (8 + r)
  build j r high eq = v , closed , clear , PT.∣ xs , bit ∣₁
    where
    k = suc j
    h = 8 + r
    h₁ = 7 + r
    h₃ = 5 + r
    Q₀ = suc h
    module V = Space (opSpace Q₀)
    module H = Space (opSpace h)
    lt₁ : 1 ≤ k
    lt₁ = suc-≤-suc zero-≤
    big = suc-≤-suc high
    a b c w v : L k Q₀
    a = singleton k 1 (Sq 1)
    b = singleton 0 h (Sq h)
    c = singleton 1 h₁ (Sq h₁)
    e = lower j r high eq .fst
    f = pad (coordinates e)
    w = Act.scale (Sq 4) f
    v = plusCoords (plusCoords (plusCoords a b) c) w
    head : boundary a ≡ Sq Q₀
    head = boundary-singleton k 1 (Sq 1) ≤-refl (cong suc eq)
      ∙ fromPathP (λ t → Sq 1 *A Sq (eq t)) ∙ one k h big eq
    first : boundary b ≡ subst Op (+-comm h 1) (Sq h *A Sq 1)
    first = boundary-singleton {k} 0 h (Sq h) zero-≤ (+-comm h 1)
    second : boundary c ≡ subst Op (+-comm h₁ 2) (Sq h₁ *A Sq 2)
    second = boundary-singleton 1 h₁ (Sq h₁) lt₁ (+-comm h₁ 2)
    tail : boundary w ≡ Sq 4 *A Sq h₃
    tail = Act.boundary-scale (Sq 4) f ∙ cong (Sq 4 *A_)
      (pad-boundary (coordinates e) ∙ boundary-coordinates e ∙ sym (lower j r high eq .snd))
    closed : boundary v ≡ zeroOp
    closed = boundary-plus (plusCoords (plusCoords a b) c) w ∙ cong₂ _+A_
      (boundary-plus (plusCoords a b) c ∙ cong₂ _+A_
        (boundary-plus a b ∙ cong₂ _+A_ head first) second
      ∙ sym (four r (periodic k r big eq 4 4 (3 , refl)) (periodic k r big eq 3 2 (5 , refl)))) tail
      ∙ V.double (Sq 4 *A Sq h₃)
    clearJ : ∀ p d s → v j p d s ≡ zeroOp
    clearJ p d s = cong₂ _+A_ (cong₂ _+A_ (cong₂ _+A_
      (singleton-miss k 1 (Sq 1) j p d s (λ path → <-irrefl (subst (_≤ j) (sym path) ≤-refl)))
      (singleton-miss 0 h (Sq h) j p d s (λ path → ¬-<-zero (subst (2 ≤_) (sym path) high))) ∙ Space.unit (opSpace d) zeroOp)
      (singleton-miss 1 h₁ (Sq h₁) j p d s (λ path → <-irrefl (subst (2 ≤_) (sym path) high))) ∙ Space.unit (opSpace d) zeroOp)
      (scaled-zero (Sq 4) f j p d s (λ u z → pad-low (coordinates e) j ≤-refl p u z ∙ top-coordinates e ≤-refl u z))
      ∙ Space.unit (opSpace d) zeroOp
    clear : Clear v
    clear i p d s path = subst (λ z → ∀ p d s → v z p d s ≡ zeroOp) (injSuc path) clearJ p d s
    xs = scaled-product f .fst
    bit : v 0 zero-≤ h (+-comm h 1) +A Sq h ≡ value xs
    bit = cong (_+A Sq h) (cong₂ _+A_ (cong₂ _+A_ (cong₂ _+A_
      (singleton-miss {k} k 1 (Sq 1) 0 zero-≤ h (+-comm h 1) (λ p → ¬-<-zero (subst (1 ≤_) p lt₁)))
      (singleton-hit {k} 0 h (Sq h) zero-≤ (+-comm h 1)) ∙ H.unit (Sq h))
      (singleton-miss {k} 1 h₁ (Sq h₁) 0 zero-≤ h (+-comm h 1) (λ p → ¬-<-zero (subst (1 ≤_) p ≤-refl))) ∙ H.runit (Sq h))
      (scaled-product f .snd)) ∙ H.comm (Sq h +A value xs) (Sq h) ∙ H.twice (Sq h) (value xs)

peak : ∀ k → 3 ≤ k → Peak k (pow2 k)
peak zero high = E.rec (¬-<-zero high)
peak (suc j) high with pow2-mono {3} {suc j} high
... | r , p = subst (Peak (suc j)) (+-comm 8 r ∙ p) (build j r (pred-≤-pred high) (sym p ∙ +-comm r 8))
