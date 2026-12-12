{-# OPTIONS --safe #-}
module Hopf.SquareTwoCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-zero; +-suc; +-comm; +-assoc; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Vec using ([]; _∷_)
open import Cubical.Data.FinData.Base renaming (zero to fz; suc to fs)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.RelationGenerationCore using (annihL; annihR)
open import Hopf.SquareOneDerivative using (tag; cast; untag; module Descent)
open import Hopf.SquareOneAdem using (ademD)
open import Hopf.F2Expressions using (var; _⊕e_; module Solve)
open Descent ademD using (derivative)

down : ℕ → ℕ
down n = n ∸ 3

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]
  cast+ : ∀ {m n} (p : m ≡ n) (x y : Op m) → subst Op p (x +A y) ≡ subst Op p x +A subst Op p y
  cast+ p x y = fromPathP (λ i → subst-filler Op p x i +A subst-filler Op p y i)
  cast0 : ∀ {m n} (p : m ≡ n) → subst Op p zeroOp ≡ zeroOp
  cast0 p = fromPathP (λ i → zeroOp {p i})
  distL′ : ∀ {m n} (x : Op m) (a b : Op n) → x *A (a +A b) ≡ x *A a +A x *A b
  distL′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ x a b → Q.eq/ _ _ (distL x a b)
  distR′ : ∀ {m n} (x y : Op m) (a : Op n) → (x +A y) *A a ≡ x *A a +A y *A a
  distR′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ x y a → Q.eq/ _ _ (distR x y a)
  d+ : ∀ {n} (x y : Op n) → derivative (x +A y) ≡ derivative x +A derivative y
  d+ = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ _ _ → refl)
  d²+ : ∀ {n} (x y : Op n) → derivative (derivative (x +A y)) ≡ derivative (derivative x) +A derivative (derivative y)
  d²+ x y = cong derivative (d+ x y) ∙ d+ (derivative x) (derivative y)

right-grade : ∀ m n → m + n ≡ down (m + suc (suc (suc n)))
right-grade m n = +-comm m n ∙ cong down (sym (+-comm m (suc (suc (suc n)))))
cross-grade : ∀ m n → m + n ≡ down (suc (suc m) + suc n)
cross-grade m n = sym (cong (λ q → q ∸ 1) (+-suc m n))

left : ∀ m n → Op (down m) → Op n → Op (down (m + n))
left zero n a b = zeroOp
left (suc zero) n a b = zeroOp
left (suc (suc zero)) n a b = zeroOp
left (suc (suc (suc m))) n a b = a *A b
right : ∀ m n → Op m → Op (down n) → Op (down (m + n))
right m zero a b = zeroOp
right m (suc zero) a b = zeroOp
right m (suc (suc zero)) a b = zeroOp
right m (suc (suc (suc n))) a b = subst Op (right-grade m n) (a *A b)
cross : ∀ m n → Op m → Op n → Op (down (m + n))
cross zero n a b = zeroOp
cross (suc zero) n a b = zeroOp
cross (suc (suc m)) zero a b = zeroOp
cross (suc (suc m)) (suc n) a b = subst Op (cross-grade m n) (derivative (derivative a) *A derivative b)

combine : ∀ m n → Op m → Op (down m) → Op n → Op (down n) → Op (down (m + n))
combine m n a ea b eb = (left m n ea b +A cross m n a b) +A right m n a eb

-- ξ₂ has coproduct ξ₂⊗1 + ξ₁²⊗ξ₁ + 1⊗ξ₂. Its value on
-- each single Sq is zero, and this formula defines its raw coefficient.
ε : ∀ {n} → Raw n → Op (down n)
ε nul = zeroOp
ε (sq n) = zeroOp
ε (add a b) = ε a +A ε b
ε (mul {m} {n} a b) = combine m n rep[a] (ε a) rep[b] (ε b)
  where rep[a] = Q.[ a ]; rep[b] = Q.[ b ]

ε-cast : ∀ {m n} (p : m ≡ n) (a : Raw m) → tag (ε (subst Raw p a)) ≡ tag (ε a)
ε-cast p a = sym (cong tag (substCommSlice Raw (λ n → Op (down n)) (λ _ → ε) p a)) ∙ cast (cong down p) (ε a)

private
  zeros3 : ∀ n → (zeroOp {n} +A zeroOp) +A zeroOp ≡ zeroOp
  zeros3 n = cong (_+A zeroOp) (Space.unit (opSpace n) zeroOp) ∙ Space.unit (opSpace n) zeroOp
  tooLarge : ∀ n → suc (suc (suc n)) < 3 → Empty.⊥
  tooLarge n h = ¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred h)))

small : ∀ {n} (a : Raw n) → n < 3 → ε a ≡ zeroOp
small nul h = refl
small (sq n) h = refl
small {n} (add a b) h = cong₂ _+A_ (small a h) (small b h) ∙ Space.unit (opSpace (down n)) zeroOp
small (mul {zero} {zero} a b) h = zeros3 0
small (mul {zero} {suc zero} a b) h = zeros3 0
small (mul {zero} {suc (suc zero)} a b) h = zeros3 0
small (mul {zero} {suc (suc (suc n))} a b) h = Empty.rec (tooLarge n h)
small (mul {suc zero} {zero} a b) h = zeros3 0
small (mul {suc zero} {suc zero} a b) h = zeros3 0
small (mul {suc zero} {suc (suc n)} a b) h = Empty.rec (tooLarge n h)
small (mul {suc (suc zero)} {zero} a b) h = zeros3 0
small (mul {suc (suc zero)} {suc n} a b) h = Empty.rec (tooLarge n h)
small (mul {suc (suc (suc m))} {n} a b) h = Empty.rec (tooLarge (m + n) h)

left-zero : ∀ m n (b : Op n) → left m n zeroOp b ≡ zeroOp
left-zero zero n b = refl
left-zero (suc zero) n b = refl
left-zero (suc (suc zero)) n b = refl
left-zero (suc (suc (suc m))) n b = annihL {m} b
right-zero : ∀ m n (a : Op m) → right m n a zeroOp ≡ zeroOp
right-zero m zero a = refl
right-zero m (suc zero) a = refl
right-zero m (suc (suc zero)) a = refl
right-zero m (suc (suc (suc n))) a = cong (subst Op (right-grade m n)) (annihR {r = n} a) ∙ cast0 (right-grade m n)

pair : ∀ a b → ε (mul (sq a) (sq b)) ≡ cross a b (Sq a) (Sq b)
pair a b = cong₂ _+A_ (cong₂ _+A_ (left-zero a b (Sq b)) refl) (right-zero a b (Sq a))
  ∙ cong (_+A zeroOp) (Space.unit (opSpace (down (a + b))) (cross a b (Sq a) (Sq b)))
  ∙ Space.runit (opSpace (down (a + b))) (cross a b (Sq a) (Sq b))

private
  left+ : ∀ m n (x y : Op (down m)) (b : Op n) → left m n (x +A y) b ≡ left m n x b +A left m n y b
  left+ zero n x y b = sym (Space.unit (opSpace (down n)) zeroOp)
  left+ (suc zero) n x y b = sym (Space.unit (opSpace (down (suc n))) zeroOp)
  left+ (suc (suc zero)) n x y b = sym (Space.unit (opSpace (down (suc (suc n)))) zeroOp)
  left+ (suc (suc (suc m))) n x y b = distR′ x y b
  left+R : ∀ m n (x : Op (down m)) (a b : Op n) → left m n x (a +A b) ≡ left m n x a +A left m n x b
  left+R zero n x a b = sym (Space.unit (opSpace (down n)) zeroOp)
  left+R (suc zero) n x a b = sym (Space.unit (opSpace (down (suc n))) zeroOp)
  left+R (suc (suc zero)) n x a b = sym (Space.unit (opSpace (down (suc (suc n)))) zeroOp)
  left+R (suc (suc (suc m))) n x a b = distL′ x a b
  right+ : ∀ m n (x y : Op m) (b : Op (down n)) → right m n (x +A y) b ≡ right m n x b +A right m n y b
  right+ m zero x y b = sym (Space.unit (opSpace (down (m + 0))) zeroOp)
  right+ m (suc zero) x y b = sym (Space.unit (opSpace (down (m + 1))) zeroOp)
  right+ m (suc (suc zero)) x y b = sym (Space.unit (opSpace (down (m + 2))) zeroOp)
  right+ m (suc (suc (suc n))) x y b = cong (subst Op (right-grade m n)) (distR′ x y b) ∙ cast+ (right-grade m n) (x *A b) (y *A b)
  right+R : ∀ m n (x : Op m) (a b : Op (down n)) → right m n x (a +A b) ≡ right m n x a +A right m n x b
  right+R m zero x a b = sym (Space.unit (opSpace (down (m + 0))) zeroOp)
  right+R m (suc zero) x a b = sym (Space.unit (opSpace (down (m + 1))) zeroOp)
  right+R m (suc (suc zero)) x a b = sym (Space.unit (opSpace (down (m + 2))) zeroOp)
  right+R m (suc (suc (suc n))) x a b = cong (subst Op (right-grade m n)) (distL′ x a b) ∙ cast+ (right-grade m n) (x *A a) (x *A b)
  cross+ : ∀ m n (x y : Op m) (b : Op n) → cross m n (x +A y) b ≡ cross m n x b +A cross m n y b
  cross+ zero n x y b = sym (Space.unit (opSpace (down n)) zeroOp)
  cross+ (suc zero) n x y b = sym (Space.unit (opSpace (down (suc n))) zeroOp)
  cross+ (suc (suc m)) zero x y b = sym (Space.unit (opSpace (down (suc (suc m) + 0))) zeroOp)
  cross+ (suc (suc m)) (suc n) x y b = cong (subst Op (cross-grade m n))
    (cong (_*A derivative b) (d²+ x y) ∙ distR′ (derivative (derivative x)) (derivative (derivative y)) (derivative b))
    ∙ cast+ (cross-grade m n) (derivative (derivative x) *A derivative b) (derivative (derivative y) *A derivative b)
  cross+R : ∀ m n (x : Op m) (a b : Op n) → cross m n x (a +A b) ≡ cross m n x a +A cross m n x b
  cross+R zero n x a b = sym (Space.unit (opSpace (down n)) zeroOp)
  cross+R (suc zero) n x a b = sym (Space.unit (opSpace (down (suc n))) zeroOp)
  cross+R (suc (suc m)) zero x a b = sym (Space.unit (opSpace (down (suc (suc m) + 0))) zeroOp)
  cross+R (suc (suc m)) (suc n) x a b = cong (subst Op (cross-grade m n))
    (cong (derivative (derivative x) *A_) (d+ a b) ∙ distL′ (derivative (derivative x)) (derivative a) (derivative b))
    ∙ cast+ (cross-grade m n) (derivative (derivative x) *A derivative a) (derivative (derivative x) *A derivative b)
  shuffle : ∀ {n} (a b c d e f : Op n) → ((a +A d) +A (b +A e)) +A (c +A f) ≡ ((a +A b) +A c) +A ((d +A e) +A f)
  shuffle {n} a b c d e f = Solve.solve (opSpace n) (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])
    (((v₀ ⊕e v₃) ⊕e (v₁ ⊕e v₄)) ⊕e (v₂ ⊕e v₅)) (((v₀ ⊕e v₁) ⊕e v₂) ⊕e ((v₃ ⊕e v₄) ⊕e v₅)) refl
    where
    v₀ = var fz
    v₁ = var (fs fz)
    v₂ = var (fs (fs fz))
    v₃ = var (fs (fs (fs fz)))
    v₄ = var (fs (fs (fs (fs fz))))
    v₅ = var (fs (fs (fs (fs (fs fz)))))

combine+ : ∀ m n (x y : Op m) ex ey (b : Op n) eb
  → combine m n (x +A y) (ex +A ey) b eb ≡ combine m n x ex b eb +A combine m n y ey b eb
combine+ m n x y ex ey b eb = cong₂ _+A_ (cong₂ _+A_ (left+ m n ex ey b) (cross+ m n x y b)) (right+ m n x y eb)
  ∙ shuffle (left m n ex b) (cross m n x b) (right m n x eb) (left m n ey b) (cross m n y b) (right m n y eb)
combine+R : ∀ m n (x : Op m) ex (a b : Op n) ea eb
  → combine m n x ex (a +A b) (ea +A eb) ≡ combine m n x ex a ea +A combine m n x ex b eb
combine+R m n x ex a b ea eb = cong₂ _+A_ (cong₂ _+A_ (left+R m n ex a b) (cross+R m n x a b)) (right+R m n x ea eb)
  ∙ shuffle (left m n ex a) (cross m n x a) (right m n x ea) (left m n ex b) (cross m n x b) (right m n x eb)

Associative : Type
Associative = ∀ {h i j} (a : Raw h) (b : Raw i) (c : Raw j) →
  tag (ε (mul a (mul b c))) ≡ tag (ε (mul (mul a b) c))
Adem : Type
Adem = ∀ a b → 0 < a → a < b + b → ε (mul (sq a) (sq b)) ≡ ε (ademRhs a b)

private
  oneL : ∀ {n} (a : Op n) → Sq 0 *A a ≡ a
  oneL = Q.elimProp (λ _ → Q.squash/ _ _) λ a → Q.eq/ _ _ (unitL a)
  oneR : ∀ {n} (a : Op n) → tag (a *A Sq 0) ≡ tag a
  oneR {n} a = sym (cast (+-zero n) (a *A Sq 0)) ∙ cong tag
    (Q.elimProp {P = λ a → subst Op (+-zero n) (a *A Sq 0) ≡ a} (λ _ → Q.squash/ _ _) (λ a →
      substCommSlice Raw Op (λ _ → rep) (+-zero n) (mul a (sq 0)) ∙ Q.eq/ _ _ (unitR a)) a)
  unit-left : ∀ {n} (a : Raw n) → ε (mul (sq 0) a) ≡ ε a
  unit-left {zero} a = zeros3 0 ∙ sym (small a (≤-suc (≤-suc ≤-refl)))
  unit-left {suc zero} a = zeros3 0 ∙ sym (small a (≤-suc ≤-refl))
  unit-left {suc (suc zero)} a = zeros3 0 ∙ sym (small a ≤-refl)
  unit-left {suc (suc (suc n))} a = cong (_+A right 0 (suc (suc (suc n))) (Sq 0) (ε a)) (Space.unit (opSpace n) zeroOp)
    ∙ Space.unit (opSpace n) (right 0 (suc (suc (suc n))) (Sq 0) (ε a))
    ∙ untag (cast (right-grade 0 n) (Sq 0 *A ε a) ∙ cong tag (oneL (ε a)))
  unit-right : ∀ {n} (a : Raw n) → ε (subst Raw (+-zero n) (mul a (sq 0))) ≡ ε a
  unit-right {zero} a = untag (ε-cast (+-zero 0) (mul a (sq 0)) ∙ cong tag (zeros3 0 ∙ sym (small a (≤-suc (≤-suc ≤-refl)))))
  unit-right {suc zero} a = untag (ε-cast (+-zero 1) (mul a (sq 0)) ∙ cong tag (zeros3 0 ∙ sym (small a (≤-suc ≤-refl))))
  unit-right {suc (suc zero)} a = untag (ε-cast (+-zero 2) (mul a (sq 0)) ∙ cong tag (zeros3 0 ∙ sym (small a ≤-refl)))
  unit-right {suc (suc (suc n))} a = untag (ε-cast (+-zero (suc (suc (suc n)))) (mul a (sq 0))
    ∙ cong tag (Space.runit (opSpace (n + 0)) (ε a *A Sq 0 +A zeroOp) ∙ Space.runit (opSpace (n + 0)) (ε a *A Sq 0)) ∙ oneR (ε a))

respects : Associative → Adem → ∀ {n} (a b : Raw n) → Edge a b → ε a ≡ ε b
respects assoc rows _ _ (plusL {t = t} e) = cong (_+A ε t) (respects assoc rows _ _ e)
respects assoc rows _ _ (plusR {t = t} e) = cong (ε t +A_) (respects assoc rows _ _ e)
respects assoc rows _ _ (multL {m} {n} {x} {y} {t} e) =
  cong₂ (λ a ea → combine m n a ea Q.[ t ] (ε t)) (Q.eq/ x y e) (respects assoc rows _ _ e)
respects assoc rows _ _ (multR {m} {n} {t} {x} {y} e) =
  cong₂ (λ a ea → combine m n Q.[ t ] (ε t) a ea) (Q.eq/ x y e) (respects assoc rows _ _ e)
respects assoc rows {n} _ _ (aAssoc a b c) = Space.assoc (opSpace (down n)) (ε a) (ε b) (ε c)
respects assoc rows {n} _ _ (aComm a b) = Space.comm (opSpace (down n)) (ε a) (ε b)
respects assoc rows {n} _ _ (aUnit a) = Space.unit (opSpace (down n)) (ε a)
respects assoc rows {n} _ _ (char2 a) = Space.double (opSpace (down n)) (ε a)
respects assoc rows _ _ (mAssoc {h} {i} {j} a b c) = untag (ε-cast (+-assoc h i j) (mul a (mul b c)) ∙ assoc a b c)
respects assoc rows _ _ (unitL a) = unit-left a
respects assoc rows _ _ (unitR a) = unit-right a
respects assoc rows _ _ (distL {m} {n} a b c) = combine+R m n Q.[ a ] (ε a) Q.[ b ] Q.[ c ] (ε b) (ε c)
respects assoc rows _ _ (distR {m} {n} a b c) = combine+ m n Q.[ a ] Q.[ b ] (ε a) (ε b) Q.[ c ] (ε c)
respects assoc rows _ _ (Hopf.AdemPresentation.adem a b p q) = rows a b p q

module Descend (assoc : Associative) (rows : Adem) where
  coefficient : ∀ {n} → Op n → Op (down n)
  coefficient = Q.rec Q.squash/ ε (respects assoc rows)
  coefficient-product : ∀ m n (a : Op m) (b : Op n)
    → coefficient (a *A b) ≡ combine m n a (coefficient a) b (coefficient b)
  coefficient-product m n = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ _ _ → refl)
  coefficient-cast : ∀ {m n} (p : m ≡ n) (a : Op m) → tag (coefficient (subst Op p a)) ≡ tag (coefficient a)
  coefficient-cast p a = sym (cong tag (substCommSlice Op (λ n → Op (down n)) (λ _ → coefficient) p a)) ∙ cast (cong down p) (coefficient a)
