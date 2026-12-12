{-# OPTIONS --safe #-}
module Hopf.SquareOneDerivative where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-zero; +-suc; +-assoc; isSetℕ; discreteℕ)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.RelationGenerationCore using (annihL; annihR)

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]
  assocP : ∀ {i j k} (a : Op i) (b : Op j) (c : Op k)
       → subst Op (+-assoc i j k) (a *A (b *A c)) ≡ (a *A b) *A c
  assocP {i} {j} {k} = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c →
    substCommSlice Raw Op (λ _ → rep) (+-assoc i j k) (mul a (mul b c)) ∙ Q.eq/ _ _ (mAssoc a b c)
  distL′ : ∀ {m n} (a : Op m) (b c : Op n) → a *A (b +A c) ≡ a *A b +A a *A c
  distL′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (distL a b c)
  distR′ : ∀ {m n} (a b : Op m) (c : Op n) → (a +A b) *A c ≡ a *A c +A b *A c
  distR′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (distR a b c)
  oneL : ∀ {n} (x : Op n) → Sq 0 *A x ≡ x
  oneL = Q.elimProp (λ _ → Q.squash/ _ _) λ a → Q.eq/ _ _ (unitL a)
  oneR : ∀ {n} (x : Op n) → subst Op (+-zero n) (x *A Sq 0) ≡ x
  oneR {n} = Q.elimProp (λ _ → Q.squash/ _ _) λ a → substCommSlice Raw Op (λ _ → rep) (+-zero n) (mul a (sq 0)) ∙ Q.eq/ _ _ (unitR a)
  cast+ : ∀ {m n} (p : m ≡ n) (x y : Op m) → subst Op p (x +A y) ≡ subst Op p x +A subst Op p y
  cast+ p x y = fromPathP (λ i → subst-filler Op p x i +A subst-filler Op p y i)
  cast0 : ∀ {m n} (p : m ≡ n) → subst Op p zeroOp ≡ zeroOp
  cast0 p = fromPathP (λ i → zeroOp {p i})

-- The heterogeneous algebra makes degree casts explicit only at the
-- boundary of a calculation.
T = Σ ℕ Op
tag : ∀ {n} → Op n → T
tag {n} x = n , x

cast : ∀ {m n} (p : m ≡ n) (x : Op m) → tag (subst Op p x) ≡ tag x
cast p x i = p (~ i) , subst-filler Op p x (~ i)

untag : ∀ {n} {x y : Op n} → tag x ≡ tag y → x ≡ y
untag {n} {x} {y} p = subst (λ q → PathP (λ i → Op (q i)) x y) (isSetℕ n n (cong fst p) refl) (λ i → p i .snd)

times : T → T → T
times (m , x) (n , y) = tag (x *A y)
plus : T → T → T
plus (m , x) (n , y) with discreteℕ n m
... | yes p = tag (x +A subst Op p y)
... | no _ = m , zeroOp

plus-tag : ∀ {n} (x y : Op n) → plus (tag x) (tag y) ≡ tag (x +A y)
plus-tag {n} x y with discreteℕ n n
... | yes p = cong (λ v → tag (x +A v)) (cong (λ q → subst Op q y) (isSetℕ _ _ p refl) ∙ substRefl {B = Op} y)
... | no miss = E.rec (miss refl)

sum-path : ∀ {m n} (a b : Op m) (c d : Op n) → tag a ≡ tag c → tag b ≡ tag d → tag (a +A b) ≡ tag (c +A d)
sum-path a b c d p q = sym (plus-tag a b) ∙ cong₂ plus p q ∙ plus-tag c d

assocT : ∀ {i j k} (a : Op i) (b : Op j) (c : Op k) → tag (a *A (b *A c)) ≡ tag ((a *A b) *A c)
assocT {i} {j} {k} a b c = sym (cast (+-assoc i j k) (a *A (b *A c))) ∙ cong tag (assocP a b c)

combine : ∀ m n → Op m → Op (predℕ m) → Op n → Op (predℕ n) → Op (predℕ (m + n))
combine 0 0 x dx y dy = zeroOp
combine 0 (suc n) x dx y dy = x *A dy
combine (suc m) 0 x dx y dy = dx *A y
combine (suc m) (suc n) x dx y dy = dx *A y +A subst Op (sym (+-suc m n)) (x *A dy)

δ : ∀ {n} → Raw n → Op (predℕ n)
δ nul = zeroOp
δ (sq 0) = zeroOp
δ (sq (suc n)) = Sq n
δ (add a b) = δ a +A δ b
δ (mul {m} {n} a b) = combine m n rep[a] (δ a) Q.[ b ] (δ b)
  where rep[a] = Q.[ a ]

δzero : ∀ {n} (a : Raw n) → n ≡ zero → δ a ≡ zeroOp
δzero nul e = refl
δzero (sq zero) e = refl
δzero (sq (suc n)) e = E.rec (Cubical.Data.Nat.snotz e)
δzero {n} (add a b) e = cong₂ _+A_ (δzero a e) (δzero b e) ∙ Space.unit (opSpace (predℕ n)) zeroOp
δzero (mul {zero} {zero} a b) e = refl
δzero (mul {zero} {suc n} a b) e = E.rec (Cubical.Data.Nat.snotz e)
δzero (mul {suc m} {n} a b) e = E.rec (Cubical.Data.Nat.snotz e)

δ-cast : ∀ {m n} (p : m ≡ n) (a : Raw m) → tag (δ (subst Raw p a)) ≡ tag (δ a)
δ-cast p a = sym (cong tag (substCommSlice Raw (λ n → Op (predℕ n)) (λ _ → δ) p a))
  ∙ cast (cong predℕ p) (δ a)

δadd : ∀ m n (x x′ : Op m) dx dx′ (y : Op n) dy → combine m n (x +A x′) (dx +A dx′) y dy ≡ combine m n x dx y dy +A combine m n x′ dx′ y dy
δadd 0 0 x x′ dx dx′ y dy = sym (Space.unit (opSpace 0) zeroOp)
δadd 0 (suc n) x x′ dx dx′ y dy = distR′ x x′ dy
δadd (suc m) 0 x x′ dx dx′ y dy = distR′ dx dx′ y
δadd (suc m) (suc n) x x′ dx dx′ y dy = cong₂ _+A_ (distR′ dx dx′ y)
  (cong (subst Op (sym (+-suc m n))) (distR′ x x′ dy) ∙ cast+ (sym (+-suc m n)) (x *A dy) (x′ *A dy)) ∙ shuffle a b c d
  where
  a = dx *A y
  b = dx′ *A y
  c = subst Op (sym (+-suc m n)) (x *A dy)
  d = subst Op (sym (+-suc m n)) (x′ *A dy)
  open Space (opSpace (m + suc n))
  shuffle : ∀ a b c d → (a +A b) +A (c +A d) ≡ (a +A c) +A (b +A d)
  shuffle a b c d = sym (assoc a b (c +A d)) ∙ cong (a +A_) (exchange b c d) ∙ assoc a c (b +A d)

δaddR : ∀ m n (x : Op m) dx (y y′ : Op n) dy dy′ → combine m n x dx (y +A y′) (dy +A dy′) ≡ combine m n x dx y dy +A combine m n x dx y′ dy′
δaddR 0 0 x dx y y′ dy dy′ = sym (Space.unit (opSpace 0) zeroOp)
δaddR 0 (suc n) x dx y y′ dy dy′ = distL′ x dy dy′
δaddR (suc m) 0 x dx y y′ dy dy′ = distL′ dx y y′
δaddR (suc m) (suc n) x dx y y′ dy dy′ = cong₂ _+A_ (distL′ dx y y′)
  (cong (subst Op (sym (+-suc m n))) (distL′ x dy dy′) ∙ cast+ (sym (+-suc m n)) (x *A dy) (x *A dy′)) ∙ shuffle a b c d
  where
  a = dx *A y
  b = dx *A y′
  c = subst Op (sym (+-suc m n)) (x *A dy)
  d = subst Op (sym (+-suc m n)) (x *A dy′)
  open Space (opSpace (m + suc n))
  shuffle : ∀ a b c d → (a +A b) +A (c +A d) ≡ (a +A c) +A (b +A d)
  shuffle a b c d = sym (assoc a b (c +A d)) ∙ cong (a +A_) (exchange b c d) ∙ assoc a c (b +A d)

positive : ∀ m n (x : Op (suc m)) dx (y : Op (suc n)) dy → tag (combine (suc m) (suc n) x dx y dy)
    ≡ plus (times (tag dx) (tag y)) (times (tag x) (tag dy))
positive m n x dx y dy = sym (plus-tag (dx *A y) (subst Op (sym (+-suc m n)) (x *A dy)))
  ∙ cong (plus (tag (dx *A y))) (cast (sym (+-suc m n)) (x *A dy))

distribL : (a b c : T) → fst b ≡ fst c → times a (plus b c) ≡ plus (times a b) (times a c)
distribL (i , a) (j , b) (k , c) eq = Cubical.Foundations.Prelude.J
  (λ k eq → (c : Op k) → times (tag a) (plus (tag b) (tag c)) ≡ plus (tag (a *A b)) (tag (a *A c)))
  (λ c → cong (times (tag a)) (plus-tag b c) ∙ cong tag (distL′ a b c) ∙ sym (plus-tag (a *A b) (a *A c))) eq c

distribR : (a b c : T) → fst a ≡ fst b → times (plus a b) c ≡ plus (times a c) (times b c)
distribR (i , a) (j , b) (k , c) eq = Cubical.Foundations.Prelude.J
  (λ j eq → (b : Op j) → times (plus (tag a) (tag b)) (tag c) ≡ plus (tag (a *A c)) (tag (b *A c)))
  (λ b → cong (λ z → times z (tag c)) (plus-tag a b) ∙ cong tag (distR′ a b c) ∙ sym (plus-tag (a *A c) (b *A c))) eq b

assocPlus : (a b c : T) → fst a ≡ fst b → fst b ≡ fst c → plus a (plus b c) ≡ plus (plus a b) c
assocPlus (i , a) (j , b) (k , c) p q = Cubical.Foundations.Prelude.J
  (λ j p → (b : Op j) (k : ℕ) (c : Op k) → j ≡ k → plus (tag a) (plus (tag b) (tag c)) ≡ plus (plus (tag a) (tag b)) (tag c))
  (λ b k c q → Cubical.Foundations.Prelude.J
    (λ k q → (c : Op k) → plus (tag a) (plus (tag b) (tag c)) ≡ plus (plus (tag a) (tag b)) (tag c))
    (λ c → cong (plus (tag a)) (plus-tag b c) ∙ plus-tag a (b +A c) ∙ cong tag (Space.assoc (opSpace i) a b c)
      ∙ sym (plus-tag (a +A b) c) ∙ cong (λ z → plus z (tag c)) (sym (plus-tag a b))) q c) p b k c q

δassoc : ∀ m n p (x : Op m) dx (y : Op n) dy (z : Op p) dz →
  tag (combine m (n + p) x dx (y *A z) (combine n p y dy z dz))
    ≡ tag (combine (m + n) p (x *A y) (combine m n x dx y dy) z dz)
δassoc zero zero zero x dx y dy z dz = refl
δassoc zero zero (suc p) x dx y dy z dz = assocT x y dz
δassoc zero (suc n) zero x dx y dy z dz = assocT x dy z
δassoc (suc m) zero zero x dx y dy z dz = assocT dx y z
δassoc zero (suc n) (suc p) x dx y dy z dz =
  cong (times (tag x)) (positive n p y dy z dz) ∙ distribL (tag x) (tag (dy *A z)) (tag (y *A dz)) (+-suc n p)
  ∙ cong₂ plus (assocT x dy z) (assocT x y dz) ∙ sym (positive n p (x *A y) (x *A dy) z dz)
δassoc (suc m) zero (suc p) x dx y dy z dz =
  positive m p x dx (y *A z) (y *A dz) ∙ cong₂ plus (assocT dx y z) (assocT x y dz)
  ∙ sym (positive (m + 0) p (x *A y) (dx *A y) z dz)
δassoc (suc m) (suc n) zero x dx y dy z dz =
  positive m (n + 0) x dx (y *A z) (dy *A z) ∙ cong₂ plus (assocT dx y z) (assocT x dy z)
  ∙ sym (distribR (tag (dx *A y)) (tag (x *A dy)) (tag z) (+-suc m n))
  ∙ cong (λ a → times a (tag z)) (sym (positive m n x dx y dy))
δassoc (suc m) (suc n) (suc p) x dx y dy z dz =
  positive m (n + suc p) x dx (y *A z) (combine (suc n) (suc p) y dy z dz)
  ∙ cong (plus (tag (dx *A (y *A z)))) (cong (times (tag x)) (positive n p y dy z dz)
    ∙ distribL (tag x) (tag (dy *A z)) (tag (y *A dz)) (+-suc n p))
  ∙ assocPlus (tag (dx *A (y *A z))) (tag (x *A (dy *A z))) (tag (x *A (y *A dz)))
      (+-suc m (n + suc p)) (cong (λ z → suc m + z) (+-suc n p))
  ∙ cong₂ plus (cong₂ plus (assocT dx y z) (assocT x dy z)) (assocT x y dz)
  ∙ cong (λ v → plus v (tag ((x *A y) *A dz)))
    (sym (distribR (tag (dx *A y)) (tag (x *A dy)) (tag z) (+-suc m n))
      ∙ cong (λ a → times a (tag z)) (sym (positive m n x dx y dy)))
  ∙ sym (positive (m + suc n) p (x *A y) (combine (suc m) (suc n) x dx y dy) z dz)

AdemD : Type
AdemD = ∀ a b → 0 < a → a < b + b → δ (mul (sq a) (sq b)) ≡ δ (ademRhs a b)

respects : AdemD → ∀ {n} (a b : Raw n) → Edge a b → δ a ≡ δ b
respects ademD _ _ (plusL {t = t} e) = cong (_+A δ t) (respects ademD _ _ e)
respects ademD _ _ (plusR {t = t} e) = cong (δ t +A_) (respects ademD _ _ e)
respects ademD _ _ (multL {m} {n} {x} {y} {t} e) =
  cong₂ (λ a b → combine m n a b Q.[ t ] (δ t)) (Q.eq/ x y e) (respects ademD _ _ e)
respects ademD _ _ (multR {m} {n} {t} {x} {y} e) =
  cong₂ (λ a b → combine m n Q.[ t ] (δ t) a b) (Q.eq/ x y e) (respects ademD _ _ e)
respects ademD {n} _ _ (aAssoc a b c) = Space.assoc (opSpace (predℕ n)) (δ a) (δ b) (δ c)
respects ademD {n} _ _ (aComm a b) = Space.comm (opSpace (predℕ n)) (δ a) (δ b)
respects ademD {n} _ _ (aUnit a) = Space.unit (opSpace (predℕ n)) (δ a)
respects ademD {n} _ _ (char2 a) = Space.double (opSpace (predℕ n)) (δ a)
respects ademD _ _ (mAssoc {h} {i} {j} a b c) = untag
  (δ-cast (+-assoc h i j) (mul a (mul b c)) ∙ δassoc h i j Q.[ a ] (δ a) Q.[ b ] (δ b) Q.[ c ] (δ c))
respects ademD _ _ (unitL {zero} a) = sym (δzero a refl)
respects ademD _ _ (unitL {suc n} a) = oneL (δ a)
respects ademD _ _ (unitR {zero} a) = untag (δ-cast refl (mul a (sq 0)) ∙ cong tag (sym (δzero a refl)))
respects ademD _ _ (unitR {suc n} a) = untag (δ-cast (+-zero (suc n)) (mul a (sq 0))
  ∙ sym (cast (+-zero n) (δ a *A Sq 0)) ∙ cong tag (oneR (δ a)))
respects ademD _ _ (distL {m} {n} a b c) = δaddR m n Q.[ a ] (δ a) Q.[ b ] Q.[ c ] (δ b) (δ c)
respects ademD _ _ (distR {m} {n} a b c) = δadd m n Q.[ a ] Q.[ b ] (δ a) (δ b) Q.[ c ] (δ c)
respects ademD _ _ (adem a b p q) = ademD a b p q

module Descent (ademD : AdemD) where
  derivative : ∀ {n} → Op n → Op (predℕ n)
  derivative = Q.rec Q.squash/ δ (respects ademD)

  deriv-prod : ∀ m n (x : Op m) (y : Op n) → derivative (x *A y) ≡ combine m n x (derivative x) y (derivative y)
  deriv-prod m n = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ _ _ → refl)

  kernel : ∀ n (x : Op (suc n)) → x *A Sq 1 ≡ zeroOp
    → subst Op (Cubical.Data.Nat.+-comm n 1) (derivative x *A Sq 1) ≡ x
  kernel n x e = Space.recover (opSpace (suc n)) y x (sym eq ∙ cong (subst Op degree)
    (sym (deriv-prod (suc n) 1 x (Sq 1)) ∙ cong derivative e) ∙ cast0 degree)
    where
    degree = Cubical.Data.Nat.+-comm n 1
    y = subst Op degree (derivative x *A Sq 1)
    eq : subst Op degree (combine (suc n) 1 x (derivative x) (Sq 1) (Sq 0)) ≡ y +A x
    eq = untag (cast degree (combine (suc n) 1 x (derivative x) (Sq 1) (Sq 0)) ∙ positive n 0 x (derivative x) (Sq 1) (Sq 0)
      ∙ cong₂ plus (sym (cast degree (derivative x *A Sq 1)))
        (sym (cast (+-zero (suc n)) (x *A Sq 0)) ∙ cong tag (oneR x)) ∙ plus-tag y x)
