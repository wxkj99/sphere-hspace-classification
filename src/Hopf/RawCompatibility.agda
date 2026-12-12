{-# OPTIONS --safe #-}
module Hopf.RawCompatibility where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm; +-assoc; isSetℕ)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤Dec)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (H)
open import LW.AdemRows using (doubleH)
open import LW.StableOperation using (Sq∙)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
import LW.StableAdditive as LWAdd
import Hopf.AdemPresentation as A
import Hopf.LocalSquares as Local
open import Hopf.ZerothSquare using (sq-unit)

private
  zeroH : ∀ {X : Type} n → H n X
  zeroH n = E.0ₕ n {G = ℤ/2}
  plus : ∀ {X : Type} n → H n X → H n X → H n X
  plus n = E._+ₕ_ {n = n} {G = ℤ/2}
  onClass : ∀ {X : Type} m n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n → H m X → H n X
  onClass m n F = ST.map (λ f x → F .fst (f x))
  align : ∀ m i j → (m + j) + i ≡ m + (i + j)
  align m i j = sym (+-assoc m j i) ∙ cong (m +_) (+-comm j i)

-- Use the same recursion as Secondary, with no assumption on the Adem quotient.
eval : ∀ {X : Type} {r} m → A.Raw r → H m X → H (m + r) X
eval {r = r} m A.nul x = zeroH (m + r)
eval m (A.sq r) x = onClass m (m + r) (Local.pointedSquare r m) x
eval {r = r} m (A.add a b) x = plus (m + r) (eval m a x) (eval m b x)
eval {X} m (A.mul {i} {j} a b) x = subst (λ n → H n X) (align m i j) (eval (m + j) a (eval m b x))

private
  opaque
    unfolding Local.pointedSquare
    outside : ∀ r m → ¬ (r ≤ m) → Local.pointedSquare r m ≡ ((λ _ → 0ₖ {G = ℤ/2} (m + r)) , refl)
    outside r m not≤ with ≤Dec r m
    ... | yes le = Empty.rec (not≤ le)
    ... | no _ = refl

  square-add : ∀ {X : Type} m r (x y : H m X) → eval m (A.sq r) (plus m x y) ≡ plus (m + r) (eval m (A.sq r) x) (eval m (A.sq r) y)
  square-add {X} m r x y with ≤Dec r m
  ... | yes le = transport (p ∙ cong (Add (m + r)) (sym (Local.pointedSquare-in-range r m le)))
                            (LWAdd.additive SqH-zero-deg1 m r le x y)
    where
    Add : (n : ℕ) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n → Type
    Add n f = onClass m n f (plus m x y) ≡ plus n (onClass m n f x) (onClass m n f y)
    e = +'≡+ r m ∙ +-comm r m
    p : Add (r +' m) (Sq∙ m r le) ≡ Add (m + r) (subst (λ n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n) e (Sq∙ m r le))
    p t = Add (e t) (subst-filler (λ n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n) e (Sq∙ m r le) t)
  ... | no nle = transport (cong Add (sym (outside r m nle)))
    (const-zero (plus m x y) ∙ sym (cong₂ (plus d) (const-zero x) (const-zero y) ∙ E.lUnitₕ d {G = ℤ/2} (zeroH d)))
    where
    d = m + r
    zz : EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d
    zz = (λ _ → 0ₖ {G = ℤ/2} d) , refl
    Add : EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d → Type
    Add f = onClass m d f (plus m x y) ≡ plus d (onClass m d f x) (onClass m d f y)
    const-zero : (v : H m X) → onClass m d zz v ≡ zeroH d
    const-zero = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  cast-plus : ∀ {X : Type} {i j} (p : i ≡ j) (a b : H i X) → subst (λ n → H n X) p (plus i a b) ≡ plus j (subst (λ n → H n X) p a) (subst (λ n → H n X) p b)
  cast-plus {X} p a b = fromPathP (λ t → plus (p t) (subst-filler (λ n → H n X) p a t) (subst-filler (λ n → H n X) p b t))

  shuffle : ∀ {X : Type} n (a b c d : H n X) → plus n (plus n a b) (plus n c d) ≡ plus n (plus n a c) (plus n b d)
  shuffle n a b c d = sym (assoc a b (plus n c d)) ∙ cong (plus n a)
    (assoc b c d ∙ cong (λ v → plus n v d) (E.commₕ n {G = ℤ/2} b c) ∙ sym (assoc c b d)) ∙ assoc a c (plus n b d)
    where assoc = E.assocₕ n {G = ℤ/2}

additive : ∀ {X : Type} {r} m (a : A.Raw r) (x y : H m X) → eval m a (plus m x y) ≡ plus (m + r) (eval m a x) (eval m a y)
additive {r = r} m A.nul x y = sym (E.lUnitₕ (m + r) {G = ℤ/2} (zeroH (m + r)))
additive m (A.sq r) x y = square-add m r x y
additive {r = r} m (A.add a b) x y = cong₂ (plus (m + r)) (additive m a x y) (additive m b x y)
  ∙ shuffle (m + r) (eval m a x) (eval m a y) (eval m b x) (eval m b y)
additive {X} m (A.mul {i} {j} a b) x y = cong (subst (λ n → H n X) (align m i j))
  (cong (eval (m + j) a) (additive m b x y) ∙ additive (m + j) a (eval m b x) (eval m b y))
  ∙ cast-plus (align m i j) (eval (m + j) a (eval m b x)) (eval (m + j) a (eval m b y))

SqUnit : Type₁
SqUnit = {X : Type} (m : ℕ) (x : H m X) → subst (λ n → H n X) (+-zero m) (eval m (A.sq 0) x) ≡ x

GeometricAdem : Type₁
GeometricAdem = {X : Type} (m a b : ℕ) → 0 < a → a < b + b → (x : H m X)
              → eval m (A.mul (A.sq a) (A.sq b)) x ≡ eval m (A.ademRhs a b) x

-- Compare compositions in the total space of degrees. All paths between
-- fixed natural-number degrees agree, so returning to a fiber loses nothing.
private module Total (X : Type) where
  T = Σ ℕ (λ n → H n X)
  tag : ∀ n → H n X → T
  tag n x = n , x
  inj : ∀ n {x y : H n X} → tag n x ≡ tag n y → x ≡ y
  inj n {x} {y} e = subst (λ p → PathP (λ i → H (p i) X) x y) (isSetℕ n n (cong fst e) refl) (congSnd e)
    where
    congSnd : ∀ {u v : T} (p : u ≡ v) → PathP (λ i → H (p i .fst) X) (u .snd) (v .snd)
    congSnd p i = p i .snd
  run : ∀ {r} → A.Raw r → T → T
  run {r} a (m , x) = tag (m + r) (eval m a x)
  cast : ∀ {i j} (p : i ≡ j) (a : H i X) → tag j (subst (λ n → H n X) p a) ≡ tag i a
  cast p a t = tag (p (~ t)) (subst-filler (λ n → H n X) p a (~ t))
  opCast : ∀ {i j} (p : i ≡ j) (a : A.Raw i) (w : T) → run (subst A.Raw p a) w ≡ run a w
  opCast p a w t = run (subst-filler A.Raw p a (~ t)) w
  compose : ∀ {i j} (a : A.Raw i) (b : A.Raw j) (w : T) → run (A.mul a b) w ≡ run a (run b w)
  compose {i} {j} a b (m , x) = cast (align m i j) (eval (m + j) a (eval m b x))
  unit : SqUnit → (w : T) → run (A.sq 0) w ≡ w
  unit e (m , x) = sym (cast (+-zero m) (eval m (A.sq 0) x)) ∙ cong (tag m) (e m x)

respects : SqUnit → GeometricAdem → ∀ {X : Type} m r (x : H m X) (a b : A.Raw r) → A.Edge a b → eval m a x ≡ eval m b x
respects one adem m r x _ _ (A.plusL {t = t} e) = cong (λ v → plus (m + r) v (eval m t x)) (respects one adem m r x _ _ e)
respects one adem m r x _ _ (A.plusR {t = t} e) = cong (plus (m + r) (eval m t x)) (respects one adem m r x _ _ e)
respects one adem {X} m _ x _ _ (A.multL {m = i} {n = j} {t = t} e) = cong (subst (λ n → H n X) (align m i j)) (respects one adem (m + j) i (eval m t x) _ _ e)
respects one adem {X} m _ x _ _ (A.multR {m = i} {n = j} {t = t} e) = cong (subst (λ n → H n X) (align m i j)) (cong (eval (m + j) t) (respects one adem m j x _ _ e))
respects one adem m r x _ _ (A.aAssoc a b c) = E.assocₕ (m + r) {G = ℤ/2} (eval m a x) (eval m b x) (eval m c x)
respects one adem m r x _ _ (A.aComm a b) = E.commₕ (m + r) {G = ℤ/2} (eval m a x) (eval m b x)
respects one adem m r x _ _ (A.aUnit a) = E.lUnitₕ (m + r) {G = ℤ/2} (eval m a x)
respects one adem m r x _ _ (A.char2 a) = doubleH (m + r) (eval m a x)
respects one adem {X} m _ x _ _ (A.mAssoc {h} {i} {j} a b c) = inj _
  (opCast (+-assoc h i j) (A.mul a (A.mul b c)) w ∙ compose a (A.mul b c) w ∙ cong (run a) (compose b c w)
   ∙ sym (compose a b (run c w)) ∙ sym (compose (A.mul a b) c w))
  where
  open Total X
  w = tag m x
respects one adem {X} m r x _ _ (A.unitL a) = inj (m + r) (compose (A.sq 0) a w ∙ unit one (run a w))
  where
  open Total X
  w = tag m x
respects one adem {X} m r x _ _ (A.unitR a) = inj (m + r)
  (opCast (+-zero r) (A.mul a (A.sq 0)) w ∙ compose a (A.sq 0) w ∙ cong (run a) (unit one w))
  where
  open Total X
  w = tag m x
respects one adem {X} m _ v _ _ (A.distL {i} {j} a b c) = cong (subst (λ n → H n X) (align m i j))
  (additive (m + j) a (eval m b v) (eval m c v)) ∙ cast-plus (align m i j) (eval (m + j) a (eval m b v)) (eval (m + j) a (eval m c v))
respects one adem m _ v _ _ (A.distR {i} {j} a b c) = cast-plus (align m i j) (eval (m + j) a (eval m c v)) (eval (m + j) b (eval m c v))
respects one adem m _ x _ _ (A.adem a b p q) = adem m a b p q x

-- Thus descending through the whole set quotient requires only the
-- actual geometric Adem family; unit and every other law are proved.
respects-from-Adem : GeometricAdem → ∀ {X : Type} m r (x : H m X) (a b : A.Raw r) → A.Edge a b → eval m a x ≡ eval m b x
respects-from-Adem = respects sq-unit
