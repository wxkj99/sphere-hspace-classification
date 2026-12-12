{-# OPTIONS --safe #-}
module Hopf.BarSplitting where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ; +-assoc; inj-+m)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinOrdUnit; EquivPresIsFinOrd; isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinOrd×)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Relation.Nullary using (Dec; Discrete; yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Hopf.Dimensions using (pow2)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.ExpansionCoordinates using (boundary-zero; boundary-plus; boundary-singleton; singleton)
import Hopf.LowIdeal as I
open import Hopf.BarSplittingLinear

opSpace : ℕ → Space
Space.C (opSpace q) = Op q
Space.z (opSpace q) = zeroOp
Space._⊞_ (opSpace q) = _+A_
Space.unit (opSpace q) = Q.elimProp (λ _ → Q.squash/ _ _) (λ x → Q.eq/ _ _ (aUnit x))
Space.comm (opSpace q) = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ x y → Q.eq/ _ _ (aComm x y))
Space.assoc (opSpace q) = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ x y z → Q.eq/ _ _ (aAssoc x y z))
Space.double (opSpace q) = Q.elimProp (λ _ → Q.squash/ _ _) (λ x → Q.eq/ _ _ (char2 x))

ΠSpace : (X : Type) → (X → Space) → Space
Space.C (ΠSpace X V) = (x : X) → Space.C (V x)
Space.z (ΠSpace X V) x = Space.z (V x)
Space._⊞_ (ΠSpace X V) a b x = Space._⊞_ (V x) (a x) (b x)
Space.unit (ΠSpace X V) a i x = Space.unit (V x) (a x) i
Space.comm (ΠSpace X V) a b i x = Space.comm (V x) (a x) (b x) i
Space.assoc (ΠSpace X V) a b c i x = Space.assoc (V x) (a x) (b x) (c x) i
Space.double (ΠSpace X V) a i x = Space.double (V x) (a x) i

Tab : ∀ j → (ℕ → Type) → Type
Tab j P = (l : ℕ) → l ≤ j → P l
TabSpace : ∀ j → (ℕ → Space) → Space
TabSpace j P = ΠSpace ℕ λ l → ΠSpace (l ≤ j) λ _ → P l
Slot : ℕ → ℕ → Space
Slot w q = ΠSpace ℕ λ d → ΠSpace (d + w ≡ q) λ _ → opSpace d
C₁ : ℕ → ℕ → Space
C₁ j q = TabSpace j λ l → Slot (pow2 l) q

propΠ-fin : ∀ {P : Type} {V : P → Type} → isProp P → Dec P → (∀ p → isFinOrd (V p)) → isFinOrd ((p : P) → V p)
propΠ-fin {P} {V} pr (no none) fin = EquivPresIsFinOrd (isoToEquiv (iso (λ _ p → E.rec (none p)) (λ _ → tt)
  (λ f → funExt (λ p → E.rec (none p))) (λ _ → refl))) isFinOrdUnit
propΠ-fin {P} {V} pr (yes p) fin = EquivPresIsFinOrd (isoToEquiv (iso (λ v q → subst V (pr p q) v) (λ f → f p)
  (λ f → funExt (λ q → fromPathP (cong f (pr p q))))
  (λ v → cong (λ e → subst V e v) (isProp→isSet pr _ _ _ refl) ∙ substRefl {B = V} v))) (fin p)

slot-fin : (ord : ∀ n → isFinOrd (Op n)) → ∀ w q → isFinOrd (Space.C (Slot w q))
slot-fin ord w q = EquivPresIsFinOrd (isoToEquiv (iso (λ f d p → f (d , p)) (λ f b → f (b .fst) (b .snd)) (λ f → refl) (λ f → refl)))
  (propΠ-fin {P = w ≤ q} {V = λ b → Op (b .fst)} isProp≤ (≤Dec w q) (λ b → ord (b .fst)))

tab-fin : ∀ j (P : ℕ → Type) → (∀ i → isFinOrd (P i)) → isFinOrd (Tab j P)
tab-fin zero P ord = EquivPresIsFinOrd (isoToEquiv (iso build (λ f → f 0 ≤-refl) sec (λ _ → refl))) (ord 0)
  where
  build : P 0 → Tab 0 P
  build x zero _ = x
  build x (suc i) h = E.rec (¬-<-zero h)
  sec : ∀ f → build (f 0 ≤-refl) ≡ f
  sec f = funExt λ { zero → funExt λ h → cong (f 0) (isProp≤ _ h) ; (suc i) → funExt λ h → E.rec (¬-<-zero h) }
tab-fin (suc j) P ord = EquivPresIsFinOrd (isoToEquiv (iso build readback sec ret))
  (isFinOrd× _ (ord 0) _ (tab-fin j (λ i → P (suc i)) (λ i → ord (suc i))))
  where
  Pair = P 0 × Tab j (λ i → P (suc i))
  build : Pair → Tab (suc j) P
  build x zero _ = x .fst
  build x (suc i) h = x .snd i (pred-≤-pred h)
  readback : Tab (suc j) P → Pair
  readback f = f 0 zero-≤ , λ i h → f (suc i) (suc-≤-suc h)
  sec : ∀ f → build (readback f) ≡ f
  sec f = funExt λ { zero → funExt λ h → cong (f 0) (isProp≤ _ h) ; (suc i) → funExt λ h → cong (f (suc i)) (isProp≤ _ h) }
  ret : ∀ x → readback (build x) ≡ x
  ret x i = x .fst , λ l h → x .snd l (isProp≤ (pred-≤-pred (suc-≤-suc h)) h i)

C₁-fin : (ord : ∀ n → isFinOrd (Op n)) → ∀ j q → isFinOrd (L j q)
C₁-fin ord j q = tab-fin j _ λ l → slot-fin ord (pow2 l) q

private
  distL′ : ∀ {k q} (a : Op k) (x y : Op q) → a *A (x +A y) ≡ (a *A x) +A (a *A y)
  distL′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a x y → Q.eq/ _ _ (distL a x y))
  annihR : ∀ {k} q (a : Op k) → a *A zeroOp {q} ≡ zeroOp
  annihR {k} q a = cong (a *A_) (sym (Space.double (opSpace q) zeroOp)) ∙ distL′ a zeroOp zeroOp ∙ Space.double (opSpace (k + q)) (a *A zeroOp {q})
  annihL : ∀ k {q} (a : Op q) → zeroOp {k} *A a ≡ zeroOp
  annihL k {q} a = cong (_*A a) (sym (Space.double (opSpace k) zeroOp)) ∙ distrib zeroOp zeroOp a ∙ Space.double (opSpace (k + q)) (zeroOp {k} *A a)
    where
    distrib : ∀ {d r} (x y : Op d) (z : Op r) → (x +A y) *A z ≡ (x *A z) +A (y *A z)
    distrib = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (distR a b c))

  T = Σ ℕ Op
  tag : ∀ {n} → Op n → T
  tag {n} x = n , x
  uncast : ∀ {m n} (p : m ≡ n) (x : Op m) → tag (subst Op p x) ≡ tag x
  uncast p x i = p (~ i) , subst-filler Op p x (~ i)
  untag : ∀ {n} {x y : Op n} → tag x ≡ tag y → x ≡ y
  untag {n} {x} {y} p = subst (λ h → PathP (λ i → Op (h i)) x y) (isSetℕ n n (cong fst p) refl) (λ i → p i .snd)
  times : T → T → T
  times (k , x) (q , y) = tag (x *A y)
  assocT : ∀ {k e w} (a : Op k) (b : Op e) (c : Op w) → tag ((a *A b) *A c) ≡ tag (a *A (b *A c))
  assocT {k} {e} {w} a b c = sym (cong tag (eq a b c)) ∙ uncast p (a *A (b *A c))
    where
    p = +-assoc k e w
    eq : (x : Op k) (y : Op e) (z : Op w) → subst Op p (x *A (y *A z)) ≡ (x *A y) *A z
    eq = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → substCommSlice Raw Op (λ _ → Q.[_]) p (mul a (mul b c)) ∙ Q.eq/ _ _ (mAssoc a b c)
  cast0 : ∀ {m n} (p : m ≡ n) → subst Op p zeroOp ≡ zeroOp
  cast0 p = fromPathP (λ i → zeroOp {p i})

module Act {j k q} (a : Op k) (v : L j q) where
  at : ∀ l → l ≤ j → (d : ℕ) → d + pow2 l ≡ k + q → Dec (pow2 l ≤ q) → Op d
  at l h d p (no _) = zeroOp
  at l h d p (yes (e , s)) = subst Op (inj-+m {m = pow2 l} (sym (+-assoc k e (pow2 l)) ∙ cong (k +_) s ∙ sym p)) (a *A v l h e s)
  scale : L j (k + q)
  scale l h d p = at l h d p (≤Dec (pow2 l) q)

  private
    headTerm : ∀ l h → Dec (pow2 l ≤ k + q) → Dec (pow2 l ≤ q) → Op (k + q)
    headTerm l h (no _) small = zeroOp
    headTerm l h (yes (d , p)) small = subst Op p (at l h d p small *A Sq (pow2 l))
    headEq : ∀ l h big → boundaryTerm scale l h big ≡ headTerm l h big (≤Dec (pow2 l) q)
    headEq l h (no _) = refl
    headEq l h (yes _) = refl
    aux : ∀ l h big small → headTerm l h big small ≡ a *A boundaryTerm v l h small
    aux l h (no _) (no _) = sym (annihR q a)
    aux l h (no noBig) (yes b) = E.rec (noBig (≤-trans b ≤SumRight))
    aux l h (yes (d , p)) (no n) = cong (subst Op p) (annihL d (Sq (pow2 l))) ∙ cast0 p ∙ sym (annihR q a)
    aux l h (yes (d , p)) (yes (e , s)) = untag (uncast p (subst Op grade (a *A b) *A z) ∙ cong (λ t → times t (tag z))
      (uncast grade (a *A b)) ∙ assocT a b z ∙ sym (cong (times (tag a)) (uncast s (b *A z))))
      where
      b = v l h e s
      z = Sq (pow2 l)
      grade = inj-+m {m = pow2 l} (sym (+-assoc k e (pow2 l)) ∙ cong (k +_) s ∙ sym p)
    cell : ∀ l h → boundaryCell scale l h ≡ a *A boundaryCell v l h
    cell l h = headEq l h (≤Dec (pow2 l) (k + q)) ∙ aux l h (≤Dec (pow2 l) (k + q)) (≤Dec (pow2 l) q)
    fold : ∀ r (f : Tab r (λ _ → Op (k + q))) (g : Tab r (λ _ → Op q)) → (∀ l h → f l h ≡ a *A g l h) → fold≤ r _+A_ f ≡ a *A fold≤ r _+A_ g
    fold zero f g eq = eq 0 ≤-refl
    fold (suc r) f g eq = cong₂ _+A_ (fold r _ _ (λ l h → eq l (≤-suc h))) (eq _ ≤-refl) ∙ sym (distL′ a _ _)
  boundary-scale : boundary scale ≡ a *A boundary v
  boundary-scale = fold j _ _ cell

-- Generation of the augmentation ideal is unconditional; in particular it
-- does not eliminate a mere low-ideal witness into a chosen quotient lift.
boundary-onto : ∀ j q → 0 < q → q < pow2 (suc j) → isSurjection (boundary {j} {q})
boundary-onto j q pos small x = PT.map (λ { (t , p) → let v = coords t in v .fst , v .snd ∙ p }) (I.low-ideal j q pos small x)
  where
  coords : ∀ {r} (t : I.Terms (λ l → l ≤ j) r) → Σ[ v ∈ L j r ] (boundary v ≡ I.eval t)
  coords {r} I.nil = Space.z (C₁ j r) , boundary-zero j r
  coords (I.dyadic l h) = singleton l 0 (Sq 0) , boundary-singleton l 0 (Sq 0) h refl ∙ substRefl {B = Op} _ ∙ Q.eq/ _ _ (unitL (sq (pow2 l)))
  coords {r} (I.plus a b) = Space._⊞_ (C₁ j r) (coords a .fst) (coords b .fst) , boundary-plus (coords a .fst) (coords b .fst) ∙ cong₂ _+A_ (coords a .snd) (coords b .snd)
  coords (I.left a b) = Act.scale a (coords b .fst) , Act.boundary-scale a (coords b .fst) ∙ cong (a *A_) (coords b .snd)

s₁ : (ord : ∀ n → isFinOrd (Op n)) → ∀ j q → 0 < q → q < pow2 (suc j) → LinearSection (C₁ j q) (opSpace q) boundary
s₁ ord j q pos small = Split.split (C₁ j q) (opSpace q) boundary (boundary-zero j q) boundary-plus
  (isFinSet→Discrete (isFinOrd→isFinSet (ord q))) (C₁-fin ord j q) (boundary-onto j q pos small)

scale-zero-boundary : ∀ {j k q} (a : Op k) (v : Cycle j q) → boundary (Act.scale a (v .fst)) ≡ zeroOp
scale-zero-boundary {q = q} a v = Act.boundary-scale a (v .fst) ∙ cong (a *A_) (v .snd) ∙ annihR q a

scale-add-left : ∀ {j k q} (a b : Op k) (v : L j q) → Act.scale (a +A b) v ≡ Space._⊞_ (C₁ j (k + q)) (Act.scale a v) (Act.scale b v)
scale-add-left {j} {k} {q} a b v i l h d p = go l h d p (≤Dec (pow2 l) q) i
  where
  go : ∀ l h d p dec → Act.at (a +A b) v l h d p dec ≡ Act.at a v l h d p dec +A Act.at b v l h d p dec
  go l h d p (no _) = sym (Space.unit (opSpace d) zeroOp)
  go l h d p (yes (e , s)) = cong (subst Op g) (distrib a b x) ∙ fromPathP (λ i → subst-filler Op g (a *A x) i +A subst-filler Op g (b *A x) i)
    where
    x = v l h e s
    g = inj-+m {m = pow2 l} (sym (+-assoc k e (pow2 l)) ∙ cong (k +_) s ∙ sym p)
    distrib : ∀ {d r} (x y : Op d) (z : Op r) → (x +A y) *A z ≡ (x *A z) +A (y *A z)
    distrib = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (distR a b c))

scale-add-right : ∀ {j k q} (a : Op k) (v w : L j q) → Act.scale a (Space._⊞_ (C₁ j q) v w) ≡ Space._⊞_ (C₁ j (k + q)) (Act.scale a v) (Act.scale a w)
scale-add-right {j} {k} {q} a v w i l h d p = go l h d p (≤Dec (pow2 l) q) i
  where
  go : ∀ l h d p dec → Act.at a (Space._⊞_ (C₁ j q) v w) l h d p dec ≡ Act.at a v l h d p dec +A Act.at a w l h d p dec
  go l h d p (no _) = sym (Space.unit (opSpace d) zeroOp)
  go l h d p (yes (e , s)) = cong (subst Op g) (distL′ a x y) ∙ fromPathP (λ i → subst-filler Op g (a *A x) i +A subst-filler Op g (a *A y) i)
    where
    x = v l h e s
    y = w l h e s
    g = inj-+m {m = pow2 l} (sym (+-assoc k e (pow2 l)) ∙ cong (k +_) s ∙ sym p)
