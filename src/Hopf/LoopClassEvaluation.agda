{-# OPTIONS --lossy-unification #-}
module Hopf.LoopClassEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; typ; pt)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-suc; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; no; yes)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM-gen; ΩEM+1-gen→EM-0ₖ)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Hopf.LoopingAction
import Hopf.Algebra as A
import Hopf.PrimaryFiber as S
import Hopf.BarLinearity as B
import Hopf.SecondaryExistence as C
open import Hopf.ActionLaws using (plusH; zeroH)
open import Hopf.Dimensions using (pow2-positive)

τ-act : ∀ (X : Pointed₀) n r (b : A.Op r) (x : S.H (suc n) (typ X)) →
  τ X (n + r) (S.act (suc n) r b x) ≡ S.act n r b (τ X n x)
τ-act X n r b x = Q.elimProp {P = λ b → τ X (n + r) (S.act (suc n) r b x) ≡ S.act n r b (τ X n x)}
  (λ _ → ST.squash₂ _ _) (λ raw → τ-raw X n raw x) b

private
  run : ∀ {W : Type} {r} → A.Op r → Gr W → Gr W
  run {r = r} b (n , a) = tag (n + r) (S.act n r b a)

  down-act : ∀ (X : Pointed₀) n → 1 ≤ n → ∀ r (b : A.Op r) (a : S.H n (typ X)) →
    down X (run b (tag n a)) ≡ run b (down X (tag n a))
  down-act X zero h = Empty.rec (¬-<-zero h)
  down-act X (suc n) _ r b a = cong (tag _) (τ-act X n r b a)

  down-zero : ∀ (X : Pointed₀) n → down X (tag n (zeroH n)) ≡ tag (predℕ n) (zeroH (predℕ n))
  down-zero X zero = refl
  down-zero X (suc n) = cong (tag n) (τ-zero X n)

  readLoop : ∀ n (b : S.K n) → b ≡ b → S.K (predℕ n)
  readLoop zero b p = 0ₖ {G = ℤ/2} 0
  readLoop (suc n) = ΩEM+1→EM-gen {G = ℤ/2} n

  down-rep : ∀ (X : Pointed₀) n (f : typ X → S.K n) → down X (tag n ST.∣ f ∣₂)
    ≡ tag (predℕ n) ST.∣ (λ γ → readLoop n (f (pt X)) (cong f γ)) ∣₂
  down-rep X zero f = refl
  down-rep X (suc n) f = refl

  read-base : ∀ n (p : Ω (EM∙ ℤ/2 n) .fst) → readLoop n (0ₖ {G = ℤ/2} n) p ≡ B.loopCoord n p
  read-base zero p = refl
  read-base (suc n) p = ΩEM+1-gen→EM-0ₖ n p

  down-pointed : ∀ (X : Pointed₀) n (β : X →∙ EM∙ ℤ/2 n) → down X (tag n ST.∣ β .fst ∣₂)
    ≡ tag (predℕ n) ST.∣ (λ γ → B.loopCoord n (Ω→ β .fst γ)) ∣₂
  down-pointed X zero β = refl
  down-pointed X (suc n) β = cong (tag n) (τ-pointed X n β)

  fold-map : ∀ {U V : Type} (f : U → V) add plus → (∀ u v → f (add u v) ≡ plus (f u) (f v)) → ∀ j
    (u : (l : ℕ) → l ≤ j → U) (v : (l : ℕ) → l ≤ j → V) → (∀ l h → f (u l h) ≡ v l h)
    → f (A.fold≤ j add u) ≡ A.fold≤ j plus v
  fold-map f add plus hom zero u v p = p 0 ≤-refl
  fold-map f add plus hom (suc j) u v p = hom _ _ ∙ cong₂ plus (fold-map f add plus hom j _ _ (λ l h → p l (≤-suc h))) (p (suc j) ≤-refl)

module Calculation (j m k : ℕ) (v : A.L j (suc k)) where
  private
    X : Pointed₀
    X = S.B j m , S.b₀ j m
    q = suc k
    T = m + k
    N = m + q
    e = +-suc m k
    C₀ C₁ : ℕ → Type
    C₀ = λ n → S.H n (typ X)
    C₁ = λ n → S.H n (typ (Ω X))
    xs : B.Coords j m (typ (Ω X))
    xs = B.loopClasses j m
    module E = B.Evaluate j q m xs
    module F = C.Coefficients j m

    trans : C₀ N → C₁ T
    trans a = τ X T (subst C₀ e a)

    tr-tag : (a : C₀ N) → tag T (trans a) ≡ down X (tag N a)
    tr-tag a = cong (down X) (tag-cast e a)

    tr-plus : (a b : C₀ N) → trans (plusH N a b) ≡ plusH T (trans a) (trans b)
    tr-plus a b = cong (τ X T) (fromPathP {A = λ i → C₀ (e i)} (λ i → plusH (e i) (subst-filler C₀ e a i) (subst-filler C₀ e b i))) ∙ τ-plus X T _ _

    proj : ∀ l → l ≤ j → typ X → S.K (m + A.pow2 l)
    proj l h y = y l h

    projection : ∀ l (h : l ≤ j) → down X (tag (m + A.pow2 l) ST.∣ proj l h ∣₂) ≡ tag (predℕ (m + A.pow2 l)) (xs l h)
    projection l h = down-rep X n (proj l h) ∙ cong (tag _) (cong ST.∣_∣₂ (funExt λ γ → read-base n (cong (proj l h) γ)))
      where n = m + A.pow2 l

    cell : ∀ l (h : l ≤ j) (d : Dec (A.pow2 l ≤ q)) → trans (F.term q v l h d) ≡ E.term v l h d
    cell l h (no _) = untag T (tr-tag (zeroH N) ∙ down-zero X N ∙ (λ i → tag (predℕ (e i)) (zeroH (predℕ (e i)))))
    cell l h (yes (d , eqn)) = untag T (tr-tag (F.coord l h d eqn b)
      ∙ cong (down X) (outer ∙ tag-cast align a)
      ∙ down-act X n (≤-trans (pow2-positive l) ≤SumRight) d b ST.∣ proj l h ∣₂
      ∙ cong (run b) (projection l h) ∙ sym (tag-cast (B.index m l q (d , eqn)) (S.act (predℕ n) d b (xs l h))))
      where
      w = A.pow2 l
      n = m + w
      b = v l h d eqn
      align = sym (+-assoc m w d) ∙ cong (m +_) (+-comm w d)
      a = S.act n d b ST.∣ proj l h ∣₂
      inner = subst C₀ align a
      outer : tag N (F.coord l h d eqn b) ≡ tag (m + (d + w)) inner
      outer i = tag (m + eqn (~ i)) (subst-filler (λ t → C₀ (m + t)) eqn inner (~ i))

  trans-total : trans (C.βClass j q m v) ≡ B.barL j q m v
  trans-total = fold-map trans (plusH N) (plusH T) tr-plus j
    (λ l h → F.term q v l h (≤Dec (A.pow2 l) q)) (λ l h → E.term v l h (≤Dec (A.pow2 l) q))
    (λ l h → cell l h (≤Dec (A.pow2 l) q))

  compare : (lo : 2 ≤ q) (β : X →∙ EM∙ ℤ/2 N) → ST.∣ β .fst ∣₂ ≡ C.βClass j q m v
    → ST.∣ (λ γ → C.desusp m q lo (Ω→ β .fst γ)) ∣₂ ≡ B.barL j q m v
  compare lo β represents = untag T (moving ∙ sym (down-pointed X N β) ∙ sym (tr-tag ST.∣ β .fst ∣₂)) ∙ cong trans represents ∙ trans-total
    where
    moving : tag T ST.∣ (λ γ → C.desusp m q lo (Ω→ β .fst γ)) ∣₂ ≡ tag (predℕ N) ST.∣ (λ γ → B.loopCoord N (Ω→ β .fst γ)) ∣₂
    moving i = tag (predℕ (e (~ i))) ST.∣ (λ γ → B.loopCoord (e (~ i)) (subst-filler (λ n → Ω (EM∙ ℤ/2 n) .fst) e (Ω→ β .fst γ) (~ i))) ∣₂

loop-comparison : ∀ j q m (lo : 2 ≤ q) (v : A.L j q) (β : (S.B j m , S.b₀ j m) →∙ EM∙ ℤ/2 (m + q))
  → ST.∣ β .fst ∣₂ ≡ C.βClass j q m v → ST.∣ (λ γ → C.desusp m q lo (Ω→ β .fst γ)) ∣₂ ≡ B.barL j q m v
loop-comparison j zero m lo = Empty.rec (¬-<-zero (≤-trans ≤-sucℕ lo))
loop-comparison j (suc k) m lo v = Calculation.compare j m k v lo
