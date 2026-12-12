module Hopf.ScalarDecomposition where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as E
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.AdemRows using (doubleH)
import Hopf.AdemPresentation as A
import Hopf.PrimaryFiber as S
import Hopf.ActionLaws as W
import Hopf.LowIdeal as I
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
import Hopf.FiberExactness as FE
import Hopf.FiberComparison as FC

-- Work on any class, not only the tautological class of the primary fiber.
module Bottom {X : Type} (k m : ℕ) (u : S.H m X)
  (killed : (l : ℕ) → l ≤ k → S.act m (pow2 l) (A.Sq (pow2 l)) u ≡ W.zeroH (m + pow2 l)) where
  private
    d = pow2 (suc k)
    val : ∀ {r} → A.Op r → S.H (m + r) X
    val {r} a = S.act m r a u
    shift : ∀ i r → (m + r) + i ≡ m + (i + r)
    shift i r = sym (+-assoc m r i) ∙ cong (m +_) (+-comm r i)

    left-kills : ∀ {i r} (a : A.Op i) (b : A.Op r) → val b ≡ W.zeroH (m + r)
               → val (a A.*A b) ≡ W.zeroH (m + (i + r))
    left-kills {i} {r} a b vanishes = W.act-mul m i r a b u
      ∙ cong (subst (λ n → S.H n X) (shift i r))
          (cong (S.act (m + r) i a) vanishes ∙ W.act-zero {X} (m + r) i a)
      ∙ W.zero-cast {X} (shift i r)

    -- Even nil in degree zero causes no exception to low vanishing.
    low : ∀ {r} (t : I.Terms (λ _ → Unit) r) → r < d → val (I.eval t) ≡ W.zeroH (m + r)
    low I.nil below = refl
    low (I.dyadic l _) below with splitℕ-≤ l k
    ... | inl small = killed l small
    ... | inr large = E.rec (<-irrefl (<≤-trans below (pow2-mono large)))
    low {r} (I.plus a b) below = W.act-add m r (I.eval a) (I.eval b) u
      ∙ cong₂ (W.plusH (m + r)) (low a below) (low b below) ∙ W.zero-plus (m + r)
    low (I.left a b) below = left-kills a (I.eval b) (low b (≤<-trans ≤SumRight below))

    Cases : ∀ {r} → S.H (m + r) X → Type
    Cases {r} x = (x ≡ W.zeroH (m + r)) ⊎ (x ≡ val (A.Sq r))
    combine : ∀ r {x y : S.H (m + r) X} → Cases {r} x → Cases {r} y → Cases {r} (W.plusH (m + r) x y)
    combine r (inl p) (inl q) = inl (cong₂ (W.plusH (m + r)) p q ∙ W.zero-plus (m + r))
    combine r (inl p) (inr q) = inr (cong₂ (W.plusH (m + r)) p q ∙ H.lUnitₕ (m + r) {G = ℤ/2} _)
    combine r (inr p) (inl q) = inr (cong₂ (W.plusH (m + r)) p q ∙ H.rUnitₕ (m + r) {G = ℤ/2} _)
    combine r (inr p) (inr q) = inl (cong₂ (W.plusH (m + r)) p q ∙ doubleH (m + r) (val (A.Sq r)))

    unitL : ∀ {r} (b : A.Op r) → A.Sq 0 A.*A b ≡ b
    unitL = Q.elimProp (λ _ → Q.squash/ _ _) (λ w → Q.eq/ _ _ (A.unitL w))

    top : ∀ {r} (t : I.Terms (λ _ → Unit) r) → r ≤ d → PT.∥ Cases {r} (val (I.eval t)) ∥₁
    top I.nil bound = PT.∣ inl refl ∣₁
    top (I.dyadic l _) bound = PT.∣ inr refl ∣₁
    top {r} (I.plus a b) bound = PT.map2 (λ x y → subst (Cases {r})
      (sym (W.act-add m r (I.eval a) (I.eval b) u)) (combine r x y)) (top a bound) (top b bound)
    top (I.left {suc i} {r} a b) bound = PT.∣ inl (left-kills a (I.eval b)
      (low b (≤-trans (suc-≤-suc (≤SumRight {n = r} {k = i})) bound))) ∣₁
    top (I.left {zero} {r} a b) bound = PT.rec PT.squash₁ choose (I.scalar₀ a)
      where
      choose : (a ≡ A.zeroOp) ⊎ (a ≡ A.Sq 0) → PT.∥ Cases {r} (val (a A.*A I.eval b)) ∥₁
      choose (inl p) = PT.∣ inl (cong (λ z → val (z A.*A I.eval b)) p
        ∙ W.act-mul m 0 r A.zeroOp (I.eval b) u ∙ W.zero-cast {X} (shift 0 r)) ∣₁
      choose (inr p) = PT.map (subst (Cases {r}) (sym (cong val
        (cong (λ z → z A.*A I.eval b) p ∙ unitL (I.eval b))))) (top b bound)

  -- LowIdeal gives a *mere* sum of words ending in dyadic squares.
  -- A positive left multiplier pushes the final dyadic into the killed range;
  -- a degree-zero multiplier is itself merely zero or the unit.
  classify : (a : A.Op d) → PT.∥ (val a ≡ W.zeroH (m + d)) ⊎ (val a ≡ val (A.Sq d)) ∥₁
  classify a = PT.rec PT.squash₁ (λ { (t , p) → PT.map (subst (Cases {d}) (cong val p)) (top t ≤-refl) })
    (I.Generate.generate (λ _ → Unit) d (pow2-positive (suc k)) (λ _ _ → tt) a)

module Fiber (k : ℕ) where
  private
    d = pow2 (suc k)
    m = suc d
    n = m + d
    X = S.F k m
    p = S.p k m
    u = S.u k m
    base = S.pull n p (S.rho m d (A.Sq d))
    killed : (l : ℕ) → l ≤ k → S.act m (pow2 l) (A.Sq (pow2 l)) u ≡ W.zeroH (m + pow2 l)
    killed l le i = ST.∣ (λ x → x .snd i l le) ∣₂
    module B = Bottom k m u killed
    module C = FC.EMComparison k m (S.primary k m , S.primary₀ k m)
    endpoint : 2 + n ≤ suc (m + m)
    endpoint = suc-≤-suc (subst (_≤ m + m) (+-suc m d) ≤-refl)

  -- Exactness at n = 2m−1, followed by stable-range recognition. All
  -- three mere existentials (base class, operation, scalar) stay truncated.
  scalar : (η : S.H n X) → S.restrict k m n η ≡ S.restrict k m n (W.zeroH n)
         → PT.∥ (η ≡ W.zeroH n) ⊎ (η ≡ base) ∥₁
  scalar η vanishes = PT.rec PT.squash₁ descend
    (FE.kernel→image n (S.ell k m) C.compare (C.at-degree n endpoint zero-<suc) η vanishes)
    where
    Result = PT.∥ (η ≡ W.zeroH n) ⊎ (η ≡ base) ∥₁
    natural : (a : A.Op d) → S.act m d a u ≡ S.pull n p (S.rho m d a)
    natural a = W.act-pull m d a p (S.ι m)
    recognize : (θ : S.H n (S.K m)) → S.pull n p θ ≡ η → Σ[ a ∈ A.Op d ] (S.rho m d a ≡ θ) → Result
    recognize θ back (a , repr) = PT.map pick (B.classify a)
      where
      start = sym back ∙ cong (S.pull n p) (sym repr) ∙ sym (natural a)
      pick : (S.act m d a u ≡ W.zeroH n) ⊎ (S.act m d a u ≡ S.act m d (A.Sq d) u)
           → (η ≡ W.zeroH n) ⊎ (η ≡ base)
      pick (inl z) = inl (start ∙ z)
      pick (inr s) = inr (start ∙ s ∙ natural (A.Sq d))
    descend : Σ[ θ ∈ S.H n (S.K m) ] (S.pull n p θ ≡ η) → Result
    descend (θ , back) = PT.rec PT.squash₁ (recognize θ back) (S.A′ m d zero-<suc ≤-refl θ)
