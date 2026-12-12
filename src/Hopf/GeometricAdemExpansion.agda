{-# OPTIONS --safe --lossy-unification #-}
module Hopf.GeometricAdemExpansion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; T; pullH; SqH)
open import LW.CohKunneth using (coefficient; T-coefficient)
open import LW.Steenrod.Base using (SqIneq)
open import LW.AdemHorner
open import LW.AdemAlgebra using (raise; raise-zero)
open import LW.StableOperation using (Sq∙)
open import LW.StableVanishing using (vanish)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
open import LW.StableTotal SqH-zero-deg1 using (coefficient-subst)
open import Hopf.CartanCoefficientExtract using (module Native)
open import Hopf.GeometricAdemExtension using (zeroH; plus)
open import Hopf.GeometricAdemPolynomial using (module Rows)
open import Hopf.AdemPresentation using (sq)
import Hopf.RawCompatibility as RC
import Hopf.LocalSquares as Local

square : ∀ {W : Type} m i → H m W → H (m + i) W
square m i = RC.eval m (sq i)

opaque
  unfolding Local.pointedSquare
  outside : ∀ {W : Type} m i → ¬ (i ≤ m) → (x : H m W) → square m i x ≡ zeroH _
  outside {W} m i ne x = cong (λ g → ST.map (λ f w → g (f w)) x) out
    ∙ constant x
    where
    out : Local.pointedSquare i m .fst ≡ (λ _ → 0ₖ {G = ℤ/2} (m + i))
    out with ≤Dec i m
    ... | yes p = Empty.rec (ne p)
    ... | no _ = refl
    constant : ∀ (a : H m W) → ST.map (λ _ _ → 0ₖ {G = ℤ/2} (m + i)) a ≡ zeroH {W} (m + i)
    constant = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  square-in : ∀ {W : Type} m i (h : i ≤ m) (x : H m W) →
    square m i x ≡ subst (λ n → H n W) (+'≡+ i m ∙ +-comm i m) (SqH m i h x)
  square-in {W} m i h x = cong (on _ ) (Local.pointedSquare-in-range i m h)
    ∙ sym (fromPathP {A = λ t → H (path t) W}
      (λ t → on (path t) (subst-filler (λ j → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 j) path (Sq∙ m i h) t)))
    where
    path : i +' m ≡ m + i
    path = +'≡+ i m ∙ +-comm i m
    on : ∀ n → (EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n) → H n W
    on n g = ST.map (λ f w → g .fst (f w)) x

  square-zero : ∀ {W : Type} m i → square {W} m i (zeroH m) ≡ zeroH _
  square-zero m i t = ST.∣ (λ _ → Local.pointedSquare i m .snd t) ∣₂

  zero-cast : ∀ {W : Type} {m n} (p : m ≡ n) → subst (λ j → H j W) p (zeroH m) ≡ zeroH n
  zero-cast {W} p = fromPathP {A = λ t → H (p t) W} (λ t → zeroH (p t))

module Total (W : Type) (m : ℕ) where
  open Native W hiding (square)
  slice : H m W → Array
  slice x n with splitℕ-≤ m n
  ... | inl (i , p) = subst (λ d → H d W) (+-comm m i ∙ p) (square m i x)
  ... | inr _ = zeroH n

  opaque
    below : ∀ x n → n < m → slice x n ≡ zeroH n
    below x n h with splitℕ-≤ m n
    ... | inl p = Empty.rec (<-asym h p)
    ... | inr _ = refl

    above : ∀ x i n (p : m + i ≡ n) → slice x n ≡ subst (λ d → H d W) p (square m i x)
    above x i n p with splitℕ-≤ m n
    ... | inr h = Empty.rec (<-asym h (i , +-comm i m ∙ p))
    ... | inl h = cong (λ e → subst (λ d → H d W) (+-comm m (e .fst) ∙ e .snd) (square m (e .fst) x))
        (isProp≤ h (i , +-comm i m ∙ p))
      ∙ cong (λ e → subst (λ d → H d W) e (square m i x)) (isSetℕ _ _ (+-comm m i ∙ (+-comm i m ∙ p)) p)

    move : ∀ N i n (p : i ≡ n) (u : i ≤ N) (v : n ≤ N) (a : H N (RP × W))
      → coefficient N n v a ≡ subst (λ d → H d W) p (coefficient N i u a)
    move N i n p u = J (λ r e → (v : r ≤ N) (a : H N (RP × W)) →
      coefficient N r v a ≡ subst (λ d → H d W) e (coefficient N i u a))
      (λ v a → cong (λ h → coefficient N i h a) (isProp≤ v u) ∙ sym (transportRefl (coefficient N i u a))) p

    coefficient-square : ∀ (x : H m W) i (h : i ≤ m) (p : m + i ≤ m +' m)
      → coefficient (m +' m) (m + i) p (T m x) ≡ square m i x
    coefficient-square x i h p =
      move (m +' m) (i +' m) (m + i) path (SqIneq m i h) p (T m x)
      ∙ cong (subst (λ d → H d W) path) (T-coefficient m i h x)
      ∙ sym (square-in m i h x)
      where
      path : i +' m ≡ m + i
      path = +'≡+ i m ∙ +-comm i m

    high : ∀ (x : H m W) i n (e : m + i ≡ n) (p : n ≤ m +' m) →
        coefficient (m +' m) n p (T m x) ≡ slice x n
    high x i n e p =
      move (m +' m) (m + i) n e r p (T m x)
      ∙ cong (subst (λ d → H d W) e) (coefficient-square x i h r)
      ∙ sym (above x i n e)
      where
      r : m + i ≤ m +' m
      r = subst (_≤ m +' m) (sym e) p
      h : i ≤ m
      h = ≤-+-cancelˡ {k = m} {m = i} {n = m} (subst (m + i ≤_) (+'≡+ m m) r)

    identify : ∀ (x : H m W) n (p : n ≤ m +' m) → coefficient (m +' m) n p (T m x) ≡ slice x n
    identify x n p = select (splitℕ-≤ m n)
      where
      select : (m ≤ n) ⊎ (n < m) → coefficient (m +' m) n p (T m x) ≡ slice x n
      select (inr low) = vanish m n p low x ∙ sym (below x n low)
      select (inl (i , t)) = high x i n (+-comm m i ∙ t) p

    expansion : ∀ (x : H m W) → T m x ≡ polynomial (m +' m) (slice x)
    expansion x = detect _ (slice x) (T m x) (identify x)

    slice-add : ∀ x y n → slice (plus m x y) n ≡ plus n (slice x n) (slice y n)
    slice-add x y n with splitℕ-≤ m n
    ... | inr _ = sym (E.lUnitₕ n (zeroH n))
    ... | inl (i , t) = cong (subst (λ d → H d W) p) (RC.additive m (sq i) x y)
      ∙ fromPathP {A = λ j → H (p j) W} (λ j → plus (p j)
        (subst-filler (λ d → H d W) p (square m i x) j)
        (subst-filler (λ d → H d W) p (square m i y) j))
      where
      p : m + i ≡ n
      p = +-comm m i ∙ t

    T-add : ∀ (x y : H m W) → T m (plus m x y) ≡ plus _ (T m x) (T m y)
    T-add x y = expansion (plus m x y) ∙ cong (eval {W = W} (m +' m)) (agree (m +' m))
      ∙ eval-add {W = W} (m +' m) (pack {W = W} (m +' m) (slice x)) (pack {W = W} (m +' m) (slice y))
      ∙ sym (cong₂ (plus _) (expansion x) (expansion y))
      where
      agree : ∀ n → pack {W = W} n (slice (plus m x y)) ≡
          plusCoeffs {W = W} n (pack n (slice x)) (pack n (slice y))
      agree zero = slice-add x y 0
      agree (suc n) j = agree n j , slice-add x y (suc n) j

  -- A linear functional on RP × W is determined on the total square
  -- by its value on each shifted coefficient. Keep the residual power
  -- as a variable so the recursion never uses a negative exponent.
  module Integrate {X : Type} (D : ℕ) (F : ∀ n → ℕ → H n (RP × W) → H D X)
      (linear : ∀ n p a b → F n p (plus n a b) ≡ plus D (F n p a) (F n p b))
      (shift : ∀ n p a → F (suc n) p (raise n uH a) ≡ F n (suc p) a) where
    open Rows {X} D
    opaque
      integrate : ∀ x (t : ℕ → V)
        → (∀ i p → p + i ≡ m → F (m + i) p (pullH _ snd (square m i x)) ≡ t i)
        → F (m +' m) 0 (T m x) ≡ sum m t
      integrate x t term = cong (F _ 0) (expansion x)
        ∙ cong (λ n → F n 0 (polynomial n (slice x))) (+'≡+ m m) ∙ go m 0 refl
        where
        P : ∀ n → H n (RP × W)
        P = λ n → polynomial n (slice x)
        van : ∀ n → n < m → P n ≡ zeroH n
        van zero h = cong (pullH 0 snd) (below x 0 h)
        van (suc n) h = cong₂ (plus (suc n)) (cong (raise n uH) (van n (suc-< h)) ∙ raise-zero n uH)
          (cong (pullH (suc n) snd) (below x (suc n) h)) ∙ E.lUnitₕ _ (zeroH _)
        bottom : ∀ n → n ≡ m → P n ≡ pullH n snd (slice x n)
        bottom zero _ = refl
        bottom (suc n) e = cong (λ a → plus (suc n) a (pullH (suc n) snd (slice x (suc n))))
          (cong (raise n uH) (van n (≤-reflexive e)) ∙ raise-zero n uH) ∙ E.lUnitₕ _ _
        last : ∀ i p → p + i ≡ m → F (i + m) p (pullH _ snd (slice x (i + m))) ≡ t i
        last i p h = cong (λ a → F _ p (pullH _ snd a)) (above x i _ e)
          ∙ sym (λ j → F (e j) p (pullH _ snd (subst-filler (λ d → H d W) e (square m i x) j)))
          ∙ term i p h
          where
          e : m + i ≡ i + m
          e = +-comm m i
        go : ∀ k p → p + k ≡ m → F (k + m) p (P (k + m)) ≡ sum k t
        go zero p e = cong (F m p) (bottom m refl) ∙ last zero p e
        go (suc k) p e = linear _ p (raise _ uH (P (k + m))) (pullH _ snd (slice x (suc k + m)))
          ∙ cong₂ _⊞_ (shift (k + m) p (P (k + m)) ∙ go k (suc p) (sym (+-suc p k) ∙ e))
                      (last (suc k) p e)
