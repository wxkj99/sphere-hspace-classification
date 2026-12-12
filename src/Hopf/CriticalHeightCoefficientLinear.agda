{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightCoefficientLinear where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; inj-+m)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Hopf.AdemPresentation using (Op; _+A_; _*A_; zeroOp; fold≤)
open import Hopf.CycleModule using (L)
open import Hopf.Dimensions using (pow2)
open import Hopf.ExpansionCoordinates using (zeroCoords; plusCoords)
open import Hopf.BarSplitting using (module Act)
open import Hopf.ActionLaws using (plusH; zeroH; zero-plus; pull-plus; act-pull; act-add)
import Hopf.PrimaryFiber as S
import Hopf.SecondaryExistence as Ext
import Hopf.CriticalHeightCoefficientTotal as Total

private
  fold-map : ∀ {U V : Type} (f : U → V) (plusU : U → U → U) (plusV : V → V → V)
    → (∀ x y → f (plusU x y) ≡ plusV (f x) (f y))
    → ∀ j (v : (l : ℕ) → l ≤ j → U)
    → f (fold≤ j plusU v) ≡ fold≤ j plusV (λ l le → f (v l le))
  fold-map f plusU plusV law zero v = refl
  fold-map f plusU plusV law (suc j) v = law _ _
    ∙ cong₂ plusV (fold-map f plusU plusV law j (λ l le → v l (≤-suc le))) refl

  fold-cong : ∀ {U : Type} (plus : U → U → U) j
    (u v : (l : ℕ) → l ≤ j → U) → (∀ l le → u l le ≡ v l le)
    → fold≤ j plus u ≡ fold≤ j plus v
  fold-cong plus zero u v same = same 0 ≤-refl
  fold-cong plus (suc j) u v same = cong₂ plus
    (fold-cong plus j (λ l le → u l (≤-suc le)) (λ l le → v l (≤-suc le))
      (λ l le → same l (≤-suc le))) (same (suc j) ≤-refl)

module At {X : Type} (j m : ℕ) (f : X → S.B j m) where
  module H = Total.On X
  module C = Ext.Coefficients j m

  value : ∀ n → L j n → S.H (m + n) X
  value n v = S.pull (m + n) f (Ext.βClass j n m v)

  private
    align : ∀ d w → (m + w) + d ≡ m + (d + w)
    align d w = sym (+-assoc m w d) ∙ cong (m +_) (+-comm w d)
    projection : ∀ l → l ≤ j → S.H (m + pow2 l) X
    projection l le = S.pull (m + pow2 l) f ST.∣ (λ b → b l le) ∣₂
    pull-cast : ∀ {a b} (p : a ≡ b) (x : S.H a (S.B j m))
      → H.embed (S.pull b f (subst (λ n → S.H n (S.B j m)) p x)) ≡ H.embed (S.pull a f x)
    pull-cast p x i = H.embed (S.pull (p (~ i)) f (subst-filler (λ n → S.H n (S.B j m)) p x (~ i)))

  opaque
    coordinate : ∀ l (le : l ≤ j) d {q} (p : d + pow2 l ≡ q) (a : Op d)
      → H.embed (S.pull (m + q) f (C.coord l le d p a))
        ≡ H.apply a (H.embed (projection l le))
    coordinate l le d {q} p a = outer ∙ pull-cast (align d (pow2 l)) inner
      ∙ cong H.embed (sym (act-pull (m + pow2 l) d a f ST.∣ (λ b → b l le) ∣₂))
      where
      inner : S.H ((m + pow2 l) + d) (S.B j m)
      inner = S.act (m + pow2 l) d a ST.∣ (λ b → b l le) ∣₂
      shifted : S.H (m + (d + pow2 l)) (S.B j m)
      shifted = subst (λ n → S.H n (S.B j m)) (align d (pow2 l)) inner
      outer : H.embed (S.pull (m + q) f (C.coord l le d p a))
        ≡ H.embed (S.pull (m + (d + pow2 l)) f shifted)
      outer i = H.embed (S.pull (m + p (~ i)) f
        (subst-filler (λ n → S.H (m + n) (S.B j m)) p shifted (~ i)))

  private
    term : ∀ n → L j n → ∀ l → l ≤ j → Dec (pow2 l ≤ n) → H.Total
    term n v l le dec = H.embed (S.pull (m + n) f (C.term n v l le dec))
    terms : ∀ n → L j n → H.Total
    terms n v = fold≤ j H._⊞_ (λ l le → term n v l le (≤Dec (pow2 l) n))
    unfold : ∀ n v → H.embed (value n v) ≡ terms n v
    unfold n v = fold-map (λ x → H.embed (S.pull (m + n) f x))
      (plusH (m + n)) H._⊞_
      (λ x y → cong H.embed (sym (pull-plus (m + n) f x y))
        ∙ H.embed-add (m + n) (S.pull (m + n) f x) (S.pull (m + n) f y))
      j (λ l le → C.term n v l le (≤Dec (pow2 l) n))

    fold-zero : ∀ k (v : (l : ℕ) → l ≤ k → H.Total)
      → (∀ l le → v l le ≡ H.z) → fold≤ k H._⊞_ v ≡ H.z
    fold-zero zero v same = same 0 ≤-refl
    fold-zero (suc k) v same = cong₂ H._⊞_
      (fold-zero k (λ l le → v l (≤-suc le)) (λ l le → same l (≤-suc le)))
      (same (suc k) ≤-refl) ∙ H.unit H.z

    fold-plus : ∀ k (u v : (l : ℕ) → l ≤ k → H.Total)
      → fold≤ k H._⊞_ (λ l le → u l le H.⊞ v l le)
        ≡ fold≤ k H._⊞_ u H.⊞ fold≤ k H._⊞_ v
    fold-plus zero u v = refl
    fold-plus (suc k) u v = cong₂ H._⊞_
      (fold-plus k (λ l le → u l (≤-suc le)) (λ l le → v l (≤-suc le))) refl
      ∙ H.shuffle _ _ _ _

    term-zero : ∀ n l le dec → term n zeroCoords l le dec ≡ H.z
    term-zero n l le (no _) = H.embed-zero (m + n)
    term-zero n l le (yes (d , p)) = coordinate l le d p zeroOp ∙ H.embed-zero ((m + pow2 l) + d)

    term-plus : ∀ n (v w : L j n) l le dec
      → term n (plusCoords v w) l le dec ≡ term n v l le dec H.⊞ term n w l le dec
    term-plus n v w l le (no _) = cong H.embed (sym (zero-plus (m + n)))
      ∙ H.embed-add (m + n) (zeroH (m + n)) (zeroH (m + n))
    term-plus n v w l le (yes (d , p)) = coordinate l le d p (v l le d p +A w l le d p)
      ∙ cong H.embed (act-add (m + pow2 l) d (v l le d p) (w l le d p) (projection l le))
      ∙ H.embed-add ((m + pow2 l) + d) _ _
      ∙ cong₂ H._⊞_ (sym (coordinate l le d p (v l le d p)))
          (sym (coordinate l le d p (w l le d p)))

  opaque
    zero-value : ∀ n → H.embed (value n zeroCoords) ≡ H.z
    zero-value n = unfold n zeroCoords ∙ fold-zero j _ (λ l le → term-zero n l le (≤Dec (pow2 l) n))

  opaque
    plus-value : ∀ {n} (v w : L j n)
      → H.embed (value n (plusCoords v w)) ≡ H.embed (value n v) H.⊞ H.embed (value n w)
    plus-value {n} v w = unfold n (plusCoords v w)
      ∙ fold-cong H._⊞_ j _ _ (λ l le → term-plus n v w l le (≤Dec (pow2 l) n))
      ∙ fold-plus j _ _ ∙ cong₂ H._⊞_ (sym (unfold n v)) (sym (unfold n w))

  private
    module Scaling {d n} (a : Op d) (v : L j n) where
      val : ∀ l → l ≤ j → Dec (pow2 l ≤ d + n) → Dec (pow2 l ≤ n) → H.Total
      val l le (no _) small = H.embed (zeroH (m + (d + n)))
      val l le (yes (e , p)) small = H.embed (S.pull (m + (d + n)) f
        (C.coord l le e p (Act.at a v l le e p small)))

      unfold-term : ∀ l le big → term (d + n) (Act.scale a v) l le big
        ≡ val l le big (≤Dec (pow2 l) n)
      unfold-term l le (no _) = refl
      unfold-term l le (yes _) = refl

      aux : ∀ l le big small → val l le big small ≡ H.apply a (term n v l le small)
      aux l le (no _) (no _) = H.embed-zero (m + (d + n)) ∙ sym (cong (H.apply a) (H.embed-zero (m + n)))
      aux l le (no absent) (yes bound) = Empty.rec (absent (≤-trans bound ≤SumRight))
      aux l le (yes (e , p)) (no _) = coordinate l le e p zeroOp ∙ H.embed-zero ((m + pow2 l) + e)
        ∙ sym (cong (H.apply a) (H.embed-zero (m + n)))
      aux l le (yes (e , p)) (yes (b , s)) = coordinate l le e p (subst Op grade (a *A v l le b s))
        ∙ H.apply-cast grade (a *A v l le b s) (H.embed (projection l le))
        ∙ H.apply-product a (v l le b s) (H.embed (projection l le))
        ∙ cong (H.apply a) (sym (coordinate l le b s (v l le b s)))
        where
        grade : d + b ≡ e
        grade = inj-+m {m = pow2 l} (sym (+-assoc d b (pow2 l)) ∙ cong (d +_) s ∙ sym p)

      cell : ∀ l le → term (d + n) (Act.scale a v) l le (≤Dec (pow2 l) (d + n))
        ≡ H.apply a (term n v l le (≤Dec (pow2 l) n))
      cell l le = unfold-term l le (≤Dec (pow2 l) (d + n))
        ∙ aux l le (≤Dec (pow2 l) (d + n)) (≤Dec (pow2 l) n)

  opaque
    scale-value : ∀ {d n} (a : Op d) (v : L j n)
      → H.embed (value (d + n) (Act.scale a v)) ≡ H.apply a (H.embed (value n v))
    scale-value {d} {n} a v = unfold (d + n) (Act.scale a v)
      ∙ fold-cong H._⊞_ j _ _ (Scaling.cell a v)
      ∙ sym (fold-map (H.apply a) H._⊞_ H._⊞_ (λ _ _ → refl) j _)
      ∙ cong (H.apply a) (sym (unfold n v))
