{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesKunnethShape where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (cupH)
open import Hopf.ActionLaws using (zeroH; plusH; zero-cast; pull-plus)
open import Hopf.Dimensions using (pow2)
import Hopf.CriticalEvaluationCore as S
import Hopf.LowValuesProductExpansion as Product

open import Hopf.BoundedKunnethExternal using (sumH)

module Row (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  module P = Product.Row j e positive short
  open P using (C; n; Shape; left-term; right-term; interior)
  open P.Lift using (a; X)

  -- This is a statement only about the bottom row of the actual fiber.
  -- It names its fixed universal class, so the endpoints are normalized.
  BottomRank : Type
  BottomRank = (x : S.H a X) → (x ≡ zeroH a) ⊎ (x ≡ S.u j a)

  cross : ∀ r s → r +' s ≡ n → S.H r X → S.H s X → C n
  cross r s p α β = subst C p (cupH r s (S.pull r fst α) (S.pull s snd β))

  private
    _+h_ : C n → C n → C n
    _+h_ = plusH n
    opaque
      assoc : ∀ (x y z : C n) → x +h (y +h z) ≡ (x +h y) +h z
      assoc = E.assocₕ n {G = ℤ/2} {A = P.source}

    opaque
      comm : ∀ (x y : C n) → x +h y ≡ y +h x
      comm = E.commₕ n {G = ℤ/2} {A = P.source}

    opaque
      cast-plus : ∀ {r t} (p : r ≡ t) (x y : C r)
        → subst C p (plusH r x y) ≡ plusH t (subst C p x) (subst C p y)
      cast-plus p x y = fromPathP λ i → plusH (p i)
        (subst-filler C p x i) (subst-filler C p y i)

    opaque
      cross-zeroL : ∀ r s p β → cross r s p (zeroH r) β ≡ zeroH n
      cross-zeroL r s p β = cong (subst C p)
        (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} r s (S.pull s snd β)) ∙ zero-cast p

    opaque
      cross-zeroR : ∀ r s p α → cross r s p α (zeroH s) ≡ zeroH n
      cross-zeroR r s p α = cong (subst C p)
        (Cup.⌣-0ₕ {G'' = ℤ/2Ring} r s (S.pull r fst α)) ∙ zero-cast p

    opaque
      cross-align : ∀ r s r' (p : r ≡ r') s' (q : s ≡ s')
        (d : r +' s ≡ n) (d' : r' +' s' ≡ n) (α : S.H r X) (β : S.H s X)
        → cross r s d α β ≡ cross r' s' d'
            (subst (λ k → S.H k X) p α) (subst (λ k → S.H k X) q β)
      cross-align r s = J> J> λ d d' α β →
        cong (λ t → cross r s t α β) (isSetℕ _ _ d d')
        ∙ cong₂ (cross r s d') (sym (transportRefl α)) (sym (transportRefl β))

    opaque
      left-zero : left-term (zeroH (a + e)) ≡ zeroH n
      left-zero = cross-zeroL (a + e) a P.grade (S.u j a)

    opaque
      right-zero : right-term (zeroH (a + e)) ≡ zeroH n
      right-zero = cross-zeroR a (a + e) P.reverse-grade (S.u j a)

    opaque
      left-add : ∀ x y → left-term (plusH (a + e) x y) ≡ left-term x +h left-term y
      left-add x y = cong (subst C P.grade)
        (cong (λ z → cupH (a + e) a z (S.pull a snd (S.u j a)))
          (sym (pull-plus (a + e) fst x y))
         ∙ Cup.distrR⌣ {G'' = ℤ/2Ring} (a + e) a
            (S.pull (a + e) fst x) (S.pull (a + e) fst y) (S.pull a snd (S.u j a)))
        ∙ cast-plus P.grade _ _

    opaque
      right-add : ∀ x y → right-term (plusH (a + e) x y) ≡ right-term x +h right-term y
      right-add x y = cong (subst C P.reverse-grade)
        (cong (cupH a (a + e) (S.pull a fst (S.u j a)))
          (sym (pull-plus (a + e) snd x y))
         ∙ Cup.distrL⌣ {G'' = ℤ/2Ring} a (a + e)
            (S.pull a fst (S.u j a)) (S.pull (a + e) snd x) (S.pull (a + e) snd y))
        ∙ cast-plus P.reverse-grade _ _

    opaque
      interchange : ∀ x y z → x +h (y +h z) ≡ y +h (x +h z)
      interchange x y z = assoc x y z ∙ cong (_+h z) (comm x y) ∙ sym (assoc y x z)

    shape : S.H (a + e) X → S.H (a + e) X → P.R.Mixed → Shape
    shape l r m = record { left = l ; right = r ; middle = m }

    nil-shape : Shape
    nil-shape = shape (zeroH (a + e)) (zeroH (a + e)) P.R.nil

    opaque
      empty-sum : zeroH n ≡ Shape.sum nil-shape
      empty-sum = sym (cong₂ _+h_ (cong₂ _+h_ left-zero right-zero) refl
        ∙ cong (_+h zeroH n) (E.lUnitₕ n {G = ℤ/2} (zeroH n))
        ∙ E.lUnitₕ n {G = ℤ/2} (zeroH n))

    opaque
      add-left : (α : S.H (a + e) X) (t : Shape)
        → Σ[ v ∈ Shape ] (left-term α +h Shape.sum t ≡ Shape.sum v)
      add-left α t = shape (plusH (a + e) α (Shape.left t)) (Shape.right t) (Shape.middle t) ,
        sym (cong (λ z → (z +h right-term (Shape.right t)) +h interior (Shape.middle t))
          (left-add α (Shape.left t))
          ∙ cong (_+h interior (Shape.middle t))
            (sym (assoc (left-term α) (left-term (Shape.left t)) (right-term (Shape.right t))))
          ∙ sym (assoc (left-term α)
            (left-term (Shape.left t) +h right-term (Shape.right t)) (interior (Shape.middle t))))

    opaque
      add-right : (β : S.H (a + e) X) (t : Shape)
        → Σ[ v ∈ Shape ] (right-term β +h Shape.sum t ≡ Shape.sum v)
      add-right β t = shape (Shape.left t) (plusH (a + e) β (Shape.right t)) (Shape.middle t) ,
        sym (cong (λ z → (left-term (Shape.left t) +h z) +h interior (Shape.middle t))
          (right-add β (Shape.right t))
          ∙ cong (_+h interior (Shape.middle t))
            (interchange (left-term (Shape.left t)) (right-term β) (right-term (Shape.right t)))
          ∙ sym (assoc (right-term β)
            (left-term (Shape.left t) +h right-term (Shape.right t)) (interior (Shape.middle t))))

    opaque
      add-middle : ∀ r s (rp : 0 < r) (sp : 0 < s) (balance : r + s ≡ e)
        (deg : (a + r) +' (a + s) ≡ n) (α : S.H (a + r) X) (β : S.H (a + s) X) (t : Shape)
        → Σ[ v ∈ Shape ] (cross (a + r) (a + s) deg α β +h Shape.sum t ≡ Shape.sum v)
      add-middle r s rp sp balance deg α β t =
        shape (Shape.left t) (Shape.right t) (P.R.term r s rp sp balance deg α β (Shape.middle t)) ,
        sym (interchange (left-term (Shape.left t) +h right-term (Shape.right t))
          (cross (a + r) (a + s) deg α β) (interior (Shape.middle t)))

  module Normalize (bottom : BottomRank) where
    add-term : ∀ r s (balance : r + s ≡ e) (deg : (a + r) +' (a + s) ≡ n)
      (α : S.H (a + r) X) (β : S.H (a + s) X) (t : Shape)
      → Σ[ v ∈ Shape ] (cross (a + r) (a + s) deg α β +h Shape.sum t ≡ Shape.sum v)
    add-term zero s balance deg α β t = choose (bottom α₀)
      where
      α₀ : S.H a X
      α₀ = subst (λ k → S.H k X) (+-zero a) α
      β₁ : S.H (a + e) X
      β₁ = subst (λ k → S.H k X) (cong (a +_) balance) β
      aligned : cross (a + 0) (a + s) deg α β ≡ cross a (a + e) P.reverse-grade α₀ β₁
      aligned = cross-align (a + 0) (a + s) a (+-zero a) (a + e) (cong (a +_) balance) deg P.reverse-grade α β
      choose : (α₀ ≡ zeroH a) ⊎ (α₀ ≡ S.u j a)
        → Σ[ v ∈ Shape ] (cross (a + 0) (a + s) deg α β +h Shape.sum t ≡ Shape.sum v)
      choose (inl z) = t , cong (_+h Shape.sum t)
        (aligned ∙ cong (λ v → cross a (a + e) P.reverse-grade v β₁) z
          ∙ cross-zeroL a (a + e) P.reverse-grade β₁)
        ∙ E.lUnitₕ n {G = ℤ/2} (Shape.sum t)
      choose (inr u) = add-right β₁ t .fst , cong (_+h Shape.sum t)
        (aligned ∙ cong (λ v → cross a (a + e) P.reverse-grade v β₁) u)
        ∙ add-right β₁ t .snd
    add-term (suc r) zero balance deg α β t = choose (bottom β₀)
      where
      p : a + suc r ≡ a + e
      p = cong (a +_) (sym (+-zero (suc r)) ∙ balance)
      α₁ : S.H (a + e) X
      α₁ = subst (λ k → S.H k X) p α
      β₀ : S.H a X
      β₀ = subst (λ k → S.H k X) (+-zero a) β
      aligned : cross (a + suc r) (a + 0) deg α β ≡ cross (a + e) a P.grade α₁ β₀
      aligned = cross-align (a + suc r) (a + 0) (a + e) p a (+-zero a) deg P.grade α β
      choose : (β₀ ≡ zeroH a) ⊎ (β₀ ≡ S.u j a)
        → Σ[ v ∈ Shape ] (cross (a + suc r) (a + 0) deg α β +h Shape.sum t ≡ Shape.sum v)
      choose (inl z) = t , cong (_+h Shape.sum t)
        (aligned ∙ cong (cross (a + e) a P.grade α₁) z
          ∙ cross-zeroR (a + e) a P.grade α₁)
        ∙ E.lUnitₕ n {G = ℤ/2} (Shape.sum t)
      choose (inr u) = add-left α₁ t .fst , cong (_+h Shape.sum t)
        (aligned ∙ cong (cross (a + e) a P.grade α₁) u)
        ∙ add-left α₁ t .snd
    add-term (suc r) (suc s) balance deg α β t =
      add-middle (suc r) (suc s) (suc-≤-suc zero-≤) (suc-≤-suc zero-≤) balance deg α β t

    finite : (count : ℕ) (r s : Fin count → ℕ)
      (balance : ∀ i → r i + s i ≡ e) (deg : ∀ i → (a + r i) +' (a + s i) ≡ n)
      (α : ∀ i → S.H (a + r i) X) (β : ∀ i → S.H (a + s i) X)
      → Σ[ t ∈ Shape ] (sumH n count (λ i → cross (a + r i) (a + s i) (deg i) (α i) (β i)) ≡ Shape.sum t)
    finite zero r s balance deg α β = nil-shape , empty-sum
    finite (suc count) r s balance deg α β = add-term (r fz) (s fz) (balance fz) (deg fz) (α fz) (β fz) tail-shape .fst ,
      cong (cross (a + r fz) (a + s fz) (deg fz) (α fz) (β fz) +h_) tail-formula
      ∙ add-term (r fz) (s fz) (balance fz) (deg fz) (α fz) (β fz) tail-shape .snd
      where
      tail = finite count (λ i → r (fs i)) (λ i → s (fs i))
        (λ i → balance (fs i)) (λ i → deg (fs i)) (λ i → α (fs i)) (λ i → β (fs i))
      tail-shape = tail .fst
      tail-formula = tail .snd
