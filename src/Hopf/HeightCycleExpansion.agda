{-# OPTIONS --safe #-}
module Hopf.HeightCycleExpansion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; inj-+m; isSetℕ; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2)
open import Hopf.ExpansionCoordinates using (zeroCoords; plusCoords; boundary-zero; boundary-plus)
open import Hopf.BarSplitting using (module Act)
import Hopf.SquareTwoTotal as T
open T using (Total; embed; embed-zero; embed-add; embed-cast; embed-injective; _⊞_; _⋆_)
open import Hopf.BarSplittingLinear using (Space)
import Hopf.HeightInductionMatrix as Matrix
import Hopf.CriticalHeightRows as Rows

private
  fold-map : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
    (f : A → B) (addA : A → A → A) (addB : B → B → B)
    → (∀ x y → f (addA x y) ≡ addB (f x) (f y))
    → ∀ k (g : (r : ℕ) → r ≤ k → A)
    → f (fold≤ k addA g) ≡ fold≤ k addB (λ r p → f (g r p))
  fold-map f addA addB law zero g = refl
  fold-map f addA addB law (suc k) g = law _ _
    ∙ cong (λ x → addB x (f (g (suc k) ≤-refl)))
      (fold-map f addA addB law k (λ r p → g r (≤-suc p)))

  fold-cong : ∀ {ℓ} {A : Type ℓ} (combine : A → A → A) k
    (f g : (r : ℕ) → r ≤ k → A) → (∀ r p → f r p ≡ g r p)
    → fold≤ k combine f ≡ fold≤ k combine g
  fold-cong combine zero f g same = same 0 ≤-refl
  fold-cong combine (suc k) f g same = cong₂ combine
    (fold-cong combine k (λ r p → f r (≤-suc p)) (λ r p → g r (≤-suc p))
      (λ r p → same r (≤-suc p))) (same (suc k) ≤-refl)

  fold-zero : ∀ k (f : (r : ℕ) → r ≤ k → Total)
    → (∀ r p → f r p ≡ T.z) → fold≤ k _⊞_ f ≡ T.z
  fold-zero zero f same = same 0 ≤-refl
  fold-zero (suc k) f same = cong₂ _⊞_
    (fold-zero k (λ r p → f r (≤-suc p)) (λ r p → same r (≤-suc p)))
    (same (suc k) ≤-refl) ∙ T.unit T.z

  fold-hit : ∀ k t (f : (r : ℕ) → r ≤ k → Total) x → t ≤ k
    → (∀ r p → t ≡ r → f r p ≡ x)
    → (∀ r p → ¬ (t ≡ r) → f r p ≡ T.z)
    → fold≤ k _⊞_ f ≡ x
  fold-hit zero t f x small on off = on 0 ≤-refl (≤0→≡0 small)
  fold-hit (suc k) t f x small on off with discreteℕ t (suc k)
  ... | yes equal = cong₂ _⊞_
    (fold-zero k (λ r p → f r (≤-suc p))
      (λ r p → off r (≤-suc p) (λ same → <-irrefl (subst (_≤ k) (sym same ∙ equal) p))))
    (on _ ≤-refl equal) ∙ T.unit x
  ... | no apart = cong₂ _⊞_
    (fold-hit k t (λ r p → f r (≤-suc p)) x (≤-suc-≢ small apart)
      (λ r p → on r (≤-suc p)) (λ r p → off r (≤-suc p)))
    (off _ ≤-refl apart) ∙ Space.runit T.space x

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) where
  module M = Matrix.At j large Z
  module R = Rows.At j large Z
  open M using (h₂; Target; old; star; sum; scale; nil; ∂; row; cell; U)
  h = pow2 j
  starDegree = h + h₂

  oldPart : ∀ {n} → Target n → L j n
  oldPart (old v) = v
  oldPart star = zeroCoords
  oldPart (sum v w) = plusCoords (oldPart v) (oldPart w)
  oldPart (scale a v) = Act.scale a (oldPart v)
  oldPart nil = zeroCoords

  -- An ungraded carrier only absorbs the degree casts. Every value below
  -- remains supported in the unique homogeneous coefficient degree.
  starOf : ∀ {n} → Target n → Total
  starOf (old v) = T.z
  starOf star = embed (Sq 0)
  starOf (sum v w) = starOf v ⊞ starOf w
  starOf (scale a v) = embed a ⋆ starOf v
  starOf nil = T.z

  star-cast : ∀ {n m} (p : n ≡ m) (v : Target n) → starOf (subst Target p v) ≡ starOf v
  star-cast p v i = starOf (subst-filler Target p v (~ i))

  boundary-cast : ∀ {n m} (p : n ≡ m) (v : Target n)
    → embed (∂ (subst Target p v)) ≡ embed (∂ v)
  boundary-cast p v i = embed (∂ (subst-filler Target p v (~ i)))

  opaque
    boundary-split : ∀ {n} (v : Target n)
      → embed (∂ v) ≡ embed (boundary (oldPart v)) ⊞ (starOf v ⋆ embed (Sq h *A Sq h₂))
    boundary-split (old v) = sym (Space.runit T.space (embed (boundary v)))
    boundary-split star = sym (cong₂ _⊞_ (cong embed (boundary-zero j starDegree) ∙ embed-zero starDegree)
      (T.M.prodIdL (embed (Sq h *A Sq h₂))) ∙ T.unit _)
    boundary-split (sum v w) = embed-add _ _ ∙ cong₂ _⊞_ (boundary-split v) (boundary-split w)
      ∙ T.shuffle (embed (boundary (oldPart v))) (starOf v ⋆ embed (Sq h *A Sq h₂))
        (embed (boundary (oldPart w))) (starOf w ⋆ embed (Sq h *A Sq h₂))
      ∙ cong₂ _⊞_ (sym (cong embed (boundary-plus (oldPart v) (oldPart w)) ∙ embed-add _ _))
        (sym (T.M.prodDistL+ (starOf v) (starOf w) (embed (Sq h *A Sq h₂))))
    boundary-split (scale a v) = cong (embed a ⋆_) (boundary-split v)
      ∙ T.M.prodDistR+ (embed a) (embed (boundary (oldPart v))) (starOf v ⋆ embed (Sq h *A Sq h₂))
      ∙ cong₂ _⊞_ (sym (cong embed (Act.boundary-scale a (oldPart v))))
        (T.M.prodAssoc (embed a) (starOf v) (embed (Sq h *A Sq h₂)))
    boundary-split {n} nil = embed-zero n
      ∙ sym (cong (_⊞ T.z) (cong embed (boundary-zero j n) ∙ embed-zero n) ∙ T.unit T.z)

  -- A concrete homogeneous coefficient, including an absent star row.
  Star : ℕ → Type
  Star n = (d : ℕ) → d + starDegree ≡ n → Op d

  private
    scaleStarAt : ∀ {a n} → Op a → Star n → (d : ℕ) → d + starDegree ≡ a + n
      → Dec (starDegree ≤ n) → Op d
    scaleStarAt x v d p (no _) = zeroOp
    scaleStarAt {a} x v d p (yes (e , q)) = subst Op
      (inj-+m {m = starDegree} (sym (+-assoc a e starDegree) ∙ cong (a +_) q ∙ sym p)) (x *A v e q)

    scaleStar : ∀ {a n} → Op a → Star n → Star (a + n)
    scaleStar {a} {n} x v d p = scaleStarAt x v d p (≤Dec starDegree n)

  starPart : ∀ {n} → Target n → Star n
  starPart (old v) d p = zeroOp
  starPart star d p = subst Op (sym (inj-+m {m = starDegree} p)) (Sq 0)
  starPart (sum v w) d p = starPart v d p +A starPart w d p
  starPart (scale a v) = scaleStar a (starPart v)
  starPart nil d p = zeroOp

  private
    star-below : ∀ {n} (v : Target n) → ¬ (starDegree ≤ n) → starOf v ≡ T.z
    star-below (old v) absent = refl
    star-below star absent = Empty.rec (absent ≤-refl)
    star-below (sum v w) absent = cong₂ _⊞_ (star-below v absent) (star-below w absent) ∙ T.unit T.z
    star-below (scale a v) absent = cong (embed a ⋆_) (star-below v (λ le → absent (≤-trans le ≤SumRight)))
    star-below nil absent = refl

  opaque
    star-coordinate : ∀ {n} (v : Target n) d (p : d + starDegree ≡ n)
      → starOf v ≡ embed (starPart v d p)
    star-coordinate (old v) d p = sym (embed-zero d)
    star-coordinate star d p = sym (embed-cast (sym (inj-+m {m = starDegree} p)) (Sq 0))
    star-coordinate (sum v w) d p = cong₂ _⊞_ (star-coordinate v d p) (star-coordinate w d p)
      ∙ sym (embed-add _ _)
    star-coordinate (scale {a} {n} x v) d p = choose (≤Dec starDegree n)
      where
      choose : (choice : Dec (starDegree ≤ n))
        → embed x ⋆ starOf v ≡ embed (scaleStarAt x (starPart v) d p choice)
      choose (no absent) = cong (embed x ⋆_) (star-below v absent) ∙ sym (embed-zero d)
      choose (yes (e , q)) = cong (embed x ⋆_) (star-coordinate v e q)
        ∙ sym (embed-cast (inj-+m {m = starDegree}
          (sym (+-assoc a e starDegree) ∙ cong (a +_) q ∙ sym p)) (x *A starPart v e q))
    star-coordinate nil d p = sym (embed-zero d)

  star-zero : ∀ {n} (v : Target n) → starOf v ≡ T.z → ∀ d p → starPart v d p ≡ zeroOp
  star-zero v gone d p = embed-injective (sym (star-coordinate v d p) ∙ gone ∙ sym (embed-zero d))

  private
    star-index-cast : ∀ {r s} (p : r ≡ s) (v : Target (pow2 r + h₂))
      → starOf (subst (λ t → Target (pow2 t + h₂)) p v) ≡ starOf v
    star-index-cast p v i = starOf (subst-filler (λ t → Target (pow2 t + h₂)) p v (~ i))

    row-star-miss : ∀ r le → ¬ (j ≡ r) → starOf (row r le) ≡ T.z
    row-star-miss zero le apart = refl
    row-star-miss r@(suc _) le apart with discreteℕ r j
    ... | no _ = refl
    ... | yes equal = Empty.rec (apart (sym equal))

    row-star-hit : ∀ le → starOf (row j le) ≡ embed (Sq 0)
    row-star-hit le = by-index j large refl le
      where
      by-index : ∀ r → 2 ≤ r → r ≡ j → ∀ le → starOf (row r le) ≡ embed (Sq 0)
      by-index zero high same le = Empty.rec (¬-<-zero high)
      by-index r@(suc _) high same le with discreteℕ r j
      ... | no absent = Empty.rec (absent same)
      ... | yes equal = star-index-cast (sym equal) star

    star-cell-miss : ∀ {n} (v : L (suc j) n) r le → ¬ (j ≡ r) → starOf (cell v r le) ≡ T.z
    star-cell-miss {n} v r le apart with ≤Dec (pow2 r) n
    ... | no _ = refl
    ... | yes (d , p) = star-cast (+-assoc d (pow2 r) h₂ ∙ cong (_+ h₂) p) (scale (v r le d p) (row r le))
      ∙ cong (embed (v r le d p) ⋆_) (row-star-miss r le apart)

    star-cell-hit : ∀ {n} (v : L (suc j) n) d (p : d + h ≡ n) le
      → starOf (cell v j le) ≡ embed (v j le d p)
    star-cell-hit {n} v d p le with ≤Dec h n
    ... | no absent = Empty.rec (absent (d , p))
    ... | yes (e , q) = star-cast (+-assoc e h h₂ ∙ cong (_+ h₂) q) (scale (v j le e q) (row j le))
      ∙ cong (embed (v j le e q) ⋆_) (row-star-hit le) ∙ T.M.prodIdR _
      ∙ cong (λ a → embed (v j le (fst a) (snd a))) (isProp≤ (e , q) (d , p))

  opaque
    U-star : ∀ {n} (v : L (suc j) n) d (p : d + h ≡ n)
      → starOf (U v) ≡ embed (v j ≤-sucℕ d p)
    U-star v d p = fold-map starOf sum _⊞_ (λ _ _ → refl) (suc j) (cell v)
      ∙ fold-hit (suc j) j (λ r le → starOf (cell v r le)) _ ≤-sucℕ on
        (λ r le → star-cell-miss v r le)
      where
      on : ∀ r le → j ≡ r → starOf (cell v r le) ≡ embed (v j ≤-sucℕ d p)
      on r le equal = Cubical.Foundations.Prelude.J
        (λ r _ → ∀ le → starOf (cell v r le) ≡ embed (v j ≤-sucℕ d p))
        (λ le → star-cell-hit v d p le ∙ cong (λ h → embed (v j h d p)) (isProp≤ le ≤-sucℕ)) equal le

  private
    cell-boundary : ∀ {n} (v : L (suc j) n) r le
      → embed (∂ (cell v r le)) ≡ embed (boundaryCell v r le) ⋆ embed (Sq h₂)
    cell-boundary {n} v r le with ≤Dec (pow2 r) n
    ... | no _ = embed-zero (n + h₂) ∙ sym (cong (_⋆ embed (Sq h₂)) (embed-zero n))
    ... | yes (d , p) = boundary-cast (+-assoc d (pow2 r) h₂ ∙ cong (_+ h₂) p) (scale (v r le d p) (row r le))
      ∙ cong (embed (v r le d p) ⋆_) (cong embed (R.boundary-row r le))
      ∙ T.M.prodAssoc (embed (v r le d p)) (embed (Sq (pow2 r))) (embed (Sq h₂))
      ∙ cong (_⋆ embed (Sq h₂)) (sym (embed-cast p (v r le d p *A Sq (pow2 r))))

  opaque
    U-boundary : ∀ {n} (v : L (suc j) n)
      → embed (∂ (U v)) ≡ embed (boundary v) ⋆ embed (Sq h₂)
    U-boundary v = fold-map (λ x → embed (∂ x)) sum _⊞_ (λ _ _ → embed-add _ _) (suc j) (cell v)
      ∙ fold-cong _⊞_ (suc j) _ _ (cell-boundary v)
      ∙ sym (fold-map (λ x → x ⋆ embed (Sq h₂)) _⊞_ _⊞_
        (λ x y → T.M.prodDistL+ x y (embed (Sq h₂))) (suc j) (λ r le → embed (boundaryCell v r le)))
      ∙ cong (_⋆ embed (Sq h₂))
        (sym (fold-map embed _+A_ _⊞_ embed-add (suc j) (boundaryCell v)))

    U-closed : ∀ {n} (v : Cycle (suc j) n) → embed (∂ (U (fst v))) ≡ T.z
    U-closed {n} (v , closed) = U-boundary v ∙ cong (_⋆ embed (Sq h₂))
      (cong embed closed ∙ embed-zero n)
