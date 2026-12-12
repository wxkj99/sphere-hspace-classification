{-# OPTIONS --safe --lossy-unification #-}
module Hopf.LoopingAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; typ; pt)
open import Cubical.Foundations.Equiv using (retEq; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-assoc; predℕ; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; ΩEM+1→EM; ΩEM+1-gen→EM-0ₖ; ΩEM+1→EM-gen; ΩEM+1→EM-gen-refl)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Data.Nat.Order
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (⌣ₖ-0ₖ; 0ₖ-⌣ₖ)
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.CohBase using (H; pullH; SqH; SqH-top; cupH)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
open import LW.StableStability SqH-zero-deg1 using (circle-square)
open import Sphere.NatLemmas using (+'-suc')
open import LW.StableOperation using (Sq∙)
open import Hopf.LocalSquares using (pointedSquare; pointedSquare-in-range)
open import Hopf.RawCompatibility using (eval)
import Hopf.AdemPresentation as A
open import LW.StableCircle using (circle-suspend; s; circle-class; circle-coefficient; circle-coefficient-section; cross-formula)
open import LW.StableAlgebra using (pull-add; raise; raise-add; raise-zero)

private
  plus : ∀ {X : Type} n → H n X → H n X → H n X
  plus n = E._+ₕ_ {n = n} {G = ℤ/2}

loopEval : (X : Pointed₀) → S¹ × typ (Ω X) → typ X
loopEval X (base , γ) = pt X
loopEval X (loop i , γ) = γ i

τ : (X : Pointed₀) (n : ℕ) → H (suc n) (typ X) → H n (typ (Ω X))
τ X n a = circle-coefficient n (pullH (suc n) (loopEval X) a)

opaque
  τ-pointed : (X : Pointed₀) (n : ℕ) (f : X →∙ EM∙ ℤ/2 (suc n))
    → τ X n ST.∣ fst f ∣₂ ≡ ST.∣ (λ γ → ΩEM+1→EM {G = ℤ/2} n (fst (Ω→ f) γ)) ∣₂
  τ-pointed X n (f , p) = cong ST.∣_∣₂ (funExt λ γ →
    (λ i → ΩEM+1→EM-gen {G = ℤ/2} n (p i) (doubleCompPath-filler (sym p) (cong f γ) p i))
      ∙ ΩEM+1-gen→EM-0ₖ n _)

  τ-zero : (X : Pointed₀) (n : ℕ) → τ X n (E.0ₕ (suc n) {G = ℤ/2}) ≡ E.0ₕ n {G = ℤ/2}
  τ-zero X n = cong ST.∣_∣₂ (funExt λ _ → ΩEM+1→EM-gen-refl {G = ℤ/2} n _)

  -- Positive EM targets allow passage to pointed representatives without
  -- choosing a path from an unpointed value to the basepoint.
  circle-τ : (X : Pointed₀) (n : ℕ) (a : H (suc n) (typ X))
    → circle-class n (τ X n a) ≡ pullH (suc n) (loopEval X) a
  circle-τ X n a = subst P (retEq e a) (ST.elim {B = λ z → P (ST.map fst z)}
    (λ _ → ST.isSetPathImplicit) rep (fst e a))
    where
    e : H (suc n) (typ X) ≃ E.coHomRed (suc n) ℤ/2 X
    e = fst (E.coHom≅coHomRed n ℤ/2 X)
    P : H (suc n) (typ X) → Type
    P = λ a → circle-class n (τ X n a) ≡ pullH (suc n) (loopEval X) a
    wrap : ∀ {A : Type} {b : A} → b ≡ b → S¹ → A
    wrap {b = b} p base = b
    wrap p (loop i) = p i
    rep : (f : X →∙ EM∙ ℤ/2 (suc n)) → P ST.∣ fst f ∣₂
    rep f = cong (circle-class n) (τ-pointed X n f) ∙ cong ST.∣_∣₂ (funExt {g = λ tw → wrap (fst (Ω→ f) (snd tw)) (fst tw)} (λ where
      (base , γ) → refl
      (loop i , γ) j → Iso.sec (Iso-EM-ΩEM+1 {G = ℤ/2} n) (fst (Ω→ f) γ) j i))
      ∙ cong ST.∣_∣₂ (funExt (λ where
        (base , γ) → sym (snd f)
        (loop i , γ) j → doubleCompPath-filler (sym (snd f)) (cong (fst f) γ) (snd f) (~ j) i))

  circle-inj : ∀ {W : Type} n {a b : H n W} → circle-class n a ≡ circle-class n b → a ≡ b
  circle-inj n {a} {b} p = sym (circle-coefficient-section n a) ∙ cong (circle-coefficient n) p ∙ circle-coefficient-section n b

  circle-add : ∀ {W : Type} n (a b : H n W) → circle-class n (plus n a b) ≡ plus (suc n) (circle-class n a) (circle-class n b)
  circle-add n a b = cross-formula n (plus n a b) ∙ cong (raise n _) (pull-add n snd a b)
    ∙ raise-add n _ _ _ ∙ cong₂ (plus (suc n)) (sym (cross-formula n a)) (sym (cross-formula n b))

  τ-plus : (X : Pointed₀) (n : ℕ) (a b : H (suc n) (typ X)) → τ X n (plus (suc n) a b) ≡ plus n (τ X n a) (τ X n b)
  τ-plus X n a b = circle-inj n (circle-τ X n (plus (suc n) a b) ∙ pull-add (suc n) (loopEval X) a b
    ∙ cong₂ (plus (suc n)) (sym (circle-τ X n a)) (sym (circle-τ X n b)) ∙ sym (circle-add n _ _))

-- Keeping the degree with the class makes compatibility independent of
-- the arithmetic path used for the local presentation of an operation.
Gr : Type → Type
Gr W = Σ ℕ (λ n → H n W)

tag : ∀ {W : Type} n → H n W → Gr W
tag n x = n , x

untag : ∀ {W : Type} n {a b : H n W} → tag n a ≡ tag n b → a ≡ b
untag {W} n {a} {b} e = subst (λ p → PathP (λ i → H (p i) W) a b)
  (isSetℕ _ _ (cong fst e) refl) (λ i → e i .snd)

tag-cast : ∀ {W : Type} {n m} (p : n ≡ m) (x : H n W) → tag m (subst (λ d → H d W) p x) ≡ tag n x
tag-cast {W} p x i = tag (p (~ i)) (subst-filler (λ n → H n W) p x (~ i))

private
  up : ∀ {W : Type} → Gr W → Gr (S¹ × W)
  up (n , a) = tag (suc n) (circle-class n a)

  on : ∀ {W : Type} m d → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d → H m W → H d W
  on m d f = ST.map (λ h w → fst f (h w))

  inside : ∀ {W : Type} m r (p : r ≤ m) (x : H m W)
    → tag (m + r) (eval m (A.sq r) x) ≡ tag (r +' m) (SqH m r p x)
  inside m r p x = cong (λ f → tag (m + r) (on m (m + r) f x)) (pointedSquare-in-range r m p)
    ∙ λ i → tag (e (~ i)) (on m (e (~ i)) (subst-filler (λ d → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d) e (Sq∙ m r p) (~ i)) x)
    where e = +'≡+ r m ∙ +-comm r m

  opaque
    unfolding pointedSquare
    outside-map : ∀ m r → ¬ (r ≤ m) → pointedSquare r m ≡ ((λ _ → 0ₖ {G = ℤ/2} (m + r)) , refl)
    outside-map m r no≤ with ≤Dec r m
    ... | yes p = Empty.rec (no≤ p)
    ... | no _ = refl

  outside : ∀ {W : Type} m r → ¬ (r ≤ m) → (a : H m W) → eval m (A.sq r) a ≡ E.0ₕ (m + r) {G = ℤ/2}
  outside m r no≤ = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
    (λ i w → outside-map m r no≤ i .fst (f w))

  circle-zero : ∀ {W : Type} n → circle-class {W = W} n (E.0ₕ n {G = ℤ/2}) ≡ E.0ₕ (suc n) {G = ℤ/2}
  circle-zero n = cross-formula n _ ∙ raise-zero n _

  -- A nullhomotopic function kills based loops, even if its nullhomotopy
  -- is not based. Apply this to the two axes of the EM cup product.
  null-ap : ∀ {U V : Type} {b : U} {z : V} (f : U → V) → (∀ u → f u ≡ z) → (p : b ≡ b) → cong f p ≡ refl
  null-ap f null p = subst (λ f → cong f p ≡ refl) (sym (funExt null)) refl

  cup-diag-loop : ∀ d (p : 0ₖ {G = ℤ/2} d ≡ 0ₖ d) → cong₂ (⌣ₖ₂ {n = d} {d}) p p ≡ refl
  cup-diag-loop d p = cong₂Funct (⌣ₖ₂ {n = d} {d}) p p ∙ cong₂ _∙_
    (null-ap (λ x → ⌣ₖ₂ {n = d} {d} x (0ₖ d)) (⌣ₖ-0ₖ {G'' = ℤ/2Ring} d d) p)
    (null-ap (⌣ₖ₂ {n = d} {d} (0ₖ d)) (0ₖ-⌣ₖ {G'' = ℤ/2Ring} d d) p) ∙ sym (rUnit refl)

  circle-cup-zero : ∀ {W : Type} n (x : H n W) → cupH (suc n) (suc n) (circle-class n x) (circle-class n x) ≡ E.0ₕ _ {G = ℤ/2}
  circle-cup-zero n = ST.elim (λ _ → ST.isSetPathImplicit) rep
    where
    d = suc n
    rep : ∀ {W : Type} (f : W → EM ℤ/2 n) → cupH d d (circle-class n ST.∣ f ∣₂) (circle-class n ST.∣ f ∣₂) ≡ E.0ₕ _ {G = ℤ/2}
    rep f = cong ST.∣_∣₂ (funExt {g = λ _ → ⌣ₖ₂ {n = d} {d} (0ₖ d) (0ₖ d)} (λ where
      (base , w) → refl
      (loop i , w) j → cup-diag-loop d (cong (circle-suspend n (f w)) loop) j i))
      ∙ cong ST.∣_∣₂ (funExt λ _ → 0ₖ-⌣ₖ {G'' = ℤ/2Ring} d d (0ₖ d))

  circle-in-range : ∀ {W : Type} n r (p : r ≤ n) (x : H n W) →
    eval (suc n) (A.sq r) (circle-class n x) ≡ circle-class (n + r) (eval n (A.sq r) x)
  circle-in-range n r p x = untag _ (inside (suc n) r (≤-trans p ≤-sucℕ) (circle-class n x)
    ∙ cong (tag _) (circle-square n r p x) ∙ tag-cast (+'-suc' r n) _ ∙ cong up (sym (inside n r p x)))

  circle-boundary : ∀ {W : Type} n (x : H n W) → eval (suc n) (A.sq (suc n)) (circle-class n x) ≡ circle-class (n + suc n) (eval n (A.sq (suc n)) x)
  circle-boundary n x = untag _ (inside d d ≤-refl a ∙ cong (tag _) (SqH-top d a ∙ circle-cup-zero n x)
    ∙ (λ i → tag (e i) (E.0ₕ (e i) {G = ℤ/2})) ∙ cong (tag _) (sym (cong (circle-class _) (outside n d <-irrefl x) ∙ circle-zero _)))
    where
    d = suc n
    a = circle-class n x
    e = +'≡+ d d

  circle-square-all : ∀ {W : Type} n r (x : H n W) → eval (suc n) (A.sq r) (circle-class n x) ≡ circle-class (n + r) (eval n (A.sq r) x)
  circle-square-all n r x with r ≟ suc n
  ... | lt p = circle-in-range n r (pred-≤-pred p) x
  ... | eq e = subst (λ r → eval (suc n) (A.sq r) (circle-class n x) ≡ circle-class (n + r) (eval n (A.sq r) x)) (sym e) (circle-boundary n x)
  ... | gt p = outside (suc n) r (λ q → <-irrefl (≤-trans p q)) (circle-class n x)
    ∙ sym (cong (circle-class _) (outside n r (λ q → <-irrefl (≤-trans p (≤-suc q))) x) ∙ circle-zero _)

-- The degree-zero branch only totalizes the dependent type; the comparison
-- for operations below starts at suc n and never visits that branch.
down : (X : Pointed₀) → Gr (typ X) → Gr (typ (Ω X))
down X (zero , _) = tag 0 (E.0ₕ 0 {G = ℤ/2})
down X (suc n , x) = tag n (τ X n x)

private
  square-pull : ∀ {X W : Type} n r (f : W → X) (a : H n X) → pullH (n + r) f (eval n (A.sq r) a) ≡ eval n (A.sq r) (pullH n f a)
  square-pull n r f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  align : ∀ n i j → (n + j) + i ≡ n + (i + j)
  align n i j = sym (+-assoc n j i) ∙ cong (n +_) (+-comm j i)

opaque
  τ-square : ∀ (X : Pointed₀) n r (a : H (suc n) (typ X))
    → τ X (n + r) (eval (suc n) (A.sq r) a) ≡ eval n (A.sq r) (τ X n a)
  τ-square X n r a = circle-inj _ (circle-τ X (n + r) (eval (suc n) (A.sq r) a)
    ∙ square-pull (suc n) r (loopEval X) a ∙ cong (eval (suc n) (A.sq r)) (sym (circle-τ X n a))
    ∙ circle-square-all n r (τ X n a))

  τ-raw : ∀ (X : Pointed₀) n {r} (b : A.Raw r) (a : H (suc n) (typ X))
    → τ X (n + r) (eval (suc n) b a) ≡ eval n b (τ X n a)
  τ-raw X n {r} A.nul a = τ-zero X (n + r)
  τ-raw X n (A.sq r) a = τ-square X n r a
  τ-raw X n {r} (A.add b c) a = τ-plus X (n + r) _ _ ∙ cong₂ (plus _) (τ-raw X n b a) (τ-raw X n c a)
  τ-raw X n (A.mul {i} {j} b c) a = untag _ (cong (down X) (tag-cast (align (suc n) i j) v)
    ∙ cong (tag _) (τ-raw X (n + j) b (eval (suc n) c a) ∙ cong (eval (n + j) b) (τ-raw X n c a))
    ∙ sym (tag-cast (align n i j) (eval (n + j) b (eval n c (τ X n a)))))
    where
    v : H ((suc n + j) + i) (typ X)
    v = eval (suc n + j) b (eval (suc n) c a)

-- Naturality uses the basepoint path of the *source* map as well. Its
-- conjugation square interpolates between the two unbased EM loop values.
opaque
  τ-pull : ∀ {X Y : Pointed₀} (f : X →∙ Y) n (a : H (suc n) (typ Y))
    → τ X n (pullH (suc n) (fst f) a) ≡ pullH n (fst (Ω→ f)) (τ Y n a)
  τ-pull {X} {Y} (f , p) n = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂ (funExt λ γ i →
    ΩEM+1→EM-gen {G = ℤ/2} n (g (p i)) (cong g (doubleCompPath-filler (sym p) (cong f γ) p i)))
