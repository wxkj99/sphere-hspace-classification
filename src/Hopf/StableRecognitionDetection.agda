{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; +-comm)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Functions.Embedding using (injEmbedding)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH)
open import LW.AdemAlgebra using (pull-add)
open import LW.AdemRows using (doubleH)
open import Hopf.GeometricAdemExtension using (plus; zeroH)
open import Hopf.StableRecognitionIndices
open import Hopf.StableRecognitionSums
open import Hopf.StableRecognitionParity using (module Free)
open import Hopf.StableRecognition using (K; ι; q)
open import Hopf.StableRecognitionStep using (module Stable)
open import Hopf.StableRecognitionTestSpace
open import Hopf.AdmissibleNormalization using (coverage)
import Hopf.AdemPresentation as A
import Hopf.RawCompatibility as RC

-- This fold only uses the abelian group laws of actual cohomology.
module Linear (X W : Type) (n : ℕ) (f : X → H n W) where
  module F = Free X
  sum : List X → H n W
  sum [] = zeroH n
  sum (x ∷ xs) = plus n (f x) (sum xs)

  opaque
    respects : ∀ {xs ys} → Move xs ys → sum xs ≡ sum ys
    respects (swap x y xs) = E.assocₕ n {G = ℤ/2} (f x) (f y) (sum xs)
      ∙ cong (λ a → plus n a (sum xs)) (E.commₕ n {G = ℤ/2} (f x) (f y))
      ∙ sym (E.assocₕ n {G = ℤ/2} (f y) (f x) (sum xs))
    respects (twice x xs) = E.assocₕ n {G = ℤ/2} (f x) (f x) (sum xs)
      ∙ cong (λ a → plus n a (sum xs)) (doubleH n (f x))
      ∙ E.lUnitₕ n {G = ℤ/2} (sum xs)
    respects (under x p) = cong (plus n (f x)) (respects p)

  fold : F₂ X → H n W
  fold = Q.rec ST.squash₂ sum (λ _ _ → respects)

  opaque
    sum-append : (xs ys : List X) → sum (xs ++ ys) ≡ plus n (sum xs) (sum ys)
    sum-append [] ys = sym (E.lUnitₕ n {G = ℤ/2} (sum ys))
    sum-append (x ∷ xs) ys = cong (plus n (f x)) (sum-append xs ys)
      ∙ E.assocₕ n {G = ℤ/2} (f x) (sum xs) (sum ys)

    fold-add : (v w : F₂ X) → fold (v F.⊕F w) ≡ plus n (fold v) (fold w)
    fold-add = Q.elimProp2 (λ _ _ → ST.squash₂ _ _) λ xs ys →
      cong fold (F.add-on xs ys) ∙ sum-append xs ys

opaque
  raw-pull : ∀ {X Y : Type} (m : ℕ) {r} (w : A.Raw r)
    (f : X → Y) (a : H m Y)
    → RC.eval m w (pullH m f a) ≡ pullH (m + r) f (RC.eval m w a)
  raw-pull m A.nul f a = refl
  raw-pull m (A.sq i) f = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
  raw-pull m {r} (A.add u v) f a = cong₂ (plus (m + r))
    (raw-pull m u f a) (raw-pull m v f a)
    ∙ sym (pull-add (m + r) f (RC.eval m u a) (RC.eval m v a))
  raw-pull {X} {Y} m (A.mul {i} {j} u v) f a = cong (subst (λ t → H t X) e)
    (cong (RC.eval (m + j) u) (raw-pull m v f a) ∙ raw-pull (m + j) u f (RC.eval m v a))
    ∙ substCommSlice (λ t → H t Y) (λ t → H t X) (λ t → pullH t f)
      e (RC.eval (m + j) u (RC.eval m v a))
    where
    e : (m + j) + i ≡ m + (i + j)
    e = sym (+-assoc m j i) ∙ cong (m +_) (+-comm j i)

  raw-universal-zero : (m r : ℕ) (w : A.Raw r)
    → RC.eval m w (ι m) ≡ zeroH (m + r)
    → ∀ {X : Type} (a : H m X) → RC.eval m w a ≡ zeroH (m + r)
  raw-universal-zero m r w vanishes = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → raw-pull m w f (ι m) ∙ cong (pullH (m + r) f) vanishes)

column : (m r : ℕ) → Adm r → H (m + r) (Space m)
column m r (w , _ , p) = RC.eval m (subst A.Raw p (rawWord w)) ST.∣ product m ∣₂

columns : (m r : ℕ) → F₂ (Adm r) → H (m + r) (Space m)
columns m r = Linear.fold (Adm r) (Space m) (m + r) (column m r)

matrix : (m r : ℕ) → F₂ (Adm r) → Coefficients m (m + r)
matrix m r v = Iso.fun (chart m (m + r)) (columns m r v)

MatrixSeparates : (m r : ℕ) → Type
MatrixSeparates m r = (v w : F₂ (Adm r)) → matrix m r v ≡ matrix m r w → v ≡ w

-- Normalization supplies a merely finite sum. It does not choose a normal
-- form of a quotient element and does not assert independence.
q-surjective : (r : ℕ) → isSurjection (q {r})
q-surjective r a = PT.map (λ { (xs , p) → Q.[ xs ] , p }) (coverage a)

module Detection (adem : RC.GeometricAdem) (m r : ℕ) where
  open Stable adem using (ρ)

  opaque
    rho-add : (a b : A.Op r) → ρ m r (a A.+A b) ≡ plus (m + r) (ρ m r a) (ρ m r b)
    rho-add = Q.elimProp2 (λ _ _ → ST.squash₂ _ _) (λ _ _ → refl)

    onSum : (xs : List (Adm r)) → pullH (m + r) (product m) (ρ m r (sumAdm xs))
      ≡ Linear.sum (Adm r) (Space m) (m + r) (column m r) xs
    onSum [] = refl
    onSum (x ∷ xs) = cong (pullH (m + r) (product m)) (rho-add (evalAdm x) (sumAdm xs))
      ∙ pull-add (m + r) (product m) (ρ m r (evalAdm x)) (ρ m r (sumAdm xs))
      ∙ cong₂ (plus (m + r))
          (sym (raw-pull m (subst A.Raw (x .snd .snd) (rawWord (x .fst))) (product m) (ι m)))
          (onSum xs)

    triangle : (v : F₂ (Adm r)) → pullH (m + r) (product m) (ρ m r (q v)) ≡ columns m r v
    triangle = Q.elimProp (λ _ → ST.squash₂ _ _) onSum

    quotient-injective : MatrixSeparates m r
      → (v w : F₂ (Adm r)) → q v ≡ q w → v ≡ w
    quotient-injective separate v w p = separate v w
      (sym (cong (Iso.fun (chart m (m + r))) (triangle v))
        ∙ cong (λ a → Iso.fun (chart m (m + r)) (pullH (m + r) (product m) (ρ m r a))) p
        ∙ cong (Iso.fun (chart m (m + r))) (triangle w))

    admissible-basis : MatrixSeparates m r → isEquiv (q {r})
    admissible-basis separate = isEmbedding×isSurjection→isEquiv
      (injEmbedding Q.squash/ (λ {v} {w} → quotient-injective separate v w) , q-surjective r)

    injective : MatrixSeparates m r
      → (a b : A.Op r) → ρ m r a ≡ ρ m r b → a ≡ b
    injective separate a b p = PT.rec (Q.squash/ a b)
      (λ { (v , va) → PT.rec (Q.squash/ a b)
        (λ { (w , wb) → sym va ∙ cong q (separate v w (compare v w va wb)) ∙ wb })
        (q-surjective r b) }) (q-surjective r a)
      where
      compare : (v w : F₂ (Adm r)) → q v ≡ a → q w ≡ b → matrix m r v ≡ matrix m r w
      compare v w va wb = sym (cong (Iso.fun (chart m (m + r))) (triangle v))
        ∙ cong (λ c → Iso.fun (chart m (m + r)) (pullH (m + r) (product m) c))
          (cong (ρ m r) va ∙ p ∙ sym (cong (ρ m r) wb))
        ∙ cong (Iso.fun (chart m (m + r))) (triangle w)
