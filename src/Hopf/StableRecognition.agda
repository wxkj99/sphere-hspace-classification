{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.Cohomology.EilenbergMacLane.Base as H₀
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH)
open import LW.AdemRows using (doubleH)
import Hopf.AdemPresentation as A
import Hopf.RawCompatibility as RC
open import Hopf.StableRecognitionIndices
open import Hopf.AdmissibleNormalization using (coverage)

open import Hopf.StableRecognitionSums public

-- Concrete graded monomial evaluation, independent of the Adem quotient.
-- Singleton monomials evaluate to the actual word on the actual identity.
K = EM ℤ/2
ι : (m : ℕ) → H m (K m)
ι m = ST.∣ (λ x → x) ∣₂

generator : ∀ {m} (x : Gen m) → H (gdegree x) (K m)
generator {m} x = RC.eval m (rawWord (x .fst)) (ι m)

monClass : ∀ {m} (xs : List (Gen m)) → H (degree xs) (K m)
monClass [] = Cup.1ₕ {G'' = ℤ/2Ring}
monClass (x ∷ []) = generator x
monClass {m} (x ∷ y ∷ xs) = subst (λ d → H d (K m)) (+'≡+ (gdegree x) (degree (y ∷ xs)))
  (cupH (gdegree x) (degree (y ∷ xs)) (generator x) (monClass (y ∷ xs)))

classOf : ∀ {m d} → Mon m d → H d (K m)
classOf {m} (xs , _ , p) = subst (λ d → H d (K m)) p (monClass xs)

private
  plus : ∀ {m d} → H d (K m) → H d (K m) → H d (K m)
  plus {d = d} = H₀._+ₕ_ {n = d} {G = ℤ/2}

  sumClasses : ∀ {m d} → List (Mon m d) → H d (K m)
  sumClasses {d = d} [] = H₀.0ₕ d {G = ℤ/2}
  sumClasses (x ∷ xs) = plus (classOf x) (sumClasses xs)

  sumMove : ∀ {m d} {xs ys : List (Mon m d)} → Move xs ys → sumClasses xs ≡ sumClasses ys
  sumMove {d = d} (swap x y xs) = H₀.assocₕ d {G = ℤ/2} a b v
    ∙ cong (λ z → plus z v) (H₀.commₕ d {G = ℤ/2} a b) ∙ sym (H₀.assocₕ d {G = ℤ/2} b a v)
    where a = classOf x; b = classOf y; v = sumClasses xs
  sumMove {d = d} (twice x xs) = H₀.assocₕ d {G = ℤ/2} a a v
    ∙ cong (λ z → plus z v) (doubleH d a) ∙ H₀.lUnitₕ d {G = ℤ/2} v
    where a = classOf x; v = sumClasses xs
  sumMove (under x mv) = cong (plus (classOf x)) (sumMove mv)

χ : ∀ m d → F₂ (Mon m d) → H d (K m)
χ m d = Q.rec ST.squash₂ sumClasses (λ _ _ → sumMove)

-- The graded underlying map of the specified Cartan–Serre ring calculation
-- (A.15), including *all* products in *all* degrees. Not a rank hypothesis.
CartanSerre : Type
CartanSerre = (m d : ℕ) → 0 < m → isEquiv (χ m d)

private
  opMove : ∀ {r} {xs ys : List (Adm r)} → Move xs ys → sumAdm xs ≡ sumAdm ys
  opMove (under x z) = cong (evalAdm x A.+A_) (opMove z)
  opMove (swap x y xs) = shuffle (evalAdm x) (evalAdm y) (sumAdm xs)
    where
    shuffle : ∀ {n} (a b v : A.Op n) → a A.+A (b A.+A v) ≡ b A.+A (a A.+A v)
    shuffle = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b v → Q.eq/ _ _ (A.aAssoc a b v)
      ∙ Q.eq/ _ _ (A.plusL (A.aComm a b)) ∙ sym (Q.eq/ _ _ (A.aAssoc b a v))
  opMove (twice x xs) = cancel (evalAdm x) (sumAdm xs)
    where
    cancel : ∀ {n} (a v : A.Op n) → a A.+A (a A.+A v) ≡ v
    cancel = Q.elimProp2 (λ _ _ → Q.squash/ _ _) λ a v → Q.eq/ _ _ (A.aAssoc a a v)
      ∙ Q.eq/ _ _ (A.plusL (A.char2 a)) ∙ Q.eq/ _ _ (A.aUnit v)

q : ∀ {r} → F₂ (Adm r) → A.Op r
q = Q.rec Q.squash/ sumAdm (λ _ _ → opMove)

-- Parameterizing the existing quotient descent keeps this file safe and
-- lets PrimaryFiber use exactly its rho by definitional equality.
module Recognition (adem : RC.GeometricAdem) (m r : ℕ) (positive : 0 < m) (stable : r < m) where
  open Window m r positive stable
  private
    rho : A.Op r → H (m + r) (K m)
    rho = Q.rec ST.squash₂ (λ a → RC.eval m a (ι m)) (RC.respects-from-Adem adem m r (ι m))

    -- Degree transport in rho must agree with the degree transport in χ.
    align : (w : List ℕ) (a : Admissible w) (e : excess w < m) {k : ℕ} (p : Weight w ≡ k)
          → RC.eval m (subst A.Raw p (rawWord w)) (ι m)
            ≡ subst (λ d → H d (K m)) (cong (m +_) p) (generator (w , a , e))
    align w a e = J (λ k p → RC.eval m (subst A.Raw p (rawWord w)) (ι m)
                      ≡ subst (λ d → H d (K m)) (cong (m +_) p) (generator (w , a , e)))
      (cong (λ z → RC.eval m z (ι m)) (substRefl {B = A.Raw} (rawWord w))
       ∙ sym (substRefl {B = λ d → H d (K m)} (generator (w , a , e))))

    onSum : (xs : List (Adm r)) → rho (sumAdm xs) ≡ sumClasses (map singleton xs)
    onSum [] = refl
    onSum (x ∷ xs) = add (evalAdm x) (sumAdm xs) ∙ cong₂ plus (align (x .fst) (x .snd .fst) (entry x .snd .snd) (x .snd .snd)) (onSum xs)
      where
      add : (a b : A.Op r) → rho (a A.+A b) ≡ plus (rho a) (rho b)
      add = Q.elimProp2 (λ _ _ → ST.squash₂ _ _) (λ _ _ → refl)

  triangle : (v : F₂ (Adm r)) → rho (q v) ≡ χ m (m + r) (relabel singleton v)
  triangle = Q.elimProp (λ _ → ST.squash₂ _ _) onSum

  -- For A′ one needs only spanning by the named polynomial monomials,
  -- not independence, and *no algebraic admissible normalization*.
  stable-surjection : isSurjection (χ m (m + r)) → isSurjection rho
  stable-surjection covers y = PT.map (λ { (b , h) → q (Iso.inv S b) ,
    (triangle (Iso.inv S b) ∙ cong (χ m (m + r)) (Iso.sec S b) ∙ h) }) (covers y)
    where S = relabelIso indices

  -- q need only be merely onto. No choice of normal forms and no
  -- independent admissible-word theorem for the Adem quotient are used.
  stable-recognition : CartanSerre → isEquiv rho
  stable-recognition cs = isoToIsEquiv (iso rho back right left)
    where
    composite : F₂ (Adm r) ≃ H (m + r) (K m)
    composite = compEquiv (isoToEquiv (relabelIso indices)) (χ m (m + r) , cs m (m + r) positive)
    back : H (m + r) (K m) → A.Op r
    back y = q (invEq composite y)
    right : ∀ y → rho (back y) ≡ y
    right y = triangle (invEq composite y) ∙ secEq composite y
    left : ∀ a → back (rho a) ≡ a
    left a = PT.rec (Q.squash/ _ _) (λ { (xs , h) →
      cong (λ z → back (rho z)) (sym h) ∙ cong q (cong (invEq composite) (triangle Q.[ xs ]) ∙ retEq composite Q.[ xs ]) ∙ h }) (coverage a)
