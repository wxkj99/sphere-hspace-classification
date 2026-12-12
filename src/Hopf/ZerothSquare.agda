{-# OPTIONS --safe #-}
module Hopf.ZerothSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Foundations.Equiv using (retEq; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm; isSetℕ)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (zero-≤; ≤-trans; ≤-suc; ≤-refl; isProp≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; EM-raw; EM-raw∙; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Susp.Base using (Susp)
open import LW.CohBase using (H; SqH; SqH-natural; Sq-top; pullH)
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.StableOperation using (Sq∙)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
import LW.StableStability as LW
open import Sphere.WhiteheadSquareAxioms using (suspend-class; suspend-forget)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv; suspensionEquiv-formula; erase-degree-loop)
open import Sphere.NatLemmas using (+'-suc')
open import Hopf.SquareStability using (sqClass)
open import Hopf.LocalSquares using (pointedSquare-in-range)

private
  Q : ∀ {X : Type} (m : ℕ) → H m X → H m X
  Q m = SqH m 0 zero-≤

  -- For r = 0 the reindexing path in the stability theorem is a loop in ℕ.
  on-suspensions : (k : ℕ) (Z : Pointed₀) (x : H (suc k) (typ Z))
    → Q (suc (suc k)) (suspend-class (suc k) x) ≡ suspend-class (suc k) (Q (suc k) x)
  on-suspensions k Z x =
    cong (λ h → SqH (suc d) 0 h (suspend-class d x)) (isProp≤ zero-≤ p)
    ∙ cong (SqH (suc d) 0 p) (cong (suspend-class d) (sym (retEq E x)) ∙ suspend-forget d Z (fst E x))
    ∙ LW.stable SqH-zero-deg1 d 0 zero-≤ Z (fst E x)
    ∙ cong (λ t → subst (λ n → H n (Susp (typ Z))) (+'-suc' 0 d) (suspend-class d (Q d t))) (retEq E x)
    ∙ erase-degree-loop (suc d) (Susp (typ Z)) (+'-suc' 0 d) (suspend-class d (Q d x))
    where
    d = suc k
    p = ≤-trans (zero-≤ {n = d}) (≤-suc ≤-refl)
    E = fst (coHom≅coHomRed k ℤ/2 Z)

  -- Every class of degree 2+k on a suspension is itself suspended.
  step-on-suspensions : ∀ k → (∀ {X : Type} (a : H (suc k) X) → Q (suc k) a ≡ a)
    → (Z : Pointed₀) (u : H (2 + k) (Susp (typ Z))) → Q (2 + k) u ≡ u
  step-on-suspensions k ih Z u = cong (Q (2 + k)) (sym susp) ∙ on-suspensions k Z a
                             ∙ cong (suspend-class (suc k)) (ih a) ∙ susp
    where
    E = fst (suspensionEquiv k Z)
    a = invEq E u
    susp = sym (suspensionEquiv-formula k Z a) ∙ secEq E u

  -- A class on K(F₂,2+k) is detected on its raw suspension:
  -- precomposition with its truncation unit is an isomorphism in this degree.
  step : ∀ k → (∀ {X : Type} (a : H (suc k) X) → Q (suc k) a ≡ a)
       → ∀ {X : Type} (u : H (2 + k) X) → Q (2 + k) u ≡ u
  step k ih {X} = ST.elim (λ _ → ST.isSetPathImplicit) (λ f → cong (pullH n f) universal)
    where
    n = 2 + k
    Z = EM-raw∙ ℤ/2 (suc k)
    u : H n (EM ℤ/2 n)
    u = ST.∣ (λ z → z) ∣₂
    restrictIso : Iso (H n (EM ℤ/2 n)) (H n (Susp (typ Z)))
    restrictIso = ST.setTruncIso (T.univTrunc (2 + n) {B = EM ℤ/2 n , hLevelEM ℤ/2 n})
    universal : Q n u ≡ u
    universal = isoFunInjective restrictIso (Q n u) u (step-on-suspensions k ih Z (Iso.fun restrictIso u))

  native-unit : ∀ m {X : Type} (a : H m X) → Q m a ≡ a
  native-unit zero = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ z →
    Sq-top 0 (f z) ∙ ℤ/2-elim {A = λ t → ⌣ₖ₂ {n = 0} {m = 0} t t ≡ t} refl refl (f z))
  native-unit (suc zero) a = cong (λ p → SqH 1 0 p a) (isProp≤ zero-≤ (1 , refl)) ∙ SqH-zero-deg1 a
  native-unit (suc (suc k)) a = step k (native-unit (suc k)) a

-- In the project's ordinary additive degree convention Sq⁰ lands in m+0.
sq-unit : {X : Type} (m : ℕ) (x : H m X)
  → subst (λ t → H t X) (+-zero m) (sqClass m 0 x) ≡ x
sq-unit {X} m x = cong (subst (λ t → H t X) (+-zero m)) comparison
  ∙ sym (substComposite (λ t → H t X) idx (+-zero m) (Q m x))
  ∙ erase-degree-loop m X (idx ∙ +-zero m) (Q m x) ∙ native-unit m x
  where
  idx = +'≡+ 0 m ∙ +-comm 0 m
  apply : (t : ℕ) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 t → H t X
  apply t op = ST.map (λ f z → fst op (f z)) x
  moving : PathP (λ i → H (idx i) X) (Q m x)
                (apply (m + 0) (subst (λ t → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 t) idx (Sq∙ m 0 zero-≤)))
  moving i = apply (idx i) (subst-filler (λ t → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 t) idx (Sq∙ m 0 zero-≤) i)
  comparison : sqClass m 0 x ≡ subst (λ t → H t X) idx (Q m x)
  comparison = cong (apply (m + 0)) (pointedSquare-in-range 0 m zero-≤) ∙ sym (fromPathP {A = λ i → H (idx i) X} moving)
