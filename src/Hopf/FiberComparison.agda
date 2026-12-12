{-# OPTIONS --safe #-}
module Hopf.FiberComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ; _×_; fiberProjEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected

-- The elementary fibre can be presented by any equivalent type Q.
-- Crucially the equivalence below is for the *specified* comparison map.
private module Presentation (E X : Pointed₀) (p : E →∙ X) where
  F₀ = fiber (p .fst) (X .snd)
  inc : {Q : Type} → Q ≃ F₀ → Q → E .fst
  inc e q = e .fst q .fst

  cmp : {Q : Type} (e : Q ≃ F₀) → cofib (inc e) → X .fst
  cmp e (inl _) = X .snd
  cmp e (inr t) = p .fst t
  cmp e (push q i) = e .fst q .snd (~ i)

  theorem : {Q : Type} (e : Q ≃ F₀) → fiber (cmp e) (X .snd) ≃ Jn.join Q (X .snd ≡ X .snd)
  theorem = EquivJ (λ Q e → fiber (cmp e) (X .snd) ≃ Jn.join Q (X .snd ≡ X .snd)) start
    where
    agree : cmp (idEquiv F₀) ≡ Jn.GaneaMap p
    agree = funExt λ { (inl _) → refl ; (inr _) → refl ; (push q i) → refl }
    start = subst (λ c → fiber c (X .snd) ≃ Jn.join F₀ (X .snd ≡ X .snd))
                  (sym agree) (isoToEquiv (Jn.GaneaIso p))

-- In library indexing isConnected n means contractibility after truncation
-- to h-level n, i.e. ordinary (n−2)-connectivity. Join adds these indices.
join-connectivity : (m n : ℕ) {U V : Type} → isConnected m U → isConnected n V
                  → isConnected (m + n) (Jn.join U V)
join-connectivity m n {U} {V} hu hv = connectedFunPresConnected (m + n)
  {f = Jn.join→ (λ (_ : U) → tt) (λ (v : V) → v)}
  (Tr.isContr→isContrTrunc (m + n) contr)
  (joinConnected m n (isConnected→isConnectedFun m hu) hv)
  where
  contr : isContr (Jn.join Unit V)
  contr .fst = Jn.inl tt
  contr .snd (Jn.inl _) = refl
  contr .snd (Jn.inr v) = Jn.push tt v
  contr .snd (Jn.push _ v i) j = Jn.push tt v (i ∧ j)

module Comparison (X B : Pointed₀) (a : X →∙ B) where
  F = fiber (a .fst) (B .snd)
  ΩB = B .snd ≡ B .snd
  ΩX = X .snd ≡ X .snd
  p : (F , (X .snd , a .snd)) →∙ X
  p = fst , refl

  private
    module Pres = Presentation (F , (X .snd , a .snd)) X p
    e : ΩB ≃ Pres.F₀
    e = compEquiv (compPathlEquiv (a .snd))
                  (fiberProjEquiv (X .fst) (λ x → a .fst x ≡ B .snd) (X .snd))

  -- Definitional computation: γ ↦ (x₀ , a₀ ∙ γ).
  ell : ΩB → F
  ell = Pres.inc e

  compare : cofib ell → X .fst
  compare = Pres.cmp e

  fiber-is-join : fiber compare (X .snd) ≃ Jn.join ΩB ΩX
  fiber-is-join = Pres.theorem e

  connectivity : (u v : ℕ) → isConnected u ΩB → isConnected v ΩX
               → isConnected 2 (X .fst) → isConnectedFun (u + v) compare
  connectivity u v cu cv cx x = Tr.rec {n = 1} isPropIsContr
    (λ path → subst (λ t → isConnected (u + v) (fiber compare t)) path atBase)
    (isConnectedPath 1 cx (X .snd) x .fst)
    where
    atBase : isConnected (u + v) (fiber compare (X .snd))
    atBase = isConnectedRetractFromIso (u + v) (equivToIso fiber-is-join)
               (join-connectivity u v cu cv)

import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun)
open import Cubical.HITs.SetTruncation using (setTruncIso)
open import Hopf.Dimensions using (pow2; pow2-positive)

private
  bounded : (ℕ → Type) → ℕ → Type
  bounded P j = (l : ℕ) → l ≤ j → P l

  -- Truncation need not preserve arbitrary products: use only finite
  -- products, retracting the (j+2)-fold one onto head × shorter tail.
  bounded-connected : (k j : ℕ) (P : ℕ → Type) → ((l : ℕ) → isConnected k (P l))
                    → isConnected k (bounded P j)
  bounded-connected k zero P cp = isConnectedRetract k (λ f → f 0 ≤-refl) ins back (cp 0)
    where
    ins : P 0 → bounded P 0
    ins x zero _ = x
    ins x (suc l) h = Empty.rec (¬-<-zero h)
    back : (f : bounded P 0) → ins (f 0 ≤-refl) ≡ f
    back f i zero h = f 0 (isProp≤ ≤-refl h i)
    back f i (suc l) h = Empty.rec {A = ins (f 0 ≤-refl) (suc l) h ≡ f (suc l) h} (¬-<-zero h) i
  bounded-connected k (suc j) P cp = isConnectedRetract k split pack back both
    where
    Tail = bounded (λ l → P (suc l)) j
    split : bounded P (suc j) → P 0 × Tail
    split f = f 0 zero-≤ , λ l h → f (suc l) (suc-≤-suc h)
    pack : P 0 × Tail → bounded P (suc j)
    pack (x , xs) zero _ = x
    pack (x , xs) (suc l) h = xs l (pred-≤-pred h)
    back : (f : bounded P (suc j)) → pack (split f) ≡ f
    back f i zero h = f 0 (isProp≤ zero-≤ h i)
    back f i (suc l) h = f (suc l) (isProp≤ (suc-≤-suc (pred-≤-pred h)) h i)
    both : isConnected k (P 0 × Tail)
    both = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso k)
             (isOfHLevel× 0 (cp 0) (bounded-connected k j (λ l → P (suc l)) (λ l → cp (suc l))))

  lowerConn : ∀ {n N} {T : Type} → n ≤ N → isConnected N T → isConnected n T
  lowerConn {n} {T = T} (r , eqn) c = isConnectedSubtr n r (subst (λ t → isConnected t T) (sym eqn) c)

finite-target-connected : (k j : ℕ) (P : ℕ → Type)
  → ((l : ℕ) → isConnected k (P l))
  → isConnected k ((l : ℕ) → l ≤ j → P l)
finite-target-connected = bounded-connected

lower-connectivity : ∀ {n N} {T : Type}
  → n ≤ N → isConnected N T → isConnected n T
lower-connectivity = lowerConn

EMTargets : ℕ → ℕ → Pointed₀
EMTargets j m = bounded (λ l → EM ℤ/2 (m + pow2 l)) j , λ l _ → 0ₖ {G = ℤ/2} (m + pow2 l)

module EMComparison (j m : ℕ) (a : EM∙ ℤ/2 m →∙ EMTargets j m) where
  module Cmp = Comparison (EM∙ ℤ/2 m) (EMTargets j m) a
  open Cmp public using (ell; compare; fiber-is-join)

  stable : 1 ≤ m → isConnectedFun (suc (m + m)) compare
  stable m≥1 = Cmp.connectivity (suc m) m (isConnectedPath (suc m) productConn _ _)
    (isConnectedPath m (isConnectedEM {G' = ℤ/2} m) _ _)
    (lowerConn (suc-≤-suc m≥1) (isConnectedEM {G' = ℤ/2} m))
    where
    weight-bound : (l : ℕ) → suc m ≤ m + pow2 l
    weight-bound l = subst (_≤ m + pow2 l) (+-suc m 0 ∙ cong suc (+-zero m)) (≤-+-≤ ≤-refl (pow2-positive l))
    productConn : isConnected (suc (suc m)) (EMTargets j m .fst)
    productConn = bounded-connected (suc (suc m)) j _ λ l →
      lowerConn (suc-≤-suc (weight-bound l)) (isConnectedEM {G' = ℤ/2} (m + pow2 l))

  -- h-level index 2+t corresponds to cohomological degree t. At
  -- t=2m−1 this bound is equality: the endpoint is included.
  at-degree : (t : ℕ) → suc (suc t) ≤ suc (m + m) → 1 ≤ m
            → isConnectedFun (suc (suc t)) compare
  at-degree t bound m≥1 = isConnectedFun≤ (suc (suc t)) (suc (m + m)) compare bound (stable m≥1)

  range : (t : ℕ) → suc (suc t) ≤ suc (m + m) → 1 ≤ m
        → Iso (coHom t ℤ/2 (EM ℤ/2 m)) (coHom t ℤ/2 (cofib ell))
  range t bound m≥1 = setTruncIso (elim.isIsoPrecompose compare (suc (suc t))
    (λ _ → EM ℤ/2 t , hLevelEM ℤ/2 t) (at-degree t bound m≥1))

  range-is-pullback : ∀ t bound m≥1 → Iso.fun (range t bound m≥1) ≡ coHomFun t compare
  range-is-pullback t bound m≥1 = refl
