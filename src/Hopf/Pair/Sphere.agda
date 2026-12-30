{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Pair.Sphere where

-- Cup with the sphere generator realizes the Thom equivalence on pointed maps.
open import Topology
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.HITs.Sn using (S₊∙; S₊)
open import Cubical.HITs.S1.Base using (base; loop)
open ST
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (Iso-EM-ΩEM+1-gen; EM→ΩEM+1-gen; EM→ΩEM+1-gen-0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ; subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw)
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module ⌣Eq)
open import LW.Steenrod.Grading using (⌣ₖ₂; module Graded)
open import LW.CohBase using (H; cupH; pullH)
open import Hopf.Deloop.Base public using (K)
open import Hopf.Deloop.Base using (O; Map; down; loops; post)

private module G = ⌣Eq ℤ/2CommRing
K∙ = EM∙ ℤ/2

private
  Thom : ∀ d n → K n ≃ S₊∙ d →∙ K∙ (d +' n)
  Thom d n = G.g-comm d n , snd (G.isEquivBiImpl d n) (G.g-cute-equiv n d)

D : ℕ → Pointed₀ → Pointed₀ → Type
D n X Y = X →∙ (Y →∙ K∙ n ∙)

at : ∀ {X Y n} → D n X Y → typ X → typ Y → K n
at f x y = fst (fst f x) y

ext : ∀ {X Y n} {f g : D n X Y} → (∀ x y → at f x y ≡ at g x y) → f ≡ g
ext {n = n} p = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM n))
  (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM n) (funExt (p x)))

module Bottom (d : ℕ) where
  S = S₊∙ d
  A = d +' d
  N = d +' A
  gen = gen-HⁿSⁿ-raw ℤ/2Ring d

  identify : (s : S →∙ K∙ d)
    → (ST.∣ fst s ∣₂ ≡ ST.∣ (λ _ → 0ₖ {G = ℤ/2} d) ∣₂ → Empty.⊥)
    → fst s ≡ fst gen
  identify s nz = scalar (invEq e s) (secEq e s)
    where
    e : K 0 ≃ S →∙ K∙ d
    e = G.pre-g d 0 , G.g-equiv d 0
    scalar : ∀ z → fst e z ≡ s → fst s ≡ fst gen
    scalar = ℤ/2-elim {A = λ z → fst e z ≡ s → fst s ≡ fst gen}
      (λ p → Empty.rec (nz (cong ST.∣_∣₂ (sym (cong fst p)
        ∙ funExt λ x → 0ₖ-⌣ₖ {G'' = ℤ/2Ring} 0 d (fst gen x)))))
      (λ p → sym (cong fst p) ∙ funExt λ x → 1ₖ-⌣ₖ {G'' = ℤ/2Ring} d (fst gen x))

  private
    raise : K∙ A ≃∙ (S →∙ K∙ N ∙)
    fst raise = Thom d A
    snd raise = →∙Homogeneous≡ (isHomogeneousEM N)
      (funExt λ x → ⌣ₖ-0ₖ {G'' = ℤ/2Ring} d A (fst gen x))

  both : K d ≃ D N S S
  both = compEquiv (G.pre-g d d , G.g-equiv d d) (isoToEquiv (pre∘∙equiv raise))

  both-β : ∀ z x y → at (fst both z) x y
    ≡ ⌣ₖ₂ {d} {A} z (⌣ₖ₂ {d} {d} (fst gen x) (fst gen y))
  both-β z x y = Graded.fiber refl
    (Graded.comm (d , fst gen y) (A , ⌣ₖ₂ {d} {d} z (fst gen x))
     ∙ sym (Graded.assoc (d , z) (d , fst gen x) (d , fst gen y)))

private
  variable X : Type
  gen = gen-HⁿSⁿ-raw ℤ/2Ring
  raw : ∀ d n → K n → S₊ d → K (d +' n)
  raw d n z = fst (G.g-comm d n z)

  -- Follow the moving pole F(0) ≡ 0 through the loop equivalence.
  step : ∀ m n (F : Map (suc m) (suc n)) (x : K m) (y : K n)
    {p : O (suc m) ≡ O (suc m)} {q : O (suc n) ≡ O (suc n)}
    → EM→ΩEM+1 m x ≡ p → EM→ΩEM+1 n y ≡ q → fst (down m n (fst F)) x ≡ y
    → PathP (λ i → snd F i ≡ snd F i) (cong (fst F) p) q
  step m n F x y h k e = _◁_▷_ {A = λ i → snd F i ≡ snd F i}
    (sym (cong (cong (fst F)) h)
      ∙ sym (Iso.sec (Iso-EM-ΩEM+1-gen n _) (cong (fst F) (EM→ΩEM+1 m x))))
    (λ i → EM→ΩEM+1-gen n (snd F i) (fst (down m n (fst F)) x))
    (EM→ΩEM+1-gen-0ₖ n (fst (down m n (fst F)) x) ∙ cong (EM→ΩEM+1 n) e ∙ k)

  opaque
    commute : ∀ d m {n n′} (p : n ≡ n′) {F Θ} →
      PathP (λ i → Map (+'≡+ (suc d) (suc m) (~ i)) (+'≡+ (suc d) (suc (p i)) (~ i))) F Θ
      → ∀ z a → fst Θ (raw (suc d) (suc m) z a)
        ≡ raw (suc d) (suc n′) (subst (λ k → K (suc k)) p (loops (suc d) (suc m) (suc n) (fst F) z)) a
    commute zero m p {Θ = Θ} T z base = snd Θ
    commute zero m {n} {n′} p {F} {Θ} T z (loop i) j =
      step (suc m) (suc n′) Θ z _ (unit m z) (unit n′ _)
        (sym (fromPathP {A = λ r → K (suc (p r))} (λ r → fst (down (suc m) (suc (p r)) (fst (T r))) z))) j i
      where
      unit : ∀ k (y : K (suc k)) → EM→ΩEM+1 (suc k) y ≡ cong (raw 1 (suc k) y) loop
      unit k y = cong (EM→ΩEM+1 (suc k)) (sym (1ₖ-⌣ₖ {G'' = ℤ/2Ring} (suc k) y))
        ∙ EM→ΩEM+1-distr⌣ₖ0n {G'' = ℤ/2Ring} k (1ₖ {G'' = ℤ/2Ring}) y
    commute (suc d) m p {Θ = Θ} T z north = snd Θ
    commute (suc d) m p {Θ = Θ} T z south = snd Θ
    commute (suc d) m {n} {n′} p {F} {Θ} T z (merid a i) j =
      let y = subst (λ k → K (suc k)) p (loops (suc (suc d)) (suc m) (suc n) (fst F) z)
          move = EM→ΩEM+1-distr⌣ₖ {G'' = ℤ/2Ring} d
          lower r = down (+'≡+ (suc d) (suc m) (~ r)) (+'≡+ (suc d) (suc (p r)) (~ r)) (fst (T r))
      in step _ _ Θ (raw (suc d) (suc m) z a) (raw (suc d) (suc n′) y a)
        (move m (fst (gen (suc d)) a) z) (move n′ (fst (gen (suc d)) a) y)
        (commute d m p lower z a) j i

generator : ∀ d → H d (S₊ d)
generator d = ∣ fst (gen d) ∣₂

private
  cross : ∀ d n → H d (S₊ d) → H n X → H (d +' n) (S₊ d × X)
  cross d n s x = cupH d n (pullH d fst s) (pullH n snd x)

opaque
  sphere : ∀ d → 1 ≤ d → (F : Map (d + d) (d + (d + d)))
    (Θ : Map (d +' d) (d +' (d +' d)))
    → PathP (λ i → Map (+'≡+ d d (~ i)) (+'≡+ d (+'≡+ d d (~ i)) (~ i))) F Θ
    → (s : H d (S₊ d)) → s ≡ generator d → (x : H d X) →
    let y = post d (d + d) (loops d d (d + d) (fst F)) x ≡ 0ₕ (d + d)
        z = post (d +' d) (d +' (d +' d)) (fst Θ) (cross d d s x) ≡ 0ₕ (d +' (d +' d))
    in (y → z) × (z → y)
  sphere zero p = Empty.rec (¬-<-zero p)
  sphere {X} (suc k) _ F Θ T s e = ST.elim (λ _ → isProp→isSet
    (isProp× (isPropΠ λ _ → squash₂ _ _) (isPropΠ λ _ → squash₂ _ _))) λ f →
    let d = suc k
        A = d +' d
        p = +-suc k k
        raised = substEquiv (λ r → K (suc r)) p
        E = equivToIso (compEquiv raised (Thom d A))
        go = commute k k p T
        L = loops d d (d + d) (fst F)
        nil : ∀ a → fst (Iso.fun E (O (d + d))) a ≡ O (d +' A)
        nil a = cong (λ z → raw d A z a) (subst-EM-0ₖ {G = ℤ/2} (cong suc p))
          ∙ ⌣ₖ-0ₖ {G'' = ℤ/2Ring} d A (fst (gen d) a)
        change = cong (λ u → post A (d +' A) (fst Θ) (cross d d u ∣ f ∣₂)) e
    in (λ p → change ∙ PT.rec (squash₂ _ _) (λ q → cong ∣_∣₂ (funExt λ (a , x) → go (f x) a
        ∙ cong (λ y → fst (Iso.fun E y) a) (funExt⁻ q x) ∙ nil a))
         (Iso.fun PathIdTrunc₀Iso p))
     , (λ p → PT.rec (squash₂ _ _) (λ q → cong ∣_∣₂ (funExt λ x →
        isoFunInjective E (L (f x)) (O (d + d)) (→∙Homogeneous≡ (isHomogeneousEM (d +' A))
          (funExt λ a → sym (go (f x) a) ∙ funExt⁻ q (a , x) ∙ sym (nil a)))))
         (Iso.fun PathIdTrunc₀Iso (sym change ∙ p)))
