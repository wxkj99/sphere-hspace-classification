{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Deloop.Base where

open import Topology hiding (section; inl; inr)
open ST
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (lUnit×Iso)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.Join as Join
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM-gen-refl)
open import Cohomology public using (K; O)
open import Cohomology using (H)
open import Sphere.Suspension using (suspend-representative; susp)
open import LW.Stability public using (post; module Loop)
open import Hopf.Descent using (module Extension)

Map : ℕ → ℕ → Type
Map m n = EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n

down : ∀ m n → (K (suc m) → K (suc n)) → Map m n
down m n F .fst x = ΩEM+1→EM-gen n (F (O (suc m))) (cong F (EM→ΩEM+1 m x))
down m n F .snd = cong (λ p → ΩEM+1→EM-gen n (F (O (suc m))) (cong F p))
  (EM→ΩEM+1-0ₖ m) ∙ ΩEM+1→EM-gen-refl n _

loops : ∀ k m n → (K (k + m) → K (k + n)) → K m → K n
loops zero m n F = F
loops (suc k) m n F = loops k m n (fst (down (k + m) (k + n) F))

-- The fiber of Σ Kₘ → Kₘ₊₁ is Kₘ * Kₘ. This allows extension below degree 2m.
opaque
  up : ∀ m n → suc (suc n) ≤ m + m → (f : K m → K (suc n))
    → Σ[ F ∈ (K (suc m) → K (suc (suc n))) ]
        (∣ fst (down m (suc n) F) ∣₂ ≡ ∣ f ∣₂)
  up m n p f = F , isoFunInjective (susp n (O m)) _ _
    (sym (Loop.susp m (suc n) F ∣ (λ x → x) ∣₂) ∙ cong ∣_∣₂
      (agree ∙ cong (suspend-representative (suc n)) (funExt λ x → cong f (Iso.ret L x))))
    where
    L : Iso (K m) (O (suc m) ≡ O (suc m))
    L = Iso-EM-ΩEM+1 {G = ℤ/2} m
    r : (Unit , tt) →∙ EM∙ ℤ/2 (suc m)
    r = (λ _ → O (suc m)) , refl
    D : Iso (K (suc m) → K (suc (suc n))) (Join.fib-cofib r → K (suc (suc n)))
    D = Extension.descent r (isoToEquiv (compIso L (invIso lUnit×Iso)))
      (suc m) (suc m) (suc-≤-suc zero-≤) (isConnectedEM _) (isConnectedEM _)
      (4 + n) (subst (4 + n ≤_) (cong suc (sym (+-suc m m))) (suc-≤-suc (suc-≤-suc p)))
      (hLevelEM ℤ/2 (suc (suc n)))
    section : Join.fib-cofib r → K (suc (suc n))
    section (inl _) = O (suc (suc n))
    section (inr _) = O (suc (suc n))
    section (push z i) = EM→ΩEM+1 (suc n) (f (Iso.inv L (snd z))) (~ i)
    F : K (suc m) → K (suc (suc n))
    F = Iso.inv D section
    h : Iso.fun D F ≡ section
    h = Iso.sec D section
    agree : (λ a → F (suspend-representative m (λ x → x) a))
      ≡ suspend-representative (suc n) (λ x → f (Iso.inv L (Iso.fun L x)))
    agree = funExt λ where
      north → funExt⁻ h (inr tt)
      south → funExt⁻ h (inl tt)
      (merid x i) j → h j (push (tt , Iso.fun L x) (~ i))

tower : ∀ k m (f : K (suc m) → K (suc (m + m)))
  → Σ[ F ∈ (K (suc k + m) → K (suc k + (m + m))) ]
      (∣ loops (suc k) m (m + m) F ∣₂ ≡ ∣ fst (down m (m + m) f) ∣₂)
tower zero m f = f , refl
tower (suc k) m f =
  let g , p = tower k m f
      q = subst (suc (suc (k + (m + m))) ≤_) (cong suc (sym (+-suc (k + m) (k + m))))
              (suc-≤-suc (suc-≤-suc (subst (_≤ (k + m + (k + m))) (sym (+-assoc k m m))
                (≤-+ˡ {k = k + m} (≤SumRight {n = m} {k = k})))))
      G , r = up (suc (k + m)) (k + (m + m)) q g
  in G , cong (ST.map (loops (suc k) m (m + m))) r ∙ p
