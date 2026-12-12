{-# OPTIONS --safe #-}
module Hopf.RawCupComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.S1.Base using (base; loop)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
import Cubical.HITs.Truncation as T
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (SⁿFun; characSⁿFun)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as E
import Cubical.ZCohomology.Base as Z
import Cubical.ZCohomology.RingStructure.CupProduct as C
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Hopf.TopReduction using (change-coeff; raw-sphere-clutch)

-- Extending the clutch comparison over the whole integral coefficient type
-- is legal since the equality of two loops is sufficiently truncated.
change-clutch : (n : ℕ) (y : Z.coHomK (suc n)) →
  cong (change-coeff (2 + n)) (Kn→ΩKn+1 (suc n) y) ≡ EM→ΩEM+1 {G = ℤ/2} (suc n) (change-coeff (suc n) y)
change-clutch n = T.elim (λ _ → isOfHLevelPath (3 + n)
  (isOfHLevelPath' (3 + n) (hLevelEM ℤ/2 (2 + n)) _ _) _ _) gen
  where
  gen : (a : S₊ (suc n)) → cong (change-coeff (2 + n)) (Kn→ΩKn+1 (suc n) T.∣ a ∣ₕ)
    ≡ EM→ΩEM+1 {G = ℤ/2} (suc n) (change-coeff (suc n) T.∣ a ∣ₕ)
  gen a = raw-sphere-clutch n a

private
  native : (i j : ℕ) → EM ℤ/2 i → EM ℤ/2 j → EM ℤ/2 (i +' j)
  native i j = E._⌣ₖ_ {G'' = ℤ/2Ring} {n = i} {m = j}

  src : (n m : ℕ) → S₊ (suc n) → Z.coHomK (suc m) → Z.coHomK (suc n +' suc m)
  src n m a y = C._⌣ₖ_ {suc n} {suc m} T.∣ a ∣ₕ y

raw-cup : (n m : ℕ) (a : S₊ (suc n)) (y : Z.coHomK (suc m)) →
  change-coeff (suc n +' suc m) (src n m a y)
  ≡ native (suc n) (suc m) (change-coeff (suc n) T.∣ a ∣ₕ) (change-coeff (suc m) y)
raw-cup zero m base y = refl
raw-cup zero m (loop i) y j = path j i
  where
  z = change-coeff (suc m) y
  path = change-clutch m y ∙ cong (EM→ΩEM+1 {G = ℤ/2} (suc m))
           (sym (E.1ₖ-⌣ₖ {G'' = ℤ/2Ring} (suc m) z))
       ∙ E.EM→ΩEM+1-distr⌣ₖ0n {G'' = ℤ/2Ring} m (E.1ₖ {G'' = ℤ/2Ring}) z
raw-cup (suc n) m a y = unroll a ∙ cong (λ h → SⁿFun n (0ₖ {G = ℤ/2} (suc t)) h a) (funExt edges)
                                  ∙ funExt⁻ (characSⁿFun n rhs) a
  where
  t = suc n +' suc m
  z = change-coeff (suc m) y
  lhs rhs : S₊ (2 + n) → EM ℤ/2 (suc t)
  lhs a = change-coeff (suc t) (src (suc n) m a y)
  rhs a = native (2 + n) (suc m) (change-coeff (2 + n) T.∣ a ∣ₕ) z
  leg = λ x → cong (change-coeff (suc t)) (Kn→ΩKn+1 t (src n m x y))
  unroll : (a : _) → lhs a ≡ SⁿFun n (0ₖ {G = ℤ/2} (suc t)) leg a
  unroll north = refl
  unroll south = refl
  unroll (merid x i) = refl
  edges : (b : S₊ (suc n)) → leg b ≡ cong rhs (toSusp (S₊∙ (suc n)) b)
  edges b = change-clutch (suc (n + m)) (src n m b y)
    ∙ cong (EM→ΩEM+1 {G = ℤ/2} t) (raw-cup n m b y)
    ∙ E.EM→ΩEM+1-distr⌣ₖ {G'' = ℤ/2Ring} n m (change-coeff (suc n) T.∣ b ∣ₕ) z
    ∙ cong (cong (λ q → native (2 + n) (suc m) q z)) (sym (raw-sphere-clutch n b))
