{-# OPTIONS --safe #-}
module Hopf.CupComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Transport using (substCommSlice; substComposite)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc; isSetℕ)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Cubical.Homotopy.HopfInvariant.Base as HI
import Cubical.HITs.SetTruncation as ST
import Cubical.ZCohomology.Base as Z
import Cubical.ZCohomology.RingStructure.CupProduct as ZCup
open import LW.CohBase using (H; cupH)
import Hopf.Invariant as I
open import Hopf.CupExtension using (extend-cup; RightMaps)
open import Hopf.RawCupComparison using (raw-cup)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Truncation as T
open import Hopf.CupReduction as R using (reduce; redK)

nativeCup : ∀ i j → EM ℤ/2 i → EM ℤ/2 j → EM ℤ/2 (i +' j)
nativeCup i j = Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = i} {m = j}

KCompare : ℕ → ℕ → Type
KCompare i j = (a : Z.coHomK i) (b : Z.coHomK j) → redK (i +' j) (ZCup._⌣ₖ_ {n = i} {m = j} a b)
             ≡ nativeCup i j (redK i a) (redK j b)

private
  red-base : (n : ℕ) → redK (suc n) (Z.coHom-pt (suc n)) ≡ 0ₖ {G = ℤ/2} (suc n)
  red-base zero = refl
  red-base (suc n) = refl

  integral-then-reduce : (n m : ℕ) → Z.coHomK (suc n) → RightMaps n m
  integral-then-reduce n m a = (λ b → redK (suc n +' suc m) (fst (ZCup.⌣ₖ∙ (suc n) (suc m) a) b)) ,
    (cong (redK (suc n +' suc m)) (snd (ZCup.⌣ₖ∙ (suc n) (suc m) a)) ∙ red-base (suc (n + m)))

  reduce-then-native : (n m : ℕ) → Z.coHomK (suc n) → RightMaps n m
  reduce-then-native n m a = (λ b → nativeCup (suc n) (suc m) (redK (suc n) a) (redK (suc m) b)) ,
    (cong (nativeCup (suc n) (suc m) (redK (suc n) a)) (red-base m)
    ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} (suc n) (suc m) (redK (suc n) a))

RawCompare : ℕ → ℕ → Type
RawCompare n m = (a : S₊ (suc n)) (y : Z.coHomK (suc m)) →
  redK (suc n +' suc m) (ZCup._⌣ₖ_ {n = suc n} {m = suc m} T.∣ a ∣ₕ y)
  ≡ nativeCup (suc n) (suc m) (redK (suc n) T.∣ a ∣ₕ) (redK (suc m) y)

extend-raw : ∀ n m → RawCompare n m → KCompare (suc n) (suc m)
extend-raw n m = extend-cup n m (integral-then-reduce n m) (reduce-then-native n m)

-- Descend pointwise compatibility to unpointed classes only after
-- comparing the actual coefficients, not by choosing representatives.
reduce-cup : ∀ {X : Type} n m → KCompare n m → (u : Z.coHom n X) (v : Z.coHom m X)
  → reduce (n +' m) (ZCup._⌣_ {n = n} {m = m} u v) ≡ cupH n m (reduce n u) (reduce m v)
reduce-cup n m comp = ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
  (λ f g → cong ST.∣_∣₂ (funExt (λ x → comp (f x) (g x))))

-- The integral cone uses 4+(k+k), the native cup uses d +' d,
-- and the statement uses d+d. Naturality of coefficient change in the
-- degree identifies the two transports, including the orientations.
cone-specialize : (k : ℕ) (f : I.AttachingMap k) → KCompare (2 + k) (2 + k)
  → R.Cone.CupCompatibility k f
cone-specialize k f comp = cong (subst (λ n → H n X) e) (sym (reduce-cup d d comp α α))
  ∙ cong (λ path → subst (λ n → H n X) path (reduce (d +' d) α²)) (isSetℕ _ _ e (p ∙ sym q))
  ∙ substComposite (λ n → H n X) p (sym q) (reduce (d +' d) α²)
  ∙ cong (subst (λ n → H n X) (sym q))
      (substCommSlice (λ n → Z.coHom n X) (λ n → H n X) (λ n → reduce n) p α²)
  where
  d = 2 + k
  X = HI.HopfInvariantPush k (fst f)
  α = HI.Hopfα k f
  α² = HI.⌣-α k f
  e = +'≡+ d d
  p : d +' d ≡ 4 + (k + k)
  p i = suc (suc (suc (+-suc k k i)))
  q : d + d ≡ 4 + (k + k)
  q = cong (λ n → suc (suc n)) (+-suc k (suc k) ∙ cong suc (+-suc k k))

positive-cup : ∀ n m → KCompare (suc n) (suc m)
positive-cup n m = extend-raw n m (raw-cup n m)

cone-cup-comparison : ∀ k (f : I.AttachingMap k) → R.Cone.CupCompatibility k f
cone-cup-comparison k f = cone-specialize k f (positive-cup (suc k) (suc k))
