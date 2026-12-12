module Hopf.Main where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int using (pos)
open import Hopf.Invariant public using (AttachingMap; H)
open import Hopf.Dimensions public using (Allowed)
open import Hopf.Conclusion public using (Odd; AllowedPred)
open import Hopf.Conclusion using (conclude; lowerAllowed; one-is-odd)
open import Hopf.Obstruction using (primary-even; secondary-even)

-- Main theorem, d = 2 + k. The top-level proof has no interaction holes;
-- the open mathematical obligations are in the imported research modules.
odd-Hopf-invariant : (k : ℕ) (f : AttachingMap k) → Odd (H k f) → Allowed (2 + k)
odd-Hopf-invariant = conclude primary-even secondary-even

-- H(f) = +1 implies n ∈ {1,3,7}, for n = 1 + k ≥ 1.
Hopf-invariant-one : (k : ℕ) (f : AttachingMap k) → H k f ≡ pos 1 → AllowedPred (1 + k)
Hopf-invariant-one k f unit = lowerAllowed (odd-Hopf-invariant k f (one-is-odd {H k f} unit))
