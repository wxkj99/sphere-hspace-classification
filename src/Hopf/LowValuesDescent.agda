module Hopf.LowValuesDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Hopf.Dimensions using (pow2)
import Hopf.PrimaryFiber as F

-- Forgetting the last primary nullhomotopy preserves every cohomology
-- class through degree b + 2^(j+1) - 2. No calculation of the kernel
-- of the algebraic boundary is needed for this direction.
module Drop (j b : ℕ) where
  k = suc j
  drop = F.forget j k b ≤-sucℕ
  private
    Null : F.K b → ℕ → Type
    Null x l = F.s (pow2 l) b .fst x ≡ 0ₖ {G = ℤ/2} (b + pow2 l)

    extend : (v : F.F j b) → Null (v .fst) k → ∀ l → l ≤ k → Null (v .fst) l
    extend (x , p) w l h with ≤-split h
    ... | inl low = λ i → p i l (pred-≤-pred low)
    ... | inr path = subst (Null x) (sym path) w

    last : (v : F.F k b) → Null (v .fst) k
    last v i = v .snd i k ≤-refl

    agree : (v : F.F k b) (l : ℕ) (h : l ≤ k) →
      extend (drop v) (last v) l h ≡ (λ i → v .snd i l h)
    agree (x , p) l h with ≤-split h
    ... | inl low = λ i s → p s l (isProp≤ (≤-trans (pred-≤-pred low) ≤-sucℕ) h i)
    ... | inr path = fromPathP {A = λ i → Null x (path (~ i))}
      (λ i s → p s (path (~ i)) (proof i))
      where
      proof : PathP (λ i → path (~ i) ≤ k) ≤-refl h
      proof = toPathP (isProp≤ _ _)

    join : (v : F.F j b) → Null (v .fst) k → F.F k b
    join v w = v .fst , λ i l h → extend v w l h i

    back : (v : F.F k b) → join (drop v) (last v) ≡ v
    back v i = v .fst , λ s l h → agree v l h i s

    conn : ∀ n → 2 + n ≤ b + pow2 k → (x : F.K b) → isConnected (2 + n) (Null x k)
    conn n (r , p) x = isConnectedSubtr (2 + n) r
      (subst (λ t → isConnected t (Null x k)) (sym p)
        (isConnectedPath (b + pow2 k) (isConnectedEM {G' = ℤ/2} (b + pow2 k)) _ _))

  descend : ∀ n → 2 + n ≤ b + pow2 k → F.H n (F.F k b) → F.H n (F.F j b)
  descend n le = ST.map λ f v → Tr.rec (hLevelEM ℤ/2 n) (λ w → f (join v w)) (conn n le (v .fst) .fst)

  section : ∀ n (le : 2 + n ≤ b + pow2 k) (η : F.H n (F.F k b)) →
    F.pull n drop (descend n le η) ≡ η
  section n le = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ v →
    cong (Tr.rec (hLevelEM ℤ/2 n) (λ w → f (join (drop v) w)))
      (conn n le (v .fst) .snd Tr.∣ last v ∣ₕ) ∙ cong f (back v))

  bound : ∀ e → suc e < pow2 k → 2 + (b + e) ≤ b + pow2 k
  bound e le = subst (_≤ b + pow2 k) (+-suc b (suc e) ∙ cong suc (+-suc b e)) (≤-+ˡ {k = b} le)
