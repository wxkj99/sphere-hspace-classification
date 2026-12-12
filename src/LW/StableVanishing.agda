{-# OPTIONS --safe --lossy-unification #-}
module LW.StableVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ ; subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf
  using (RP→EM-ℤ/2-CharacIso ; RP→EM-ℤ/2-CharacIso∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Compat using (RP∞' ; EM₁-ℤ/2→RP∞' ; inrR)
open import LW.Compat.Connected using (isConnected→∙)
open import LW.Steenrod.Base using (SteenrodFun ; S ; ∑RP∞' ; ∑RP∞'const)
open import LW.Steenrod.SumTemp2 using (projˣ ; lastˣ)
open import LW.CohBase
open import LW.CohKunneth using (coefficient ; coefficient-β)
open import LW.AdemParameters using (Vanishing)
open PlusBis

opaque
  -- The right vertex of the relational unordered join is the family of
  -- reflexivity paths. No point of the unordered pair is chosen.
  S-zero : (X : RP∞' ℓ-zero) (n : fst X → ℕ)
    → S X n (λ x → 0ₖ (n x)) ≡ 0ₖ (∑RP∞' X n)
  S-zero X n = snd (SteenrodFun X n) (λ x → 0ₖ (n x)) (inrR (λ _ → refl))

  totalEM-zero : (n : ℕ) (x : EM ℤ/2 1)
    → totalEM n x (0ₖ n) ≡ 0ₖ (n +' n)
  totalEM-zero n x =
    cong (subst (EM ℤ/2) (∑RP∞'const (EM₁-ℤ/2→RP∞' x) n))
      (S-zero (EM₁-ℤ/2→RP∞' x) (λ _ → n))
    ∙ subst-EM-0ₖ {G = ℤ/2} (∑RP∞'const (EM₁-ℤ/2→RP∞' x) n)

  last-zero : ∀ {ℓ} (A : ℕ → Type ℓ) (a : (n : ℕ) → A n) (N : ℕ)
    → lastˣ A N (0ˣ A a N) ≡ a N
  last-zero A a zero = refl
  last-zero A a (suc N) = refl

  proj-zero : (N d : ℕ) (p : d ≤ N)
    → projˣ (EM ℤ/2) N d p (0ˣ (EM ℤ/2) 0ₖ N) ≡ 0ₖ d
  proj-zero N d (zero , p) =
    cong (subst (EM ℤ/2) (sym p)) (last-zero (EM ℤ/2) 0ₖ N)
    ∙ subst-EM-0ₖ {G = ℤ/2} (sym p)
  proj-zero zero d (suc k , p) = ⊥.rec (snotz p)
  proj-zero (suc N) d (suc k , p) = proj-zero N d (k , cong predℕ p)

raw-coefficient : (n d : ℕ) → d ≤ n +' n → EM ℤ/2 n → EM ℤ/2 d
raw-coefficient n d p y = projˣ (EM ℤ/2) (n +' n) d p
  (Iso.fun (RP→EM-ℤ/2-CharacIso (n +' n)) (λ x → totalEM n x y))

opaque
  raw-coefficient-zero : (n d : ℕ) (p : d ≤ n +' n)
    → raw-coefficient n d p (0ₖ n) ≡ 0ₖ d
  raw-coefficient-zero n d p =
    cong (λ f → projˣ (EM ℤ/2) (n +' n) d p
      (Iso.fun (RP→EM-ℤ/2-CharacIso (n +' n)) f))
      (funExt (totalEM-zero n))
    ∙ cong (projˣ (EM ℤ/2) (n +' n) d p)
        (RP→EM-ℤ/2-CharacIso∙ (n +' n))
    ∙ proj-zero (n +' n) d p

  -- EM n is (n-1)-connected and EM d is a d-type. With d<n,
  -- the type of pointed maps between them is a proposition.
  below-connected-map : (n d : ℕ) → d < n
    → (f : EM∙ ℤ/2 n →∙ EM∙ ℤ/2 d) → fst f ≡ (λ _ → 0ₖ d)
  below-connected-map n d (k , q) f = cong fst
    (isConnected→∙ {A = EM∙ ℤ/2 n} {B = EM∙ ℤ/2 d}
      (suc n) zero (isConnectedEM n) target-level f (const∙ (EM∙ ℤ/2 n) (EM∙ ℤ/2 d)))
    where
    target-level : isOfHLevel (suc n + zero) (EM ℤ/2 d)
    target-level = subst (λ j → isOfHLevel j (EM ℤ/2 d))
      (+-suc k (suc d) ∙ cong suc q ∙ sym (+-zero (suc n)))
      (isOfHLevelPlus k (hLevelEM ℤ/2 d))

  raw-coefficient-vanishes : (n d : ℕ) (p : d ≤ n +' n) → d < n
    → (y : EM ℤ/2 n) → raw-coefficient n d p y ≡ 0ₖ d
  raw-coefficient-vanishes n d p d<n = funExt⁻
    (below-connected-map n d d<n (raw-coefficient n d p , raw-coefficient-zero n d p))

  vanish : Vanishing ℓ-zero
  vanish n d p d<n = ST.elim (λ _ → isSetPathImplicit) λ f →
    coefficient-β (n +' n) d p (λ xw → totalEM n (fst xw) (f (snd xw)))
    ∙ cong ∣_∣₂ (funExt (λ w → raw-coefficient-vanishes n d p d<n (f w)))
