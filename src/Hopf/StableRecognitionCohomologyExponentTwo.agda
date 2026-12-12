{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionCohomologyExponentTwo where

-- Every exponent-two abelian coefficient group gives exponent-two EM
-- spaces and cohomology, including genuinely dependent coefficients.
-- The pinned library already proves the general EM2 induction; no
-- finite basis or trivial monodromy is needed here.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms using (GroupIso; IsGroupHom)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; -ₖ_; rCancelₖ)
import Cubical.Homotopy.EilenbergMacLane.Order2 as Order2
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionLocalCohomology as Local

ExponentTwo : ∀ {ℓ} → AbGroup ℓ → Type ℓ
ExponentTwo G = (x : fst G) → AbGroupStr._+_ (snd G) x x ≡ AbGroupStr.0g (snd G)

module At {ℓ : Level} (G : AbGroup ℓ) (two : ExponentTwo G) where
  private
    module G = AbGroupStr (snd G)

  inverse-fixed : (x : fst G) → G.- x ≡ x
  inverse-fixed x = GroupTheory.·CancelR (AbGroup→Group G) x
    (G.+InvL x ∙ sym (two x))

  module General = Order2.EM2 G inverse-fixed

  EM-inverse-fixed : (n : ℕ) (x : EM G n) → -ₖ_ {G = G} {n = n} x ≡ x
  EM-inverse-fixed zero = inverse-fixed
  EM-inverse-fixed (suc n) = General.-ₖConst n

  EM-double : (n : ℕ) (x : EM G n) → _+ₖ_ {G = G} {n = n} x x ≡ 0ₖ n
  EM-double zero = two
  EM-double (suc n) x = cong (_+ₖ_ {G = G} {n = suc n} x)
    (sym (EM-inverse-fixed (suc n) x)) ∙ rCancelₖ (suc n) x

  cohomology-double : ∀ {ℓ'} (A : Type ℓ') (n : ℕ) → ExponentTwo (E.coHomGr n G A)
  cohomology-double A n = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (funExt λ a → EM-double n (f a)))

module Dependent (B : Type) (C : B → AbGroup ℓ-zero) (two : (b : B) → ExponentTwo (C b)) where
  module H = Local.At B C

  local-double : (n : ℕ) → ExponentTwo (H.group n)
  local-double n = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (funExt λ b → At.EM-double (C b) (two b) n (f b)))

along-group-iso : ∀ {ℓ ℓ'} {G : AbGroup ℓ} {H : AbGroup ℓ'}
  → GroupIso (AbGroup→Group G) (AbGroup→Group H) → ExponentTwo H → ExponentTwo G
along-group-iso e two x = isoFunInjective (fst e) _ _
  (IsGroupHom.pres· (snd e) x x ∙ two (Iso.fun (fst e) x) ∙ sym (IsGroupHom.pres1 (snd e)))
