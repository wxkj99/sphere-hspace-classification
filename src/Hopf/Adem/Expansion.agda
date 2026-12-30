{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Adem.Expansion where

open import Topology
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; T; pullH; componentH)
open import LW.Division using (RP) renaming (u to uH)
open import LW.StableAlgebra using (raise; pull-add; raise-add)
open import LW.Coefficients using (module Horner)
open import Hopf.Squares using (entry-add)
open import Cubical.Algebra.AbGroup.Base using (move4)
open import Hopf.ModTwo using (plus; module Linear)

module Total (W : Type) (m : ℕ) where
  open Horner W m

  opaque
    T-add : ∀ (x y : H m W) → T m (plus m x y) ≡ plus _ (T m x) (T m y)
    T-add x y = expansion (plus m x y) ∙ agree (m +' m) ∙ sym (cong₂ (plus _) (expansion x) (expansion y))
      where
      agree : ∀ n → P (plus m x y) n ≡ plus n (P x n) (P y n)
      agree zero = cong (pullH _ snd) (entry-add m 0 x y) ∙ pull-add _ snd _ _
      agree (suc n) = cong₂ (plus _) (cong (raise _ uH) (agree n) ∙ raise-add _ uH _ _)
        (cong (pullH _ snd) (entry-add m (suc n) x y) ∙ pull-add _ snd _ _)
        ∙ move4 _ _ _ _ (plus _) (E.assocₕ _) (E.commₕ _)

  -- Track the remaining exponent p by p + i = m, avoiding truncated subtraction.
  module Integrate {X : Type} (D : ℕ) (F : ∀ n → ℕ → H n (RP × W) → H D X)
      (linear : ∀ n p a b → F n p (plus n a b) ≡ plus D (F n p a) (F n p b))
      (shift : ∀ n p a → F (suc n) p (raise n uH a) ≡ F n (suc p) a) where
    open Linear {X} D using (V; sum; _⊞_)
    opaque
      integrate : ∀ x (t : ℕ → V)
        → (∀ i p → p + i ≡ m → F (i + m) p (pullH _ snd (componentH m (i + m) x)) ≡ t i)
        → F (m +' m) 0 (T m x) ≡ sum m t
      integrate x t at = cong (F _ 0) (expansion x)
        ∙ cong (λ n → F n 0 (P x n)) (+'≡+ m m) ∙ go m 0 refl
        where
        go : ∀ k p → p + k ≡ m → F (k + m) p (P x (k + m)) ≡ sum k t
        go zero p e = cong (F m p) (start x m ≤-refl) ∙ at zero p e
        go (suc k) p e = linear _ p (raise _ uH (P x (k + m))) (pullH _ snd (componentH m (suc k + m) x))
          ∙ cong₂ _⊞_ (shift (k + m) p (P x (k + m)) ∙ go k (suc p) (sym (+-suc p k) ∙ e))
                      (at (suc k) p e)
