{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Detection where

open import Hopf.Projective.Base
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Connectivity using (pointed-level)
open import Hopf.Deloop.Base using (loops; Map)
open import Hopf.Deloop.Projective using (quotient; factor; base-law)
open import Hopf.PrimaryFiber using (F)
open import Hopf.Squares using (component∙; componentH)
open import LW.Stability using (loop-component)
open import Hopf.Projective.Powers renaming (nonzero to power-nonzero)
open import Hopf.Projective.Comparison as Comp using (Y; module Test)
import Hopf.Projective.Construction as Build

private variable X : Type

module Critical (b : ℕ) where
  open Build.At b using (j; h; d) renaming (coeff to ρ)
  pos = pow2-positive j
  rep = Test.coefficient b

  Sq : Gr.G X → Gr.G X
  Sq (n , a) = n + h , sqClass n h a

  module Quot (i : ℕ) (enough : h ≤ i) where
    t = i + h
    private
      operation : ∀ k → Map (k + i) (k + t)
      operation k = component∙ (k + i) (k + t)

      descent : ∀ k → ST.∣ loops k i t (fst (operation k)) ∣₂ ≡ ST.∣ fst (component∙ i t) ∣₂
      descent zero = refl
      descent (suc k) = cong (ST.map (loops k i t)) (loop-component r n bound (ι r)) ∙ descent k
        where
        r = k + i
        n = k + t
        bound : n ≤ r +' r
        bound = subst (n ≤_) (+-assoc k i r ∙ sym (+'≡+ r r))
          (≤-+-≤ ≤-refl (≤-+-≤ ≤-refl (≤-trans enough ≤SumRight)))

    Q : ∀ k → RP → Map i t
    Q k = quotient k i t (λ _ → operation k)

    value : ∀ k (f : X → RP) (g : X → K i) → H t X
    value k f g = ST.∣ (λ w → fst (Q k (f w)) (g w)) ∣₂

    opaque
      origin : ∀ k → ST.∣ fst (Q k (O 1)) ∣₂ ≡ ST.∣ fst (component∙ i t) ∣₂
      origin k = base-law k i t (λ _ → operation k) ∙ descent k

      product-law : ∀ {X : Type} k (f : X → RP) (g : X → K i) →
        let open Gr X in let open On X in
        Sq (tag k (power k f) • tag i ST.∣ g ∣₂)
          ≡ tag k (power k f) • tag t (value k f g)
      product-law {X} k f g = cong Sq (sym (multiple k i f ST.∣ g ∣₂))
        ∙ cong (λ n → tag n (componentH (k + i) n (timesAlong k i f ST.∣ g ∣₂))) (sym (+-assoc k i h))
        ∙ cong (tag _) (factor k i t (λ _ → operation k) f ST.∣ g ∣₂)
        ∙ multiple k t f (value k f g)
        where open Gr X
              open On X

  module T = Test b
  open Quot h ≤-refl using (Q; value; origin; product-law)

  private
    module Z = Comp.At.U j
    module W = Z.Shift (Z.C × K h) fst
    open W using (τ; fixed) renaming (U to V)
    open Gr V

    g : V → K h
    g w = snd (snd w)

    -- Translation by z with zᵈ = 0 fixes uᵈ and hence the quotient by uᵈ.
    invariant : value d τ g ≡ value d fst g
    invariant = W.cancel d _ _ (sym (product-law d τ g)
        ∙ cong (λ a → Sq (tag d a • tag h ST.∣ g ∣₂)) fixed ∙ product-law d fst g)

    constant : PT.∥ Q d ≡ (λ _ → Q d (O 1)) ∥₁
    constant = PT.map (λ r → Z.extend d ≤-refl
      (pointed-level 1 d (lower-connectivity (suc-≤-suc pos) (isConnectedEM h)) (hLevelEM ℤ/2 d))
      (Q d) (Q d (O 1)) (λ c → →∙Homogeneous≡ (isHomogeneousEM d)
        (funExt λ v → funExt⁻ r (O 1 , c , v)))) (Iso.fun ST.PathIdTrunc₀Iso invariant)

    diagonal : value d (λ u → u) ρ ≡ x d
    diagonal = PT.rec (ST.squash₂ _ _) (λ e →
      cong (λ f → ST.∣ (λ u → fst (f u) (ρ u)) ∣₂) e ∙ cong (pull d ρ) (origin d)
        ∙ cong (sqClass h h) rep ∙ square h) constant

  opaque
    -- If Sqʰ D vanishes, cancel xʰ and restrict the quotient to u = 0.
    nontrivial : (w : Build.At.Witness b) → ¬ (sqClass (suc d) h T.D ≡ zeroH (suc d + h))
    nontrivial w q = power-nonzero d (σ-reflect d (pow2-positive (suc j)) (O 1) _
      (sym (T.project w) ∙ sym (cong (pull (suc d) T.b) (M.origin h))
        ∙ cong (pull (suc d) (λ y → O 1 , y)) vanish))
      where
      module M = Quot (suc h) (≤-suc ≤-refl)
      vanish : M.value {RP × Y} h fst (λ u → T.b (snd u)) ≡ zeroH (suc d)
      vanish = Over.regular Y h (suc d) _ (zeroH _)
        (cong (Gr.tag _ _) (subst (λ (n , a) → a ≡ zeroH n)
          (cong Sq T.product ∙ M.product-law h fst (λ u → T.b (snd u))) q
          ∙ sym (Cup.⌣-0ₕ {G'' = ℤ/2Ring} h (suc d) (pull h fst (x h)))))

    -- On the diagonal, Sqʰ(xᵈ · xʰ) = xᵈ · xᵈ.
    output : sqClass (d + h) h (x (d + h)) ≡ x ((d + h) + h)
    output = L.same (cong Sq (sym (mul h _ rep)) ∙ product-law d (λ u → u) ρ
      ∙ mul d _ diagonal ∙ cong (λ n → L.tag n (x n)) (+-assoc d h h))
      where
      module L = Gr RP
      mul : ∀ n a → a ≡ x n
        → L.tag d (pull d (λ u → u) (x d)) L.• L.tag n a ≡ L.tag (d + n) (x (d + n))
      mul n a e = cong (L.tag _) (cong₂ (cupH d n) (pull-id d (x d)) e ∙ eRP∞^-comp d n)
        ∙ cong (λ i → L.tag i (x i)) (+'≡+ d n)

module At (k : ℕ) (w : Comp.At.Witness k) where
  open Comp.At k hiding (off)
  off = Comp.At.off k w
  nonzero = Critical.nontrivial k w

  opaque
    on : (η : H (m + h) (F j m)) → ¬ (applied h η ≡ zeroH (m + h))
      → ¬ (sqClass (m + h) h (pull (m + h) (g w) η) ≡ zeroH ((m + h) + h))
    on η q bad = power-nonzero ((d + h) + h) (sym (Critical.output k) ∙
      σ-reflect ((d + h) + h) (≤-trans (pow2-positive j) ≤SumRight) (O 1) _
        (sym (suspend-square (d + h) h ≤SumRight (x (d + h)))
          ∙ cong (sqClass (m + h) h) (sym (critical w η q)) ∙ bad))
