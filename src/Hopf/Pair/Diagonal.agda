{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Pair.Diagonal where

-- Compare Θ with multiplication by a class z over the unordered pair.
-- Restriction to the diagonal gives Θ(Tt) = z Tt.
open import Topology
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (0ₖ-⌣ₖ; ⌣ₖ-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ)
open import LW.Cover using (Line; B; Pts; onLine; opposite; atPair; ℤ/2-elim)
import LW.Binary as Binary
open import LW.Steenrod.Base using (norm; product-β; axis; origin)
open import LW.Steenrod.Grading using (⌣ₖ₂; module Graded)
open import LW.CohBase using (H; T; cupH; pullH)
open import Hopf.Pair.Sphere
open import Hopf.Pair.Strips using (module Cells)

module Compare (d : ℕ) (pos : 2 ≤ d) {C : Type} (j : S₊ d → C)
  (conn : isConnectedFun (d + d) j) where
  open Bottom d
  X : Pointed₀
  X = C , j (pt S)

  module _ (t : X →∙ K∙ d) (ne : ST.∣ (λ a → fst t (j a)) ∣₂ ≡ 0ₕ d → Empty.⊥)
    (Θ : K∙ A →∙ K∙ N) where
    private
      module M = Binary.At X (K∙ N)

      P : (I : Line) → (Pts I → C) → K A
      P I f = norm I d (λ i → fst t (f i))

      post : (I : Line) → K∙ A →∙ K∙ N → M.Operation I
      post I u = M.build I (λ f → fst u (P I f))
        (cong (fst u) (cong (λ x → norm I d (λ _ → x)) (snd t) ∙ origin I d) ∙ snd u)
        (λ i x → cong (fst u) (axis I d (opposite I i) (λ j → fst t (M.insert I i x j))
          (cong (fst t) (cong snd (secEq (atPair I i (λ _ → C)) (x , pt X))) ∙ snd t)) ∙ snd u)

      E : (I : Line) → K d → M.Operation I
      E I z = post I (⌣ₖ₂ {d} {A} z , ⌣ₖ-0ₖ {G'' = ℤ/2Ring} d A z)

      view : Iso (M.Operation B) (D N X X)
      view = M.binary

      pair : C → C → Pts B → C
      pair x y = ℤ/2-elim x y

      product : ∀ x y → P B (pair x y) ≡ ⌣ₖ₂ {d} {d} (fst t x) (fst t y)
      product x y = product-β d (λ i → fst t (pair x y i))

      corner : ∀ z x y → at (Iso.fun view (E B z)) (j x) (j y) ≡ at (fst both z) x y
      corner z x y = cong (⌣ₖ₂ {d} {A} z) (product (j x) (j y)
        ∙ cong₂ (⌣ₖ₂ {d} {d}) (funExt⁻ g x) (funExt⁻ g y)) ∙ sym (both-β z x y)
        where g = identify ((λ a → fst t (j a)) , snd t) ne

      test : S₊ d × C → K N
      test (a , y) = fst Θ (⌣ₖ₂ {d} {d} (fst t (j a)) (fst t y))

      family : ST.∣ test ∣₂ ≡ 0ₕ N → (I : Line) → isContr (fiber (E I) (post I Θ))
      family vanish = onLine (λ _ → isPropIsContr)
        (Cells.unique d pos j conn view (E B) (post B Θ) corner
          (λ x y → 0ₖ-⌣ₖ {G'' = ℤ/2Ring} d A (P B (pair x y)))
          (PT.map (λ p a y → cong (fst Θ) (product (j a) y) ∙ funExt⁻ p (a , y)) left)
          (PT.map (λ p x a → cong (fst Θ) (product x (j a)
            ∙ Graded.fiber refl (Graded.comm (d , fst t x) (d , fst t (j a))))
            ∙ funExt⁻ p (a , x)) left))
        where left = Iso.fun ST.PathIdTrunc₀Iso vanish

    diagonal : ST.∣ test ∣₂ ≡ 0ₕ N →
      Σ[ z ∈ H d (K 1) ] (ST.map (λ f x → fst Θ (f x)) (T d ST.∣ fst t ∣₂)
        ≡ cupH d A (pullH d fst z) (T d ST.∣ fst t ∣₂))
    diagonal vanish = ST.∣ (λ b → fst (lifted b)) ∣₂ ,
      cong ST.∣_∣₂ (funExt λ (b , y) i → fst (snd (lifted b) (~ i)) (λ _ → y))
      where
      lifted : (I : Line) → fiber (E I) (post I Θ)
      lifted I = fst (family vanish I)
