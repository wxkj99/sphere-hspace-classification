{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Pair.Obstruction where

-- Cancel uᵈ before setting u = 0. A nonzero diagonal coefficient would force t² = 0.
open import Topology
open import Cubical.HITs.Sn using (S₊; ptSn)
open import Cubical.Cohomology.EilenbergMacLane.Base using (rUnitₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (0ₕ-⌣)
open import LW.CohBase
open import LW.Steenrod.Base using (product-β)
open import LW.Division using (value; RP; u)
open import LW.StableAlgebra using (pull-cup; pull-compose; raise)
open import Hopf.ModTwo using (plus)
open import Hopf.Grading using (module Gr)
open import Hopf.Pair.Sphere using (generator; module Bottom)
open import Hopf.Pair.Diagonal using (module Compare)
open import LW.Coefficients using (module Horner)
open import Hopf.Squares using (native-unit)
open import Hopf.Projective.Powers using (x; times; module On; cases)
open import HSpace.SquareGap
open import Hopf.Deloop using (monomial; module Stable)
open import Hopf.Deloop.Base using (K)

module At (d : ℕ) (pos : 2 ≤ d) (P : Plane d) where
  open Plane P
  A = d +' d
  N = d +' A

  private
    lo : 0 < d
    lo = ≤-trans (≤-suc ≤-refl) pos

    above : (a : H N C) → a ≡ zeroH N
    above = subst (λ n → (z : H n C) → z ≡ zeroH n) (sym (+'≡+ d A))
      (off A (≤-trans lo bigger′) (λ p → <→≢ bigger (sym p)))
      where
      bigger : d < A
      bigger = subst (suc d ≤_) (sym (+'≡+ d d)) (≤-+ʳ lo)
      bigger′ : d ≤ A
      bigger′ = ≤-trans (≤-suc ≤-refl) bigger

    multiply : ∀ n y → monomial d n y ≡ cupH d n (pullH {W = RP × C} d fst (x d)) y
    multiply n y = Gr.read-grade (RP × C) (sym (+'≡+ d n)) (On.multiple (RP × C) d n fst y)

    top : value A (T d t) ≡ t²
    top = cong ST.∣_∣₂ (funExt λ u → product-β d (λ _ → fst a u))

    first = monomial d d (pullH {W = RP × C} d snd t)
    swap : S₊ d × RP → RP × C
    swap (a , b) = b , j a

    bottom : pullH A swap first ≡ cupH d d (pullH d fst e) (pullH d snd (x d))
    bottom = cong (pullH A swap) (multiply d (pullH d snd t))
      ∙ pull-cup d d swap (pullH d fst (x d)) (pullH d snd t)
      ∙ cong (λ u → cupH d d u (pullH d fst e)) (pull-compose d fst swap (x d))
      ∙ same (comm (tag d (pullH d snd (x d))) (tag d (pullH d fst e)))
      where open Gr (S₊ d × RP)

    open Horner C d renaming (P to partial)
    B = RP × C
    y = pullH {Z = C} {W = B} d snd t
    q = sym (+'≡+ d d)

    middle : ∀ i → i < d → partial t (i + d) ≡ times i d y
    middle zero h = start t d ≤-refl ∙ cong (pullH d snd) (native-unit d t)
    middle (suc i) h =
      cong₂ (plus _) (cong (raise _ u) (middle i (<-trans ≤-refl h)))
        (cong (pullH _ snd) (gap-left gap (suc i) zero-<suc h _))
      ∙ rUnitₕ _ _

    last : ∀ i → 0 < i → i ≤ d → partial t (i + d) ≡ plus _ (times i d y) (pullH _ snd (componentH d (i + d) t))
    last zero h = Empty.rec (¬-<-zero h)
    last (suc i) _ h = cong (λ x → plus _ (raise _ u x) (pullH _ snd (componentH d (suc i + d) t)))
      (middle i h)

    tail = componentH d A t

    opaque
      ends : T d t ≡ plus A first (pullH A snd tail)
      ends = expansion t ∙ Gr.same B (cong (λ j → Gr.tag B j (partial t j)) (sym q)
         ∙ cong (Gr.tag B _) (last d lo ≤-refl)
         ∙ (λ i → Gr.tag B (q i) (plus (q i) (subst-filler (λ n → H n B) q (times d d y) i)
            (pullH _ snd (componentH d (q i) t)))))

    base = j (ptSn d)
    eg : e ≡ generator d
    eg = cong ST.∣_∣₂ (Bottom.identify d ((λ x → fst a (j x)) , snd a) nonzero)

  module _ (θ : K (suc d) → K (suc d + d)) where
    open Stable d pos θ hiding (A; N)

    private
      natural : ∀ {Z W : Type} (f : Z → W) (y : H A W) → op (pullH A f y) ≡ pullH N f (op y)
      natural f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

      reduce : op (T d t) ≡ op first
      reduce = cong (op {RP × C}) ends ∙ add first (pullH A snd tail)
        ∙ cong (plus N (op first)) (natural {RP × C} snd tail ∙ cong (pullH N snd) (above (op tail)))
        ∙ rUnitₕ N (op first)

    opaque
      transfer : Van t → Van (x d)
      transfer van = sphere-detect e eg (x d) (cong (op {S₊ d × RP}) (sym bottom)
        ∙ natural swap first ∙ cong (pullH N swap) (finish (Compare.diagonal d pos j conn a nonzero Θ
          (sphere-zero e eg base t van))))
        where
        finish : (Σ[ z ∈ H d RP ] op (T d t) ≡ cupH d A (pullH d fst z) (T d t))
          → op first ≡ zeroH N
        finish (z , path) = decide (cases d z)
          where
          decide : (z ≡ zeroH d) ⊎ (z ≡ x d) → op first ≡ zeroH N
          decide (inl nil) = sym reduce ∙ path
            ∙ cong (λ y → cupH d A (pullH d fst y) (T d t)) nil
            ∙ 0ₕ-⌣ {G'' = ℤ/2Ring} d A (T d t)
          decide (inr gen) = Empty.rec (square (sym top ∙ leading base t van (T d t)
            (sym reduce ∙ path ∙ cong (λ y → cupH d A (pullH d fst y) (T d t)) gen
             ∙ sym (multiply A (T d t)))))
