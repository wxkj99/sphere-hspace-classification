{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Triple.Assemble where

-- The sum descends along F → Kₘ, vanishes on the suspended cone and survives on ΣRP.
open import Topology
open import Cubical.Data.List.Base using (List; []; _∷_)
open import LW.Stability using (post)
open import Hopf.Lifting using (primary-lift; kernel→image)
open import Hopf.PrimaryFiber
open import Hopf.Squares
open import Sphere.Suspension using (σ)
open import Hopf.Projective.Powers using () renaming (x to power)
import Hopf.Projective.Comparison as C
open import Hopf.ModTwo using (All; module Linear)
import HSpace.SquareGap as Cone
open import Hopf.Triple.Degrees using (Row; Off; off-height)
open import Hopf.Triple.Tables
import Hopf.Triple.Rows as Rows
import Hopf.Triple.Columns as Columns
import Hopf.Triple.Detection as Detection

module At (k : ℕ) where
  open Rows.At k
  open Columns.At k using (module Element; entry; total; cancels)
  module Comp = C.At (2 + k)

  module Gap (Y : Type) (f : Y → X)
             (gap : Cone.Gap m d Y)
             (compare : ∀ θ → post m target θ (pull m f (u j m)) ≡ zeroH target
               → post m target θ (σ d (power d)) ≡ zeroH target)
             (w : Comp.Witness) where
    open Detection.At k w using (r; ps; valid; module Tst; module Row; special)
    g = Comp.g w

    private
      PartialSum : List Row → Type
      PartialSum xs = Σ[ ξ ∈ H target X ]
        (E.Face target ξ (total xs)) × (pull target f ξ ≡ zeroH target) × (pull target g ξ ≡ zeroH target)

      sum-zero : ∀ {Z : Type} (q : Z → X) u v → pull target q u ≡ zeroH target
        → pull target q v ≡ zeroH target → pull target q (plus target u v) ≡ zeroH target
      sum-zero q u v a b = pull-add target q u v ∙ cong₂ (plus target) a b ∙ zero-plus target

      ordinary : ∀ xs → All ok xs → All (λ t → Off (t .fst)) xs → PT.∥ PartialSum xs ∥₁
      ordinary [] _ _ = PT.∣ zeroH target , E.empty-face (d + d) , refl , refl ∣₁
      ordinary ((x , qs) ∷ xs) good small = PT.map2 combine A.exists (ordinary xs (good .snd) (small .snd))
        where
        module A = AtRow x qs (good .fst)
        apart : ¬ (A.e ≡ h)
        apart path = off-height k x (small .fst)
          (inj-m+ {m = h} (cong (_+ A.a) (sym path) ∙ A.degree ∙ dyadic))

        combine : (Σ[ η ∈ H A.N X ] Realizes A.N qs η) → PartialSum xs
          → PartialSum ((x , qs) ∷ xs)
        combine (η , path) (v , res , kill , miss) = plus target S.out v ,
          E.add (d + d) S.out v (entry (x , qs)) (total xs) S.restricted res ,
          (sum-zero f S.out v (S.kills f (gap A.e A.e-positive A.e-below _)) kill) ,
          (sum-zero g S.out v (S.kills g (Tst.off A.e A.e-positive A.e-below apart η)) miss)
          where module S = Element x qs (good .fst) η path

      finish : (Σ[ η ∈ H (n r) X ] Realizes (n r) ps η)
        → PartialSum rest → Empty.⊥
      finish (η , path) (v , res , kill , miss) =
        PT.rec Empty.isProp⊥ descend (kernel→image j m target zero-<suc endpoint RHS null)
        where
        module S = Element r ps valid η path
        RHS : H target X
        RHS = plus target S.out v
        null : restrict j m target RHS ≡ zeroH target
        null = E.kill (d + d) RHS (total rows)
          (E.add (d + d) S.out v (entry (r , ps)) (total rest) S.restricted res) cancels
        killed : pull target f RHS ≡ zeroH target
        killed = sum-zero f S.out v (S.kills f (gap Row.e Row.e-positive Row.e-below _)) kill
        endpoint : 2 + target ≤ suc (m + m)
        endpoint = suc-≤-suc (subst (_≤ m + m) (+-suc m d) ≤-refl)
        descend : Σ[ θ ∈ (K m → K target) ] (pull target (p j m) ST.∣ θ ∣₂ ≡ RHS) → Empty.⊥
        descend (θ , q) = special η path
          (sym (component-natural (n r) target g η)
           ∙ sym (Linear.runit {C.Y} target _)
           ∙ cong (plus target (pull target g S.out)) (sym miss)
           ∙ sym (pull-add target g S.out v) ∙ cong (pull target g) (sym q)
           ∙ cong (post m target θ) (Comp.project w)
           ∙ compare θ (cong (pull target f) q ∙ killed))

    opaque
      reject : Empty.⊥
      reject = PT.rec Empty.isProp⊥ (λ witness → PT.rec Empty.isProp⊥ (finish witness)
        (ordinary rest (row-test .snd) only-height)) Row.exists

  obstruction : (Y : Type) (v : H m Y)
    → Cone.Gap m d Y
    → (∀ θ → post m target θ v ≡ zeroH target → post m target θ (σ d (power d)) ≡ zeroH target)
    → Empty.⊥
  obstruction Y v gap agree = PT.rec2 Empty.isProp⊥ use (primary-lift j m Y gap v) Comp.exists
    where
    use : (Σ[ f ∈ (Y → X) ] pull m f (u j m) ≡ v) → Comp.Witness → Empty.⊥
    use (f , covers) = Gap.reject Y f gap
      (λ θ van → agree θ (cong (post m target θ) (sym covers) ∙ van))
