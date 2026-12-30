{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Triple.Columns where

open import Basics
open import Cubical.Data.List.Base using (List)
open import Hopf.PrimaryFiber hiding (u)
open import LW.Stability using (stable)
open import Sphere.Suspension using (σ)
open import Hopf.Adem
open import Hopf.ModTwo using (each; module Linear)
open import Hopf.Triple.Degrees using (Label; Cell; Row; Shape)
open import Hopf.Triple.Certificate using (Line)
open import Hopf.Triple.Rows using () renaming (module At to Setup)
open import Hopf.Triple.Transpose
open import Hopf.Triple.Tables
import Hopf.Triple.Relation as R

module At (k : ℕ) where
  open Setup k
  D = suc target
  module Z = Reorder {T} D

  weight : Z.Weight
  weight x y z = Words.pair (index z + m) D (β (index z)) (index y)

  entry : Row → H D T
  entry = Z.value weight

  total : List Row → H D T
  total = Linear.listSum {T} D entry

  opaque
    cancels : total rows ≡ zeroH D
    cancels = Z.transpose weight rs ∙ Linear.vanish {T} D (Z.value (Z.rotate weight)) (columns rs)
      (each (columns rs) column-test cancel)
      where
      rs : List Row
      rs = rows
      cancel : ∀ r → Line fst r → Z.value (Z.rotate weight) r ≡ zeroH D
      cancel (z , ps) good = A.cancels (c + m) D (β c) grade
        where
        module A = R.RowAt k fst z ps good
        c : ℕ
        c = index z
        grade : c + m + suc A.e ≡ D
        grade = +-suc (c + m) A.e ∙ cong suc
          (cong (_+ A.e) (+-comm c m) ∙ sym (+-assoc m c A.e) ∙ cong (m +_) (+-comm c A.e ∙ A.degree))

  module Element (x : Label) (ps : List Cell) (valid : ok (x , ps))
      (η : H (n x) X) (bar : Realizes (n x) ps η) where
    open AtRow x ps valid
    out : H target X
    out = componentH N target η

    opaque
      restricted : E.Face target out (entry (x , ps))
      restricted = cong (σ target) (component-natural N target (ell j m) η)
        ∙ sym (stable N target bound u) ∙ cong (componentH (suc N) D) bar
        ∙ sym (component-natural (suc N) D E.evaluation (row (suc N) ps))
        ∙ cong (pull D E.evaluation) (distribute (componentH (suc N) D)
            (entry-zero (suc N) D) (entry-add (suc N) D) (term (suc N)) w ps (each ps shape-of step))
        where
        u : H N ΩT
        u = restrict j m N η
        w : Cell → H D T
        w (y , z) = weight x y z
        bound : target ≤ N +' N
        bound = subst (target ≤_) (sym (+'≡+ N N)) (≤-+-≤ ≤SumLeft (≤-suc ≤SumLeft))
        step : ∀ t → Shape snd x t → componentH (suc N) D (term (suc N) t) ≡ w t
        step (y , z) sh = cong (λ n → componentH n D (componentH (c + m) n (β c))) (sym grade)
          where
          b c : ℕ
          b = index y
          c = index z
          grade : b + (c + m) ≡ suc N
          grade = +-assoc b c m ∙ cong (_+ m) (grades sh) ∙ cong suc (+-comm e m)

      kills : ∀ {Y : Type} (f : Y → X) → pull N f η ≡ zeroH N → pull target f out ≡ zeroH target
      kills f h₀ = component-natural N target f η ∙ cong (componentH N target) h₀ ∙ entry-zero N target
