{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Triple.Rows where

-- All rows use the same fiber of the lower squares.
open import Topology
open import Cubical.Data.List.Base using (List)
open import Hopf.Dimensions using (pow2)
open import Hopf.PrimaryFiber
open import Hopf.Adem
open import Hopf.ModTwo using (each; module Linear)
open import Hopf.Triple.Degrees using (Label; Cell; Row; Shape; interval; deg; dimension; height)
open import Hopf.Triple.Certificate using (Line)
import Hopf.Triple.Relation as R
import Hopf.Triple.Extension as Ext

module Coordinates (j m : ℕ) where
  private T = B j m

  β : ∀ c → H (c + m) T
  β zero = zeroH _
  β (suc i) with ≤Dec (2 + i) (pow2 (suc j))
  ... | yes h = ST.∣ (λ y → y (locate j i h)) ∣₂
  ... | no _ = zeroH _

  pulls : ∀ c → 0 < c → c < pow2 (suc j)
    → pull (c + m) (primary j m) (β c) ≡ componentH m (c + m) (ι m)
  pulls zero bad _ = Empty.rec (¬-<-zero bad)
  pulls (suc i) _ b with ≤Dec (2 + i) (pow2 (suc j))
  ... | yes h = refl
  ... | no bad = Empty.rec (bad b)

module At (k : ℕ) where
  j = 3 + k
  h = height k
  d = dimension k
  m = suc d
  target = m + d
  dyadic : d ≡ pow2 (suc j)
  dyadic = refl

  T = B j m
  ΩT = ΩB j m
  X = F j m
  module E = Ext.At j m

  index : Label → ℕ
  index = deg k
  level : Label → ℕ
  level x = d ∸ index x
  n : Label → ℕ
  n x = m + level x

  ok : Row → Type
  ok = Line snd

  open Coordinates j m public

  term : ∀ N → Cell → H N T
  term N (y , z) = componentH (index z + m) N (β (index z))

  row : ∀ N → List Cell → H N T
  row N = Linear.listSum {T} N (term N)

  Realizes : ∀ N → List Cell → H N X → Type
  Realizes N ps η = E.Face N η (row (suc N) ps)

  module AtRow (x : Label) (ps : List Cell) (valid : ok (x , ps)) where
    module A = R.RowAt k snd x ps valid
    open A public using (a; e; a-positive; a-below; e-positive; e-below; degree; grades; shape-of)
    N = n x

    private
      θ = row (suc N) ps
      P = primary j m

      word : Cell → H (suc N) (K m)
      word (y , z) = Words.pair m (suc N) (ι m) (index z)

      opaque
        pull-term : ∀ p → Shape snd x p → pull (suc N) P (term (suc N) p) ≡ word p
        pull-term (y , z) sh = component-natural (c + m) (suc N) P (β c)
          ∙ cong (componentH (c + m) (suc N)) (pulls c (fst bounds) (snd bounds))
          where
          c : ℕ
          c = index z
          bounds : (0 < c) × (c < d)
          bounds = interval k z (sh .fst)

        null : pull (suc N) P θ ≡ zeroH (suc N)
        null = distribute (pull (suc N) P) refl (pull-add (suc N) P)
          (term (suc N)) word ps (each ps shape-of pull-term)
          ∙ A.cancels m (suc N) (ι m) (+-suc m e)

    opaque
      exists : PT.∥ Σ[ η ∈ H N X ] Realizes N ps η ∥₁
      exists = E.realize (d + e) θ null
