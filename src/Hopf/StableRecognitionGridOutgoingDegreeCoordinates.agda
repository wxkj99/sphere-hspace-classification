{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionGridOutgoingDegreeCoordinates where

-- Both ends of an outgoing-entry coordinate respect explicit displayed
-- degree paths.  This retains the complete path-iso definition of into.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridOutgoingInto as Into

private
  function-coordinate : {I : Type} (A : I → Type) (V : Type)
    (f : (i : I) → A i → V) {i j : I} (p : i ≡ j) (x : A i)
    → f j (subst A p x) ≡ f i x
  function-coordinate A V f {i} p = J
    (λ j p → (x : A i) → f j (subst A p x) ≡ f i x)
    (λ x → cong (f i) (substRefl {B = A} x)) p

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R
    module O = Into.Over R

  module At (s : ℕ) (E : G.Grid) where
    private
      Relation : (ℕ × ℕ) → (ℕ × ℕ) → Type
      Relation (p , q) (c , d) = (c ≡ p + suc (suc s)) × (d + suc s ≡ q)

      relation-prop : (a b : ℕ × ℕ) → isProp (Relation a b)
      relation-prop a b = isProp× (isSetℕ _ _) (isSetℕ _ _)

    source : (p q r u c d : ℕ) (pp : p ≡ r) (qq : q ≡ u)
      (old : Relation (p , q) (c , d)) (new : Relation (r , u) (c , d))
      (x : fst (E c d))
      → subst2 (λ p q → fst (G.outgoing s E p q)) pp qq
          (fst (O.into s E p q c d (fst old) (snd old)) x)
        ≡ fst (O.into s E r u c d (fst new) (snd new)) x
    source p q r u c d pp qq old new x = fromPathP (λ i → value (path i))
      where
      Index = Σ (ℕ × ℕ) (λ degree → Relation degree (c , d))
      path : Path Index ((p , q) , old) ((r , u) , new)
      path = ΣPathP ((λ i → pp i , qq i) , isProp→PathP (λ i → relation-prop (pp i , qq i) (c , d)) old new)
      value : (z : Index) → fst (G.outgoing s E (fst (fst z)) (snd (fst z)))
      value ((p , q) , column , row) = fst (O.into s E p q c d column row) x

    target : (p q c d a b : ℕ) (cc : c ≡ a) (dd : d ≡ b)
      (old : Relation (p , q) (c , d)) (new : Relation (p , q) (a , b))
      (x : fst (E c d))
      → fst (O.into s E p q c d (fst old) (snd old)) x
        ≡ fst (O.into s E p q a b (fst new) (snd new))
          (subst2 (λ a b → fst (E a b)) cc dd x)
    target p q c d a b cc dd old new x = sym (function-coordinate Carrier _ value path x)
      where
      Index = Σ (ℕ × ℕ) (Relation (p , q))
      path : Path Index ((c , d) , old) ((a , b) , new)
      path = ΣPathP ((λ i → cc i , dd i) , isProp→PathP (λ i → relation-prop (p , q) (cc i , dd i)) old new)
      Carrier : Index → Type
      Carrier ((a , b) , rel) = fst (E a b)
      value : (z : Index) → Carrier z → fst (G.outgoing s E p q)
      value ((a , b) , column , row) = fst (O.into s E p q a b column row)
