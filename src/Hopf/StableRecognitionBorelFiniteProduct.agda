{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelFiniteProduct where

-- Free finite sums on A x X, with X explicitly finite, are exactly
-- one copy of the same free F2(A) for each coordinate of X.
-- The coordinate maps and inverse assembly are explicit and additive.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.SumFin.Base using (Fin; fzero; fsuc)
import Cubical.Data.SumFin as SF
import Cubical.Data.Fin as NF
import Cubical.Data.Empty as Empty
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
import Hopf.StableRecognitionBorelBasisEquivalence as Reindex
import Hopf.StableRecognitionBorelEmpty as EmptyBasis
import Hopf.StableRecognitionFreeFiniteCoordinates as Scalar

module Finite (A : Type) where
  head-basis : ∀ {n} → A × Fin (suc n) → F₂ A
  head-basis (a , fzero) = single a
  head-basis (a , fsuc i) = zeroF

  tail-basis : ∀ {n} → A × Fin (suc n) → F₂ (A × Fin n)
  tail-basis (a , fzero) = zeroF
  tail-basis (a , fsuc i) = single (a , i)

  head : (n : ℕ) → Linear (A × Fin (suc n)) A
  head n = extend (head-basis {n = n})

  tail : (n : ℕ) → Linear (A × Fin (suc n)) (A × Fin n)
  tail n = extend (tail-basis {n = n})

  inject-head : (n : ℕ) → Linear A (A × Fin (suc n))
  inject-head n = extend (λ a → single (a , fzero))

  inject-tail : (n : ℕ) → Linear (A × Fin n) (A × Fin (suc n))
  inject-tail n = extend (λ x → single (fst x , fsuc (snd x)))

  head-head : ∀ n v → run (head n) (run (inject-head n) v) ≡ v
  head-head n = linear-ext (head n ∘L inject-head n) idL λ a →
    cong (run (head n)) (extend-single (λ a → single (a , fzero)) a)
      ∙ extend-single (head-basis {n = n}) (a , fzero)

  head-tail : ∀ n v → run (head n) (run (inject-tail n) v) ≡ zeroF
  head-tail n = linear-ext (head n ∘L inject-tail n) zeroL λ x →
    cong (run (head n)) (extend-single (λ x → single (fst x , fsuc (snd x))) x)
      ∙ extend-single (head-basis {n = n}) (fst x , fsuc (snd x))

  tail-head : ∀ n v → run (tail n) (run (inject-head n) v) ≡ zeroF
  tail-head n = linear-ext (tail n ∘L inject-head n) zeroL λ a →
    cong (run (tail n)) (extend-single (λ a → single (a , fzero)) a)
      ∙ extend-single (tail-basis {n = n}) (a , fzero)

  tail-tail : ∀ n v → run (tail n) (run (inject-tail n) v) ≡ v
  tail-tail n = linear-ext (tail n ∘L inject-tail n) idL λ x →
    cong (run (tail n)) (extend-single (λ x → single (fst x , fsuc (snd x))) x)
      ∙ extend-single (tail-basis {n = n}) (fst x , fsuc (snd x))

  split : ∀ n v → run (inject-head n) (run (head n) v)
    ⊕ run (inject-tail n) (run (tail n) v) ≡ v
  split n = linear-ext ((inject-head n ∘L head n) +L (inject-tail n ∘L tail n)) idL λ
    { (a , fzero) → cong₂ _⊕_
        (cong (run (inject-head n)) (extend-single (head-basis {n = n}) (a , fzero))
          ∙ extend-single (λ a → single (a , fzero)) a)
        (cong (run (inject-tail n)) (extend-single (tail-basis {n = n}) (a , fzero)) ∙ zero-law (inject-tail n))
        ∙ runit (single (a , fzero))
    ; (a , fsuc i) → cong₂ _⊕_
        (cong (run (inject-head n)) (extend-single (head-basis {n = n}) (a , fsuc i)) ∙ zero-law (inject-head n))
        (cong (run (inject-tail n)) (extend-single (tail-basis {n = n}) (a , fsuc i))
          ∙ extend-single (λ x → single (fst x , fsuc (snd x))) (a , i)) }

  coordinate : (n : ℕ) → Fin n → Linear (A × Fin n) A
  coordinate zero ()
  coordinate (suc n) fzero = head n
  coordinate (suc n) (fsuc i) = coordinate n i ∘L tail n

  coordinates : (n : ℕ) → F₂ (A × Fin n) → Fin n → F₂ A
  coordinates n v i = run (coordinate n i) v

  coordinates-add : ∀ n u v → coordinates n (u ⊕ v)
    ≡ (λ i → coordinates n u i ⊕ coordinates n v i)
  coordinates-add n u v = funExt λ i → add-law (coordinate n i) u v

  assemble : (n : ℕ) → (Fin n → F₂ A) → F₂ (A × Fin n)
  assemble zero f = zeroF
  assemble (suc n) f = run (inject-head n) (f fzero)
    ⊕ run (inject-tail n) (assemble n (λ i → f (fsuc i)))

  head-assemble : ∀ n f → run (head n) (assemble (suc n) f) ≡ f fzero
  head-assemble n f = add-law (head n) (run (inject-head n) (f fzero)) (run (inject-tail n) (assemble n (λ i → f (fsuc i))))
    ∙ cong₂ _⊕_ (head-head n (f fzero)) (head-tail n (assemble n (λ i → f (fsuc i))))
    ∙ runit (f fzero)

  tail-assemble : ∀ n f → run (tail n) (assemble (suc n) f) ≡ assemble n (λ i → f (fsuc i))
  tail-assemble n f = add-law (tail n) (run (inject-head n) (f fzero)) (run (inject-tail n) (assemble n (λ i → f (fsuc i))))
    ∙ cong₂ _⊕_ (tail-head n (f fzero)) (tail-tail n (assemble n (λ i → f (fsuc i))))

  coordinates-assemble : ∀ n f → coordinates n (assemble n f) ≡ f
  coordinates-assemble zero f = funExt λ ()
  coordinates-assemble (suc n) f = funExt λ
    { fzero → head-assemble n f
    ; (fsuc i) → cong (run (coordinate n i)) (tail-assemble n f)
      ∙ funExt⁻ (coordinates-assemble n (λ i → f (fsuc i))) i }

  assemble-coordinates : ∀ n v → assemble n (coordinates n v) ≡ v
  assemble-coordinates zero v = sym (EmptyBasis.collapse (λ x → snd x) v)
  assemble-coordinates (suc n) v = cong (run (inject-head n) (run (head n) v) ⊕_)
    (cong (run (inject-tail n)) (assemble-coordinates n (run (tail n) v))) ∙ split n v

  coordinate-iso : (n : ℕ) → Iso (F₂ (A × Fin n)) (Fin n → F₂ A)
  Iso.fun (coordinate-iso n) = coordinates n
  Iso.inv (coordinate-iso n) = assemble n
  Iso.sec (coordinate-iso n) = coordinates-assemble n
  Iso.ret (coordinate-iso n) = assemble-coordinates n

  coordinate-single : (n : ℕ) (i : Fin n) (a : A) (j : Fin n)
    → run (coordinate n i) (single (a , j)) ≡ Scalar.select (Scalar.delta j i) (single a)
  coordinate-single (suc n) fzero a fzero = extend-single (head-basis {n = n}) (a , fzero)
  coordinate-single (suc n) fzero a (fsuc j) = extend-single (head-basis {n = n}) (a , fsuc j)
  coordinate-single (suc n) (fsuc i) a fzero =
    cong (run (coordinate n i)) (extend-single (tail-basis {n = n}) (a , fzero)) ∙ zero-law (coordinate n i)
  coordinate-single (suc n) (fsuc i) a (fsuc j) =
    cong (run (coordinate n i)) (extend-single (tail-basis {n = n}) (a , fsuc j)) ∙ coordinate-single n i a j

module On (A X : Type) (N : ℕ) (enumeration : X ≃ Fin N) where
  private
    basis-iso : Iso (A × X) (A × Fin N)
    Iso.fun basis-iso (a , x) = a , fst enumeration x
    Iso.inv basis-iso (a , i) = a , invEq enumeration i
    Iso.sec basis-iso (a , i) = cong (a ,_) (secEq enumeration i)
    Iso.ret basis-iso (a , x) = cong (a ,_) (retEq enumeration x)

  module R = Reindex.On basis-iso
  module C = Finite A

  coordinate : Fin N → Linear (A × X) A
  coordinate i = C.coordinate N i ∘L R.forward

  coordinate-iso : Iso (F₂ (A × X)) (Fin N → F₂ A)
  coordinate-iso = compIso R.free-iso (C.coordinate-iso N)

  nat-coordinate-iso : Iso (F₂ (A × X)) (NF.Fin N → F₂ A)
  nat-coordinate-iso = compIso coordinate-iso (domIso (equivToIso (SF.SumFin≃Fin N)))

  nat-coordinate : NF.Fin N → Linear (A × X) A
  nat-coordinate i = coordinate (SF.Fin→SumFin i)

  coordinate-single : (a : A) (x : X) (i : Fin N)
    → run (coordinate i) (single (a , x)) ≡ Scalar.select (Scalar.delta (fst enumeration x) i) (single a)
  coordinate-single a x i = cong (run (C.coordinate N i)) (R.forward-basis (a , x))
    ∙ C.coordinate-single N i a (fst enumeration x)
