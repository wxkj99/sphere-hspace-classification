{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelFinite where

-- A finite list marks the factors due on the current page (true).
-- Every factor retains all powers of Y.  Deletion has exactly the basis
-- obtained by removing due factors, with no truncation by total degree.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
open import Hopf.StableRecognitionBorelLinear

Shape : Type
Shape = List Bool

Input : Shape → Type
Input [] = Unit
Input (_ ∷ s) = Basis × Input s

Output : Shape → Type
Output [] = Unit
Output (false ∷ s) = Basis × Output s
Output (true ∷ s) = Output s

mutual
  differential : (s : Shape) → Linear (Input s) (Input s)
  differential [] = zeroL
  differential (b ∷ s) = extend (d-entry b s)

  d-entry : (b : Bool) (s : Shape) → Input (b ∷ s) → F₂ (Input (b ∷ s))
  d-entry false s (b , x) = run (row b) (run (differential s) (single x))
  d-entry true s (power j , x) = run (row (power j)) (run (differential s) (single x))
  d-entry true s (mixed j , x) = run (row (power (suc j))) (single x)
    ⊕ run (row (mixed j)) (run (differential s) (single x))

mutual
  homotopy : (s : Shape) → Linear (Input s) (Input s)
  homotopy [] = zeroL
  homotopy (b ∷ s) = extend (h-entry b s)

  h-entry : (b : Bool) (s : Shape) → Input (b ∷ s) → F₂ (Input (b ∷ s))
  h-entry false s (b , x) = run (row b) (run (homotopy s) (single x))
  h-entry true s (power zero , x) = run (row (power zero)) (run (homotopy s) (single x))
  h-entry true s (power (suc j) , x) = run (row (mixed j)) (single x)
  h-entry true s (mixed j , x) = zeroF

mutual
  delete : (s : Shape) → Linear (Input s) (Output s)
  delete [] = idL
  delete (b ∷ s) = extend (delete-entry b s)

  delete-entry : (b : Bool) (s : Shape) → Input (b ∷ s) → F₂ (Output (b ∷ s))
  delete-entry false s (b , x) = run (row b) (run (delete s) (single x))
  delete-entry true s (power zero , x) = run (delete s) (single x)
  delete-entry true s (power (suc j) , x) = zeroF
  delete-entry true s (mixed j , x) = zeroF

insert : (s : Shape) → Linear (Output s) (Input s)
insert [] = idL
insert (true ∷ s) = row (power zero) ∘L insert s
insert (false ∷ s) = extend (λ { (b , x) → run (row b) (run (insert s) (single x)) })

d-keep-row : (s : Shape) (b : Basis) (v : F₂ (Input s))
  → run (differential (false ∷ s)) (run (row b) v)
    ≡ run (row b) (run (differential s) v)
d-keep-row s b = on-row (differential (false ∷ s)) b (row b ∘L differential s)
  (λ x → extend-single (d-entry false s) (b , x))

d-power-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
  → run (differential (true ∷ s)) (run (row (power j)) v)
    ≡ run (row (power j)) (run (differential s) v)
d-power-row s j = on-row (differential (true ∷ s)) (power j)
  (row (power j) ∘L differential s)
  (λ x → extend-single (d-entry true s) (power j , x))

d-mixed-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
  → run (differential (true ∷ s)) (run (row (mixed j)) v)
    ≡ run (row (power (suc j))) v
      ⊕ run (row (mixed j)) (run (differential s) v)
d-mixed-row s j = on-row (differential (true ∷ s)) (mixed j)
  (row (power (suc j)) +L (row (mixed j) ∘L differential s))
  (λ x → extend-single (d-entry true s) (mixed j , x))

h-keep-row : (s : Shape) (b : Basis) (v : F₂ (Input s))
  → run (homotopy (false ∷ s)) (run (row b) v)
    ≡ run (row b) (run (homotopy s) v)
h-keep-row s b = on-row (homotopy (false ∷ s)) b (row b ∘L homotopy s)
  (λ x → extend-single (h-entry false s) (b , x))

h-unit-row : (s : Shape) (v : F₂ (Input s))
  → run (homotopy (true ∷ s)) (run (row (power zero)) v)
    ≡ run (row (power zero)) (run (homotopy s) v)
h-unit-row s = on-row (homotopy (true ∷ s)) (power zero)
  (row (power zero) ∘L homotopy s)
  (λ x → extend-single (h-entry true s) (power zero , x))

h-power-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
  → run (homotopy (true ∷ s)) (run (row (power (suc j))) v)
    ≡ run (row (mixed j)) v
h-power-row s j = on-row (homotopy (true ∷ s)) (power (suc j)) (row (mixed j))
  (λ x → extend-single (h-entry true s) (power (suc j) , x))

h-mixed-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
  → run (homotopy (true ∷ s)) (run (row (mixed j)) v) ≡ zeroF
h-mixed-row s j = on-row (homotopy (true ∷ s)) (mixed j) zeroL
  (λ x → extend-single (h-entry true s) (mixed j , x))

delete-keep-row : (s : Shape) (b : Basis) (v : F₂ (Input s))
  → run (delete (false ∷ s)) (run (row b) v)
    ≡ run (row b) (run (delete s) v)
delete-keep-row s b = on-row (delete (false ∷ s)) b (row b ∘L delete s)
  (λ x → extend-single (delete-entry false s) (b , x))

delete-unit-row : (s : Shape) (v : F₂ (Input s))
  → run (delete (true ∷ s)) (run (row (power zero)) v) ≡ run (delete s) v
delete-unit-row s = on-row (delete (true ∷ s)) (power zero) (delete s)
  (λ x → extend-single (delete-entry true s) (power zero , x))

delete-power-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
  → run (delete (true ∷ s)) (run (row (power (suc j))) v) ≡ zeroF
delete-power-row s j = on-row (delete (true ∷ s)) (power (suc j)) zeroL
  (λ x → extend-single (delete-entry true s) (power (suc j) , x))

delete-mixed-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
  → run (delete (true ∷ s)) (run (row (mixed j)) v) ≡ zeroF
delete-mixed-row s j = on-row (delete (true ∷ s)) (mixed j) zeroL
  (λ x → extend-single (delete-entry true s) (mixed j , x))

insert-keep-row : (s : Shape) (b : Basis) (v : F₂ (Output s))
  → run (insert (false ∷ s)) (run (row b) v)
    ≡ run (row b) (run (insert s) v)
insert-keep-row s b = on-row (insert (false ∷ s)) b (row b ∘L insert s)
  (λ x → extend-single (λ { (a , y) → run (row a) (run (insert s) (single y)) }) (b , x))
