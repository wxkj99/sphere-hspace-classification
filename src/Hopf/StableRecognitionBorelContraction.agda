{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelContraction where

-- The actual finite contraction to the remaining factors.  All maps
-- below are the concrete maps from StableRecognitionBorelFinite.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelFinite

d h project : (s : Shape) → F₂ (Input s) → F₂ (Input s)
d s = run (differential s)
h s = run (homotopy s)
project s v = run (insert s) (run (delete s) v)

π : (s : Shape) → F₂ (Input s) → F₂ (Output s)
π s = run (delete s)

ι : (s : Shape) → F₂ (Output s) → F₂ (Input s)
ι s = run (insert s)

private
  rows-ext : {A B C : Type} (f g : Linear (B × A) C)
    → ((b : B) (v : F₂ A) → run f (run (row b) v) ≡ run g (run (row b) v))
    → (v : F₂ (B × A)) → run f v ≡ run g v
  rows-ext f g same = linear-ext f g λ { (b , x) →
    cong (run f) (sym (row-single b x))
    ∙ same b (single x) ∙ cong (run g) (row-single b x) }

d-squared : (s : Shape) (v : F₂ (Input s)) → d s (d s v) ≡ zeroF
d-squared [] v = refl
d-squared (false ∷ s) = rows-ext (differential (false ∷ s) ∘L differential (false ∷ s)) zeroL
  λ b v → cong (d (false ∷ s)) (d-keep-row s b v)
    ∙ d-keep-row s b (d s v)
    ∙ cong (run (row b)) (d-squared s v) ∙ zero-law (row b)
d-squared (true ∷ s) = rows-ext (differential (true ∷ s) ∘L differential (true ∷ s)) zeroL same
  where
  same : (b : Basis) (v : F₂ (Input s)) → d (true ∷ s) (d (true ∷ s) (run (row b) v)) ≡ zeroF
  same (power j) v = cong (d (true ∷ s)) (d-power-row s j v)
    ∙ d-power-row s j (d s v)
    ∙ cong (run (row (power j))) (d-squared s v) ∙ zero-law (row (power j))
  same (mixed j) v = cong (d (true ∷ s)) (d-mixed-row s j v)
    ∙ add-law (differential (true ∷ s)) (run (row (power (suc j))) v) (run (row (mixed j)) (d s v))
    ∙ cong₂ _⊕_ (d-power-row s (suc j) v) (d-mixed-row s j (d s v))
    ∙ cong (λ z → a ⊕ (a ⊕ run (row (mixed j)) z)) (d-squared s v)
    ∙ cong (λ z → a ⊕ (a ⊕ z)) (zero-law (row (mixed j)))
    ∙ cong (a ⊕_) (runit a) ∙ double a
    where
    a = run (row (power (suc j))) (d s v)

delete-d : (s : Shape) (v : F₂ (Input s)) → π s (d s v) ≡ zeroF
delete-d [] v = refl
delete-d (false ∷ s) = rows-ext (delete (false ∷ s) ∘L differential (false ∷ s)) zeroL
  λ b v → cong (π (false ∷ s)) (d-keep-row s b v)
    ∙ delete-keep-row s b (d s v)
    ∙ cong (run (row b)) (delete-d s v) ∙ zero-law (row b)
delete-d (true ∷ s) = rows-ext (delete (true ∷ s) ∘L differential (true ∷ s)) zeroL same
  where
  same : (b : Basis) (v : F₂ (Input s)) → π (true ∷ s) (d (true ∷ s) (run (row b) v)) ≡ zeroF
  same (power zero) v = cong (π (true ∷ s)) (d-power-row s zero v)
    ∙ delete-unit-row s (d s v) ∙ delete-d s v
  same (power (suc j)) v = cong (π (true ∷ s)) (d-power-row s (suc j) v)
    ∙ delete-power-row s j (d s v)
  same (mixed j) v = cong (π (true ∷ s)) (d-mixed-row s j v)
    ∙ add-law (delete (true ∷ s)) (run (row (power (suc j))) v) (run (row (mixed j)) (d s v))
    ∙ cong₂ _⊕_ (delete-power-row s j v) (delete-mixed-row s j (d s v))

d-insert : (s : Shape) (v : F₂ (Output s)) → d s (ι s v) ≡ zeroF
d-insert [] v = refl
d-insert (true ∷ s) v = d-power-row s zero (ι s v)
  ∙ cong (run (row (power zero))) (d-insert s v) ∙ zero-law (row (power zero))
d-insert (false ∷ s) = rows-ext (differential (false ∷ s) ∘L insert (false ∷ s)) zeroL
  λ b v → cong (d (false ∷ s)) (insert-keep-row s b v)
    ∙ d-keep-row s b (ι s v)
    ∙ cong (run (row b)) (d-insert s v) ∙ zero-law (row b)

delete-insert : (s : Shape) (v : F₂ (Output s)) → π s (ι s v) ≡ v
delete-insert [] v = refl
delete-insert (true ∷ s) v = delete-unit-row s (ι s v) ∙ delete-insert s v
delete-insert (false ∷ s) = rows-ext (delete (false ∷ s) ∘L insert (false ∷ s)) idL
  λ b v → cong (π (false ∷ s)) (insert-keep-row s b v)
    ∙ delete-keep-row s b (ι s v) ∙ cong (run (row b)) (delete-insert s v)

private
  project-keep-row : (s : Shape) (b : Basis) (v : F₂ (Input s))
    → project (false ∷ s) (run (row b) v) ≡ run (row b) (project s v)
  project-keep-row s b v = cong (ι (false ∷ s)) (delete-keep-row s b v)
    ∙ insert-keep-row s b (π s v)

  project-unit-row : (s : Shape) (v : F₂ (Input s))
    → project (true ∷ s) (run (row (power zero)) v) ≡ run (row (power zero)) (project s v)
  project-unit-row s v = cong (ι (true ∷ s)) (delete-unit-row s v)

  project-power-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
    → project (true ∷ s) (run (row (power (suc j))) v) ≡ zeroF
  project-power-row s j v = cong (ι (true ∷ s)) (delete-power-row s j v) ∙ zero-law (insert (true ∷ s))

  project-mixed-row : (s : Shape) (j : ℕ) (v : F₂ (Input s))
    → project (true ∷ s) (run (row (mixed j)) v) ≡ zeroF
  project-mixed-row s j v = cong (ι (true ∷ s)) (delete-mixed-row s j v) ∙ zero-law (insert (true ∷ s))

  left right : (s : Shape) → Linear (Input s) (Input s)
  left s = (differential s ∘L homotopy s) +L (homotopy s ∘L differential s)
  right s = idL +L (insert s ∘L delete s)

contraction : (s : Shape) (v : F₂ (Input s))
  → d s (h s v) ⊕ h s (d s v) ≡ v ⊕ project s v
contraction [] v = sym (double v)
contraction (false ∷ s) = rows-ext (left (false ∷ s)) (right (false ∷ s)) same
  where
  same : (b : Basis) (v : F₂ (Input s))
    → run (left (false ∷ s)) (run (row b) v) ≡ run (right (false ∷ s)) (run (row b) v)
  same b v = cong₂ _⊕_
    (cong (d (false ∷ s)) (h-keep-row s b v) ∙ d-keep-row s b (h s v))
    (cong (h (false ∷ s)) (d-keep-row s b v) ∙ h-keep-row s b (d s v))
    ∙ sym (add-law (row b) (d s (h s v)) (h s (d s v)))
    ∙ cong (run (row b)) (contraction s v)
    ∙ add-law (row b) v (project s v)
    ∙ cong (run (row b) v ⊕_) (sym (project-keep-row s b v))
contraction (true ∷ s) = rows-ext (left (true ∷ s)) (right (true ∷ s)) same
  where
  same : (b : Basis) (v : F₂ (Input s))
    → run (left (true ∷ s)) (run (row b) v) ≡ run (right (true ∷ s)) (run (row b) v)
  same (power zero) v = cong₂ _⊕_
    (cong (d (true ∷ s)) (h-unit-row s v) ∙ d-power-row s zero (h s v))
    (cong (h (true ∷ s)) (d-power-row s zero v) ∙ h-unit-row s (d s v))
    ∙ sym (add-law (row (power zero)) (d s (h s v)) (h s (d s v)))
    ∙ cong (run (row (power zero))) (contraction s v)
    ∙ add-law (row (power zero)) v (project s v)
    ∙ cong (run (row (power zero)) v ⊕_) (sym (project-unit-row s v))
  same (power (suc j)) v = cong₂ _⊕_
    (cong (d (true ∷ s)) (h-power-row s j v) ∙ d-mixed-row s j v)
    (cong (h (true ∷ s)) (d-power-row s (suc j) v) ∙ h-power-row s j (d s v))
    ∙ assoc a b b ∙ cong (a ⊕_) (double b)
    ∙ cong (a ⊕_) (sym (project-power-row s j v))
    where
    a = run (row (power (suc j))) v
    b = run (row (mixed j)) (d s v)
  same (mixed j) v = cong₂ _⊕_
    (cong (d (true ∷ s)) (h-mixed-row s j v) ∙ zero-law (differential (true ∷ s)))
    (cong (h (true ∷ s)) (d-mixed-row s j v)
      ∙ add-law (homotopy (true ∷ s)) (run (row (power (suc j))) v) (run (row (mixed j)) (d s v))
      ∙ cong₂ _⊕_ (h-power-row s j v) (h-mixed-row s j (d s v)))
    ∙ cong (run (row (mixed j)) v ⊕_) (sym (project-mixed-row s j v))

cycle-normalization : (s : Shape) (v : F₂ (Input s)) → d s v ≡ zeroF
  → d s (h s v) ≡ v ⊕ project s v
cycle-normalization s v closed = sym (runit (d s (h s v)))
  ∙ cong (d s (h s v) ⊕_) (sym (cong (h s) closed ∙ zero-law (homotopy s)))
  ∙ contraction s v

reduced-cycle-boundary : (s : Shape) (v : F₂ (Input s))
  → d s v ≡ zeroF → π s v ≡ zeroF → v ≡ d s (h s v)
reduced-cycle-boundary s v closed reduced = sym (runit v)
  ∙ cong (v ⊕_) (sym (cong (ι s) reduced ∙ zero-law (insert s)))
  ∙ sym (cycle-normalization s v closed)
