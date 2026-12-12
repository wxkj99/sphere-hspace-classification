{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelGradedWindow where

-- The actual three terms around bidegree (p,q), with actual graded
-- maps and an actual contraction.  Relational indices handle negative
-- columns/rows by empty bases instead of truncated subtraction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; discreteℕ; inj-+m)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelFinite
import Hopf.StableRecognitionBorelContraction as Contraction
open import Hopf.StableRecognitionBorelGrading using (Labels; marks)
import Hopf.StableRecognitionBorelGrading as Grading
open import Hopf.StableRecognitionBorelSubbasis using (all-weaken)
import Hopf.StableRecognitionBorelSubbasis as Subbasis

private
  pair-dec : {A B : Type} → Dec A → Dec B → Dec (A × B)
  pair-dec (yes a) (yes b) = yes (a , b)
  pair-dec (no a) _ = no (λ p → a (fst p))
  pair-dec _ (no b) = no (λ p → b (snd p))

  eq-pair-prop : (a b c e : ℕ) → isProp ((a ≡ b) × (c ≡ e))
  eq-pair-prop a b c e = isProp× (isSetℕ a b) (isSetℕ c e)

module At (t : ℕ) (ls : Labels) (p q : ℕ) where
  private
    module G = Grading.At t
    s = marks ls
    r = suc t

  Central : Input s → Type
  Central x = (G.p ls x ≡ p) × (G.q ls x ≡ q)

  Incoming : Input s → Type
  Incoming x = (G.p ls x + r ≡ p) × (G.q ls x ≡ q + t)

  Outgoing : Input s → Type
  Outgoing x = (G.p ls x ≡ p + r) × (G.q ls x + t ≡ q)

  Remaining : Output s → Type
  Remaining y = (G.out-p ls y ≡ p) × (G.out-q ls y ≡ q)

  module C = Subbasis.On (Input s) Central (λ x → eq-pair-prop _ _ _ _)
    (λ x → pair-dec (discreteℕ (G.p ls x) p) (discreteℕ (G.q ls x) q))
  module L = Subbasis.On (Input s) Incoming (λ x → eq-pair-prop _ _ _ _)
    (λ x → pair-dec (discreteℕ (G.p ls x + r) p) (discreteℕ (G.q ls x) (q + t)))
  module R = Subbasis.On (Input s) Outgoing (λ x → eq-pair-prop _ _ _ _)
    (λ x → pair-dec (discreteℕ (G.p ls x) (p + r)) (discreteℕ (G.q ls x + t) q))
  module B = Subbasis.On (Output s) Remaining (λ x → eq-pair-prop _ _ _ _)
    (λ x → pair-dec (discreteℕ (G.out-p ls x) p) (discreteℕ (G.out-q ls x) q))

  d-in : Linear L.Basis C.Basis
  d-in = C.project ∘L differential s ∘L L.inclusion

  d-out : Linear C.Basis R.Basis
  d-out = R.project ∘L differential s ∘L C.inclusion

  h-in : Linear C.Basis L.Basis
  h-in = L.project ∘L homotopy s ∘L C.inclusion

  h-out : Linear R.Basis C.Basis
  h-out = C.project ∘L homotopy s ∘L R.inclusion

  projection : Linear C.Basis B.Basis
  projection = B.project ∘L delete s ∘L C.inclusion

  insertion : Linear B.Basis C.Basis
  insertion = C.project ∘L insert s ∘L B.inclusion

  private
    d-in-grade : ∀ x → Incoming x → ∀ y → G.Up ls x y → Central y
    d-in-grade x h y u = (fst u ∙ fst h) , inj-+m {m = t} (sym (snd u) ∙ snd h)

    d-out-grade : ∀ x → Central x → ∀ y → G.Up ls x y → Outgoing y
    d-out-grade x h y u = (fst u ∙ cong (_+ r) (fst h)) , (sym (snd u) ∙ snd h)

    h-in-grade : ∀ x → Central x → ∀ y → G.Up ls y x → Incoming y
    h-in-grade x h y u = (sym (fst u) ∙ fst h) , (snd u ∙ cong (_+ t) (snd h))

    h-out-grade : ∀ x → Outgoing x → ∀ y → G.Up ls y x → Central y
    h-out-grade x h y u = inj-+m {m = r} (sym (fst u) ∙ fst h) , (snd u ∙ snd h)

  d-in-commutes : ∀ v → run C.inclusion (run d-in v)
    ≡ run (differential s) (run L.inclusion v)
  d-in-commutes = C.support-map (differential s ∘L L.inclusion) λ { (x , h) →
    subst C.Supported (sym (cong (run (differential s)) (L.include-single (x , h)) ∙ G.d-value ls x))
      (C.support-list (G.d-terms ls x) (all-weaken (d-in-grade x h) (G.d-terms ls x) (G.d-grade ls x))) }

  d-out-commutes : ∀ v → run R.inclusion (run d-out v)
    ≡ run (differential s) (run C.inclusion v)
  d-out-commutes = R.support-map (differential s ∘L C.inclusion) λ { (x , h) →
    subst R.Supported (sym (cong (run (differential s)) (C.include-single (x , h)) ∙ G.d-value ls x))
      (R.support-list (G.d-terms ls x) (all-weaken (d-out-grade x h) (G.d-terms ls x) (G.d-grade ls x))) }

  h-in-commutes : ∀ v → run L.inclusion (run h-in v)
    ≡ run (homotopy s) (run C.inclusion v)
  h-in-commutes = L.support-map (homotopy s ∘L C.inclusion) λ { (x , h) →
    subst L.Supported (sym (cong (run (homotopy s)) (C.include-single (x , h)) ∙ G.h-value ls x))
      (L.support-list (G.h-terms ls x) (all-weaken (h-in-grade x h) (G.h-terms ls x) (G.h-grade ls x))) }

  h-out-commutes : ∀ v → run C.inclusion (run h-out v)
    ≡ run (homotopy s) (run R.inclusion v)
  h-out-commutes = C.support-map (homotopy s ∘L R.inclusion) λ { (x , h) →
    subst C.Supported (sym (cong (run (homotopy s)) (R.include-single (x , h)) ∙ G.h-value ls x))
      (C.support-list (G.h-terms ls x) (all-weaken (h-out-grade x h) (G.h-terms ls x) (G.h-grade ls x))) }

  projection-commutes : ∀ v → run B.inclusion (run projection v)
    ≡ run (delete s) (run C.inclusion v)
  projection-commutes = B.support-map (delete s ∘L C.inclusion) λ { (x , h) →
    subst B.Supported (sym (cong (run (delete s)) (C.include-single (x , h)) ∙ G.delete-value ls x))
      (B.support-list (G.delete-terms ls x) (all-weaken
        (λ y same → (fst same ∙ fst h) , (snd same ∙ snd h))
        (G.delete-terms ls x) (G.delete-grade ls x))) }

  insertion-commutes : ∀ v → run C.inclusion (run insertion v)
    ≡ run (insert s) (run B.inclusion v)
  insertion-commutes = C.support-map (insert s ∘L B.inclusion) λ { (x , h) →
    subst C.Supported (sym (cong (run (insert s)) (B.include-single (x , h)) ∙ G.insert-value ls x))
      (C.support-single (G.insert-basis ls x)
        ((fst (G.insert-grade ls x) ∙ fst h) , (snd (G.insert-grade ls x) ∙ snd h))) }

  d-squared : ∀ v → run d-out (run d-in v) ≡ zeroF
  d-squared v = R.injective
    (d-out-commutes (run d-in v) ∙ cong (run (differential s)) (d-in-commutes v)
      ∙ Contraction.d-squared s (run L.inclusion v) ∙ sym (zero-law R.inclusion))

  projection-d : ∀ v → run projection (run d-in v) ≡ zeroF
  projection-d v = B.injective
    (projection-commutes (run d-in v) ∙ cong (run (delete s)) (d-in-commutes v)
      ∙ Contraction.delete-d s (run L.inclusion v) ∙ sym (zero-law B.inclusion))

  d-insertion : ∀ v → run d-out (run insertion v) ≡ zeroF
  d-insertion v = R.injective
    (d-out-commutes (run insertion v) ∙ cong (run (differential s)) (insertion-commutes v)
      ∙ Contraction.d-insert s (run B.inclusion v) ∙ sym (zero-law R.inclusion))

  projection-insertion : ∀ v → run projection (run insertion v) ≡ v
  projection-insertion v = B.injective
    (projection-commutes (run insertion v) ∙ cong (run (delete s)) (insertion-commutes v)
      ∙ Contraction.delete-insert s (run B.inclusion v))

  project-commutes : ∀ v → run C.inclusion (run insertion (run projection v))
    ≡ run (insert s) (run (delete s) (run C.inclusion v))
  project-commutes v = insertion-commutes (run projection v)
    ∙ cong (run (insert s)) (projection-commutes v)

  contraction : ∀ v → run d-in (run h-in v) ⊕ run h-out (run d-out v)
    ≡ v ⊕ run insertion (run projection v)
  contraction v = C.injective
    (add-law C.inclusion (run d-in (run h-in v)) (run h-out (run d-out v))
      ∙ cong₂ _⊕_ (d-in-commutes (run h-in v) ∙ cong (run (differential s)) (h-in-commutes v))
        (h-out-commutes (run d-out v) ∙ cong (run (homotopy s)) (d-out-commutes v))
      ∙ Contraction.contraction s (run C.inclusion v)
      ∙ cong (run C.inclusion v ⊕_) (sym (project-commutes v))
      ∙ sym (add-law C.inclusion v (run insertion (run projection v))))

  cycle-normalization : ∀ v → run d-out v ≡ zeroF
    → run d-in (run h-in v) ≡ v ⊕ run insertion (run projection v)
  cycle-normalization v closed = sym (runit (run d-in (run h-in v)))
    ∙ cong (run d-in (run h-in v) ⊕_) (sym (cong (run h-out) closed ∙ zero-law h-out))
    ∙ contraction v
