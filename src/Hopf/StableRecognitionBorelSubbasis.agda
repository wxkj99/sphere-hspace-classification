{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelSubbasis where

-- A decidable subbasis is a genuine free F₂ subspace.  Its projection
-- is explicit, so equality after inclusion reflects back without any
-- dimension argument or choice principle.

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear

All : {A : Type} → (A → Type) → List A → Type
All P [] = Unit
All P (x ∷ xs) = P x × All P xs

all-weaken : {A : Type} {P R : A → Type} → (∀ x → P x → R x)
  → (xs : List A) → All P xs → All R xs
all-weaken f [] p = tt
all-weaken f (x ∷ xs) p = f x (fst p) , all-weaken f xs (snd p)

module On (A : Type) (P : A → Type) (prop : ∀ a → isProp (P a))
  (decide : ∀ a → Dec (P a)) where

  Basis : Type
  Basis = Σ A P

  inclusion : Linear Basis A
  inclusion = extend (λ x → single (fst x))

  select : A → F₂ Basis
  select a with decide a
  ... | yes h = single (a , h)
  ... | no _ = zeroF

  project : Linear A Basis
  project = extend select

  include-single : (x : Basis) → run inclusion (single x) ≡ single (fst x)
  include-single x = extend-single (λ a → single (fst a)) x

  private
    select-present : (a : A) (h : P a) → select a ≡ single (a , h)
    select-present a h with decide a
    ... | yes actual = cong single (Σ≡Prop prop refl)
    ... | no bad = Empty.rec (bad h)

  project-single : (a : A) (h : P a) → run project (single a) ≡ single (a , h)
  project-single a h = extend-single select a ∙ select-present a h

  project-include : (v : F₂ Basis) → run project (run inclusion v) ≡ v
  project-include = linear-ext (project ∘L inclusion) idL λ { (a , h) →
    cong (run project) (include-single (a , h)) ∙ project-single a h }

  injective : {u v : F₂ Basis} → run inclusion u ≡ run inclusion v → u ≡ v
  injective {u} {v} same = sym (project-include u) ∙ cong (run project) same ∙ project-include v

  Supported : F₂ A → Type
  Supported v = run inclusion (run project v) ≡ v

  support-zero : Supported zeroF
  support-zero = cong (run inclusion) (zero-law project) ∙ zero-law inclusion

  support-single : (a : A) → P a → Supported (single a)
  support-single a h = cong (run inclusion) (project-single a h) ∙ include-single (a , h)

  support-add : {u v : F₂ A} → Supported u → Supported v → Supported (u ⊕ v)
  support-add {u} {v} su sv = cong (run inclusion) (add-law project u v)
    ∙ add-law inclusion (run project u) (run project v) ∙ cong₂ _⊕_ su sv

  support-list : (xs : List A) → All P xs → Supported Q.[ xs ]
  support-list [] all = support-zero
  support-list (x ∷ xs) all = support-add (support-single x (fst all)) (support-list xs (snd all))

  -- For any actual linear map into A, basis support proves the
  -- projection does not change its value, on every finite F₂ sum.
  support-map : {C : Type} (f : Linear C A)
    → (∀ c → Supported (run f (single c))) → ∀ v → Supported (run f v)
  support-map f on-basis = linear-ext (inclusion ∘L project ∘L f) f on-basis
