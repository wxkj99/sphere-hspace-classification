{-# OPTIONS --safe #-}
module Hopf.StableRecognitionExactCoupleCoordinates where

-- Exactness is preserved by actual invertible changes of coordinates.
-- This isolates all harmless Nat-index transports from derived-couple
-- representatives and from their propositionally truncated lifts.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCouple

record LinearIso {ℓ : Level} {R : Ring ℓ} (A B : LeftModule R ℓ) : Type ℓ where
  field
    forward : LeftModuleHom A B
    backward : LeftModuleHom B A
    section : ∀ x → fst forward (fst backward x) ≡ x
    retract : ∀ x → fst backward (fst forward x) ≡ x

identity : ∀ {ℓ} {R : Ring ℓ} (A : LeftModule R ℓ) → LinearIso A A
identity A .LinearIso.forward = idLeftModuleHom A
identity A .LinearIso.backward = idLeftModuleHom A
identity A .LinearIso.section x = refl
identity A .LinearIso.retract x = refl

inverse : ∀ {ℓ} {R : Ring ℓ} {A B : LeftModule R ℓ}
  → LinearIso A B → LinearIso B A
inverse e .LinearIso.forward = LinearIso.backward e
inverse e .LinearIso.backward = LinearIso.forward e
inverse e .LinearIso.section = LinearIso.retract e
inverse e .LinearIso.retract = LinearIso.section e

path-iso : ∀ {ℓ} {R : Ring ℓ} {A B : LeftModule R ℓ}
  → A ≡ B → LinearIso A B
path-iso {A = A} p = subst (LinearIso A) p (identity A)

path-iso-refl : ∀ {ℓ} {R : Ring ℓ} (A : LeftModule R ℓ)
  → path-iso (refl {x = A}) ≡ identity A
path-iso-refl A = substRefl {B = LinearIso A} (identity A)

module Reindex {ℓ ℓ' : Level} {R : Ring ℓ} {I : Type ℓ'}
  (A B : I → LeftModule R ℓ) (f : (x : I) → LeftModuleHom (A x) (B x)) where

  forward-natural : {x y : I} (p : x ≡ y) (a : fst (A x))
    → fst (f y) (fst (LinearIso.forward (path-iso (cong A p))) a)
      ≡ fst (LinearIso.forward (path-iso (cong B p))) (fst (f x) a)
  forward-natural {x} p = J (λ y p → (a : fst (A x))
      → fst (f y) (fst (LinearIso.forward (path-iso (cong A p))) a)
        ≡ fst (LinearIso.forward (path-iso (cong B p))) (fst (f x) a))
    (λ a → cong (fst (f x)) (cong (λ e → fst (LinearIso.forward e) a) (path-iso-refl (A x)))
      ∙ sym (cong (λ e → fst (LinearIso.forward e) (fst (f x) a)) (path-iso-refl (B x)))) p

  backward-natural : {x y : I} (p : x ≡ y) (a : fst (A y))
    → fst (f x) (fst (LinearIso.backward (path-iso (cong A p))) a)
      ≡ fst (LinearIso.backward (path-iso (cong B p))) (fst (f y) a)
  backward-natural {x} p = J (λ y p → (a : fst (A y))
      → fst (f x) (fst (LinearIso.backward (path-iso (cong A p))) a)
        ≡ fst (LinearIso.backward (path-iso (cong B p))) (fst (f y) a))
    (λ a → cong (fst (f x)) (cong (λ e → fst (LinearIso.backward e) a) (path-iso-refl (A x)))
      ∙ sym (cong (λ e → fst (LinearIso.backward e) (fst (f x) a)) (path-iso-refl (B x)))) p

module Change {ℓ : Level} {R : Ring ℓ} {A B C : LeftModule R ℓ}
  (f : LeftModuleHom A B) (g : LeftModuleHom B C) (exact : ExactAt f g) where

  source : {A' : LeftModule R ℓ} (e : LinearIso A' A)
    → ExactAt (compLeftModuleHom (LinearIso.forward e) f) g
  source e .ExactAt.zero x = ExactAt.zero exact (fst (LinearIso.forward e) x)
  source e .ExactAt.preimage y vanishes = PT.map
    (λ { (x , p) → fst (LinearIso.backward e) x ,
      (cong (fst f) (LinearIso.section e x) ∙ p) })
    (ExactAt.preimage exact y vanishes)

  target : {C' : LeftModule R ℓ} (e : LinearIso C C')
    → ExactAt f (compLeftModuleHom g (LinearIso.forward e))
  target e .ExactAt.zero x = cong (fst (LinearIso.forward e)) (ExactAt.zero exact x)
    ∙ IsLeftModuleHom.pres0 (snd (LinearIso.forward e))
  target e .ExactAt.preimage y vanishes = ExactAt.preimage exact y
    (sym (LinearIso.retract e (fst g y))
      ∙ cong (fst (LinearIso.backward e)) vanishes
      ∙ IsLeftModuleHom.pres0 (snd (LinearIso.backward e)))

  middle : {B' : LeftModule R ℓ} (e : LinearIso B B')
    → ExactAt (compLeftModuleHom f (LinearIso.forward e))
        (compLeftModuleHom (LinearIso.backward e) g)
  middle e .ExactAt.zero x = cong (fst g) (LinearIso.retract e (fst f x))
    ∙ ExactAt.zero exact x
  middle e .ExactAt.preimage y vanishes = PT.map
    (λ { (x , p) → x , (cong (fst (LinearIso.forward e)) p ∙ LinearIso.section e y) })
    (ExactAt.preimage exact (fst (LinearIso.backward e) y) vanishes)
