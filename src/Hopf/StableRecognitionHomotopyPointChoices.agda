{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionHomotopyPointChoices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π; πHom)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST

-- This is a statement about two individual endpoint paths.  It does
-- not choose a dependent family of fillers indexed by arbitrary inputs.
point-paths-mere-equal : {X : Type} → isConnected 3 X
  → {x y : X} (p q : x ≡ y) → Tr.∥ p ≡ q ∥ 1
point-paths-mere-equal connected {x} {y} p q =
  fst (isConnectedPath 1 (isConnectedPath 2 connected x y) p q)

-- A supplied ordinary homotopy induces equal homotopy-group maps when
-- the target is simply connected.  The sole missing basepoint face is
-- eliminated in the proposition saying that two elements of π agree.
π-unpointed-homotopy : {A B : Pointed₀} (n : ℕ)
  → isConnected 3 (typ B) → (f g : A →∙ B)
  → fst f ≡ fst g → (x : π (1 + n) A)
  → fst (πHom n f) x ≡ fst (πHom n g) x
π-unpointed-homotopy {A} {B} n connected f g h x =
  Tr.rec (ST.squash₂ _ _)
    (λ p → cong (λ m → fst (πHom n m) x) (ΣPathP (h , toPathP p)))
    (point-paths-mere-equal connected transported (snd g))
  where
  transported : fst g (pt A) ≡ pt B
  transported = subst (λ k → k (pt A) ≡ pt B) h (snd f)

π-point-choice : {A B : Pointed₀} (n : ℕ)
  → isConnected 3 (typ B) → (f : typ A → typ B)
  → (p q : f (pt A) ≡ pt B) → (x : π (1 + n) A)
  → fst (πHom n (f , p)) x ≡ fst (πHom n (f , q)) x
π-point-choice n connected f p q =
  π-unpointed-homotopy n connected (f , p) (f , q) refl

-- For the adjacent relative target the whole based mapping type is a
-- Set.  The same finite point correction can therefore be removed at
-- the actual pointed-map level.  This premise is not available merely
-- because a long-layer target has finite truncation level.
based-maps-from-unpointed : {A B : Pointed₀}
  → isConnected 3 (typ B) → isSet (A →∙ B)
  → (f g : A →∙ B) → fst f ≡ fst g → f ≡ g
based-maps-from-unpointed {A} {B} connected maps-set f g h =
  Tr.rec (maps-set f g) (λ p → ΣPathP (h , toPathP p))
    (point-paths-mere-equal connected
      (subst (λ k → k (pt A) ≡ pt B) h (snd f)) (snd g))
