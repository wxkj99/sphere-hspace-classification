{-# OPTIONS --safe #-}
module Hopf.CriticalMatrixFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; typ; pt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Hopf.CriticalLoopBoundary using (Fib; include; close; close-action)

-- A commutative square gives a map of fibers. Its restriction is proved
-- for the actual loop action, including both maps' basepoint paths.
module Square {X B X′ B′ : Pointed₀}
  (a : X →∙ B) (a′ : X′ →∙ B′) (θ : X →∙ X′) (β : B →∙ B′) where

  Homotopy : Type
  Homotopy = (x : typ X) → fst a′ (fst θ x) ≡ fst β (fst a x)

  map : Homotopy → typ (Fib a) → typ (Fib a′)
  map H (x , t) = fst θ x , H x ∙ close β t

  covers : (H : Homotopy) (z : typ (Fib a)) → fst (map H z) ≡ fst θ (fst z)
  covers H z = refl

  Coherent : Homotopy → Type
  Coherent H = PathP (λ i → fst a′ (snd θ i) ≡ pt B′)
    (H (pt X) ∙ close β (snd a)) (snd a′)

  pointed : (H : Homotopy) → Coherent H → Fib a →∙ Fib a′
  pointed H coherent .fst = map H
  pointed H coherent .snd i = snd θ i , coherent i

  restrict : (H : Homotopy) → Coherent H → (γ : typ (Ω B))
    → map H (include a γ) ≡ include a′ (fst (Ω→ β) γ)
  restrict H coherent γ = cong (fst θ (pt X) ,_)
    (cong (H (pt X) ∙_) (close-action β (snd a) γ)
      ∙ assoc (H (pt X)) (close β (snd a)) (fst (Ω→ β) γ))
    ∙ (λ i → snd θ i , coherent i ∙ fst (Ω→ β) γ)

private
  finite : (j : ℕ) (P : ℕ → Type)
    → ((l : ℕ) → l ≤ j → PT.∥ P l ∥₁)
    → PT.∥ ((l : ℕ) → l ≤ j → P l) ∥₁
  finite zero P each = PT.map build (each 0 ≤-refl)
    where
    build : P 0 → (l : ℕ) → l ≤ 0 → P l
    build x zero le = x
    build x (suc l) le = Empty.rec (¬-<-zero le)
  finite (suc j) P each = PT.rec PT.squash₁
    (λ x → PT.map (build x) (finite j (λ l → P (suc l)) (λ l le → each (suc l) (suc-≤-suc le))))
    (each 0 zero-≤)
    where
    build : P 0 → ((l : ℕ) → l ≤ j → P (suc l)) → (l : ℕ) → l ≤ suc j → P l
    build x tail zero le = x
    build x tail (suc l) le = tail l (pred-≤-pred le)

  low : ∀ {T : Type} {n N} → n ≤ N → isConnected N T → isConnected n T
  low {T} {n} (k , p) c = isConnectedSubtr n k (subst (λ i → isConnected i T) (sym p) c)

module FiniteTarget (j : ℕ) (d : ℕ → ℕ) where
  Product : Pointed₀
  Product = ((r : ℕ) → r ≤ j → EM ℤ/2 (d r)) , λ r _ → 0ₖ (d r)

  module Realize {X B X′ : Pointed₀}
    (a : X →∙ B) (a′ : X′ →∙ Product) (θ : X →∙ X′) (β : B →∙ Product) where
    open Square a a′ θ β public

    -- Only finitely many coherences are chosen. Degree at least two
    -- makes every required path between endpoint paths merely inhabited.
    coherence : ((r : ℕ) → r ≤ j → 2 ≤ d r) → (H : Homotopy) → PT.∥ Coherent H ∥₁
    coherence positive H = PT.map (λ hs i k r le → hs r le le i k) (finite j Cell each)
      where
      Cell : ℕ → Type
      Cell r = (le : r ≤ j) → PathP (λ i → fst a′ (snd θ i) r le ≡ 0ₖ (d r))
        (λ k → (H (pt X) ∙ close β (snd a)) k r le) (λ k → snd a′ k r le)
      each : ∀ r → r ≤ j → PT.∥ Cell r ∥₁
      each r le = PT.map (λ p le′ → subst (λ le → PathP (D le)
          (λ k → (H (pt X) ∙ close β (snd a)) k r le) (λ k → snd a′ k r le)) (isProp≤ le le′) p)
        (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPathP 1 {A = D le}
          (isConnectedPath 2 (low (suc-≤-suc (positive r le)) (isConnectedEM {G' = ℤ/2} (d r))) _ _) _ _)))
        where
        D : (r ≤ j) → I → Type
        D le i = fst a′ (snd θ i) r le ≡ 0ₖ (d r)

  module Classes {X B X′ : Pointed₀}
    (a : X →∙ B) (a′ : X′ →∙ Product) (θ : X →∙ X′) where
    private
      H : ℕ → Type → Type
      H n Y = ST.∥ (Y → EM ℤ/2 n) ∥₂
      pull : ∀ n {Y Z : Type} → (Y → Z) → H n Z → H n Y
      pull n f = ST.map (λ g x → g (f x))
      repr : ∀ {Y : Type} (x : ST.∥ Y ∥₂) → PT.∥ Σ[ y ∈ Y ] (ST.∣ y ∣₂ ≡ x) ∥₁
      repr = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ y → PT.∣ y , refl ∣₁)

    module Given (κ : (r : ℕ) → r ≤ j → H (d r) (typ B)) where
      record Diagram : Type where
        field
          matrix : B →∙ Product
          represents : (r : ℕ) (le : r ≤ j) → ST.∣ (λ b → fst matrix b r le) ∣₂ ≡ κ r le
          square : Square.Homotopy a a′ θ matrix
          coherence : Square.Coherent a a′ θ matrix square
      open Diagram public

      -- The rows are equalities of cohomology classes. Representatives,
      -- homotopies, and basepoint coherences are chosen only finitely and
      -- remain under the final propositional truncation.
      realize : ((r : ℕ) → r ≤ j → 2 ≤ d r)
        → ((r : ℕ) (le : r ≤ j) → pull (d r) (fst a) (κ r le)
          ≡ ST.∣ (λ x → fst a′ (fst θ x) r le) ∣₂)
        → PT.∥ Diagram ∥₁
      realize positive rows = PT.rec PT.squash₁ assemble (finite j Cell each)
        where
        W : (r : ℕ) → r ≤ j → Type
        W r le = Σ[ f ∈ (B →∙ (EM ℤ/2 (d r) , 0ₖ (d r))) ]
          ((ST.∣ fst f ∣₂ ≡ κ r le) × ((x : typ X) → fst a′ (fst θ x) r le ≡ fst f (fst a x)))
        Cell : ℕ → Type
        Cell r = (le : r ≤ j) → W r le
        one : ∀ r (le : r ≤ j) → PT.∥ W r le ∥₁
        one r le = PT.rec PT.squash₁ choose (repr (κ r le))
          where
          choose : Σ[ f ∈ (typ B → EM ℤ/2 (d r)) ] (ST.∣ f ∣₂ ≡ κ r le) → PT.∥ W r le ∥₁
          choose (f , p) = PT.rec PT.squash₁ (λ base → PT.map
            (λ hom → (f , base) , p , (λ x → sym (funExt⁻ hom x)))
            (Iso.fun ST.PathIdTrunc₀Iso (cong (pull (d r) (fst a)) p ∙ rows r le)))
            (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPath 1
              (low (≤-trans ≤-sucℕ (suc-≤-suc (positive r le))) (isConnectedEM {G' = ℤ/2} (d r)))
              (f (pt B)) (0ₖ (d r)))))
        each : ∀ r → r ≤ j → PT.∥ Cell r ∥₁
        each r le = PT.map (λ w le′ → subst (W r) (isProp≤ le le′) w) (one r le)
        assemble : ((r : ℕ) → r ≤ j → Cell r) → PT.∥ Diagram ∥₁
        assemble ws = PT.map make (Realize.coherence a a′ θ β positive hom)
          where
          β : B →∙ Product
          β .fst b r le = fst (ws r le le .fst) b
          β .snd i r le = snd (ws r le le .fst) i
          hom : Square.Homotopy a a′ θ β
          hom x i r le = ws r le le .snd .snd x i
          make : Square.Coherent a a′ θ β hom → Diagram
          matrix (make based) = β
          represents (make based) r le = ws r le le .snd .fst
          square (make based) = hom
          coherence (make based) = based

      module Chosen (D : Diagram) where
        T : Fib a →∙ Fib a′
        T = Square.pointed a a′ θ (matrix D) (square D) (coherence D)
        covers : (z : typ (Fib a)) → fst (fst T z) ≡ fst θ (fst z)
        covers z = refl
        restrict : (γ : typ (Ω B)) → fst T (include a γ) ≡ include a′ (fst (Ω→ (matrix D)) γ)
        restrict = Square.restrict a a′ θ (matrix D) (square D) (coherence D)
