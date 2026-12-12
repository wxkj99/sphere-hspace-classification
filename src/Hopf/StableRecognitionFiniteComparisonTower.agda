{-# OPTIONS --safe #-}
module Hopf.StableRecognitionFiniteComparisonTower where

-- A genuinely finite iteration of the actual quotient comparison. Each
-- step contains a two-term differential and an equivalence from its
-- actual image quotient to the next object. Comparison maps commute with
-- those specified equivalences. No surjectivity is stored in the tower.
--
-- At the fixed source of a bottom-row differential, this is the finite
-- descent that lifts cycles from the stable page. For the bottom row
-- itself, the second descent uses the separately proved kernel lifts.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology
open import Bott.Algebra.TwoTermChainComparison
open import Hopf.StableRecognitionFiniteComparison

module AcrossEquivalences {ℓ : Level} {A B A' B' : Type ℓ}
  (e : A ≃ A') (e' : B ≃ B') (f : A → B) (g : A' → B')
  (square : ∀ x → g (fst e x) ≡ fst e' (f x)) where

  surjective : isSurjection g → isSurjection f
  surjective onto y = PT.map
    (λ { (x , p) → invEq e x , equiv-injective (snd e') _ _
      (sym (square (invEq e x)) ∙ cong g (secEq e x) ∙ p) })
    (onto (fst e' y))

  injective : Injective g → Injective f
  injective mono x y p = equiv-injective (snd e) x y
    (mono (fst e x) (fst e y)
      (square x ∙ cong (fst e') p ∙ sym (square y)))

  equivalence : isSet B → isEquiv g → isEquiv f
  equivalence setB eq = isEmbedding×isSurjection→isEquiv
    (injEmbedding setB (injective (equiv-injective eq) _ _)
      , surjective (isEquiv→isSurjection eq))

module Finite {ℓ : Level} (R : Ring ℓ) where
  mutual
    Tower : ℕ → Type (ℓ-suc ℓ)
    Tower zero = LeftModule R ℓ
    Tower (suc n) = Σ[ C ∈ TwoTerm R ] Σ[ T ∈ Tower n ]
      LeftModuleEquiv (NativeHomology.H₀-module C) (carrier n T)

    carrier : (n : ℕ) → Tower n → LeftModule R ℓ
    carrier zero A = A
    carrier (suc n) (C , T , q) = TwoTerm.C₀ C

  mutual
    TowerMap : (n : ℕ) → Tower n → Tower n → Type ℓ
    TowerMap zero A B = LeftModuleHom A B
    TowerMap (suc n) (C , T , q) (D , U , q') =
      Σ[ f ∈ ChainMap C D ] Σ[ g ∈ TowerMap n T U ]
        ((x : NativeHomology.H₀ C)
          → fst (head-map n g) (fst (fst q) x)
            ≡ fst (fst q') (fst (Induced.H₀-map f) x))

    head-map : (n : ℕ) {T U : Tower n} → TowerMap n T U
      → LeftModuleHom (carrier n T) (carrier n U)
    head-map zero f = f
    head-map (suc n) (f , g , square) = ChainMap.map₀ f

  -- Every incoming map is surjective. This is precisely the hypothesis
  -- supplied by the previously established iso region in cycle lifting.
  IncomingSurjective : (n : ℕ) {T U : Tower n} → TowerMap n T U → Type ℓ
  IncomingSurjective zero f = Lift ℓ Unit
  IncomingSurjective (suc n) (f , g , square) =
    isSurjection (fst (ChainMap.map₁ f)) × IncomingSurjective n g

  TerminalSurjective : (n : ℕ) {T U : Tower n} → TowerMap n T U → Type ℓ
  TerminalSurjective zero f = isSurjection (fst f)
  TerminalSurjective (suc n) (f , g , square) = TerminalSurjective n g

  descend-surjective : (n : ℕ) {T U : Tower n} (f : TowerMap n T U)
    → IncomingSurjective n f → TerminalSurjective n f
    → isSurjection (fst (head-map n f))
  descend-surjective zero f incoming terminal = terminal
  descend-surjective (suc n) {T = C , T , q} {U = D , U , q'}
      (f , g , square) (incoming , rest) terminal =
    TwoTermComparison.middle-surjective f incoming quotient-sur
    where
    quotient-sur : isSurjection (fst (Induced.H₀-map f))
    quotient-sur = AcrossEquivalences.surjective (fst q) (fst q')
      (fst (Induced.H₀-map f)) (fst (head-map n g)) square
      (descend-surjective n g rest terminal)

  AllSurjective : (n : ℕ) {T U : Tower n} → TowerMap n T U → Type ℓ
  AllSurjective zero f = isSurjection (fst f)
  AllSurjective (suc n) (f , g , square) =
    isSurjection (fst (ChainMap.map₀ f)) × AllSurjective n g

  all-surjective : (n : ℕ) {T U : Tower n} (f : TowerMap n T U)
    → IncomingSurjective n f → TerminalSurjective n f → AllSurjective n f
  all-surjective zero f incoming terminal = terminal
  all-surjective (suc n) {T = C , T , q} {U = D , U , q'}
      (f , g , square) (incoming , rest) terminal =
    descend-surjective (suc n) {T = C , T , q} {U = D , U , q'}
      (f , g , square) (incoming , rest) terminal ,
    all-surjective n g rest terminal

  -- To recover an isomorphism in the middle of an exact row one must
  -- additionally lift kernels. Keeping this condition separate prevents
  -- the invalid inference from ambient isomorphism to cycle surjectivity.
  IncomingAndKernel : (n : ℕ) {T U : Tower n} → TowerMap n T U → Type ℓ
  IncomingAndKernel zero f = Lift ℓ Unit
  IncomingAndKernel (suc n) (f , g , square) =
    (isEquiv (fst (ChainMap.map₁ f)) × isSurjection (fst (Induced.H₁-map f)))
      × IncomingAndKernel n g

  TerminalEquivalence : (n : ℕ) {T U : Tower n} → TowerMap n T U → Type ℓ
  TerminalEquivalence zero f = isEquiv (fst f)
  TerminalEquivalence (suc n) (f , g , square) = TerminalEquivalence n g

  descend-equivalence : (n : ℕ) {T U : Tower n} (f : TowerMap n T U)
    → IncomingAndKernel n f → TerminalEquivalence n f
    → isEquiv (fst (head-map n f))
  descend-equivalence zero f control terminal = terminal
  descend-equivalence (suc n) {T = C , T , q} {U = D , U , q'}
      (f , g , square) ((incoming , kernels) , rest) terminal =
    snd (fst (TwoTermComparison.middle-equivalence f incoming kernels quotient-eq))
    where
    quotient-eq : isEquiv (fst (Induced.H₀-map f))
    quotient-eq = AcrossEquivalences.equivalence (fst q) (fst q')
      (fst (Induced.H₀-map f)) (fst (head-map n g)) square
      (LeftModuleStr.is-set (snd (NativeHomology.H₀-module D)))
      (descend-equivalence n g rest terminal)

  AllEquivalences : (n : ℕ) {T U : Tower n} → TowerMap n T U → Type ℓ
  AllEquivalences zero f = isEquiv (fst f)
  AllEquivalences (suc n) (f , g , square) =
    isEquiv (fst (ChainMap.map₀ f)) × AllEquivalences n g

  all-equivalences : (n : ℕ) {T U : Tower n} (f : TowerMap n T U)
    → IncomingAndKernel n f → TerminalEquivalence n f → AllEquivalences n f
  all-equivalences zero f control terminal = terminal
  all-equivalences (suc n) {T = C , T , q} {U = D , U , q'}
      (f , g , square) ((incoming , kernels) , rest) terminal =
    descend-equivalence (suc n) {T = C , T , q} {U = D , U , q'}
      (f , g , square) ((incoming , kernels) , rest) terminal ,
    all-equivalences n g rest terminal
