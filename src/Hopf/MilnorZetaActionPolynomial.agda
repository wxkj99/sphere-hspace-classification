{-# OPTIONS --safe --lossy-unification #-}
module Hopf.MilnorZetaActionPolynomial where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤-sucℕ)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorZetaPrefix as Prefix
open Prefix using (snoc; reverse; map-reverse)
import Hopf.MilnorZetaAction as Action
import Hopf.MilnorPolynomialZeta as Zeta
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialProfileEvaluation as Evaluation
open Evaluation using (generate)
open import Hopf.MilnorPolynomialProfiles using (atom; atom-zero)
import Hopf.MilnorPolynomialTotalGenerators as Total

private variable ℓ ℓ' : Level

descending : ∀ {A : Type ℓ} → (n : ℕ) → (ℕ → A) → Vec A n
descending zero f = []
descending (suc n) f = f (suc n) ∷ descending n f

descending-map : ∀ {A : Type ℓ} {B : Type ℓ'} (g : A → B) n (f : ℕ → A)
  → map g (descending n f) ≡ descending n (λ k → g (f k))
descending-map g zero f = refl
descending-map g (suc n) f = cong (g (f (suc n)) ∷_) (descending-map g n f)

generate-map : ∀ {A : Type ℓ} {B : Type ℓ'} (g : A → B) n (f : ℕ → A)
  → map g (generate n f) ≡ generate n (λ k → g (f k))
generate-map g zero f = refl
generate-map g (suc n) f = cong (g (f 0) ∷_) (generate-map g n (λ k → f (suc k)))

generate-snoc : ∀ {A : Type ℓ} n (f : ℕ → A)
  → generate (suc n) f ≡ snoc (generate n f) (f n)
generate-snoc zero f = refl
generate-snoc (suc n) f = cong (f 0 ∷_) (generate-snoc n (λ k → f (suc k)))

reverse-generate : ∀ {A : Type ℓ} n (f : ℕ → A)
  → reverse (generate n (λ k → f (suc k))) ≡ descending n f
reverse-generate zero f = refl
reverse-generate (suc n) f = cong reverse (generate-snoc n (λ k → f (suc k)))
  ∙ Zeta.reverse-snoc (generate n (λ k → f (suc k))) (f (suc n))
  ∙ cong (f (suc n) ∷_) (reverse-generate n f)

reverse-descending : ∀ {A : Type ℓ} n (f : ℕ → A)
  → reverse (descending n f) ≡ generate n (λ k → f (suc k))
reverse-descending n f = cong reverse (sym (reverse-generate n f))
  ∙ Zeta.reverse-reverse (generate n (λ k → f (suc k)))

generate-atoms : ∀ n → generate n (λ k → atom n (suc k)) ≡ Generators.basis n
generate-atoms zero = refl
generate-atoms (suc n) = cong₂ _∷_ (cong (1 ∷_) (atom-zero n))
  (sym (generate-map (0 ∷_) n (λ k → atom n (suc k)))
    ∙ cong (map (0 ∷_)) (generate-atoms n))

-- This is an equality for the actual total ring homomorphism used to
-- interpret multiplication on the right by Sq, and the actual polynomial
-- ζ substitution.  It is not a new coordinate assumption.
module At (N : ℕ) where
  module P = Generators.At N
  module D = Total.At N
  module Q = Zeta.At N
  module Old = Prefix.At P.ring
  module New = Prefix.At D.T.ring
  module A = Action.At D.T.ring D.T.constants D.parameter
  module L = Evaluation.At D.T.ring D.T.constants N D.xi D.xi-zero
  open CommRingStr (snd D.T.ring) using () renaming
    (_+_ to _⊞_; _·_ to _⊗_; 1r to one)
  open Exponentiation D.T.ring

  xi : ℕ → P.P
  xi c = P.monomial (atom N c)

  lift : P.P → D.T.P
  lift = L.evaluate

  zetaPrefix : ∀ c → Vec P.P c
  zetaPrefix c = Old.zeta (descending c xi)

  liftedPrefix : ∀ c → Vec D.T.P c
  liftedPrefix c = New.zeta (descending c D.xi)

  private
    old-first : ∀ {n} → Vec P.P n → P.P
    old-first [] = CommRingStr.1r (snd P.ring)
    old-first (x ∷ xs) = x

  zeta : ℕ → P.P
  zeta c = old-first (zetaPrefix c)

  opaque
    variables : reverse P.variables ≡ descending N xi
    variables = cong reverse (cong (map P.monomial) (sym (generate-atoms N))
      ∙ generate-map P.monomial N (λ k → atom N (suc k)))
      ∙ reverse-generate N xi

    prefix-zeta : ∀ c → zetaPrefix c ≡ descending c zeta
    prefix-zeta zero = refl
    prefix-zeta (suc c) = cong (zeta (suc c) ∷_) (prefix-zeta c)

    zetaImages-prefix : Q.zetaImages ≡ reverse (zetaPrefix N)
    zetaImages-prefix = cong (λ xs → reverse (Old.zeta xs)) variables

    zetaImages-values : Q.zetaImages ≡ generate N (λ c → zeta (suc c))
    zetaImages-values = zetaImages-prefix ∙ cong reverse (prefix-zeta N)
      ∙ reverse-descending N zeta

    zeta-variable : ∀ c → c ≤ N → Q.toZeta (xi c) ≡ zeta c
    zeta-variable c small = cong (λ xs → P.substitute xs (xi c)) zetaImages-values
      ∙ Evaluation.At.on-atom P.ring P.constants N zeta refl c small

  private
    first-prefix : ∀ c → A.first (descending c D.xi) ≡ D.xi c
    first-prefix zero = sym D.xi-zero
    first-prefix (suc c) = refl

    shift-prefix : ∀ c → A.xiStep (descending c D.xi) ≡ descending c D.dXi
    shift-prefix zero = refl
    shift-prefix (suc c) = cong₂ _∷_
      (cong (λ a → D.xi (suc c) ⊞ ((a ⊗ a) ⊗ D.parameter)) (first-prefix c)
        ∙ cong (D.xi (suc c) ⊞_) (sym (D.split-square c))) (shift-prefix c)

    total-prefix : ∀ c → c ≤ N → map D.total (descending c xi) ≡ descending c D.dXi
    total-prefix zero small = refl
    total-prefix (suc c) small = cong₂ _∷_ (D.total-xi (suc c) small)
      (total-prefix c (≤-trans ≤-sucℕ small))

    lift-prefix : ∀ c → c ≤ N → map lift (descending c xi) ≡ descending c D.xi
    lift-prefix zero small = refl
    lift-prefix (suc c) small = cong₂ _∷_ (L.on-atom (suc c) small)
      (lift-prefix c (≤-trans ≤-sucℕ small))

    total-first : ∀ {n} (xs : Vec P.P n) → D.total (old-first xs) ≡ A.first (map D.total xs)
    total-first [] = IsCommRingHom.pres1 (snd D.totalHom)
    total-first (x ∷ xs) = refl

    lift-first : ∀ {n} (xs : Vec P.P n) → lift (old-first xs) ≡ A.first (map lift xs)
    lift-first [] = IsCommRingHom.pres1 (snd L.hom)
    lift-first (x ∷ xs) = refl

  opaque
    on-prefix : ∀ c → c ≤ N → map D.total (zetaPrefix c) ≡ A.zetaStep (liftedPrefix c)
    on-prefix c small = Prefix.Natural.zeta D.totalHom (descending c xi)
      ∙ cong New.zeta (total-prefix c small ∙ sym (shift-prefix c))
      ∙ A.zeta-total (descending c D.xi)

    embedded-prefix : ∀ c → c ≤ N → map lift (zetaPrefix c) ≡ liftedPrefix c
    embedded-prefix c small = Prefix.Natural.zeta L.hom (descending c xi)
      ∙ cong New.zeta (lift-prefix c small)

    on-zetaImages : map D.total Q.zetaImages ≡ reverse (A.zetaStep (liftedPrefix N))
    on-zetaImages = cong (map D.total) zetaImages-prefix
      ∙ map-reverse D.total (zetaPrefix N) ∙ cong reverse (on-prefix N ≤-refl)

    embedded-zetaImages : map lift Q.zetaImages ≡ reverse (liftedPrefix N)
    embedded-zetaImages = cong (map lift) zetaImages-prefix
      ∙ map-reverse lift (zetaPrefix N) ∙ cong reverse (embedded-prefix N ≤-refl)

    zeta-total : ∀ c → c ≤ N → D.total (zeta c) ≡ A.first (A.zetaStep (liftedPrefix c))
    zeta-total c small = total-first (zetaPrefix c) ∙ cong A.first (on-prefix c small)

    zeta-embedded : ∀ c → c ≤ N → lift (zeta c) ≡ A.first (liftedPrefix c)
    zeta-embedded c small = lift-first (zetaPrefix c) ∙ cong A.first (embedded-prefix c small)

    zeta-zero : D.total (zeta 0) ≡ one
    zeta-zero = IsCommRingHom.pres1 (snd D.totalHom)

    zeta-step : ∀ c → suc c ≤ N → D.total (zeta (suc c))
      ≡ lift (zeta (suc c)) ⊞ ((D.parameter ^ pow2 c) ⊗ D.total (zeta c))
    zeta-step c small = zeta-total (suc c) small
      ∙ cong₂ _⊞_ (sym (zeta-embedded (suc c) small))
        (cong ((D.parameter ^ pow2 c) ⊗_) (sym (zeta-total c (≤-trans ≤-sucℕ small))))

    on-generator : ∀ c → suc c ≤ N → D.total (Q.toZeta (xi (suc c)))
      ≡ lift (Q.toZeta (xi (suc c)))
        ⊞ ((D.parameter ^ pow2 c) ⊗ D.total (Q.toZeta (xi c)))
    on-generator c small = cong D.total (zeta-variable (suc c) small)
      ∙ zeta-step c small ∙ cong₂ _⊞_ (cong lift (sym (zeta-variable (suc c) small)))
        (cong (λ p → (D.parameter ^ pow2 c) ⊗ D.total p)
          (sym (zeta-variable c (≤-trans ≤-sucℕ small))))
