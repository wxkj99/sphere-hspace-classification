{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionMonomialDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; discreteℕ; snotz)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (Bool; false; true; _and_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (H; cupH)
open import LW.AdemHorner using (RP)
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono; positive-pred)
open import Hopf.GeometricAdemExtension using (zeroH)
import Hopf.MilnorDyadicTrajectories as D
import Hopf.MilnorForwardCoefficients as F
open import Hopf.MilnorDyadicDegrees using (powerSum)
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionPolynomialCoefficients as Coefficient
import Hopf.StableRecognitionDyadicPowers as Power

-- Only finitely many coordinates are ever used. The common ambient
-- product avoids changing spaces when comparing two finite exponent
-- lists. Detection itself extracts one ordinary Künneth coefficient
-- per entry and ends by restriction to the chosen point.
Space : Type
Space = ℕ → RP
module A = Total.On Space
module U = Total.On Unit

coordinate : ℕ → H 1 Space
coordinate n = ST.∣ (λ x → x n) ∣₂

monomial : ℕ → List ℕ → A.Total
monomial n [] = A.one
monomial n (c ∷ cs) = A.power (pow2 c) (A.embed (coordinate n)) A.⊗ monomial (suc n) cs

class : (n : ℕ) (cs : List ℕ) → H (powerSum cs) Space
class n [] = Cup.1ₕ {G'' = ℤ/2Ring}
class n (c ∷ cs) = subst (λ d → H d Space) (+'≡+ (pow2 c) (powerSum cs))
  (cupH (pow2 c) (powerSum cs) (Power.At.pow Space (coordinate n) (pow2 c)) (class (suc n) cs))

normal : ∀ n cs → A.embed (class n cs) ≡ monomial n cs
normal n [] = refl
normal n (c ∷ cs) = A.embed-cast (+'≡+ (pow2 c) (powerSum cs)) _
  ∙ cong₂ A._⊗_ (Power.At.normal Space (coordinate n) (pow2 c)) (normal (suc n) cs)

prepend : RP × Space → Space
prepend (x , xs) zero = x
prepend (x , xs) (suc n) = xs n
module Prep = Total.Pull prepend
module P = Total.Pull {X = RP × Space} snd
module C = Coefficient.At Space

private
  shifted : ∀ n cs → Prep.map (monomial (suc n) cs) ≡ P.map (monomial n cs)
  shifted n [] = refl
  shifted n (c ∷ cs) = Prep.product _ _
    ∙ cong₂ C.B._⊗_
      (Prep.power (pow2 c) (A.embed (coordinate (suc n)))
        ∙ sym (P.power (pow2 c) (A.embed (coordinate n))))
      (shifted (suc n) cs)
    ∙ sym (P.product _ _)

  front : ∀ c cs → Prep.map (monomial 0 (c ∷ cs)) ≡ C.monomial (pow2 c) (monomial 0 cs)
  front c cs = Prep.product _ _
    ∙ cong₂ C.B._⊗_ (Prep.power (pow2 c) (A.embed (coordinate 0))) (shifted 0 cs)

  strict-power : ∀ {c d} → c < d → pow2 c < pow2 d
  strict-power {c} high = ≤-trans (≤-+-≤ (pow2-positive c) ≤-refl) (pow2-mono high)

  different-power : ∀ c d → ¬ (c ≡ d) → ¬ (pow2 c ≡ pow2 d)
  different-power c d apart same with splitℕ-≤ c d
  ... | inl low = <-irrefl (subst (pow2 c <_) (sym same) (strict-power (≤→< low apart)))
  ... | inr high = <-irrefl (subst (pow2 d <_) same (strict-power high))

coefficient : ℕ → A.Total → A.Total
coefficient e x = C.read e (Prep.map x)

coefficient-hit : ∀ c cs → coefficient (pow2 c) (monomial 0 (c ∷ cs)) ≡ monomial 0 cs
coefficient-hit c cs = cong (C.read (pow2 c)) (front c cs) ∙ C.monomial-hit (pow2 c) (monomial 0 cs)

coefficient-miss : ∀ c d → ¬ (c ≡ d) → ∀ ds
  → coefficient (pow2 c) (monomial 0 (d ∷ ds)) ≡ A.z
coefficient-miss c d apart ds = cong (C.read (pow2 c)) (front d ds)
  ∙ C.monomial-miss (pow2 c) (pow2 d) (different-power c d apart) (monomial 0 ds)

coefficient-empty : ∀ c → coefficient (pow2 c) A.one ≡ A.z
coefficient-empty c = subst (λ e → C.read e C.B.one ≡ A.z)
  (positive-pred (pow2 c) (pow2-positive c)) (C.constant-positive (predℕ (pow2 c)) A.one)

basepoint : Unit → Space
basepoint _ _ = 0ₖ 1
module Base = Total.Pull basepoint

probe : List ℕ → A.Total → U.Total
probe [] = Base.map
probe (c ∷ cs) x = probe cs (coefficient (pow2 c) x)

probe-zero : ∀ cs → probe cs A.z ≡ U.z
probe-zero [] = refl
probe-zero (c ∷ cs) = probe-zero cs

probe-add : ∀ cs x y → probe cs (x A.⊞ y) ≡ probe cs x U.⊞ probe cs y
probe-add [] x y = refl
probe-add (c ∷ cs) x y = probe-add cs (coefficient (pow2 c) x) (coefficient (pow2 c) y)

scalar : Bool → U.Total
scalar false = U.z
scalar true = U.one

private
  power-zero : ∀ n → 0 < n → U.power n U.z ≡ U.z
  power-zero zero bad = Empty.rec (¬-<-zero bad)
  power-zero (suc n) positive = refl

  at-base : ∀ n c cs → Base.map (monomial n (c ∷ cs)) ≡ U.z
  at-base n c cs = Base.product _ _
    ∙ cong (U._⊗ Base.map (monomial (suc n) cs))
      (Base.power (pow2 c) (A.embed (coordinate n))
        ∙ cong (U.power (pow2 c)) (U.embed-zero 1)
        ∙ power-zero (pow2 c) (pow2-positive c))

pairing : ∀ cs ds → probe cs (monomial 0 ds) ≡ scalar (F.listEqual ds cs)
pairing [] [] = refl
pairing [] (d ∷ ds) = at-base 0 d ds
pairing (c ∷ cs) [] = cong (probe cs) (coefficient-empty c) ∙ probe-zero cs
pairing (c ∷ cs) (d ∷ ds) = choose (discreteℕ d c)
  where
  choose : Dec (d ≡ c) → probe (c ∷ cs) (monomial 0 (d ∷ ds))
    ≡ scalar (D.equal d c and F.listEqual ds cs)
  choose (yes same) = cong (probe cs)
      (cong (λ d → coefficient (pow2 c) (monomial 0 (d ∷ ds))) same ∙ coefficient-hit c ds)
    ∙ pairing cs ds
    ∙ sym (cong scalar (cong (_and F.listEqual ds cs)
      (cong (D.equal d) (sym same) ∙ D.equal-hit d)))
  choose (no apart) = cong (probe cs) (coefficient-miss c d (λ p → apart (sym p)) ds)
    ∙ probe-zero cs
    ∙ sym (cong scalar (cong (_and F.listEqual ds cs) (D.equal-miss d c apart)))

one-nonzero : ¬ (U.one ≡ U.z)
one-nonzero p = snotz (cong fst (cong value (U.injective (p ∙ sym (U.embed-zero 0)))))
  where
  value : H 0 Unit → ℤ/2 .fst
  value = ST.rec (AbGroupStr.is-set (ℤ/2 .snd)) (λ f → f tt)
