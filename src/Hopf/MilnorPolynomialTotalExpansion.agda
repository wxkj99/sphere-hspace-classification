{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTotalExpansion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-trans; ≤-sucℕ)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-assoc; +n-vec-lid)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; _and_; if_then_else_; isSetBool)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.AdemPresentation using (Op; Sq; _*A_)
open import Hopf.MilnorDyadicTrajectories using (equal; Bounded)
import Hopf.MilnorRightProfiles as Right
open Right using (RightStep; doneR; keepR; splitR; count; sumRight; right-cong)
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialProfiles as Profiles
open Profiles using (atom; atom-zero; counting; profile-bounded)
import Hopf.MilnorPolynomialProfileEvaluation as Evaluation

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module At (N : ℕ) where
  module P = Polynomial.At N
  module T = Generators.At (suc N)
  open CommRingStr (snd T.ring) using (is-set; +Assoc; +IdR; +Comm; ·IdL; ·DistL+)
    renaming (_+_ to _⊞_; _·_ to _⊗_; 0r to z; 1r to one)

  term : ℕ → List ℕ → T.P
  term k cs = T.monomial (k V.∷ counting N cs)

  xi : ℕ → T.P
  xi c = T.monomial (0 V.∷ atom N c)

  split : ℕ → T.P
  split c = T.monomial (1 V.∷ (atom N c +n-vec atom N c))

  dXi : ℕ → T.P
  dXi zero = one
  dXi (suc c) = xi (suc c) ⊞ split c

  module E = Evaluation.At T.ring T.constants N dXi refl
  total : P.P → T.P
  total = E.evaluate
  totalHom : CommRingHom P.ring T.ring
  totalHom = E.hom

  sum : ∀ cs → (RightStep cs → T.P) → T.P
  sum [] f = f doneR
  sum (zero ∷ cs) f = sum cs (λ s → f (keepR 0 s))
  sum (suc c ∷ cs) f = sum cs (λ s → f (keepR (suc c) s)) ⊞ sum cs (λ s → f (splitR c s))

  opaque
    sum-cong : ∀ cs f g → (∀ s → f s ≡ g s) → sum cs f ≡ sum cs g
    sum-cong [] f g e = e doneR
    sum-cong (zero ∷ cs) f g e = sum-cong cs _ _ (λ s → e (keepR 0 s))
    sum-cong (suc c ∷ cs) f g e = cong₂ _⊞_
      (sum-cong cs _ _ (λ s → e (keepR (suc c) s)))
      (sum-cong cs _ _ (λ s → e (splitR c s)))

  opaque
    sum-multiply : ∀ x cs f → x ⊗ sum cs f ≡ sum cs (λ s → x ⊗ f s)
    sum-multiply x [] f = refl
    sum-multiply x (zero ∷ cs) f = sum-multiply x cs (λ s → f (keepR 0 s))
    sum-multiply x (suc c ∷ cs) f = CommRingStr.·DistR+ (snd T.ring) x
      (sum cs (λ s → f (keepR (suc c) s))) (sum cs (λ s → f (splitR c s)))
      ∙ cong₂ _⊞_ (sum-multiply x cs (λ s → f (keepR (suc c) s)))
        (sum-multiply x cs (λ s → f (splitR c s)))

  private
    keep-term : ∀ c k cs → xi c ⊗ term k cs ≡ term k (c ∷ cs)
    keep-term c k cs = refl
    split-term : ∀ c k cs → split c ⊗ term k cs ≡ term (suc k) (c ∷ c ∷ cs)
    split-term c k cs = cong (λ rs → T.monomial (suc k V.∷ rs))
      (sym (+n-vec-assoc (atom N c) (atom N c) (counting N cs)))
    zero-term : ∀ k cs → term k (0 ∷ cs) ≡ term k cs
    zero-term k cs = cong (λ rs → T.monomial (k V.∷ rs))
      (cong (_+n-vec counting N cs) (atom-zero N) ∙ +n-vec-lid (counting N cs))

  opaque
    expansion : ∀ cs → Evaluation.Values.product T.ring dXi cs
      ≡ sum cs (λ s → term (count s) (Right.profile s))
    expansion [] = refl
    expansion (zero ∷ cs) = ·IdL (Evaluation.Values.product T.ring dXi cs) ∙ expansion cs
      ∙ sum-cong cs _ _ (λ s → sym (zero-term (count s) (Right.profile s)))
    expansion (suc c ∷ cs) = cong (dXi (suc c) ⊗_) (expansion cs)
      ∙ ·DistL+ (xi (suc c)) (split c) (sum cs (λ s → term (count s) (Right.profile s)))
      ∙ cong₂ _⊞_ (sum-multiply (xi (suc c)) cs _ ∙ sum-cong cs _ _ (λ s → keep-term (suc c) (count s) (Right.profile s)))
        (sum-multiply (split c) cs _ ∙ sum-cong cs _ _ (λ s → split-term c (count s) (Right.profile s)))

  opaque
    on-monomial : ∀ rs → total (P.monomial rs)
      ≡ sum (P.profile rs) (λ s → term (count s) (Right.profile s))
    on-monomial rs = E.on-monomial rs ∙ expansion (P.profile rs)

