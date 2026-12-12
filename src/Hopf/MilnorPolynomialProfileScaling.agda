{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialProfileScaling where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _·_; ·-distribˡ; ·-distribʳ; ·-identityˡ; inj-sm·; 0≡m·0)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; replicate; head; tail)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_)
open import Cubical.Tactics.NatSolver
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (Poly; PolyCommRing)
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
import Hopf.MilnorPolynomialReindex as Reindex

-- Exponents of the generators of B_j in the conjugate coordinates.
-- Coordinate i (starting at zero) is multiplied by 2^max(j-i,0).
code : ∀ {N} → ℕ → Vec ℕ N → Vec ℕ N
code j [] = []
code j (r ∷ rs) = (pow2 j · r) ∷ code (predℕ j) rs

code-zero : ∀ N j → code j (replicate {n = N} 0) ≡ replicate 0
code-zero zero j = refl
code-zero (suc N) j = cong₂ _∷_ (sym (0≡m·0 (pow2 j))) (code-zero N (predℕ j))

code-add : ∀ {N} j (rs ss : Vec ℕ N) → code j (rs +n-vec ss) ≡ code j rs +n-vec code j ss
code-add j [] [] = refl
code-add j (r ∷ rs) (s ∷ ss) = cong₂ _∷_ (sym (·-distribˡ (pow2 j) r s))
  (code-add (predℕ j) rs ss)

code-identity : ∀ {N} (rs : Vec ℕ N) → code 0 rs ≡ rs
code-identity [] = refl
code-identity (r ∷ rs) = cong₂ _∷_ (·-identityˡ r) (code-identity rs)

private
  cancel-power : ∀ j r s → pow2 j · r ≡ pow2 j · s → r ≡ s
  cancel-power j r s same = inj-sm· {m = predℕ (pow2 j)} {l = r} {n = s}
    (cong (_· r) (positive-pred (pow2 j) (pow2-positive j))
    ∙ same ∙ sym (cong (_· s) (positive-pred (pow2 j) (pow2-positive j))))

code-injective : ∀ {N} j (rs ss : Vec ℕ N) → code j rs ≡ code j ss → rs ≡ ss
code-injective j [] [] same = refl
code-injective j (r ∷ rs) (s ∷ ss) same = cong₂ _∷_
  (cancel-power j r s (cong head same)) (code-injective (predℕ j) rs ss (cong tail same))

-- One profile step squares precisely the first j variables.
twiceFirst : ∀ {N} → ℕ → Vec ℕ N → Vec ℕ N
twiceFirst zero rs = rs
twiceFirst (suc j) [] = []
twiceFirst (suc j) (r ∷ rs) = (r + r) ∷ twiceFirst j rs

twice-zero : ∀ N j → twiceFirst j (replicate {n = N} 0) ≡ replicate 0
twice-zero N zero = refl
twice-zero zero (suc j) = refl
twice-zero (suc N) (suc j) = cong (0 ∷_) (twice-zero N j)

twice-add : ∀ {N} j (rs ss : Vec ℕ N) → twiceFirst j (rs +n-vec ss) ≡ twiceFirst j rs +n-vec twiceFirst j ss
twice-add zero rs ss = refl
twice-add (suc j) [] [] = refl
twice-add (suc j) (r ∷ rs) (s ∷ ss) = cong₂ _∷_ shuffle (twice-add j rs ss)
  where
  shuffle : (r + s) + (r + s) ≡ (r + r) + (s + s)
  shuffle = solveℕ!

next-scaling : ∀ {N} j (rs : Vec ℕ N) → code j (twiceFirst (suc j) rs) ≡ code (suc j) rs
next-scaling j [] = refl
next-scaling zero (r ∷ rs) = cong₂ _∷_
  (sym (·-distribˡ (pow2 0) r r) ∙ ·-distribʳ (pow2 0) (pow2 0) r) refl
next-scaling (suc j) (r ∷ rs) = cong₂ _∷_
  (sym (·-distribˡ (pow2 (suc j)) r r) ∙ ·-distribʳ (pow2 (suc j)) (pow2 (suc j)) r)
  (next-scaling j rs)

module At (N : ℕ) where
  P = Poly ℤ/2CommRing N
  ring = PolyCommRing ℤ/2CommRing N

  profile : ℕ → P → P
  profile j = Reindex.Linear.map N N (code j)
  profileHom : ∀ j → CommRingHom ring ring
  profileHom j = Reindex.Linear.ringHom N N (code j) (code-zero N j) (code-add j)

  step : ℕ → P → P
  step j = Reindex.Linear.map N N (twiceFirst j)
  stepHom : ∀ j → CommRingHom ring ring
  stepHom j = Reindex.Linear.ringHom N N (twiceFirst j) (twice-zero N j) (twice-add j)

  opaque
    initial : ∀ p → profile 0 p ≡ p
    initial p = cong (λ f → Reindex.Linear.map N N f p) (funExt code-identity)
      ∙ Reindex.Identity.identity N p

    next : ∀ j p → profile j (step (suc j) p) ≡ profile (suc j) p
    next j p = Reindex.Composition.compose N N N (twiceFirst (suc j)) (code j) p
      ∙ cong (λ f → Reindex.Linear.map N N f p) (funExt (next-scaling j))
