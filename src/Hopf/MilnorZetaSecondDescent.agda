{-# OPTIONS --safe #-}
module Hopf.MilnorZetaSecondDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Data.Vec.Base using (lookup)
open import Cubical.Algebra.CommRing
import Hopf.MilnorPolynomialGenerators as Polynomial
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialSecondDescent as Descent
import Hopf.MilnorPolynomialSecondOrder as Order
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorZetaProfileInjection as Injection
import Hopf.MilnorZetaProfileAnnihilation as Annihilation
import Hopf.MilnorZetaProfileTotal as Total
import Hopf.MilnorZetaSecondFirst as First
import Hopf.MilnorZetaSecondOperator as Operator
import Hopf.MilnorZetaSecondVariables as Generators

-- Every second coefficient on B_(k+1) actually belongs to B_k.  The
-- preimage is unique, and obeys the same quadratic product rule with
-- the explicit finite first-coefficient residue sum as correction.
module At (N k : ℕ) where
  module P = Polynomial.At N
  module S = Scaling.At N
  module F where
    raw-first : P.P → P.P
    raw-first = First.At.raw-first N k
    image : (p : P.P) → Variables.At.profile N k (raw-first p) ≡ Total.At.coefficient N (suc k) p
    image = First.At.image N k
  module E where
    second : P.P → P.P
    second = Operator.At.second N (suc k)
    cross : P.P → P.P → P.P
    cross = Operator.At.cross N (suc k)
    laws : Order.At.Laws N P.ring (Variables.At.profile N (suc k)) cross second
    laws = Operator.At.laws N (suc k)
  open CommRingStr (snd P.ring)

  hom : CommRingHom P.ring P.ring
  hom = Variables.At.profileHom N k

  correction : P.P → P.P → P.P
  correction p q = F.raw-first p · F.raw-first q

  private
    correction-image : (p q : P.P) → fst hom (correction p q) ≡ E.cross p q
    correction-image p q = IsCommRingHom.pres· (snd hom) (F.raw-first p) (F.raw-first q)
      ∙ cong₂ _·_ (F.image p) (F.image q)

    variables : (i : Fin N) → Σ[ q ∈ P.P ] (fst hom q ≡ E.second (lookup i P.variables))
    variables i = fst w , fst (snd w) ∙ sym (cong E.second (Variables.At.lookup-variable N i))
      where
      w : Generators.At.Witness N k i
      w = Generators.witness N k i

  module D = Descent.At.With N P.ring hom (Injection.At.injective N k)
    (Variables.At.profile N (suc k)) E.cross E.second E.laws
    (S.step (suc k)) correction (Annihilation.At.next N k) correction-image variables

  open D public using (raw; image; raw-laws; on-image)

  opaque
    variable-even : (i : Fin N)
      → Σ[ q ∈ P.P ] (S.step (suc k) q ≡ raw (Variables.At.var N i))
    variable-even i = fst even , snd even ∙ sym (D.on-image (Variables.At.var N i) (fst w) (fst (snd w)))
      where
      w : Generators.At.Witness N k i
      w = Generators.witness N k i
      even : Σ[ q ∈ P.P ] (S.step (suc k) q ≡ fst w)
      even = snd (snd w)

    zero-kernel : (p : P.P) → E.second p ≡ 0r → raw p ≡ 0r
    zero-kernel p vanishes = Injection.At.zero-kernel N k (raw p) (image p ∙ vanishes)
