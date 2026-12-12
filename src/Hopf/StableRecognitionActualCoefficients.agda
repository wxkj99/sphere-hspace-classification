{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionActualCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; discreteℕ)
open import Cubical.Data.List.Base using (List; length)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; isSetBool)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Algebra.DirectSum.DirectSumHIT.Properties as DP
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
open import LW.CohBase using (H; pullH)
open import Hopf.StableRecognitionIndices using (Weight; rawWord; Adm; evalAdm)
open import Hopf.MilnorDyadicTrajectories using (parityCoefficient)
open import Hopf.StableRecognitionMonomialDetection using
  (Space; probe; probe-zero; probe-add; scalar; module A; module U)
import Hopf.StableRecognitionPolynomialColumns as Columns
import Hopf.StableRecognitionTestSpace as Finite
import Hopf.StableRecognitionOperationTotal as Operation
import Hopf.StableRecognitionWordDetection as Words
import Hopf.AdemPresentation as Algebra
import Hopf.RawCompatibility as Raw
import Hopf.GeometricAdem as Adem
import Hopf.GeometricAdemMaster as Master

private
  bit : ℤ/2 .fst → Bool
  bit = ℤ/2-elim false true
  bit-add : ∀ x y → bit (AbGroupStr._+_ (ℤ/2 .snd) x y) ≡ bit x ⊕ bit y
  bit-add = ℤ/2-elim (ℤ/2-elim refl refl) (ℤ/2-elim refl refl)

  value : H 0 Unit → Bool
  value = ST.rec isSetBool (λ f → bit (f tt))
  value-add : ∀ x y → value (E._+ₕ_ {n = 0} {G = ℤ/2} x y) ≡ value x ⊕ value y
  value-add = ST.elim2 (λ _ _ → isProp→isSet (isSetBool _ _))
    (λ f g → bit-add (f tt) (g tt))

  module Projection = DP.DecIndec-BaseProperties ℕ discreteℕ (λ n → H n Unit) U.str

decode : U.Total → Bool
decode x = value (Projection.πₖ 0 x)

decode-zero : decode U.z ≡ false
decode-zero = refl
decode-add : ∀ x y → decode (x U.⊞ y) ≡ decode x ⊕ decode y
decode-add x y = value-add (Projection.πₖ 0 x) (Projection.πₖ 0 y)
decode-scalar : ∀ b → decode (scalar b) ≡ b
decode-scalar false = refl
decode-scalar true = cong value (Projection.πₖ-id (Cup.1ₕ {G'' = ℤ/2Ring}))

private
  module O = Operation.On Space
  geometric = Adem.from-master Master.master

  input : ∀ m → H m Space
  input m = pullH m (Columns.project m 0) ST.∣ Finite.product m ∣₂

  read : ∀ m r → List ℕ → H (m + r) Space → Bool
  read m r cs x = decode (probe cs (A.embed x))

  raw : ∀ r cs → Algebra.Raw r → Bool
  raw r cs a = read (length cs) r cs (Raw.eval (length cs) a (input (length cs)))

-- These are genuine finite polynomial coefficient functionals on the
-- full Adem quotient. Their definition uses the actual RP∞ action and
-- the proved geometric Adem relations, independently of A, B, C or V.
coefficient : (r : ℕ) → List ℕ → Algebra.Op r → Bool
coefficient r cs = Q.rec isSetBool (raw r cs)
  (λ a b edge → cong (read (length cs) r cs)
    (Raw.respects-from-Adem geometric (length cs) r (input (length cs)) a b edge))

coefficient-zero : ∀ r cs → coefficient r cs Algebra.zeroOp ≡ false
coefficient-zero r cs = cong decode
  (cong (probe cs) (A.embed-zero (length cs + r)) ∙ probe-zero cs)

coefficient-add : ∀ r cs a b → coefficient r cs (a Algebra.+A b)
  ≡ coefficient r cs a ⊕ coefficient r cs b
coefficient-add r cs = Q.elimProp2 (λ _ _ → isSetBool _ _) λ a b →
  cong decode (cong (probe cs) (A.embed-add (length cs + r) _ _) ∙ probe-add cs _ _)
    ∙ decode-add _ _

on-word : ∀ w cs → coefficient (Weight w) cs Q.[ rawWord w ] ≡ parityCoefficient w cs
on-word w cs = cong decode
  (cong (probe cs) (O.on-word (length cs) w (input (length cs))
    ∙ cong (O.word w) (Columns.product (length cs) 0))
    ∙ Words.on-target w cs)
  ∙ decode-scalar (parityCoefficient w cs)

on-cast-word : ∀ w r (degree : Weight w ≡ r) cs
  → coefficient r cs Q.[ subst Algebra.Raw degree (rawWord w) ] ≡ parityCoefficient w cs
on-cast-word w r degree cs = cong (λ x → decode (probe cs x))
  (O.raw-cast (length cs) degree (rawWord w) (input (length cs))) ∙ on-word w cs

on-admissible : ∀ r cs (a : Adm r) → coefficient r cs (evalAdm a) ≡ parityCoefficient (a .fst) cs
on-admissible r cs (w , ad , degree) = on-cast-word w r degree cs
