{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelTermCohomology where

-- Separate ordinary base and fibre values of the SAME ordered terms.
-- All cups retain their homogeneous degrees.  Total cohomology is
-- used only for comparing their finite products without suppressing
-- degree transports; equality reflects back in each fixed degree.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionBorelTerms as Terms
import Hopf.StableRecognitionBorelConstantCoefficients as Constant
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars
import Hopf.StableRecognitionBorelCoefficientMaps as Maps

module On (Index : Type) (weight : Index → ℕ) (B F : Type)
  (x-class : (a : Index) → Cohomology.coHom (weight a) ℤ/2 F)
  (y-class : (a : Index) → Cohomology.coHom (suc (weight a)) ℤ/2 B) where
  private
    module I = Insertion.On B F
    module TB = Total.On B
    module TF = Total.On F
  module T = Terms.On Index weight

  base-unit : Cohomology.coHom 0 ℤ/2 B
  base-unit = Constant.constant B one2

  fiber-unit : Cohomology.coHom 0 ℤ/2 F
  fiber-unit = Constant.constant F one2

  base : (t : T.Term) → Cohomology.coHom (T.p t) ℤ/2 B
  base T.one = base-unit
  base (T.X due a) = base-unit
  base (T.Y a) = y-class a
  base (u T.⊗ v) = I.base-cup (T.p u) (T.p v) (base u) (base v)

  fiber : (t : T.Term) → Cohomology.coHom (T.q t) ℤ/2 F
  fiber T.one = fiber-unit
  fiber (T.X due a) = x-class a
  fiber (T.Y a) = fiber-unit
  fiber (u T.⊗ v) = I.fiber-cup (T.q u) (T.q v) (fiber u) (fiber v)

  inserted : (t : T.Term) → Cohomology.coHom (T.p t)
    (Cohomology.coHomGr (T.q t) ℤ/2 F) B
  inserted t = I.insert (T.p t) (T.q t) (fiber t) (base t)

  constant-insertion : (q : ℕ) (c : Cohomology.coHom q ℤ/2 F)
    → I.insert 0 q c base-unit ≡ Constant.constant B c
  constant-insertion q c = refl

  unit-insertion : (p : ℕ) (u : Cohomology.coHom p ℤ/2 B)
    → Constant.insert F B p u ≡ I.insert p 0 fiber-unit u
  unit-insertion p u = cong (λ φ → Maps.At.map B p φ u)
    (Scalars.At.scalar-unique (I.coefficient 0) (I.double 0) (Constant.unit F))

  base-one : TB.embed base-unit ≡ TB.one
  base-one = refl

  fiber-one : TF.embed fiber-unit ≡ TF.one
  fiber-one = refl

  base-tensor : (u v : T.Term)
    → TB.embed (base (u T.⊗ v)) ≡ TB.embed (base u) TB.⊗ TB.embed (base v)
  base-tensor u v = TB.embed-cast (+'≡+ (T.p u) (T.p v)) _

  fiber-tensor : (u v : T.Term)
    → TF.embed (fiber (u T.⊗ v)) ≡ TF.embed (fiber u) TF.⊗ TF.embed (fiber v)
  fiber-tensor u v = TF.embed-cast (+'≡+ (T.q u) (T.q v)) _

  base-power : (a : Index) (j : ℕ)
    → TB.embed (base (T.y-power a j)) ≡ TB.power j (TB.embed (y-class a))
  base-power a zero = base-one
  base-power a (suc j) = base-tensor (T.Y a) (T.y-power a j)
    ∙ cong (TB.embed (y-class a) TB.⊗_) (base-power a j)

  fiber-power : (a : Index) (j : ℕ)
    → TF.embed (fiber (T.y-power a j)) ≡ TF.one
  fiber-power a zero = fiber-one
  fiber-power a (suc j) = fiber-tensor (T.Y a) (T.y-power a j)
    ∙ cong₂ TF._⊗_ fiber-one (fiber-power a j) ∙ TF.unit-mul TF.one

  exponent : Basis → ℕ
  exponent (power j) = j
  exponent (mixed j) = j

  fiber-factor-value : Index → Basis → TF.Total
  fiber-factor-value a (power j) = TF.one
  fiber-factor-value a (mixed j) = TF.embed (x-class a)

  base-factor : (due : Bool) (a : Index) (b : Basis)
    → TB.embed (base (T.factor due a b))
      ≡ TB.power (exponent b) (TB.embed (y-class a))
  base-factor due a (power j) = base-power a j
  base-factor due a (mixed j) = base-tensor (T.X due a) (T.y-power a j)
    ∙ cong₂ TB._⊗_ base-one (base-power a j)
    ∙ TB.unit-mul (TB.power j (TB.embed (y-class a)))

  fiber-factor : (due : Bool) (a : Index) (b : Basis)
    → TF.embed (fiber (T.factor due a b)) ≡ fiber-factor-value a b
  fiber-factor due a (power j) = fiber-power a j
  fiber-factor due a (mixed j) = fiber-tensor (T.X due a) (T.y-power a j)
    ∙ cong (TF.embed (x-class a) TF.⊗_) (fiber-power a j)
    ∙ TF.mul-unit (TF.embed (x-class a))
