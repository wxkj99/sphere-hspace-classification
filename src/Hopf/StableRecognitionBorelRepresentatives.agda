{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelRepresentatives where

-- The next-page isomorphism uses specified surviving cycle
-- representatives.  This is the concrete identity needed to compare
-- H(Phi_r) with the next page's linear basis evaluation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Module
import Bott.Algebra.ModuleHomologyWindow as Native
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
import Hopf.StableRecognitionBorelCountdown as Countdown
import Hopf.StableRecognitionBorelPages as Pages
import Hopf.StableRecognitionBorelGrid as Grid
import Hopf.StableRecognitionIntegralModules as Integral

module Step (pool : Countdown.Pool) (k p q : ℕ) where
  module M = Grid.Model pool
  module C = M.Page.Coordinate k p q
  module A = Pages.Step (suc k) (Countdown.advance k pool) p q
  module H = C.Forward.HW

  next-inclusion : Linear A.Next.C.Basis A.Current.W.C.Basis
  next-inclusion = A.Current.W.insertion ∘L A.Renaming.backward

  next-cycle : F₂ A.Next.C.Basis → H.Cycles.H₁
  fst (next-cycle v) = run next-inclusion v
  snd (next-cycle v) = cong (fst C.out-backward) (A.Current.W.d-insertion (run A.Renaming.backward v))
    ∙ IsLeftModuleHom.pres0 (snd C.out-backward)

  next-value : ∀ v → fst (fst (M.Step.next-page-equivalence k p q)) (H.cycle-class (next-cycle v)) ≡ v
  next-value v = cong (fst (fst A.next-page-equivalence))
    (C.Forward.on-class (next-cycle v)
      ∙ cong A.Current.H.cycle-class (A.Current.H.Cycles.cycle-path
        {x = fst C.Forward.cycle-map (next-cycle v)}
        {y = A.Current.inserted-cycle (run A.Renaming.backward v)} refl))
    ∙ cong (run A.Renaming.forward) (A.Current.coordinates-from (run A.Renaming.backward v))
    ∙ A.Renaming.forward-backward v

  next-inverse : ∀ v → invEq (fst (M.Step.next-page-equivalence k p q)) v
    ≡ H.cycle-class (next-cycle v)
  next-inverse v = cong (invEq (fst (M.Step.next-page-equivalence k p q))) (sym (next-value v))
    ∙ retEq (fst (M.Step.next-page-equivalence k p q)) (H.cycle-class (next-cycle v))

  remaining-basis-cycle : A.Next.C.Basis → H.Cycles.H₁
  remaining-basis-cycle b = next-cycle (single b)

  remaining-basis-value : ∀ b → fst (fst (M.Step.next-page-equivalence k p q))
    (H.cycle-class (remaining-basis-cycle b)) ≡ single b
  remaining-basis-value b = next-value (single b)

  module Comparison (V : Native.Window {R = Integral.ℤRing})
    (f : Native.WindowMap C.actual-window V) where
    module F = Native.InducedWindow f

    on-next-representative : (v : F₂ A.Next.C.Basis)
      → fst F.homology-map (invEq (fst (M.Step.next-page-equivalence k p q)) v)
        ≡ F.HV.cycle-class (fst F.cycle-map (next-cycle v))
    on-next-representative v = cong (fst F.homology-map) (next-inverse v)
      ∙ F.on-class (next-cycle v)
