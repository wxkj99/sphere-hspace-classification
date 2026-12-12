{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionEMMapFaithfulness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup
  using (AbGroup; AbGroupStr; AbGroup→Group; AbGroupHom)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (isPropIsGroupHom; compGroupHom; GroupEquiv→GroupHom;
         GroupIso→GroupEquiv; compGroupEquiv)
open import Cubical.Homotopy.Group.Base using (πGr; π'Gr; πHom; π'Gr≅πGr; 1π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
  using (_+ₖ_; -ₖ_; -0ₖ; rUnitₖ; lUnitₖ; lCancelₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Sphere.EMDetect as Detect
import Sphere.EMEval as Eval
import Sphere.EMHom as Null

-- Evaluation is additive in the cohomology class as well as in the
-- sphere input.  The homomorphism here is the actual pullback followed
-- by the fixed evaluation on the sphere.
evaluation-in-class : (n : ℕ) (X : Pointed₀) (H : AbGroup ℓ-zero)
  (α : fst (π'Gr (suc n) X))
  → AbGroupHom (E.coHomGr (2 + n) H (typ X)) H
fst (evaluation-in-class n X H α) c = Eval.ev n X H c α
snd (evaluation-in-class n X H α) = ST.elim
  (λ z → isProp→isSet (isPropIsGroupHom
    (AbGroup→Group (E.coHomGr (2 + n) H (typ X))) (AbGroup→Group H)
    {f = λ c → Eval.ev n X H c z}))
  (λ sphere → snd (compGroupHom
    (E.coHomHom {G = H} (2 + n) (fst sphere))
    (GroupEquiv→GroupHom (Hⁿ[Sⁿ,G]≅G H (suc n))))) α

module At (G H : AbGroup ℓ-zero) (n : ℕ) where
  degree : ℕ
  degree = 2 + n

  X Y : Pointed₀
  X = EM∙ G degree
  Y = EM∙ H degree

  coordinate : GroupEquiv (πGr (suc n) Y) (AbGroup→Group H)
  coordinate = compGroupEquiv
    (GroupIso→GroupEquiv (Detect.EM-π-canonical H (suc n)))
    (Eval.eval-orientation H n)

  Faithful : (f g : X →∙ Y) → Type
  Faithful f g = (x : fst (πGr (suc n) X))
    → fst (πHom (suc n) f) x ≡ fst (πHom (suc n) g) x

  faithful : (f g : X →∙ Y) → Faithful f g → f ≡ g
  faithful f g same = →∙Homogeneous≡ (isHomogeneousEM degree)
    (funExt equal-at)
    where
    add : typ Y → typ Y → typ Y
    add = _+ₖ_ {G = H} {n = degree}

    neg : typ Y → typ Y
    neg = -ₖ_ {G = H} {n = degree}

    difference : X →∙ Y
    fst difference x = add (fst f x) (neg (fst g x))
    snd difference = cong₂ add (snd f) (cong neg (snd g) ∙ -0ₖ degree)
      ∙ rUnitₖ degree (0ₖ degree)

    same-evaluation : (α : fst (π'Gr (suc n) X))
      → Eval.ev n X H ST.∣ fst f ∣₂ α ≡ Eval.ev n X H ST.∣ fst g ∣₂ α
    same-evaluation α = Eval.eval-π-compatible n X H f α
      ∙ cong (fst (fst coordinate))
        (same (Iso.fun (fst (π'Gr≅πGr (suc n) X)) α))
      ∙ sym (Eval.eval-π-compatible n X H g α)

    difference-evaluation-zero : (α : fst (π'Gr (suc n) X))
      → Eval.ev n X H ST.∣ fst difference ∣₂ α ≡ AbGroupStr.0g (snd H)
    difference-evaluation-zero α =
      IsGroupHom.pres· (snd (evaluation-in-class n X H α))
        ST.∣ fst f ∣₂ (E.-ₕ_ {n = degree} {G = H} ST.∣ fst g ∣₂)
      ∙ cong (AbGroupStr._+_ (snd H) (Eval.ev n X H ST.∣ fst f ∣₂ α))
        (IsGroupHom.presinv (snd (evaluation-in-class n X H α)) ST.∣ fst g ∣₂)
      ∙ cong (λ z → AbGroupStr._+_ (snd H) z
          (AbGroupStr.-_ (snd H) (Eval.ev n X H ST.∣ fst g ∣₂ α)))
        (same-evaluation α)
      ∙ AbGroupStr.+InvR (snd H) (Eval.ev n X H ST.∣ fst g ∣₂ α)

    difference-π-zero : Null.π-zero (suc n) difference
    difference-π-zero x = isoFunInjective (equivToIso (fst coordinate)) _ _
      (cong (fst (fst coordinate) ∘ fst (πHom (suc n) difference))
        (sym (Iso.sec (fst (π'Gr≅πGr (suc n) X)) x))
      ∙ sym (Eval.eval-π-compatible n X H difference
        (Iso.inv (fst (π'Gr≅πGr (suc n) X)) x))
      ∙ difference-evaluation-zero (Iso.inv (fst (π'Gr≅πGr (suc n) X)) x)
      ∙ sym (IsGroupHom.pres1 (snd coordinate)))

    difference-null : difference ≡ const∙ X Y
    difference-null = Null.EM-π-zero→null G H (suc n) difference difference-π-zero

    equal-at : (x : typ X) → fst f x ≡ fst g x
    equal-at x = sym (rUnitₖ degree (fst f x))
      ∙ cong (add (fst f x)) (sym (lCancelₖ degree (fst g x)))
      ∙ assocₖ degree (fst f x) (neg (fst g x)) (fst g x)
      ∙ cong (λ z → add z (fst g x)) (cong (λ h → fst h x) difference-null)
      ∙ lUnitₖ degree (fst g x)

