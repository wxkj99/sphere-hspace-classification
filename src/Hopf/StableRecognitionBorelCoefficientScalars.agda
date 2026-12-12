{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelCoefficientScalars where

-- Every element of an exponent-two coefficient group is the image of
-- the specified scalar 1 under an actual F2 homomorphism.  The scalar
-- group is rigid: its group automorphisms fix both named elements.
-- These facts allow coefficient normalization without silently
-- identifying two different EM/sphere coordinate conventions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Fin using ()
  renaming (fzero to zero2; fone to one2; fzero≠fone to zero-not-one)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup using
  (AbGroup; AbGroupStr; AbGroupHom; AbGroupIso; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-rec; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; GroupHom≡; compGroupHom; compGroupIso; invGroupIso)
import Hopf.StableRecognitionCohomologyExponentTwo as Two

nonzero-one : (x : fst ℤ/2) → ¬ (x ≡ zero2) → x ≡ one2
nonzero-one = ℤ/2-elim (λ impossible → Empty.rec (impossible refl)) (λ _ → refl)

one-nonzero : ¬ (Path (fst ℤ/2) one2 zero2)
one-nonzero p = zero-not-one (sym p)

module At (C : AbGroup ℓ-zero) (two : Two.ExponentTwo C) where
  private
    module C = AbGroupStr (snd C)

  select : fst C → fst ℤ/2 → fst C
  select c = ℤ/2-rec C.0g c

  private
    select-add : (c : fst C) (a b : fst ℤ/2)
      → select c (AbGroupStr._+_ (snd ℤ/2) a b)
        ≡ C._+_ (select c a) (select c b)
    select-add c = ℤ/2-elim
      (ℤ/2-elim (sym (C.+IdL C.0g)) (sym (C.+IdL c)))
      (ℤ/2-elim (sym (C.+IdR c)) (sym (two c)))

  scalar : fst C → AbGroupHom ℤ/2 C
  fst (scalar c) = select c
  snd (scalar c) = makeIsGroupHom (select-add c)

  scalar-zero : (c : fst C) → fst (scalar c) zero2 ≡ C.0g
  scalar-zero c = refl

  scalar-one : (c : fst C) → fst (scalar c) one2 ≡ c
  scalar-one c = refl

  scalar-unique : (f : AbGroupHom ℤ/2 C) → f ≡ scalar (fst f one2)
  scalar-unique f = GroupHom≡ (funExt (ℤ/2-elim (IsGroupHom.pres1 (snd f)) refl))

scalar-natural : (C D : AbGroup ℓ-zero)
  (c-two : Two.ExponentTwo C) (d-two : Two.ExponentTwo D)
  (f : AbGroupHom C D) (c : fst C)
  → compGroupHom (At.scalar C c-two c) f
    ≡ At.scalar D d-two (fst f c)
scalar-natural C D c-two d-two f c = GroupHom≡
  (funExt (ℤ/2-elim (IsGroupHom.pres1 (snd f)) refl))

opaque
  scalar-automorphism : (e : AbGroupIso ℤ/2 ℤ/2) (x : fst ℤ/2)
    → Iso.fun (fst e) x ≡ x
  scalar-automorphism e = ℤ/2-elim (IsGroupHom.pres1 (snd e)) at-one
    where
    at-one : Iso.fun (fst e) one2 ≡ one2
    at-one = nonzero-one (Iso.fun (fst e) one2)
      (λ p → one-nonzero (isoFunInjective (fst e) one2 zero2
        (p ∙ sym (IsGroupHom.pres1 (snd e)))))

  scalar-coordinates-unique : {G : Group ℓ-zero}
    (e f : GroupIso G (AbGroup→Group ℤ/2)) (x : fst G)
    → Iso.fun (fst e) x ≡ Iso.fun (fst f) x
  scalar-coordinates-unique e f x =
      sym (scalar-automorphism (compGroupIso (invGroupIso e) f) (Iso.fun (fst e) x))
    ∙ cong (Iso.fun (fst f)) (Iso.ret (fst e) x)
