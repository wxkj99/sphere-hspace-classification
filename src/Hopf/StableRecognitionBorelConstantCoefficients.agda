{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelConstantCoefficients where

-- The degree-zero coefficient unit and its exact compatibility with
-- coefficient maps and base pullback, before any geometric page is
-- substituted.  This fixes the normalization of a pulled bottom class.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; GroupHom≡; compGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM; inducedFun-EM-comp)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E

constant : {G : AbGroup ℓ-zero} (A : Type) → fst G → E.coHom 0 G A
constant A x = ST.∣ (λ _ → x) ∣₂

unit : (A : Type) → AbGroupHom ℤ/2 (E.coHomGr 0 ℤ/2 A)
fst (unit A) = constant A
snd (unit A) = makeIsGroupHom (λ x y → refl)

unit-pull : {A B : Type} (f : B → A)
  → compGroupHom (unit A) (E.coHomHom 0 f) ≡ unit B
unit-pull f = GroupHom≡ (funExt λ x → refl)

map : {A B : Type} {G H : AbGroup ℓ-zero} (p : ℕ)
  → AbGroupHom G H → (B → A) → E.coHom p G A → E.coHom p H B
map p φ base = ST.map (λ u b → inducedFun-EM φ p (u (base b)))

insert : (F A : Type) (p : ℕ) → E.coHom p ℤ/2 A → E.coHom p (E.coHomGr 0 ℤ/2 F) A
insert F A p = map p (unit F) (λ a → a)

unit-square : {A B F G : Type} (p : ℕ) (base : B → A)
  (φ : AbGroupHom (E.coHomGr 0 ℤ/2 F) (E.coHomGr 0 ℤ/2 G))
  → compGroupHom (unit F) φ ≡ unit G
  → (x : E.coHom p ℤ/2 A)
  → map p φ base (insert F A p x) ≡ insert G B p (E.coHomFun p base x)
unit-square {F = F} p base φ units = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ u → cong ST.∣_∣₂ (funExt λ b →
    sym (inducedFun-EM-comp (unit F) φ p (u (base b)))
      ∙ cong (λ h → inducedFun-EM h p (u (base b))) units))

constant-square : {A B : Type} {G H : AbGroup ℓ-zero}
  (φ : AbGroupHom G H) (base : B → A) (c : fst G)
  → map 0 φ base (constant A c) ≡ constant B (fst φ c)
constant-square φ base c = refl

coefficient-square : {A B : Type} {G G' H H' : AbGroup ℓ-zero}
  (p : ℕ) (base : B → A)
  (top : AbGroupHom G H) (left : AbGroupHom G G')
  (right : AbGroupHom H H') (bottom : AbGroupHom G' H')
  → compGroupHom top right ≡ compGroupHom left bottom
  → (x : E.coHom p G A)
  → map p right (λ b → b) (map p top base x)
    ≡ map p bottom base (map p left (λ a → a) x)
coefficient-square p base top left right bottom square =
  ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ST.∣_∣₂ (funExt λ b →
      sym (inducedFun-EM-comp top right p (u (base b)))
        ∙ cong (λ h → inducedFun-EM h p (u (base b))) square
        ∙ inducedFun-EM-comp left bottom p (u (base b)))
