{-# OPTIONS --safe #-}
module Hopf.CriticalLoopBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc; cong-∙)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; →∙J; typ; pt)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso; ←∙∙lCancel-refl-refl)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (fiber)

-- Restricting a map of fibers to the right action of loops uses the
-- actual whiskering in Ω→, not an assumption that the base path is refl.
close : ∀ {X Y : Pointed₀} (e : X →∙ Y) {x} → x ≡ pt X → fst e x ≡ pt Y
close e t = cong (fst e) t ∙ snd e

close-action : ∀ {X Y : Pointed₀} (e : X →∙ Y) {x} (t : x ≡ pt X) (g : typ (Ω X))
  → close e (t ∙ g) ≡ close e t ∙ fst (Ω→ e) g
close-action {X} {Y} =
  →∙J (λ b e → ∀ {x} (t : x ≡ pt X) (g : typ (Ω X)) →
    close e (t ∙ g) ≡ close e t ∙ fst (Ω→ e) g)
    (λ f t g → sym (rUnit _) ∙ cong-∙ f t g
       ∙ cong₂ _∙_ (rUnit (cong f t)) (rUnit (cong f g)))

reverse : ∀ {X Y : Pointed₀} (e : X →∙ Y) (g : typ (Ω X))
  → fst (Ω→ e) (sym g) ≡ sym (fst (Ω→ e) g)
reverse {X} {Y} =
  →∙J (λ b e → (g : typ (Ω X)) → fst (Ω→ e) (sym g) ≡ sym (fst (Ω→ e) g))
    (λ f g → sym (rUnit (cong f (sym g))) ∙ cong sym (rUnit (cong f g)))

Fib : ∀ {X Y : Pointed₀} → X →∙ Y → Pointed₀
Fib {X} {Y} f = fiber (fst f) (pt Y) , (pt X , snd f)

include : ∀ {X Y : Pointed₀} (f : X →∙ Y) → typ (Ω Y) → typ (Fib f)
include {X} f g = pt X , snd f ∙ g

-- The two loop directions exchange roles in ΩFibreIso. Keep the
-- transpose explicit here so its sign can be dealt with on the input.
Boundary : ∀ {X Y : Pointed₀} (f : X →∙ Y) → Type
Boundary {X} {Y} f = Σ[ q ∈ (include f refl ≡ pt (Fib f)) ]
  ((g : typ (Ω (Ω Y))) → Iso.inv (ΩFibreIso f) (refl , snd (Ω→ f) ∙ g)
    ≡ fst (Ω→ {A = Ω Y} {B = Fib f} (include f , q)) (flipSquare g))

opaque
  boundary : ∀ {X Y : Pointed₀} (f : X →∙ Y) → Boundary f
  boundary {X} {Y} = →∙J {A = X} {B = typ Y} (λ b f → Boundary f) base
    where
    base : (f : typ X → typ Y) → Boundary {X} {typ Y , f (pt X)} (f , refl)
    base f = snd (path i1) , λ g →
      (λ i j → pt X , ←∙∙lCancel-refl-refl g i j)
      ∙ rUnit (cong (fst (path i0)) (flipSquare g))
      ∙ (λ i → fst (Ω→ (path i)) (flipSquare g))
      where
      A B : Pointed₀
      B = typ Y , f (pt X)
      A = Fib {X} {B} (f , refl)
      path : I → Ω B →∙ A
      path i .fst g = pt X , lUnit g i
      path i .snd k = pt X , lUnit refl (i ∧ ~ k)
