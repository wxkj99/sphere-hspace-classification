{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralRestrictionLinear where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Hopf.AdemPresentation using (Sq)
open import Hopf.LoopingAction using (τ; τ-pull; τ-pointed)
import Hopf.CriticalHeightCoefficientTotal as Total
import Hopf.CriticalHeightRestrictionLinear as Linear
import Hopf.CriticalIntegralAdjunction as Adjunction
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.PrimaryFiber as S

map : ∀ {X Y : Type} → (X → Y) → Total.On.Total Y → Total.On.Total X
map f = Linear.Pull.map f

lower : (X : Pointed₀) → Total.On.Total (typ X) → Total.On.Total (typ (Ω X))
lower = Linear.Transgression.lower

opaque
  compose : ∀ {X Y Z : Type} (f : Y → Z) (g : X → Y) v
    → map g (map f v) ≡ map (λ x → f (g x)) v
  compose {X} {Y} {Z} f g = DS.DS-Ind-Prop.f ℕ (λ n → S.H n Z) (Total.On.str Z)
    (λ v → map g (map f v) ≡ map (λ x → f (g x)) v) (λ _ → DS.trunc _ _)
    refl (λ n a → cong (Total.On.embed X) (Adjunction.pull-comp n g f a))
    (λ p q → cong₂ (Total.On._⊞_ X) p q)

  homotopy : ∀ {X Y : Type} {f g : X → Y} → ((x : X) → f x ≡ g x)
    → ∀ v → map f v ≡ map g v
  homotopy h v = cong (λ f → map f v) (funExt h)

  natural : ∀ {X Y : Pointed₀} (f : X →∙ Y) v
    → map (fst (Ω→ f)) (lower Y v) ≡ lower X (map (fst f) v)
  natural {X} {Y} f = DS.DS-Ind-Prop.f ℕ (λ n → S.H n (typ Y)) (Total.On.str (typ Y))
    (λ v → map (fst (Ω→ f)) (lower Y v) ≡ lower X (map (fst f) v))
    (λ _ → DS.trunc _ _) refl on (λ p q → cong₂ (Total.On._⊞_ (typ (Ω X))) p q)
    where
    on : ∀ n (a : S.H n (typ Y))
      → map (fst (Ω→ f)) (lower Y (Total.On.embed (typ Y) a))
        ≡ lower X (map (fst f) (Total.On.embed (typ Y) a))
    on zero a = refl
    on (suc n) a = cong (Total.On.embed (typ (Ω X))) (sym (τ-pull f n a))

  boundary : ∀ n (e : Loop.LoopMap n) → Maps.Compatible n e → ∀ v
    → map (Maps.include n) (map (Loop.LoopMap.map e) (lower (Loop.Space (suc n)) v))
      ≡ lower (Maps.Column n) (map (fst (Maps.E n)) (map (Maps.include (suc n)) v))
  boundary n e compatible v = compose (Loop.LoopMap.map e) (Maps.include n) _
    ∙ homotopy compatible _
    ∙ sym (compose (fst (Ω→ (Maps.include∙ (suc n)))) (fst (Ω→ (Maps.E n))) _)
    ∙ cong (map (fst (Ω→ (Maps.E n)))) (natural (Maps.include∙ (suc n)) v)
    ∙ natural (Maps.E n) (map (Maps.include (suc n)) v)

module Row (n : ℕ) where
  module H = Total.On (typ (Maps.Column n))
  three : S.H (n + 3) (typ (Maps.Column n))
  three = ST.∣ fst ∣₂
  four : S.H (n + 4) (typ (Maps.Column n))
  four = ST.∣ snd ∣₂
  value : H.Total
  value = H.apply (Sq 2) (H.embed three) H.⊞ H.apply (Sq 1) (H.embed four)

private
  loopK = Iso-EM-ΩEM+1 {G = ℤ/2}

opaque
  lower-three : ∀ n → map (fst (Maps.E n))
      (lower (Maps.Column (suc n)) (Row.H.embed (suc n) (Row.three (suc n))))
    ≡ Row.H.embed n (Row.three n)
  lower-three n = cong (Row.H.embed n)
    (cong (S.pull (n + 3) (fst (Maps.E n)))
      (τ-pointed (Maps.Column (suc n)) (n + 3) (fst , refl))
      ∙ cong ST.∣_∣₂ (funExt λ y → cong (Iso.inv (loopK (n + 3)))
        (sym (λ i → doubleCompPath-filler refl (Iso.fun (loopK (n + 3)) (fst y)) refl i))
        ∙ Iso.ret (loopK (n + 3)) (fst y)))

  lower-four : ∀ n → map (fst (Maps.E n))
      (lower (Maps.Column (suc n)) (Row.H.embed (suc n) (Row.four (suc n))))
    ≡ Row.H.embed n (Row.four n)
  lower-four n = cong (Row.H.embed n)
    (cong (S.pull (n + 4) (fst (Maps.E n)))
      (τ-pointed (Maps.Column (suc n)) (n + 4) (snd , refl))
      ∙ cong ST.∣_∣₂ (funExt λ y → cong (Iso.inv (loopK (n + 4)))
        (sym (λ i → doubleCompPath-filler refl (Iso.fun (loopK (n + 4)) (snd y)) refl i))
        ∙ Iso.ret (loopK (n + 4)) (snd y)))

  row-stable : ∀ n → map (fst (Maps.E n)) (lower (Maps.Column (suc n)) (Row.value (suc n)))
    ≡ Row.value n
  row-stable n = cong₂ (Row.H._⊞_ n)
    (cong (map (fst (Maps.E n)))
      (Linear.Transgression.lower-action (Maps.Column (suc n)) (suc (n + 3)) zero-<suc
        2 (Sq 2) (Row.three (suc n)))
      ∙ Linear.Pull.map-action (fst (Maps.E n)) (n + 3) 2 (Sq 2)
          (τ (Maps.Column (suc n)) (n + 3) (Row.three (suc n)))
      ∙ cong (Row.H.apply n (Sq 2)) (lower-three n))
    (cong (map (fst (Maps.E n)))
      (Linear.Transgression.lower-action (Maps.Column (suc n)) (suc (n + 4)) zero-<suc
        1 (Sq 1) (Row.four (suc n)))
      ∙ Linear.Pull.map-action (fst (Maps.E n)) (n + 4) 1 (Sq 1)
          (τ (Maps.Column (suc n)) (n + 4) (Row.four (suc n)))
      ∙ cong (Row.H.apply n (Sq 1)) (lower-four n))

opaque
  step : ∀ n (e : Loop.LoopMap n) → Maps.Compatible n e → ∀ v
    → map (Maps.include (suc n)) v ≡ lower (Maps.Column (suc n)) (Row.value (suc n))
    → map (Maps.include n) (map (Loop.LoopMap.map e) (lower (Loop.Space (suc n)) v))
      ≡ lower (Maps.Column n) (Row.value n)
  step n e compatible v restriction = boundary n e compatible v
    ∙ cong (λ w → lower (Maps.Column n) (map (fst (Maps.E n)) w)) restriction
    ∙ cong (lower (Maps.Column n)) (row-stable n)
