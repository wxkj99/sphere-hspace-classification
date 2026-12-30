{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.Cover where

-- Codes for paths in K(ℤ/2,1) give the universal double cover.
open import Topology
open import Cubical.Foundations.Univalence using (ua→; ua-gluePath)
open import Cubical.Data.Sigma
open import Cubical.Data.Fin public using (fzero; fone)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod public using (ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.HITs.EilenbergMacLane1 using (elimProp; elimSet)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Codes; CodesSet; decode; encode-decode; rightEquiv)

private G = AbGroup→Group ℤ/2
Line = EM ℤ/2 1
B : Line
B = 0ₖ 1
Pts = Codes G

mark : ∀ X → Pts X → B ≡ X
mark = decode G

onLine : ∀ {ℓ} {P : Line → Type ℓ} → (∀ X → isProp (P X)) → P B → ∀ X → P X
onLine = elimProp G

onMark : ∀ {ℓ} {P : ∀ X → Pts X → Type ℓ} → P B fzero → ∀ X x → P X x
onMark {P = P} a X x = transport (λ i → P (mark X x i)
  (toPathP {A = λ j → Pts (mark X x j)} (encode-decode G X x) i)) a

opposite : ∀ X → Pts X → Pts X
opposite = elimSet G (λ X → isSetΠ λ _ → snd (CodesSet G X))
  (GroupStr._·_ (snd G) fone)
  (λ g → ua→ λ h → ua-gluePath (rightEquiv G g) (sym (GroupStr.·Assoc (snd G) fone h g)))

invol : ∀ X x → opposite X (opposite X x) ≡ x
invol = onMark refl

pairη : ∀ {A : Pts B → Type} (f : (i : Pts B) → A i)
  → ℤ/2-elim {A = A} (f fzero) (f fone) ≡ f
pairη f = funExt (ℤ/2-elim refl refl)

ΠPair×Iso : ∀ {A : Pts B → Type} → Iso ((i : _) → A i) (A fzero × A fone)
ΠPair×Iso = iso (λ f → f fzero , f fone) (λ (a , b) → ℤ/2-elim a b)
  (λ _ → refl) pairη

atPair : ∀ X x (A : Pts X → Type) → ((i : Pts X) → A i) ≃ (A x × A (opposite X x))
fst (atPair X x A) f = f x , f (opposite X x)
snd (atPair X x A) = equiv X x A
  where
  equiv : ∀ Y y (C : Pts Y → Type) →
    isEquiv (λ (f : (i : Pts Y) → C i) → f y , f (opposite Y y))
  equiv = onLine (λ _ → isPropΠ2 λ _ _ → isPropIsEquiv _)
    (ℤ/2-elim (λ C → isoToIsEquiv (ΠPair×Iso {A = C}))
      (λ C → isoToIsEquiv (iso (λ (f : (i : Pts B) → C i) → f fone , f fzero)
        (λ (a , b) → ℤ/2-elim b a) (λ _ → refl) pairη)))

-- To descend a map to a set it suffices to compare opposite inputs.
choose : {A : Type} → isSet A → (X : Line) (f : Pts X → A)
  → (∀ x → f x ≡ f (opposite X x)) → A
choose s X f h = PT.rec→Set s f
  (λ x → invEq (atPair X x (λ y → f x ≡ f y)) (refl , h x))
  (onLine {P = λ Y → PT.∥ Pts Y ∥₁} (λ _ → PT.squash₁) PT.∣ fzero ∣₁ X)
