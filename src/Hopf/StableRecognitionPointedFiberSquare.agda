{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionPointedFiberSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙; fiber∙-respects-∙∼)
open import Cubical.Foundations.Pointed.FunExt using (funExt∙⁻)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionWhiteheadLifting as Contractible

private
  slide : {X Y : Type} (f : X → Y) {x y : X} {z : Y}
    (p : x ≡ y) (q : f y ≡ z)
    → Path (fiber f z) (x , cong f p ∙ q) (y , q)
  slide f {x} {z = z} = J
    (λ y p → (q : f y ≡ z) → Path (fiber f z) (x , cong f p ∙ q) (y , q))
    (λ q → ΣPathP (refl , sym (lUnit q)))

post-fiber : {A B C : Pointed₀} (f : A →∙ B) (v : B →∙ C)
  → fiber∙ f →∙ fiber∙ (v ∘∙ f)
fst (post-fiber f v) (a , p) = a , cong (fst v) p ∙ snd v
snd (post-fiber f v) = refl

pre-fiber : {A C D : Pointed₀} (u : A →∙ C) (g : C →∙ D)
  → fiber∙ (g ∘∙ u) →∙ fiber∙ g
fst (pre-fiber u g) (a , p) = fst u a , p
snd (pre-fiber u g) = slide (fst g) (snd u) (snd g)

change-fiber : {A B : Pointed₀} {f g : A →∙ B}
  → f ≡ g → fiber∙ f →∙ fiber∙ g
change-fiber p = ≃∙map (fiber∙-respects-∙∼ (funExt∙⁻ p))

change-fiber-back : {A B : Pointed₀} {f g : A →∙ B}
  → f ≡ g → fiber∙ g →∙ fiber∙ f
change-fiber-back p = ≃∙map (invEquiv∙ (fiber∙-respects-∙∼ (funExt∙⁻ p)))

-- Every face is a pointed map and the square is a pointed path.  This
-- keeps the basepoint two-cell used by the iterated fiber.
record PointedSquare (A B C D : Pointed₀) : Type where
  field
    top : A →∙ B
    bottom : C →∙ D
    left : A →∙ C
    right : B →∙ D
    commutes : bottom ∘∙ left ≡ right ∘∙ top

module On {A B C D : Pointed₀} (S : PointedSquare A B C D) where
  open PointedSquare S

  row-map : fiber∙ top →∙ fiber∙ bottom
  row-map = pre-fiber left bottom
    ∘∙ (change-fiber-back commutes ∘∙ post-fiber top right)

  total-fiber : Pointed₀
  total-fiber = fiber∙ row-map

  homotopy : (a : typ A) → fst bottom (fst left a) ≡ fst right (fst top a)
  homotopy = fst (funExt∙⁻ commutes)

  row-value : (a : typ A) (p : fst top a ≡ pt B)
    → fst row-map (a , p)
      ≡ (fst left a , homotopy a ∙ (cong (fst right) p ∙ snd right))
  row-value a p = refl

  -- A flattened, but equivalent, cone retains the entire common face.
  -- Its chosen point below is the actual recursive-fiber basepoint.
  Cone : Type
  Cone = Σ[ a ∈ typ A ] Σ[ p ∈ (fst top a ≡ pt B) ]
    Σ[ q ∈ (fst left a ≡ pt C) ]
      PathP (λ t → fst bottom (q t) ≡ pt D)
        (homotopy a ∙ (cong (fst right) p ∙ snd right)) (snd bottom)

  flatten : Iso (typ total-fiber) Cone
  Iso.fun flatten ((a , p) , q) = a , p ,
    (λ t → fst (q t)) , (λ t → snd (q t))
  Iso.inv flatten (a , p , q , h) = (a , p) , λ t → q t , h t
  Iso.sec flatten _ = refl
  Iso.ret flatten _ = refl

  cone-point : Cone
  cone-point = Iso.fun flatten (pt total-fiber)

  cone-point-formula : cone-point ≡
    (pt A , snd top , (λ t → fst (snd row-map t)) , (λ t → snd (snd row-map t)))
  cone-point-formula = refl

  flatten∙ : total-fiber ≃∙ (Cone , cone-point)
  flatten∙ = isoToEquiv flatten , refl

pointed-path-equivalence : {A B : Pointed₀} → A ≡ B → A ≃∙ B
pointed-path-equivalence {A} = J (λ B _ → A ≃∙ B) (idEquiv (typ A) , refl)

module ContractibleSource (A B : Pointed₀) (f : A →∙ B)
  (contractible : isContr (typ A)) where

  constant : A →∙ B
  constant = (λ _ → pt B) , refl

  contracts : f ≡ constant
  contracts = isContr→isProp
    (Contractible.contractible-domain-maps A B contractible) f constant

  constant-fiber-iso : Iso (typ (fiber∙ constant)) (typ (Ω B))
  Iso.fun constant-fiber-iso = snd
  Iso.inv constant-fiber-iso p = pt A , p
  Iso.sec constant-fiber-iso p = refl
  Iso.ret constant-fiber-iso (a , p) i = isContr→isProp contractible (pt A) a i , p

  constant-fiber-equivalence : fiber∙ constant ≃∙ Ω B
  constant-fiber-equivalence = isoToEquiv constant-fiber-iso , refl

  equivalence : fiber∙ f ≃∙ Ω B
  equivalence = compEquiv∙ (pointed-path-equivalence (cong fiber∙ contracts))
    constant-fiber-equivalence

module Target {C₁ C₀ : Pointed₀} (s : C₁ →∙ C₀) where
  square : PointedSquare C₁ C₁ C₁ C₀
  PointedSquare.top square = idfun∙ C₁
  PointedSquare.bottom square = s
  PointedSquare.left square = idfun∙ C₁
  PointedSquare.right square = s
  PointedSquare.commutes square = refl

  module T = On square

  identity-fiber-contractible : isContr (typ (fiber∙ (idfun∙ C₁)))
  identity-fiber-contractible = equiv-proof (snd (idEquiv (typ C₁))) (pt C₁)

  module Collapse = ContractibleSource (fiber∙ (idfun∙ C₁)) (fiber∙ s)
    T.row-map identity-fiber-contractible

  -- The extra loop is essential: a product of two relative classes
  -- lands in Omega(fiber s), not in fiber s.
  total-fiber-equivalence : T.total-fiber ≃∙ Ω (fiber∙ s)
  total-fiber-equivalence = Collapse.equivalence
