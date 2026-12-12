{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashOneFiberTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberSource as Source
import Hopf.StableRecognitionSmashFiberSecond as Second
import Hopf.StableRecognitionSmashNullSquareSplit as Split

inverse-natural : {D : Type} (P Q : D → Pointed₀)
  (h : (d : D) → P d →∙ Q d) {d e : D} (p : d ≡ e)
  → h d ∘∙ Split.inverse-map (cong P p)
    ≡ Split.inverse-map (cong Q p) ∘∙ h e
inverse-natural P Q h {d} = J
  (λ e p → h d ∘∙ Split.inverse-map (cong P p)
    ≡ Split.inverse-map (cong Q p) ∘∙ h e)
  (cong (h d ∘∙_) (Split.inverse-refl (P d))
   ∙ ∘∙-idˡ (h d)
   ∙ sym (∘∙-idʳ (h d))
   ∙ cong (_∘∙ h d) (sym (Split.inverse-refl (Q d))))

private
  injective : {X Y : Type} (e : X ≃ Y) {x y : X}
    → fst e x ≡ fst e y → x ≡ y
  injective e {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

-- A one-fiber construction by the actual second-variable null path.
-- The comparison to Strength.Right is proved separately; this module
-- first supplies its full ordinary naturality in the other variable.
module At (A B : Pointed₀) (Y : Type) (g : typ B → Y) where
  module G = Source.StrictFiber B Y g
  module U = Source.UnitSquare A G.F
  module E = Second.Codomain A G.F Unit* Unit* Y
    (λ _ → tt*) (λ _ → tt*) (λ _ → g (pt B))
  module R = Second.Domain A G.F (typ B) Unit* Y
    (λ _ → tt*) fst g

  family : (typ G.F → Y) → Pointed₀
  family k = fiber∙ (Source.StrictSquare.av A G.F Unit* Y (λ _ → tt*) k)

  null : Path (typ G.F → Y) (λ y → g (fst y)) (λ _ → g (pt B))
  null i y = snd y i

  unit-equivalence : fiber∙ U.S.av ≃∙ (A ⋀∙ G.F)
  unit-equivalence = U.C.top-projection-equivalence , refl

  unit-back : A ⋀∙ G.F →∙ fiber∙ U.S.av
  unit-back = ≃∙map (invEquiv∙ unit-equivalence)

  constant : A ⋀∙ G.F →∙ family (λ _ → g (pt B))
  constant = Square.On.row-map E.top-square ∘∙ unit-back

  before : A ⋀∙ G.F →∙ family (λ y → g (fst y))
  before = Split.inverse-map (cong family null) ∘∙ constant

  Target : Pointed₀
  Target = fiber∙ R.T.av

  map : A ⋀∙ G.F →∙ Target
  map = Square.On.row-map R.top-square ∘∙ before

module Natural (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  X∙ : Pointed₀
  X∙ = X , f (pt A)
  module L = At A B Y g
  module R = At X∙ B Y g
  module S = Source.StrictSquare A B X Y f g
  module E = Second.Codomain A L.G.F X Unit* Y
    f (λ _ → tt*) (λ _ → g (pt B))
  module D = Second.Domain A L.G.F (typ B) X Y f fst g
  module Unit = Source.StrictSquare A L.G.F X Unit* f (λ _ → tt*)

  input : A ⋀∙ L.G.F →∙ X∙ ⋀∙ L.G.F
  input = f ⋀∙→refl idfun (typ L.G.F)

  row : L.Target →∙ R.Target
  row = Square.On.row-map S.square

  private
    family-map : (k : typ L.G.F → Y) → L.family k →∙ R.family k
    family-map k = Square.On.row-map (Source.StrictSquare.square A L.G.F X Y f k)

    unit-natural : (z : typ (A ⋀∙ L.G.F))
      → fst (Square.On.row-map Unit.square) (fst L.unit-back z)
        ≡ fst R.unit-back (fst input z)
    unit-natural z = injective R.U.C.top-projection-equivalence
      (cong (fst input) (secEq L.U.C.top-projection-equivalence z)
       ∙ sym (secEq R.U.C.top-projection-equivalence (fst input z)))

    null-natural : (z : typ (L.family (λ _ → g (pt B))))
      → fst (family-map (λ y → g (fst y)))
          (fst (Split.inverse-map (cong L.family L.null)) z)
        ≡ fst (Split.inverse-map (cong R.family R.null))
          (fst (family-map (λ _ → g (pt B))) z)
    null-natural z = cong (λ h → fst h z)
      (inverse-natural L.family R.family family-map L.null)

  private
    codomain-top-path : (z : typ E.S.U)
      → E.top-composition z ≡ L.E.top-composition z
    codomain-top-path (inl _) = refl
    codomain-top-path (inr _) = refl
    codomain-top-path (push (inl _) _) = refl
    codomain-top-path (push (inr _) _) = refl
    codomain-top-path (push (push _ _) _) = refl

    codomain-top-square : E.top-square ≡ L.E.top-square
    Square.PointedSquare.top (codomain-top-square _) = E.S.av
    Square.PointedSquare.bottom (codomain-top-square _) = E.T.av
    Square.PointedSquare.left (codomain-top-square _) = idfun∙ E.S.U
    Square.PointedSquare.right (codomain-top-square _) = E.K.av
    fst (Square.PointedSquare.commutes (codomain-top-square r) i) z = codomain-top-path z r i
    snd (Square.PointedSquare.commutes (codomain-top-square r) i) = refl ∙ refl

    domain-top-path : (z : typ D.S.U)
      → D.top-composition z ≡ L.R.top-composition z
    domain-top-path (inl _) = refl
    domain-top-path (inr _) = refl
    domain-top-path (push (inl _) _) = refl
    domain-top-path (push (inr _) _) = refl
    domain-top-path (push (push _ _) _) = refl

    domain-top-square : D.top-square ≡ L.R.top-square
    Square.PointedSquare.top (domain-top-square _) = D.S.av
    Square.PointedSquare.bottom (domain-top-square _) = D.T.av
    Square.PointedSquare.left (domain-top-square _) = D.K.av
    Square.PointedSquare.right (domain-top-square _) = idfun∙ D.S.V
    fst (Square.PointedSquare.commutes (domain-top-square r) i) z = domain-top-path z r (~ i)
    snd (Square.PointedSquare.commutes (domain-top-square r) i) = refl ∙ refl

    codomain-path-agrees : (z : typ E.S.W)
      → E.bottom-composition z ≡ R.E.top-composition z
    codomain-path-agrees (inl _) = refl
    codomain-path-agrees (inr _) = refl
    codomain-path-agrees (push (inl _) _) = refl
    codomain-path-agrees (push (inr _) _) = refl
    codomain-path-agrees (push (push _ _) _) = refl

    codomain-square : E.bottom-square ≡ R.E.top-square
    Square.PointedSquare.top (codomain-square _) = E.S.β
    Square.PointedSquare.bottom (codomain-square _) = E.T.β
    Square.PointedSquare.left (codomain-square _) = idfun∙ E.S.W
    Square.PointedSquare.right (codomain-square _) = E.K.β
    fst (Square.PointedSquare.commutes (codomain-square r) i) z = codomain-path-agrees z r i
    snd (Square.PointedSquare.commutes (codomain-square r) i) = refl ∙ refl

    domain-path-agrees : (z : typ D.S.W)
      → D.bottom-composition z ≡ R.R.top-composition z
    domain-path-agrees (inl _) = refl
    domain-path-agrees (inr _) = refl
    domain-path-agrees (push (inl _) _) = refl
    domain-path-agrees (push (inr _) _) = refl
    domain-path-agrees (push (push _ _) _) = refl

    domain-square : D.bottom-square ≡ R.R.top-square
    Square.PointedSquare.top (domain-square _) = D.S.β
    Square.PointedSquare.bottom (domain-square _) = D.T.β
    Square.PointedSquare.left (domain-square _) = D.K.β
    Square.PointedSquare.right (domain-square _) = idfun∙ D.S.T
    fst (Square.PointedSquare.commutes (domain-square r) i) z = domain-path-agrees z r (~ i)
    snd (Square.PointedSquare.commutes (domain-square r) i) = refl ∙ refl

    codomain-natural : (z : typ (fiber∙ E.S.av))
      → fst (Square.On.row-map E.T.square) (fst (Square.On.row-map L.E.top-square) z)
        ≡ fst (Square.On.row-map R.E.top-square) (fst (Square.On.row-map E.S.square) z)
    codomain-natural z = cong (fst (Square.On.row-map E.T.square))
        (sym (λ i → fst (Square.On.row-map (codomain-top-square i)) z))
      ∙ E.row-homotopy z
      ∙ (λ i → fst (Square.On.row-map (codomain-square i)) (fst (Square.On.row-map E.S.square) z))

    domain-natural : (z : typ (fiber∙ D.S.av))
      → fst (Square.On.row-map D.T.square) (fst (Square.On.row-map L.R.top-square) z)
        ≡ fst (Square.On.row-map R.R.top-square) (fst (Square.On.row-map D.S.square) z)
    domain-natural z = cong (fst (Square.On.row-map D.T.square))
        (sym (λ i → fst (Square.On.row-map (domain-top-square i)) z))
      ∙ D.row-homotopy z
      ∙ (λ i → fst (Square.On.row-map (domain-square i)) (fst (Square.On.row-map D.S.square) z))

  natural : (z : typ (A ⋀∙ L.G.F))
    → fst row (fst L.map z) ≡ fst R.map (fst input z)
  natural z = domain-natural (fst L.before z)
    ∙ cong (fst (Square.On.row-map R.R.top-square)) (null-natural (fst L.constant z))
    ∙ cong (λ w → fst (Square.On.row-map R.R.top-square)
        (fst (Split.inverse-map (cong R.family R.null)) w))
      (codomain-natural (fst L.unit-back z))
    ∙ cong (λ w → fst (Square.On.row-map R.R.top-square)
        (fst (Split.inverse-map (cong R.family R.null))
          (fst (Square.On.row-map R.E.top-square) w))) (unit-natural z)
