{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSmashGeneratorComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; cong-∙)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.HITs.Pushout.Base using (inr; inl; push)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRawFiberSquares as Raw
import Hopf.StableRecognitionSmashFiberNaturality as Composition
import Hopf.StableRecognitionSmashFiberGeneratorNaturality as Generator
import Hopf.StableRecognitionPathFunctorComposition as Paths
import Hopf.StableRecognitionPathFunctorCoherence as Coherence

-- This module reduces the actual full fiber paths to the displayed
-- pure functor-coherence equation.  The reduction retains both the
-- composite smash homotopy and the lower pointed correction.
module At (A₀ B : Pointed₀) (A X Y : Type)
  (h : typ A₀ → A) (f : A → X) (g : typ B → Y) where
  private
    module P = Composition.FirstComposition A₀ B A X Y h f g
    module H = Generator.At A₀ B A Y h g
    module F = Generator.At P.A∙ B X Y f g
    module C = Generator.At A₀ B X Y (λ a → f (h a)) g

  module AtValue (a : typ A₀) (b : typ B) (q : g b ≡ g (pt B)) where
    private
      α = fst P.H.α
      β = fst P.F.α
      γ = fst P.C.α

      p : Path (typ P.H.V) (inr (a , g b)) (inr (a , g (pt B)))
      p = cong (λ y → inr (a , y)) q

      t : Path (typ P.H.V) (inr (a , g (pt B))) (pt P.H.V)
      t = sym (push (inl a))

      Tail : Type
      Tail = Path (typ P.C.T) (inr (f (h a) , g b)) (pt P.C.T)

      pack : Tail → typ (fiber∙ P.C.β)
      pack s = inr (f (h a) , b) , s

      middle : I → typ P.H.V → typ P.C.T
      middle i z = P.composite-right z i

      middle-path : Paths.action γ (p ∙ t)
        ≡ Paths.action (λ z → β (α z)) (p ∙ t)
      middle-path i = Paths.action (middle i) (p ∙ t)

      unit-path : Paths.action (λ z → β (α z)) (p ∙ t)
        ≡ (refl ∙ refl) ∙ (cong (λ z → β (α z)) (p ∙ t) ∙ (refl ∙ refl))
      unit-path i = rUnit refl i ∙
        (cong (λ z → β (α z)) (p ∙ t) ∙ rUnit refl i)

      diagonal : Paths.action γ (p ∙ t)
        ≡ (refl ∙ refl) ∙ (cong (λ z → β (α z)) (p ∙ t) ∙ (refl ∙ refl))
      diagonal i = rUnit refl i ∙ (cong (middle i) (p ∙ t) ∙ rUnit refl i)

      diagonal-split : diagonal ≡ middle-path ∙ unit-path
      diagonal-split = cong fst
        (compPath-unique refl middle-path unit-path
          (diagonal , λ j i → rUnit refl (i ∧ j)
            ∙ (cong (middle i) (p ∙ t) ∙ rUnit refl (i ∧ j)))
          (middle-path ∙ unit-path , compPath-filler middle-path unit-path))

      tail-path : (refl ∙ refl) ∙
          (cong (λ z → β (α z)) (p ∙ t) ∙ (refl ∙ refl))
        ≡ Paths.action β (Paths.action α (p ∙ t))
      tail-path i = snd (Raw.composition (Raw.of-square P.H.square)
        (Raw.of-square P.F.square) (H.source a b q) i)

      pure-composition : Paths.composition α β (p ∙ t) ≡ unit-path ∙ tail-path
      pure-composition = refl

      move-normal : middle-path ∙ Paths.normal (λ z → β (α z)) p t
        ≡ Paths.normal γ p t
      move-normal = Square→compPath (λ i → Paths.normal (middle i) p t)
        ∙ sym (rUnit (Paths.normal γ p t))

    row-normalized : P.row-composition (H.source a b q)
      ≡ cong pack (middle-path ∙ Paths.composition α β (p ∙ t))
    row-normalized = sym (cong-∙ pack diagonal tail-path)
      ∙ cong (cong pack)
          (cong (_∙ tail-path) diagonal-split
          ∙ sym (assoc middle-path unit-path tail-path)
          ∙ cong (middle-path ∙_) (sym pure-composition))

    normalized-left : P.row-composition (H.source a b q)
        ∙ (cong (fst (Square.On.row-map P.F.square)) (H.value a b q)
          ∙ F.value (h a) b q)
      ≡ cong pack (middle-path ∙ Paths.left α β p t)
    normalized-left =
        cong (_∙ (cong (fst (Square.On.row-map P.F.square)) (H.value a b q)
          ∙ F.value (h a) b q)) row-normalized
      ∙ cong (cong pack (middle-path ∙ Paths.composition α β (p ∙ t)) ∙_)
          (sym (cong-∙ pack (cong (Paths.action β) (Paths.normal α p t))
            (Paths.normal β (cong α p) (cong α t))))
      ∙ sym (cong-∙ pack (middle-path ∙ Paths.composition α β (p ∙ t))
          (cong (Paths.action β) (Paths.normal α p t)
            ∙ Paths.normal β (cong α p) (cong α t)))
      ∙ cong (cong pack)
          (sym (assoc middle-path (Paths.composition α β (p ∙ t))
            (cong (Paths.action β) (Paths.normal α p t)
              ∙ Paths.normal β (cong α p) (cong α t))))

    from-coherence : Paths.left α β p t ≡ Paths.normal (λ z → β (α z)) p t
      → P.row-composition (H.source a b q)
        ∙ (cong (fst (Square.On.row-map P.F.square)) (H.value a b q)
          ∙ F.value (h a) b q)
        ≡ C.value a b q
    from-coherence pure = normalized-left
      ∙ cong (cong pack) (cong (middle-path ∙_) pure ∙ move-normal)

  -- The original full fiber formula, now with its pure high face
  -- supplied by the proved functor-coherence theorem.
  value : (a : typ A₀) (b : typ B) (q : g b ≡ g (pt B))
    → P.row-composition (H.source a b q)
      ∙ (cong (fst (Square.On.row-map P.F.square)) (H.value a b q)
        ∙ F.value (h a) b q)
      ≡ C.value a b q
  value a b q = AtValue.from-coherence a b q (Coherence.coherent _ _ _ _)
