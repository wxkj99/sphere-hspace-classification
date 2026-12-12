{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionRelativePairingTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedFiberRows as Rows
import Hopf.StableRecognitionFiberPasting as Pasting

module Faces {U V W T C₁ C₀ : Pointed₀}
  (av : U →∙ V) (bh : U →∙ W) (α : V →∙ T) (β : W →∙ T)
  (μ₁₀ : V →∙ C₁) (μ₀₁ : W →∙ C₁) (μ₀₀ : T →∙ C₀)
  (s : C₁ →∙ C₀) (δ : α ∘∙ av ≡ β ∘∙ bh)
  (e₁₀ : s ∘∙ μ₁₀ ≡ μ₀₀ ∘∙ α)
  (e₀₁ : s ∘∙ μ₀₁ ≡ μ₀₀ ∘∙ β) where

  bottom : s ∘∙ (μ₁₀ ∘∙ av) ≡ s ∘∙ (μ₀₁ ∘∙ bh)
  bottom = sym (∘∙-assoc s μ₁₀ av)
    ∙ cong (λ f → f ∘∙ av) e₁₀
    ∙ ∘∙-assoc μ₀₀ α av
    ∙ cong (λ f → μ₀₀ ∘∙ f) δ
    ∙ sym (∘∙-assoc μ₀₀ β bh)
    ∙ cong (λ f → f ∘∙ bh) (sym e₀₁)
    ∙ ∘∙-assoc s μ₀₁ bh

  source : Square.PointedSquare U V W T
  Square.PointedSquare.top source = av
  Square.PointedSquare.bottom source = β
  Square.PointedSquare.left source = bh
  Square.PointedSquare.right source = α
  Square.PointedSquare.commutes source = sym δ

  module Completed (H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh)
    (cube : cong (λ f → s ∘∙ f) H ≡ bottom)
    (target-homogeneous : isHomogeneous (fiber∙ s)) where

    module Source = Square.On source
    module Target = Square.Target s

    point-cube : (z : typ U)
      → cong (fst s) (λ t → fst (H t) z)
        ≡ (λ t → fst (e₁₀ t) (fst av z))
          ∙ cong (fst μ₀₀) (λ t → fst (δ t) z)
          ∙ sym (λ t → fst (e₀₁ t) (fst bh z))
    point-cube z = cong (cong (λ f → fst f z)) cube
      ∙ Pasting.cong-seven (λ f → fst f z)
          (sym (∘∙-assoc s μ₁₀ av))
          (cong (λ f → f ∘∙ av) e₁₀)
          (∘∙-assoc μ₀₀ α av)
          (cong (λ f → μ₀₀ ∘∙ f) δ)
          (sym (∘∙-assoc μ₀₀ β bh))
          (cong (λ f → f ∘∙ bh) (sym e₀₁))
          (∘∙-assoc s μ₀₁ bh)
      ∙ Pasting.units-seven _ _ _

    module Paste = Pasting.Pairing av bh α β μ₁₀ μ₀₁ μ₀₀ s
      δ e₁₀ e₀₁ H point-cube

    upper : fiber∙ av →∙ fiber∙ (idfun∙ C₁)
    fst upper (z , p) = fst μ₁₀ (fst av z) , Pasting.action μ₁₀ p
    snd upper = isContr→isProp Target.identity-fiber-contractible _ _

    lower-square : Square.PointedSquare W T C₁ C₀
    Square.PointedSquare.top lower-square = β
    Square.PointedSquare.bottom lower-square = s
    Square.PointedSquare.left lower-square = μ₀₁
    Square.PointedSquare.right lower-square = μ₀₀
    Square.PointedSquare.commutes lower-square = e₀₁

    lower-map : fiber∙ β →∙ fiber∙ s
    lower-map = Square.On.row-map lower-square

    row-value : (z : typ U) (p : fst av z ≡ pt V)
      → fst Target.T.row-map (fst upper (z , p))
        ≡ fst lower-map (fst Source.row-map (z , p))
    row-value z p = ΣPathP (refl , sym (lUnit _)) ∙ Paste.paste z p

    row-square : Target.T.row-map ∘∙ upper ≡ lower-map ∘∙ Source.row-map
    row-square = →∙Homogeneous≡ target-homogeneous
      (funExt λ { (z , p) → row-value z p })

    module Total = Rows.RowMap source Target.square upper lower-map row-square

    relative-target : Source.total-fiber →∙ Ω (fiber∙ s)
    relative-target = ≃∙map Target.total-fiber-equivalence ∘∙ Total.map
