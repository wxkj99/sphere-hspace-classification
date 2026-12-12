{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPointedMappingLoopSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; ∙∙lCancel; ∙∙lCancel-fill)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedMappingLoops as Mapping

transpose : (Z : Pointed₀) → Ω (Ω Z) →∙ Ω (Ω Z)
fst (transpose Z) p i j = p j i
snd (transpose Z) = refl

-- The chosen point path is explicit.  Its underlying function is the
-- same unit cancellation as Ω→, uniformly in the input loop.
loop-map : (Y Z : Pointed₀) → (Y →∙ Z ∙) →∙ (Ω Y →∙ Ω Z ∙)
fst (loop-map Y Z) g = Ω→ g
fst (snd (loop-map Y Z) i) q = ∙∙lCancel (refl {x = pt Z}) i
snd (snd (loop-map Y Z) i) j = ∙∙lCancel (refl {x = pt Z}) (i ∨ j)

module At (Y Z : Pointed₀) where
  private
    c : typ (Ω Z) ≡ typ (Ω Z)
    c = refl

  -- Both normalizations fill the same rectangle.  The outer correction
  -- at the constant map is kept as a face of the cube, not erased.
  interchange : (p : typ (Ω (Y →∙ Z ∙))) (q : typ (Ω Y))
    → (λ j i → (sym (∙∙lCancel (refl {x = pt Z}))
        ∙∙ (λ i → fst (Ω→ (p i)) q)
        ∙∙ ∙∙lCancel (refl {x = pt Z})) i j)
      ≡ fst (Ω→ (fst (Mapping.At.step Y Z) p)) q
  interchange p q = sym (cong fst
    (compPath-unique (sym β) center β
      (_ , doubleCompPath-filler (sym β) center β)
      (_ , filler)))
    where
    β : fst (fst (Mapping.At.step Y Z) p) (pt Y) ≡ refl
    β t i = snd (p i) t

    center : fst (fst (Mapping.At.step Y Z) p) (pt Y)
      ≡ fst (fst (Mapping.At.step Y Z) p) (pt Y)
    center j i = fst (p i) (q j)

    filler : PathP (λ t → β t ≡ β t) center
      (λ j i → (sym (∙∙lCancel (refl {x = pt Z}))
        ∙∙ (λ i → fst (Ω→ (p i)) q)
        ∙∙ ∙∙lCancel (refl {x = pt Z})) i j)
    filler t j i = hcomp
      (λ u → λ
        { (i = i0) → ∙∙lCancel-fill (refl {x = pt Z}) u j t
        ; (i = i1) → ∙∙lCancel-fill (refl {x = pt Z}) u j t
        ; (j = i0) → snd (p i) t
        ; (j = i1) → snd (p i) t
        ; (t = i0) → fst (p i) (q j)
        })
      (doubleCompPath-filler (sym (snd (p i)))
        (λ j → fst (p i) (q j)) (snd (p i)) t j)

  opaque
    step : post∘∙ (Ω Y) (transpose Z)
        ∘∙ (Mapping.At.step (Ω Y) (Ω Z) ∘∙ Ω→ (loop-map Y Z))
      ≡ loop-map Y (Ω Z) ∘∙ Mapping.At.step Y Z
    step = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
      (funExt λ p → →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ q → cong (fst (transpose Z))
          (cong-∙∙ (λ h → fst h q)
            (sym (snd (loop-map Y Z)))
            (cong (fst (loop-map Y Z)) p) (snd (loop-map Y Z)))
          ∙ interchange p q))
