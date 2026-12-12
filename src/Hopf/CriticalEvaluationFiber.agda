module Hopf.CriticalEvaluationFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Foundations.Equiv using (invEquiv; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.Fin using (Fin; FinData≃Fin)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Data.FinSet.FiniteChoice using (choice≃')
open import Cubical.HITs.Susp.Base using (Susp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; ΩEM+1-gen→EM-0ₖ; EM→ΩEM+1-0ₖ)
open import Hopf.Dimensions using (pow2)
open import Hopf.CriticalEvaluationCore using (K; H; p; u; ι; pull; s; F; f₀)
open import Hopf.CriticalEvaluationSuspension using (adj; adj-evaluation; up)
open import Hopf.LoopingAction using (τ; τ-pointed; τ-square)
import Hopf.RawCompatibility as RC
import Hopf.AdemPresentation as A

private
  loopK = Iso-EM-ΩEM+1 {G = ℤ/2}
  enc : ∀ n → K n → typ (Ω (EM∙ ℤ/2 (suc n)))
  enc n = Iso.fun (loopK n)
  dec : ∀ n → typ (Ω (EM∙ ℤ/2 (suc n))) → K n
  dec n = Iso.inv (loopK n)

  finite : ∀ j (D : ℕ → Type) → (∀ l → PT.∥ D l ∥₁) → PT.∥ ((l : ℕ) → l ≤ j → D l) ∥₁
  finite j D w = PT.map (λ t l b → t (l , <→<ᵗ (suc-≤-suc b)))
    (choice≃' (Fin (suc j)) (suc j , invEquiv (FinData≃Fin (suc j)) ∙ₑ FinData≃SumFin)
      (λ k → D (k .fst)) .fst (λ k → w (k .fst)))

τ-ι : ∀ m → τ (EM∙ ℤ/2 (suc m)) m (ι (suc m)) ≡ ST.∣ dec m ∣₂
τ-ι m = cong ST.∣_∣₂ (funExt λ γ → ΩEM+1-gen→EM-0ₖ m γ)

-- Homotopies need only be chosen for the finitely many square coordinates.
-- Compare decoded pointed loops first, then use the specified EM isomorphism.
private module Square (m r : ℕ) where
  big = s r (suc m)
  small = s r m
  d = m + r
  Y = EM∙ ℤ/2 (suc m)
  left : K m → typ (Ω (EM∙ ℤ/2 (suc d)))
  left x = fst (Ω→ big) (enc m x)
  SquarePath = (x : K m) → left x ≡ enc d (fst small x)

  compare : PT.∥ SquarePath ∥₁
  compare = PT.map (λ h x → sym (Iso.sec (loopK d) (left x)) ∙ cong (enc d) (funExt⁻ h x))
    (Iso.fun ST.PathIdTrunc₀Iso
      (cong (pull d (enc m)) (sym (τ-pointed Y d big) ∙ τ-square Y m r (ι (suc m))
          ∙ cong (RC.eval m (A.sq r)) (τ-ι m))
        ∙ cong ST.∣_∣₂ (funExt λ x → cong (fst small) (Iso.ret (loopK m) x))))

Space : ℕ → ℕ → Pointed₀
Space j m = F j m , f₀ j m

record LoopMap (j m : ℕ) : Type where
  field
    map : F j m → typ (Ω (Space j (suc m)))
    base-loop : (a : F j m) → cong fst (map a) ≡ enc m (a .fst)

opaque
  loop-map : ∀ j m → PT.∥ LoopMap j m ∥₁
  loop-map j m = PT.map build (finite j (λ l → Square.SquarePath m (pow2 l)) (λ l → Square.compare m (pow2 l)))
    where
    build : ((l : ℕ) → l ≤ j → Square.SquarePath m (pow2 l)) → LoopMap j m
    build w .LoopMap.map (x , t) i .fst = enc m x i
    build w .LoopMap.map (x , t) i .snd k l b = Iso.inv (ΩFibreIso (s (pow2 l) (suc m)))
      (enc m x , w l b x ∙ cong (enc (m + pow2 l)) (λ i → t i l b) ∙ EM→ΩEM+1-0ₖ {G = ℤ/2} (m + pow2 l)) i .snd k
    build w .LoopMap.base-loop a = refl

  loop-covers : ∀ j m (e : LoopMap j m) → pull m (LoopMap.map e) (τ (Space j (suc m)) m (u j (suc m))) ≡ u j m
  loop-covers j m e = cong ST.∣_∣₂ (funExt λ a → ΩEM+1-gen→EM-0ₖ m _
    ∙ cong (dec m) (LoopMap.base-loop e a) ∙ Iso.ret (loopK m) (a .fst))
