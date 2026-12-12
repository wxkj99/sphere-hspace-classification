{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralLoop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_; _∘∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (Iso-EM-ΩEM+1; inducedFun-EM0ₖ; EMFun-EM→ΩEM+1; EM→ΩEM+1-0ₖ)
open import Hopf.LoopingAction using (τ; τ-pointed; τ-square)
open import Hopf.CriticalEvaluationFiber using (τ-ι)
import Hopf.RawCompatibility as Raw
import Hopf.AdemPresentation as A
import Hopf.PrimaryFiber as S
import Hopf.CriticalBaseIntegral as Integral

reduction∙ : (n : ℕ) → EM∙ ℤAbGroup n →∙ EM∙ ℤ/2 n
reduction∙ n = Integral.reduction n , inducedFun-EM0ₖ {ϕ = ℤ→Fin 1 , isHomℤ→Fin 1} n

square∙ : (r n : ℕ) → EM∙ ℤAbGroup n →∙ EM∙ ℤ/2 (n + r)
square∙ r n = S.s r n ∘∙ reduction∙ n

Space : ℕ → Pointed₀
Space n = Integral.IntegralFiber n , 0ₖ {G = ℤAbGroup} n , snd (square∙ 3 n) , snd (square∙ 4 n)

bottom : (n : ℕ) → S.H n (typ (Space n))
bottom n = ST.∣ (λ z → Integral.reduction n (fst z)) ∣₂

private
  integer-loop = Iso-EM-ΩEM+1 {G = ℤAbGroup}
  field-loop = Iso-EM-ΩEM+1 {G = ℤ/2}
  encodeℤ : (n : ℕ) → Integral.Kℤ n → typ (Ω (EM∙ ℤAbGroup (suc n)))
  encodeℤ n = Iso.fun (integer-loop n)
  encode₂ : (n : ℕ) → S.K n → typ (Ω (EM∙ ℤ/2 (suc n)))
  encode₂ n = Iso.fun (field-loop n)

  SquarePath : ∀ m r → Type
  SquarePath m r = (x : S.K m) → fst (Ω→ (S.s r (suc m))) (encode₂ m x)
    ≡ encode₂ (m + r) (fst (S.s r m) x)

  square-comparison : ∀ m r → PT.∥ SquarePath m r ∥₁
  square-comparison m r = PT.map
    (λ h x → sym (Iso.sec (field-loop d) (fst (Ω→ big) (encode₂ m x)))
      ∙ cong (encode₂ d) (funExt⁻ h x))
    (Iso.fun ST.PathIdTrunc₀Iso
      (cong (S.pull d (encode₂ m))
        (sym (τ-pointed Y d big) ∙ τ-square Y m r (S.ι (suc m))
          ∙ cong (Raw.eval m (A.sq r)) (τ-ι m))
        ∙ cong ST.∣_∣₂ (funExt λ x → cong (fst (S.s r m)) (Iso.ret (field-loop m) x))))
    where
    d = m + r
    big = S.s r (suc m)
    Y = EM∙ ℤ/2 (suc m)

record LoopMap (n : ℕ) : Type where
  field
    map : typ (Space n) → typ (Ω (Space (suc n)))
    base-loop : (z : typ (Space n)) → cong fst (map z) ≡ encodeℤ n (fst z)
    covers : S.pull n map (τ (Space (suc n)) n (bottom (suc n))) ≡ bottom n

module At (k : ℕ) where
  n = 2 + k

  private
    reduction-loop : (x : Integral.Kℤ n)
      → fst (Ω→ (reduction∙ (suc n))) (encodeℤ n x) ≡ encode₂ n (Integral.reduction n x)
    reduction-loop x = sym (λ i → doubleCompPath-filler refl
        (cong (Integral.reduction (suc n)) (encodeℤ n x)) refl i)
      ∙ sym (EMFun-EM→ΩEM+1 {ϕ = ℤ→Fin 1 , isHomℤ→Fin 1} n x)

    Compatible : ℕ → Type
    Compatible r = (x : Integral.Kℤ n)
      → fst (Ω→ (square∙ r (suc n))) (encodeℤ n x)
        ≡ encode₂ (n + r) (fst (square∙ r n) x)

    compatible : ∀ r → PT.∥ Compatible r ∥₁
    compatible r = PT.map (λ p x → Ω→∘ (S.s r (suc n)) (reduction∙ (suc n)) (encodeℤ n x)
        ∙ cong (fst (Ω→ (S.s r (suc n)))) (reduction-loop x) ∙ p (Integral.reduction n x))
      (square-comparison n r)

    single-loop : ∀ r → Compatible r → (z : typ (Space n))
      → (p : fst (square∙ r n) (fst z) ≡ 0ₖ (n + r))
      → typ (Ω ((Σ[ x ∈ Integral.Kℤ (suc n) ] (fst (square∙ r (suc n)) x ≡ 0ₖ (suc (n + r)))) ,
        0ₖ {G = ℤAbGroup} (suc n) , snd (square∙ r (suc n))))
    single-loop r c z p = Iso.inv (ΩFibreIso (square∙ r (suc n)))
      (encodeℤ n (fst z) , c (fst z) ∙ cong (encode₂ (n + r)) p ∙ EM→ΩEM+1-0ₖ {G = ℤ/2} (n + r))

    build-map : Compatible 3 → Compatible 4 → typ (Space n) → typ (Ω (Space (suc n)))
    build-map c₃ c₄ z i .fst = encodeℤ n (fst z) i
    build-map c₃ c₄ z i .snd .fst = single-loop 3 c₃ z (snd z .fst) i .snd
    build-map c₃ c₄ z i .snd .snd = single-loop 4 c₄ z (snd z .snd) i .snd

    build : Compatible 3 → Compatible 4 → LoopMap n
    build c₃ c₄ .LoopMap.map = build-map c₃ c₄
    build c₃ c₄ .LoopMap.base-loop z = refl
    build c₃ c₄ .LoopMap.covers = cong (S.pull n f) (τ-pointed (Space (suc n)) n u)
      ∙ cong ST.∣_∣₂ (funExt λ z → cong (Iso.inv (field-loop n)) (reduction-loop (fst z))
        ∙ Iso.ret (field-loop n) (Integral.reduction n (fst z)))
      where
      f : typ (Space n) → typ (Ω (Space (suc n)))
      f = build-map c₃ c₄
      u : Space (suc n) →∙ EM∙ ℤ/2 (suc n)
      u = (λ z → Integral.reduction (suc n) (fst z)) , refl

  opaque
    square-loop-comparison : (r : ℕ) → PT.∥ ((x : Integral.Kℤ n)
      → fst (Ω→ (square∙ r (suc n))) (Iso.fun (integer-loop n) x)
        ≡ Iso.fun (field-loop (n + r)) (fst (square∙ r n) x)) ∥₁
    square-loop-comparison = compatible

  opaque
    loop-map : PT.∥ LoopMap n ∥₁
    loop-map = PT.rec2 PT.squash₁ (λ a b → PT.∣ build a b ∣₁) (compatible 3) (compatible 4)

opaque
  loop-map : (n : ℕ) → 2 ≤ n → PT.∥ LoopMap n ∥₁
  loop-map n (k , p) = subst (λ n → PT.∥ LoopMap n ∥₁) (+-comm 2 k ∙ p) (At.loop-map k)
