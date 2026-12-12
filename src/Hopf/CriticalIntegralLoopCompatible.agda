{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralLoopCompatible where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso; isOfHLevel×)
open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙∙)
open import Cubical.Foundations.Path using (flipSquare; sym≡flipSquare)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_; _∘∙_; _×∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; EMFun-EM→ΩEM+1; isConnectedEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
open import Hopf.FiberComparison using (lower-connectivity)
open import Hopf.CriticalLoopBoundary using (Fib; close; close-action; reverse; boundary)
import Hopf.CriticalLoopBoundary as Boundary
open import Hopf.LoopingAction using (τ; τ-pointed)
import Hopf.CriticalLoopCompatibleGeneral as General
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalBaseIntegral as Integral
import Hopf.PrimaryFiber as S

Column : ℕ → Pointed₀
Column n = EM∙ ℤ/2 (n + 3) ×∙ EM∙ ℤ/2 (n + 4)

primary : ∀ n → EM∙ ℤAbGroup n →∙ Column n
primary n .fst x = fst (Loop.square∙ 3 n) x , fst (Loop.square∙ 4 n) x
primary n .snd i = snd (Loop.square∙ 3 n) i , snd (Loop.square∙ 4 n) i

to-fiber : ∀ n → typ (Loop.Space n) → typ (Fib (primary n))
to-fiber n (x , p , q) = x , λ i → p i , q i

from-fiber : ∀ n → typ (Fib (primary n)) → typ (Loop.Space n)
from-fiber n (x , p) = x , (λ i → fst (p i)) , (λ i → snd (p i))

from∙ : ∀ n → Fib (primary n) →∙ Loop.Space n
from∙ n = from-fiber n , refl

include∙ : ∀ n → Ω (Column n) →∙ Loop.Space n
include∙ n = from∙ n ∘∙ (Boundary.include (primary n) , fst (boundary (primary n)))

include : ∀ n → typ (Ω (Column n)) → typ (Loop.Space n)
include n = fst (include∙ n)

private
  pair∙ : ∀ {A B C : Pointed₀} → A →∙ B → A →∙ C → A →∙ (B ×∙ C)
  pair∙ f g .fst x = fst f x , fst g x
  pair∙ f g .snd i = snd f i , snd g i

  loop-pair : ∀ {A B C : Pointed₀} (f : A →∙ B) (g : A →∙ C) (p : typ (Ω A))
    → fst (Ω→ (pair∙ f g)) p ≡ (λ i → fst (Ω→ f) p i , fst (Ω→ g) p i)
  loop-pair f g p i j =
    cong-∙∙ fst (sym (snd (pair∙ f g))) (cong (fst (pair∙ f g)) p) (snd (pair∙ f g)) i j ,
    cong-∙∙ snd (sym (snd (pair∙ f g))) (cong (fst (pair∙ f g)) p) (snd (pair∙ f g)) i j

  field-loop = Iso-EM-ΩEM+1 {G = ℤ/2}
  integer-loop = Iso-EM-ΩEM+1 {G = ℤAbGroup}
  enc : ∀ n → S.K n → typ (Ω (EM∙ ℤ/2 (suc n)))
  enc n = Iso.fun (field-loop n)
  encℤ : ∀ n → Integral.Kℤ n → typ (Ω (EM∙ ℤAbGroup (suc n)))
  encℤ n = Iso.fun (integer-loop n)
  at-zero : ∀ n → enc n (0ₖ {G = ℤ/2} n) ≡ refl
  at-zero = EM→ΩEM+1-0ₖ {G = ℤ/2}
  at-zeroℤ : ∀ n → encℤ n (0ₖ {G = ℤAbGroup} n) ≡ refl
  at-zeroℤ = EM→ΩEM+1-0ₖ {G = ℤAbGroup}

E : ∀ n → Column n →∙ Ω (Column (suc n))
E n .fst (x , y) i = enc (n + 3) x i , enc (n + 4) y i
E n .snd k i = at-zero (n + 3) k i , at-zero (n + 4) k i

Compatible : ∀ n → Loop.LoopMap n → Type
Compatible n e = (g : typ (Ω (Column n))) → Loop.LoopMap.map e (include n g)
  ≡ fst (Ω→ (include∙ (suc n))) (fst (Ω→ (E n)) g)

module At (k : ℕ) where
  n = 2 + k
  private
    X = Column n
    Y = Column (suc n)
    a : EM∙ ℤAbGroup (suc n) →∙ Y
    a = primary (suc n)
    small : EM∙ ℤAbGroup n →∙ X
    small = primary n

    W : Type
    W = (x : Integral.Kℤ n) → fst (Ω→ a) (encℤ n x) ≡ fst (E n) (fst small x)

    witnesses : PT.∥ W ∥₁
    witnesses = PT.rec2 PT.squash₁
      (λ p q → PT.∣ (λ x → loop-pair (Loop.square∙ 3 (suc n)) (Loop.square∙ 4 (suc n)) (encℤ n x)
        ∙ (λ i j → p x i j , q x i j)) ∣₁)
      (Loop.At.square-loop-comparison k 3) (Loop.At.square-loop-comparison k 4)

    involution : (g : typ (Ω X)) → g ≡ sym g
    involution g i j = symConst-ℤ/2 (n + 3) _ (λ r → fst (g r)) i j ,
      symConst-ℤ/2 (n + 4) _ (λ r → snd (g r)) i j
    module G = General.At (EM∙ ℤAbGroup n) (EM∙ ℤAbGroup (suc n)) X Y
      small a (encℤ n , at-zeroℤ n) (E n) involution

    raw : W → typ (Fib small) → typ (Ω (Fib a))
    raw = G.build

    build-map : W → typ (Loop.Space n) → typ (Ω (Loop.Space (suc n)))
    build-map w z = cong (from-fiber (suc n)) (raw w (to-fiber n z))

    reduction-loop : (x : Integral.Kℤ n)
      → fst (Ω→ (Loop.reduction∙ (suc n))) (encℤ n x) ≡ enc n (Integral.reduction n x)
    reduction-loop x = sym (λ i → doubleCompPath-filler refl
        (cong (Integral.reduction (suc n)) (encℤ n x)) refl i)
      ∙ sym (EMFun-EM→ΩEM+1 {ϕ = ℤ→Fin 1 , isHomℤ→Fin 1} n x)

    build : W → Loop.LoopMap n
    build w .Loop.LoopMap.map = build-map w
    build w .Loop.LoopMap.base-loop z = refl
    build w .Loop.LoopMap.covers = cong (S.pull n (build-map w))
      (τ-pointed (Loop.Space (suc n)) n u)
      ∙ cong ST.∣_∣₂ (funExt λ z → cong (Iso.inv (field-loop n)) (reduction-loop (fst z))
        ∙ Iso.ret (field-loop n) (Integral.reduction n (fst z)))
      where
      u : Loop.Space (suc n) →∙ EM∙ ℤ/2 (suc n)
      u = (λ z → Integral.reduction (suc n) (fst z)) , refl

    Coherent : W → Type
    Coherent = G.Coherent

    connected : isConnected 4 (typ Y)
    connected = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso 4)
      (isOfHLevel× 0
        (lower-connectivity (suc-≤-suc (suc-≤-suc (≤-trans (1 , refl) (≤SumRight {n = 3} {k = n}))))
          (isConnectedEM {G' = ℤ/2} (suc (n + 3))))
        (lower-connectivity (suc-≤-suc (suc-≤-suc (≤-trans (2 , refl) (≤SumRight {n = 4} {k = n}))))
          (isConnectedEM {G' = ℤ/2} (suc (n + 4)))))

    coherent : ∀ w → PT.∥ Coherent w ∥₁
    coherent = G.coherent connected

    ι′ : Ω Y →∙ Fib a
    ι′ = G.ι′

    raw-commutes : ∀ w → Coherent w → (g : typ (Ω X))
      → raw w (Boundary.include small g) ≡ fst (Ω→ ι′) (fst (Ω→ (E n)) g)
    raw-commutes = G.commutes

    commutes : ∀ w → Coherent w → Compatible n (build w)
    commutes w c g = cong (cong (from-fiber (suc n))) (raw-commutes w c g)
      ∙ (λ i → doubleCompPath-filler refl
          (cong (from-fiber (suc n)) (fst (Ω→ ι′) γ)) refl i)
      ∙ sym (Ω→∘ (from∙ (suc n)) ι′ γ)
      where
      γ : typ (Ω (Ω Y))
      γ = fst (Ω→ (E n)) g

  opaque
    compatible-map : PT.∥ Σ (Loop.LoopMap n) (Compatible n) ∥₁
    compatible-map = PT.rec PT.squash₁
      (λ w → PT.map (λ c → build w , commutes w c) (coherent w)) witnesses
