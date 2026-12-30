{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Adem.Extension where

open import Topology
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH)
import LW.Division as P
open import LW.Division using (RP) renaming (u to uH)
open import LW.StableAlgebra
open import Hopf.ModTwo public using (zeroH; plus)
open import Hopf.ModTwo using (module Linear)
open import Hopf.Adem.Scalar using (probe; Residue) renaming (step to probe-balance)

Bits = Residue
Index = ℕ × ℕ
U V : Index → Index
U (p , e) = suc p , e
V (p , e) = p , suc e

-- The indices count powers of u and v. Both evaluation orders use u + v = 1.
module Tests (X : Type) (D : ℕ) where
  open Linear {X} D using (z; _⊞_; scale; scale+; shuffle)
  record Test (W : Type) : Type where
    field
      run : ∀ n → Index → H n W → H D X
      linear : ∀ n i a b → run n i (plus n a b) ≡ run n i a ⊞ run n i b
      balance : ∀ n i a → run n (U i) a ⊞ run n (V i) a ≡ run n i a

    null : ∀ n i → run n i (zeroH n) ≡ z
    null n i = cong (run n i) (sym (E.lUnitₕ n (zeroH n)))
      ∙ linear n i _ _ ∙ doubleH D (run n i (zeroH n))
  open Test

  module Base (f : Bits) where
    at : ∀ n → Index → H n X → H D X
    at n (p , e) a with discreteℕ n D
    ... | no _ = z
    ... | yes t = scale (probe f p e) (subst (λ n → H n X) t a)

    hit : ∀ p e a → at D (p , e) a ≡ scale (probe f p e) a
    hit p e a with discreteℕ D D
    ... | yes t = cong (scale (probe f p e)) (degree-loop (λ n → H n X) D t a)
    ... | no ne = Empty.rec (ne refl)

    miss : ∀ n → ¬ (n ≡ D) → ∀ i a → at n i a ≡ z
    miss n ne (p , e) a with discreteℕ n D
    ... | yes t = Empty.rec (ne t)
    ... | no _ = refl

    base : Test X
    run base = at
    linear base n (p , e) a b with discreteℕ n D
    ... | no _ = sym (E.lUnitₕ D z)
    ... | yes t with probe f p e
    ...   | false = sym (E.lUnitₕ D z)
    ...   | true = fromPathP (λ i → plus (t i) (subst-filler (λ j → H j X) t a i)
                                             (subst-filler (λ j → H j X) t b i))
    balance base n (p , e) a with discreteℕ n D
    ... | no _ = E.lUnitₕ D z
    ... | yes t = sym (scale+ (probe f (suc p) e) (probe f p (suc e)) (subst (λ n → H n X) t a))
      ∙ cong (λ q → scale q (subst (λ n → H n X) t a)) (probe-balance f p e)

  module Extend {W : Type} (A : Test W) (s : Index → Index)
                (su : ∀ i → s (U i) ≡ U (s i)) (sv : ∀ i → s (V i) ≡ V (s i)) where

    fold : ∀ n → Index → H n (RP × W) → H D X
    fold zero i a = run A 0 i (P.value 0 a)
    fold (suc n) i a = fold n (s i) (P.prefix n a) ⊞ run A (suc n) i (P.value (suc n) a)

    private
      point : W → RP × W
      point w = 0ₖ {G = ℤ/2} 1 , w

      add : ∀ n i a b → fold n i (plus n a b) ≡ fold n i a ⊞ fold n i b
      add zero i a b = cong (run A 0 i) (pull-add 0 point a b) ∙ linear A 0 i _ _
      add (suc n) i a b = cong₂ _⊞_
        (cong (fold n (s i)) (P.linear n a b) ∙ add n (s i) _ _)
        (cong (run A _ i) (pull-add _ point a b) ∙ linear A _ i _ _)
        ∙ shuffle _ _ _ _

      recurrence : ∀ n i a → fold n (U i) a ⊞ fold n (V i) a ≡ fold n i a
      recurrence zero i a = balance A 0 i (P.value 0 a)
      recurrence (suc n) i a = shuffle _ _ _ _ ∙ cong₂ _⊞_
        (cong₂ (λ x y → fold n x b ⊞ fold n y b) (su i) (sv i) ∙ recurrence n (s i) b)
        (balance A (suc n) i (P.value _ a))
        where b = P.prefix n a

    ext : Test (RP × W)
    run ext = fold
    linear ext = add
    balance ext = recurrence

    opaque
      constant : ∀ n i a → run ext n i (pullH n snd a) ≡ run A n i a
      constant zero i a = cong (run A 0 i) (P.value-constant 0 a)
      constant (suc n) i a = cong₂ _⊞_
        (cong (fold n (s i)) (P.constant n a) ∙ null ext n (s i))
        (cong (run A _ i) (P.value-constant _ a)) ∙ E.lUnitₕ D _

      shift : ∀ n i a → run ext (suc n) i (raise n uH a) ≡ run ext n (s i) a
      shift n i a = cong (λ t → fold n (s i) (fst t) ⊞ run A (suc n) i (snd t)) (P.shift n a)
        ∙ cong (fold n (s i) a ⊞_) (null A (suc n) i) ∙ E.rUnitₕ D _

      shift-inner : (a : H 1 W) (t : Index → Index) → (∀ i → t (s i) ≡ s (t i))
        → (∀ n i x → run A (suc n) i (raise n a x) ≡ run A n (t i) x)
        → ∀ n i x → run ext (suc n) i (raise n (pullH 1 snd a) x) ≡ run ext n (t i) x
      shift-inner a t comm step zero i x = cong (fold 1 i)
        (cong (raise 0 (pullH 1 snd a)) (P.ground x) ∙ sym (pull-raise 0 snd a (P.value 0 x)))
        ∙ constant 1 i _ ∙ step 0 i _
      shift-inner a t comm step (suc n) i x =
        cong₂ _⊞_ (cong (fold (suc n) (s i)) (P.prefix-raise n a x)
          ∙ shift-inner a t comm step n (s i) (P.prefix n x)
          ∙ cong (λ j → fold n j (P.prefix n x)) (comm i))
          (cong (run A _ i) (pull-raise (suc n) point (pullH 1 snd a) x
            ∙ cong (λ v → raise (suc n) v (P.value _ x)) (P.value-constant 1 a))
           ∙ step (suc n) i _)
