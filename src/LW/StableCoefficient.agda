{-# OPTIONS --safe --lossy-unification #-}
module LW.StableCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.CohKunneth
open import LW.Steenrod.SumTemp2 using (projˣ ; lastˣ)
open import LW.StableAlgebra
open import LW.StablePolynomial

private
  variable
    ℓ : Level
    W : Type ℓ

-- Multiplication of a coefficient polynomial by a degree-one class.
-- The first zero is the new coefficient in degree zero.
shift : (N : ℕ) → H 1 W → Coeffsˣ N W → Coeffsˣ (suc N) W
shift zero a c = 0ₕ zero , raise zero a c
shift (suc N) a (c , b) = shift N a c , raise (suc N) a b

opaque
  eval-shift : (N : ℕ) (a : H 1 W) (c : Coeffsˣ N W)
    → eval (suc N) (shift N a c) ≡ raise N (pullH 1 snd a) (eval N c)
  eval-shift zero a c =
    cong (_+ₕ pullH 1 snd (raise zero a c)) (raise-zero zero u)
    ∙ lUnitₕ 1 (pullH 1 snd (raise zero a c))
    ∙ pull-raise zero snd a c
  eval-shift (suc N) a (c , b) =
    cong₂ _+ₕ_
      (cong (raise (suc N) u) (eval-shift N a c)
        ∙ raise-comm N u (pullH 1 snd a) (eval N c))
      (pull-raise (suc N) snd a b)
    ∙ sym (raise-add (suc N) (pullH 1 snd a) (raise N u (eval N c)) (pullH (suc N) snd b))

  eval-u-shift : (N : ℕ) (a : H 1 W) (c : Coeffsˣ N W)
    → eval (suc (suc N)) (shift N a c , 0ₕ (suc (suc N)))
      ≡ raise (suc N) u (raise N (pullH 1 snd a) (eval N c))
  eval-u-shift N a c =
    cong (λ h → raise (suc N) u h +ₕ 0ₕ (suc (suc N))) (eval-shift N a c)
    ∙ rUnitₕ (suc (suc N)) (raise (suc N) u (raise N (pullH 1 snd a) (eval N c)))

  proj-drop : ∀ {ℓ} (A : ℕ → Type ℓ) (N d : ℕ) (p : d ≤ N) (q : d ≤ suc N)
    (c : A ˣ N) (a : A (suc N))
    → projˣ A (suc N) d q (c , a) ≡ projˣ A N d p c
  proj-drop A N d p q c a = cong (λ r → projˣ A (suc N) d r (c , a))
    (isProp≤ q (≤-suc p))

  last-shift : (N : ℕ) (a : H 1 W) (c : Coeffsˣ N W)
    → lastˣ (λ d → H d W) (suc N) (shift N a c)
      ≡ raise N a (lastˣ (λ d → H d W) N c)
  last-shift zero a c = refl
  last-shift (suc N) a c = refl

  proj-shift : (N d : ℕ) (p : d ≤ N) (q : suc d ≤ suc N)
    (a : H 1 W) (c : Coeffsˣ N W)
    → projˣ (λ j → H j W) (suc N) (suc d) q (shift N a c)
      ≡ raise d a (projˣ (λ j → H j W) N d p c)
  proj-shift {W = W} N d (zero , p) q a c =
    cong (λ r → projˣ (λ j → H j W) (suc N) (suc d) r (shift N a c))
      (isProp≤ q (zero , cong suc p))
    ∙ cong (subst (λ j → H j W) (sym (cong suc p))) (last-shift N a c)
    ∙ substCommSlice (λ j → H j W) (λ j → H (suc j) W)
        (λ j → raise j a) (sym p) (lastˣ (λ j → H j W) N c)
  proj-shift zero d (suc k , p) q a c = ⊥.rec (snotz p)
  proj-shift {W = W} (suc N) d (suc k , p) q a (c , b) =
    proj-drop (λ j → H j W) (suc N) (suc d)
      (suc-≤-suc (k , cong predℕ p)) q (shift N a c) (raise (suc N) a b)
    ∙ proj-shift N d (k , cong predℕ p) (suc-≤-suc (k , cong predℕ p)) a c

  coefficient-u-shift : (N d : ℕ) (p : d ≤ N) (q : suc d ≤ suc (suc N))
    (a : H 1 W) (h : H N (RP × W))
    → coefficient (suc (suc N)) (suc d) q
        (raise (suc N) u (raise N (pullH 1 snd a) h))
      ≡ raise d a (coefficient N d p h)
  coefficient-u-shift {W = W} N d p q a h =
    cong (λ z → coefficient (suc (suc N)) (suc d) q
      (raise (suc N) u (raise N (pullH 1 snd a) z))) (sym (eval-section N h))
    ∙ cong (coefficient (suc (suc N)) (suc d) q) (sym (eval-u-shift N a c))
    ∙ coefficient-eval (suc (suc N)) (suc d) q (shift N a c , 0ₕ (suc (suc N)))
    ∙ proj-drop (λ j → H j W) (suc N) (suc d) (suc-≤-suc p) q
        (shift N a c) (0ₕ (suc (suc N)))
    ∙ proj-shift N d p (suc-≤-suc p) a c
    ∙ cong (raise d a)
        (sym (coefficient-eval N d p c) ∙ cong (coefficient N d p) (eval-section N h))
    where
    c : Coeffsˣ N W
    c = Iso.fun (Kunnethˣ N W) h
