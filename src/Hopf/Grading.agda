{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Grading where

open import Topology
open import Cubical.Data.Sigma
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH)
open import LW.StableAlgebra using (raise)

module Gr {ℓ} (W : Type ℓ) where
  G = Σ ℕ (λ n → H n W)
  tag : ∀ n → H n W → G
  tag n x = n , x

  cast : ∀ {n m} (p : n ≡ m) x → tag n x ≡ tag m (subst (λ j → H j W) p x)
  cast p x i = tag (p i) (subst-filler (λ j → H j W) p x i)

  read-grade : ∀ {n m} {x : H n W} {y : H m W} (p : n ≡ m) → tag n x ≡ tag m y → subst (λ j → H j W) p x ≡ y
  read-grade {x = x} p e =
    cong (λ q → subst (λ j → H j W) q x) (isSetℕ _ _ p (cong fst e))
    ∙ fromPathP {A = λ i → H (fst (e i)) W} (λ i → e i .snd)

  same : ∀ {n} {x y : H n W} → tag n x ≡ tag n y → x ≡ y
  same {x = x} p = sym (transportRefl x) ∙ read-grade refl p

  infixl 25 _•_
  _•_ : G → G → G
  (n , x) • (m , y) = tag (n +' m) (cupH n m x y)

  opaque
    assoc : (x y z : G) → (x • y) • z ≡ x • (y • z)
    assoc (n , x) (m , y) (l , z) =
      cong (tag _) (Cup.assoc⌣ {G'' = ℤ/2Ring} n m l x y z)
      ∙ sym (cast (+'-assoc n m l) (cupH n (m +' l) x (cupH m l y z)))

    comm : (x y : G) → x • y ≡ y • x
    comm (n , x) (m , y) = cong (tag _) (Cup.comm⌣ℤ/2 n m x y) ∙ sym (cast (+'-comm m n) (cupH m n y x))

  r1 : ∀ n (a : H 1 W) (x : H n W) → tag (suc n) (raise n a x) ≡ tag 1 a • tag n x
  r1 zero a x = refl
  r1 (suc n) a x = refl
