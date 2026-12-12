{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanCoefficientGrades where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH; pullH; T)
open import LW.CohCartan using (T-Cartan; Cartan-degree)
open import LW.AdemAlgebra using (raise; raise₂)
open import LW.AdemHornerData using (RP)

module Gr {ℓ} (W : Type ℓ) where
  G = Σ ℕ (λ n → H n W)
  tag : ∀ n → H n W → G
  tag n x = n , x

  cast : ∀ {n m} (p : n ≡ m) x → tag n x ≡ tag m (subst (λ j → H j W) p x)
  cast p x i = tag (p i) (subst-filler (λ j → H j W) p x i)

  read-grade : ∀ {n m} {x : H n W} {y : H m W} (p : n ≡ m) → tag n x ≡ tag m y → subst (λ j → H j W) p x ≡ y
  read-grade {x = x} p e = cong (λ q → subst (λ j → H j W) q x) (isSetℕ _ _ p (cong fst e)) ∙ fromPathP {A = λ i → H (fst (e i)) W} (λ i → e i .snd)

  same : ∀ {n} {x y : H n W} → tag n x ≡ tag n y → x ≡ y
  same {x = x} p = sym (transportRefl x) ∙ read-grade refl p

  infixl 25 _•_
  _•_ : G → G → G
  (n , x) • (m , y) = tag (n +' m) (cupH n m x y)

  opaque
    assoc : (x y z : G) → (x • y) • z ≡ x • (y • z)
    assoc (n , x) (m , y) (l , z) = cong (tag _) (Cup.assoc⌣ {G'' = ℤ/2Ring} n m l x y z) ∙ sym (cast (+'-assoc n m l) (cupH n (m +' l) x (cupH m l y z)))

    comm : (x y : G) → x • y ≡ y • x
    comm (n , x) (m , y) = cong (tag _) (Cup.comm⌣ℤ/2 n m x y) ∙ sym (cast (+'-comm m n) (cupH m n y x))

    interchange : (x y z : G) → x • (y • z) ≡ y • (x • z)
    interchange x y z = sym (assoc x y z) ∙ cong (_• z) (comm x y) ∙ assoc y x z

  r1 : ∀ n (a : H 1 W) (x : H n W) → tag (suc n) (raise n a x) ≡ tag 1 a • tag n x
  r1 zero a x = refl
  r1 (suc n) a x = refl
  r2 : ∀ n (a : H 2 W) (x : H n W) → tag (2 + n) (raise₂ n a x) ≡ tag 2 a • tag n x
  r2 zero a x = refl
  r2 (suc n) a x = refl

  r2r1 : ∀ n (a : H 1 W) (b : H 2 W) (x : H n W) → raise (2 + n) a (raise₂ n b x) ≡ raise₂ (suc n) b (raise n a x)
  r2r1 zero a b x = same {n = 3} (interchange (tag 1 a) (tag 2 b) (tag 0 x))
  r2r1 (suc n) a b x = same {n = 4 + n} (interchange (tag 1 a) (tag 2 b) (tag (suc n) x))

module Total {ℓ} (W : Type ℓ) where
  module A = Gr W
  module B = Gr (RP × W)
  total : A.G → B.G
  total (n , x) = B.tag (n +' n) (T n x)
  opaque
    total-prod : (x y : A.G) → total (x A.• y) ≡ total x B.• total y
    total-prod (n , x) (m , y) = cong (B.tag _) (T-Cartan n m x y) ∙ sym (B.cast (Cartan-degree n m) (cupH (n +' n) (m +' m) (T n x) (T m y)))
