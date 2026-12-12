{-# OPTIONS --lossy-unification #-}
module Hopf.FiberFiniteProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.PrimaryFiber as S
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.LiftIndependence using (pull-comp; const-zero)
import Hopf.LowFiberRecognitionProduct as Product

module At (m n : ℕ) (range : suc n ≤ m Cubical.Data.Nat.+ m) (positive : 2 ≤ n)
  (U V : Pointed₀) (cu : isConnected (suc m) (typ U)) (cv : isConnected (suc m) (typ V)) where
  private
    l : typ U → typ U × typ V
    l x = x , pt V
    r : typ V → typ U × typ V
    r y = pt U , y
    split : S.H n (typ U × typ V) → S.H n (typ U) × S.H n (typ V)
    split x = S.pull n l x , S.pull n r x
    combine : S.H n (typ U) × S.H n (typ V) → S.H n (typ U × typ V)
    combine (x , y) = plusH n (S.pull n fst x) (S.pull n snd y)
    id-pull : ∀ {W : Type} (x : S.H n W) → S.pull n (λ x → x) x ≡ x
    id-pull = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
    pos : 1 ≤ n
    pos = ≤-trans ≤-sucℕ positive

  opaque
    cohomology : Iso (S.H n (typ U × typ V)) (S.H n (typ U) × S.H n (typ V))
    cohomology .Iso.fun = split
    cohomology .Iso.inv = combine
    cohomology .Iso.sec (x , y) = ΣPathP (left , right)
      where
      left : S.pull n l (combine (x , y)) ≡ x
      left = sym (pull-plus n l (S.pull n fst x) (S.pull n snd y))
        ∙ cong₂ (plusH n) (pull-comp n l fst x ∙ id-pull x)
          (pull-comp n l snd y ∙ const-zero n pos (pt V) y)
        ∙ E.rUnitₕ n {G = ℤ/2} x
      right : S.pull n r (combine (x , y)) ≡ y
      right = sym (pull-plus n r (S.pull n fst x) (S.pull n snd y))
        ∙ cong₂ (plusH n) (pull-comp n r fst x ∙ const-zero n pos (pt U) x)
          (pull-comp n r snd y ∙ id-pull y)
        ∙ E.lUnitₕ n {G = ℤ/2} y
    cohomology .Iso.ret = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → sym (Product.Split.binary m n range positive U V cu cv f))
