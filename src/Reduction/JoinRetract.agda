{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

open import Cubical.Foundations.Prelude hiding (J)

module Reduction.JoinRetract
  {ℓ ℓ' : Level} (A : Type ℓ) (B : Type ℓ') (a₀ : A) (b₀ : B) where

open import Cubical.Data.Sigma.Base using (_×_; _,_)
open import Cubical.HITs.Join.Base using (join; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)

J : Type (ℓ-max ℓ ℓ')
J = join A B

T : Type (ℓ-max ℓ ℓ')
T = Susp (A × B)

-- The two maps and the explicit retraction from §1.
toJoin : T → J
toJoin north = inr b₀
toJoin south = inl a₀
toJoin (merid (a , b) i) =
  (sym (push a b₀) ∙∙ push a b ∙∙ sym (push a₀ b)) i

fromJoin : J → T
fromJoin (inl a) = north
fromJoin (inr b) = south
fromJoin (push a b i) = merid (a , b) i

retract : (x : J) → toJoin (fromJoin x) ≡ x
retract (inl a) = sym (push a b₀)
retract (inr b) = push a₀ b
retract (push a b i) j =
  doubleCompPath-filler
    (sym (push a b₀)) (push a b) (sym (push a₀ b)) (~ j) i

-- The section and homotopy extensions from §2.
extend : {ℓP : Level} (P : J → Type ℓP)
       → ((t : T) → P (toJoin t))
       → (x : J) → P x
extend P k x = subst P (retract x) (k (fromJoin x))

extendHom : {ℓY : Level} {Y : Type ℓY} (F G : J → Y)
          → ((t : T) → F (toJoin t) ≡ G (toJoin t))
          → (x : J) → F x ≡ G x
extendHom F G h x =
  sym (cong F (retract x)) ∙ h (fromJoin x) ∙ cong G (retract x)

extendHom₃ : {ℓY : Level} {Y : Type ℓY} (F G : J → J → J → Y)
           → ((u v w : T)
             → F (toJoin u) (toJoin v) (toJoin w)
             ≡ G (toJoin u) (toJoin v) (toJoin w))
           → (x y z : J) → F x y z ≡ G x y z
extendHom₃ F G h x y z =
  sym (λ i → F (retract x i) (retract y i) (retract z i))
  ∙ h (fromJoin x) (fromJoin y) (fromJoin z)
  ∙ (λ i → G (retract x i) (retract y i) (retract z i))
