{-# OPTIONS --safe #-}
module Hopf.FiberNullSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; rCancel; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _×∙_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)

-- A chosen nullhomotopy splits the underlying fiber. Its first
-- projection is retained literally, so later loop calculations keep
-- the specified map to the base rather than an unspecified equivalence.
module Split {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') (b : B)
  (f : A → B) (null : (a : A) → f a ≡ b) where

  split : Iso (fiber f b) (A × (b ≡ b))
  Iso.fun split (a , p) = a , sym (null a) ∙ p
  Iso.inv split (a , q) = a , null a ∙ q
  Iso.sec split (a , q) = ΣPathP (refl ,
    assoc (sym (null a)) (null a) q
      ∙ cong (_∙ q) (lCancel (null a)) ∙ sym (lUnit q))
  Iso.ret split (a , p) = ΣPathP (refl ,
    assoc (null a) (sym (null a)) p
      ∙ cong (_∙ p) (rCancel (null a)) ∙ sym (lUnit p))

  projection : (z : fiber f b) → fst (Iso.fun split z) ≡ fst z
  projection z = refl

product-loop : ∀ {ℓ ℓ'} (A : Pointed ℓ) (B : Pointed ℓ')
  → Iso (typ (Ω (A ×∙ B))) (typ (Ω A) × typ (Ω B))
Iso.fun (product-loop A B) p = cong fst p , cong snd p
Iso.inv (product-loop A B) (p , q) i = p i , q i
Iso.sec (product-loop A B) (p , q) = refl
Iso.ret (product-loop A B) p = refl

product-iso : ∀ {ℓ₁ ℓ₂ ℓ₃ ℓ₄} {A : Type ℓ₁} {B : Type ℓ₂}
  {C : Type ℓ₃} {D : Type ℓ₄} → Iso A B → Iso C D → Iso (A × C) (B × D)
Iso.fun (product-iso e f) (x , y) = Iso.fun e x , Iso.fun f y
Iso.inv (product-iso e f) (x , y) = Iso.inv e x , Iso.inv f y
Iso.sec (product-iso e f) (x , y) i = Iso.sec e x i , Iso.sec f y i
Iso.ret (product-iso e f) (x , y) i = Iso.ret e x i , Iso.ret f y i
