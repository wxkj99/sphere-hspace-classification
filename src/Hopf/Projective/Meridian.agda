{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Meridian where

open import Hopf.Projective.Base
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Sphere.Suspension using (σ; suspend-representative)
open import Hopf.Projective.LoopProduct using (dec; dec-enc)

private variable C Z : Type

rel : (RP × C → RP) → C × Susp RP → Susp RP
rel f (q , a) = suspFun (λ u → f (u , q)) a

private
  -- Follow the zero meridian backwards, then the running meridian.
  read : ∀ n → (Susp RP → K (suc n)) → RP → K n
  read n t x = dec n (cong t (sym (merid (O 1)) ∙ merid x))

  recover : ∀ n (a : RP → K n) → a (O 1) ≡ O n → ∀ x →
    read n (suspend-representative n a) x ≡ a x
  recover n a p x = cong (dec n) (cong-∙ (suspend-representative n a) (sym (merid (O 1))) (merid x)
    ∙ cong (_∙ Iso.fun (enc n) (a x)) (cong sym (cong (Iso.fun (enc n)) p ∙ EM→ΩEM+1-0ₖ n))
    ∙ sym (lUnit _)) ∙ dec-enc n (a x)

opaque
  invariant : ∀ n → 0 < n → (f : RP × C → RP) (g : Susp RP → Z)
    → (∀ u → g (rel f u) ≡ g (snd u))
    → (w : H n RP) (η : H (suc n) Z) → pull n (λ v → f (O 1 , snd v)) w ≡ zeroH {RP × C} n
    → pull (suc n) g η ≡ σ n w → pull n f w ≡ pull n fst w
  invariant {C} {Z} n pos f g e = ST.elim2
    (λ _ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → ST.squash₂ _ _)) λ a v p q →
      PT.rec3 (ST.squash₂ _ _) (λ u r b → cong ST.∣_∣₂ (funExt λ (x , c) →
        sym (recover n (λ y → a (f (y , c))) (funExt⁻ u (x , c)) x)
        ∙ cong (λ t → read n t x) (agree a v r c) ∙ recover n a b x))
        (Iso.fun ST.PathIdTrunc₀Iso p) (Iso.fun ST.PathIdTrunc₀Iso q) (path n pos (a (O 1)))
    where
    agree : ∀ a (v : Z → K (suc n)) → (λ y → v (g y)) ≡ suspend-representative n a → ∀ c →
      suspend-representative n (λ y → a (f (y , c))) ≡ suspend-representative n a
    agree a v r c = funExt λ y → move y ∙ sym (funExt⁻ r (rel f (c , y)))
      ∙ cong v (e (c , y)) ∙ funExt⁻ r y
      where
      move : ∀ t → suspend-representative n (λ y → a (f (y , c))) t ≡ suspend-representative n a (rel f (c , t))
      move north = refl
      move south = refl
      move (merid _ _) = refl
