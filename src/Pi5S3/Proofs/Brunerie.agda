{-

[Brunerie] πₖ(C_[id,id]) ≅ πₖ₊₁(S³) for k = 3, 4.

  C₀ = C_W ≡ coFib(fold∘W) ≃∙ Pushout(⋁↪, fold⋁) ≃∙ 𝕁 2 (James, 2nd stage)
     → 𝕁∞ (6-connected, since S² is 1-connected) ≃∙ James(S²) ≃∙ Ω S³

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.Brunerie where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_)
open import Cubical.Data.Unit

open import Cubical.HITs.Sn
open import Cubical.HITs.S1 using (S¹)
open import Cubical.HITs.Sn.Multiplication
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
open import Cubical.HITs.Join
open import Cubical.HITs.SequentialColimit renaming (incl to sincl ; push to spush)
open import Cubical.HITs.James.Inductive
open import Cubical.HITs.James.Inductive.Base
open import Cubical.HITs.James.LoopSuspEquiv

open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base hiding (π)
open import Cubical.Homotopy.Group.Properties using (connectedFun→π'Equiv)
open import Cubical.Homotopy.WhiteheadProducts.Base
open import Cubical.Homotopy.Group.Pi4S3.S3PushoutIso using (Pushout⋁↪fold⋁∙)
open import Cubical.Homotopy.Group.Pi4S3.BrunerieNumber
  using (fold∘W ; coFib-fold∘W∙ ; Pushout-coFibW-fold⋁≃coFib-fold∘W
        ; Pushout-coFibW-fold⋁≃Pushout⋁↪fold⋁∙)

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

open import Pi5S3.Base
open import Pi5S3.Instance

------------------------------------------------------------------------
-- C₀ is the cofibre of fold∘W

opaque
  unfolding W

  fold∘W≡W : fold∘W ≡ fst W
  fold∘W≡W = funExt (main ∘ sphere→Join 1 1)
    where
    main : (x : _) → fold⋁ (joinTo⋁ {A = S₊∙ 1} {B = S₊∙ 1} x)
                    ≡ fst [ idfun∙ (Susp S¹ , north)
                           ∣ idfun∙ (Susp S¹ , north) ]-pre x
    main (inl x) = refl
    main (inr x) = refl
    main (push a b i) j = help j i
      where
      help : cong (fold⋁ ∘ joinTo⋁ {A = S₊∙ 1} {B = S₊∙ 1}) (push a b)
           ≡ (σS b ∙ refl) ∙ σS a ∙ refl
      help = cong-∙∙ fold⋁ _ _ _
           ∙ doubleCompPath≡compPath _ _ _
           ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

coFib≡C₀ : coFib-fold∘W∙ ≡ C₀
coFib≡C₀ = cong (λ g → C∙ g) fold∘W≡W

------------------------------------------------------------------------
-- The James construction on S²

open JamesInd (S₊∙ 2)

J₂∙ : Pointed₀
J₂∙ = 𝕁 2 , north ∷ (north ∷ [])

J₂≃P : J₂∙ ≃∙ Pushout⋁↪fold⋁∙ (S₊∙ 2)
J₂≃P = 𝕁₂≃P[X×X←X⋁X→X] , refl

J∞∙ : Pointed₀
J∞∙ = 𝕁∞ , sincl []

incl∞ : J₂∙ →∙ J∞∙
fst incl∞ = sincl
snd incl∞ =
    cong sincl p₂
  ∙ sym (spush (incl []))
  ∙ sym (spush [])
  where
  p₂ : Path (𝕁 2) (north ∷ (north ∷ [])) (incl (incl []))
  p₂ = cong (north ∷_) (sym (unit [])) ∙ sym (incl∷ north [])
     ∙ cong incl (sym (unit []))

incl∞-conn : isConnectedFun 6 (fst incl∞)
incl∞-conn = isConnectedInl 2 (sphereConnected 2) 2

J∞≃ΩS³ : J∞∙ ≃∙ Ω (S₊∙ 3)
J∞≃ΩS³ =
  compEquiv∙ (invEquiv J≃𝕁∞ , refl)
             (J≃∙ΩΣ (S₊∙ 2) (isConnectedSubtr 2 1 (sphereConnected 2)))

------------------------------------------------------------------------
-- Group isomorphisms

private
  pathπ : {A B : Pointed₀} (k : ℕ) → A ≡ B → GroupEquiv (π'Gr k A) (π'Gr k B)
  pathπ k p = subst (λ X → GroupEquiv (π'Gr k _) (π'Gr k X)) p idGroupEquiv

  πΩ : (k : ℕ) → GroupEquiv (π'Gr k (Ω (S₊∙ 3))) (π'Gr (suc k) (S₊∙ 3))
  πΩ k = GroupIso→GroupEquiv
    (compGroupIso (π'Gr≅πGr k (Ω (S₊∙ 3)))
      (compGroupIso (GrIso-πΩ-π k) (invGroupIso (π'Gr≅πGr (suc k) (S₊∙ 3)))))

  C₀≅J₂ : (k : ℕ) → GroupEquiv (π'Gr k C₀) (π'Gr k J₂∙)
  C₀≅J₂ k =
    compGroupEquiv (invGroupEquiv (pathπ k coFib≡C₀))
    (compGroupEquiv (invGroupEquiv
                      (π'Iso k (Pushout-coFibW-fold⋁≃coFib-fold∘W , sym (push north))))
    (compGroupEquiv (π'Iso k Pushout-coFibW-fold⋁≃Pushout⋁↪fold⋁∙)
                    (invGroupEquiv (π'Iso k J₂≃P))))

  J∞≅S³ : (k : ℕ) → GroupEquiv (π'Gr k J∞∙) (π'Gr (suc k) (S₊∙ 3))
  J∞≅S³ k = compGroupEquiv (π'Iso k J∞≃ΩS³) (πΩ k)

π₄C₀≅π₅S³ : GroupEquiv (π 4 C₀) (π 5 (𝕊 3))
π₄C₀≅π₅S³ =
  compGroupEquiv (C₀≅J₂ 3)
  (compGroupEquiv (connectedFun→π'Equiv 3 incl∞ incl∞-conn)
                  (J∞≅S³ 3))

π₃C₀≅π₄S³ : GroupEquiv (π 3 C₀) (π 4 (𝕊 3))
π₃C₀≅π₄S³ =
  compGroupEquiv (C₀≅J₂ 2)
  (compGroupEquiv (connectedFun→π'Equiv 2 incl∞
                    (isConnectedFunSubtr 5 1 (fst incl∞) incl∞-conn))
                  (J∞≅S³ 2))
