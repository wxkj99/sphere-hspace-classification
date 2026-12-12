{-

π₃(F) ≅ π₃(S²), where F = fib(pinch_W : C₀ → S⁴) (PLAN G6).

γ : C₁ → F is 4-connected (Gray, proved in GrayMain), hence an iso on π₃;
inr : S² → C₁ is the pushout of S¹ * S² ≃ S⁴ → 1 (3-connected), hence an
iso on π₃.

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.Pi3F where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

open import Cubical.Data.Unit

open import Cubical.HITs.S1 using (base)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Join
open import Cubical.HITs.Pushout

open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Properties using (connectedFun→π'Equiv)

open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

open import Pi5S3.Base
open import Pi5S3.Instance using (W ; W' ; C₁ ; F)
open import Pi5S3.Proofs.GrayMain using (Gray-proof)

γ' : C₁ →∙ F
γ' = fst (Gray-proof 2 (𝕊 2) (𝕊 1) (sphereConnected 2) W)

γ'-conn : isConnectedFun 6 (fst γ')
γ'-conn = snd (Gray-proof 2 (𝕊 2) (𝕊 1) (sphereConnected 2) W)

π₃C₁≅π₃F : GroupEquiv (π 3 C₁) (π 3 F)
π₃C₁≅π₃F = connectedFun→π'Equiv 2 γ' (isConnectedFunSubtr 5 1 _ γ'-conn)

inr∙ : 𝕊 2 →∙ C₁
inr∙ = inr , sym (push (inl base))

isConnected-inr : isConnectedFun 5 (fst inr∙)
isConnected-inr =
  inrConnected 5 (λ _ → tt) (fst W')
    (isConnected→isConnectedFun 5
      (isConnectedRetractFromIso 5 (IsoSphereJoin 1 2) (sphereConnected 4)))

π₃S²≅π₃C₁ : GroupEquiv (π 3 (𝕊 2)) (π 3 C₁)
π₃S²≅π₃C₁ = connectedFun→π'Equiv 2 inr∙ isConnected-inr

π₃F≅π₃S² : GroupEquiv (π 3 F) (π 3 (𝕊 2))
π₃F≅π₃S² = compGroupEquiv (invGroupEquiv π₃C₁≅π₃F) (invGroupEquiv π₃S²≅π₃C₁)
