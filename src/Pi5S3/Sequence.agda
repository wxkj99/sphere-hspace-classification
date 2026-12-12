{-

The exact sequence of the paper, specialised to A = S², B = S¹, f = W:

  π₅(S⁴) → π₄(C₁) → π₄(C₀) → π₄(S⁴) → π₃(S²) → π₃(C₀) → π₃(S⁴) = 0
  ≅ ℤ/2     ≅ ℤ/2   ≅ π₅(S³)   ≅ ℤ       ≅ ℤ      ≅ ℤ/2

It is obtained from the long exact sequence of the fibre sequence

  F = fib(pinch_W) → C₀ → S⁴

(cubical library: π'LES) by replacing π₄(F) with π₄(C₁) (Theorem 1)
and π₃(F) with π₃(S²) (connectivity).

Indexing: the library's π'Gr k is π_{k+1}.

The identifications are proved in Pi5S3.Proofs.*.

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Sequence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; predℕ ; _+_ ; _·_ ; _∸_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.HITs.Sn
open import Cubical.HITs.Wedge
open import Cubical.HITs.SetTruncation

open import Cubical.Homotopy.Group.Base hiding (π)
open import Cubical.Homotopy.Group.LES
open import Cubical.Homotopy.Group.Properties using (connectedFun→π'Equiv)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Homotopy.Group.Pi3S2 using (π₃S²≅ℤ)
open import Cubical.Homotopy.Group.Pi4S3.Summary using (π₄S³≃ℤ/2ℤ)
open import Cubical.Homotopy.WhiteheadProducts.Base

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.Group.Instances.Unit

open import Pi5S3.Base
open import Pi5S3.Instance
open import Pi5S3.Algebra
open import Pi5S3.LESExact
import Pi5S3.Proofs.Easy as Easy
import Pi5S3.Proofs.Brunerie as Br
import Pi5S3.Proofs.Whitehead as Wh
import Pi5S3.Proofs.Pi3F as Pi3F
open import Pi5S3.Proofs.Z2 using (isPropGroupEquivℤ/2)

open GroupStr using (1g)

------------------------------------------------------------------------
-- The long exact sequence of F → C₀ → S⁴ (cubical library, no postulates)

open π'LES pinchW

f₁ : GroupHom (π 5 (𝕊 4)) (π 4 F)
f₁ = B→fib 3

f₂ : GroupHom (π 4 F) (π 4 C₀)
f₂ = fib→A 3

f₃ : GroupHom (π 4 C₀) (π 4 (𝕊 4))
f₃ = A→B 3

f₄ : GroupHom (π 4 (𝕊 4)) (π 3 F)
f₄ = B→fib 2

f₅ : GroupHom (π 3 F) (π 3 C₀)
f₅ = fib→A 2

f₆ : GroupHom (π 3 C₀) (π 3 (𝕊 4))
f₆ = A→B 2

open LESExact pinchW

ex₁₂ : IsExact f₁ f₂
ex₁₂ = ex-fib 3

ex₂₃ : IsExact f₂ f₃
ex₂₃ = ex-A 3

ex₃₄ : IsExact f₃ f₄
ex₃₄ = ex-B 2

ex₄₅ : IsExact f₄ f₅
ex₄₅ = ex-fib 2

------------------------------------------------------------------------
-- Identification of the groups

-- Freudenthal + π₄(S³) ≅ ℤ/2   (Proofs.Easy)
π₅S⁴≅π₄S³ : GroupEquiv (π 5 (𝕊 4)) (π 4 (𝕊 3))
π₅S⁴≅π₄S³ = Easy.π₅S⁴≅π₄S³-proof

π₅S⁴≅ℤ/2 : GroupEquiv (π 5 (𝕊 4)) (ℤGroup/ 2)
π₅S⁴≅ℤ/2 = compGroupEquiv π₅S⁴≅π₄S³ π₄S³≃ℤ/2ℤ

-- π₄(F) ≅ π₄(C₁) by Theorem 1 (γ is 4-connected)
π₄C₁≅π₄F : GroupEquiv (π 4 C₁) (π 4 F)
π₄C₁≅π₄F = connectedFun→π'Equiv 3 γ γ-conn

-- π₄(S³) ≅ π₄(S²) via the Hopf map   (Proofs.Easy)
π₄S³≅π₄S² : GroupEquiv (π 4 (𝕊 3)) (π 4 (𝕊 2))
π₄S³≅π₄S² = (fst (π'∘∙Hom 3 η) , Easy.isEquiv-η*-proof) , snd (π'∘∙Hom 3 η)

π₄S²≅ℤ/2 : GroupEquiv (π 4 (𝕊 2)) (ℤGroup/ 2)
π₄S²≅ℤ/2 = compGroupEquiv (invGroupEquiv π₄S³≅π₄S²) π₄S³≃ℤ/2ℤ

-- [id_S², [id_S², id_S²]] = 0, hence C₁ ≃ S⁵ ∨ S² and π₄(C₁) ≅ ℤ/2   (Proofs.Whitehead)
[id,W]≡0 : ∣ [ idfun∙ (𝕊 2) ∣ W ] ∣₂ ≡ 1g (snd (π 4 (𝕊 2)))
[id,W]≡0 = Wh.[id,W]≡0 π₄S²≅ℤ/2

π₄C₁≅ℤ/2 : GroupEquiv (π 4 C₁) (ℤGroup/ 2)
π₄C₁≅ℤ/2 = Wh.π₄C₁≅ℤ/2 π₄S²≅ℤ/2 Easy.π₄S⁵∨S²≅π₄S²-proof (isPropGroupEquivℤ/2 _)

π₄F≅ℤ/2 : GroupEquiv (π 4 F) (ℤGroup/ 2)
π₄F≅ℤ/2 = compGroupEquiv (invGroupEquiv π₄C₁≅π₄F) π₄C₁≅ℤ/2

-- πₖ(C_[id,id]) ≅ πₖ₊₁(S³) for k ≤ 4   (Proofs.Brunerie, via the James construction)
π₄C₀≅π₅S³ : GroupEquiv (π 4 C₀) (π 5 (𝕊 3))
π₄C₀≅π₅S³ = Br.π₄C₀≅π₅S³

π₃C₀≅π₄S³ : GroupEquiv (π 3 C₀) (π 4 (𝕊 3))
π₃C₀≅π₄S³ = Br.π₃C₀≅π₄S³

-- π₄(S⁴) ≅ ℤ (library)
π₄S⁴≅ℤ : GroupEquiv (π 4 (𝕊 4)) ℤGroup
π₄S⁴≅ℤ = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ 3)

-- π₃(F) ≅ π₃(C₁) ≅ π₃(S²): γ is 4-connected and S² → C₁ is 3-connected   (Proofs.Pi3F)
π₃F≅π₃S² : GroupEquiv (π 3 F) (π 3 (𝕊 2))
π₃F≅π₃S² = Pi3F.π₃F≅π₃S²

π₃F≅ℤ : GroupEquiv (π 3 F) ℤGroup
π₃F≅ℤ = compGroupEquiv π₃F≅π₃S² π₃S²≅ℤ

π₃C₀≅ℤ/2 : GroupEquiv (π 3 C₀) (ℤGroup/ 2)
π₃C₀≅ℤ/2 = compGroupEquiv π₃C₀≅π₄S³ π₄S³≃ℤ/2ℤ

-- π₃(S⁴) is trivial, hence f₅ is surjective   (Proofs.Easy)
surj₅ : isSurjective f₅
surj₅ x = ex-A 2 x .ker∈im (Easy.π₃S⁴-trivial-proof _)

------------------------------------------------------------------------
-- Everything packaged for the algebraic lemma

exactData : ExactData f₁ f₂ f₃ f₄ f₅ π₅S⁴≅ℤ/2 π₄F≅ℤ/2
exactData = record
  { ex₁₂ = ex₁₂ ; ex₂₃ = ex₂₃ ; ex₃₄ = ex₃₄ ; ex₄₅ = ex₄₅
  ; surj₅ = surj₅
  ; eC = π₄S⁴≅ℤ ; eD = π₃F≅ℤ ; eE = π₃C₀≅ℤ/2 }
