{-# OPTIONS --safe --lossy-unification #-}
module LW.CohKunneth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (RP→EM-ℤ/2-CharacIso ; +'-suc₁)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Compat.DepFinVec
open import LW.Steenrod.SumTemp2 using (projˣ ; ⌣ₖ₂ ; ⌣ₖ₂' ; sum ; expEM₁ ; flipFin')
open import LW.Steenrod.Base using (Sq ; SqTot ; SqIneq ; RP→EM-ℤ/2-CharacIso' ; RP→EM-ℤ/2-CharacIso'-expl')
open import LW.CohBase
open import LW.CohFinite
open PlusBis

private
  variable
    ℓ ℓ' ℓ'' : Level

currySwapIso : {X : Type ℓ} {W : Type ℓ'} {A : Type ℓ''}
  → Iso (X × W → A) (W → X → A)
Iso.fun currySwapIso f w x = f (x , w)
Iso.inv currySwapIso f xw = f (snd xw) (fst xw)
Iso.sec currySwapIso f = refl
Iso.ret currySwapIso f = refl

-- Internal degree ordering: component d has degree d and RP exponent N-d.
Coeffsˣ : (N : ℕ) (W : Type ℓ) → Type ℓ
Coeffsˣ N W = (λ d → H d W) ˣ N

Coeffs : (N : ℕ) (W : Type ℓ) → Type ℓ
Coeffs N W = (k : ℕ) → k ≤ N → H (N ∸ k) W

rawCoeffIso : (N : ℕ) (W : Type ℓ)
  → Iso (EM ℤ/2 1 × W → EM ℤ/2 N) ((λ d → W → EM ℤ/2 d) ˣ N)
rawCoeffIso N W = compIso currySwapIso
  (compIso (codomainIso (RP→EM-ℤ/2-CharacIso N)) (funˣIso W (EM ℤ/2) N))

Kunnethˣ : (N : ℕ) (W : Type ℓ) → Iso (H N (EM ℤ/2 1 × W)) (Coeffsˣ N W)
Kunnethˣ N W = compIso (setTruncIso (rawCoeffIso N W)) (truncˣIso (λ d → W → EM ℤ/2 d) N)

KunnethDegree : (N : ℕ) (W : Type ℓ)
  → Iso (H N (EM ℤ/2 1 × W)) (Bounded N (λ d → H d W))
KunnethDegree N W = compIso (Kunnethˣ N W)
  (boundedˣIso (λ d → H d W , 0ₕ d) N)

Kunneth : (N : ℕ) (W : Type ℓ) → Iso (H N (EM ℤ/2 1 × W)) (Coeffs N W)
Kunneth N W = compIso (KunnethDegree N W) (exponentIso (λ d → H d W) N)

coefficient : (N d : ℕ) (p : d ≤ N) {W : Type ℓ}
  → H N (EM ℤ/2 1 × W) → H d W
coefficient N d p {W = W} h = Iso.fun (KunnethDegree N W) h d p

coefficient-unique : (N : ℕ) (W : Type ℓ) (c d : Coeffs N W)
  → Iso.inv (Kunneth N W) c ≡ Iso.inv (Kunneth N W) d → c ≡ d
coefficient-unique N W = isoInvInjective (Kunneth N W)

coefficients-detect : (N : ℕ) (W : Type ℓ) (a b : H N (EM ℤ/2 1 × W))
  → Iso.fun (Kunneth N W) a ≡ Iso.fun (Kunneth N W) b → a ≡ b
coefficients-detect N W = isoFunInjective (Kunneth N W)

opaque
  coefficient-β : (N d : ℕ) (p : d ≤ N) {W : Type ℓ}
    (f : EM ℤ/2 1 × W → EM ℤ/2 N)
    → coefficient N d p ∣ f ∣₂
      ≡ ∣ (λ w → projˣ (EM ℤ/2) N d p
          (Iso.fun (RP→EM-ℤ/2-CharacIso N) (λ x → f (x , w)))) ∣₂
  coefficient-β N d p {W = W} f =
    boundedˣ-β (λ d → H d W , 0ₕ d) N
      (Iso.fun (Kunnethˣ N W) ∣ f ∣₂) d p
    ∙ cong (projˣ (λ d → H d W) N d p)
        (truncˣ-β (λ d → W → EM ℤ/2 d) N (Iso.fun (rawCoeffIso N W) f))
    ∙ proj-mapˣ (λ _ → ∣_∣₂) N d p (Iso.fun (rawCoeffIso N W) f)
    ∙ cong ∣_∣₂ (proj-funˣ W (EM ℤ/2) N d p
        (λ w → Iso.fun (RP→EM-ℤ/2-CharacIso N) (λ x → f (x , w))))

-- The coefficient degree is n+i, hence its RP exponent is n-i.
T-coefficient : (n i : ℕ) (p : i ≤ n) {W : Type ℓ} (y : H n W)
  → coefficient (n +' n) (i +' n) (SqIneq n i p) (T n y) ≡ SqH n i p y
T-coefficient n i p = ST.elim (λ _ → isSetPathImplicit)
  (λ f → coefficient-β (n +' n) (i +' n) (SqIneq n i p)
    (λ xw → totalEM n (fst xw) (f (snd xw))))

-- The two pointwise characterisation isos use the same coefficients.
-- This is just their recursive inverse formula, not a new cohomology theorem.
opaque
  charac-inv-bridge : (N : ℕ) (c : ΠDepFinVec (EM∙ ℤ/2) N)
    → Iso.inv (RP→EM-ℤ/2-CharacIso N) (Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) c)
      ≡ Iso.inv (RP→EM-ℤ/2-CharacIso' N) c
  charac-inv-bridge zero c = refl
  charac-inv-bridge (suc N) c = funExt λ x →
    cong₂ _+ₖ_
      (cong (λ f → subst (EM ℤ/2) (+'-suc₁ N) (⌣ₖ₂ {n = 1} {m = N} x (f x)))
        (charac-inv-bridge N (ΠDepFinVec↓ N (EM∙ ℤ/2) c)))
      refl

-- A simultaneous finite family of representatives is enough; no representatives
-- are chosen from arbitrary classes. This definition is the componentwise class.
classesˣ : (N : ℕ) {W : Type ℓ} → (W → (EM ℤ/2) ˣ N) → Coeffsˣ N W
classesˣ N {W = W} c = Iso.fun (truncˣIso (λ d → W → EM ℤ/2 d) N)
  ∣ Iso.fun (funˣIso W (EM ℤ/2) N) c ∣₂

classes : (N : ℕ) {W : Type ℓ} → (W → ΠDepFinVec (EM∙ ℤ/2) N) → Coeffs N W
classes N {W = W} c = Iso.fun (exponentIso (λ d → H d W) N)
  (Iso.fun (boundedˣIso (λ d → H d W , 0ₕ d) N)
    (classesˣ N (λ w → Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) (c w))))

opaque
  classes-degree-β : (N : ℕ) {W : Type ℓ} (c : W → ΠDepFinVec (EM∙ ℤ/2) N)
    (d : ℕ) (p : d ≤ N)
    → Iso.fun (boundedˣIso (λ d → H d W , 0ₕ d) N)
        (classesˣ N (λ w → Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) (c w))) d p
      ≡ ∣ (λ w → fst (c w) d) ∣₂
  classes-degree-β N {W = W} c d p =
    boundedˣ-β (λ d → H d W , 0ₕ d) N (classesˣ N v) d p
    ∙ cong (projˣ (λ d → H d W) N d p)
        (truncˣ-β (λ d → W → EM ℤ/2 d) N (Iso.fun (funˣIso W (EM ℤ/2) N) v))
    ∙ proj-mapˣ (λ _ → ∣_∣₂) N d p (Iso.fun (funˣIso W (EM ℤ/2) N) v)
    ∙ cong ∣_∣₂ (proj-funˣ W (EM ℤ/2) N d p v)
    ∙ cong ∣_∣₂ (funExt λ w → support-proj (EM∙ ℤ/2) N d p (c w))
    where
    v : W → (EM ℤ/2) ˣ N
    v w = Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) (c w)

  -- Thus the inverse formula below really has coefficient c_k in degree N-k.
  classes-β : (N : ℕ) {W : Type ℓ} (c : W → ΠDepFinVec (EM∙ ℤ/2) N)
    (k : ℕ) (p : k ≤ N)
    → classes N c k p ≡ ∣ (λ w → fst (c w) (N ∸ k)) ∣₂
  classes-β N c k p = classes-degree-β N c (N ∸ k) (snd (flipFin' N (k , p)))

  Kunnethˣ-inv-β : (N : ℕ) {W : Type ℓ} (c : W → (EM ℤ/2) ˣ N)
    → Iso.inv (Kunnethˣ N W) (classesˣ N c)
      ≡ ∣ (λ xw → Iso.inv (RP→EM-ℤ/2-CharacIso N) (c (snd xw)) (fst xw)) ∣₂
  Kunnethˣ-inv-β N {W = W} c =
    cong (Iso.inv (setTruncIso (rawCoeffIso N W)))
      (Iso.ret (truncˣIso (λ d → W → EM ℤ/2 d) N)
        ∣ Iso.fun (funˣIso W (EM ℤ/2) N) c ∣₂)
    ∙ cong ∣_∣₂ (funExt λ xw →
        cong (λ v → Iso.inv (RP→EM-ℤ/2-CharacIso N) v (fst xw))
          (funExt⁻ (Iso.ret (funˣIso W (EM ℤ/2) N) c) (snd xw)))

  -- sum is LW's degree-correct finite sum: its term indexed by d is
  -- x^(N-d) cup c_d(w), transported along (N-d)+d = N.
  Kunneth-inv-formula : (N : ℕ) {W : Type ℓ} (c : W → ΠDepFinVec (EM∙ ℤ/2) N)
    → Iso.inv (Kunneth N W) (classes N c)
      ≡ ∣ (λ xw → sum {A = EM ℤ/2} _+ₖ_ ⌣ₖ₂'
          (expEM₁ (fst xw)) (fst (c (snd xw))) N) ∣₂
  Kunneth-inv-formula N {W = W} c =
    cong (Iso.inv (KunnethDegree N W))
      (Iso.ret (exponentIso (λ d → H d W) N)
        (Iso.fun (boundedˣIso (λ d → H d W , 0ₕ d) N)
          (classesˣ N (λ w → Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) (c w)))))
    ∙ cong (Iso.inv (Kunnethˣ N W))
        (Iso.ret (boundedˣIso (λ d → H d W , 0ₕ d) N)
          (classesˣ N (λ w → Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) (c w))))
    ∙ Kunnethˣ-inv-β N (λ w → Iso.fun (ΠDepFinVec≅× N (EM∙ ℤ/2)) (c w))
    ∙ cong ∣_∣₂ (funExt λ xw →
        funExt⁻ (charac-inv-bridge N (c (snd xw))) (fst xw)
        ∙ RP→EM-ℤ/2-CharacIso'-expl' N (c (snd xw)) (fst xw))

-- Iteration: pairs (a,b) satisfy a ≤ N and b ≤ N-a. The remaining
-- coefficient is in degree (N-a)-b. Products are right-associated.
Coeffs₂ : (N : ℕ) (W : Type ℓ) → Type ℓ
Coeffs₂ N W = (a : ℕ) → a ≤ N → (b : ℕ) → b ≤ N ∸ a → H ((N ∸ a) ∸ b) W

Kunneth₂ : (N : ℕ) (W : Type ℓ)
  → Iso (H N (EM ℤ/2 1 × (EM ℤ/2 1 × W))) (Coeffs₂ N W)
Kunneth₂ N W = compIso (Kunneth N (EM ℤ/2 1 × W)) pointwise
  where
  pointwise : Iso (Coeffs N (EM ℤ/2 1 × W)) (Coeffs₂ N W)
  Iso.fun pointwise c a p = Iso.fun (Kunneth (N ∸ a) W) (c a p)
  Iso.inv pointwise c a p = Iso.inv (Kunneth (N ∸ a) W) (c a p)
  Iso.sec pointwise c = funExt λ a → funExt λ p → Iso.sec (Kunneth (N ∸ a) W) (c a p)
  Iso.ret pointwise c = funExt λ a → funExt λ p → Iso.ret (Kunneth (N ∸ a) W) (c a p)

-- The two-variable inverse is literally the one-variable polynomial inverse
-- applied twice: outer exponent a, then inner exponent b.
Kunneth₂-inv-iterated : (N : ℕ) (W : Type ℓ) (c : Coeffs₂ N W)
  → Iso.inv (Kunneth₂ N W) c
    ≡ Iso.inv (Kunneth N (EM ℤ/2 1 × W))
        (λ a p → Iso.inv (Kunneth (N ∸ a) W) (c a p))
Kunneth₂-inv-iterated N W c = refl

coefficient₂-unique : (N : ℕ) (W : Type ℓ) (c d : Coeffs₂ N W)
  → Iso.inv (Kunneth₂ N W) c ≡ Iso.inv (Kunneth₂ N W) d → c ≡ d
coefficient₂-unique N W = isoInvInjective (Kunneth₂ N W)

coefficients₂-detect : (N : ℕ) (W : Type ℓ)
  (a b : H N (EM ℤ/2 1 × (EM ℤ/2 1 × W)))
  → Iso.fun (Kunneth₂ N W) a ≡ Iso.fun (Kunneth₂ N W) b → a ≡ b
coefficients₂-detect N W = isoFunInjective (Kunneth₂ N W)
