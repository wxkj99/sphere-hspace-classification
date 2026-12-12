{-

Gray, steps 2–3: approximating the descent pushout R.

X = ΣA, Y = ΣB, f : X →∙ Y. With Ω = (north ≡ north) in ΣX, T = (south ≡ north),
σ = toSusp X : X → Ω and τ x' = sym (merid north) ∙ σ x', consider the spans

  P₁-span :  Unit × X  ←p₁─  X ∨ X  ─p₂→  Y × X     p₁ w = (tt , fold w), p₂ = (f × id) ∘ ⋁↪
  R₂-span :  Unit × Ω  ←g₁─  X × X  ─g₂→  Y × X     g₁ (x , x') = (tt , σx ∙ σx'), g₂ = f × id
  R-span  :  Unit × Ω  ←Σf─  X × Ω  ─Σg→  Y × T     (GrayDescent)

and the span maps P₁-span → R₂-span → R-span given by (⋁↪ , id × σ , id) and
((x , x') ↦ (x , σx ∙ σx') , id , id × τ). If A is (a-1)-connected all components
are (2a)-connected (library indexing: c = suc a + suc a), so the induced maps of
pushouts are too.

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.GrayApprox where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function
open import Cubical.Foundations.Path using (compPathlEquiv)

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; _+_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.HITs.Susp renaming (toSusp to σ)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge

open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)

open import Pi5S3.Proofs.GrayDescent

private
  -- transport in a family of paths with varying start point
  transpPathL : ∀ {ℓ} {A : Type ℓ} {a b c : A} (α : a ≡ b) (p : a ≡ c)
    → transport (λ i → α i ≡ c) p ≡ sym α ∙ p
  transpPathL {a = a} {c = c} =
    J (λ b α → (p : a ≡ c) → transport (λ i → α i ≡ c) p ≡ sym α ∙ p)
      λ p → transportRefl p ∙ lUnit p

  unitCoh : ∀ {ℓ} {A : Type ℓ} {a : A} (p : a ≡ a) (s : refl ≡ p)
    → rUnit p ∙ cong (p ∙_) s ≡ lUnit p ∙ cong (_∙ p) s
  unitCoh {a = a} p s =
    J (λ p s → rUnit p ∙ cong (p ∙_) s ≡ lUnit p ∙ cong (_∙ p) s) refl s

module Approx {ℓ : Level} (A B : Pointed ℓ)
              (f : Susp∙ (typ A) →∙ Susp∙ (typ B)) where

  X Y : Type ℓ
  X = Susp (typ A)
  Y = Susp (typ B)

  X∙ : Pointed ℓ
  X∙ = Susp∙ (typ A)

  open Descent (fst f) public

  σX : X → ΩN
  σX = σ X∙

  τ : X → T
  τ x' = sym (merid north) ∙ σX x'

  ------------------------------------------------------------------
  -- R₂

  g₁ : X × X → Unit × ΩN
  g₁ (x , x') = tt , σX x ∙ σX x'

  g₂ : X × X → Y × X
  g₂ = map-× (fst f) (idfun X)

  R₂ : Type ℓ
  R₂ = Pushout g₁ g₂

  h₀ : X × X → X × ΩN
  h₀ (x , x') = x , σX x ∙ σX x'

  h₂ : Y × X → Y × T
  h₂ = map-× (idfun Y) τ

  e₁ : idfun (Unit × ΩN) ∘ g₁ ≡ Σf ∘ h₀
  e₁ = refl

  e₂ : h₂ ∘ g₂ ≡ Σg ∘ h₀
  e₂ = funExt λ { (x , x') → ΣPathP (refl , sym (lem x x')) }
    where
    lem : (x x' : X) → transport (P x) (σX x ∙ σX x') ≡ τ x'
    lem x x' =
        transpPathL (merid x) (σX x ∙ σX x')
      ∙ assoc _ _ _
      ∙ cong (_∙ σX x') (assoc _ _ _
                        ∙ cong (_∙ sym (merid north)) (lCancel (merid x))
                        ∙ sym (lUnit _))

  R₂→R : R₂ → R
  R₂→R = Pushout→ g₁ g₂ Σf Σg h₀ (idfun _) h₂ e₁ e₂

  ------------------------------------------------------------------
  -- P₁

  p₁ : X∙ ⋁ X∙ → Unit × X
  p₁ w = tt , fold⋁ w

  p₂ : X∙ ⋁ X∙ → Y × X
  p₂ = g₂ ∘ ⋁↪

  P₁ : Type ℓ
  P₁ = Pushout p₁ p₂

  k₁ : Unit × X → Unit × ΩN
  k₁ = map-× (idfun Unit) σX

  e₁' : k₁ ∘ p₁ ≡ g₁ ∘ ⋁↪
  e₁' = funExt λ w → ΣPathP (refl , lem w)
    where
    r : refl ≡ σX north
    r = sym (rCancel (merid north))

    lem : (w : X∙ ⋁ X∙) → σX (fold⋁ w) ≡ σX (fst (⋁↪ w)) ∙ σX (snd (⋁↪ w))
    lem (inl x) = rUnit (σX x) ∙ cong (σX x ∙_) r
    lem (inr x) = lUnit (σX x) ∙ cong (_∙ σX x) r
    lem (push tt i) = unitCoh (σX north) r i

  e₂' : idfun (Y × X) ∘ p₂ ≡ g₂ ∘ ⋁↪
  e₂' = refl

  P₁→R₂ : P₁ → R₂
  P₁→R₂ = Pushout→ p₁ p₂ g₁ g₂ ⋁↪ k₁ (idfun _) e₁' e₂'

  ------------------------------------------------------------------
  -- Connectivity

  module Conn (a : ℕ) (conA : isConnected (suc a) (typ A)) where

    c : ℕ
    c = suc a + suc a

    conX : isConnected (suc (suc a)) X
    conX = isConnectedSusp (suc a) conA

    conσ : isConnectedFun c σX
    conσ = isConnectedσ a conX

    -- (x , p) ↦ (x , σx ∙ p) is an equivalence
    shiftIso : Iso (X × ΩN) (X × ΩN)
    Iso.fun shiftIso (x , p) = x , σX x ∙ p
    Iso.inv shiftIso (x , p) = x , sym (σX x) ∙ p
    Iso.sec shiftIso (x , p) =
      ΣPathP (refl , assoc _ _ _ ∙ cong (_∙ p) (rCancel (σX x)) ∙ sym (lUnit p))
    Iso.ret shiftIso (x , p) =
      ΣPathP (refl , assoc _ _ _ ∙ cong (_∙ p) (lCancel (σX x)) ∙ sym (lUnit p))

    conh₀ : isConnectedFun c h₀
    conh₀ = isConnectedComp (Iso.fun shiftIso) (map-× (idfun X) σX) c
              (isEquiv→isConnected _ (isoToIsEquiv shiftIso) c)
              (isConnected-map-× c σX conσ)

    conτ : isConnectedFun c τ
    conτ = isConnectedComp (sym (merid north) ∙_) σX c
             (isEquiv→isConnected _ (compPathlEquiv (sym (merid north)) .snd) c)
             conσ

    conh₂ : isConnectedFun c h₂
    conh₂ = isConnected-map-× c τ conτ

    conk₁ : isConnectedFun c k₁
    conk₁ = isConnected-map-× c σX conσ

    con⋁↪ : isConnectedFun c (⋁↪ {A = X∙} {B = X∙})
    con⋁↪ = isConnected⋁↪ {A = X∙} {B = X∙} {n = a} {m = a} conX conX

    weaken : ∀ {ℓ' ℓ''} {C : Type ℓ'} {D : Type ℓ''} (h : C → D)
      → isConnectedFun c h → isConnectedFun (a + suc a) h
    weaken h = isConnectedFunSubtr (a + suc a) 1 h

    conR₂→R : isConnectedFun c R₂→R
    conR₂→R = isConnectedPushout→ g₁ g₂ Σf Σg h₀ (idfun _) h₂ e₁ e₂ (a + suc a)
                (weaken h₀ conh₀) (isEquiv→isConnected _ (idIsEquiv _) c) conh₂

    conP₁→R₂ : isConnectedFun c P₁→R₂
    conP₁→R₂ = isConnectedPushout→ p₁ p₂ g₁ g₂ ⋁↪ k₁ (idfun _) e₁' e₂' (a + suc a)
                 (weaken ⋁↪ con⋁↪) conk₁ (isEquiv→isConnected _ (idIsEquiv _) c)
