{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalLoopCompatibleGeneral where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc)
open import Cubical.Foundations.Path using (flipSquare; sym≡flipSquare)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Hopf.CriticalLoopBoundary using (Fib; include; boundary; close; close-action; reverse)

module At (A₀ A₁ B₀ B₁ : Pointed₀)
  (f₀ : A₀ →∙ B₀) (f₁ : A₁ →∙ B₁)
  (eA : A₀ →∙ Ω A₁) (eB : B₀ →∙ Ω B₁)
  (involution : (g : typ (Ω B₀)) → g ≡ sym g) where

  W : Type
  W = (x : typ A₀) → fst (Ω→ f₁) (fst eA x) ≡ fst eB (fst f₀ x)

  q : W → (v : typ (Fib f₀)) → fst (Ω→ f₁) (fst eA (fst v)) ≡ refl
  q w (x , t) = w x ∙ close eB t

  build : W → typ (Fib f₀) → typ (Ω (Fib f₁))
  build w v = Iso.inv (ΩFibreIso f₁) (fst eA (fst v) , q w v)

  Coherent : W → Type
  Coherent w = PathP (λ i → fst (Ω→ f₁) (snd eA i) ≡ refl)
    (q w (pt (Fib f₀))) (snd (Ω→ f₁))

  ι′ : Ω B₁ →∙ Fib f₁
  ι′ = include f₁ , fst (boundary f₁)

  opaque
    coherent : isConnected 4 (typ B₁) → ∀ w → PT.∥ Coherent w ∥₁
    coherent connected w = Iso.inv Tr.propTruncTrunc1Iso
      (fst (isConnectedPathP 1 {A = D}
        (isConnectedPath 2 (isConnectedPath 3 connected (pt B₁) (pt B₁))
          (fst (Ω→ f₁) refl) refl)
        (q w (pt (Fib f₀))) (snd (Ω→ f₁))))
      where
      D : I → Type
      D i = fst (Ω→ f₁) (snd eA i) ≡ refl

    sign : (g : typ (Ω B₀)) → flipSquare (fst (Ω→ eB) g) ≡ fst (Ω→ eB) g
    sign g = sym (sym≡flipSquare (fst (Ω→ eB) g))
      ∙ sym (reverse eB g) ∙ cong (fst (Ω→ eB)) (sym (involution g))

    commutes : ∀ w → Coherent w → (g : typ (Ω B₀))
      → build w (include f₀ g) ≡ fst (Ω→ ι′) (fst (Ω→ eB) g)
    commutes w c g = cong (λ t → Iso.inv (ΩFibreIso f₁) (fst eA (pt A₀) , t))
      (cong (w (pt A₀) ∙_) (close-action eB (snd f₀) g)
        ∙ assoc (w (pt A₀)) (close eB (snd f₀)) γ)
      ∙ (λ i → Iso.inv (ΩFibreIso f₁) (snd eA i , c i ∙ γ))
      ∙ snd (boundary f₁) γ ∙ cong (fst (Ω→ ι′)) (sign g)
      where
      γ : typ (Ω (Ω B₁))
      γ = fst (Ω→ eB) g
