module Hopf.CriticalLoopMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc)
open import Cubical.Foundations.Path using (flipSquare; sym≡flipSquare)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; typ; pt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP; isConnectedSubtr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; isConnectedEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
open import Hopf.CriticalEvaluationCore using (K; H; pull; ι; s; F; f₀; B; b₀; primary; primary₀; ΩB; ell)
open import Hopf.CriticalEvaluationFiber using (LoopMap; Space; τ-ι)
open import Hopf.CriticalLoopBoundary using (close; close-action; reverse; boundary)
open import Hopf.LoopingAction using (τ-pointed; τ-square)
open import Hopf.FiniteLifts using (finite-choice)
open import Hopf.Dimensions using (pow2; pow2-positive)
import Hopf.RawCompatibility as RC
import Hopf.AdemPresentation as A

private
  loopK = Iso-EM-ΩEM+1 {G = ℤ/2}
  enc : ∀ n → K n → typ (Ω (EM∙ ℤ/2 (suc n)))
  enc n = Iso.fun (loopK n)
  at-zero : ∀ n → enc n (0ₖ {G = ℤ/2} n) ≡ refl
  at-zero = EM→ΩEM+1-0ₖ {G = ℤ/2}

  Cmp : ∀ m r → Type
  Cmp m r = (x : K m) → fst (Ω→ (s r (suc m))) (enc m x) ≡ enc (m + r) (fst (s r m) x)

  compare : ∀ m r → PT.∥ Cmp m r ∥₁
  compare m r = PT.map (λ h x → sym (Iso.sec (loopK d) (fst (Ω→ big) (enc m x))) ∙ cong (enc d) (funExt⁻ h x))
    (Iso.fun ST.PathIdTrunc₀Iso
      (cong (pull d (enc m)) (sym (τ-pointed Y d big) ∙ τ-square Y m r (ι (suc m))
          ∙ cong (RC.eval m (A.sq r)) (τ-ι m))
        ∙ cong ST.∣_∣₂ (funExt λ x → cong (fst (s r m)) (Iso.ret (loopK m) x))))
    where d = m + r; big = s r (suc m); Y = EM∙ ℤ/2 (suc m)

  low : ∀ {T : Type} {n N} → n ≤ N → isConnected N T → isConnected n T
  low {T} {n} (k , p) c = isConnectedSubtr n k (subst (λ i → isConnected i T) (sym p) c)

module At (j m : ℕ) where
  X : Pointed₀
  X = B j m , b₀ j m
  Y : Pointed₀
  Y = B j (suc m) , b₀ j (suc m)

  E : X →∙ Ω Y
  E .fst y i l h = enc (m + pow2 l) (y l h) i
  E .snd k i l h = at-zero (m + pow2 l) k i

  private
    a : EM∙ ℤ/2 (suc m) →∙ Y
    a = primary j (suc m) , primary₀ j (suc m)

    W = (x : K m) → fst (Ω→ a) (enc m x) ≡ fst E (primary j m x)
    witnesses : PT.∥ W ∥₁
    witnesses = PT.map (λ hs x k i l h → hs l h x k i)
      (finite-choice j (λ l → Cmp m (pow2 l)) (λ l _ → compare m (pow2 l)))

    q : W → (v : F j m) → fst (Ω→ a) (enc m (fst v)) ≡ refl
    q w (x , t) = w x ∙ close E t

    build : W → LoopMap j m
    build w .LoopMap.map v = Iso.inv (ΩFibreIso a) (enc m (fst v) , q w v)
    build w .LoopMap.base-loop v = refl

    -- Only the value of the square homotopy at zero needs a coherence.
    -- Each such filler is merely inhabited by connectivity of K_(m+r+1).
    Coherent : W → Type
    Coherent w = PathP (λ i → fst (Ω→ a) (at-zero m i) ≡ refl) (q w (f₀ j m)) (snd (Ω→ a))
    coherent : 1 ≤ m → ∀ w → PT.∥ Coherent w ∥₁
    coherent pos w = PT.map (λ hs i k r l h → hs l h h i k r) (finite-choice j Cell each)
      where
      Cell : ℕ → Type
      Cell l = (h : l ≤ j) → PathP (λ i → fst (Ω→ (s (pow2 l) (suc m))) (at-zero m i) ≡ refl)
        (λ k r → q w (f₀ j m) k r l h) (snd (Ω→ (s (pow2 l) (suc m))))
      each : ∀ l → l ≤ j → PT.∥ Cell l ∥₁
      each l h = PT.map (λ p b → subst (λ b → PathP D (λ k r → q w (f₀ j m) k r l b)
          (snd (Ω→ s′))) (isProp≤ h b) p)
        (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPathP 1 {A = D}
          (isConnectedPath 2 (isConnectedPath 3 con _ _) _ _) _ _)))
        where
        s′ = s (pow2 l) (suc m)
        D : I → Type
        D i = fst (Ω→ s′) (at-zero m i) ≡ refl
        con : isConnected 4 (K (suc (m + pow2 l)))
        con = low (suc-≤-suc (suc-≤-suc (≤-+-≤ pos (pow2-positive l)))) (isConnectedEM {G' = ℤ/2} _)

    sign : (g : ΩB j m) → flipSquare (fst (Ω→ E) g) ≡ fst (Ω→ E) g
    sign g = sym (sym≡flipSquare (fst (Ω→ E) g)) ∙ sym (reverse E g) ∙ cong (fst (Ω→ E)) (sym inv)
      where
      inv : g ≡ sym g
      inv i k l h = symConst-ℤ/2 (m + pow2 l) _ (λ r → g r l h) i k

  ι′ : Ω Y →∙ Space j (suc m)
  ι′ = ell j (suc m) , fst (boundary a)

  Compatible : LoopMap j m → Type
  Compatible e = (g : ΩB j m) → LoopMap.map e (ell j m g) ≡ fst (Ω→ ι′) (fst (Ω→ E) g)

  private
    commutes : ∀ w → Coherent w → Compatible (build w)
    commutes w c g = cong (λ t → Iso.inv (ΩFibreIso a) (enc m z , t))
      (cong (w z ∙_) (close-action E (primary₀ j m) g) ∙ assoc (w z) (close E (primary₀ j m)) γ)
      ∙ (λ i → Iso.inv (ΩFibreIso a) (at-zero m i , c i ∙ γ))
      ∙ snd (boundary a) γ ∙ cong (fst (Ω→ ι′)) (sign g)
      where z = 0ₖ {G = ℤ/2} m; γ = fst (Ω→ E) g

  opaque
    compatible-map : 1 ≤ m → PT.∥ Σ (LoopMap j m) Compatible ∥₁
    compatible-map pos = PT.rec PT.squash₁ (λ w → PT.map (λ c → build w , commutes w c) (coherent pos w)) witnesses
