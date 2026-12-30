{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.LoopProduct where

open import Hopf.Projective.Base
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (ΩEM+1→EM-gen; ΩEM+1-gen→EM-0ₖ)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as C

dec : ∀ n {x : K (suc n)} → x ≡ x → K n
dec n {x} = ΩEM+1→EM-gen n x

dec-enc : ∀ n x → dec n (Iso.fun (enc n) x) ≡ x
dec-enc n x = ΩEM+1-gen→EM-0ₖ n _ ∙ Iso.ret (enc n) x

enc-dec : ∀ n p → Iso.fun (enc n) (dec n p) ≡ p
enc-dec n p = cong (Iso.fun (enc n)) (ΩEM+1-gen→EM-0ₖ n p) ∙ Iso.sec (enc n) p

cup : ∀ t r → K t → K r → K (t +' r)
cup t r = C._⌣ₖ_ {G'' = ℤ/2Ring} {t} {r}

δ : ∀ h → K (suc h) → K (suc h) → K (suc (suc (h + h)))
δ h = cup (suc h) (suc h)

pairing : ∀ h → K h → K (suc h) → K (suc (h + h))
pairing zero = cup 0 1
pairing (suc h) = cup (suc h) (suc (suc h))

endpoint : ∀ h {x : K (suc h)} → O (suc h) ≡ x → ∀ y → δ h x y ≡ O (suc (suc (h + h)))
endpoint zero e y = cong (λ x → δ zero x y) (sym e)
endpoint (suc k) e y = cong (λ x → δ (suc k) x y) (sym e)

opaque
  slide : ∀ h {x : K (suc h)} (e : O (suc h) ≡ x) (p : x ≡ x) {u v} (q : u ≡ v)
    → sym (endpoint h e u) ∙ cong₂ (δ h) p q ∙ endpoint h e v
      ≡ Iso.fun (enc (suc (h + h))) (pairing h (dec h p) u)
  slide h e p {u} q = J (λ v q → sym (endpoint h e u) ∙ cong₂ (δ h) p q ∙ endpoint h e v
      ≡ Iso.fun (enc m) (pairing h (dec h p) u))
    (J (λ x a → ∀ (w : x ≡ x) → sym (endpoint h a u) ∙ cong (λ t → δ h t u) w ∙ endpoint h a u
      ≡ Iso.fun (enc m) (pairing h (dec h w) u)) (core h u) e p) q
    where
    m : ℕ
    m = suc (h + h)
    core : ∀ k u (w : Loop (suc k)) → sym (endpoint k refl u) ∙ cong (λ t → δ k t u) w ∙ endpoint k refl u
      ≡ Iso.fun (enc (suc (k + k))) (pairing k (dec k w) u)
    core zero u w = sym (lUnit _) ∙ sym (rUnit _)
      ∙ cong (cong (λ t → δ zero t u)) (sym (enc-dec zero w))
      ∙ sym (C.EM→ΩEM+1-distr⌣ₖ0n {G'' = ℤ/2Ring} 0 (dec zero w) u)
    core (suc k) u w = sym (lUnit _) ∙ sym (rUnit _)
      ∙ cong (cong (λ t → δ (suc k) t u)) (sym (enc-dec (suc k) w))
      ∙ sym (C.EM→ΩEM+1-distr⌣ₖ {G'' = ℤ/2Ring} k (suc k) (dec (suc k) w) u)
