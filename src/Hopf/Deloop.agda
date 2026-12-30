{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Deloop where

open import Topology
open ST
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ; +ₕ-syntax)
open import Cohomology using (H)
open import Sphere.Suspension using (σ; σ-reflect)
open import LW.CohBase using (pullH; cupH)
open import LW.Division using (value)
open import Hopf.Projective.Powers using (times)
open import Hopf.Deloop.Base
import Hopf.Deloop.Projective as P
open import Hopf.Pair.Sphere using (generator; sphere)

private
  variable X : Type

monomial : ∀ i n → H n (K 1 × X) → H (i +' n) (K 1 × X)
monomial i n a = subst (λ j → H j _) (sym (+'≡+ i n)) (times i n a)

module Stable (d : ℕ) (pos : 2 ≤ d) (θ : K (suc d) → K (suc d + d)) where
  A = d +' d
  N = d +' A

  Van : H d X → Type
  Van x = post (suc d) (suc d + d) θ (σ d x) ≡ 0ₕ (suc d + d)

  private
    p : d + d ≡ A
    p = sym (+'≡+ d d)
    q : d + (d + d) ≡ N
    q i = +'≡+ d (p i) (~ i)
    L = tower d d θ
    F = down (d + d) (d + (d + d)) (fst L)
    lo : 1 ≤ d
    lo = ≤-trans (≤-suc ≤-refl) pos

    read : H d X → H (d + d) X
    read = post d (d + d) (loops d d (d + d) (fst F))

    compare : (x : H d X) → post (suc d) (suc d + d) θ (σ d x)
      ≡ σ (d + d) (read x)
    compare x = Loop.susp d (d + d) θ x ∙ cong (σ (d + d))
      (ST.elim {B = λ a → Loop.read d (d + d) θ a ≡ read a}
        (λ _ → isSetPathImplicit) (λ f → cong (pullH (d + d) f) (sym (snd L))) x)

    vanish : X → (x : H d X) → Van x → read x ≡ 0ₕ (d + d)
    vanish z x v = σ-reflect (d + d) (≤-trans lo ≤SumRight) z _ (sym (compare x) ∙ v)

  opaque
    Θ : Map A N
    Θ = subst2 Map p q F
    private
      T : PathP (λ i → Map (p i) (q i)) F Θ
      T = subst2-filler Map p q F

  op : H A X → H N X
  op = post A N (fst Θ)

  opaque
    add : (x y : H A X) → op (x +[ A ]ₕ y) ≡ op x +[ N ]ₕ op y
    add {X} = transport (λ i → (x y : H (p i) X) →
        let f = post (p i) (q i) (fst (T i))
        in f (x +[ p i ]ₕ y) ≡ f x +[ q i ]ₕ f y)
      (ST.elim2 (λ _ _ → isSetPathImplicit) λ f g →
        Loop.add (d + d) (d + (d + d)) (fst L) ∣ f ∣₂ ∣ g ∣₂)

    leading : X → (x : H d X) → Van x → (w : H A (K 1 × X))
      → op (monomial d d (pullH d snd x)) ≡ monomial d A w → value A w ≡ 0ₕ A
    leading {X} z x v = transport (λ i → (w : H (p i) (K 1 × X)) →
      post (p i) (q i) (fst (T i))
        (subst-filler (λ j → H j (K 1 × X)) p (times d d (pullH d snd x)) i)
      ≡ subst-filler (λ j → H j (K 1 × X)) (λ r → +'≡+ d (p i) (~ r)) (times d (p i) w) i
      → value (p i) w ≡ 0ₕ (p i))
      (λ w e → P.leading d d (d + d) F x w e ∙ vanish z x v)

    sphere-zero : (s : H d (S₊ d)) → s ≡ generator d → X → (x : H d X) → Van x
      → op (cupH d d (pullH d fst s) (pullH d snd x)) ≡ 0ₕ N
    sphere-zero s e z x v = fst (sphere d lo F Θ T s e x) (vanish z x v)

    sphere-detect : (s : H d (S₊ d)) → s ≡ generator d → (x : H d X)
      → op (cupH d d (pullH d fst s) (pullH d snd x)) ≡ 0ₕ N → Van x
    sphere-detect s e x a = compare x ∙ cong (σ (d + d)) (snd (sphere d lo F Θ T s e x) a)
      ∙ cong ∣_∣₂ (funExt λ where
        north → refl
        south → refl
        (merid _ i) j → EM→ΩEM+1-0ₖ (d + d) j i)
