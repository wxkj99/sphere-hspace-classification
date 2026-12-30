{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Triple.Extension where

-- On ΣF each fiber path supplies a meridian, so the nullhomotopy need not be pointed.
open import Topology
open import Hopf.PrimaryFiber
open import Hopf.Squares using (zeroH; plus; pull-add)
open import Sphere.Suspension using (σ; σ-pull; σ-add; σ-zero; σ-reflect; susp)

module At (j m : ℕ) where
  evaluation : Susp (ΩB j m) → B j m
  evaluation = suspFun↑ (b₀ j m) (λ p → p)

  Face : ∀ n → H n (F j m) → H (suc n) (B j m) → Type
  Face n η b = σ n (restrict j m n η) ≡ pull (suc n) evaluation b

  module _ (r : ℕ) where
    private
      n = suc r

    Witness : H (suc n) (B j m) → Type
    Witness b = Σ[ η ∈ H n (F j m) ] Face n η b

    opaque
      empty-face : Face n (zeroH n) (zeroH (suc n))
      empty-face = σ-zero n zero-<suc refl

      add : ∀ η ν b c → Face n η b → Face n ν c
        → Face n (plus n η ν) (plus (suc n) b c)
      add η ν b c p q = cong (σ n) (pull-add n (ell j m) η ν)
        ∙ σ-add n zero-<suc refl _ _ ∙ cong₂ (plus (suc n)) p q ∙ sym (pull-add _ evaluation b c)

      kill : ∀ η b → Face n η b → b ≡ zeroH (suc n) → restrict j m n η ≡ zeroH n
      kill η b p q = σ-reflect n zero-<suc refl _ (p ∙ cong (pull (suc n) evaluation) q)

    private
      module Representative (f : B j m → K (suc n))
        (h : (x : K m) → f (primary j m x) ≡ 0ₖ {G = ℤ/2} (suc n)) where

        cone : Susp (F j m) → K (suc n)
        cone north = 0ₖ (suc n)
        cone south = f (b₀ j m)
        cone (merid (x , p) i) = (sym (h x) ∙ cong f p) i

        private
          x₀ = 0ₖ {G = ℤ/2} m
          p₀ = primary₀ j m
          mid : Susp (ΩB j m) → K (suc n)
          mid north = f (primary j m x₀)
          mid south = f (b₀ j m)
          mid (merid γ i) = f ((p₀ ∙ γ) i)

          first : (λ z → cone (suspFun (ell j m) z)) ≡ mid
          first i north = h x₀ (~ i)
          first i south = f (b₀ j m)
          first i (merid γ t) = compPath-filler' (sym (h x₀)) (cong f (p₀ ∙ γ)) (~ i) t

          second : mid ≡ (λ z → f (evaluation z))
          second i north = f (p₀ i)
          second i south = f (b₀ j m)
          second i (merid γ t) = f (compPath-filler' p₀ γ (~ i) t)

        lift-class : Witness ST.∣ f ∣₂
        lift-class = η , (σ-pull n (ell j m) η
          ∙ cong (pull (suc n) (suspFun (ell j m))) (Iso.sec S ST.∣ cone ∣₂)
          ∙ cong ST.∣_∣₂ (first ∙ second))
          where
          S = susp r (f₀ j m)
          η = Iso.inv S ST.∣ cone ∣₂

    opaque
      realize : (β : H (suc n) (B j m)) → pull (suc n) (primary j m) β ≡ zeroH (suc n)
        → PT.∥ Witness β ∥₁
      realize = ST.elim (λ _ → isProp→isSet (λ u v i a → PT.squash₁ (u a) (v a) i))
        λ f vanishes → PT.map (λ path → Representative.lift-class f (funExt⁻ path))
          (Iso.fun ST.PathIdTrunc₀Iso vanishes)
