{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.TaggedLaws where

-- Row and column products are fixed points, so it suffices to compare them on ordered fibers.
open import Topology
open import Cubical.Data.Bool using (isSetBool; and-assoc; and-comm)
open import Cubical.Algebra.AbGroup.Base using (move4)
open import LW.Cover
open import LW.Steenrod.Grading using (⌣ₖ₂; module Graded)
open import LW.Cube
open import LW.Steenrod.Base
open import LW.CohBase using (H; cupH; pullH; T)

opaque
  exchange : ∀ X Y (m : Pts X → Pts Y → Bool) →
    all Y (λ y → all X (λ x → m x y)) ≡ all X (λ x → all Y (m x))
  exchange = onTwo (λ X Y → isPropΠ λ m →
    isSetBool (all Y (λ y → all X (λ x → m x y))) (all X (λ x → all Y (m x))))
    λ m → move4 (m fzero fzero) (m fone fzero) (m fzero fone) (m fone fone)
      _and_ and-assoc and-comm

Cartan-degree : ∀ n m → (n +' n) +' (m +' m) ≡ (n +' m) +' (n +' m)
Cartan-degree n m = move4 n n m m _+'_ +'-assoc +'-comm

private
  module _ (X Y : Line) (n : Pts Y → ℕ) (d : ℕ)
    (p : Grade Y n d) (q : Grade Y (λ j → twice (n j)) (twice d)) where
    table = Pts X → Vec Y n
    module Grid = GridMask X Y n (twice d)
    μ = product Y n d p
    ν = product Y (λ j → twice (n j)) (twice d) q

    rows : Fix Grid.D
    rows = Grid.fixed (λ f → norm X d (λ i → μ (f i))) λ m f →
      cong (norm X d) (funExt λ i → erase Y n d p (f i) (m i))
      ∙ mask-norm X d (λ i → μ (f i)) (λ i → all Y (m i))

    read : table → (j : Pts Y) → K (twice (n j))
    read f j = norm X (n j) (λ i → f i j)

    columns : Fix Grid.D
    columns = Grid.fixed (λ f → ν (read f)) λ m f →
      cong ν (funExt λ j → mask-norm X (n j) (λ i → f i j) (λ i → m i j))
      ∙ erase Y (λ j → twice (n j)) (twice d) q (read f) (λ j → all X (λ i → m i j))
      ∙ cong (λ b → _▷ₖ_ {twice d} b (ν (read f))) (exchange X Y m)

  opaque
    thin : ∀ X Y n d → Grade Y n d → Thin (GridMask.D X Y n (twice d))
    thin = onTwo (λ X Y → isPropΠ3 λ n d p →
      isPropThin {p = GridMask.D X Y n (twice d)}) λ n d p →
        subst (λ k → Thin (GridMask.D B B n (twice k))) (p fzero) (ordered₄ n)

    square-β : ∀ d g → (twice d , norm B d g) ≡ Graded._·ₖ_ (d , g fzero) (d , g fone)
    square-β d g = cong (twice d ,_) (product-β d g)

    ordered : ∀ n d p q → rows B B n d p q ≡ columns B B n d p q
    ordered n d p q = Thin.ext (thin B B n d p) (rows B B n d p q) (columns B B n d p q)
      (funExt λ f → Graded.fiber refl
        (square-β d (λ i → product B n d p (f i))
        ∙ cong₂ Graded._·ₖ_ (graded-β n d p (f fzero)) (graded-β n d p (f fone))
        ∙ move4 (n fzero , f fzero fzero) (n fone , f fzero fone)
            (n fzero , f fone fzero) (n fone , f fone fone) Graded._·ₖ_ Graded.assoc Graded.comm
        ∙ sym (graded-β (λ j → twice (n j)) (twice d) q (read B B n d p q f)
          ∙ cong₂ Graded._·ₖ_ (square-β (n fzero) (λ i → f i fzero))
            (square-β (n fone) (λ i → f i fone)))))

    same : ∀ X Y n d p q → rows X Y n d p q ≡ columns X Y n d p q
    same = onTwo (λ X Y → isPropΠ4 λ n d p q →
      Thin.set (thin X Y n d p) (rows X Y n d p q) (columns X Y n d p q)) ordered

  RP = K 1
  variable ℓ : Level

swapRP : {W : Type ℓ} → RP × (RP × W) → RP × (RP × W)
swapRP (u , v , w) = v , u , w

opaque
  T-Cartan : (n m : ℕ) {W : Type ℓ} (y : H n W) (z : H m W)
    → T (n +' m) (cupH n m y z)
      ≡ subst (λ d → H d (RP × W)) (Cartan-degree n m)
          (cupH (n +' n) (m +' m) (T n y) (T m z))
  T-Cartan n m {W} = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g →
    sym (fromPathP {A = λ i → H (Cartan-degree n m i) (RP × W)}
      (λ i → ST.∣ (λ uw → toPathP {A = λ j → K (Cartan-degree n m j)} (sym
        (cong (norm (fst uw) (n +' m)) (funExt λ _ → sym (transportRefl (⌣ₖ₂ (f (snd uw)) (g (snd uw)))))
          ∙ funExt⁻ (cong fst (same (fst uw) B l (n +' m) p q))
            (λ _ → ℤ/2-elim {A = λ j → K (l j)} (f (snd uw)) (g (snd uw))))) i) ∣₂))
    where
    l : Pts B → ℕ
    l = ℤ/2-elim n m
    p : Grade B l (n +' m)
    p = ℤ/2-elim refl (+'-comm _ _)
    q : Grade B (λ j → twice (l j)) (twice (n +' m))
    q = ℤ/2-elim (Cartan-degree n m) (+'-comm _ _ ∙ Cartan-degree n m)

opaque
  unfolding norm
  T-iterate : (n : ℕ) {W : Type ℓ} (y : H n W)
    → T (n +' n) (T n y)
      ≡ pullH ((n +' n) +' (n +' n)) swapRP (T (n +' n) (T n y))
  T-iterate n {W} = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ uvw →
    funExt⁻ (cong fst (same (fst uvw) (fst (snd uvw)) (λ _ → n) (twice n)
      (λ _ → refl) (λ _ → refl))) (λ _ _ → f (snd (snd uvw))))
