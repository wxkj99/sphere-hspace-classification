{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.Steenrod.Base where

open import Topology
open import Cubical.Data.Sigma using (ΣPathP; prodIso)
open import Cubical.Data.Bool using (isSetBool)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (0ₖ-⌣ₖ; ⌣ₖ-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ; EM→-charac)
open import LW.Cover
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (⌣RP∞'Equiv)
open import LW.Cube
open import LW.Steenrod.Grading using (⌣ₖ₂; module Graded)

Grade : (X : Line) → (Pts X → ℕ) → ℕ → Type
Grade X n d = ∀ i → n i +' n (opposite X i) ≡ d

private
  opaque
    thin : ∀ X n d → Grade X n d → Thin (PairMask.D X n d)
    thin = onLine (λ X → isPropΠ3 λ n d p → isPropThin {p = PairMask.D X n d}) λ n d p →
      subst (λ k → Thin (PairMask.D B n k)) (p fzero) (ordered₂ n)

  raw : ∀ X n d → Grade X n d → Pts X → Vec X n → K d
  raw X n d p i f = subst K (p i) (⌣ₖ₂ (f i) (f (opposite X i)))

  module _ (n : Pts B → ℕ) (d : ℕ) (p : Grade B n d) where
    erase-cup : ∀ a b (x : K (n fzero)) (y : K (n fone)) →
      subst K (p fzero) (⌣ₖ₂ (a ▷ₖ x) (b ▷ₖ y)) ≡ (a and b) ▷ₖ subst K (p fzero) (⌣ₖ₂ x y)
    erase-cup true true x y = refl
    erase-cup true false x y = cong (subst K (p fzero))
      (⌣ₖ-0ₖ {G'' = ℤ/2Ring} (n fzero) (n fone) x) ∙ subst-EM-0ₖ {G = ℤ/2} (p fzero)
    erase-cup false b x y = cong (subst K (p fzero))
      (0ₖ-⌣ₖ {G'' = ℤ/2Ring} (n fzero) (n fone) (b ▷ₖ y)) ∙ subst-EM-0ₖ {G = ℤ/2} (p fzero)

    β : ∀ i (f : Vec B n) → (d , raw B n d p i f) ≡
      Graded._·ₖ_ (n i , f i) (n (opposite B i) , f (opposite B i))
    β i f = sym (ΣPathP (p i , subst-filler K (p i) (⌣ₖ₂ (f i) (f (opposite B i)))))

  opaque
    reduced : ∀ X i n d (p : Grade X n d) →
      PairMask.D X n d (raw X n d p i) ≡ raw X n d p i
    reduced = onMark λ n d p → snd (PairMask.fixed B n d (raw B n d p fzero)
      (λ m f → erase-cup n d p (m fzero) (m fone) (f fzero) (f fone)))

    swap : ∀ X i n d (p : Grade X n d) → raw X n d p i ≡ raw X n d p (opposite X i)
    swap = onMark λ n d p → funExt λ f → Graded.fiber refl
      (β n d p fzero f ∙ Graded.comm (n fzero , f fzero) (n fone , f fone)
        ∙ sym (β n d p fone f))

    commute : ∀ {d} a b (v : K d) → a ▷ₖ (b ▷ₖ v) ≡ b ▷ₖ (a ▷ₖ v)
    commute true b v = refl
    commute false true v = refl
    commute false false v = refl

module Products (X : Line) (n : Pts X → ℕ) (d : ℕ) (p : Grade X n d) where
  private
    marked : Pts X → Fix (PairMask.D X n d)
    marked i = raw X n d p i , reduced X i n d p

    descend : Fix (PairMask.D X n d)
    descend = choose (Thin.set (thin X n d p)) X marked λ i →
      Thin.ext (thin X n d p) (marked i) (marked (opposite X i)) (swap X i n d p)

  product : Vec X n → K d
  product = fst descend

  before : (Pts X → Bool) → Fix (PairMask.D X n d)
  fst (before m) v = product (λ i → m i ▷ₖ v i)
  snd (before m) = funExt λ v → cong (Sum.σ (power (bit d) X))
    (funExt λ t → cong product (funExt λ i → commute (m i) (t i) (v i)))
    ∙ funExt⁻ (snd descend) (λ i → m i ▷ₖ v i)

  after : Bool → Fix (PairMask.D X n d)
  fst (after b) v = b ▷ₖ product v
  snd (after true) = snd descend
  snd (after false) = funExt λ _ → Sum.unit (power (bit d) X) false (0ₖ d)

open Products public using (product)
open Products using (before; after)

opaque
  graded-β : ∀ n d (p : Grade B n d) (f : Vec B n) → (d , product B n d p f) ≡
    Graded._·ₖ_ (n fzero , f fzero) (n fone , f fone)
  graded-β n d p = β n d p fzero

  private
    pass : ∀ X n d p m → before X n d p m ≡ after X n d p (all X m)
    pass = onLine (λ X → isPropΠ3 λ n d p → isPropΠ λ m →
      Thin.set (thin X n d p) (before X n d p m) (after X n d p (all X m))) λ n d p m →
        Thin.ext (thin B n d p) (before B n d p m) (after B n d p (all B m))
          (funExt λ v → erase-cup n d p (m fzero) (m fone) (v fzero) (v fone))

    off : ∀ X → all X (λ _ → false) ≡ false
    off = onLine (λ X → isSetBool (all X (λ _ → false)) false) refl

  erase : ∀ X n d p (v : Vec X n) (m : Pts X → Bool) →
    product X n d p (λ i → m i ▷ₖ v i) ≡ all X m ▷ₖ product X n d p v
  erase X n d p v m = funExt⁻ (cong fst (pass X n d p m)) v

twice : ℕ → ℕ
twice d = d +' d

opaque
  norm : (X : Line) (d : ℕ) → (Pts X → K d) → K (twice d)
  norm X d = product X (λ _ → d) (twice d) (λ _ → refl)

  mask-norm : ∀ X d (f : Pts X → K d) m →
    norm X d (λ i → m i ▷ₖ f i) ≡ all X m ▷ₖ norm X d f
  mask-norm X d = erase X (λ _ → d) (twice d) (λ _ → refl)

  product-β : ∀ d (g : Pts B → K d) → norm B d g ≡ ⌣ₖ₂ {d} {d} (g fzero) (g fone)
  product-β d g = transportRefl _

  origin : ∀ X d → norm X d (λ _ → 0ₖ d) ≡ 0ₖ (d +' d)
  origin X d = mask-norm X d z (λ _ → false)
    ∙ cong (λ b → _▷ₖ_ {d +' d} b (norm X d z)) (off X)
    where
    z : Pts X → K d
    z _ = 0ₖ d

  axis : ∀ X d i (g : Pts X → K d) → g i ≡ 0ₖ d → norm X d g ≡ 0ₖ (d +' d)
  axis X d = onMark {P = λ Y y → ∀ (g : Pts Y → K d) →
    g y ≡ 0ₖ d → norm Y d g ≡ 0ₖ (d +' d)} (λ g p → product-β d g
      ∙ cong (λ t → ⌣ₖ₂ {d} {d} t (g fone)) p
      ∙ 0ₖ-⌣ₖ {G'' = ℤ/2Ring} d d (g fone)) X

lineCup : ∀ n → Line → K n → K (suc n)
lineCup zero = ⌣ₖ₂ {1} {0}
lineCup (suc n) = ⌣ₖ₂ {1} {suc n}

line-base : ∀ n x → lineCup n B x ≡ 0ₖ (suc n)
line-base zero = 0ₖ-⌣ₖ {G'' = ℤ/2Ring} 1 zero
line-base (suc n) = 0ₖ-⌣ₖ {G'' = ℤ/2Ring} 1 (suc n)

line-zero : ∀ n t → lineCup n t (0ₖ n) ≡ 0ₖ (suc n)
line-zero zero = ⌣ₖ-0ₖ {G'' = ℤ/2Ring} 1 zero
line-zero (suc n) = ⌣ₖ-0ₖ {G'' = ℤ/2Ring} 1 (suc n)

lineEquiv : ∀ n → (Line → K n) ≃ (K∙ 1 →∙ K∙ (suc n))
fst (fst (lineEquiv n) f) t = lineCup n t (f t)
snd (fst (lineEquiv n) f) = line-base n (f B)
snd (lineEquiv zero) = snd (⌣RP∞'Equiv zero)
snd (lineEquiv (suc n)) = snd (⌣RP∞'Equiv (suc n))

-- Successive division by the line class reads the coefficient in output degree d.
stepRP : ∀ n → Iso (Line → K (suc n)) ((Line → K n) × K (suc n))
stepRP n = compIso (EM→-charac {A = EM∙ ℤ/2 1} (suc n))
  (prodIso (equivToIso (invEquiv (lineEquiv n))) idIso)

opaque
  digit : ∀ N d → (Line → K N) → K d
  digit N d f with discreteℕ N d
  ... | yes e = subst K e (f B)
  digit zero d f | no _ = 0ₖ d
  digit (suc N) d f | no _ = digit N d (fst (Iso.fun (stepRP N) f))

  top-digit : ∀ n f → digit n n f ≡ f B
  top-digit n f with discreteℕ n n
  ... | yes e = cong (λ p → subst K p (f B)) (isSetℕ _ _ e refl) ∙ transportRefl (f B)
  ... | no ne = Empty.rec (ne refl)

  next-digit : ∀ n d → d ≤ n → ∀ f → digit (suc n) d f ≡ digit n d (fst (Iso.fun (stepRP n) f))
  next-digit n d p f with discreteℕ (suc n) d
  ... | yes e = Empty.rec (<-irrefl (≤-trans (≤-reflexive e) p))
  ... | no _ = refl

  high-digit : ∀ n d → ¬ (d ≤ n) → ∀ f → digit n d f ≡ 0ₖ d
  high-digit n d h f with discreteℕ n d
  ... | yes e = Empty.rec (h (≤-reflexive (sym e)))
  high-digit zero d h f | no _ = refl
  high-digit (suc n) d h f | no _ = high-digit n d (λ p → h (≤-suc p)) (fst (Iso.fun (stepRP n) f))

component : ∀ n d → K n → K d
component n d x = digit (n +' n) d (λ u → norm u n (λ _ → x))
