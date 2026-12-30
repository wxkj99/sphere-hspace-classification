{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.Lattice.Table where

open import Cubical.Foundations.Prelude using (SSet; ℓ-zero)
open import Sphere.Lattice.Sum

private variable n : Dim

private
  tab : ∀ {A : SSet ℓ-zero} m → (Ix m → A) → Vec A m
  tab zeroD f = tt
  tab (sucD m) f = f first ,ᵇ tab m (λ i → f (next i))

  checked : ∀ {A : SSet ℓ-zero} m (f g : Ix m → A)
    → tab m f ≐ tab m g → ∀ i → f i ≐ g i
  checked (sucD m) f g p first = ap head p
  checked (sucD m) f g p (next i) =
    checked m (λ j → f (next j)) (λ j → g (next j)) (ap tail p) i

real : N → Vector (sucD n)
real {n} r = (plus ,ᵇ r) ∷ blank n

Rows : Dim → SSet ℓ-zero
Rows n = Vec (Vec (Axis (sucD n)) (sucD n)) n

turn : Bit → Axis n → Axis n
turn b (t ,ᵇ i) = b * t ,ᵇ i

module Table (n : Dim) (R : Rows n) where
  d = sucD n
  V = Vector d
  T = Axis d

  table-at : Ix n → Ix d → T
  table-at i j = lookup {A = T} (lookup {A = Vec T d} R i) j

  base : Ix d → T → T
  base first t = t
  base (next i) (c ,ᵇ j) = head (table-at i j) * c ,ᵇ tail (table-at i j)

  inv : Ix d → T → T
  inv first t = t
  inv (next i) t = revAxis (base (next i) t)

  A B : Ix d → Bit → T → T
  A i b t = turn b (base i t)
  B i b t = turn b (inv i t)

  private
    commute : ∀ a b (t : T) → turn a (turn b t) ≐ turn b (turn a t)
    commute plus b t = rfl
    commute minus plus t = rfl
    commute minus minus t = rfl

    cancel : ∀ a (t : T) → t ≐ turn a (turn a t)
    cancel plus t = rfl
    cancel minus (plus ,ᵇ k) = rfl
    cancel minus (minus ,ᵇ k) = rfl

    through : ∀ i b t → base i (turn b t) ≐ turn b (base i t)
    through first b t = rfl
    through (next i) plus t = rfl
    through (next i) minus (c ,ᵇ j) with table-at i j
    ... | plus ,ᵇ k = rfl
    ... | minus ,ᵇ k = rfl

  opposite : ∀ i b t → B i b (revAxis t) ≐ revAxis (B i b t)
  opposite first b t = commute b minus t
  opposite (next i) b t = ap (λ y → turn b (revAxis y)) (through (next i) minus t)
    ⨟ commute b minus _

  mul : V → V → T → N
  mul x y t = total d λ i → read y (A i (head (x i)) t) ⊗ tail (x i)

  private
    branch : ∀ {m} → Ix m → Ix m → T → T → T
    branch first first a b = a
    branch first (next _) a b = b
    branch (next _) first a b = b
    branch (next i) (next j) a b = branch i j a b

    split : ∀ {m} (r j : Ix m) x y → (r ≐ j) ⊎ (branch r j x y ≐ y)
    split first first x y = inl rfl
    split first (next j) x y = inr rfl
    split (next r) first x y = inr rfl
    split (next r) (next j) x y with split r j x y
    ... | inl p = inl (ap next p)
    ... | inr q = inr q

    -- Reversing the output sign interchanges the two off-diagonal entries.
    test : Bit → Ix d → Ix d → Ix d → T
    test plus i j k = base j (inv i (plus ,ᵇ k))
    test minus i j k = branch i j (plus ,ᵇ k) (base i (inv j (minus ,ᵇ k)))

    cells : Bit → Ix d → Ix d → Vec T d
    cells h i j = tab d (test h i j)
    rows : Bit → Ix d → Vec (Vec T d) d
    rows h i = tab d (cells h i)
    code : Bit → Vec (Vec (Vec T d) d) d
    code h = tab d (rows h)

    pick : Bit → N → V → Bit → Ix d → N
    pick plus m y b i = mul y (real m) (b ,ᵇ i)
    pick minus m y b i = slot ((head (y i) * b) * plus) m ⊗ tail (y i) ⊕ z

  record Certificate : SSet ℓ-zero where
    constructor valid
    field
      checked-code : code plus ≐ code minus
      checked-unit : ∀ r x b → tab d (pick plus r x b) ≐ tab d (pick minus r x b)

    scalar : ∀ m y i b → card (mul y (real m) (b ,ᵇ i)) ≡ card (slot ((head (y i) * b) * plus) m) · mag (y i)
    scalar m y i b = read-cong card
      (checked d (pick plus m y b) (pick minus m y b) (checked-unit m y b) i) ∙ +-zero _

    private
      rule : ∀ i j k → test plus i j k ≐ test minus i j k
      rule i j = checked d (test plus i j) (test minus i j)
        (checked d (cells plus i) (cells minus i)
          (checked d (rows plus) (rows minus) checked-code i) j)

      positive : ∀ i a k → A i a (B i a (plus ,ᵇ k)) ≐ (plus ,ᵇ k)
      positive i a k = ap (turn a) (through i a _)
        ⨟ rev (cancel a _) ⨟ rule i i k ⨟ equal i _ _
        where
        equal : ∀ {m} (j : Ix m) x y → branch j j x y ≐ x
        equal first x y = rfl
        equal (next j) x y = equal j x y

      forward : ∀ i j a b k → (i ≐ j) ⊎ (A j b (B i a (plus ,ᵇ k)) ≐ A i a (B j b (minus ,ᵇ k)))
      forward i j a b k with split i j (plus ,ᵇ k) (base i (inv j (minus ,ᵇ k)))
      ... | inl p = inl p
      ... | inr q = inr (ap (turn b) (through j a _)
        ⨟ ap (λ u → turn b (turn a u)) (rule i j k ⨟ q)
        ⨟ commute b a _ ⨟ rev (ap (turn a) (through i b _)))

    diagonal : ∀ i a t → A i a (B i a t) ≐ t
    diagonal i a (plus ,ᵇ k) = positive i a k
    diagonal i a (minus ,ᵇ k) = ap (A i a) (opposite i a (plus ,ᵇ k))
      ⨟ ap (turn a) (through i minus _) ⨟ commute a minus _ ⨟ ap revAxis (positive i a k)

    skew : ∀ i j a b t → (i ≐ j) ⊎ (A j b (B i a t) ≐ A i a (B j b (revAxis t)))
    skew i j a b (plus ,ᵇ k) = forward i j a b k
    skew i j a b (minus ,ᵇ k) with forward j i b a k
    ... | inl p = inl (rev p)
    ... | inr q = inr (rev q)
