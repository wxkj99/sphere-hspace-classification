{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}
module Sphere.Lattice.Samples where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Interpolate using (interpolateI)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Sphere.Lattice.Sum hiding (mix)

color : Bit → I
color plus = i0
color minus = i1

ends : ∀ b i → i ≐ᴵ color b → IsOne (~ i ∨ i)
ends plus .i0 rflᴵ = 1=1
ends minus .i1 rflᴵ = 1=1

agree : ∀ i {x y b} → x ≐ᴵ b → y ≐ᴵ b → interpolateI i x y ≐ᴵ b
agree i rflᴵ rflᴵ = rflᴵ

-- Growing the interval at both ends makes restriction to the inner interval a projection.
dim : N → Dim
dim z = zeroD
dim (s n) = sucD (dim n)

Layers : N → SSet ℓ-zero
Layers n = (U → I) ×ᵇ Vec (Bit → I) (dim n)

Cell : N → SSet ℓ-zero
Cell n = Layers n → I

tip : ∀ n → Bit → Cell n
tip z b f = head f tt
tip (s _) b f = head (tail f) b

embed : ∀ n → Cell n → Cell (s n)
embed n x f = x (head f ,ᵇ tail (tail f))

mid : ∀ n → Cell n
mid n f = head f tt

mix : ∀ {n} → I → Cell n → Cell n → Cell n
mix i x y f = interpolateI i (x f) (y f)

edge : ∀ n → Bit → I → Cell (s n)
edge n b i = mix i (embed n (tip n b)) (tip (s n) b)

-- Fine covers the inner interval and its two outer edges.
Fine : ∀ n → Cell n → SSet ℓ-zero
Fine z x = (P : Cell z → I) → IsOne (P (mid z)) → IsOne (P x)
Fine (s n) x = (P : Cell (s n) → I)
  → ((y : Cell n) → Fine n y → IsOne (P (embed n y)))
  → (∀ b i → IsOne (P (edge n b i))) → IsOne (P x)

central : ∀ n → Fine n (mid n)
central z P u = u
central (s n) P u v = u _ (central n)

end : ∀ n b → Fine n (tip n b)
end z b = central z
end (s n) b P u v = v b i1

private
  clip : ∀ n → Cell (s n) → Cell n
  clip n x f = x (head f ,ᵇ (λ b → tip n b f) ,ᵇ tail f)

  closed : ∀ n x → Fine (s n) x → Fine n (clip n x)
  closed z x h P u = h (λ y → P (clip z y)) (λ y q → q P u) (λ _ _ → u)
  closed (s n) x h P u v = h (λ y → P (clip (s n) y))
    (λ y q → q P u v) (λ b _ → v b i1)

  slide : ∀ n → I → Cell (s n) → Cell (s n)
  slide n i x = mix i x (embed n (clip n x))

  sliding : ∀ n i x → Fine (s n) x → Fine (s n) (slide n i x)
  sliding n i x h P u v = h (λ y → P (slide n i y)) u (λ b j → v b (~ i ∧ j))

  Travel : N → Type → SSet ℓ-zero
  Travel n A = (x : Cell n) → Fine n x → A

  contract : ∀ {A} n (f : Travel n A) x h → f x h ≡ f (mid n) (central n)
  contract z f x h i = f (mix i x (mid z)) (λ P u → h (λ y → P (mix i y (mid z))) u)
  contract (s n) f x h = (λ i → f (slide n i x) (sliding n i x h))
    ∙ contract n (λ y p → f (embed n y) (λ P u v → u y p)) (clip n x) (closed n x h)

  path-fixed : ∀ {A : Type} n (a : A) x h → contract n (λ _ _ → a) x h ≡ refl
  path-fixed z a x h = refl
  path-fixed (s n) a x h =
    cong (refl ∙_) (path-fixed n a (clip n x) (closed n x h)) ∙ sym (lUnit refl)

  coarse : ∀ n → Layers n
  coarse n = (λ _ → i0) ,ᵇ repeat (dim n) color

  line : ∀ {A} n (f : Travel n A) → f (tip n plus) (end n plus) ≡ f (tip n minus) (end n minus)
  line z f = refl
  line (s n) f =
    (λ i → f (edge n plus (~ i)) (λ P u v → v plus (~ i)))
    ∙ line n (λ x h → f (embed n x) (λ P u v → u x h))
    ∙ (λ i → f (edge n minus i) (λ P u v → v minus i))

  line-coarse : ∀ {A : Type} n (f : I → A)
    → line (s n) (λ x _ → f (x (coarse (s n)))) ≡ (λ i → f i)
  line-coarse z f = sym (lUnit _) ∙ sym (lUnit _)
  line-coarse (s n) f = sym (lUnit _) ∙ sym (rUnit _) ∙ line-coarse n f

-- The boundary of the n-cube maps to the n-fold suspension of ∅.
Sphere : Dim → Type
Sphere zeroD = ⊥
Sphere (sucD n) = Susp (Sphere n)

Coordinates : Dim → SSet ℓ-zero
Coordinates n = Ix n → I

∂ : (n : Dim) → Coordinates n → I
∂ zeroD v = i0
∂ (sucD n) v = (~ v first ∨ v first) ∨ ∂ n (λ j → v (next j))

caps : {A : Type} (i j : I) → Partial j A → Partial ((~ i ∨ i) ∨ j) (Susp A)
caps i j u (i = i0) = north
caps i j u (i = i1) = south
caps i j u (j = i1) = merid (u 1=1) i

shell : ∀ n (v : Coordinates n) → Partial (∂ n v) (Sphere n)
shell zeroD v = λ ()
shell (sucD n) v = caps (v first) (∂ n rest) (shell n rest)
  where rest = λ j → v (next j)

saturated : ∀ n (v : Coordinates n) (j : Ix n)
  → IsOne (~ v j ∨ v j) → IsOne (∂ n v)
saturated (sucD n) v first h = IsOne1 _ (∂ n (λ j → v (next j))) h
saturated (sucD n) v (next j) h =
  IsOne2 (~ v first ∨ v first) _ (saturated n (λ k → v (next k)) j h)

_≈_ : Scalar → Scalar → SSet ℓ-zero
x ≈ y = Near x y ×ᵇ Near y x

private
  samples : ∀ n → (Scalar → I) → Vec (Bit → I) (dim n)
  samples z f = tt
  samples (s n) f = (λ b → f (b ,ᵇ s n)) ,ᵇ samples n f

  paint : ∀ n → (Scalar → I) → Layers n
  paint n f = (λ _ → f (plus ,ᵇ z)) ,ᵇ samples n f

  Between : ∀ n → Cell n → Scalar → Scalar → SSet ℓ-zero
  Between n x a b = ∀ f c → f a ≐ᴵ c → f b ≐ᴵ c → x (paint n f) ≐ᴵ c

  segment : ∀ n x → Fine n x → (P : Cell n → I)
    → (∀ y a b → mag a ≤ card n → mag b ≤ card n → a ≈ b → Between n y a b → IsOne (P y)) → IsOne (P x)
  segment z x h P f = h P
    (f _ _ _ z≤ z≤ (near rfl ,ᵇ near rfl) (λ _ _ u _ → u))
  segment (s n) x h P f = h P
    (λ y q → segment n y q (λ w → P (embed n w)) λ w a b l r u c →
      f (embed n w) a b (≤-suc l) (≤-suc r) u c)
    (outer n f)
    where
    outer : ∀ m {R : Cell (s m) → I}
      → (∀ y a b → mag a ≤ suc (card m) → mag b ≤ suc (card m) → a ≈ b → Between (s m) y a b → IsOne (R y))
      → ∀ b i → IsOne (R (edge m b i))
    outer z g b i = g _ (plus ,ᵇ z) (b ,ᵇ one) z≤ ≤-refl
      (small z≤ ,ᵇ small ≤-refl) (λ _ _ → agree i)
    outer (s m) g b i = g _ (b ,ᵇ s m) (b ,ᵇ s (s m)) (≤-suc ≤-refl) ≤-refl
      (same-sign rfl (≤-suc (≤-suc ≤-refl)) ,ᵇ same-sign rfl ≤-refl) (λ _ _ → agree i)

module Chart (k : N) where
  r = s k
  Box = Vec (Cell r)
  project : ∀ n → Box n → Coordinates n
  project (sucD n) xs first = head xs (coarse r)
  project (sucD n) xs (next j) = project n (tail xs) j

  Valid : (n : Dim) → Box n → SSet ℓ-zero
  Valid zeroD xs = U
  Valid (sucD n) xs = Fine r (head xs) ×ᵇ Valid n (tail xs)

  center : (n : Dim) → Box n
  center n = repeat n (mid r)

  valid-center : ∀ n → Valid n (center n)
  valid-center zeroD = tt
  valid-center (sucD n) = central r ,ᵇ valid-center n

  to-center : {A : Type} (n : Dim) (f : (xs : Box n) → Valid n xs → A)
    → (xs : Box n) (a : Valid n xs) → f xs a ≡ f (center n) (valid-center n)
  to-center zeroD f xs a = refl
  to-center (sucD n) f xs a =
    contract r (λ x h → f (x ,ᵇ tail xs) (h ,ᵇ tail a)) (head xs) (head a)
    ∙ to-center n (λ ys b → f (mid r ,ᵇ ys) (central r ,ᵇ b)) (tail xs) (tail a)

  to-center-constant : {A : Type} (n : Dim) (b : A) (xs : Box n) (a : Valid n xs)
    → to-center n (λ _ _ → b) xs a ≡ refl
  to-center-constant zeroD b xs a = refl
  to-center-constant (sucD n) b xs a = cong₂ _∙_ (path-fixed r b (head xs) (head a))
    (to-center-constant n b (tail xs) (tail a)) ∙ sym (lUnit refl)

  evaluate : ∀ n → Box n → (Vector n → I) → I
  evaluate zeroD xs f = f (blank zeroD)
  evaluate (sucD n) xs f = head xs (paint r λ a → evaluate n (tail xs) λ v → f (a ∷ v))

  center-eval : ∀ n f → evaluate n (center n) f ≐ᴵ f (blank n)
  center-eval zeroD f = rflᴵ
  center-eval (sucD n) f = center-eval n (λ v → f ((plus ,ᵇ z) ∷ v))

  -- Agreement at every corner makes the interpolated label constant.
  record Patch (n : Dim) (xs : Box n) : SSet ℓ-zero where
    field sample : Vec Bit n → Vector n
    start = sample (repeat n plus)
    field
      size : ∀ w → Bound (sample w) (card r)
      near-to : ∀ w i → start i ≈ sample w i
      constant : ∀ f c → (∀ w → f (sample w) ≐ᴵ c) → evaluate n xs f ≐ᴵ c
  open Patch public

  private
    pick : Scalar → Scalar → Bit → Scalar
    pick a b plus = a
    pick a b minus = b

    append : ∀ {n xs} (p : Patch n xs) y a b → mag a ≤ card r → mag b ≤ card r
      → a ≈ b → Between r y a b → Patch (sucD n) (y ,ᵇ xs)
    append p y a b l h u w .sample t = pick a b (head t) ∷ sample p (tail t)
    append p y a b l h u w .size (plus ,ᵇ t) first = l
    append p y a b l h u w .size (minus ,ᵇ t) first = h
    append p y a b l h u w .size t (next j) = size p (tail t) j
    append p y a b l h u w .near-to (plus ,ᵇ t) first = near rfl ,ᵇ near rfl
    append p y a b l h u w .near-to (minus ,ᵇ t) first = u
    append p y a b l h u w .near-to t (next j) = near-to p (tail t) j
    append {n} {xs} p y a b l h u w .constant f c eq = w (λ a → evaluate n xs (λ v → f (a ∷ v))) c
      (constant p (λ v → f (a ∷ v)) c (λ t → eq (plus ,ᵇ t)))
      (constant p (λ v → f (b ∷ v)) c (λ t → eq (minus ,ᵇ t)))

    void-patch : Patch zeroD tt
    void-patch .sample _ = blank zeroD
    void-patch .size _ ()
    void-patch .near-to _ ()
    void-patch .constant f c h = h tt

    inside : ∀ n xs → Valid n xs → (P : Box n → I) →
      ((ys : Box n) → Patch n ys → IsOne (P ys)) → IsOne (P xs)
    inside zeroD xs h P f = f tt void-patch
    inside (sucD n) xs h P f = inside n (tail xs) (tail h) (λ ys → P (head xs ,ᵇ ys))
      (λ ys p → segment r (head xs) (head h) (λ x → P (x ,ᵇ ys)) (λ x a b l g u w →
        f _ (append p x a b l g u w)))

  record Edge {n : Dim} {xs : Box n} (p : Patch n xs) : SSet ℓ-zero where
    constructor edge-at
    field
      axis : Axis n
      fixed : ∀ v → sample p v (tail axis) ≐ (head axis ,ᵇ r)
      projected : project n xs (tail axis) ≐ᴵ color (head axis)
  open Edge public

  record Boundary (n : Dim) (xs : Box n) : SSet ℓ-zero where
    constructor boundary
    field
      valid : Valid n xs
      faces : (P : Box n → I) → ((ys : Box n) (p : Patch n ys) → Edge p → IsOne (P ys)) → IsOne (P xs)
  open Boundary public

  cap : ∀ b n ys → Valid n ys → Boundary (sucD n) (tip r b ,ᵇ ys)
  cap b n ys a = boundary (end r b ,ᵇ a) λ P f →
    inside n ys a (λ ws → P (tip r b ,ᵇ ws)) λ ws p →
    f _ (append p (tip r b) (b ,ᵇ r) (b ,ᵇ r) ≤-refl ≤-refl
          (near rfl ,ᵇ near rfl) (λ _ _ u _ → u))
      (edge-at (b ,ᵇ first) (λ { (plus ,ᵇ _) → rfl ; (minus ,ᵇ _) → rfl }) rflᴵ)

  side : ∀ n (x : Cell r) → Fine r x → (ys : Box n) → Boundary n ys → Boundary (sucD n) (x ,ᵇ ys)
  side n x h ys a = boundary (h ,ᵇ valid a) λ P f →
    faces a (λ ws → P (x ,ᵇ ws)) λ ws p e →
    segment r x h (λ y → P (y ,ᵇ ws)) λ y b c l g u w →
    f _ (append p y b c l g u w)
      (edge-at (head (axis e) ,ᵇ next (tail (axis e))) (λ t → fixed e (tail t)) (projected e))

  preserves : ∀ n (xs : Box n) → Boundary n xs → IsOne (∂ n (project n xs))
  preserves n xs a = faces a (λ ys → ∂ n (project n ys)) λ ys p e →
    saturated n (project n ys) (tail (axis e)) (ends (head (axis e)) _ (projected e))

  standard : ∀ n (xs : Box n) → Boundary n xs → Sphere n
  standard n xs b = shell n (project n xs) (preserves n xs b)

  pole : ∀ n → Bit → Box (sucD n)
  pole n b = tip r b ,ᵇ center n

  on-pole : ∀ n b → Boundary (sucD n) (pole n b)
  on-pole n b = cap b n (center n) (valid-center n)

  Charts : Dim → Type → SSet ℓ-zero
  Charts n A = (xs : Box n) → Boundary n xs → A

  -- Follow one cap, the subdivided cylinder and the other cap in suspension order.
  along : ∀ {A} n (f : Charts (sucD n) A)
    → Charts n (f (pole n plus) (on-pole n plus) ≡ f (pole n minus) (on-pole n minus))
  along n f ys a =
    sym (to-center n (λ xs b → f (tip r plus ,ᵇ xs) (cap plus n xs b)) ys (valid a))
    ∙ line r (λ x h → f (x ,ᵇ ys) (side n x h ys a))
    ∙ to-center n (λ xs b → f (tip r minus ,ᵇ xs) (cap minus n xs b)) ys (valid a)

  realize : ∀ {A} n → Charts n A → Sphere n → A
  realize zeroD f ()
  realize (sucD n) f north = f (pole n plus) (on-pole n plus)
  realize (sucD n) f south = f (pole n minus) (on-pole n minus)
  realize (sucD n) f (merid u i) = realize n (along n f) u i

  private
    cylinder : {A B : Type} (g : Susp A → B) (j : I) (u : Partial j A)
      → PartialP j (λ h →
        line r (λ x _ → g (caps (x (coarse r)) j u (IsOne2 (~ x (coarse r) ∨ x (coarse r)) j h)))
        ≡ cong g (merid (u h)))
    cylinder g j u (j = i1) = line-coarse k (λ i → g (merid (u 1=1) i))

    standard-step : ∀ {A : Type} n (g : Sphere (sucD n) → A)
      (ys : Box n) (a : Boundary n ys)
      → along n (λ xs b → g (standard (sucD n) xs b)) ys a
        ≡ cong g (merid (standard n ys a))
    standard-step n g ys a =
      cong₂ _∙_ (cong sym (to-center-constant n (g north) ys (valid a)))
        (cong₂ _∙_ (cylinder g (∂ n (project n ys))
                     (shell n (project n ys)) (preserves n ys a))
          (to-center-constant n (g south) ys (valid a)))
      ∙ sym (lUnit _) ∙ sym (rUnit _)

  standard-realizes : ∀ {A : Type} n (g : Sphere n → A) (x : Sphere n)
    → realize n (λ ys a → g (standard n ys a)) x ≡ g x
  standard-realizes zeroD g ()
  standard-realizes (sucD n) g north = refl
  standard-realizes (sucD n) g south = refl
  standard-realizes (sucD n) g (merid u i) j =
    ((λ k → realize n (λ ys a → standard-step n g ys a k) u)
      ∙ standard-realizes n (λ v → cong g (merid v)) u) j i
