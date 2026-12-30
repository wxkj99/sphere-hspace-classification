{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.Cube where

-- The sum over masks is independent of the ordering of the two sheets.
open import Topology hiding (no; yes)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Bool using (Bool; true; false; _and_; isSetBool; and-comm) renaming (elim to cases)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (move4)
open PT using (∥_∥₁; ∣_∣₁)
open import Cubical.HITs.Truncation using (truncOfProdIso)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Connectivity using (pointed-level)
open import LW.Cover

K = EM ℤ/2
K∙ = EM∙ ℤ/2

_▷ₖ_ : ∀ {n} → Bool → K n → K n
true ▷ₖ a = a
false ▷ₖ _ = 0ₖ _

all : (X : Line) → (Pts X → Bool) → Bool
all X m = choose isSetBool X (λ x → m x and m (opposite X x))
  λ x → and-comm _ _ ∙ cong (m (opposite X x) and_) (cong m (sym (invol X x)))

onTwo : ∀ {ℓ} {P : Line → Line → Type ℓ} → (∀ X Y → isProp (P X Y)) →
  P B B → ∀ X Y → P X Y
onTwo p a = onLine (λ X → isPropΠ (p X)) (onLine (p B) a)

private
  Finite : Type → Type₁
  Finite M = ∀ k (A : Type) → isConnected k A → isConnected k (M → A)

  double : (X : Line) {M : Type} → Finite M → Finite (Pts X → M)
  double X {M} f k A c = onLine {P = λ Y → isConnected k ((Pts Y → M) → A)}
    (λ _ → isPropIsContr) (isConnectedRetractFromIso k
      (compIso (domIso ΠPair×Iso) curryIso) (f k _ (f k A c))) X

  level : ∀ d → isOfHLevel (suc (d + 1)) (K d)
  level d = subst (λ k → isOfHLevel (suc k) (K d)) (+-comm 1 d) (hLevelEM ℤ/2 d)

  pointed-set : ∀ n {A : Pointed ℓ-zero} → isConnected (suc n) (typ A)
    → isSet (A →∙ K∙ n)
  pointed-set n {A} c = pointed-level {A = A} {B = K∙ n} n 1 c (level n)

  Interchange : ∀ {M : Type} {n} → ((M → K n) → K n) → Type
  Interchange {M} {n} s = (f : M → M → K n) →
    s (λ i → s (f i)) ≡ s (λ j → s (λ i → f i j))

record Sum (n : ℕ) (M : Type) : Type₁ where
  field
    finite : Finite M
    keep : M → Bool
    σ : (M → K n) → K n
    unit : ∀ b a → σ (λ m → (b and keep m) ▷ₖ a) ≡ b ▷ₖ a
    exchange : ∥ Interchange σ ∥₁
open Sum

private
  boolIso : ∀ {M : Type} → Iso (Bool → M) (M × M)
  boolIso = iso (λ f → f true , f false) (λ (x , y) → cases {A = λ _ → _} x y)
    (λ _ → refl) (λ f → funExt (cases refl refl))

bit : ∀ n → Sum n Bool
finite (bit n) k A c = isConnectedRetractFromIso k boolIso
  (isOfHLevelRetractFromIso 0 (truncOfProdIso k) (isContrΣ c (λ _ → c)))
keep (bit n) b = b
σ (bit n) f = f true +ₖ f false
unit (bit n) true a = rUnitₖ n a
unit (bit n) false a = rUnitₖ n (0ₖ n)
exchange (bit n) = ∣ (λ f → move4 (f true true) (f true false) (f false true)
  (f false false) _+ₖ_ (assocₖ n) (commₖ n)) ∣₁

module _ {n M} (S : Sum n M) where
  private
    s = σ S
    mask = keep S

    pair : (X : Line) → Pts X → M → M → Pts X → M
    pair X x a b = invEq (atPair X x (λ _ → M)) (a , b)

    flip : (X : Line) (x : Pts X) (a b : M) → pair X x a b ≡ pair X (opposite X x) b a
    flip = onMark (λ _ _ → refl)

    V : Line → Pointed ℓ-zero
    V X = ((Pts X → M) → K n) , λ _ → 0ₖ n

    ordered : (X : Line) → Pts X → V X →∙ K∙ n
    fst (ordered X x) f = s (λ a → s (λ b → f (pair X x a b)))
    snd (ordered X x) = cong s (funExt λ _ → blank) ∙ blank
      where blank = unit S false (0ₖ n)

    sums : (X : Line) → V X →∙ K∙ n
    sums X = choose c X (ordered X) λ x →
      PT.rec (c _ _) (λ e → →∙Homogeneous≡ (isHomogeneousEM n) (funExt λ f →
        e (λ a b → f (pair X x a b))
        ∙ cong s (funExt λ b → cong s (funExt λ a → cong f (flip X x a b)))))
        (exchange S)
      where
      c = pointed-set n {A = V X} (double X (finite S) _ _ (isConnectedEM n))

    support : Line → K∙ n →∙ K∙ n
    fst (support X) a = fst (sums X) (λ m → all X (λ x → mask (m x)) ▷ₖ a)
    snd (support X) = cong (fst (sums X)) (funExt λ m → cases
      {A = λ b → b ▷ₖ (0ₖ n) ≡ 0ₖ {G = ℤ/2} n} refl refl (all X (λ x → mask (m x)))) ∙ snd (sums X)

  power : (X : Line) → Sum n (Pts X → M)
  finite (power X) = double X (finite S)
  keep (power X) m = all X (λ x → mask (m x))
  σ (power X) = fst (sums X)
  unit (power X) false a = snd (sums X)
  unit (power X) true a i = fst (onLine {P = λ Y → support Y ≡ idfun∙ (K∙ n)}
    (λ _ → pointed-set n {A = K∙ n} (isConnectedEM n) _ _)
    (→∙Homogeneous≡ (isHomogeneousEM n) (funExt λ b →
      cong s (funExt λ j → unit S (mask j) b) ∙ unit S true b)) X i) a
  exchange (power X) = onLine {P = λ X → ∥ Interchange (fst (sums X)) ∥₁}
    (λ _ → PT.squash₁) (PT.map (λ e (f : (Pts B → M) → (Pts B → M) → K n) → let
      h : M → M → M → M → K n
      h a b c d = f (pair B fzero a b) (pair B fzero c d) in
      cong s (funExt λ a → e (λ b c → s (h a b c)))
      ∙ e (λ a c → s (λ b → s (h a b c)))
      ∙ cong s (funExt λ c → cong s (funExt λ a → e (λ b d → h a b c d)))
      ∙ cong s (funExt λ c → e (λ a d → s (λ b → h a b c d)))) (exchange S)) X

-- If a map factors through a set, its fixed points also form a set.
Fix : ∀ {A : Type} → (A → A) → Type
Fix {A} p = Σ[ x ∈ A ] p x ≡ x

record Thin {A : Type} (p : A → A) : Type where
  field
    set : isSet (Fix p)
    ext : (u v : Fix p) → fst u ≡ fst v → u ≡ v

isPropThin : {A : Type} {p : A → A} → isProp (Thin p)
Thin.set (isPropThin u v i) = isPropIsSet (Thin.set u) (Thin.set v) i
Thin.ext (isPropThin u v i) a b q = Thin.set u a b (Thin.ext u a b q) (Thin.ext v a b q) i

private
  push : {A B : Type} (r : A → B) (i : B → A) → Fix (λ x → i (r x)) → Fix (λ y → r (i y))
  push r i (x , h) = r x , cong r h

through : {A B : Type} (r : A → B) (i : B → A) → isSet B
  → Thin (λ x → i (r x))
through {A} r i s = record
  { set = isOfHLevelRetract 2 (push r i) (push i r) ret (isSetΣ s (λ _ → isProp→isSet (s _ _)))
  ; ext = λ u v q → sym (ret u) ∙ cong (push i r) (Σ≡Prop (λ _ → s _ _) (cong r q)) ∙ ret v }
  where
  bend : {x : A} (y : A) (p : x ≡ y) (z : A) (q : y ≡ z) → Square p q p q
  bend = J> J> refl

  ret : ∀ u → push i r (push r i u) ≡ u
  ret (x , h) = ΣPathP (h , bend _ (cong i (cong r h)) _ h)

-- Summing over masks takes a difference in each variable. Each step gives
-- a pointed map and lowers the truncation level by the input degree.

Vec : (X : Line) → (Pts X → ℕ) → Type
Vec X n = (i : Pts X) → K (n i)

module Masked {A M : Type} {d} (S : Sum d M) (act : M → A → A) where
  D : (A → K d) → A → K d
  D f a = σ S (λ m → f (act m a))

  fixed : (f : A → K d) → (∀ m a → f (act m a) ≡ keep S m ▷ₖ f a) → Fix D
  fixed f h = f , funExt λ a → cong (σ S) (funExt λ m → h m a) ∙ unit S true (f a)

module PairMask (X : Line) (n : Pts X → ℕ) (d : ℕ) =
  Masked {A = Vec X n} (power (bit d) X) (λ m f i → _▷ₖ_ {n i} (m i) (f i))
module GridMask (X Y : Line) (n : Pts Y → ℕ) (d : ℕ) =
  Masked {A = Pts X → Vec Y n} (power (power (bit d) Y) X) (λ m f i j → _▷ₖ_ {n j} (m i j) (f i j))

private
  record Target : Type₁ where
    field
      P : Pointed ℓ-zero
      hom : isHomogeneous P
      add : typ P → typ P → typ P
      twice : ∀ x → add x x ≡ pt P
  open Target

  end : ℕ → Target
  P (end d) = K∙ d
  hom (end d) = isHomogeneousEM d
  add (end d) = _+ₖ_
  twice (end d) = +ₖ≡id-ℤ/2 d

  step : ℕ → Target → Target
  P (step n T) = K∙ n →∙ P T ∙
  hom (step n T) = isHomogeneous→∙ (hom T)
  add (step n T) f g = (λ x → add T (fst f x) (fst g x)) ,
    cong₂ (add T) (snd f) (snd g) ∙ twice T _
  twice (step n T) f = →∙Homogeneous≡ (hom T) (funExt λ x → twice T (fst f x))

  Δ : ∀ n T → (K n → typ (P T)) → typ (P (step n T))
  Δ n T f = (λ x → add T (f x) (f (0ₖ n))) , twice T _

  lower : ∀ n k T → isOfHLevel (suc (n + k)) (typ (P T))
    → isOfHLevel (suc k) (typ (P (step n T)))
  lower n k T = pointed-level {A = K∙ n} {B = P T} n k (isConnectedEM n)

  total : (Pts B → ℕ) → ℕ
  total n = n fzero +' n fone

  Row : (Pts B → ℕ) → Target → Target
  Row n T = step (n fzero) (step (n fone) T)

  diff : ∀ n T → (Vec B n → typ (P T)) → typ (P (Row n T))
  diff n T f = Δ (n fzero) (step (n fone) T) λ x →
    Δ (n fone) T λ y → f (ℤ/2-elim x y)

  read : ∀ n T → typ (P (Row n T)) → Vec B n → typ (P T)
  read n T f v = fst (fst f (v fzero)) (v fone)

  group : ∀ {A : Type} n m k → isOfHLevel (suc ((n +' m) + k)) A
    → isOfHLevel (suc (m + (n + k))) A
  group {A} n m k = subst (λ d → isOfHLevel (suc d) A)
    (cong (_+ k) (+'≡+ n m ∙ +-comm n m) ∙ sym (+-assoc _ _ _))

  lower₂ : ∀ n k T → isOfHLevel (suc (total n + k)) (typ (P T))
    → isOfHLevel (suc k) (typ (P (Row n T)))
  lower₂ n k T h = lower (n fzero) k (step (n fone) T)
    (lower (n fone) (n fzero + k) T (group (n fzero) (n fone) k h))

ordered₂ : ∀ n → Thin (PairMask.D B n (total n))
ordered₂ n = subst Thin (funExt λ f → cong (PairMask.D B n d)
  (funExt (λ a → cong f (pairη a))))
  (through (diff n (end d)) (read n (end d)) (lower₂ n 1 (end d) (level d)))
  where d = total n

ordered₄ : ∀ n → Thin (GridMask.D B B n (total n +' total n))
ordered₄ n = subst Thin (funExt λ f → cong (GridMask.D B B n d)
  (funExt λ a → cong f (cong₂ rowPair (pairη (a fzero)) (pairη (a fone)) ∙ pairη a)))
  (through r i s)
  where
  rowPair = ℤ/2-elim {A = λ _ → Vec B n}
  t = total n
  d = t +' t
  T = Row n (end d)
  s = lower₂ n 1 T (lower₂ n (t + 1) (end d) (group t t 1 (level d)))
  r : ((Pts B → Vec B n) → K d) → typ (P (Row n T))
  r f = diff n T λ x → diff n (end d) λ y → f (ℤ/2-elim x y)
  i : typ (P (Row n T)) → (Pts B → Vec B n) → K d
  i f a = read n (end d) (read n T f (a fzero)) (a fone)
