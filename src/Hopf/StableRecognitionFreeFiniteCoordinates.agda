{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFreeFiniteCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.List.Properties using (map++)
open import Cubical.Data.Bool
  using (Bool; false; true; isSetBool; ⊕-assoc; ⊕-comm; ⊕-identityʳ; ⊕-invol)
  renaming (_⊕_ to _xor_)
open import Cubical.Data.SumFin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.SumFin.Properties using (FinDataSumFinIso)
import Cubical.Data.FinData.Base as FD
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroupIso; AbGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; compGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.CommRing.Base using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under; relabel; relabelIso)
open import Hopf.StableRecognitionParity using (module Free)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelHomology using (freeGroup)

module Parity {X : Type} (v : X → Bool) where
  sum : List X → Bool
  sum [] = false
  sum (x ∷ xs) = v x xor sum xs

  respects : {xs ys : List X} → Move xs ys → sum xs ≡ sum ys
  respects (swap x y xs) = ⊕-assoc (v x) (v y) (sum xs)
    ∙ cong (_xor sum xs) (⊕-comm (v x) (v y))
    ∙ sym (⊕-assoc (v y) (v x) (sum xs))
  respects (twice x xs) = ⊕-invol (v x) (sum xs)
  respects (under x e) = cong (v x xor_) (respects e)

  parity : F₂ X → Bool
  parity = Q.rec isSetBool sum (λ _ _ → respects)

  on-single : (x : X) → parity (single x) ≡ v x
  on-single x = ⊕-identityʳ (v x)

  append : (xs ys : List X) → sum (xs ++ ys) ≡ sum xs xor sum ys
  append [] ys = refl
  append (x ∷ xs) ys = cong (v x xor_) (append xs ys)
    ∙ ⊕-assoc (v x) (sum xs) (sum ys)

  add : (x y : F₂ X) → parity (x ⊕ y) ≡ parity x xor parity y
  add = Q.elimProp2 (λ _ _ → isSetBool _ _) λ xs ys →
    cong parity (Free.add-on X xs ys) ∙ append xs ys

bool-linear-ext : {X : Type} (f g : F₂ X → Bool)
  → f zeroF ≡ false → g zeroF ≡ false
  → ((x y : F₂ X) → f (x ⊕ y) ≡ f x xor f y)
  → ((x y : F₂ X) → g (x ⊕ y) ≡ g x xor g y)
  → ((x : X) → f (single x) ≡ g (single x))
  → (x : F₂ X) → f x ≡ g x
bool-linear-ext {X} f g f0 g0 f+ g+ basis = Q.elimProp (λ _ → isSetBool _ _) go
  where
  go : (xs : List X) → f Q.[ xs ] ≡ g Q.[ xs ]
  go [] = f0 ∙ sym g0
  go (x ∷ xs) = f+ (single x) Q.[ xs ]
    ∙ cong₂ _xor_ (basis x) (go xs) ∙ sym (g+ (single x) Q.[ xs ])

delta : {N : ℕ} → Fin N → Fin N → Bool
delta {suc N} fzero fzero = true
delta {suc N} fzero (fsuc j) = false
delta {suc N} (fsuc i) fzero = false
delta {suc N} (fsuc i) (fsuc j) = delta i j

coordinates : (N : ℕ) → F₂ (Fin N) → Fin N → Bool
coordinates N x j = Parity.parity (λ i → delta i j) x

coordinates-add : (N : ℕ) (x y : F₂ (Fin N))
  → coordinates N (x ⊕ y) ≡ (λ j → coordinates N x j xor coordinates N y j)
coordinates-add N x y = funExt λ j → Parity.add (λ i → delta i j) x y

coordinates-single : (N : ℕ) (i : Fin N) → coordinates N (single i) ≡ delta i
coordinates-single N i = funExt λ j → Parity.on-single (λ k → delta k j) i

select : {X : Type} → Bool → F₂ X → F₂ X
select false x = zeroF
select true x = x

select-add : {X : Type} (b c : Bool) (x : F₂ X)
  → select (b xor c) x ≡ select b x ⊕ select c x
select-add false c x = refl
select-add true false x = sym (runit x)
select-add true true x = sym (double x)

tail : (N : ℕ) → Linear (Fin N) (Fin (suc N))
tail N = extend (λ i → single (fsuc i))

tail-head : (N : ℕ) (x : F₂ (Fin N)) → coordinates (suc N) (run (tail N) x) fzero ≡ false
tail-head N = bool-linear-ext _ _ (cong (λ x → coordinates (suc N) x fzero) (zero-law (tail N)))
  refl (λ x y → cong (λ z → coordinates (suc N) z fzero) (add-law (tail N) x y)
    ∙ Parity.add (λ i → delta i fzero) (run (tail N) x) (run (tail N) y))
  (λ _ _ → refl) (λ i → cong (λ x → coordinates (suc N) x fzero)
    (extend-single (λ j → single (fsuc j)) i))

tail-tail : (N : ℕ) (j : Fin N) (x : F₂ (Fin N))
  → coordinates (suc N) (run (tail N) x) (fsuc j) ≡ coordinates N x j
tail-tail N j = bool-linear-ext _ _
  (cong (λ x → coordinates (suc N) x (fsuc j)) (zero-law (tail N))) refl
  (λ x y → cong (λ z → coordinates (suc N) z (fsuc j)) (add-law (tail N) x y)
    ∙ Parity.add (λ i → delta i (fsuc j)) (run (tail N) x) (run (tail N) y))
  (Parity.add (λ i → delta i j))
  (λ i → cong (λ x → coordinates (suc N) x (fsuc j))
    (extend-single (λ k → single (fsuc k)) i))

assemble : (N : ℕ) → (Fin N → Bool) → F₂ (Fin N)
assemble zero f = zeroF
assemble (suc N) f = select (f fzero) (single fzero)
  ⊕ run (tail N) (assemble N (λ i → f (fsuc i)))

assemble-zero : (N : ℕ) → assemble N (λ _ → false) ≡ zeroF
assemble-zero zero = refl
assemble-zero (suc N) = cong (run (tail N)) (assemble-zero N) ∙ zero-law (tail N)

assemble-add : (N : ℕ) (f g : Fin N → Bool)
  → assemble N (λ i → f i xor g i) ≡ assemble N f ⊕ assemble N g
assemble-add zero f g = refl
assemble-add (suc N) f g = cong₂ _⊕_ (select-add (f fzero) (g fzero) (single fzero))
  (cong (run (tail N)) (assemble-add N (λ i → f (fsuc i)) (λ i → g (fsuc i)))
    ∙ add-law (tail N) _ _)
  ∙ interchange _ _ _ _

assemble-delta : (N : ℕ) (i : Fin N) → assemble N (delta i) ≡ single i
assemble-delta (suc N) fzero = cong (single fzero ⊕_)
  (cong (run (tail N)) (assemble-zero N) ∙ zero-law (tail N)) ∙ runit _
assemble-delta (suc N) (fsuc i) = cong (run (tail N)) (assemble-delta N i)
  ∙ extend-single (λ j → single (fsuc j)) i

selected-head : (N : ℕ) (b : Bool)
  → coordinates (suc N) (select b (single fzero)) fzero ≡ b
selected-head N false = refl
selected-head N true = refl

selected-tail : (N : ℕ) (b : Bool) (j : Fin N)
  → coordinates (suc N) (select b (single fzero)) (fsuc j) ≡ false
selected-tail N false j = refl
selected-tail N true j = refl

coordinates-assemble : (N : ℕ) (f : Fin N → Bool) → coordinates N (assemble N f) ≡ f
coordinates-assemble zero f = funExt λ ()
coordinates-assemble (suc N) f = funExt λ
  { fzero → Parity.add (λ i → delta i fzero) _ _
    ∙ cong₂ _xor_ (selected-head N (f fzero)) (tail-head N _)
    ∙ ⊕-identityʳ (f fzero)
  ; (fsuc j) → Parity.add (λ i → delta i (fsuc j)) _ _
    ∙ cong₂ _xor_ (selected-tail N (f fzero) j) (tail-tail N j _)
    ∙ funExt⁻ (coordinates-assemble N (λ i → f (fsuc i))) j }

assemble-linear : (N : ℕ) → Linear (Fin N) (Fin N)
run (assemble-linear N) x = assemble N (coordinates N x)
zero-law (assemble-linear N) = assemble-zero N
add-law (assemble-linear N) x y = cong (assemble N) (coordinates-add N x y)
  ∙ assemble-add N _ _

assemble-coordinates : (N : ℕ) (x : F₂ (Fin N)) → assemble N (coordinates N x) ≡ x
assemble-coordinates N = linear-ext (assemble-linear N) idL
  (λ i → cong (assemble N) (coordinates-single N i) ∙ assemble-delta N i)

finite-iso : (N : ℕ) → Iso (F₂ (Fin N)) (Fin N → Bool)
Iso.fun (finite-iso N) = coordinates N
Iso.inv (finite-iso N) = assemble N
Iso.sec (finite-iso N) = coordinates-assemble N
Iso.ret (finite-iso N) = assemble-coordinates N

finite-group-iso : (N : ℕ) → AbGroupIso (freeGroup (Fin N))
  (ΠAbGroup (λ (_ : Fin N) → CommRing→AbGroup BoolCR))
fst (finite-group-iso N) = finite-iso N
snd (finite-group-iso N) = makeIsGroupHom (coordinates-add N)

relabel-add : {X Y : Type} (f : X → Y) (x y : F₂ X)
  → relabel f (x ⊕ y) ≡ relabel f x ⊕ relabel f y
relabel-add {X} {Y} f = Q.elimProp2 (λ _ _ → Q.squash/ _ _) λ xs ys →
  cong (relabel f) (Free.add-on X xs ys) ∙ cong Q.[_] (sym (map++ f xs ys))
  ∙ sym (Free.add-on Y (map f xs) (map f ys))

relabel-group-iso : {X Y : Type} → Iso X Y → AbGroupIso (freeGroup X) (freeGroup Y)
fst (relabel-group-iso e) = relabelIso e
snd (relabel-group-iso e) = makeIsGroupHom (relabel-add (Iso.fun e))

boolean-field : AbGroupIso (CommRing→AbGroup BoolCR) ℤ/2
Iso.fun (fst boolean-field) false = zero2
Iso.fun (fst boolean-field) true = one2
Iso.inv (fst boolean-field) = ℤ/2-elim false true
Iso.sec (fst boolean-field) = ℤ/2-elim refl refl
Iso.ret (fst boolean-field) false = refl
Iso.ret (fst boolean-field) true = refl
snd boolean-field = makeIsGroupHom λ
  { false false → refl ; false true → refl ; true false → refl ; true true → refl }

module On (X : Type) (N : ℕ) (enumeration : X ≃ Fin N) where
  bitIso : AbGroupIso (freeGroup X)
    (ΠAbGroup (λ (_ : Fin N) → CommRing→AbGroup BoolCR))
  bitIso = compGroupIso (relabel-group-iso (equivToIso enumeration)) (finite-group-iso N)

  scalarIso : AbGroupIso (ΠAbGroup (λ (_ : Fin N) → CommRing→AbGroup BoolCR))
    (ΠAbGroup (λ (_ : FD.Fin N) → ℤ/2))
  fst scalarIso = compIso (domIso (invIso FinDataSumFinIso)) (codomainIso (fst boolean-field))
  snd scalarIso = makeIsGroupHom λ x y → funExt λ i →
    IsGroupHom.pres· (snd boolean-field)
      (x (Iso.fun FinDataSumFinIso i)) (y (Iso.fun FinDataSumFinIso i))

  groupIso : AbGroupIso (freeGroup X) (ΠAbGroup (λ (_ : FD.Fin N) → ℤ/2))
  groupIso = compGroupIso bitIso scalarIso

  groupEquiv : AbGroupEquiv (freeGroup X) (ΠAbGroup (λ (_ : FD.Fin N) → ℤ/2))
  groupEquiv = GroupIso→GroupEquiv groupIso
