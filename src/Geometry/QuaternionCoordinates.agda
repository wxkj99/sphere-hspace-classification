{-# OPTIONS --cubical --safe #-}
module Geometry.QuaternionCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (compPathlEquiv ; compPathrEquiv)
open import Cubical.Data.Sigma
  using (_×_ ; Σ-cong-equiv ; Σ-cong-equiv-fst ; Σ-cong-equiv-snd)
open import Cubical.HITs.Join.Base using (join ; inl ; inr ; push)
open import Cubical.HITs.Join.Properties using (Iso→joinIso ; join-comm)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)

open import Quaternion.Instance using (K2 ; Q ; µ ; conjK ; σK ; S³')
open import Geometry.TotalPathJoin using (E₀≃S²)

-- Sections 1–2 of analysis/07-partial-uniform-coordinates.md.
-- Only the corner computation rules of the unchanged multiplication enter.

conjEquiv : K2 ≃ K2
conjEquiv = isoToEquiv
  (iso conjK conjK (λ g → sym (σK g)) (λ g → sym (σK g)))

private
  joinEquiv : {A B C D : Type} → A ≃ C → B ≃ D
            → join A B ≃ join C D
  joinEquiv e f = isoToEquiv (Iso→joinIso (equivToIso e) (equivToIso f))

  leftInlEquiv : {g h k : K2} → g ≡ h → Q h k ≃ Q g k
  leftInlEquiv p =
    joinEquiv (compPathlEquiv p) (compPathlEquiv (cong conjK p))

  leftInrEquiv : {g h k : K2} → conjK g ≡ h → Q h k ≃ Q g k
  leftInrEquiv {g} p' = compEquiv
    (joinEquiv (compPathlEquiv p')
      (compEquiv (compPathlEquiv (cong conjK p')) (compPathlEquiv (σK g))))
    (isoToEquiv join-comm)

  leftInl-agrees : {g h k : K2} (p : g ≡ h) (y : Q h k)
                 → fst (leftInlEquiv p) y ≡ µ (inl p) y
  leftInl-agrees p (inl q) = refl
  leftInl-agrees p (inr q') = refl
  leftInl-agrees p (push q q' j) = refl

  leftInr-agrees : {g h k : K2} (p' : conjK g ≡ h) (y : Q h k)
                 → fst (leftInrEquiv {g = g} p') y ≡ µ {g = g} (inr p') y
  leftInr-agrees p' (inl q) = refl
  leftInr-agrees p' (inr q') = refl
  leftInr-agrees p' (push q q' j) = refl

  leftInl-isEquiv : {g h k : K2} (p : g ≡ h)
                  → isEquiv (µ {g = g} {h = h} {k = k} (inl p))
  leftInl-isEquiv p =
    subst isEquiv (funExt (leftInl-agrees p)) (snd (leftInlEquiv p))

  leftInr-isEquiv : {g h k : K2} (p' : conjK g ≡ h)
                  → isEquiv (µ {g = g} {h = h} {k = k} (inr p'))
  leftInr-isEquiv {g} p' =
    subst isEquiv (funExt (leftInr-agrees {g = g} p'))
      (snd (leftInrEquiv {g = g} p'))

  leftIsEquiv : {g h k : K2} (x : Q g h)
              → isEquiv (µ {g = g} {h = h} {k = k} x)
  leftIsEquiv (inl p) = leftInl-isEquiv p
  leftIsEquiv {g} (inr p') = leftInr-isEquiv {g = g} p'
  leftIsEquiv {g} {h} {k} (push p p' i) =
    isProp→PathP
      (λ j → isPropIsEquiv (µ {g = g} {h = h} {k = k} (push p p' j)))
      (leftInl-isEquiv p) (leftInr-isEquiv {g = g} p') i

leftEquiv : {g h k : K2} (x : Q g h) → Q h k ≃ Q g k
leftEquiv x = µ x , leftIsEquiv x

leftEquiv-fun : {g h k : K2} (x : Q g h) (y : Q h k)
              → fst (leftEquiv x) y ≡ µ x y
leftEquiv-fun x y = refl

private
  rightInlEquiv : {g h k : K2} → h ≡ k → Q g h ≃ Q g k
  rightInlEquiv q = joinEquiv (compPathrEquiv q) (compPathrEquiv q)

  rightInrEquiv : {g h k : K2} → conjK h ≡ k → Q g h ≃ Q g k
  rightInrEquiv {g} q' = compEquiv
    (joinEquiv
      (compEquiv (congEquiv conjEquiv) (compPathrEquiv q'))
      (compEquiv (congEquiv conjEquiv)
        (compEquiv (compPathrEquiv q') (compPathlEquiv (σK g)))))
    (isoToEquiv join-comm)

  rightInl-agrees : {g h k : K2} (q : h ≡ k) (x : Q g h)
                  → fst (rightInlEquiv q) x ≡ µ x (inl q)
  rightInl-agrees q (inl p) = refl
  rightInl-agrees q (inr p') = refl
  rightInl-agrees q (push p p' i) = refl

  rightInr-agrees : {g h k : K2} (q' : conjK h ≡ k) (x : Q g h)
                  → fst (rightInrEquiv {g = g} {h = h} q') x
                    ≡ µ x (inr q')
  rightInr-agrees q' (inl p) = refl
  rightInr-agrees q' (inr p') = refl
  rightInr-agrees q' (push p p' i) = refl

  rightInl-isEquiv : {g h k : K2} (q : h ≡ k)
                   → isEquiv (λ (x : Q g h) → µ x (inl q))
  rightInl-isEquiv q =
    subst isEquiv (funExt (rightInl-agrees q)) (snd (rightInlEquiv q))

  rightInr-isEquiv : {g h k : K2} (q' : conjK h ≡ k)
                   → isEquiv (λ (x : Q g h) → µ x (inr q'))
  rightInr-isEquiv {g} {h} q' =
    subst isEquiv (funExt (rightInr-agrees {g = g} {h = h} q'))
      (snd (rightInrEquiv {g = g} {h = h} q'))

  rightIsEquiv : {g h k : K2} (y : Q h k)
               → isEquiv (λ (x : Q g h) → µ x y)
  rightIsEquiv (inl q) = rightInl-isEquiv q
  rightIsEquiv {g} {h} (inr q') = rightInr-isEquiv {g = g} {h = h} q'
  rightIsEquiv {g} {h} (push q q' j) =
    isProp→PathP
      (λ i → isPropIsEquiv (λ (x : Q g h) → µ x (push q q' i)))
      (rightInl-isEquiv q) (rightInr-isEquiv {g = g} {h = h} q') j

rightEquiv : {g h k : K2} (y : Q h k) → Q g h ≃ Q g k
rightEquiv y = (λ x → µ x y) , rightIsEquiv y

rightEquiv-fun : {g h k : K2} (x : Q g h) (y : Q h k)
               → fst (rightEquiv y) x ≡ µ x y
rightEquiv-fun x y = refl

-- Retain both intermediate objects; the final coordinate is left bracketed.
Chain : K2 → K2 → Type
Chain g l = Σ[ h ∈ K2 ] Σ[ x ∈ Q g h ] Σ[ k ∈ K2 ]
            Σ[ y ∈ Q h k ] Q k l

Cumulative : K2 → K2 → Type
Cumulative g l = Σ[ h ∈ K2 ] Σ[ x ∈ Q g h ] Σ[ k ∈ K2 ]
                 Σ[ u ∈ Q g k ] Q g l

private
  triangularEquiv : {g h k l : K2} (x : Q g h)
                  → (Σ[ y ∈ Q h k ] Q k l) ≃ (Σ[ u ∈ Q g k ] Q g l)
  triangularEquiv {k = k} {l = l} x = compEquiv
    (Σ-cong-equiv-fst {B = λ _ → Q k l} (leftEquiv x))
    (Σ-cong-equiv-snd (λ u → leftEquiv u))

chainEquiv : (g l : K2) → Chain g l ≃ Cumulative g l
chainEquiv g l = Σ-cong-equiv-snd λ h →
                Σ-cong-equiv-snd λ x →
                Σ-cong-equiv-snd λ k → triangularEquiv x

chainEquiv-fun : {g l : K2} (h : K2) (x : Q g h)
                (k : K2) (y : Q h k) (z : Q k l)
              → fst (chainEquiv g l) (h , x , k , y , z)
                ≡ (h , x , k , µ x y , µ (µ x y) z)
chainEquiv-fun h x k y z = refl

E : K2 → Type
E g = Σ[ h ∈ K2 ] Q g h

cumulativeIso : (g l : K2) → Iso (Cumulative g l) (E g × E g × Q g l)
Iso.fun (cumulativeIso g l) (h , x , k , u , v) = (h , x) , (k , u) , v
Iso.inv (cumulativeIso g l) ((h , x) , (k , u) , v) = h , x , k , u , v
Iso.sec (cumulativeIso g l) t = refl
Iso.ret (cumulativeIso g l) t = refl

cumulativeEquiv : (g l : K2) → Cumulative g l ≃ (E g × E g × Q g l)
cumulativeEquiv g l = isoToEquiv (cumulativeIso g l)

chainProductEquiv : (g l : K2) → Chain g l ≃ (E g × E g × Q g l)
chainProductEquiv g l = compEquiv (chainEquiv g l) (cumulativeEquiv g l)

chainProductEquiv-fun : {g l : K2} (h : K2) (x : Q g h)
                       (k : K2) (y : Q h k) (z : Q k l)
                     → fst (chainProductEquiv g l) (h , x , k , y , z)
                       ≡ ((h , x) , (k , µ x y) , µ (µ x y) z)
chainProductEquiv-fun h x k y z = refl

-- §5: forget the final endpoint only after making the same coordinate change.
FreeEnd : K2 → Type
FreeEnd g = Σ[ l ∈ K2 ] Chain g l

private
  freeEndProductIso : (g : K2)
                    → Iso (Σ[ l ∈ K2 ] (E g × E g × Q g l))
                          (E g × E g × E g)
  Iso.fun (freeEndProductIso g) (l , p , q , v) = p , q , (l , v)
  Iso.inv (freeEndProductIso g) (p , q , (l , v)) = l , p , q , v
  Iso.sec (freeEndProductIso g) t = refl
  Iso.ret (freeEndProductIso g) t = refl

freeEndEquiv : (g : K2) → FreeEnd g ≃ (E g × E g × E g)
freeEndEquiv g = compEquiv
  (Σ-cong-equiv-snd (λ l → chainProductEquiv g l))
  (isoToEquiv (freeEndProductIso g))

freeEndEquiv-fun : {g : K2} (l h : K2) (x : Q g h)
                  (k : K2) (y : Q h k) (z : Q k l)
                → fst (freeEndEquiv g) (l , h , x , k , y , z)
                  ≡ ((h , x) , (k , µ x y) , (l , µ (µ x y) z))
freeEndEquiv-fun l h x k y z = refl

forgetEnd : {g : K2} (l : K2) → Chain g l → FreeEnd g
forgetEnd l c = l , c

includeEnd : {g : K2} (l : K2)
           → E g × E g × Q g l → E g × E g × E g
includeEnd l (p , q , v) = p , q , (l , v)

forgetEnd-square : {g : K2} (l : K2) (c : Chain g l)
                 → fst (freeEndEquiv g) (forgetEnd l c)
                   ≡ includeEnd l (fst (chainProductEquiv g l) c)
forgetEnd-square l (h , x , k , y , z) = refl

-- The ordinary fixed-fiber domain uses the very same two translations.
fixedFiberTriangleEquiv : (S³' × S³' × S³') ≃ (S³' × S³' × S³')
fixedFiberTriangleEquiv = Σ-cong-equiv-snd (λ x → triangularEquiv x)

fixedFiberTriangleEquiv-fun : (x y z : S³')
                           → fst fixedFiberTriangleEquiv (x , y , z)
                             ≡ (x , µ x y , µ (µ x y) z)
fixedFiberTriangleEquiv-fun x y z = refl

ι : S³' → E (0ₖ 2)
ι x = 0ₖ 2 , x

ordinaryInclusion : S³' × S³' × S³' → Chain (0ₖ 2) (0ₖ 2)
ordinaryInclusion (x , y , z) = 0ₖ 2 , x , 0ₖ 2 , y , z

ordinaryProductInclusion : S³' × S³' × S³'
                         → E (0ₖ 2) × E (0ₖ 2) × S³'
ordinaryProductInclusion (x , u , v) = ι x , ι u , v

ordinaryInclusion-square : (t : S³' × S³' × S³')
                         → fst (chainProductEquiv (0ₖ 2) (0ₖ 2))
                             (ordinaryInclusion t)
                           ≡ ordinaryProductInclusion (fst fixedFiberTriangleEquiv t)
ordinaryInclusion-square (x , y , z) = refl

-- Compose with the independently proved endpoint-space identification.
chainSphereEquiv : Chain (0ₖ 2) (0ₖ 2) ≃ (S₊ 2 × S₊ 2 × S³')
chainSphereEquiv = compEquiv (chainProductEquiv (0ₖ 2) (0ₖ 2))
  (Σ-cong-equiv E₀≃S² (λ _ → Σ-cong-equiv-fst {B = λ _ → S³'} E₀≃S²))
