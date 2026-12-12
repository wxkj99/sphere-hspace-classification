{-# OPTIONS --safe #-}
module Hopf.BarSplittingLinear where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as E
import Cubical.Data.SumFin as F
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Relation.Nullary using (Dec; Discrete; yes; no; ¬_)
open import Cubical.Functions.Surjection using (isSurjection)
import Cubical.HITs.PropositionalTruncation as PT

record Space : Type₁ where
  field
    C : Type
    z : C
    _⊞_ : C → C → C
    unit : ∀ x → z ⊞ x ≡ x
    comm : ∀ x y → x ⊞ y ≡ y ⊞ x
    assoc : ∀ x y w → x ⊞ (y ⊞ w) ≡ (x ⊞ y) ⊞ w
    double : ∀ x → x ⊞ x ≡ z
  runit : ∀ x → x ⊞ z ≡ x
  runit x = comm x z ∙ unit x
  exchange : ∀ x y w → x ⊞ (y ⊞ w) ≡ y ⊞ (x ⊞ w)
  exchange x y w = assoc x y w ∙ cong (_⊞ w) (comm x y) ∙ sym (assoc y x w)
  twice : ∀ x y → x ⊞ (x ⊞ y) ≡ y
  twice x y = assoc x x y ∙ cong (_⊞ y) (double x) ∙ unit y
  recover : ∀ x y → x ⊞ y ≡ z → x ≡ y
  recover x y p = sym (runit x) ∙ cong (x ⊞_) (sym p) ∙ twice x y
  select : Bool → C → C → C
  select false x y = y
  select true x y = x ⊞ y
  xor : Bool → Bool → Bool
  xor false b = b
  xor true false = true
  xor true true = false
  linear-bit : ∀ b c x y w → select (xor b c) x (y ⊞ w) ≡ select b x y ⊞ select c x w
  linear-bit false false x y w = refl
  linear-bit true false x y w = assoc x y w
  linear-bit false true x y w = exchange x y w
  linear-bit true true x y w = sym (sym (assoc x y (x ⊞ w)) ∙ cong (x ⊞_) (exchange y x w) ∙ twice x (y ⊞ w))

record LinearSection (U V : Space) (d : Space.C U → Space.C V) : Type where
  private module U = Space U
  private module V = Space V
  field
    lift : V.C → U.C
    section : ∀ x → d (lift x) ≡ x
    at-zero : lift V.z ≡ U.z
    additive : ∀ x y → lift (x V.⊞ y) ≡ lift x U.⊞ lift y

-- Gaussian elimination by adjoining independent images. Only the codomain
-- needs discrete equality. The chosen lift is linear, unlike just taking
-- the first preimage in a finite enumeration.
module Split (U V : Space) (d : Space.C U → Space.C V)
  (dz : d (Space.z U) ≡ Space.z V)
  (d+ : ∀ u v → d (Space._⊞_ U u v) ≡ Space._⊞_ V (d u) (d v))
  (disc : Discrete (Space.C V)) where
  private
    module U = Space U
    module V = Space V
    record Frame : Type₁ where
      field
        B : Type
        val : B → U.C
        nil : B
        vnil : val nil ≡ U.z
        plus : B → B → B
        vplus : ∀ b c → val (plus b c) ≡ val b U.⊞ val c
        kernel : ∀ b → d (val b) ≡ V.z → val b ≡ U.z
      image : V.C → Type
      image x = Σ[ b ∈ B ] (d (val b) ≡ x)
      field dec : ∀ x → Dec (image x)
      unique : ∀ b c → d (val b) ≡ d (val c) → val b ≡ val c
      unique b c p = U.recover _ _ (sym (vplus b c) ∙ kernel (plus b c)
        (cong d (vplus b c) ∙ d+ _ _ ∙ cong (V._⊞ d (val c)) p ∙ V.double _))

    base : Frame
    Frame.B base = Unit
    Frame.val base _ = U.z
    Frame.nil base = tt
    Frame.vnil base = refl
    Frame.plus base _ _ = tt
    Frame.vplus base _ _ = sym (U.unit U.z)
    Frame.kernel base _ _ = refl
    Frame.dec base x with disc (d U.z) x
    ... | yes p = yes (tt , p)
    ... | no bad = no (λ v → bad (v .snd))

    module Grow (f : Frame) (u : U.C) (fresh : ¬ Frame.image f (d u)) where
      module O = Frame f
      v : Bool × O.B → U.C
      v (b , t) = U.select b u (O.val t)
      eq1 : ∀ t → d (v (true , t)) ≡ d u V.⊞ d (O.val t)
      eq1 t = d+ u (O.val t)
      large : Frame
      Frame.B large = Bool × O.B
      Frame.val large = v
      Frame.nil large = false , O.nil
      Frame.vnil large = O.vnil
      Frame.plus large (b , t) (c , w) = U.xor b c , O.plus t w
      Frame.vplus large (b , t) (c , w) = cong (U.select (U.xor b c) u) (O.vplus t w) ∙ U.linear-bit b c u _ _
      Frame.kernel large (false , t) p = O.kernel t p
      Frame.kernel large (true , t) p = E.rec (fresh (t , sym (V.recover _ _ (sym (eq1 t) ∙ p))))
      Frame.dec large x with O.dec x | O.dec (d u V.⊞ x)
      ... | yes (b , p) | _ = yes ((false , b) , p)
      ... | no _ | yes (b , p) = yes ((true , b) , eq1 b ∙ cong (d u V.⊞_) p ∙ V.twice (d u) x)
      ... | no neg | no neg' = no λ { ((false , t) , p) → neg (t , p)
                                     ; ((true , t) , p) → neg' (t , sym (V.twice (d u) _) ∙ cong (d u V.⊞_) (sym (eq1 t) ∙ p)) }

    cover : ∀ n (us : F.Fin n → U.C) → Σ[ f ∈ Frame ] ((i : F.Fin n) → Frame.image f (d (us i)))
    cover zero us = base , λ ()
    cover (suc n) us with cover n (λ i → us (F.fsuc i))
    ... | f , each with Frame.dec f (d (us F.fzero))
    ... | yes hit = f , λ { F.fzero → hit ; (F.fsuc i) → each i }
    ... | no fresh = Grow.large f (us F.fzero) fresh ,
      λ { F.fzero → (true , Frame.nil f) , cong d (cong (us F.fzero U.⊞_) (Frame.vnil f) ∙ U.runit (us F.fzero))
        ; (F.fsuc i) → (false , each i .fst) , each i .snd }

  split : isFinOrd U.C → isSurjection d → LinearSection U V d
  split (n , e) onto = answer
    where
    result = cover n (invEq e)
    module B = Frame (result .fst)
    pick : ∀ x → B.image x
    pick x with B.dec x
    ... | yes hit = hit
    ... | no bad = E.rec (PT.rec E.isProp⊥ (λ { (u , p) →
      let b = result .snd (e .fst u) in bad (b .fst , b .snd ∙ cong d (retEq e u) ∙ p) }) (onto x))
    answer : LinearSection U V d
    LinearSection.lift answer x = B.val (pick x .fst)
    LinearSection.section answer x = pick x .snd
    LinearSection.at-zero answer = B.unique (pick V.z .fst) B.nil (pick _ .snd ∙ sym (cong d B.vnil ∙ dz)) ∙ B.vnil
    LinearSection.additive answer x y = B.unique (pick (x V.⊞ y) .fst) (B.plus a b)
      (pick _ .snd ∙ sym (cong d (B.vplus a b) ∙ d+ _ _ ∙ cong₂ V._⊞_ (pick x .snd) (pick y .snd))) ∙ B.vplus a b
      where a = pick x .fst; b = pick y .fst
