{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.Data.SumFin as Enum
open import Cubical.Data.FinSet.Base using (isFinSet; isFinOrd; isFinSet→isFinSet')
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Dec; Discrete; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.BarSplittingLinear using (Space)

Bits : ℕ → Type
Bits n = Fin n → Bool

cons : ∀ {n} {T : Type} → T → (Fin n → T) → Fin (suc n) → T
cons x xs fz = x
cons x xs (fs i) = xs i

private
  cons-eta : ∀ {n} {T : Type} (v : Fin (suc n) → T)
    → cons (v fz) (λ i → v (fs i)) ≡ v
  cons-eta v = funExt λ { fz → refl ; (fs i) → refl }

module Linear (V : Space) where
  open Space V

  sum : (n : ℕ) → (Fin n → C) → Bits n → C
  sum zero row b = z
  sum (suc n) row b = select (b fz) (row fz) (sum n (λ i → row (fs i)) (λ i → b (fs i)))

  sum-zero : (n : ℕ) (row : Fin n → C) → sum n row (λ _ → false) ≡ z
  sum-zero zero row = refl
  sum-zero (suc n) row = sum-zero n (λ i → row (fs i))

  sum-add : (n : ℕ) (row : Fin n → C) (b c : Bits n)
    → sum n row (λ i → xor (b i) (c i)) ≡ sum n row b ⊞ sum n row c
  sum-add zero row b c = sym (unit z)
  sum-add (suc n) row b c = cong (select (xor (b fz) (c fz)) (row fz))
    (sum-add n (λ i → row (fs i)) (λ i → b (fs i)) (λ i → c (fs i)))
    ∙ linear-bit (b fz) (c fz) (row fz) _ _

  private
    xor-equal : ∀ b c → xor b c ≡ false → b ≡ c
    xor-equal false false p = refl
    xor-equal false true p = Empty.rec (true≢false p)
    xor-equal true false p = Empty.rec (true≢false p)
    xor-equal true true p = refl

  record Basis : Type where
    field
      dimension : ℕ
      row : Fin dimension → C
      equivalent : isEquiv (sum dimension row)

  module Enumerate (disc : Discrete C) where
    private
      record Frame : Type where
        field
          count : ℕ
          row : Fin count → C
        val : Bits count → C
        val = sum count row
        nil : Bits count
        nil _ = false
        image : C → Type
        image x = Σ[ b ∈ Bits count ] (val b ≡ x)
        field
          independent : ∀ b → val b ≡ z → b ≡ nil
          decide : ∀ x → Dec (image x)
        injective : ∀ b c → val b ≡ val c → b ≡ c
        injective b c p = funExt λ i → xor-equal (b i) (c i)
          (cong (λ f → f i) (independent (λ i → xor (b i) (c i))
            (sum-add count row b c ∙ cong (_⊞ val c) p ∙ double (val c))))

      base : Frame
      Frame.count base = zero
      Frame.row base ()
      Frame.independent base b p = funExt λ ()
      Frame.decide base x = choose (disc z x)
        where
        choose : Dec (z ≡ x) → Dec (Frame.image base x)
        choose (yes p) = yes ((λ ()) , p)
        choose (no p) = no (λ b → p (b .snd))

      module Grow (old : Frame) (u : C) (fresh : ¬ Frame.image old u) where
        module O = Frame old
        new-row : Fin (suc O.count) → C
        new-row = cons u O.row
        private
          independent : (b : Bool) (v : Bits O.count)
            → sum (suc O.count) new-row (cons b v) ≡ z → cons b v ≡ (λ _ → false)
          independent false v p = funExt λ { fz → refl ; (fs i) → cong (λ f → f i) (O.independent v p) }
          independent true v p = Empty.rec (fresh (v , sym (recover u (O.val v) p)))

          decide : (x : C) → Dec (Σ[ b ∈ Bits (suc O.count) ] (sum (suc O.count) new-row b ≡ x))
          decide x = choose (O.decide x) (O.decide (u ⊞ x))
            where
            choose : Dec (O.image x) → Dec (O.image (u ⊞ x))
              → Dec (Σ[ b ∈ Bits (suc O.count) ] (sum (suc O.count) new-row b ≡ x))
            choose (yes (b , p)) _ = yes (cons false b , p)
            choose (no _) (yes (b , p)) = yes (cons true b , cong (u ⊞_) p ∙ twice u x)
            choose (no bad) (no bad′) = no λ hit → reject (hit .fst fz) (λ i → hit .fst (fs i)) (hit .snd)
              where
              reject : (b : Bool) (v : Bits O.count) → select b u (O.val v) ≡ x → Empty.⊥
              reject false v p = bad (v , p)
              reject true v p = bad′ (v , sym (twice u (O.val v)) ∙ cong (u ⊞_) p)

        large : Frame
        Frame.count large = suc O.count
        Frame.row large = new-row
        Frame.independent large b p = sym (cons-eta b) ∙ independent (b fz) (λ i → b (fs i)) p
        Frame.decide large = decide

      cover : (n : ℕ) (xs : Enum.Fin n → C)
        → Σ[ f ∈ Frame ] ((i : Enum.Fin n) → Frame.image f (xs i))
      cover zero xs = base , λ ()
      cover (suc n) xs = extend (cover n (λ i → xs (Enum.fsuc i)))
        where
        extend : (Σ[ f ∈ Frame ] ((i : Enum.Fin n) → Frame.image f (xs (Enum.fsuc i))))
          → Σ[ f ∈ Frame ] ((i : Enum.Fin (suc n)) → Frame.image f (xs i))
        extend (old , each) = choose (Frame.decide old (xs Enum.fzero))
          where
          module O = Frame old
          choose : Dec (O.image (xs Enum.fzero))
            → Σ[ f ∈ Frame ] ((i : Enum.Fin (suc n)) → Frame.image f (xs i))
          choose (yes hit) = old , λ { Enum.fzero → hit ; (Enum.fsuc i) → each i }
          choose (no fresh) = Grow.large old (xs Enum.fzero) fresh ,
            λ { Enum.fzero → cons true O.nil , cong (xs Enum.fzero ⊞_) (sum-zero O.count O.row) ∙ runit (xs Enum.fzero)
              ; (Enum.fsuc i) → cons false (each i .fst) , each i .snd }

    construct : isFinOrd C → Basis
    construct (n , e) = result
      where
      covered : Σ[ f ∈ Frame ] ((i : Enum.Fin n) → Frame.image f (invEq e i))
      covered = cover n (invEq e)
      module O = Frame (covered .fst)
      coordinates : Iso (Bits O.count) C
      coordinates .Iso.fun = O.val
      coordinates .Iso.inv x = covered .snd (e .fst x) .fst
      coordinates .Iso.sec x = covered .snd (e .fst x) .snd ∙ retEq e x
      coordinates .Iso.ret b = O.injective _ _ (Iso.sec coordinates (O.val b))
      result : Basis
      Basis.dimension result = O.count
      Basis.row result = O.row
      Basis.equivalent result = isoToIsEquiv coordinates

  finite-basis : isFinSet C → PT.∥ Basis ∥₁
  finite-basis finite = PT.map (Enumerate.construct (isFinSet→Discrete finite)) (isFinSet→isFinSet' finite)
