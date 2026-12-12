{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelTermDifferential where

-- Structural Leibniz induction for the actual ordered term syntax.
-- The result is the explicit original derivative LIST, evaluated in
-- the outgoing module, rather than an unspecified derivative program.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.List.Base using (map)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionBorelDependentSums using (all-map; all-append)
import Hopf.StableRecognitionBorelTerms as Terms
import Hopf.StableRecognitionBorelTermDifferentialSums as Sums
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R

  module At (Index : Type) (weight : Index → ℕ) (cap s : ℕ) (A : G.Grid)
    (evaluate : (t : Terms.On.Term Index weight)
      → Terms.On.p Index weight t + Terms.On.q Index weight t ≤ cap
      → fst (A (Terms.On.p Index weight t) (Terms.On.q Index weight t))) where
    module S = Sums.Over.At R Index weight cap s A evaluate
    module T = S.T
    module D = S.D

    module WithOperations
      (down : (u : T.Term) → T.p u + T.q u ≤ cap
        → LeftModuleHom (A (T.p u) (T.q u)) (S.Out u))
      (lc : (u v : T.Term) → suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap
        → Bilinear (S.Out u) (A (T.p v) (T.q v)) (S.Out (u T.⊗ v)))
      (cl : (u v : T.Term) → suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap
        → Bilinear (A (T.p u) (T.q u)) (S.Out v) (S.Out (u T.⊗ v)))
      (left-entry : (u v z : T.Term) (total : suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap)
        (up : D.Up u z)
        → Bilinear.value (lc u v total) (S.entry u (S.left-bound u v total) z up)
            (evaluate v (<-weaken (S.right-bound u v total)))
          ≡ S.entry (u T.⊗ v) total (z T.⊗ v) (D.lift-left u v z up))
      (right-entry : (u v z : T.Term) (total : suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap)
        (up : D.Up v z)
        → Bilinear.value (cl u v total) (evaluate u (<-weaken (S.left-bound u v total)))
            (S.entry v (S.right-bound u v total) z up)
          ≡ S.entry (u T.⊗ v) total (u T.⊗ z) (D.lift-right u v z up))
      (leibniz : (u v : T.Term) (total : suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap)
        → fst (down (u T.⊗ v) (<-weaken total)) (evaluate (u T.⊗ v) (<-weaken total))
          ≡ LeftModuleStr._+_ (snd (S.Out (u T.⊗ v)))
            (Bilinear.value (lc u v total)
              (fst (down u (<-weaken (S.left-bound u v total))) (evaluate u (<-weaken (S.left-bound u v total))))
              (evaluate v (<-weaken (S.right-bound u v total))))
            (Bilinear.value (cl u v total)
              (evaluate u (<-weaken (S.left-bound u v total)))
              (fst (down v (<-weaken (S.right-bound u v total))) (evaluate v (<-weaken (S.right-bound u v total)))))) where
      private
        module Distribute = S.WithOperations lc cl left-entry right-entry

      module WithLeaves (ReadyX : Bool → Index → Type) (ReadyY : Index → Type)
        (due-weight : (a : Index) → ReadyX true a → weight a ≡ suc s)
        (one-closed : (bound : suc 0 ≤ cap)
          → fst (down T.one (<-weaken bound)) (evaluate T.one (<-weaken bound))
            ≡ LeftModuleStr.0m (snd (S.Out T.one)))
        (x-pending : (a : Index) → ReadyX false a → (bound : suc (weight a) ≤ cap)
          → fst (down (T.X false a) (<-weaken bound)) (evaluate (T.X false a) (<-weaken bound))
            ≡ LeftModuleStr.0m (snd (S.Out (T.X false a))))
        (x-due : (a : Index) (ready : ReadyX true a) (bound : suc (weight a) ≤ cap)
          → fst (down (T.X true a) (<-weaken bound)) (evaluate (T.X true a) (<-weaken bound))
            ≡ S.entry (T.X true a) bound (T.Y a) (cong suc (due-weight a ready) , sym (due-weight a ready)))
        (y-closed : (a : Index) → ReadyY a → (bound : suc (suc (weight a) + 0) ≤ cap)
          → fst (down (T.Y a) (<-weaken bound)) (evaluate (T.Y a) (<-weaken bound))
            ≡ LeftModuleStr.0m (snd (S.Out (T.Y a)))) where

        Ready : T.Term → Type
        Ready T.one = Unit
        Ready (T.X due a) = ReadyX due a
        Ready (T.Y a) = ReadyY a
        Ready (u T.⊗ v) = Ready u × Ready v

        graded : (u : T.Term) → Ready u → D.Graded u
        graded T.one ready = tt
        graded (T.X false a) ready = tt
        graded (T.X true a) ready = due-weight a ready
        graded (T.Y a) ready = tt
        graded (u T.⊗ v) ready = graded u (fst ready) , graded v (snd ready)

        derivative : (u : T.Term) (ready : Ready u)
          → suc (T.p u + T.q u) ≤ cap → fst (S.Out u)
        derivative u ready bound = S.sum u bound (T.d u) (D.d-grade u (graded u ready))

        formula : (u : T.Term) (ready : Ready u) (bound : suc (T.p u + T.q u) ≤ cap)
          → fst (down u (<-weaken bound)) (evaluate u (<-weaken bound)) ≡ derivative u ready bound
        formula T.one ready bound = one-closed bound
        formula (T.X false a) ready bound = x-pending a ready bound
        formula (T.X true a) ready bound = x-due a ready bound
          ∙ sym (LeftModuleStr.+IdR (snd (S.Out (T.X true a))) _)
        formula (T.Y a) ready bound = y-closed a ready bound
        formula (u T.⊗ v) ready bound = leibniz u v bound
          ∙ cong₂ (LeftModuleStr._+_ (snd (S.Out (u T.⊗ v))))
            (cong (λ z → Bilinear.value (lc u v bound) z
                (evaluate v (<-weaken (S.right-bound u v bound))))
              (formula u (fst ready) (S.left-bound u v bound))
              ∙ Distribute.left-sum u v bound (T.d u) (D.d-grade u (graded u (fst ready))))
            (cong (Bilinear.value (cl u v bound) (evaluate u (<-weaken (S.left-bound u v bound))))
              (formula v (snd ready) (S.right-bound u v bound))
              ∙ Distribute.right-sum u v bound (T.d v) (D.d-grade v (graded v (snd ready))))
          ∙ sym (S.Sum.append (u T.⊗ v) bound _ _ left right)
          ∙ S.Sum.proof-independent (u T.⊗ v) bound (D.up-prop (u T.⊗ v)) _
            (all-append _ _ left right) (D.d-grade (u T.⊗ v) (graded (u T.⊗ v) ready))
          where
          left = all-map (λ z → z T.⊗ v) (D.lift-left u v) (T.d u) (D.d-grade u (graded u (fst ready)))
          right = all-map (u T.⊗_) (D.lift-right u v) (T.d v) (D.d-grade v (graded v (snd ready)))
