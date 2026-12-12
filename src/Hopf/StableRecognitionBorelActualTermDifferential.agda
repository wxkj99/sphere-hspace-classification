{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualTermDifferential where

-- No differential, multiplication, atom law or mixed-entry law is an
-- input here.  This instantiates the explicit finite Leibniz-list proof
-- with the original fixed-offset Phi and its actual geometric windows.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelNamedTermValidity as Validity
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelPageDifferentialLeaves as Leaves
import Hopf.StableRecognitionBorelTermDifferential as Differential
import Hopf.StableRecognitionFinitePageDifferentialProducts as Products

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module T = Named.At m positive Q
    module Valid = Validity.At m positive Q k
    module Phi = Actual.At m positive Q k (<-weaken pages)
    module Leaf = Leaves.At m positive Q k pages
    module Proof = Differential.Over.At Integral.ℤRing A.Index A.fiber-weight (guard D) k
      (P.page k) Phi.evaluate
    module S = Proof.S

    down : (t : T.T.Term) → T.T.p t + T.T.q t ≤ guard D
      → LeftModuleHom (P.page k (T.T.p t) (T.T.q t)) (S.Out t)
    down t bound = Window.down (P.Step.Concrete.actual-window k (T.T.p t) (T.T.q t) pages bound)

    module Product (u v : T.T.Term) (bound : suc (T.T.p (u T.T.⊗ v) + T.T.q (u T.T.⊗ v)) ≤ guard D) =
      Products.At (typ B) (Path.At.Fiber B) D k pages
        (T.T.p u) (T.T.q u) (T.T.p v) (T.T.q v) (<-weaken bound)
        (<-weaken (S.left-bound u v bound)) (<-weaken (S.right-bound u v bound))

    product-value : (u v : T.T.Term) (bound : T.T.p (u T.T.⊗ v) + T.T.q (u T.T.⊗ v) ≤ guard D)
      (left : T.T.p u + T.T.q u ≤ guard D) (right : T.T.p v + T.T.q v ≤ guard D)
      → Phi.evaluate (u T.T.⊗ v) bound
        ≡ Bilinear.value (Phi.products (T.T.p u) (T.T.q u) (T.T.p v) (T.T.q v) bound)
          (Phi.evaluate u left) (Phi.evaluate v right)
    product-value u v bound left right =
      cong₂ (Bilinear.value (Phi.products (T.T.p u) (T.T.q u) (T.T.p v) (T.T.q v) bound))
        (cong (Phi.evaluate u) (isProp≤ _ left)) (cong (Phi.evaluate v) (isProp≤ _ right))

    left-entry : (u v z : T.T.Term) (bound : suc (T.T.p (u T.T.⊗ v) + T.T.q (u T.T.⊗ v)) ≤ guard D)
      (up : S.D.Up u z)
      → Bilinear.value (Product.lc u v bound) (S.entry u (S.left-bound u v bound) z up)
          (Phi.evaluate v (<-weaken (S.right-bound u v bound)))
        ≡ S.entry (u T.T.⊗ v) bound (z T.T.⊗ v) (S.D.lift-left u v z up)
    left-entry u v z bound up =
      Product.lower-left u v bound (T.T.q z) (snd up) (T.T.p z) (fst up)
        (fst lifted) (snd lifted) output-bound
        (Phi.evaluate z left-bound) (Phi.evaluate v right-bound)
      ∙ cong (fst (S.into (u T.T.⊗ v) (z T.T.⊗ v) lifted))
        (sym (product-value z v output-bound left-bound right-bound))
      where
      lifted = S.D.lift-left u v z up
      output-bound = S.D.output-bound (guard D) (u T.T.⊗ v) (z T.T.⊗ v) bound lifted
      left-bound = S.D.output-bound (guard D) u z (S.left-bound u v bound) up
      right-bound = <-weaken (S.right-bound u v bound)

    right-entry : (u v z : T.T.Term) (bound : suc (T.T.p (u T.T.⊗ v) + T.T.q (u T.T.⊗ v)) ≤ guard D)
      (up : S.D.Up v z)
      → Bilinear.value (Product.cl u v bound) (Phi.evaluate u (<-weaken (S.left-bound u v bound)))
          (S.entry v (S.right-bound u v bound) z up)
        ≡ S.entry (u T.T.⊗ v) bound (u T.T.⊗ z) (S.D.lift-right u v z up)
    right-entry u v z bound up =
      Product.lower-right u v bound (T.T.q z) (snd up) (T.T.p z) (fst up)
        (fst lifted) (snd lifted) output-bound
        (Phi.evaluate u left-bound) (Phi.evaluate z right-bound)
      ∙ cong (fst (S.into (u T.T.⊗ v) (u T.T.⊗ z) lifted))
        (sym (product-value u z output-bound left-bound right-bound))
      where
      lifted = S.D.lift-right u v z up
      output-bound = S.D.output-bound (guard D) (u T.T.⊗ v) (u T.T.⊗ z) bound lifted
      left-bound = <-weaken (S.left-bound u v bound)
      right-bound = S.D.output-bound (guard D) v z (S.right-bound u v bound) up

    leibniz : (u v : T.T.Term) (bound : suc (T.T.p (u T.T.⊗ v) + T.T.q (u T.T.⊗ v)) ≤ guard D)
      → fst (down (u T.T.⊗ v) (<-weaken bound)) (Phi.evaluate (u T.T.⊗ v) (<-weaken bound))
        ≡ LeftModuleStr._+_ (snd (S.Out (u T.T.⊗ v)))
          (Bilinear.value (Product.lc u v bound)
            (fst (down u (<-weaken (S.left-bound u v bound))) (Phi.evaluate u (<-weaken (S.left-bound u v bound))))
            (Phi.evaluate v (<-weaken (S.right-bound u v bound))))
          (Bilinear.value (Product.cl u v bound) (Phi.evaluate u (<-weaken (S.left-bound u v bound)))
            (fst (down v (<-weaken (S.right-bound u v bound))) (Phi.evaluate v (<-weaken (S.right-bound u v bound)))))
    leibniz u v bound = cong (fst (down (u T.T.⊗ v) (<-weaken bound)))
        (product-value u v (<-weaken bound) (<-weaken (S.left-bound u v bound)) (<-weaken (S.right-bound u v bound)))
      ∙ Product.leibniz u v bound _ _

    module Operations = Proof.WithOperations down Product.lc Product.cl left-entry right-entry leibniz

    due-weight : (a : A.Index) → A.offset a ≡ k → A.fiber-weight a ≡ suc k
    due-weight a due = sym (A.offset-weight a) ∙ cong suc due

    due : (a : A.Index) (ready : A.offset a ≡ k) (bound : suc (A.fiber-weight a) ≤ guard D)
      → fst (down (T.T.X true a) (<-weaken bound)) (Phi.evaluate (T.T.X true a) (<-weaken bound))
        ≡ S.entry (T.T.X true a) bound (T.T.Y a)
          (cong suc (due-weight a ready) , sym (due-weight a ready))
    due a ready bound = Critical.value
      ∙ cong₂ (λ column row → fst (S.into (T.T.X true a) (T.T.Y a) (column , row))
          (Phi.evaluate (T.T.Y a) (S.D.output-bound (guard D) (T.T.X true a) (T.T.Y a) bound
            (cong suc (due-weight a ready) , sym (due-weight a ready)))))
        (isSetℕ _ _ Critical.column (cong suc (due-weight a ready)))
        (isSetℕ _ _ Critical.row (sym (due-weight a ready)))
      where
      module Critical = Leaf.Critical a ready (<-weaken bound)

    module Result = Operations.WithLeaves Valid.FlagReady (λ a → k ≤ A.offset a) due-weight
      (λ bound → Leaf.unit (<-weaken bound))
      (λ a active bound → Leaf.retained-x a active (<-weaken bound)) due
      (λ a active bound → Leaf.y a (<-weaken bound))

    ready : (t : T.T.Term) → Valid.Ready t → Result.Ready t
    ready T.T.one given = given
    ready (T.T.X due a) given = given
    ready (T.T.Y a) given = given
    ready (u T.T.⊗ v) given = ready u (fst given) , ready v (snd given)

    grade : (t : T.T.Term) (given : Valid.Ready t)
      → Result.graded t (ready t given) ≡ Valid.graded t given
    grade T.T.one given = refl
    grade (T.T.X false a) given = refl
    grade (T.T.X true a) given = refl
    grade (T.T.Y a) given = refl
    grade (u T.T.⊗ v) given = cong₂ _,_ (grade u (fst given)) (grade v (snd given))

  formula : (t : T.T.Term) (given : Valid.Ready t)
    (bound : suc (T.T.p t + T.T.q t) ≤ guard D)
    → fst (down t (<-weaken bound)) (Phi.evaluate t (<-weaken bound))
      ≡ S.sum t bound (T.T.d t) (S.D.d-grade t (Valid.graded t given))
  formula t given bound = Result.formula t (ready t given) bound
    ∙ cong (λ h → S.sum t bound (T.T.d t) (S.D.d-grade t h)) (grade t given)
