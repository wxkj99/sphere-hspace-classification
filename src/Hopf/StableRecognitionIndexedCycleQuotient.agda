{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedCycleQuotient where

-- All finite indexed pages have their actual root-cycle quotient
-- presentation. The specified differential uses the specified lift
-- through the actual composite inclusion/cover map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedCyclePresentation as Construct
import Hopf.StableRecognitionQuotientPresentation as Quotient

module Pages {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module Build = Construct.Construction C
  open Build using (module Raw)
  open Raw using (module S; module N; module Z; module Q;
    Source; Target; root-j; root-k; j-cover; k-inclusion; k-inclusion-injective; j-cycle)

  module At (s a k : ℕ) where
    private
      presentation = Build.all-pages s a k
    open Build.Presentation presentation public
    module QuotientMap = Quotient.Presentation (Raw.boundary s a k) page exact onto

    quotient-equivalence : LeftModuleEquiv (Q.H₀-module s a k) (S.E s a k)
    quotient-equivalence = QuotientMap.equivalence

    on-representative : ∀ x → fst (fst quotient-equivalence) (Q.class₀ s a k x) ≡ fst page x
    on-representative x = refl

  cross-transition : (s a k : ℕ)
    → LeftModuleHom (Source s (suc (s + a)) k) (Target s a (suc k))
  cross-transition s a k = compLeftModuleHom
    (j-cover s (suc (s + a)) k) (k-inclusion s a (suc k))

  differential-on-lift : (s a k : ℕ)
    (x : Z.Carrier s a (suc k)) (v : fst (Source s (suc (s + a)) k))
    → fst (cross-transition s a k) v ≡ fst (root-k s a (suc k)) (fst x)
    → fst (N.differential s a k) (fst (At.page s a (suc k)) x)
      ≡ fst (At.page s (suc (s + a)) k) (fst (j-cycle s (suc (s + a)) k) v)
  differential-on-lift s a k x v lifting = cong (fst (S.j s (suc (s + a)) k))
    (k-inclusion-injective s a (suc k) _ _
      (At.k-value s a (suc k) x ∙ sym lifting))
    ∙ sym (At.j-value s (suc (s + a)) k v)
