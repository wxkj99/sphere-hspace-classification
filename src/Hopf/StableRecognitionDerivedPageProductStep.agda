{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPageProductStep where

-- The genuine induction step: current products give current signed
-- laws, common initial restriction gives equal current cycles, and
-- their actual homology product supplies the next page and its formula.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
open import Hopf.StableRecognitionSignedWindowPairing using (SignedPairing; module FromSigned)
open import Hopf.StableRecognitionDerivedIndices using (triangle)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedPageProductFamily as Family
import Hopf.StableRecognitionDerivedPageWindowPairing as Window
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeProducts as Raw
import Hopf.StableRecognitionDerivedLongRelativeCycleCover as Cover
import Hopf.StableRecognitionDerivedLongRelativeNextCycle as Native
import Hopf.StableRecognitionDerivedLongRelativePreviousRepresentative as Previous
import Hopf.StableRecognitionDerivedCycleProductCoordinates as Cycles
import Hopf.StableRecognitionDerivedPreviousProductRestriction as PreviousProduct
import Hopf.StableRecognitionDerivedPositiveCoordinates as Positive
import Hopf.StableRecognitionCycleProductPageFormula as PageFormula
import Hopf.StableRecognitionWindowProductRepresentatives as Representatives
import Hopf.StableRecognitionCrossLengthFromRestriction as Cross

module At (B : Type) (F : B → Type) (M N s : ℕ)
  (previous : Family.Sections.Family B F M N s)
  (a b k l : ℕ) (left-large : 3 ≤ a) (right-large : 3 ≤ b) where
  private
    module I = Indices.Window s a b k l
    module WM = Bridge.Sections B F M
    module VM = Bridge.Sections B F N
    module TM = Bridge.Sections B F (M + N)
    module A = Positive.Source (suc s) a left-large
    module B′ = Positive.Source (suc s) b right-large

    pairing : SignedPairing (WM.P.window s a k) (VM.P.window s b l) (TM.P.window s I.c I.m)
    pairing = Window.At.pairing B F M N s previous a b k l left-large right-large
    page-representatives = Window.At.representatives B F M N s previous a b k l left-large right-large

    previous-a = Previous.At.representative B F M s a k
    previous-b = Previous.At.representative B F N s b l
    previous-c = Previous.At.representative B F (M + N) s I.c I.m

    current-initial : Bilinear {R = Integral.ℤRing}
      (WM.Root.Raw.Middle s (I.h + a) (suc k)) (VM.Root.Raw.Middle s (I.h + b) (suc l))
      (TM.Root.Raw.Middle s (I.h + I.c) (suc I.m))
    current-initial = Cycles.At.initial B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) A.index B′.index A.coordinate B′.coordinate I.cc-stage I.cc-degree
    current-product : Bilinear {R = Integral.ℤRing}
      (WM.At.Page.Z.module-of s (I.h + a) (suc k)) (VM.At.Page.Z.module-of s (I.h + b) (suc l))
      (TM.At.Page.Z.module-of s (I.h + I.c) (suc I.m))
    current-product = Cycles.At.product B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) A.index B′.index A.coordinate B′.coordinate I.cc-stage I.cc-degree
    current-on-representatives = Cycles.At.on-representatives B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) A.index B′.index A.coordinate B′.coordinate I.cc-stage I.cc-degree
    current-underlying = Cycles.At.underlying-product B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) A.index B′.index A.coordinate B′.coordinate I.cc-stage I.cc-degree

    previous-restriction = PreviousProduct.At.restriction B F M N s a b k l
      A.index B′.index A.coordinate B′.coordinate

    raw-next = Raw.Sections.reindex B F M N (suc s) a b k l I.c I.m I.next-stage I.next-degree

    cycles-page = PageFormula.At.formula {R = Integral.ℤRing}
      {A = (WM.At.Diagram.L s (I.h + a) (suc k))} {B = (VM.At.Diagram.L s (I.h + b) (suc l))} {C = (TM.At.Diagram.L s (I.h + I.c) (suc I.m))}
      {ZA = (WM.At.Page.Z.module-of s (I.h + a) (suc k))} {ZB = (VM.At.Page.Z.module-of s (I.h + b) (suc l))} {ZC = (TM.At.Page.Z.module-of s (I.h + I.c) (suc I.m))}
      {EA = WM.P.E s (I.h + a) (suc k)} {EB = VM.P.E s (I.h + b) (suc l)}
      {EC = TM.P.E s (I.h + I.c) (suc I.m)} (WM.At.representative s (I.h + a) (suc k))
      (Cover.At.onto B F M s (I.h + a) (suc k)) (VM.At.representative s (I.h + b) (suc l))
      (Cover.At.onto B F N s (I.h + b) (suc l)) (TM.At.representative s (I.h + I.c) (suc I.m))
      (WM.At.Page.page s (I.h + a) (suc k)) (VM.At.Page.page s (I.h + b) (suc l)) (TM.At.Page.page s (I.h + I.c) (suc I.m))
      (Raw.Sections.Native.cc B F M N s a b k l) current-product (SignedPairing.center-center pairing)
      current-on-representatives (Representatives.Representatives.cc page-representatives)

    represented-next = Cross.FromOriginal.represented-next {R = Integral.ℤRing}
      {W = WM.P.window s a k} {V = VM.P.window s b l} {T = TM.P.window s I.c I.m}
      pairing (Native.Sections.At.cover B F M s a k) (Native.Sections.At.cover B F N s b l) (Native.Sections.At.cover B F (M + N) s I.c I.m)
      {ZA = (WM.At.Page.Z.module-of s (I.h + a) (suc k))} {ZB = (VM.At.Page.Z.module-of s (I.h + b) (suc l))} {ZC = (TM.At.Page.Z.module-of s (I.h + I.c) (suc I.m))}
      {OA = WM.Root.Raw.Middle s (I.h + a) (suc k)}
      {OB = VM.Root.Raw.Middle s (I.h + b) (suc l)}
      {OC = TM.Root.Raw.Middle s (I.h + I.c) (suc I.m)}
      (WM.At.Page.page s (I.h + a) (suc k)) (VM.At.Page.page s (I.h + b) (suc l)) (TM.At.Page.page s (I.h + I.c) (suc I.m)) (WM.At.Page.Z.inclusion s (I.h + a) (suc k)) (VM.At.Page.Z.inclusion s (I.h + b) (suc l)) (TM.At.Page.Z.inclusion s (I.h + I.c) (suc I.m))
      (λ x y p → TM.At.Page.Z.path s (I.h + I.c) (suc I.m) p) current-initial current-product
      current-underlying cycles-page
      previous-a previous-b previous-c
      (λ x → sym (Previous.At.native-cycle-value B F M s a k x)) (λ y → sym (Previous.At.native-cycle-value B F N s b l y))
      (λ z → sym (Previous.At.native-cycle-value B F (M + N) s I.c I.m z)) raw-next previous-restriction

    c₀ = a + b + triangle (suc s)
    d₀ = k + l + suc s + 3
    module Natural = Reindex {R = Integral.ℤRing} {I = ℕ × ℕ}
      (λ p → Raw.Sections.raw-module B F M N (suc s) (M + N) (fst p) (snd p))
      (λ p → TM.P.E (suc s) (fst p) (snd p))
      (λ p → TM.At.to-page (suc s) (fst p) (snd p))

    target-path : Path (ℕ × ℕ) (c₀ , d₀) (I.c , I.m)
    target-path i = I.next-stage i , I.next-degree i

  target-coordinate : LinearIso {R = Integral.ℤRing}
    (TM.P.E (suc s) c₀ d₀) (TM.P.E (suc s) I.c I.m)
  target-coordinate = path-iso (cong₂ (TM.P.E (suc s)) I.next-stage I.next-degree)

  native-product : Bilinear {R = Integral.ℤRing} (WM.P.E (suc s) a k)
    (VM.P.E (suc s) b l) (TM.P.E (suc s) I.c I.m)
  native-product = ProductData.short-product represented-next

  product : Bilinear {R = Integral.ℤRing} (WM.P.E (suc s) a k)
    (VM.P.E (suc s) b l) (TM.P.E (suc s) c₀ d₀)
  product = postcompose native-product (LinearIso.backward target-coordinate)

  abstract
    on-long : ∀ x y
      → fst (TM.At.to-page (suc s) c₀ d₀) (Bilinear.value (Raw.Sections.Product.product B F M N (suc s) a b k l) x y)
        ≡ Bilinear.value product (fst (WM.At.to-page (suc s) a k) x) (fst (VM.At.to-page (suc s) b l) y)
    on-long x y = sym (LinearIso.retract target-coordinate
        (fst (TM.At.to-page (suc s) c₀ d₀) (Bilinear.value (Raw.Sections.Product.product B F M N (suc s) a b k l) x y)))
      ∙ cong (fst (LinearIso.backward target-coordinate))
        (sym (Natural.forward-natural target-path (Bilinear.value (Raw.Sections.Product.product B F M N (suc s) a b k l) x y)))
      ∙ cong (fst (LinearIso.backward target-coordinate)) (ProductData.restrict-product represented-next x y)

  result : Family.Sections.Data B F M N (suc s) a b k l
  result .ProductData.short-product = product
  result .ProductData.restrict-product = on-long

  homology-is-next : ∀ x y
    → Bilinear.value (FromSigned.homology-product pairing) x y
      ≡ fst (LinearIso.forward target-coordinate) (Bilinear.value product x y)
  homology-is-next x y = sym (LinearIso.section target-coordinate (Bilinear.value native-product x y))
