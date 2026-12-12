{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionWindowProductRepresentatives where

-- Seven instances of the one representative formula imply the entire
-- existing fourteen-kernel interface. The page products may already
-- have been constructed by the preceding genuine homology quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionCharacteristicTwoWindowTransfer using (Products; Compatible)
import Hopf.StableRecognitionKernelRespectFromProduct as Kernel

record Representatives {ℓ : Level} {R : Ring ℓ} {W V T W' V' T' : Window {R = R}}
  (f : WindowMap W W') (g : WindowMap V V') (h : WindowMap T T')
  (raw : Products W V T) (page : Products W' V' T') : Type ℓ where
  private
    module f = WindowMap f
    module g = WindowMap g
    module h = WindowMap h
    module raw = Products raw
    module page = Products page
  field
    cc : ∀ x y → fst h.center-map (Bilinear.value raw.cc x y)
      ≡ Bilinear.value page.cc (fst f.center-map x) (fst g.center-map y)
    uc : ∀ x y → fst h.upper-map (Bilinear.value raw.uc x y)
      ≡ Bilinear.value page.uc (fst f.upper-map x) (fst g.center-map y)
    cu : ∀ x y → fst h.upper-map (Bilinear.value raw.cu x y)
      ≡ Bilinear.value page.cu (fst f.center-map x) (fst g.upper-map y)
    lc : ∀ x y → fst h.lower-map (Bilinear.value raw.lc x y)
      ≡ Bilinear.value page.lc (fst f.lower-map x) (fst g.center-map y)
    cl : ∀ x y → fst h.lower-map (Bilinear.value raw.cl x y)
      ≡ Bilinear.value page.cl (fst f.center-map x) (fst g.lower-map y)
    ul : ∀ x y → fst h.center-map (Bilinear.value raw.ul x y)
      ≡ Bilinear.value page.ul (fst f.upper-map x) (fst g.lower-map y)
    lu : ∀ x y → fst h.center-map (Bilinear.value raw.lu x y)
      ≡ Bilinear.value page.lu (fst f.lower-map x) (fst g.upper-map y)

module FromRepresentatives {ℓ : Level} {R : Ring ℓ} {W V T W' V' T' : Window {R = R}}
  (f : WindowMap W W') (g : WindowMap V V') (h : WindowMap T T')
  (raw : Products W V T) (page : Products W' V' T')
  (rep : Representatives f g h raw page) where
  private
    module f = WindowMap f
    module g = WindowMap g
    module h = WindowMap h
    module raw = Products raw
    module page = Products page
    module rep = Representatives rep

  kernels : Compatible f g h raw
  kernels .Compatible.cc = Kernel.from-product f.center-map g.center-map h.center-map raw.cc page.cc rep.cc
  kernels .Compatible.uc = Kernel.from-product f.upper-map g.center-map h.upper-map raw.uc page.uc rep.uc
  kernels .Compatible.cu = Kernel.from-product f.center-map g.upper-map h.upper-map raw.cu page.cu rep.cu
  kernels .Compatible.lc = Kernel.from-product f.lower-map g.center-map h.lower-map raw.lc page.lc rep.lc
  kernels .Compatible.cl = Kernel.from-product f.center-map g.lower-map h.lower-map raw.cl page.cl rep.cl
  kernels .Compatible.ul = Kernel.from-product f.upper-map g.lower-map h.center-map raw.ul page.ul rep.ul
  kernels .Compatible.lu = Kernel.from-product f.lower-map g.upper-map h.center-map raw.lu page.lu rep.lu
