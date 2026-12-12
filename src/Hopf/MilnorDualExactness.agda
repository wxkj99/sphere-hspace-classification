{-# OPTIONS --safe #-}
module Hopf.MilnorDualExactness where

open import Cubical.Data.Nat using (ℕ; suc)
open import Hopf.RelationDual using (Slice)
import Hopf.MilnorDualPolynomialInput as Input
import Hopf.MilnorDualLinearInput as Linear
import Hopf.MilnorZetaSecondKernel as Second

-- Finite polynomial coordinates, actual right-Sq action, squarefree
-- residue separation and a finite gradient primitive close the original
-- Dual slice. No range or height hypothesis beyond row >= 2 is needed.
slice : (k j : ℕ) → Slice k (suc (suc j))
slice k j d degree f closed = Linear.At.finish j d f closed k degree
  (Second.At.kernel (Input.At.N j d f closed) j
    (Input.At.normal j d f closed) (Input.At.normal-closed j d f closed))
