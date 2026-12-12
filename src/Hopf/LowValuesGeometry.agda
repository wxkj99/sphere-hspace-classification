module Hopf.LowValuesGeometry where

open import Cubical.Data.Nat using (ℕ; suc; doubleℕ)
open import Cubical.Data.Nat.Order
open import Hopf.Dimensions using (pow2)
import Hopf.LowValues as V
import Hopf.LowValuesProductLift as Lift
import Hopf.LowValuesProductExpansion as Product
import Hopf.LowValuesProductDescent as Descent
import Hopf.LowValuesEndpoints as Endpoints
import Hopf.PrimaryProductSquares as Primary
import Hopf.LowValuesKunnethInputs as Kunneth

-- The primary Cartan vanishing and endpoint comparison are proved.
-- Finite Künneth is assembled from the two explicit coordinate inputs.

-- Cartan: the specified primary squares vanish on the external cup.
primary-products : (j : ℕ) → Lift.At.Vanishing j
primary-products = Primary.At.vanishing

-- Finite Künneth: expand the pullback along a genuine product lift.
finite-products : (j t : ℕ) → 1 ≤ j
  → (pos : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j))
  → Product.Row.Kunneth j (doubleℕ t) pos short
finite-products = Kunneth.rows

-- The actual endpoint coefficients agree on the polynomial test space.
-- The sphere-cup proof keeps both primary corrections empty.
product-endpoints : (j t : ℕ) → 1 ≤ j
  → (pos : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j))
  → Product.Row.Endpoints j (doubleℕ t) pos short
product-endpoints j t high pos short = Endpoints.Row.endpoints j (doubleℕ t) pos short

opaque
  product-rows : Descent.ProductRows
  product-rows j t high pos short = Product.Row.rows j (doubleℕ t) pos short
    (primary-products j) (finite-products j t high pos short)
    (product-endpoints j t high pos short)

-- Public independent input for both the decomposition and the height
-- argument. The dependency graph of this module contains no theorem C.
opaque
  low-values : (k : ℕ) → V.V k
  low-values = Descent.induct product-rows
