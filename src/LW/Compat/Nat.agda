-- Upstream: aljungstrom/cubical, branch silly_steen (commit date 2026-10-07).
-- Source: Cubical/Data/Nat/Order.agda
-- Adapted to our library version.
{-# OPTIONS --safe #-}
module LW.Compat.Nat where

-- The older library has the same lemma under this name.
open import Cubical.Data.Nat.Order public using () renaming (<-irrefl to ¬m<m)
