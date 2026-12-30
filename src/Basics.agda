{-# OPTIONS --safe #-}
module Basics where

open import Cubical.Foundations.Prelude public hiding (lower; empty)
open import Cubical.Data.Nat public
open PlusBis public
open import Cubical.Data.Nat.Order public hiding (eq; lt; gt; _≟_)
open import Cubical.Data.Sigma public using (_×_)
open import Cubical.Data.Sum public using (_⊎_; inl; inr)
open import Cubical.Data.Bool public using (Bool; true; false; _⊕_; _and_; false≢true; not)
open import Cubical.Relation.Nullary public using (Dec; yes; no; ¬_; Dec×; Dec¬)
import Cubical.Data.Empty
module Empty = Cubical.Data.Empty
