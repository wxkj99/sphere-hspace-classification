{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Descent where

-- The fiber of cofib(fib r → A) → B is fib r * ΩB at the basepoint.
open import Topology
open import Connectivity using (lower-connectivity)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Join as J
import Cubical.HITs.Truncation as Tr

private
  join-connected : ∀ {U V : Type} m n → isConnected m U → isConnected n V
    → isConnected (m + n) (J.join U V)
  join-connected {U} {V} m n u v = connectedFunPresConnected (m + n)
    {f = J.join→ (λ (_ : U) → tt) (λ (x : V) → x)}
    (Tr.isContr→isContrTrunc (m + n) (J.isContrJoinL (tt , λ _ → refl)))
    (joinConnected m n (isConnected→isConnectedFun m u) v)

module Extension {A B : Pointed₀} (r : A →∙ B)
            {D : Type} (e : D ≃ fiber (fst r) (pt B)) (j m : ℕ) (pos : 1 ≤ m)
            (base : isConnected (suc m) (typ B)) (edge : isConnected j D) where
  private
    connected : isConnectedFun (j + m) (J.GaneaMap r)
    connected y = Tr.rec {n = 1} isPropIsContr
      (λ h → subst (λ z → isConnected (j + m) (fiber (J.GaneaMap r) z)) h at-base)
      (isConnectedPath 1 (lower-connectivity (suc-≤-suc pos) base) (pt B) y .fst)
      where
      at-base : isConnected (j + m) (J.GaneaFib r)
      at-base = isConnectedRetractFromIso _ (J.GaneaIso r)
        (join-connected j m (isConnectedRetractFromIso _ (invIso (equivToIso e)) edge)
          (isConnectedPath m base (pt B) (pt B)))

  descent : ∀ n → n ≤ j + m → {Q : Type} → isOfHLevel n Q
    → Iso (typ B → Q) (J.fib-cofib r → Q)
  descent n bound {Q} h = elim.isIsoPrecompose (J.GaneaMap r) n (λ _ → Q , h)
    (isConnectedFun≤ n _ (J.GaneaMap r) bound connected)
