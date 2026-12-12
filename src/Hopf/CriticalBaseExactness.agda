module Hopf.CriticalBaseExactness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Order
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun; isConnectedFun≤; isConnectedPath; isConnectedRetract)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Hopf.CriticalLoopBoundary using (include)
open import Hopf.ActionLaws using (zeroH)
import Hopf.PrimaryFiber as S
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.FiberComparison as Comparison
import Hopf.FiberExactness as Exactness

module Cmp = Comparison.Comparison (EM∙ ℤ/2 12) Aux.Column.Column Aux.Column.primary

private
  Product = S.K 13 × (S.K 15 × S.K 16)
  split : typ Aux.Column.Column → Product
  split f = f Aux.one , f Aux.three , f Aux.four
  pack : Product → typ Aux.Column.Column
  pack p Aux.one = fst p
  pack p Aux.three = fst (snd p)
  pack p Aux.four = snd (snd p)
  back : (f : typ Aux.Column.Column) → pack (split f) ≡ f
  back f = funExt λ { Aux.one → refl ; Aux.three → refl ; Aux.four → refl }

  product-connected : isConnected 14 Product
  product-connected = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso 14)
    (isOfHLevel× 0 (isConnectedEM {G' = ℤ/2} 13)
      (isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso 14)
        (isOfHLevel× 0 (Comparison.lower-connectivity (2 , refl) (isConnectedEM {G' = ℤ/2} 15))
          (Comparison.lower-connectivity (3 , refl) (isConnectedEM {G' = ℤ/2} 16)))))

opaque
  column-connected : isConnected 14 (typ Aux.Column.Column)
  column-connected = isConnectedRetract 14 split pack back product-connected

  comparison-connected : isConnectedFun 25 Cmp.compare
  comparison-connected = Cmp.connectivity 13 12
    (isConnectedPath 13 column-connected (pt Aux.Column.Column) (pt Aux.Column.Column))
    (isConnectedPath 12 (isConnectedEM {G' = ℤ/2} 12) _ _)
    (Comparison.lower-connectivity (11 , refl) (isConnectedEM {G' = ℤ/2} 12))

  at-degree : isConnectedFun 24 Cmp.compare
  at-degree = isConnectedFun≤ 24 25 Cmp.compare (1 , refl) comparison-connected

  -- This is exactness for the specified auxiliary fiber E₁₂, with its
  -- actual loop inclusion. The returned primary class is only chosen
  -- under propositional truncation.
  exact : (η : S.H 22 (typ Aux.E))
    → S.pull 22 (include Aux.Column.primary) η ≡ zeroH 22
    → PT.∥ Σ[ θ ∈ S.H 22 (S.K 12) ] (S.pull 22 fst θ ≡ η) ∥₁
  exact = Exactness.kernel→image 22 (include Aux.Column.primary) Cmp.compare at-degree
