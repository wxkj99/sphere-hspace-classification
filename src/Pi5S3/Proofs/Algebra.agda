{-

Proof of Pi5S3.Algebra.fiveTermLemma.

-}
module Pi5S3.Proofs.Algebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; _∸_)
open import Cubical.Data.Fin.Base
open import Cubical.Data.Fin.Arithmetic using (_+ₘ_)
open import Cubical.Data.Int
  using (ℤ ; pos ; negsuc ; discreteℤ ; isIntegralℤ ; ·Comm ; ·DistL+ ; injPos)
  renaming (_+_ to _+ℤ_ ; _·_ to _·ℤ_)
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sigma using (Σ≡Prop)

open import Cubical.Relation.Nullary

open import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.ZAction using (characGroupHomℤ)
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.Group.Instances.Unit

open import Pi5S3.Algebra using (ExactData ; d₁)

open GroupStr using (1g ; _·_)
open IsGroupHom

private
  m+m≡0 : (m : ℤ) → m +ℤ m ≡ pos 0 → m ≡ pos 0
  m+m≡0 m p = isIntegralℤ (pos 2) m (sym (·DistL+ (pos 1) (pos 1) m) ∙ p)
                (λ q → ⊥.rec (snotz' (injPos q)))
    where
    snotz' : ¬ (2 ≡ 0)
    snotz' q = subst (λ { zero → ⊥ ; (suc _) → Unit' }) q tt'
      where
      data Unit' : Type where
        tt' : Unit'

  -- equivalences reflect 1g
  equiv1g : {G H : Group₀} (e : GroupEquiv G H) (x : fst G)
    → fst (fst e) x ≡ 1g (snd H) → x ≡ 1g (snd G)
  equiv1g e x p =
    sym (retEq (fst e) x)
    ∙ cong (invEq (fst e)) (p ∙ sym (pres1 (snd e)))
    ∙ retEq (fst e) _

  -- every element of a group ≅ ℤ/2 is 1g or the preimage of 1
  ℤ/2-cases : {G : Group₀} (e : GroupEquiv G (ℤGroup/ 2)) (x : fst G)
    → (P : fst G → Type)
    → P (1g (snd G)) → P (invEq (fst e) fone) → P x
  ℤ/2-cases {G} e x P p0 p1 =
    subst P (retEq (fst e) x) (lem (fst (fst e) x))
    where
    lem : (z : Fin 2) → P (invEq (fst e) z)
    lem = ℤ/2-elim
      (subst P (sym (retEq (fst e) _) ∙ cong (invEq (fst e)) (pres1 (snd e))) p0)
      p1

module _ {A B G C D E : Group₀}
         (f₁ : GroupHom A B) (f₂ : GroupHom B G) (f₃ : GroupHom G C)
         (f₄ : GroupHom C D) (f₅ : GroupHom D E)
         (eA : GroupEquiv A (ℤGroup/ 2)) (eB : GroupEquiv B (ℤGroup/ 2))
         (ex : ExactData f₁ f₂ f₃ f₄ f₅ eA eB) where
  open ExactData ex

  private
    module D = GroupStr (snd D)

    -- f₄ is not trivial
    f₄triv→⊥ : ((c : fst C) → fst f₄ c ≡ 1g (snd D)) → ⊥
    f₄triv→⊥ triv =
      PT.rec isProp⊥ (λ { (d , p) → main d p }) (surj₅ (invEq (fst eE) fone))
      where
      main : (d : fst D) → fst f₅ d ≡ invEq (fst eE) fone → ⊥
      main d p = fzero≠fone (sym (pres1 (snd eE)) ∙ cong (fst (fst eE)) (sym f₅d≡1)
                             ∙ cong (fst (fst eE)) p ∙ secEq (fst eE) fone)
        where
        dd≡1 : fst f₅ (d D.· d) ≡ 1g (snd E)
        dd≡1 = equiv1g eE _
          (cong (fst (fst eE)) (pres· (snd f₅) d d)
          ∙ pres· (snd eE) _ _
          ∙ cong₂ _+ₘ_ r r)
          where
          r : fst (fst eE) (fst f₅ d) ≡ fone
          r = cong (fst (fst eE)) p ∙ secEq (fst eE) fone

        dd≡1D : d D.· d ≡ 1g (snd D)
        dd≡1D = PT.rec (GroupStr.is-set (snd D) _ _)
                  (λ { (c , q) → sym q ∙ triv c })
                  (ex₄₅ (d D.· d) .ker∈im dd≡1)

        d≡1 : d ≡ 1g (snd D)
        d≡1 = equiv1g eD d
          (m+m≡0 _ (sym (pres· (snd eD) d d) ∙ cong (fst (fst eD)) dd≡1D
                    ∙ pres1 (snd eD)))

        f₅d≡1 : fst f₅ d ≡ 1g (snd E)
        f₅d≡1 = cong (fst f₅) d≡1 ∙ pres1 (snd f₅)

    h : ℤ → ℤ
    h n = fst (fst eD) (fst f₄ (invEq (fst eC) n))

    hHom : GroupHom ℤGroup ℤGroup
    hHom = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv eC))
                        (compGroupHom f₄ (GroupEquiv→GroupHom eD))

    h≡ : (n : ℤ) → h n ≡ h (pos 1) ·ℤ n
    h≡ n = funExt⁻ (cong fst (characGroupHomℤ hHom)) n

    f₄inj : (c : fst C) → fst f₄ c ≡ 1g (snd D) → c ≡ 1g (snd C)
    f₄inj c p with discreteℤ (fst (fst eC) c) (pos 0)
    ... | yes q = equiv1g eC c q
    ... | no ¬q = ⊥.rec (f₄triv→⊥ allTriv)
      where
      hc≡0 : h (fst (fst eC) c) ≡ pos 0
      hc≡0 = cong (fst (fst eD)) (cong (fst f₄) (retEq (fst eC) c) ∙ p)
           ∙ pres1 (snd eD)

      k≡0 : h (pos 1) ≡ pos 0
      k≡0 = isIntegralℤ (fst (fst eC) c) (h (pos 1)) (·Comm (fst (fst eC) c) (h (pos 1)) ∙ sym (h≡ _) ∙ hc≡0) ¬q

      allTriv : (c' : fst C) → fst f₄ c' ≡ 1g (snd D)
      allTriv c' = equiv1g eD _
        (cong (λ y → fst (fst eD) (fst f₄ y)) (sym (retEq (fst eC) c'))
        ∙ h≡ _ ∙ cong (_·ℤ fst (fst eC) c') k≡0)

    f₃triv : (g : fst G) → fst f₃ g ≡ 1g (snd C)
    f₃triv g = f₄inj (fst f₃ g) (ex₃₄ (fst f₃ g) .im∈ker ∣ g , refl ∣₁)

    f₂surj : (g : fst G) → isInIm f₂ g
    f₂surj g = ex₂₃ g .ker∈im (f₃triv g)

    X : Fin 2
    X = fst (fst eB) (fst f₁ (invEq (fst eA) fone))

    case0 : X ≡ fzero → GroupEquiv G (ℤGroup/ 2)
    case0 q = compGroupEquiv (invGroupEquiv f₂≃) eB
      where
      f₁gen≡1 : fst f₁ (invEq (fst eA) fone) ≡ 1g (snd B)
      f₁gen≡1 = equiv1g eB _ q

      f₁triv : (a : fst A) → fst f₁ a ≡ 1g (snd B)
      f₁triv a = ℤ/2-cases eA a (λ a → fst f₁ a ≡ 1g (snd B)) (pres1 (snd f₁)) f₁gen≡1

      f₂inj : (b : fst B) → fst f₂ b ≡ 1g (snd G) → b ≡ 1g (snd B)
      f₂inj b p = PT.rec (GroupStr.is-set (snd B) _ _)
                    (λ { (a , r) → sym r ∙ f₁triv a })
                    (ex₁₂ b .ker∈im p)

      injectiveFromKer : (b b' : fst B) → fst f₂ b ≡ fst f₂ b' → b ≡ b'
      injectiveFromKer b b' p =
          sym (GroupStr.·IdR (snd B) b)
        ∙ cong (_·_ (snd B) b) (sym (GroupStr.·InvL (snd B) b'))
        ∙ GroupStr.·Assoc (snd B) _ _ _
        ∙ cong (λ z → _·_ (snd B) z b') r
        ∙ GroupStr.·IdL (snd B) b'
        where
        r : _·_ (snd B) b (GroupStr.inv (snd B) b') ≡ 1g (snd B)
        r = f₂inj _ (pres· (snd f₂) b (GroupStr.inv (snd B) b')
                    ∙ cong₂ (_·_ (snd G)) p (presinv (snd f₂) b')
                    ∙ GroupStr.·InvR (snd G) _)

      isEquivf₂ : isEquiv (fst f₂)
      equiv-proof isEquivf₂ g =
        PT.rec isPropIsContr
          (λ { (b , p) → (b , p) , λ { (b' , p') →
              Σ≡Prop (λ _ → GroupStr.is-set (snd G) _ _)
                     (injectiveFromKer b b' (p ∙ sym p')) } })
          (f₂surj g)

      f₂≃ : GroupEquiv B G
      fst (fst f₂≃) = fst f₂
      snd (fst f₂≃) = isEquivf₂
      snd f₂≃ = snd f₂

    case1 : X ≡ fone → GroupEquiv G (ℤGroup/ 1)
    case1 q = compGroupEquiv (GroupIso→GroupEquiv (contrGroupIsoUnit isContrG))
                (invGroupEquiv (GroupIso→GroupEquiv ℤGroup/1≅Unit))
      where
      f₁gen≡ : fst f₁ (invEq (fst eA) fone) ≡ invEq (fst eB) fone
      f₁gen≡ = sym (retEq (fst eB) _) ∙ cong (invEq (fst eB)) q

      f₂triv : (b : fst B) → fst f₂ b ≡ 1g (snd G)
      f₂triv b = ℤ/2-cases eB b (λ b → fst f₂ b ≡ 1g (snd G)) (pres1 (snd f₂))
        (ex₁₂ _ .im∈ker ∣ invEq (fst eA) fone , f₁gen≡ ∣₁)

      isContrG : isContr (fst G)
      isContrG = 1g (snd G) , λ g →
        PT.rec (GroupStr.is-set (snd G) _ _)
          (λ { (b , p) → sym (f₂triv b) ∙ p }) (f₂surj g)

    main : (z : Fin 2) → X ≡ z → GroupEquiv G (ℤGroup/ (2 ∸ fst z))
    main = ℤ/2-elim case0 case1

  fiveTermLemma-proof : GroupEquiv G (ℤGroup/ (2 ∸ d₁ f₁ f₂ f₃ f₄ f₅ eA eB))
  fiveTermLemma-proof = main X refl
