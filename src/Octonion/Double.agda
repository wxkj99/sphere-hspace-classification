{-# OPTIONS --cubical --safe --guardedness #-}
{-# OPTIONS --cubical --safe #-}
{-
  Generalized Buchholtz–Rijke Def. 4.8:  an H-space S with associativity and
  left/right division, plus a universal diamond family D(1,x;1,x) on S * S,
  gives an H-space structure on  join S S.  Instantiated at S₊ 7, together with
  the (non-associative) Hopf construction: a family over S₊ 8 with fibre S₊ 7
  and total space ≃ S₊ 15.
-}
module Octonion.Double where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws renaming (assoc to ∙assoc)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Nat
open import Cubical.HITs.Join
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.PropositionalTruncation renaming (rec to pRec)
open import Cubical.Homotopy.HSpace

open import Quaternion.Diamond
  using (Diamond ; diamondA ; diamondB ; twist ; moveD ; mapD ; jmap)

private variable
  ℓ ℓ' : Level

------------------------------------------------------------------------
-- (2) the universal diamond family over a suspension, and its transport

module _ {A : Type ℓ} where
  UA : (x : Susp A) → Diamond {A = Susp A} {C = Susp A} south x north x
  UA north = diamondB south north north
  UA south = diamondA south north south
  UA (merid a i) = twist south north (merid a) i

module _ {A : Type ℓ} {S : Type ℓ'} (e : S) (Φ : Susp A ≃ S)
         (pN : fst Φ north ≡ e) (pS : fst Φ south ≡ e) where
  USusp : (x : S) → Diamond {A = S} {C = S} e x e x
  USusp y = moveD pS (secEq Φ y) pN (secEq Φ y)
                  (mapD (fst Φ) (fst Φ) (UA (invEq Φ y)))

------------------------------------------------------------------------
-- (1) the doubling

module Double {ℓ} (S : Type ℓ) (e : S) (_·_ : S → S → S)
  (lu : ∀ x → e · x ≡ x) (ru : ∀ x → x · e ≡ x)
  (assoc : ∀ x y z → (x · y) · z ≡ x · (y · z))
  (isEqL : ∀ a → isEquiv (a ·_)) (isEqR : ∀ a → isEquiv (_· a))
  (US : (x : S) → Diamond {A = S} {C = S} e x e x)
  where

  L≃ R≃ : S → S ≃ S
  L≃ a = (a ·_) , isEqL a
  R≃ a = (_· a) , isEqR a

  _\\_ _//_ : S → S → S
  a \\ w = invEq (L≃ a) w
  w // b = invEq (R≃ b) w

  secL : ∀ a w → a · (a \\ w) ≡ w
  secL a = secEq (L≃ a)
  secR : ∀ b w → (w // b) · b ≡ w
  secR b = secEq (R≃ b)
  retR : ∀ b u → (u · b) // b ≡ u
  retR b = retEq (R≃ b)

  divRe : ∀ b → b // e ≡ b
  divRe b = sym (ru (b // e)) ∙ secR e b

  key : ∀ b c d → d · ((d \\ b) // c) ≡ b // c
  key b c d = sym (retR c _)
            ∙ cong (_// c) (assoc d ((d \\ b) // c) c
                            ∙ cong (d ·_) (secR c (d \\ b)) ∙ secL d b)

  -- the glue/glue filler
  fill₇ : (a b c d : S) → Diamond (a · c) (d \\ b) (d · a) (b // c)
  fill₇ a b c d = moveD α α' β β' (mapD f g (US x))
    where
    x = a \\ ((d \\ b) // c)
    f g : S → S
    f y = (a · y) · c
    g y = d · (a · y)
    α : f e ≡ a · c
    α = cong (_· c) (ru a)
    α' : f x ≡ d \\ b
    α' = cong (_· c) (secL a ((d \\ b) // c)) ∙ secR c (d \\ b)
    β : g e ≡ d · a
    β = cong (d ·_) (ru a)
    β' : g x ≡ b // c
    β' = cong (d ·_) (secL a ((d \\ b) // c)) ∙ key b c d

  -- corner formulas:  (a,·)(c,·) = a·c ;  inl a · inr d = d·a ;
  --                   inr b · inl c = b / c ;  inr b · inr d = d \ b
  µ₇ : join S S → join S S → join S S
  µ₇ (inl a) (inl c) = inl (a · c)
  µ₇ (inl a) (inr d) = inr (d · a)
  µ₇ (inl a) (push c d j) = push (a · c) (d · a) j
  µ₇ (inr b) (inl c) = inr (b // c)
  µ₇ (inr b) (inr d) = inl (d \\ b)
  µ₇ (inr b) (push c d j) = push (d \\ b) (b // c) (~ j)
  µ₇ (push a b i) (inl c) = push (a · c) (b // c) i
  µ₇ (push a b i) (inr d) = push (d \\ b) (d · a) (~ i)
  µ₇ (push a b i) (push c d j) = fill₇ a b c d i j

  -- a right unit law that is coherent with the left one at e
  private
    ε : e ≡ e
    ε = invEq (congEquiv (L≃ e)) (lu e ∙ sym (ru e))

  ru' : ∀ x → x · e ≡ x
  ru' x = cong (x ·_) ε ∙ ru x

  ru'e : ru' e ≡ lu e
  ru'e = cong (_∙ ru e) (secEq (congEquiv (L≃ e)) (lu e ∙ sym (ru e)))
       ∙ sym (∙assoc (lu e) (sym (ru e)) (ru e))
       ∙ cong (lu e ∙_) (lCancel (ru e)) ∙ sym (rUnit (lu e))

  jinl jinr : S → join S S
  jinl = inl
  jinr = inr

  µ₇-lUnit : (w : join S S) → µ₇ (inl e) w ≡ w
  µ₇-lUnit (inl c) = cong jinl (lu c)
  µ₇-lUnit (inr d) = cong jinr (ru' d)
  µ₇-lUnit (push c d j) t = push (lu c t) (ru' d t) j

  µ₇-rUnit : (w : join S S) → µ₇ w (inl e) ≡ w
  µ₇-rUnit (inl a) = cong jinl (ru' a)
  µ₇-rUnit (inr b) = cong jinr (divRe b)
  µ₇-rUnit (push a b i) t = push (ru' a t) (divRe b t) i

  HSpace₇ : HSpace (join S S , inl e)
  HSpace.μ HSpace₇ = µ₇
  HSpace.μₗ HSpace₇ = µ₇-lUnit
  HSpace.μᵣ HSpace₇ = µ₇-rUnit
  HSpace.μₗᵣ HSpace₇ = cong (cong jinl) (sym ru'e)

------------------------------------------------------------------------
-- (3) Hopf construction for a (not necessarily associative) connected
--     H-space; adapted from Cubical.Homotopy.Hopf, which assumes
--     associativity only for later parts.

module HopfNA {ℓ : Level} {A : Pointed ℓ} (e : HSpace A)
              (conA : (x y : typ A) → ∥ x ≡ y ∥₁) where
  open HSpace e

  isEquiv-μ : (x : typ A) → isEquiv (λ z → μ z x)
  isEquiv-μ x = pRec (isPropIsEquiv _)
                     (J (λ x _ → isEquiv (λ z → μ z x))
                       (subst isEquiv (funExt (λ z → sym (μᵣ z)))
                                      (idIsEquiv (typ A))))
                     (conA (pt A) x)

  isEquiv-μ' : (x : typ A) → isEquiv (μ x)
  isEquiv-μ' x =
    pRec (isPropIsEquiv _)
          (J (λ x _ → isEquiv (μ x))
            (subst isEquiv (funExt (λ x → sym (μₗ x))) (idIsEquiv (typ A))))
          (conA (pt A) x)

  μ-eq : (x : typ A) → typ A ≃ typ A
  μ-eq x = (λ z → μ z x) , (isEquiv-μ x)

  μ-eq' : (x : typ A) → typ A ≃ typ A
  μ-eq' x = μ x , isEquiv-μ' x

  Hopf : Susp (typ A) → Type ℓ
  Hopf north = typ A
  Hopf south = typ A
  Hopf (merid a i₁) = ua (μ-eq a) i₁

  TotalSpaceHopfPush : Type _
  TotalSpaceHopfPush =
    Pushout {A = typ A × typ A} fst λ x → μ (fst x) (snd x)

  TotalSpaceHopfPush→TotalSpace :
    TotalSpaceHopfPush → Σ[ x ∈ Susp (typ A) ] Hopf x
  TotalSpaceHopfPush→TotalSpace (inl x) = north , x
  TotalSpaceHopfPush→TotalSpace (inr x) = south , x
  TotalSpaceHopfPush→TotalSpace (push (x , y) i₁) =
    merid y i₁ , ua-gluePt (μ-eq y) i₁ x

  private
    retEq≡secEq : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B)
                  → (x : _) → secEq e (e .fst x) ≡ cong (e .fst) (retEq e x)
    retEq≡secEq {A = A} =
      EquivJ (λ B e → (x : _) → secEq e (e .fst x) ≡ cong (e .fst) (retEq e x))
             λ _ → refl

  joinIso₁ : Iso (TotalSpaceHopfPush) (join (typ A) (typ A))
  joinIso₁ = theIso
    where
    F : TotalSpaceHopfPush → join (typ A) (typ A)
    F (inl x) = inl x
    F (inr x) = inr x
    F (push (a , x) i) = push a (μ a x) i

    G : join (typ A) (typ A) → TotalSpaceHopfPush
    G (inl x) = inl x
    G (inr x) = inr x
    G (push a b i) =
      (push (a , invEq (μ-eq' a) b) ∙ cong inr (secEq (μ-eq' a) b)) i

    s : section F G
    s (inl x) = refl
    s (inr x) = refl
    s (push a b i) j =
      hcomp (λ k → λ { (i = i0) → inl a
                      ; (i = i1) → inr (secEq (μ-eq' a) b (j ∨ k))
                      ; (j = i0) → F (compPath-filler
                                       (push (a , invEq (μ-eq' a) b))
                                       (cong inr (secEq (μ-eq' a) b)) k i)
                      ; (j = i1) → push a b i})
        (hcomp (λ k → λ { (i = i0) → inl a
                      ; (i = i1) → inr (secEq (μ-eq' a) b (~ k ∨ j))
                      ; (j = i0) → push a (secEq (μ-eq' a) b (~ k)) i
                      ; (j = i1) → push a b i})
               (push a b i))

    r : retract F G
    r (inl x) = refl
    r (inr x) = refl
    r (push (x , y) i) j =
      hcomp (λ k → λ { (i = i0) → inl x
                      ; (i = i1) → inr (μ x y)
                      ; (j = i0) → (push (x , invEq (μ-eq' x) (μ x y))
                                  ∙ (λ i₁ → inr (retEq≡secEq (μ-eq' x) y (~ k) i₁))) i
                      ; (j = i1) → push (x , y) i})
         (hcomp (λ k → λ { (i = i0) → inl x
                      ; (i = i1) → inr (μ x (retEq (μ-eq' x) y k))
                      ; (j = i1) → push (x , retEq (μ-eq' x) y k) i})
                ((push (x , invEq (μ-eq' x) (μ x y))) i))

    theIso : Iso TotalSpaceHopfPush (join (typ A) (typ A))
    Iso.fun theIso = F
    Iso.inv theIso = G
    Iso.sec theIso = s
    Iso.ret theIso = r

  isEquivTotalSpaceHopfPush→TotalSpace :
    isEquiv TotalSpaceHopfPush→TotalSpace
  isEquivTotalSpaceHopfPush→TotalSpace =
    isoToIsEquiv theIso
    where
    inv' : _ → _
    inv' (north , y) = inl y
    inv' (south , y) = inr y
    inv' (merid a i , y) =
      hcomp (λ k → λ { (i = i0) → push (y , a) (~ k)
                      ; (i = i1) → inr y})
            (inr (ua-unglue (μ-eq a) i y))

    sect : (x : _) → TotalSpaceHopfPush→TotalSpace (inv' x) ≡ x
    sect (north , x) = refl
    sect (south , x) = refl
    sect (merid a i , y) j =
      hcomp (λ k → λ { (i = i0) → merid a (~ k ∧ ~ j)
                                  , ua-gluePt (μ-eq a) (~ k ∧ ~ j) y
                      ; (i = i1) → south , y
                      ; (j = i0) →
                        TotalSpaceHopfPush→TotalSpace
                         (hfill (λ k → λ { (i = i0) → push (y , a) (~ k)
                                          ; (i = i1) → inr y})
                                (inS (inr (ua-unglue (μ-eq a) i y)))
                                k)
                      ; (j = i1) → merid a i , y})
            ((merid a (i ∨ ~ j)) , lem (μ-eq a) i j y)
      where
      lem : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) →
                PathP (λ i → PathP (λ j → (y : ua e i) → ua e (i ∨ ~ j))
                 (λ y → ua-unglue e i y)
                 λ y → y)
                 (λ j y → ua-gluePt e (~ j) y)
                 refl
      lem {A = A} {B = B} =
        EquivJ (λ B e → PathP (λ i → PathP (λ j → (y : ua e i) → ua e (i ∨ ~ j))
          (λ y → ua-unglue e i y)
           λ y → y)
           (λ j y → ua-gluePt e (~ j) y)
           refl)
           λ i j a → ua-gluePt (idEquiv B) (i ∨ ~ j) (ua-unglue (idEquiv B) i a)

    retr : retract TotalSpaceHopfPush→TotalSpace inv'
    retr (inl x) = refl
    retr (inr x) = refl
    retr (push (x , y) i) j =
      hcomp (λ k → λ { (i = i0) → push (x , y) (~ k)
                      ; (i = i1) → inr (μ x y)
                      ; (j = i1) → push (x , y) (i ∨ ~ k)})
            (inr (μ x y))

    theIso : Iso TotalSpaceHopfPush (Σ (Susp (typ A)) Hopf)
    Iso.fun theIso = TotalSpaceHopfPush→TotalSpace
    Iso.inv theIso = inv'
    Iso.sec theIso = sect
    Iso.ret theIso = retr

  IsoTotalSpaceJoin : Iso (Σ[ x ∈ Susp (typ A) ] Hopf x) (join (typ A) (typ A))
  IsoTotalSpaceJoin =
    compIso (equivToIso (invEquiv (_ , isEquivTotalSpaceHopfPush→TotalSpace)))
            joinIso₁

------------------------------------------------------------------------
-- instantiation: S₊ 7 and the octonionic Hopf family

joinIso : ∀ {ℓ ℓ' ℓ'' ℓ'''} {A : Type ℓ} {C : Type ℓ'} {A' : Type ℓ''} {C' : Type ℓ'''}
        → Iso A A' → Iso C C' → Iso (join A C) (join A' C')
Iso.fun (joinIso f h) = jmap (Iso.fun f) (Iso.fun h)
Iso.inv (joinIso f h) = jmap (Iso.inv f) (Iso.inv h)
Iso.sec (joinIso f h) (inl a) = cong inl (Iso.sec f a)
Iso.sec (joinIso f h) (inr c) = cong inr (Iso.sec h c)
Iso.sec (joinIso f h) (push a c i) t = push (Iso.sec f a t) (Iso.sec h c t) i
Iso.ret (joinIso f h) (inl a) = cong inl (Iso.ret f a)
Iso.ret (joinIso f h) (inr c) = cong inr (Iso.ret h c)
Iso.ret (joinIso f h) (push a c i) t = push (Iso.ret f a t) (Iso.ret h c t) i

connS7 : (x y : S₊ 7) → ∥ x ≡ y ∥₁
connS7 = sphereElim 6 (λ _ → isProp→isOfHLevelSuc 6 (isPropΠ λ _ → squash₁))
           (sphereElim 6 (λ _ → isProp→isOfHLevelSuc 6 squash₁) ∣ refl ∣₁)

-- Hypotheses: an associative H-space with division on a type S ≃ S₊ 3.
module Octonionic (S : Type) (e : S) (_·_ : S → S → S)
  (lu : ∀ x → e · x ≡ x) (ru : ∀ x → x · e ≡ x)
  (assoc : ∀ x y z → (x · y) · z ≡ x · (y · z))
  (isEqL : ∀ a → isEquiv (a ·_)) (isEqR : ∀ a → isEquiv (_· a))
  (ψ : S ≃ S₊ 3)
  where

  -- S₊ 3 = Susp (S₊ 2); move the poles to e by a right translation
  private
    Φ₀ : Susp (S₊ 2) ≃ S
    Φ₀ = invEquiv ψ
    w = (fst Φ₀ north) \\' e
      where _\\'_ : S → S → S
            a \\' v = invEq ((a ·_) , isEqL a) v
    Φ : Susp (S₊ 2) ≃ S
    Φ = compEquiv Φ₀ ((_· w) , isEqR w)
    pN : fst Φ north ≡ e
    pN = secEq ((fst Φ₀ north ·_) , isEqL (fst Φ₀ north)) e
    pS : fst Φ south ≡ e
    pS = cong (fst Φ) (sym (merid (ptSn 2))) ∙ pN

  open Double S e _·_ lu ru assoc isEqL isEqR (USusp e Φ pN pS) public

  -- the H-space on join S S, transported to S₊ 7
  Θ : join S S ≃ S₊ 7
  Θ = isoToEquiv (compIso (joinIso (equivToIso ψ) (equivToIso ψ)) (IsoSphereJoin 3 3))

  HSpaceS7 : HSpace (S₊ 7 , fst Θ (inl e))
  HSpaceS7 = subst HSpace (ua∙ {A = join S S , inl e} {B = S₊ 7 , fst Θ (inl e)} Θ refl) HSpace₇

  -- octonionic Hopf family over S₊ 8 = Susp (S₊ 7), fibre S₊ 7,
  -- total space ≃ join (S₊ 7) (S₊ 7) ≃ S₊ 15
  open HopfNA {A = S₊ 7 , fst Θ (inl e)} HSpaceS7 connS7 public
    renaming (Hopf to HopfO ; IsoTotalSpaceJoin to IsoTotalSpaceJoinO)

  HopfO-fibre : HopfO north ≡ S₊ 7
  HopfO-fibre = refl

  TotalSpaceO≅S15 : Iso (Σ[ x ∈ S₊ 8 ] HopfO x) (S₊ 15)
  TotalSpaceO≅S15 = compIso IsoTotalSpaceJoinO (IsoSphereJoin 7 7)
