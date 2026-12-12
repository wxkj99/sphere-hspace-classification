{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.HopfCubeSusp where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma using (ΣPathP; Σ-syntax; _×_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
  using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; cong-∙)
open import Cubical.Data.Nat
  using (ℕ; zero; suc; _+_; _·_; +-comm; +-assoc; isSetℕ; isEvenT)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum using (_⊎_; inl)
open import Cubical.Data.Int using (ℤ; pos; negsuc)
open import Cubical.HITs.Sn
  using (S₊; S₊∙; ptSn; sphereConnected; SuspS¹-hom; SuspS¹-inv; commS¹; σS)
open import Cubical.HITs.Sn.Multiplication
  using (IsoSphereJoin; _⌣S_; comm⌣S; assoc⌣S; S^-even)
open import Cubical.HITs.S1 using (S¹; base; loop; invLooper) renaming (_·_ to _*₁_)
open import Cubical.HITs.Susp
  using (north; south; merid; suspFun; suspFun∙Comp; toSusp; toSuspPointed)
import Cubical.HITs.Join as Join
import Cubical.HITs.Pushout.Base as PO
open import Cubical.HITs.SmashProduct.Base using (⋀^→Homogeneous≡)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Connected
  using (isConnected; isConnectedPath; isConnectedCong; isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'Hom; botᵣ; bot□; isConnectedSuspMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Hopf using (module S¹Hopf)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Quaternion.Instance using (K2; S³'; σ₀)
open import Quaternion.Sphere using (ΩK2IsoS¹)
open import Quaternion.Diamond using (jmap)
open import Geometry.TotalPathJoin
  using (E₀≃S²; totalPathJoin-fiber; fiberHopf)
open import Geometry.QuaternionCoordinates using (ι)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import Obstruction.TripleHopf using (X; h; h∙; V; H³)
open import Obstruction.SphereRepresentative
  using (e₂; e₃; e₆; e₉; D₉∙; HopfCube₉₆∙)
open import Sphere.MooreAlgebra using (η₄; η₅)
open import Sphere.MooreTwo using (suspMap-normalize)

-- The actual fibre inclusion, in precisely the sphere coordinates used
-- by Obstruction.SphereRepresentative (not an independently chosen map).
hSphere : S₊∙ 3 →∙ S₊∙ 2
hSphere = ≃∙map e₂ ∘∙ (h∙ ∘∙ ≃∙map (invEquiv∙ e₃))

private
  circle : (0ₖ 2 ≡ 0ₖ 2) → S¹
  circle = Iso.fun ΩK2IsoS¹

  hopfJoin : Join.join S¹ S¹ → S₊ 2
  hopfJoin x = fst (S¹Hopf.JoinS¹S¹→TotalHopf x)

opaque
  -- The inverse of circle is definitionally σ₀. The library's two
  -- suspension-circle laws compute multiplication and inversion in ΩK2.
  circle-difference : (p q : Path K2 (0ₖ 2) (0ₖ 2))
    → circle (q ∙ sym p) ≡ invLooper (circle p) *₁ circle q
  circle-difference p q =
    cong circle
      (cong₂ _∙_ (sym (Iso.ret ΩK2IsoS¹ q))
        (cong sym (sym (Iso.ret ΩK2IsoS¹ p)))
      ∙ cong (σ₀ (circle q) ∙_) (sym (SuspS¹-inv (circle p)))
      ∙ sym (SuspS¹-hom (circle q) (invLooper (circle p))))
    ∙ Iso.sec ΩK2IsoS¹ (circle q *₁ invLooper (circle p))
    ∙ commS¹ (circle q) (invLooper (circle p))

  fiberHopf-circle : (x : S³')
    → suspFun circle (fiberHopf K2 (0ₖ 2) (0ₖ 2) (0ₖ 2) x)
      ≡ hopfJoin (jmap circle circle x)
  fiberHopf-circle (Join.inl p) = refl
  fiberHopf-circle (Join.inr q) = refl
  fiberHopf-circle (Join.push p q j) i = merid (circle-difference p q i) j

  h-coordinate : (x : S³')
    → fst (≃∙map e₂) (h x) ≡ fst E₀≃S² (ι x)
  h-coordinate x =
    sym (secEq E₀≃S² (fst (≃∙map e₂) (h x)))
    ∙ cong (fst E₀≃S²) (secEq V (ι x))

  h-Hopf-forward : (x : S³')
    → fst (≃∙map e₂) (h x) ≡ fst HopfMap (fst (≃∙map e₃) x)
  h-Hopf-forward x = h-coordinate x
    ∙ cong (suspFun circle) (totalPathJoin-fiber K2 (0ₖ 2) (0ₖ 2) (0ₖ 2) x)
    ∙ fiberHopf-circle x
    ∙ sym (cong hopfJoin (Iso.ret (IsoSphereJoin 1 1) (jmap circle circle x)))

  h-Hopf-underlying : fst hSphere ≡ fst HopfMap
  h-Hopf-underlying = funExt λ x →
    h-Hopf-forward (invEq (fst e₃) x)
    ∙ cong (fst HopfMap) (secEq (fst e₃) x)

  -- Simply connected targets, rather than isHomogeneous (which is an
  -- H-space-strength assumption), suffice for equality of pointed classes.
  simply-connected-class-equal : {A Y : Pointed₀}
    → isConnected 3 (typ Y) → (f g : A →∙ Y)
    → fst f ≡ fst g → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
  simply-connected-class-equal {A = A} {Y = Y} conn f g p =
    J (λ g p → (q : g (pt A) ≡ pt Y)
      → ST.∣ f ∣₂ ≡ ST.∣ (g , q) ∣₂)
      (λ q → TR.rec (ST.squash₂ _ _)
        (λ r → cong ST.∣_∣₂ (ΣPathP (refl , r)))
        (isConnectedPath 1 (isConnectedPath 2 conn _ _) (snd f) q .fst))
      p (snd g)

  -- The sign is positive for these explicit coordinates. No Hopf-invariant
  -- computation or new long exact sequence is required.
  h-Hopf-class : ST.∣ hSphere ∣₂ ≡ ST.∣ HopfMap ∣₂
  h-Hopf-class = simply-connected-class-equal (sphereConnected 2)
    hSphere HopfMap h-Hopf-underlying

η₃ : S₊∙ 4 →∙ S₊∙ 3
η₃ = suspMap 2 HopfMap

η₆ : S₊∙ 7 →∙ S₊∙ 6
η₆ = suspMap 5 η₅

η₇ : S₊∙ 8 →∙ S₊∙ 7
η₇ = suspMap 6 η₆

η₈ : S₊∙ 9 →∙ S₊∙ 8
η₈ = suspMap 7 η₇

β₃-map : S₊∙ 6 →∙ S₊∙ 3
β₃-map = η₃ ∘∙ (η₄ ∘∙ η₅)

β₃ : fst (π'Gr 5 (S₊∙ 3))
β₃ = ST.∣ β₃-map ∣₂

-- These β and E³ definitions match Sphere.Endgame definitionally.
β : fst (π'Gr 5 (S₊∙ 3))
β = β₃

-- Explicit source degrees 6, 7, 8 for the three applications of E.
E³ : GroupHom (π'Gr 5 (S₊∙ 3)) (π'Gr 8 (S₊∙ 6))
E³ = compGroupHom (suspMapπ'Hom 5)
  (compGroupHom (suspMapπ'Hom 6) (suspMapπ'Hom 7))

E³-map : S₊∙ 6 →∙ S₊∙ 3 → S₊∙ 9 →∙ S₊∙ 6
E³-map f = suspMap 7 (suspMap 6 (suspMap 5 f))

opaque
  suspMap-compose : (m n : ℕ) {A : Pointed₀}
    (f : S₊∙ (suc m) →∙ A) (g : S₊∙ (suc n) →∙ S₊∙ (suc m))
    → suspMap n (f ∘∙ g) ≡ suspMap m f ∘∙ suspMap n g
  suspMap-compose m n f g = suspMap-normalize n (f ∘∙ g)
    ∙ suspFun∙Comp (fst f) (fst g)
    ∙ cong₂ _∘∙_ (sym (suspMap-normalize m f)) (sym (suspMap-normalize n g))

  E³-β₃-map : E³-map β₃-map ≡ η₆ ∘∙ (η₇ ∘∙ η₈)
  E³-β₃-map =
    cong (λ f → suspMap 7 (suspMap 6 f))
      (suspMap-compose 3 5 η₃ (η₄ ∘∙ η₅)
      ∙ cong (η₄ ∘∙_) (suspMap-compose 4 5 η₄ η₅))
    ∙ cong (suspMap 7)
      (suspMap-compose 4 6 η₄ (η₅ ∘∙ η₆)
      ∙ cong (η₅ ∘∙_) (suspMap-compose 5 6 η₅ η₆))
    ∙ suspMap-compose 5 7 η₅ (η₆ ∘∙ η₇)
    ∙ cong (η₆ ∘∙_) (suspMap-compose 6 7 η₆ η₇)

  E³-β₃ : fst E³ β₃ ≡ ST.∣ η₆ ∘∙ (η₇ ∘∙ η₈) ∣₂
  E³-β₃ = cong ST.∣_∣₂ E³-β₃-map

-- Suspension in a form whose indices match the left sphere coordinate.
-- The separate k = 1 clause accounts for S₊ 1 being the circle HIT.
ES : (k n m : ℕ) → (S₊∙ (suc n) →∙ S₊∙ (suc m))
  → S₊∙ (k + suc n) →∙ S₊∙ (k + suc m)
ES zero n m f = f
ES (suc zero) n m f = suspMap n f
ES (suc (suc k)) n m f = suspMap (k + suc n) (ES (suc k) n m f)

opaque
  σ-suspMap : (n : ℕ) {A : Pointed₀} (f : S₊∙ (suc n) →∙ A)
    (x : S₊ (suc n))
    → cong (fst (suspMap n f)) (σS x) ≡ toSusp A (fst f x)
  σ-suspMap n {A} f x =
    cong-∙ (fst (suspMap n f)) (merid x) (sym (merid (ptSn (suc n))))
    ∙ cong (toSusp A (fst f x) ∙_)
      (cong sym (cong (toSusp A) (snd f) ∙ rCancel (merid (pt A))))
    ∙ sym (rUnit (toSusp A (fst f x)))

  -- id_{S^k} smash f is the k-fold suspension of f, on tuple values.
  right-natural : (k n m : ℕ) (f : S₊∙ (suc n) →∙ S₊∙ (suc m))
    (x : S₊ k) (y : S₊ (suc n))
    → x ⌣S fst f y ≡ fst (ES k n m f) (x ⌣S y)
  right-natural zero n m f false y = refl
  right-natural zero n m f true y = sym (snd f)
  right-natural (suc zero) n m f base y = refl
  right-natural (suc zero) n m f (loop j) y i =
    (sym (σ-suspMap n f y)) i j
  right-natural (suc (suc k)) n m f north y = refl
  right-natural (suc (suc k)) n m f south y = refl
  right-natural (suc (suc k)) n m f (merid x j) y i =
    (cong σS (right-natural (suc k) n m f x y)
      ∙ sym (σ-suspMap (k + suc n) (ES (suc k) n m f) (x ⌣S y))) i j

  nat-cast-loop : (n : ℕ) (p : n ≡ n) (x : S₊ n) → subst S₊ p x ≡ x
  nat-cast-loop n p x =
    cong (λ q → subst S₊ q x) (isSetℕ n n p refl) ∙ transportRefl x

  nat-pathp : (n : ℕ) (p : n ≡ n) {x y : S₊ n}
    → PathP (λ i → S₊ (p i)) x y → x ≡ y
  nat-pathp n p {x} q = sym (nat-cast-loop n p x) ∙ fromPathP q

  comm-even : (n m : ℕ) → isEvenT (m · n) → (x : S₊ n) (y : S₊ m)
    → x ⌣S y ≡ subst S₊ (+-comm m n) (y ⌣S x)
  comm-even n m even x y = comm⌣S x y
    ∙ cong (subst S₊ (+-comm m n)) (S^-even (m · n) (y ⌣S x) even)

  -- Only even-dimensional factors are moved. Thus all the signs in
  -- this particular ordering of the paper's factorization are +1.
  first-factor : (f : S₊∙ 3 →∙ S₊∙ 2) (x : S₊ 3) (a b : S₊ 2)
    → (fst f x ⌣S a) ⌣S b ≡ fst (ES 4 2 1 f) ((x ⌣S a) ⌣S b)
  first-factor f x a b =
    sym (nat-pathp 6 (+-assoc 2 2 2) (assoc⌣S (fst f x) a b))
    ∙ comm-even 2 4 tt (fst f x) (a ⌣S b)
    ∙ nat-cast-loop 6 (+-comm 4 2) ((a ⌣S b) ⌣S fst f x)
    ∙ right-natural 4 2 1 f (a ⌣S b) x
    ∙ cong (fst (ES 4 2 1 f))
      (comm-even 4 3 tt (a ⌣S b) x
      ∙ nat-cast-loop 7 (+-comm 3 4) (x ⌣S (a ⌣S b))
      ∙ nat-pathp 7 (+-assoc 3 2 2) (assoc⌣S x a b))

  middle-factor : (f : S₊∙ 3 →∙ S₊∙ 2) (x y : S₊ 3) (c : S₊ 2)
    → (x ⌣S fst f y) ⌣S c ≡ fst (ES 5 2 1 f) ((x ⌣S y) ⌣S c)
  middle-factor f x y c =
    comm-even 5 2 tt (x ⌣S fst f y) c
    ∙ nat-cast-loop 7 (+-comm 2 5) (c ⌣S (x ⌣S fst f y))
    ∙ nat-pathp 7 (+-assoc 2 3 2) (assoc⌣S c x (fst f y))
    ∙ right-natural 5 2 1 f (c ⌣S x) y
    ∙ cong (fst (ES 5 2 1 f))
      (sym (nat-pathp 8 (+-assoc 2 3 3) (assoc⌣S c x y))
      ∙ comm-even 2 6 tt c (x ⌣S y)
      ∙ nat-cast-loop 8 (+-comm 6 2) ((x ⌣S y) ⌣S c))

  triple-tuple : (f : S₊∙ 3 →∙ S₊∙ 2) (x y z : S₊ 3)
    → (fst f x ⌣S fst f y) ⌣S fst f z
      ≡ fst (ES 4 2 1 f)
        (fst (ES 5 2 1 f) (fst (ES 6 2 1 f) ((x ⌣S y) ⌣S z)))
  triple-tuple f x y z = first-factor f x (fst f y) (fst f z)
    ∙ cong (fst (ES 4 2 1 f))
      (middle-factor f x y (fst f z)
      ∙ cong (fst (ES 5 2 1 f)) (right-natural 6 2 1 f (x ⌣S y) z))

η₆₇₈ : S₊∙ 9 →∙ S₊∙ 6
η₆₇₈ = η₆ ∘∙ (η₇ ∘∙ η₈)

opaque
  unfolding e₆
  e₆-triple : (x y z : S³')
    → fst (≃∙map e₆) (H³ (PO.inr (PO.inr (x , y) , z)))
      ≡ (fst (≃∙map e₂) (h x) ⌣S fst (≃∙map e₂) (h y))
        ⌣S fst (≃∙map e₂) (h z)
  e₆-triple x y z = refl

opaque
  unfolding e₉
  e₉-triple : (x y z : S³')
    → fst (≃∙map e₉) (PO.inr (PO.inr (x , y) , z))
      ≡ (fst (≃∙map e₃) x ⌣S fst (≃∙map e₃) y) ⌣S fst (≃∙map e₃) z
  e₉-triple x y z = refl

opaque
  actual-triple-tuple : (x y z : S³')
    → fst (≃∙map e₆) (H³ (PO.inr (PO.inr (x , y) , z)))
      ≡ fst η₆₇₈ (fst (≃∙map e₉) (PO.inr (PO.inr (x , y) , z)))
  actual-triple-tuple x y z = e₆-triple x y z
    ∙ cong₂ _⌣S_
      (cong₂ _⌣S_ (h-Hopf-forward x) (h-Hopf-forward y)) (h-Hopf-forward z)
    ∙ triple-tuple HopfMap
      (fst (≃∙map e₃) x) (fst (≃∙map e₃) y) (fst (≃∙map e₃) z)
    ∙ cong (fst η₆₇₈) (sym (e₉-triple x y z))

  -- Loop spaces really are homogeneous. We use the suspension unit here,
  -- not an unavailable H-space structure on the even sphere S⁶.
  smash-after-unit :
    (λ (x : typ D₉∙) → σS (fst (≃∙map e₆) (H³ x)))
      ≡ (λ x → σS (fst η₆₇₈ (fst (≃∙map e₉) x)))
  smash-after-unit = ⋀^→Homogeneous≡ 2 (λ _ → X)
    (isHomogeneousPath (S₊ 7) (σS (fst (≃∙map e₆) (H³ (PO.inl tt)))))
    (λ { ((x , y) , z) → cong σS (actual-triple-tuple x y z) })

  cube-after-unit : toSuspPointed (S₊∙ 6) ∘∙ HopfCube₉₆∙
    ≡ toSuspPointed (S₊∙ 6) ∘∙ η₆₇₈
  cube-after-unit = →∙Homogeneous≡ (isHomogeneousPath (S₊ 7) refl)
    (funExt λ x → funExt⁻ smash-after-unit (invEq (fst e₉) x)
      ∙ cong (σS ∘ fst η₆₇₈) (secEq (fst e₉) x))

  suspended-cube : suspMap 8 HopfCube₉₆∙ ≡ suspMap 8 η₆₇₈
  suspended-cube = bot□ 8 HopfCube₉₆∙
    ∙ cong (botᵣ {A = S₊∙ 6} 9) cube-after-unit
    ∙ sym (bot□ 8 η₆₇₈)

  -- Freudenthal: suspMap on S⁹ →∙ S⁶ is 3-connected, since
  -- (5 + 6) - 8 = 3. Its map on paths is at least 1-connected.
  -- Thus an actual equality after suspension reflects to equality of
  -- set-truncated pointed maps, without a choice of a desuspension.
  reflect-suspension₉₆ : (f g : S₊∙ 9 →∙ S₊∙ 6)
    → suspMap 8 f ≡ suspMap 8 g → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
  reflect-suspension₉₆ f g p = TR.rec (ST.squash₂ _ _)
    (λ q → cong ST.∣_∣₂ (fst q))
    (isConnectedCong 1 (suspMap {A = S₊∙ 6} 8)
      (isConnectedFunSubtr 2 1 (suspMap {A = S₊∙ 6} 8)
        (isConnectedSuspMap 8 5)) {a₀ = f} {a₁ = g} p .fst)

  HopfCube-η₆₇₈ : ST.∣ HopfCube₉₆∙ ∣₂ ≡ ST.∣ η₆₇₈ ∣₂
  HopfCube-η₆₇₈ = reflect-suspension₉₆ HopfCube₉₆∙ η₆₇₈ suspended-cube

  HopfCube-desusp-positive : ST.∣ HopfCube₉₆∙ ∣₂ ≡ fst E³ β₃
  HopfCube-desusp-positive = HopfCube-η₆₇₈ ∙ sym E³-β₃

-- Exact interface requested by Sphere.Endgame. The positive sign is
-- supplied explicitly; the outer truncation does not conceal an input.
HopfCube-desusp : PT.∥ Σ[ s ∈ ℤ ]
  ((s ≡ pos 1) ⊎ (s ≡ negsuc 0)) ×
  (ST.∣ HopfCube₉₆∙ ∣₂ ≡ (s ℤ[ π'Gr 8 (S₊∙ 6) ]· fst E³ β)) ∥₁
HopfCube-desusp = PT.∣ pos 1 , inl refl ,
  (HopfCube-desusp-positive
    ∙ sym (GroupStr.·IdR (snd (π'Gr 8 (S₊∙ 6))) (fst E³ β))) ∣₁
