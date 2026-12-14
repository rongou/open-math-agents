import OMAStatements.S_mo_77094
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.CategoryTheory.Functor.OfSequence

/-
Crux. For all dualizing maps A and B and all p : A ⟶ B, there exist a
dualizing map Z and arrows i : A ⟶ Z and q : Z ⟶ B with i ≫ q = p,
such that q is degreewise surjective on both complexes, both component
maps of q are quasi-isomorphisms, and for every dualizing map C and D,
every r : C ⟶ D with those same surjectivity and quasi-isomorphism
properties, and every f : A ⟶ C and g : Z ⟶ D with f ≫ r = i ≫ g,
there exists l : Z ⟶ C with i ≫ l = f and l ≫ r = g.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open CategoryTheory.MorphismProperty
open OMA.S_mo_77094

universe u

namespace OMA.DualizingPresentation

private abbrev Gr := Bool × ℤ
private abbrev alg (i : ℤ) : Gr := (true, i)
private abbrev mod (i : ℤ) : Gr := (false, i)

private abbrev complex (X : DualizingMap.{u}) (b : Bool) : RationalComplex.{u} :=
  b.rec X.moduleComplex X.algebra.complex

private abbrev carrier (X : DualizingMap.{u}) (s : Gr) := (complex X s.1).X s.2

private inductive Term (Γ : Gr → Type u) : Gr → Type u
  | gen {s} (x : Γ s) : Term Γ s
  | zero (s) : Term Γ s
  | add {s} (x y : Term Γ s) : Term Γ s
  | smul {s} (r : ℚ) (x : Term Γ s) : Term Γ s
  | d (b : Bool) (i j : ℤ) (x : Term Γ (b, i)) : Term Γ (b, j)
  | one : Term Γ (alg 0)
  | mul (i j : ℤ) (x : Term Γ (alg i)) (y : Term Γ (alg j)) : Term Γ (alg (i+j))
  | act (i j : ℤ) (x : Term Γ (alg i)) (y : Term Γ (mod j)) : Term Γ (mod (i+j))
  | h (i : ℤ) (x : Term Γ (mod i)) : Term Γ (alg i)

private abbrev Assign (Γ : Gr → Type u) (X : DualizingMap.{u}) :=
  ∀ s, Γ s → carrier X s

private def interp {Γ : Gr → Type u} {X : DualizingMap.{u}} (v : Assign Γ X) :
    {s : Gr} → Term Γ s → carrier X s
  | _, .gen x => v _ x
  | _, .zero _ => 0
  | _, .add x y => interp v x + interp v y
  | _, .smul r x => r • interp v x
  | _, .d b i j x => (complex X b).d i j (interp v x)
  | _, .one => X.algebra.one
  | _, .mul i j x y => X.algebra.mul i j (interp v x) (interp v y)
  | _, .act i j x y => X.act i j (interp v x) (interp v y)
  | _, .h i x => X.h.f i (interp v x)

private abbrev Equations (Γ : Gr → Type u) := Set (Σ s, Term Γ s × Term Γ s)

private def Valid {Γ : Gr → Type u} (R : Equations Γ) {X : DualizingMap.{u}} (v : Assign Γ X) :=
  ∀ ⦃s x y⦄, (⟨s, x, y⟩ : Σ s, Term Γ s × Term Γ s) ∈ R → interp v x = interp v y

variable {Γ : Gr → Type u} (R : Equations Γ)

private def termRel (s : Gr) : Setoid (Term Γ s) where
  r x y := ∀ (X : DualizingMap.{u}) (v : Assign Γ X), Valid R v → interp v x = interp v y
  iseqv :=
    ⟨fun _ _ _ _ => rfl,
      fun h X v hv => (h X v hv).symm,
      fun h₁ h₂ X v hv => (h₁ X v hv).trans (h₂ X v hv)⟩

private abbrev QT (s : Gr) := Quotient (termRel R s)

private abbrev qt {s : Gr} (x : Term Γ s) : QT R s := Quotient.mk _ x

private def qeval {X : DualizingMap.{u}} {v : Assign Γ X} (hv : Valid R v) {s : Gr} :
    QT R s → carrier X s :=
  Quotient.lift (interp v) (fun _ _ h => h X v hv)

private lemma qt_ext {s : Gr} {x y : QT R s}
    (h : ∀ (X : DualizingMap.{u}) (v : Assign Γ X) (hv : Valid R v), qeval R hv x = qeval R hv y) :
    x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

private def qUnary {s t : Gr} (f : Term Γ s → Term Γ t)
    (h : ∀ {X : DualizingMap.{u}} (v : Assign Γ X) x y,
      interp v x = interp v y → interp v (f x) = interp v (f y)) :
    QT R s → QT R t :=
  Quotient.lift (fun x => qt R (f x)) (fun x y e => Quotient.sound fun X v hv => h v x y (e X v hv))

private def qBinary {s t l : Gr} (f : Term Γ s → Term Γ t → Term Γ l)
    (h : ∀ {X : DualizingMap.{u}} (v : Assign Γ X) x x' y y',
      interp v x = interp v x' → interp v y = interp v y' →
        interp v (f x y) = interp v (f x' y')) :
    QT R s → QT R t → QT R l :=
  Quotient.map₂ f (fun x x' ex y y' ey X v hv => h v x x' y y' (ex X v hv) (ey X v hv))

private def qadd (s : Gr) : QT R s → QT R s → QT R s :=
  qBinary R Term.add (fun _ _ _ _ _ ex ey => congrArg₂ (· + ·) ex ey)

private def qsmul (s : Gr) (r : ℚ) : QT R s → QT R s :=
  qUnary R (Term.smul r) (fun _ _ _ e => congrArg (r • ·) e)

private def qd (b : Bool) (i j : ℤ) : QT R (b,i) → QT R (b,j) :=
  qUnary R (Term.d b i j) (fun v _ _ e => congrArg ((complex _ b).d i j) e)

private def qmul (i j : ℤ) : QT R (alg i) → QT R (alg j) → QT R (alg (i+j)) :=
  qBinary R (Term.mul i j) (fun {X} _ _ _ _ _ ex ey => congrArg₂ (fun x y => X.algebra.mul i j x y) ex ey)

private def qact (i j : ℤ) : QT R (alg i) → QT R (mod j) → QT R (mod (i+j)) :=
  qBinary R (Term.act i j) (fun {X} _ _ _ _ _ ex ey => congrArg₂ (fun x y => X.act i j x y) ex ey)

private def qh (i : ℤ) : QT R (mod i) → QT R (alg i) :=
  qUnary R (Term.h i) (fun {X} _ _ _ e => congrArg (X.h.f i) e)

variable {R} {X : DualizingMap.{u}} {v : Assign Γ X} (hv : Valid R v)

private lemma ev_zero (s : Gr) :
    qeval R hv (qt R (.zero s)) = 0 := rfl

private lemma ev_add (s : Gr) (x y : QT R s) :
    qeval R hv (qadd R s x y) = qeval R hv x + qeval R hv y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

private lemma ev_smul (s : Gr) (r : ℚ) (x : QT R s) :
    qeval R hv (qsmul R s r x) = r • qeval R hv x := by
  induction x using Quotient.inductionOn
  rfl

private lemma ev_d (b : Bool) (i j : ℤ) (x : QT R (b,i)) :
    qeval R hv (qd R b i j x) = (complex X b).d i j (qeval R hv x) := by
  induction x using Quotient.inductionOn
  rfl

private lemma ev_mul (i j : ℤ) (x : QT R (alg i)) (y : QT R (alg j)) :
    qeval R hv (qmul R i j x y) = X.algebra.mul i j (qeval R hv x) (qeval R hv y) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

private lemma ev_act (i j : ℤ) (x : QT R (alg i)) (y : QT R (mod j)) :
    qeval R hv (qact R i j x y) = X.act i j (qeval R hv x) (qeval R hv y) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

private lemma ev_h (i : ℤ) (x : QT R (mod i)) :
    qeval R hv (qh R i x) = X.h.f i (qeval R hv x) := by
  induction x using Quotient.inductionOn
  rfl

variable (R)

private instance (s : Gr) : Zero (QT R s) := ⟨qt R (.zero s)⟩
private instance (s : Gr) : Add (QT R s) := ⟨qadd R s⟩
private instance (s : Gr) : SMul ℚ (QT R s) := ⟨qsmul R s⟩
private instance (s : Gr) : Neg (QT R s) := ⟨qsmul R s (-1)⟩

private instance (s : Gr) : AddCommGroup (QT R s) :=
  { AddGroup.ofLeftAxioms
      (fun x y z => qt_ext R fun X v hv => by
        change qeval R hv (qadd R s (qadd R s x y) z) = qeval R hv (qadd R s x (qadd R s y z))
        simp only [ev_add, add_assoc])
      (fun x => qt_ext R fun X v hv => by
        change qeval R hv (qadd R s (qt R (.zero s)) x) = _
        simp only [ev_add, ev_zero, zero_add])
      (fun x => qt_ext R fun X v hv => by
        change qeval R hv (qadd R s (qsmul R s (-1) x) x) = qeval R hv (qt R (.zero s))
        simp only [ev_add, ev_zero, ev_smul, neg_one_smul, neg_add_cancel]) with
    add_comm x y := qt_ext R fun X v hv => by
      change qeval R hv (qadd R s x y) = qeval R hv (qadd R s y x)
      simp only [ev_add, add_comm] }

private lemma ev_zero' (hv : Valid R v) (s : Gr) :
    qeval R hv (0 : QT R s) = 0 := ev_zero hv s

private lemma ev_add' (hv : Valid R v) (s : Gr) (x y : QT R s) :
    qeval R hv (x+y) = qeval R hv x + qeval R hv y := ev_add hv s x y

private lemma ev_smul' (hv : Valid R v) (s : Gr) (r : ℚ) (x : QT R s) :
    qeval R hv (r • x) = r • qeval R hv x := ev_smul hv s r x

private instance (s : Gr) : Module ℚ (QT R s) where
  one_smul x := qt_ext R fun X v hv => by simp only [ev_smul', one_smul]
  mul_smul r t x := qt_ext R fun X v hv => by simp only [ev_smul', mul_smul]
  smul_zero r := qt_ext R fun X v hv => by simp only [ev_smul', ev_zero', smul_zero]
  smul_add r x y := qt_ext R fun X v hv => by simp only [ev_smul', ev_add', smul_add]
  zero_smul x := qt_ext R fun X v hv => by simp only [ev_smul', ev_zero', zero_smul]
  add_smul r t x := qt_ext R fun X v hv => by simp only [ev_smul', ev_add', add_smul]


private def qLinear {s t : Gr} (f : QT R s → QT R t)
    (h : ∀ (X : DualizingMap.{u}) (v : Assign Γ X) (hv : Valid R v),
      ∃ l : carrier X s →ₗ[ℚ] carrier X t, ∀ x, qeval R hv (f x) = l (qeval R hv x)) :
    QT R s →ₗ[ℚ] QT R t where
  toFun := f
  map_add' x y := qt_ext R fun X v hv => by
    obtain ⟨l, hl⟩ := h X v hv
    rw [ev_add', hl, hl, hl, ev_add', map_add]
  map_smul' r x := qt_ext R fun X v hv => by
    obtain ⟨l, hl⟩ := h X v hv
    rw [ev_smul', hl, hl, ev_smul', map_smul]
    rfl

private def qBilinear {s t l : Gr} (f : QT R s → QT R t → QT R l)
    (h : ∀ (X : DualizingMap.{u}) (v : Assign Γ X) (hv : Valid R v),
      ∃ b : carrier X s →ₗ[ℚ] carrier X t →ₗ[ℚ] carrier X l,
        ∀ x y, qeval R hv (f x y) = b (qeval R hv x) (qeval R hv y)) :
    QT R s →ₗ[ℚ] QT R t →ₗ[ℚ] QT R l where
  toFun x := qLinear R (f x) (fun X v hv => by
    obtain ⟨b, hb⟩ := h X v hv
    exact ⟨b (qeval R hv x), hb x⟩)
  map_add' x y := LinearMap.ext fun z => qt_ext R fun X v hv => by
    obtain ⟨b, hb⟩ := h X v hv
    change qeval R hv (f (x+y) z) = qeval R hv (f x z + f y z)
    rw [ev_add', hb, hb, hb, ev_add', map_add, LinearMap.add_apply]
  map_smul' r x := LinearMap.ext fun z => qt_ext R fun X v hv => by
    obtain ⟨b, hb⟩ := h X v hv
    change qeval R hv (f (r • x) z) = qeval R hv (r • f x z)
    rw [ev_smul', hb, hb, ev_smul', map_smul, LinearMap.smul_apply]

private abbrev qComplex (b : Bool) : RationalComplex.{u} where
  X i := ModuleCat.of ℚ (QT R (b,i))
  d i j := ModuleCat.ofHom (qLinear R (qd R b i j)
    (fun X v hv => ⟨((complex X b).d i j).hom, ev_d hv b i j⟩))
  shape i j h := ModuleCat.hom_ext <| LinearMap.ext fun x => qt_ext R fun X v hv => by
    change qeval R hv (qd R b i j x) = qeval R hv (0 : QT R (b,j))
    rw [ev_d, ev_zero', (complex X b).shape i j h]
    rfl
  d_comp_d' i j k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun x => qt_ext R fun X v hv => by
    change qeval R hv (qd R b j k (qd R b i j x)) = qeval R hv (0 : QT R (b,k))
    rw [ev_d, ev_d, ev_zero']
    exact ConcreteCategory.congr_hom ((complex X b).d_comp_d i j k) (qeval R hv x)

private lemma ev_reindex (hv : Valid R v) (b : Bool) {i j : ℤ} (e : i=j)
    (x : QT R (b,i)) :
    qeval R hv (reindex (qComplex R b) e x) = reindex (complex X b) e (qeval R hv x) := by
  subst j
  rfl

private def qhLM (i : ℤ) : QT R (mod i) →ₗ[ℚ] QT R (alg i) :=
  qLinear R (qh R i) (fun X v hv => ⟨(X.h.f i).hom, ev_h hv i⟩)

private def qChainH : qComplex R false ⟶ qComplex R true where
  f i := ModuleCat.ofHom (qhLM R i)
  comm' i j _ := ModuleCat.hom_ext <| LinearMap.ext fun x => qt_ext R fun X v hv => by
    change qeval R hv (qd R true i j (qh R i x)) = qeval R hv (qh R j (qd R false i j x))
    simp only [ev_d, ev_h]
    exact ConcreteCategory.congr_hom (X.h.comm i j) (qeval R hv x)

private def qMulLM (i j : ℤ) : QT R (alg i) →ₗ[ℚ] QT R (alg j) →ₗ[ℚ] QT R (alg (i+j)) :=
  qBilinear R (qmul R i j) (fun X v hv => ⟨X.algebra.mul i j, ev_mul hv i j⟩)

private def qActLM (i j : ℤ) : QT R (alg i) →ₗ[ℚ] QT R (mod j) →ₗ[ℚ] QT R (mod (i+j)) :=
  qBilinear R (qact R i j) (fun X v hv => ⟨X.act i j, ev_act hv i j⟩)

private lemma ev_one (hv : Valid R v) :
    qeval R hv (qt R Term.one) = X.algebra.one := rfl

private def presentation : DualizingMap.{u} where
  algebra :=
    { complex := qComplex R true
      one := qt R Term.one
      mul := qMulLM R
      one_mul i x := qt_ext R fun X v hv => by
        change qeval R hv (reindex (qComplex R true) _ (qmul R 0 i (qt R Term.one) x)) = _
        simp only [ev_reindex, ev_mul, ev_one]
        exact X.algebra.one_mul i _
      mul_one i x := qt_ext R fun X v hv => by
        change qeval R hv (reindex (qComplex R true) _ (qmul R i 0 x (qt R Term.one))) = _
        simp only [ev_reindex, ev_mul, ev_one]
        exact X.algebra.mul_one i _
      mul_assoc i j k x y z := qt_ext R fun X v hv => by
        change qeval R hv (reindex (qComplex R true) _
          (qmul R (i+j) k (qmul R i j x y) z)) = qeval R hv (qmul R i (j+k) x (qmul R j k y z))
        simp only [ev_reindex, ev_mul]
        exact X.algebra.mul_assoc i j k _ _ _
      mul_comm i j x y := qt_ext R fun X v hv => by
        change qeval R hv (qmul R i j x y) =
          qeval R hv (((-1 : ℚ) ^ (i*j)) • reindex (qComplex R true) _ (qmul R j i y x))
        simp only [ev_reindex, ev_mul, ev_smul']
        exact X.algebra.mul_comm i j _ _
      d_one := qt_ext R fun X v hv => by
        change qeval R hv (qd R true 0 1 (qt R Term.one)) = qeval R hv (0 : QT R (alg 1))
        simp only [ev_d, ev_one, ev_zero']
        exact X.algebra.d_one
      leibniz i j x y := qt_ext R fun X v hv => by
        change qeval R hv (qd R true (i+j) (i+j+1) (qmul R i j x y)) =
          qeval R hv (reindex (qComplex R true) _ (qmul R (i+1) j (qd R true i (i+1) x) y) +
            ((-1 : ℚ) ^ i) • reindex (qComplex R true) _ (qmul R i (j+1) x (qd R true j (j+1) y)))
        simp only [ev_d, ev_reindex, ev_mul, ev_add', ev_smul']
        exact X.algebra.leibniz i j _ _ }
  moduleComplex := qComplex R false
  act := qActLM R
  one_act j x := qt_ext R fun X v hv => by
    change qeval R hv (reindex (qComplex R false) _ (qact R 0 j (qt R Term.one) x)) = _
    simp only [ev_reindex, ev_act, ev_one]
    exact X.one_act j _
  mul_act i j k x y z := qt_ext R fun X v hv => by
    change qeval R hv (reindex (qComplex R false) _
      (qact R (i+j) k (qmul R i j x y) z)) = qeval R hv (qact R i (j+k) x (qact R j k y z))
    simp only [ev_reindex, ev_act, ev_mul]
    exact X.mul_act i j k _ _ _
  leibniz i j x y := qt_ext R fun X v hv => by
    change qeval R hv (qd R false (i+j) (i+j+1) (qact R i j x y)) =
      qeval R hv (reindex (qComplex R false) _ (qact R (i+1) j (qd R true i (i+1) x) y) +
        ((-1 : ℚ) ^ i) • reindex (qComplex R false) _ (qact R i (j+1) x (qd R false j (j+1) y)))
    simp only [ev_d, ev_reindex, ev_act, ev_add', ev_smul']
    exact X.leibniz i j _ _
  h := qChainH R
  h_act i j x y := qt_ext R fun X v hv => by
    change qeval R hv (qh R (i+j) (qact R i j x y)) = qeval R hv (qmul R i j x (qh R j y))
    simp only [ev_h, ev_act, ev_mul]
    exact X.h_act i j _ _



private def evalLM (hv : Valid R v) (s : Gr) : QT R s →ₗ[ℚ] carrier X s where
  toFun := qeval R hv
  map_add' := ev_add' R hv s
  map_smul' := ev_smul' R hv s

private def evalChain (hv : Valid R v) (b : Bool) : qComplex R b ⟶ complex X b where
  f i := ModuleCat.ofHom (evalLM R hv (b,i))
  comm' i j _ := ModuleCat.hom_ext <| LinearMap.ext fun x => (ev_d hv b i j x).symm

private def evalHom (hv : Valid R v) : presentation R ⟶ X where
  f := evalChain R hv false
  g := evalChain R hv true
  g_one := ev_one R hv
  g_mul := ev_mul hv
  f_act := ev_act hv
  comm := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => ev_h hv i x

private def onComplex {X Y : DualizingMap.{u}} (p : X ⟶ Y) (b : Bool) : complex X b ⟶ complex Y b :=
  match b with
  | false => p.f
  | true => p.g

private abbrev onValue {X Y : DualizingMap.{u}} (p : X ⟶ Y) (s : Gr) :
    carrier X s →ₗ[ℚ] carrier Y s := ((onComplex p s.1).f s.2).hom

private def pack (s : Gr) : QT R s ≃ carrier (presentation R) s := by
  rcases s with ⟨b,n⟩
  cases b <;> exact Equiv.refl _

private abbrev qgen (s : Gr) (x : Γ s) : carrier (presentation R) s :=
  pack R s (qt R (.gen x))

private lemma evalHom_gen (hv : Valid R v) (s : Gr) (x : Γ s) :
    onValue (evalHom R hv) s (qgen R s x) = v s x := by
  rcases s with ⟨b, n⟩
  cases b <;> rfl

private lemma interp_post {X Y : DualizingMap.{u}} (p : X ⟶ Y) (v : Assign Γ X)
    {s : Gr} (t : Term Γ s) :
    onValue p s (interp v t) = interp (fun s x => onValue p s (v s x)) t := by
  induction t with
  | gen => rfl
  | zero => exact map_zero _
  | add x y hx hy => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | smul r x hx => exact (map_smul _ _ _).trans (congrArg (r • ·) hx)
  | d b i j x hx =>
    exact (ConcreteCategory.congr_hom ((onComplex p b).comm i j) (interp v x)).symm.trans
      (congrArg ((complex Y b).d i j) hx)
  | one => exact p.g_one
  | mul i j x y hx hy => exact (p.g_mul i j _ _).trans (congrArg₂ (fun x y => Y.algebra.mul i j x y) hx hy)
  | act i j x y hx hy => exact (p.f_act i j _ _).trans (congrArg₂ (fun x y => Y.act i j x y) hx hy)
  | h i x hx =>
    exact (ConcreteCategory.congr_hom (congrArg (fun w => w.f i) p.comm) _).trans
      (congrArg (Y.h.f i) hx)

private lemma gen_interp {s : Gr} (t : Term Γ s) :
    interp (qgen R) t = pack R s (qt R t) := by
  induction t with
  | gen => rfl
  | zero s => 
    rcases s with ⟨b,n⟩
    cases b <;> rfl
  | @add s x y hx hy =>
    rcases s with ⟨b,n⟩
    cases b <;> exact congrArg₂ (· + ·) hx hy
  | @smul s r x hx =>
    rcases s with ⟨b,n⟩
    cases b <;> exact congrArg (r • ·) hx
  | d b i j x hx => cases b <;> exact congrArg (qd R _ i j) hx
  | one => rfl
  | mul i j x y hx hy => exact congrArg₂ (qmul R i j) hx hy
  | act i j x y hx hy => exact congrArg₂ (qact R i j) hx hy
  | h i x hx => exact congrArg (qh R i) hx

private lemma qgen_valid : Valid R (qgen R) := by
  intro s x y h
  rw [gen_interp, gen_interp]
  exact congrArg (pack R s) (Quotient.sound fun X v hv => hv h)

private lemma presentation_ext {X : DualizingMap.{u}} {p q : presentation R ⟶ X}
    (h : ∀ s x, onValue p s (qgen R s x) = onValue q s (qgen R s x)) : p = q := by
  have hv (s : Gr) (x : QT R s) : onValue p s (pack R s x) = onValue q s (pack R s x) := by
    induction x using Quotient.inductionOn with
    | h t =>
      have hp := interp_post p (qgen R) t
      have hq := interp_post q (qgen R) t
      rw [gen_interp] at hp hq
      rw [hp, hq, funext fun s => funext (h s)]
  have hf : p.f = q.f := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext <| LinearMap.ext (hv (mod i))
  have hg : p.g = q.g := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext <| LinearMap.ext (hv (alg i))
  change DualizingMap.Hom _ _ at p q
  cases p
  cases q
  cases hf
  cases hg
  rfl



private abbrev Inclusion (X : DualizingMap.{u}) (Γ : Gr → Type u) :=
  ∀ s, carrier X s → Γ s

private abbrev included {A : DualizingMap.{u}} (k : Inclusion A Γ)
    (s : Gr) (x : carrier A s) : Term Γ s := .gen (k s x)

private inductive StructureEquations (A : DualizingMap.{u}) (k : Inclusion A Γ) :
    (Σ s, Term Γ s × Term Γ s) → Prop
  | zero (s : Gr) : StructureEquations A k ⟨s, included k s 0, .zero s⟩
  | add (s : Gr) (x y : carrier A s) :
      StructureEquations A k ⟨s, included k s (x+y), .add (included k s x) (included k s y)⟩
  | smul (s : Gr) (r : ℚ) (x : carrier A s) :
      StructureEquations A k ⟨s, included k s (r • x), .smul r (included k s x)⟩
  | d (b : Bool) (i j : ℤ) (x : carrier A (b,i)) :
      StructureEquations A k ⟨(b,j), included k (b,j) ((complex A b).d i j x), .d b i j (included k (b,i) x)⟩
  | one : StructureEquations A k ⟨alg 0, included k (alg 0) A.algebra.one, .one⟩
  | mul (i j : ℤ) (x : carrier A (alg i)) (y : carrier A (alg j)) :
      StructureEquations A k ⟨alg (i+j), included k (alg (i+j)) (A.algebra.mul i j x y),
        .mul i j (included k (alg i) x) (included k (alg j) y)⟩
  | act (i j : ℤ) (x : carrier A (alg i)) (y : carrier A (mod j)) :
      StructureEquations A k ⟨mod (i+j), included k (mod (i+j)) (A.act i j x y),
        .act i j (included k (alg i) x) (included k (mod j) y)⟩
  | h (i : ℤ) (x : carrier A (mod i)) :
      StructureEquations A k ⟨alg i, included k (alg i) (A.h.f i x), .h i (included k (mod i) x)⟩

private def genHom {A : DualizingMap.{u}} (k : Inclusion A Γ)
    (hk : ∀ t, StructureEquations A k t → t ∈ R) :
    A ⟶ presentation R where
  f :=
    { f i := ModuleCat.ofHom
        { toFun := fun x => qgen R (mod i) (k (mod i) x)
          map_add' x y := qgen_valid R (hk _ (.add (mod i) x y))
          map_smul' r x := qgen_valid R (hk _ (.smul (mod i) r x)) }
      comm' i j _ := ModuleCat.hom_ext <| LinearMap.ext fun x =>
        (qgen_valid R (hk _ (.d false i j x))).symm }
  g :=
    { f i := ModuleCat.ofHom
        { toFun := fun x => qgen R (alg i) (k (alg i) x)
          map_add' x y := qgen_valid R (hk _ (.add (alg i) x y))
          map_smul' r x := qgen_valid R (hk _ (.smul (alg i) r x)) }
      comm' i j _ := ModuleCat.hom_ext <| LinearMap.ext fun x =>
        (qgen_valid R (hk _ (.d true i j x))).symm }
  g_one := qgen_valid R (hk _ .one)
  g_mul i j x y := qgen_valid R (hk _ (.mul i j x y))
  f_act i j x y := qgen_valid R (hk _ (.act i j x y))
  comm := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => qgen_valid R (hk _ (.h i x))

private lemma onValue_genHom {A : DualizingMap.{u}} (k : Inclusion A Γ)
    (hk : ∀ t, StructureEquations A k t → t ∈ R) (s : Gr) (x : carrier A s) :
    onValue (genHom R k hk) s x = qgen R s (k s x) := by
  rcases s with ⟨b,n⟩
  cases b <;> rfl

private lemma interp_structure {A B : DualizingMap.{u}} (k : Inclusion A Γ) (p : A ⟶ B)
    (v : Assign Γ B) (hv : ∀ s x, v s (k s x) = onValue p s x)
    {t : Σ s, Term Γ s × Term Γ s} (h : StructureEquations A k t) :
    interp v t.2.1 = interp v t.2.2 := by
  have hgen : ∀ s x, interp v (included k s x) = onValue p s x := hv
  cases h with
  | zero s =>
    change interp v (included k s 0) = 0
    rw [hgen, map_zero]
  | add s x y =>
    change interp v (included k s (x+y)) = interp v (included k s x) + interp v (included k s y)
    simp only [hgen, map_add]
  | smul s r x =>
    change interp v (included k s (r • x)) = r • interp v (included k s x)
    simp only [hgen, map_smul]
  | d b i j x =>
    change interp v (included k (b,j) ((complex A b).d i j x)) =
      (complex B b).d i j (interp v (included k (b,i) x))
    simp only [hgen]
    exact (ConcreteCategory.congr_hom ((onComplex p b).comm i j) x).symm
  | one =>
    change interp v (included k (alg 0) A.algebra.one) = B.algebra.one
    exact (hgen _ _).trans p.g_one
  | mul i j x y =>
    change interp v (included k (alg (i+j)) (A.algebra.mul i j x y)) =
      B.algebra.mul i j (interp v (included k (alg i) x)) (interp v (included k (alg j) y))
    simp only [hgen]
    exact p.g_mul i j x y
  | act i j x y =>
    change interp v (included k (mod (i+j)) (A.act i j x y)) =
      B.act i j (interp v (included k (alg i) x)) (interp v (included k (mod j) y))
    simp only [hgen]
    exact p.f_act i j x y
  | h i x =>
    change interp v (included k (alg i) (A.h.f i x)) = B.h.f i (interp v (included k (mod i) x))
    simp only [hgen]
    exact ConcreteCategory.congr_hom (congrArg (fun w => w.f i) p.comm) x

private lemma onValue_comp {A B C : DualizingMap.{u}} (p : A ⟶ B) (q : B ⟶ C)
    (s : Gr) (x : carrier A s) :
    onValue (p ≫ q) s x = onValue q s (onValue p s x) := by
  rcases s with ⟨b,n⟩
  cases b <;> rfl

private lemma onValue_ext {A B : DualizingMap.{u}} {p q : A ⟶ B}
    (h : ∀ s x, onValue p s x = onValue q s x) : p = q := by
  have hf : p.f = q.f := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext <| LinearMap.ext (h (mod i))
  have hg : p.g = q.g := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext <| LinearMap.ext (h (alg i))
  change DualizingMap.Hom _ _ at p q
  cases p
  cases q
  cases hf
  cases hg
  rfl

section Colimit
variable {J : Type u} [Category.{u} J] (D : J ⥤ DualizingMap.{u})

private abbrev colimGen (s : Gr) := Σ j : J, carrier (D.obj j) s
private abbrev colimInc (j : J) : Inclusion (D.obj j) (colimGen D) := fun _ x => ⟨j,x⟩

private inductive ColimEquations : (Σ s, Term (colimGen D) s × Term (colimGen D) s) → Prop
  | structureEq (j : J) (t) (h : StructureEquations (D.obj j) (colimInc D j) t) : ColimEquations t
  | mapEq {j k : J} (p : j ⟶ k) (s : Gr) (x : carrier (D.obj j) s) :
      ColimEquations ⟨s, included (colimInc D k) s (onValue (D.map p) s x), included (colimInc D j) s x⟩

private abbrev colimRel : Equations (colimGen D) := {t | ColimEquations D t}

private def colimHom (j : J) : D.obj j ⟶ presentation (colimRel D) :=
  genHom (colimRel D) (colimInc D j) (fun t h => .structureEq j t h)

private abbrev explicitCocone : Cocone D where
  pt := presentation (colimRel D)
  ι :=
    { app := colimHom D
      naturality := by
        intro j k p
        apply onValue_ext
        intro s x
        change onValue (D.map p ≫ colimHom D k) s x = onValue (colimHom D j) s x
        simp only [onValue_comp, colimHom, onValue_genHom]
        change interp (qgen (colimRel D)) (included (colimInc D k) s (onValue (D.map p) s x)) =
          interp (qgen (colimRel D)) (included (colimInc D j) s x)
        exact qgen_valid (colimRel D) (ColimEquations.mapEq p s x) }

private def colimAssign (c : Cocone D) : Assign (colimGen D) c.pt :=
  fun s x => onValue (c.ι.app x.1) s x.2

private lemma colimValid (c : Cocone D) : Valid (colimRel D) (colimAssign D c) := by
  intro s x y h
  change ColimEquations D ⟨s,x,y⟩ at h
  cases h with
  | structureEq j t h => exact interp_structure (colimInc D j) (c.ι.app j) _ (fun _ _ => rfl) h
  | mapEq p s x =>
    exact (onValue_comp (D.map p) _ s x).symm.trans
      (congrArg (fun f => onValue f s x) (c.ι.naturality p))

private def explicitCoconeIsColimit : IsColimit (explicitCocone D) where
  desc c := evalHom (colimRel D) (colimValid D c)
  fac c j := by
    apply onValue_ext
    intro s x
    change onValue (colimHom D j ≫ evalHom (colimRel D) (colimValid D c)) s x = _
    simp only [onValue_comp, colimHom, onValue_genHom]
    exact evalHom_gen (colimRel D) (colimValid D c) s ⟨j,x⟩
  uniq c p hp := by
    apply presentation_ext
    rintro s ⟨j,x⟩
    have h := congrArg (fun f => onValue f s x) (hp j)
    change onValue (colimHom D j ≫ p) s x = _ at h
    simp only [onValue_comp, colimHom, onValue_genHom] at h
    exact h.trans (evalHom_gen (colimRel D) (colimValid D c) s ⟨j,x⟩).symm

end Colimit

theorem dualizingHasColimits : HasColimitsOfSize.{u,u} DualizingMap.{u} where
  has_colimits_of_shape _ := ⟨fun D => ⟨⟨explicitCocone D, explicitCoconeIsColimit D⟩⟩⟩


section DirectFactorization
variable {A B : DualizingMap.{u}}

private abbrev factorGen (A B : DualizingMap.{u}) (s : Gr) :=
  carrier A s ⊕ carrier B s

private abbrev factorInc (A B : DualizingMap.{u}) : Inclusion A (factorGen A B) :=
  fun _ x => Sum.inl x

private abbrev factorRel (A B : DualizingMap.{u}) : Equations (factorGen A B) :=
  {t | StructureEquations A (factorInc A B) t}

private def factorIn (A B : DualizingMap.{u}) : A ⟶ presentation (factorRel A B) :=
  genHom (factorRel A B) (factorInc A B) (fun _ h => h)

private def factorAssign {C : DualizingMap.{u}} (p : A ⟶ C)
    (g : ∀ s, carrier B s → carrier C s) : Assign (factorGen A B) C :=
  fun s x => x.elim (onValue p s) (g s)

private lemma factorValid {C : DualizingMap.{u}} (p : A ⟶ C)
    (g : ∀ s, carrier B s → carrier C s) : Valid (factorRel A B) (factorAssign p g) := by
  intro s x y h
  exact interp_structure (factorInc A B) p (factorAssign p g) (fun _ _ => rfl) h

private def factorOut (p : A ⟶ B) : presentation (factorRel A B) ⟶ B :=
  evalHom _ (factorValid p (fun _ x => x))

private lemma factorIn_out (p : A ⟶ B) : factorIn A B ≫ factorOut p = p := by
  apply onValue_ext
  intro s x
  simp only [onValue_comp, factorIn, onValue_genHom]
  exact evalHom_gen _ (factorValid p (fun _ x => x)) s (Sum.inl x)

private lemma factorOut_surj (p : A ⟶ B) (s : Gr) :
    Function.Surjective (onValue (factorOut p) s) := by
  intro x
  exact ⟨qgen _ s (Sum.inr x), evalHom_gen _ (factorValid p (fun _ x => x)) s (Sum.inr x)⟩

private lemma factorIn_lift {C D : DualizingMap.{u}} (p : C ⟶ D)
    (hp : ∀ s, Function.Surjective (onValue p s))
    (f : A ⟶ C) (g : presentation (factorRel A B) ⟶ D)
    (sq : CommSq f (factorIn A B) p g) :
    ∃ l : presentation (factorRel A B) ⟶ C, factorIn A B ≫ l = f ∧ l ≫ p = g := by
  classical
  let x (s : Gr) (y : carrier B s) : carrier C s :=
    (hp s (onValue g s (qgen _ s (Sum.inr y)))).choose
  have hx (s : Gr) (y : carrier B s) :
      onValue p s (x s y) = onValue g s (qgen _ s (Sum.inr y)) := (hp s _).choose_spec
  let l := evalHom _ (factorValid f x)
  refine ⟨l, onValue_ext ?_, presentation_ext _ ?_⟩
  · intro s y
    simp only [onValue_comp, factorIn, onValue_genHom]
    exact evalHom_gen _ (factorValid f x) s (Sum.inl y)
  · intro s y
    rw [onValue_comp, evalHom_gen _ (factorValid f x)]
    cases y with
    | inl a =>
      have h := congrArg (fun k => onValue k s a) sq.w
      simp only [onValue_comp, factorIn, onValue_genHom] at h
      exact h
    | inr b => exact hx s b

end DirectFactorization


private lemma onValue_d {A B : DualizingMap.{u}} (p : A ⟶ B) (b : Bool) (i j : ℤ)
    (x : carrier A (b,i)) :
    onValue p (b,j) ((complex A b).d i j x) =
      (complex B b).d i j (onValue p (b,i) x) :=
  (ConcreteCategory.congr_hom ((onComplex p b).comm i j) x).symm

private abbrev KernelCycle {A B : DualizingMap.{u}} (p : A ⟶ B) (b : Bool) (j : ℤ) :=
  {z : carrier A (b,j) // onValue p (b,j) z = 0 ∧ (complex A b).d j (j+1) z = 0}

private def KernelFill {A B : DualizingMap.{u}} (p : A ⟶ B) : Prop :=
  ∀ (b : Bool) (i : ℤ) (z : KernelCycle p b (i+1)),
    ∃ w : carrier A (b,i), onValue p (b,i) w = 0 ∧ (complex A b).d i (i+1) w = z.val

section CycleStep

variable {A B : DualizingMap.{u}} (p : A ⟶ B)

private abbrev cycleGen (s : Gr) :=
  carrier A s ⊕ KernelCycle p s.1 (s.2+1)

private abbrev cycleInc : Inclusion A (cycleGen p) := fun _ => Sum.inl

private inductive CycleEquations : (Σ s, Term (cycleGen p) s × Term (cycleGen p) s) → Prop
  | structureEq {t} : StructureEquations A (cycleInc p) t → CycleEquations t
  | boundary (b : Bool) (i : ℤ) (z : KernelCycle p b (i+1)) :
      CycleEquations ⟨(b,i+1), .d b i (i+1) (.gen (Sum.inr z)), included (cycleInc p) (b,i+1) z.val⟩

private abbrev cycleRel : Equations (cycleGen p) := {t | CycleEquations p t}

private abbrev cycleObj := presentation (cycleRel p)

private def cycleIn : A ⟶ cycleObj p :=
  genHom (cycleRel p) (cycleInc p) (fun _ h => .structureEq h)

private def cycleAssign {C : DualizingMap.{u}} (f : A ⟶ C)
    (w : ∀ s, KernelCycle p s.1 (s.2+1) → carrier C s) : Assign (cycleGen p) C :=
  fun s => Sum.elim (onValue f s) (w s)

private lemma cycleValid {C : DualizingMap.{u}} (f : A ⟶ C)
    (w : ∀ s, KernelCycle p s.1 (s.2+1) → carrier C s)
    (hw : ∀ b i (z : KernelCycle p b (i+1)),
      (complex C b).d i (i+1) (w (b,i) z) = onValue f (b,i+1) z.val) :
    Valid (cycleRel p) (cycleAssign p f w) := by
  intro s x y h
  change CycleEquations p ⟨s,x,y⟩ at h
  cases h with
  | structureEq h => exact interp_structure (cycleInc p) f _ (fun _ _ => rfl) h
  | boundary b i z => exact hw b i z

private def cycleOut : cycleObj p ⟶ B :=
  evalHom _ (cycleValid p p (fun _ _ => 0) (fun b i z =>
    (map_zero ((complex B b).d i (i+1)).hom).trans z.property.1.symm))

private lemma cycleIn_gen (s : Gr) (x : carrier A s) :
    onValue (cycleIn p) s x = qgen (cycleRel p) s (Sum.inl x) :=
  onValue_genHom _ _ _ _ _

private lemma cycleOut_gen (s : Gr) (z : cycleGen p s) :
    onValue (cycleOut p) s (qgen (cycleRel p) s z) =
      cycleAssign p p (fun _ _ => 0) s z :=
  evalHom_gen _ _ _ _

private lemma cycleIn_out : cycleIn p ≫ cycleOut p = p := by
  apply onValue_ext
  intro s x
  rw [onValue_comp, cycleIn_gen, cycleOut_gen]
  rfl

private lemma cycleStep_kills (b : Bool) (i : ℤ) (z : KernelCycle p b (i+1)) :
    ∃ w : carrier (cycleObj p) (b,i), onValue (cycleOut p) (b,i) w = 0 ∧
      (complex (cycleObj p) b).d i (i+1) w = onValue (cycleIn p) (b,i+1) z.val := by
  refine ⟨qgen (cycleRel p) (b,i) (Sum.inr z), cycleOut_gen p _ _, ?_⟩
  rw [cycleIn_gen]
  exact (qgen_valid (cycleRel p)) (show CycleEquations p _ from .boundary b i z)

private lemma cycleIn_lift {C D : DualizingMap.{u}} (q : C ⟶ D)
    (hs : ∀ s : Gr, Function.Surjective (onValue q s)) (hk : KernelFill q)
    (f : A ⟶ C) (g : cycleObj p ⟶ D) (sq : CommSq f (cycleIn p) q g) :
    ∃ l : cycleObj p ⟶ C, cycleIn p ≫ l = f ∧ l ≫ q = g := by
  have existsLift (b : Bool) (i : ℤ) (z : KernelCycle p b (i+1)) :
      ∃ w : carrier C (b,i),
        onValue q (b,i) w = onValue g (b,i) (qgen (cycleRel p) (b,i) (Sum.inr z)) ∧
        (complex C b).d i (i+1) w = onValue f (b,i+1) z.val := by
    let e := qgen (cycleRel p) (b,i) (Sum.inr z)
    obtain ⟨x, hx⟩ := hs (b,i) (onValue g (b,i) e)
    have he : (complex (cycleObj p) b).d i (i+1) e = onValue (cycleIn p) (b,i+1) z.val := by
      rw [cycleIn_gen]
      exact (qgen_valid (cycleRel p)) (show CycleEquations p _ from .boundary b i z)
    -- The discrepancy of the chosen preimage is a cycle in the kernel.
    let c : carrier C (b,i+1) := onValue f (b,i+1) z.val - (complex C b).d i (i+1) x
    have hc : onValue q (b,i+1) c = 0 := by
      change onValue q (b,i+1) (onValue f (b,i+1) z.val - (complex C b).d i (i+1) x) = _
      rw [map_sub, onValue_d, hx, ← onValue_d, he, ← onValue_comp, ← onValue_comp, sq.w, sub_self]
    have hz : (complex C b).d (i+1) (i+1+1) c = 0 := by
      change (complex C b).d (i+1) (i+1+1)
        (onValue f (b,i+1) z.val - (complex C b).d i (i+1) x) = _
      rw [map_sub, ← onValue_d, z.property.2, map_zero]
      exact sub_eq_zero.mpr
        (ConcreteCategory.congr_hom ((complex C b).d_comp_d i (i+1) (i+1+1)) x).symm
    obtain ⟨y, hy, dy⟩ := hk b i ⟨c, hc, hz⟩
    refine ⟨x+y, ?_, ?_⟩
    · rw [map_add, hx, hy, add_zero]
    · rw [map_add, dy]
      change (complex C b).d i (i+1) x +
        (onValue f (b,i+1) z.val - (complex C b).d i (i+1) x) = _
      abel
  choose w hwq hwd using existsLift
  let v := cycleAssign p f (fun s => w s.1 s.2)
  have hv : Valid (cycleRel p) v := cycleValid p _ _ hwd
  refine ⟨evalHom _ hv, ?_, ?_⟩
  · apply onValue_ext
    intro s x
    rw [onValue_comp, cycleIn_gen, evalHom_gen]
    rfl
  · apply presentation_ext
    rintro ⟨b,i⟩ (x | z)
    · rw [onValue_comp, evalHom_gen]
      change onValue q (b,i) (onValue f (b,i) x) = _
      rw [← onValue_comp, sq.w, onValue_comp, cycleIn_gen]
    · rw [onValue_comp, evalHom_gen]
      exact hwq b i z

end CycleStep


section Sequential

noncomputable section

variable (D : ℕ ⥤ DualizingMap.{u})

private abbrev seqStage (s : Gr) (k : ℕ) : Type u := carrier (D.obj k) s

private abbrev seqMap (s : Gr) (i j : ℕ) (h : i ≤ j) :
    seqStage D s i →ₗ[ℚ] seqStage D s j :=
  onValue (D.map (homOfLE h)) s

private instance seqDirected (s : Gr) : DirectedSystem (seqStage D s) (fun {i j} h x => seqMap D s i j h x) where
  map_self := by
    intro i x
    change onValue (D.map (homOfLE le_rfl : i ⟶ i)) s x = x
    rw [show (homOfLE le_rfl : i ⟶ i) = 𝟙 i from rfl, D.map_id]
    rcases s with ⟨b,n⟩
    cases b <;> rfl
  map_map := by
    intro k j i hij hjk x
    change onValue (D.map (homOfLE hjk)) s (onValue (D.map (homOfLE hij)) s x) = _
    rw [← onValue_comp, ← D.map_comp]
    rfl

private def seqValue (s : Gr) : Type u := DirectLimit (seqStage D s) (seqMap D s)

private instance seqAddCommGroup (s : Gr) : AddCommGroup (seqValue D s) :=
  inferInstanceAs (AddCommGroup (DirectLimit (seqStage D s) (seqMap D s)))

private instance seqModule (s : Gr) : Module ℚ (seqValue D s) :=
  inferInstanceAs (Module ℚ (DirectLimit (seqStage D s) (seqMap D s)))

private def seqOf (s : Gr) (i : ℕ) : seqStage D s i →ₗ[ℚ] seqValue D s :=
  DirectLimit.Module.of ℚ ℕ (seqStage D s) (seqMap D s) i

private lemma seqOf_map (s : Gr) {i j : ℕ} (h : i ≤ j) (x : seqStage D s i) :
    seqOf D s j (seqMap D s i j h x) = seqOf D s i x :=
  DirectLimit.Module.of_f (R := ℚ) (f := seqMap D s)

private lemma seqOf_eq_zero (s : Gr) (i : ℕ) (x : seqStage D s i)
    (hx : seqOf D s i x = 0) : ∃ (j : ℕ) (h : i ≤ j), seqMap D s i j h x = 0 := by
  rw [← map_zero (seqOf D s i)] at hx
  change (⟦⟨i,x⟩⟧ : DirectLimit (seqStage D s) (seqMap D s)) = ⟦⟨i,0⟩⟧ at hx
  obtain ⟨j,hij,hij',he⟩ := Quotient.exact hx
  refine ⟨j,hij,he.trans ?_⟩
  exact map_zero (seqMap D s i j hij')

private lemma seqExists (s : Gr) (x : seqValue D s) :
    ∃ i y, x = seqOf D s i y :=
  DirectLimit.exists_eq_mk (seqMap D s) x

private lemma seqExists₂ (s t : Gr) (x : seqValue D s) (y : seqValue D t) :
    ∃ (i : ℕ) (a : seqStage D s i) (b : seqStage D t i), x = seqOf D s i a ∧ y = seqOf D t i b := by
  obtain ⟨i,a,rfl⟩ := seqExists D s x
  obtain ⟨j,b,rfl⟩ := seqExists D t y
  obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
  exact ⟨k,_,_,(seqOf_map D s hi a).symm,(seqOf_map D t hj b).symm⟩

private lemma seqExists₃ (s t v : Gr) (x : seqValue D s) (y : seqValue D t) (z : seqValue D v) :
    ∃ (i : ℕ) (a : seqStage D s i) (b : seqStage D t i) (c : seqStage D v i),
      x = seqOf D s i a ∧ y = seqOf D t i b ∧ z = seqOf D v i c := by
  obtain ⟨i,a,b,rfl,rfl⟩ := seqExists₂ D s t x y
  obtain ⟨j,c,rfl⟩ := seqExists D v z
  obtain ⟨k,hi,hj⟩ := exists_ge_ge i j
  exact ⟨k,_,_,_,(seqOf_map D s hi a).symm,(seqOf_map D t hi b).symm,(seqOf_map D v hj c).symm⟩

private def seqUnary {s t : Gr} (op : ∀ i, seqStage D s i →ₗ[ℚ] seqStage D t i)
    (h : ∀ i j hij x, seqMap D t i j hij (op i x) = op j (seqMap D s i j hij x)) :
    seqValue D s →ₗ[ℚ] seqValue D t :=
  DirectLimit.Module.lift ℚ ℕ (seqStage D s) (seqMap D s)
    (fun i => (seqOf D t i).comp (op i)) (fun i j hij x => by
      change seqOf D t j (op j (seqMap D s i j hij x)) = _
      rw [← h, seqOf_map]
      rfl)

private noncomputable def seqBinary {s t v : Gr}
    (op : ∀ i, seqStage D s i →ₗ[ℚ] seqStage D t i →ₗ[ℚ] seqStage D v i)
    (h : ∀ i j hij x y, seqMap D v i j hij (op i x y) =
      op j (seqMap D s i j hij x) (seqMap D t i j hij y)) :
    seqValue D s →ₗ[ℚ] seqValue D t →ₗ[ℚ] seqValue D v := by
  let f : seqValue D s → seqValue D t → seqValue D v := DirectLimit.map₂ (seqMap D s) (seqMap D t) (seqMap D v) (fun i x y => op i x y) h
  have hf i x y : f (seqOf D s i x) (seqOf D t i y) = seqOf D v i (op i x y) :=
    DirectLimit.map₂_def (seqMap D s) (seqMap D t) (seqMap D v) (fun i x y => op i x y) h i x y
  let inner (x : seqValue D s) : seqValue D t →ₗ[ℚ] seqValue D v :=
    { toFun := f x
      map_add' := fun y z => by
        obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := seqExists₃ D s t t x y z
        rw [← map_add (seqOf D t i), hf, hf, hf, map_add, map_add]
      map_smul' := fun r y => by
        change f x (r • y) = r • f x y
        obtain ⟨i,a,b,rfl,rfl⟩ := seqExists₂ D s t x y
        rw [← map_smul (seqOf D t i), hf, hf, map_smul, map_smul] }
  exact
    { toFun := inner
      map_add' := fun x y => LinearMap.ext fun z => by
        rw [LinearMap.add_apply]
        change f (x+y) z = f x z + f y z
        obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := seqExists₃ D s s t x y z
        rw [← map_add (seqOf D s i), hf, hf, hf, map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r x => LinearMap.ext fun y => by
        rw [LinearMap.smul_apply, RingHom.id_apply]
        change f (r • x) y = r • f x y
        obtain ⟨i,a,b,rfl,rfl⟩ := seqExists₂ D s t x y
        rw [← map_smul (seqOf D s i), hf, hf, map_smul, LinearMap.smul_apply, map_smul] }

private lemma seqBinary_of {s t v : Gr}
    (op : ∀ i, seqStage D s i →ₗ[ℚ] seqStage D t i →ₗ[ℚ] seqStage D v i)
    (h : ∀ i j hij x y, seqMap D v i j hij (op i x y) =
      op j (seqMap D s i j hij x) (seqMap D t i j hij y))
    (i : ℕ) (x : seqStage D s i) (y : seqStage D t i) :
    seqBinary D op h (seqOf D s i x) (seqOf D t i y) = seqOf D v i (op i x y) :=
  DirectLimit.map₂_def (seqMap D s) (seqMap D t) (seqMap D v) (fun i x y => op i x y) h i x y

private def seqD (b : Bool) (i j : ℤ) :
    seqValue D (b,i) →ₗ[ℚ] seqValue D (b,j) :=
  seqUnary D (fun l => ((complex (D.obj l) b).d i j).hom)
    (fun _ _ h x => onValue_d (D.map (homOfLE h)) b i j x)

private lemma seqD_of (b : Bool) (i j : ℤ) (l : ℕ) (x : seqStage D (b,i) l) :
    seqD D b i j (seqOf D (b,i) l x) = seqOf D (b,j) l ((complex (D.obj l) b).d i j x) := rfl

private abbrev seqComplex (b : Bool) : RationalComplex.{u} where
  X i := ModuleCat.of ℚ (seqValue D (b,i))
  d i j := ModuleCat.ofHom (seqD D b i j)
  shape i j h := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    obtain ⟨l,y,rfl⟩ := seqExists D (b,i) x
    change seqD D b i j (seqOf D _ l y) = 0
    rw [seqD_of, (complex (D.obj l) b).shape i j h]
    exact map_zero (seqOf D (b,j) l)
  d_comp_d' i j k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    obtain ⟨l,y,rfl⟩ := seqExists D (b,i) x
    change seqD D b j k (seqD D b i j (seqOf D _ l y)) = 0
    rw [seqD_of, seqD_of, show (complex (D.obj l) b).d j k ((complex (D.obj l) b).d i j y) = 0 from
      ConcreteCategory.congr_hom ((complex (D.obj l) b).d_comp_d i j k) y, map_zero]

private lemma seqReindex_of (b : Bool) {i j : ℤ} (e : i = j) (l : ℕ) (x : seqStage D (b,i) l) :
    reindex (seqComplex D b) e (seqOf D (b,i) l x) =
      seqOf D (b,j) l (reindex (complex (D.obj l) b) e x) := by
  subst j
  rfl

private def seqOne : seqValue D (alg 0) :=
  seqOf D (alg 0) 0 (D.obj 0).algebra.one

private lemma seqOne_of (l : ℕ) : seqOne D = seqOf D (alg 0) l (D.obj l).algebra.one := by
  unfold seqOne
  rw [← seqOf_map D (alg 0) (Nat.zero_le l) (D.obj 0).algebra.one]
  exact congrArg (seqOf D (alg 0) l) ((D.map (homOfLE (Nat.zero_le l))).g_one)

private noncomputable def seqMul (i j : ℤ) :
    seqValue D (alg i) →ₗ[ℚ] seqValue D (alg j) →ₗ[ℚ] seqValue D (alg (i+j)) :=
  seqBinary D (fun l => (D.obj l).algebra.mul i j) (fun _ _ h => (D.map (homOfLE h)).g_mul i j)

private lemma seqMul_of (i j : ℤ) (l : ℕ) (x : seqStage D (alg i) l) (y : seqStage D (alg j) l) :
    seqMul D i j (seqOf D (alg i) l x) (seqOf D (alg j) l y) =
      seqOf D (alg (i+j)) l ((D.obj l).algebra.mul i j x y) :=
  seqBinary_of D _ _ _ _ _

private noncomputable def seqAct (i j : ℤ) :
    seqValue D (alg i) →ₗ[ℚ] seqValue D (mod j) →ₗ[ℚ] seqValue D (mod (i+j)) :=
  seqBinary D (fun l => (D.obj l).act i j) (fun _ _ h => (D.map (homOfLE h)).f_act i j)

private lemma seqAct_of (i j : ℤ) (l : ℕ) (x : seqStage D (alg i) l) (y : seqStage D (mod j) l) :
    seqAct D i j (seqOf D (alg i) l x) (seqOf D (mod j) l y) =
      seqOf D (mod (i+j)) l ((D.obj l).act i j x y) :=
  seqBinary_of D _ _ _ _ _

private def seqH (i : ℤ) : seqValue D (mod i) →ₗ[ℚ] seqValue D (alg i) :=
  seqUnary D (fun l => ((D.obj l).h.f i).hom) (fun _ _ h x =>
    ConcreteCategory.congr_hom (congrArg (fun w => w.f i) (D.map (homOfLE h)).comm) x)

private lemma seqH_of (i : ℤ) (l : ℕ) (x : seqStage D (mod i) l) :
    seqH D i (seqOf D (mod i) l x) = seqOf D (alg i) l ((D.obj l).h.f i x) := rfl

private def seqChainH : seqComplex D false ⟶ seqComplex D true where
  f i := ModuleCat.ofHom (seqH D i)
  comm' i j _ := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    obtain ⟨l,y,rfl⟩ := seqExists D (mod i) x
    change seqD D true i j (seqH D i (seqOf D _ l y)) =
      seqH D j (seqD D false i j (seqOf D _ l y))
    simp only [seqD_of, seqH_of]
    exact congrArg (seqOf D (alg j) l) (ConcreteCategory.congr_hom ((D.obj l).h.comm i j) y)

-- Every algebra identity involves finitely many elements, represented at a common stage.
private def seqAlgebra : RationalCDGA.{u} where
  complex := seqComplex D true
  one := seqOne D
  mul := seqMul D
  one_mul i x := by
    obtain ⟨l,y,rfl⟩ := seqExists D (alg i) x
    change reindex (seqComplex D true) _ (seqMul D 0 i (seqOne D) (seqOf D (alg i) l y)) = _
    rw [seqOne_of D l, seqMul_of, seqReindex_of, (D.obj l).algebra.one_mul]
  mul_one i x := by
    obtain ⟨l,y,rfl⟩ := seqExists D (alg i) x
    change reindex (seqComplex D true) _ (seqMul D i 0 (seqOf D (alg i) l y) (seqOne D)) = _
    rw [seqOne_of D l, seqMul_of, seqReindex_of, (D.obj l).algebra.mul_one]
  mul_assoc i j k x y z := by
    obtain ⟨l,a,b,c,rfl,rfl,rfl⟩ := seqExists₃ D (alg i) (alg j) (alg k) x y z
    simp only [seqMul_of, seqReindex_of, (D.obj l).algebra.mul_assoc]
  mul_comm i j x y := by
    obtain ⟨l,a,b,rfl,rfl⟩ := seqExists₂ D (alg i) (alg j) x y
    simp only [seqMul_of, seqReindex_of, ← map_smul]
    exact congrArg (seqOf D (alg (i+j)) l) ((D.obj l).algebra.mul_comm i j a b)
  d_one := by
    change seqD D true 0 1 (seqOne D) = 0
    rw [seqOne_of D 0, seqD_of, (D.obj 0).algebra.d_one, map_zero]
  leibniz i j x y := by
    obtain ⟨l,a,b,rfl,rfl⟩ := seqExists₂ D (alg i) (alg j) x y
    change seqD D true (i+j) (i+j+1) (seqMul D i j (seqOf D _ l a) (seqOf D _ l b)) =
      reindex (seqComplex D true) _ (seqMul D (i+1) j (seqD D true i (i+1) (seqOf D _ l a)) (seqOf D _ l b)) +
        ((-1 : ℚ) ^ i) • reindex (seqComplex D true) _
          (seqMul D i (j+1) (seqOf D _ l a) (seqD D true j (j+1) (seqOf D _ l b)))
    simp only [seqD_of, seqMul_of, seqReindex_of, ← map_smul, ← map_add]
    exact congrArg (seqOf D (alg (i+j+1)) l) ((D.obj l).algebra.leibniz i j a b)

set_option maxHeartbeats 600000 in
private def seqObject : DualizingMap.{u} where
  algebra := seqAlgebra D
  moduleComplex := seqComplex D false
  act := seqAct D
  one_act j x := by
    obtain ⟨l,y,rfl⟩ := seqExists D (mod j) x
    change reindex (seqComplex D false) _ (seqAct D 0 j (seqOne D) (seqOf D _ l y)) = _
    rw [seqOne_of D l, seqAct_of, seqReindex_of, (D.obj l).one_act]
  mul_act i j k x y z := by
    change reindex (seqComplex D false) (add_assoc i j k)
      (seqAct D (i+j) k (seqMul D i j x y) z) = seqAct D i (j+k) x (seqAct D j k y z)
    obtain ⟨l,a,b,c,hx,hy,hz⟩ := seqExists₃ D (alg i) (alg j) (mod k) x y z
    rw [hx, hy, hz, seqMul_of, seqAct_of, seqAct_of, seqAct_of, seqReindex_of, (D.obj l).mul_act]
  leibniz i j x y := by
    obtain ⟨l,a,b,rfl,rfl⟩ := seqExists₂ D (alg i) (mod j) x y
    change seqD D false (i+j) (i+j+1) (seqAct D i j (seqOf D _ l a) (seqOf D _ l b)) =
      reindex (seqComplex D false) _ (seqAct D (i+1) j (seqD D true i (i+1) (seqOf D _ l a)) (seqOf D _ l b)) +
        ((-1 : ℚ) ^ i) • reindex (seqComplex D false) _
          (seqAct D i (j+1) (seqOf D _ l a) (seqD D false j (j+1) (seqOf D _ l b)))
    simp only [seqD_of, seqAct_of, seqReindex_of, ← map_smul, ← map_add]
    exact congrArg (seqOf D (mod (i+j+1)) l) ((D.obj l).leibniz i j a b)
  h := seqChainH D
  h_act i j x y := by
    change seqH D (i+j) (seqAct D i j x y) = seqMul D i j x (seqH D j y)
    obtain ⟨l,a,b,hx,hy⟩ := seqExists₂ D (alg i) (mod j) x y
    rw [hx, hy, seqAct_of, seqH_of, seqH_of, seqMul_of, (D.obj l).h_act]

private def seqInChain (l : ℕ) (b : Bool) : complex (D.obj l) b ⟶ seqComplex D b where
  f i := ModuleCat.ofHom (seqOf D (b,i) l)
  comm' _ _ _ := rfl

private noncomputable def seqIn (l : ℕ) : D.obj l ⟶ seqObject D where
  f := seqInChain D l false
  g := seqInChain D l true
  g_one := (seqOne_of D l).symm
  g_mul i j x y := (seqMul_of D i j l x y).symm
  f_act i j x y := (seqAct_of D i j l x y).symm
  comm := rfl

private lemma seqIn_exists (s : Gr) (x : carrier (seqObject D) s) :
    ∃ (l : ℕ) (y : seqStage D s l), x = onValue (seqIn D l) s y := by
  rcases s with ⟨b,n⟩
  cases b
  · exact seqExists D (mod n) x
  · exact seqExists D (alg n) x

private lemma seqIn_eventually_zero (s : Gr) (i : ℕ) (x : seqStage D s i)
    (hx : onValue (seqIn D i) s x = 0) :
    ∃ (j : ℕ) (h : i ≤ j), seqMap D s i j h x = 0 := by
  rcases s with ⟨b,n⟩
  cases b
  · exact seqOf_eq_zero D (mod n) i x hx
  · exact seqOf_eq_zero D (alg n) i x hx

private lemma seqIn_compat {i j : ℕ} (h : i ≤ j) :
    D.map (homOfLE h) ≫ seqIn D j = seqIn D i := by
  apply onValue_ext
  rintro ⟨b,n⟩ x
  cases b
  · exact seqOf_map D (mod n) h x
  · exact seqOf_map D (alg n) h x

section Desc

variable {X : DualizingMap.{u}} (q : ∀ l, D.obj l ⟶ X)
variable (hq : ∀ i j (h : i ≤ j), D.map (homOfLE h) ≫ q j = q i)

private def seqLiftValue (s : Gr) : seqValue D s →ₗ[ℚ] carrier X s :=
  DirectLimit.Module.lift ℚ ℕ (seqStage D s) (seqMap D s)
    (fun l => onValue (q l) s) (fun i j h x => by
      change onValue (q j) s (onValue (D.map (homOfLE h)) s x) = _
      rw [← onValue_comp, hq])

private lemma seqLiftValue_of (s : Gr) (l : ℕ) (x : seqStage D s l) :
    seqLiftValue D q hq s (seqOf D s l x) = onValue (q l) s x := rfl

private def seqLiftChain (b : Bool) : seqComplex D b ⟶ complex X b where
  f i := ModuleCat.ofHom (seqLiftValue D q hq (b,i))
  comm' i j _ := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    obtain ⟨l,y,rfl⟩ := seqExists D (b,i) x
    change (complex X b).d i j (seqLiftValue D q hq (b,i) (seqOf D (b,i) l y)) =
      seqLiftValue D q hq (b,j) (seqD D b i j (seqOf D (b,i) l y))
    simp only [seqD_of, seqLiftValue_of, onValue_d]

private noncomputable def seqDesc : seqObject D ⟶ X where
  f := seqLiftChain D q hq false
  g := seqLiftChain D q hq true
  g_one := by
    change seqLiftValue D q hq (alg 0) (seqOne D) = _
    rw [seqOne_of D 0, seqLiftValue_of]
    exact (q 0).g_one
  g_mul i j x y := by
    obtain ⟨l,a,b,rfl,rfl⟩ := seqExists₂ D (alg i) (alg j) x y
    change seqLiftValue D q hq (alg (i+j)) (seqMul D i j (seqOf D _ l a) (seqOf D _ l b)) =
      X.algebra.mul i j (seqLiftValue D q hq (alg i) (seqOf D _ l a))
        (seqLiftValue D q hq (alg j) (seqOf D _ l b))
    simp only [seqMul_of, seqLiftValue_of]
    exact (q l).g_mul i j a b
  f_act i j x y := by
    obtain ⟨l,a,b,rfl,rfl⟩ := seqExists₂ D (alg i) (mod j) x y
    change seqLiftValue D q hq (mod (i+j)) (seqAct D i j (seqOf D _ l a) (seqOf D _ l b)) =
      X.act i j (seqLiftValue D q hq (alg i) (seqOf D _ l a))
        (seqLiftValue D q hq (mod j) (seqOf D _ l b))
    simp only [seqAct_of, seqLiftValue_of]
    exact (q l).f_act i j a b
  comm := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => by
      obtain ⟨l,y,rfl⟩ := seqExists D (mod i) x
      change seqLiftValue D q hq (alg i) (seqH D i (seqOf D _ l y)) =
        X.h.f i (seqLiftValue D q hq (mod i) (seqOf D _ l y))
      simp only [seqH_of, seqLiftValue_of]
      exact ConcreteCategory.congr_hom (congrArg (fun w => w.f i) (q l).comm) y

private lemma seqIn_desc (l : ℕ) : seqIn D l ≫ seqDesc D q hq = q l := by
  apply onValue_ext
  rintro ⟨b,n⟩ x
  cases b <;> rfl

end Desc

private lemma seqHom_ext {X : DualizingMap.{u}} {f g : seqObject D ⟶ X}
    (h : ∀ l, seqIn D l ≫ f = seqIn D l ≫ g) : f = g := by
  apply onValue_ext
  intro s x
  obtain ⟨l,y,hx⟩ := seqIn_exists D s x
  rw [hx, ← onValue_comp, ← onValue_comp, h]

end

end Sequential


section CycleTower

private abbrev cycleStage {A B : DualizingMap.{u}} (p : A ⟶ B) :
    ℕ → Σ X : DualizingMap.{u}, X ⟶ B
  | 0 => ⟨presentation (factorRel A B), factorOut p⟩
  | n+1 => ⟨cycleObj (cycleStage p n).2, cycleOut (cycleStage p n).2⟩

private abbrev cycleStageIn {A B : DualizingMap.{u}} (p : A ⟶ B) (n : ℕ) :
    (cycleStage p n).1 ⟶ (cycleStage p (n+1)).1 :=
  cycleIn (cycleStage p n).2

private abbrev cycleTower {A B : DualizingMap.{u}} (p : A ⟶ B) : ℕ ⥤ DualizingMap.{u} :=
  { Functor.ofSequence (cycleStageIn p) with obj := fun n => (cycleStage p n).1 }

private lemma cycleTower_succ {A B : DualizingMap.{u}} (p : A ⟶ B) (n : ℕ) :
    (cycleTower p).map (homOfLE (n.le_add_right 1)) = cycleStageIn p n :=
  Functor.ofSequence_map_homOfLE_succ _ n

private lemma seqCompat_of_succ {D : ℕ ⥤ DualizingMap.{u}} {X : DualizingMap.{u}}
    (q : ∀ l, D.obj l ⟶ X)
    (hq : ∀ n, D.map (homOfLE (n.le_add_right 1)) ≫ q (n+1) = q n)
    (i j : ℕ) (h : i ≤ j) : D.map (homOfLE h) ≫ q j = q i := by
  let α : D ⟶ (Functor.const ℕ).obj X := NatTrans.ofSequence q (fun n => by
    change _ = q n ≫ 𝟙 X
    rw [Category.comp_id]
    exact hq n)
  exact (α.naturality (homOfLE h)).trans (Category.comp_id _)

private lemma cycleTower_compat {A B : DualizingMap.{u}} (p : A ⟶ B) (i j : ℕ) (h : i ≤ j) :
    (cycleTower p).map (homOfLE h) ≫ (cycleStage p j).2 = (cycleStage p i).2 := by
  apply seqCompat_of_succ
  intro n
  rw [cycleTower_succ]
  exact cycleIn_out (cycleStage p n).2

private noncomputable def cycleTowerOut {A B : DualizingMap.{u}} (p : A ⟶ B) :
    seqObject (cycleTower p) ⟶ B :=
  seqDesc (cycleTower p) (fun j => (cycleStage p j).2) (cycleTower_compat p)

private lemma cycleTower_fac {A B : DualizingMap.{u}} (p : A ⟶ B) (n : ℕ) :
    seqIn (cycleTower p) n ≫ cycleTowerOut p = (cycleStage p n).2 :=
  seqIn_desc _ _ _ _

private lemma cycleTower_surj {A B : DualizingMap.{u}} (p : A ⟶ B) (s : Gr) :
    Function.Surjective (onValue (cycleTowerOut p) s) := by
  intro x
  obtain ⟨y,hy⟩ := factorOut_surj p s x
  refine ⟨onValue (seqIn (cycleTower p) 0) s y, ?_⟩
  rw [← onValue_comp, cycleTower_fac]
  exact hy

private lemma cycleTower_kills {A B : DualizingMap.{u}} (p : A ⟶ B) :
    KernelFill (cycleTowerOut p) := by
  intro b i z
  -- Represent the cycle at a finite stage and advance until its differential vanishes.
  obtain ⟨k,w,hrep⟩ := seqIn_exists (cycleTower p) (b,i+1) z.val
  have hdz := z.property.2
  rw [hrep, ← onValue_d] at hdz
  obtain ⟨l,hkl,hl⟩ := seqIn_eventually_zero (cycleTower p) (b,i+1+1) k _ hdz
  let x := onValue ((cycleTower p).map (homOfLE hkl)) (b,i+1) w
  have hx0 : onValue (cycleStage p l).2 (b,i+1) x = 0 := by
    have h := z.property.1
    rw [hrep, ← onValue_comp, cycleTower_fac] at h
    change onValue (cycleStage p l).2 (b,i+1)
      (onValue ((cycleTower p).map (homOfLE hkl)) (b,i+1) w) = 0
    rw [← onValue_comp, cycleTower_compat]
    exact h
  have hxd : (complex (cycleStage p l).1 b).d (i+1) (i+1+1) x = 0 :=
    (onValue_d ((cycleTower p).map (homOfLE hkl)) b (i+1) (i+1+1) w).symm.trans hl
  obtain ⟨y,hy,dy⟩ := cycleStep_kills (cycleStage p l).2 b i ⟨x,hx0,hxd⟩
  refine ⟨onValue (seqIn (cycleTower p) (l+1)) (b,i) y, ?_, ?_⟩
  · rw [← onValue_comp, cycleTower_fac]
    exact hy
  · rw [← onValue_d, dy]
    change onValue (seqIn (cycleTower p) (l+1)) (b,i+1)
      (onValue (cycleStageIn p l) (b,i+1) x) = _
    rw [← onValue_comp, ← cycleTower_succ, seqIn_compat]
    change onValue (seqIn (cycleTower p) l) (b,i+1)
      (onValue ((cycleTower p).map (homOfLE hkl)) (b,i+1) w) = _
    rw [← onValue_comp, seqIn_compat, ← hrep]

private lemma cycleTower_lift {A B C E : DualizingMap.{u}} (p : A ⟶ B) (q : C ⟶ E)
    (hs : ∀ s : Gr, Function.Surjective (onValue q s)) (hk : KernelFill q)
    (f : (cycleTower p).obj 0 ⟶ C) (g : seqObject (cycleTower p) ⟶ E)
    (sq : CommSq f (seqIn (cycleTower p) 0) q g) :
    ∃ l : seqObject (cycleTower p) ⟶ C, seqIn (cycleTower p) 0 ≫ l = f ∧ l ≫ q = g := by
  let Lift (n : ℕ) := {l : (cycleTower p).obj n ⟶ C // l ≫ q = seqIn (cycleTower p) n ≫ g}
  have next (n : ℕ) (l : Lift n) :
      ∃ l' : (cycleTower p).obj (n+1) ⟶ C, cycleStageIn p n ≫ l' = l.val ∧
        l' ≫ q = seqIn (cycleTower p) (n+1) ≫ g := by
    apply cycleIn_lift (cycleStage p n).2 q hs hk l.val (seqIn (cycleTower p) (n+1) ≫ g)
    refine ⟨?_⟩
    have hsuc : cycleStageIn p n ≫ seqIn (cycleTower p) (n+1) = seqIn (cycleTower p) n := by
      rw [← cycleTower_succ p n, seqIn_compat]
    exact l.property.trans
      ((congrArg (fun v => v ≫ g) hsuc).symm.trans (Category.assoc _ _ _))
  let nextLift (n : ℕ) (l : Lift n) : Lift (n+1) :=
    ⟨Classical.choose (next n l), (Classical.choose_spec (next n l)).2⟩
  let lifts : ∀ n, Lift n := Nat.rec ⟨f,sq.w⟩ nextLift
  let m (n : ℕ) := (lifts n).val
  have hm := seqCompat_of_succ m (fun n => by
    rw [cycleTower_succ]
    exact (Classical.choose_spec (next n (lifts n))).1)
  refine ⟨seqDesc (cycleTower p) m hm, seqIn_desc _ _ _ _, ?_⟩
  apply seqHom_ext
  intro n
  rw [← Category.assoc, seqIn_desc]
  exact (lifts n).property

end CycleTower

end OMA.DualizingPresentation

namespace OMA.DualizingProof

private abbrev moduleForget : DualizingMap.{u} ⥤ RationalComplex.{u} where
  obj X := X.moduleComplex
  map p := p.f

private abbrev algebraForget : DualizingMap.{u} ⥤ RationalComplex.{u} where
  obj X := X.algebra.complex
  map p := p.g

private theorem square_ext {X Y : DualizingMap.{u}} {p q : X ⟶ Y}
    (hf : p.f = q.f) (hg : p.g = q.g) : p = q := by
  change DualizingMap.Hom X Y at p q
  cases p
  cases q
  cases hf
  cases hg
  rfl

private theorem comp_f {X Y Z : DualizingMap.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    (p ≫ q).f = p.f ≫ q.f := rfl

private theorem comp_g {X Y Z : DualizingMap.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    (p ≫ q).g = p.g ≫ q.g := rfl

private theorem d_natural {K L : RationalComplex.{u}} (p : K ⟶ L) (i j : ℤ)
    (x : K.X i) : L.d i j (p.f i x) = p.f j (K.d i j x) :=
  ConcreteCategory.congr_hom (p.comm i j) x

private theorem d_squared (K : RationalComplex.{u}) (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 := ConcreteCategory.congr_hom (K.d_comp_d i j k) x

private theorem square_comm {X Y : DualizingMap.{u}} (p : X ⟶ Y) (n : ℤ)
    (m : X.moduleComplex.X n) : p.g.f n (X.h.f n m) = Y.h.f n (p.f.f n m) :=
  ConcreteCategory.congr_hom (congrArg (fun t => t.f n) p.comm) m

private def bilinearMap
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ A] [Module ℚ B] [Module ℚ C]
    (f : A → B → C)
    (add₁ : ∀ a b c, f (a + b) c = f a c + f b c)
    (smul₁ : ∀ (r : ℚ) a b, f (r • a) b = r • f a b)
    (add₂ : ∀ a b c, f a (b + c) = f a b + f a c)
    (smul₂ : ∀ (r : ℚ) a b, f a (r • b) = r • f a b) :
    A →ₗ[ℚ] B →ₗ[ℚ] C where
  toFun a := { toFun := f a, map_add' := add₂ a, map_smul' := fun r b => smul₂ r a b }
  map_add' a b := LinearMap.ext (add₁ a b)
  map_smul' r a := LinearMap.ext (smul₁ r a)

section Limit

variable {J : Type u} [Category.{u} J]

private def sections (K : J ⥤ RationalComplex.{u}) (n : ℤ) :
    Submodule ℚ (∀ j, (K.obj j).X n) where
  carrier := {x | ∀ ⦃i j⦄ (a : i ⟶ j), (K.map a).f n (x i) = x j}
  zero_mem' := by intros; simp
  add_mem' := by
    intro x y hx hy i j a
    change (K.map a).f n (x i + y i) = x j + y j
    rw [map_add, hx a, hy a]
  smul_mem' := by
    intro r x hx i j a
    change (K.map a).f n (r • x i) = r • x j
    rw [map_smul, hx a]

private def sectionD (K : J ⥤ RationalComplex.{u}) (n m : ℤ) :
    sections K n →ₗ[ℚ] sections K m where
  toFun x := ⟨fun j => (K.obj j).d n m (x.val j), by
    intro i j a
    exact (d_natural (K.map a) n m (x.val i)).symm.trans
      (congrArg (fun t => (K.obj j).d n m t) (x.property a))⟩
  map_add' x y := Subtype.ext (funext fun j => map_add ((K.obj j).d n m).hom _ _)
  map_smul' r x := Subtype.ext (funext fun j => map_smul ((K.obj j).d n m).hom _ _)

private abbrev sectionComplex (K : J ⥤ RationalComplex.{u}) : RationalComplex.{u} where
  X n := ModuleCat.of ℚ (sections K n)
  d n m := ModuleCat.ofHom (sectionD K n m)
  shape n m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext j
    change (K.obj j).d n m (x.val j) = 0
    simp [HomologicalComplex.shape _ _ _ h]
  d_comp_d' n m l _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext j
    exact d_squared (K.obj j) n m l (x.val j)

private lemma section_reindex (K : J ⥤ RationalComplex.{u}) {n m : ℤ} (e : n = m)
    (x : (sectionComplex K).X n) (j : J) :
    (reindex (sectionComplex K) e x).val j = reindex (K.obj j) e (x.val j) := by
  subst e
  rfl

private def sectionEval (K : J ⥤ RationalComplex.{u}) (j : J) :
    sectionComplex K ⟶ K.obj j where
  f n := ModuleCat.ofHom
    { toFun x := x.val j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  comm' _ _ _ := rfl

private def sectionMap {K L : J ⥤ RationalComplex.{u}} (t : K ⟶ L) :
    sectionComplex K ⟶ sectionComplex L where
  f n := ModuleCat.ofHom
    { toFun x := ⟨fun j => (t.app j).f n (x.val j), by
        intro i j a
        have h := ConcreteCategory.congr_hom
          (congrArg (fun p => p.f n) (t.naturality a)) (x.val i)
        exact h.symm.trans (congrArg (fun z => (t.app j).f n z) (x.property a))⟩
      map_add' x y := Subtype.ext (funext fun j => map_add ((t.app j).f n).hom _ _)
      map_smul' r x := Subtype.ext (funext fun j => map_smul ((t.app j).f n).hom _ _) }
  comm' n m _ := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Subtype.ext (funext fun j => d_natural (t.app j) n m (x.val j))

private def sectionBilinear {K L M : J ⥤ RationalComplex.{u}} {i j k : ℤ}
    (t : ∀ a, (K.obj a).X i →ₗ[ℚ] (L.obj a).X j →ₗ[ℚ] (M.obj a).X k)
    (ht : ∀ ⦃a b⦄ (p : a ⟶ b) (x : (K.obj a).X i) (y : (L.obj a).X j),
      (M.map p).f k (t a x y) = t b ((K.map p).f i x) ((L.map p).f j y)) :
    sections K i →ₗ[ℚ] sections L j →ₗ[ℚ] sections M k :=
  bilinearMap
    (fun x y => ⟨fun a => t a (x.val a) (y.val a), by
      intro a b p
      rw [ht, x.property p, y.property p]⟩)
    (fun x y z => Subtype.ext (funext fun a => by
      change t a (x.val a + y.val a) (z.val a) = _
      rw [map_add]
      rfl))
    (fun r x y => Subtype.ext (funext fun a => by
      change t a (r • x.val a) (y.val a) = _
      rw [map_smul]
      rfl))
    (fun x y z => Subtype.ext (funext fun a => map_add (t a (x.val a)) _ _))
    (fun r x y => Subtype.ext (funext fun a => map_smul (t a (x.val a)) _ _))

private abbrev algDiagram (D : J ⥤ DualizingMap.{u}) := D ⋙ algebraForget
private abbrev modDiagram (D : J ⥤ DualizingMap.{u}) := D ⋙ moduleForget

private abbrev limitAlgebra (D : J ⥤ DualizingMap.{u}) : RationalCDGA.{u} where
  complex := sectionComplex (algDiagram D)
  one := ⟨fun j => (D.obj j).algebra.one, fun _ _ a => (D.map a).g_one⟩
  mul i j := sectionBilinear (fun a => (D.obj a).algebra.mul i j)
    (fun _ _ p x y => (D.map p).g_mul i j x y)
  one_mul i x := Subtype.ext (funext fun a => by
    rw [section_reindex]
    exact (D.obj a).algebra.one_mul i (x.val a))
  mul_one i x := Subtype.ext (funext fun a => by
    rw [section_reindex]
    exact (D.obj a).algebra.mul_one i (x.val a))
  mul_assoc i j k x y z := Subtype.ext (funext fun a => by
    rw [section_reindex]
    exact (D.obj a).algebra.mul_assoc i j k (x.val a) (y.val a) (z.val a))
  mul_comm i j x y := Subtype.ext (funext fun a => by
    change (D.obj a).algebra.mul i j (x.val a) (y.val a) =
      ((-1 : ℚ) ^ (i * j)) • ((reindex (sectionComplex (algDiagram D)) _ _).val a)
    rw [section_reindex]
    exact (D.obj a).algebra.mul_comm i j (x.val a) (y.val a))
  d_one := Subtype.ext (funext fun a => (D.obj a).algebra.d_one)
  leibniz i j x y := Subtype.ext (funext fun a => by
    change _ = (reindex (sectionComplex (algDiagram D)) _ _).val a +
      ((-1 : ℚ) ^ i) • (reindex (sectionComplex (algDiagram D)) _ _).val a
    rw [section_reindex, section_reindex]
    exact (D.obj a).algebra.leibniz i j (x.val a) (y.val a))

private abbrev limitObject (D : J ⥤ DualizingMap.{u}) : DualizingMap.{u} where
  algebra := limitAlgebra D
  moduleComplex := sectionComplex (modDiagram D)
  act i j := sectionBilinear (fun a => (D.obj a).act i j)
    (fun _ _ p x y => (D.map p).f_act i j x y)
  one_act i x := Subtype.ext (funext fun a => by
    rw [section_reindex]
    exact (D.obj a).one_act i (x.val a))
  mul_act i j k x y z := Subtype.ext (funext fun a => by
    rw [section_reindex]
    exact (D.obj a).mul_act i j k (x.val a) (y.val a) (z.val a))
  leibniz i j x y := Subtype.ext (funext fun a => by
    change _ = (reindex (sectionComplex (modDiagram D)) _ _).val a +
      ((-1 : ℚ) ^ i) • (reindex (sectionComplex (modDiagram D)) _ _).val a
    rw [section_reindex, section_reindex]
    exact (D.obj a).leibniz i j (x.val a) (y.val a))
  h := sectionMap
    { app := fun j => (D.obj j).h
      naturality := fun _ _ a => (D.map a).comm.symm }
  h_act i j a m := Subtype.ext (funext fun k => (D.obj k).h_act i j (a.val k) (m.val k))

private def limitProj (D : J ⥤ DualizingMap.{u}) (j : J) : limitObject D ⟶ D.obj j where
  f := sectionEval (modDiagram D) j
  g := sectionEval (algDiagram D) j
  g_one := rfl
  g_mul _ _ _ _ := rfl
  f_act _ _ _ _ := rfl
  comm := rfl

private def limitCone (D : J ⥤ DualizingMap.{u}) : Cone D where
  pt := limitObject D
  π :=
    { app := limitProj D
      naturality := by
        intro i j p
        apply square_ext
        · apply HomologicalComplex.hom_ext
          intro n
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact (Subtype.property x p).symm
        · apply HomologicalComplex.hom_ext
          intro n
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact (Subtype.property x p).symm }

private def sectionLift {K : J ⥤ RationalComplex.{u}} {X : RationalComplex.{u}}
    (p : (Functor.const J).obj X ⟶ K) : X ⟶ sectionComplex K where
  f n := ModuleCat.ofHom
    { toFun x := ⟨fun j => (p.app j).f n x, by
        intro i j a
        have w : p.app i ≫ K.map a = p.app j := by simpa using (p.naturality a).symm
        exact ConcreteCategory.congr_hom (congrArg (fun q => q.f n) w) x⟩
      map_add' x y := Subtype.ext (funext fun j => map_add ((p.app j).f n).hom x y)
      map_smul' r x := Subtype.ext (funext fun j => map_smul ((p.app j).f n).hom r x) }
  comm' n m _ := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Subtype.ext (funext fun j => d_natural (p.app j) n m x)

private def limitLift {D : J ⥤ DualizingMap.{u}} (s : Cone D) : s.pt ⟶ limitObject D where
  f := sectionLift
    { app := fun j => (s.π.app j).f
      naturality := fun _ _ a => congrArg DualizingMap.Hom.f (s.π.naturality a) }
  g := sectionLift
    { app := fun j => (s.π.app j).g
      naturality := fun _ _ a => congrArg DualizingMap.Hom.g (s.π.naturality a) }
  g_one := Subtype.ext (funext fun j => (s.π.app j).g_one)
  g_mul i j x y := Subtype.ext (funext fun a => (s.π.app a).g_mul i j x y)
  f_act i j x y := Subtype.ext (funext fun a => (s.π.app a).f_act i j x y)
  comm := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Subtype.ext (funext fun j => square_comm (s.π.app j) n x)

private def limitConeIsLimit (D : J ⥤ DualizingMap.{u}) : IsLimit (limitCone D) where
  lift := limitLift
  fac _ _ := by apply square_ext <;> rfl
  uniq s m hm := by
    apply square_ext
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext j
      exact ConcreteCategory.congr_hom
        (congrArg (fun p : s.pt ⟶ D.obj j => p.f.f n) (hm j)) x
    · apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext j
      exact ConcreteCategory.congr_hom
        (congrArg (fun p : s.pt ⟶ D.obj j => p.g.f n) (hm j)) x

private theorem dualizingHasLimits : HasLimitsOfSize.{u,u} DualizingMap.{u} where
  has_limits_of_shape _ := ⟨fun D => ⟨⟨limitCone D, limitConeIsLimit D⟩⟩⟩

end Limit

private abbrev componentEpis : MorphismProperty RationalComplex.{u} :=
  ⨅ n : ℤ, (epimorphisms _).inverseImage
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) n)

private instance : (componentEpis.{u}).IsStableUnderRetracts where
  of_retract h hg := (iInf_iff _ _).2 fun n =>
    of_retract (P := (epimorphisms _).inverseImage
      (HomologicalComplex.eval _ (ComplexShape.up ℤ) n)) h ((iInf_iff _ _).1 hg n)

private abbrev fib : MorphismProperty DualizingMap.{u} :=
  componentEpis.inverseImage moduleForget ⊓ componentEpis.inverseImage algebraForget

private abbrev weak : MorphismProperty DualizingMap.{u} :=
  (HomologicalComplex.quasiIso _ _).inverseImage moduleForget ⊓
    (HomologicalComplex.quasiIso _ _).inverseImage algebraForget

private lemma fib_iff {X Y : DualizingMap.{u}} (p : X ⟶ Y) :
    fib p ↔ (∀ n, Function.Surjective (p.f.f n)) ∧
      (∀ n, Function.Surjective (p.g.f n)) := by
  change (componentEpis p.f ∧ componentEpis p.g) ↔ _
  simp only [componentEpis, iInf_iff, inverseImage_iff, epimorphisms,
    HomologicalComplex.eval_map]
  exact and_congr (forall_congr' fun n => ModuleCat.epi_iff_surjective (p.f.f n))
    (forall_congr' fun n => ModuleCat.epi_iff_surjective (p.g.f n))

private lemma weak_iff {X Y : DualizingMap.{u}} (p : X ⟶ Y) :
    weak p ↔ QuasiIso p.f ∧ QuasiIso p.g := Iff.rfl

private structure PathData [HasBinaryProducts DualizingMap.{u}] (X : DualizingMap.{u}) where
  P : DualizingMap.{u}
  c : X ⟶ P
  e : P ⟶ X ⨯ X
  fac : c ≫ e = prod.lift (𝟙 X) (𝟙 X)
  hc : weak c
  he : fib e

private lemma path_argument [HasFiniteLimits DualizingMap.{u}]
    (ht : ∀ X : DualizingMap.{u}, fib (terminal.from X))
    (paths : ∀ X : DualizingMap.{u}, PathData X) :
    fib.{u}.llp ≤ weak.{u} := by
  intro X Y i hi
  haveI : HasLiftingProperty i (terminal.from X) := hi _ (ht X)
  let sr : CommSq (𝟙 X) i (terminal.from X) (terminal.from Y) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  let r : Y ⟶ X := sr.lift
  have hr : i ≫ r = 𝟙 X := sr.fac_left
  let py := paths Y
  let el : py.P ⟶ Y := py.e ≫ prod.fst
  let er : py.P ⟶ Y := py.e ≫ prod.snd
  have hel : weak el := by
    apply of_precomp weak _ _ py.hc
    have h : py.c ≫ el = 𝟙 Y := by
      change py.c ≫ (py.e ≫ prod.fst) = _
      rw [← Category.assoc, py.fac, prod.lift_fst]
    exact h.symm ▸ weak.id_mem Y
  have her : weak er := by
    apply of_precomp weak _ _ py.hc
    have h : py.c ≫ er = 𝟙 Y := by
      change py.c ≫ (py.e ≫ prod.snd) = _
      rw [← Category.assoc, py.fac, prod.lift_snd]
    exact h.symm ▸ weak.id_mem Y
  haveI : HasLiftingProperty i py.e := hi _ py.he
  let sq : CommSq (i ≫ py.c) i py.e (prod.lift (r ≫ i) (𝟙 Y)) := ⟨by
    rw [Category.assoc, py.fac]
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, Category.comp_id]
      rw [← Category.assoc, hr, Category.id_comp]
    · simp only [Category.assoc, prod.lift_snd, Category.comp_id]⟩
  have h₁ : sq.lift ≫ er = 𝟙 Y := by
    change sq.lift ≫ (py.e ≫ prod.snd) = _
    rw [← Category.assoc, sq.fac_right, prod.lift_snd]
  have h₀ : sq.lift ≫ el = r ≫ i := by
    change sq.lift ≫ (py.e ≫ prod.fst) = _
    rw [← Category.assoc, sq.fac_right, prod.lift_fst]
  have hw : weak sq.lift := of_postcomp weak _ _ her (by rw [h₁]; exact weak.id_mem Y)
  have hri : weak (r ≫ i) := by rw [← h₀]; exact weak.comp_mem _ _ hw hel
  have hsplit : RetractArrow i (r ≫ i) :=
    { i := Arrow.homMk i (𝟙 Y) (by simp [← Category.assoc, hr])
      r := Arrow.homMk r (𝟙 Y)
      retract := by ext <;> simp [hr] }
  exact of_retract hsplit hri

private noncomputable def modelFromFactorizations [HasFiniteLimits DualizingMap.{u}]
    [HasFiniteColimits DualizingMap.{u}]
    (hacyclic : fib.{u}.llp ≤ weak.{u})
    [HasFactorization fib.{u}.llp fib.{u}]
    [HasFactorization (fib.{u} ⊓ weak.{u}).llp (fib.{u} ⊓ weak.{u})] :
    ModelCategory DualizingMap.{u} := by
  letI : CategoryWithFibrations DualizingMap.{u} := ⟨fib⟩
  letI : CategoryWithWeakEquivalences DualizingMap.{u} := ⟨weak⟩
  letI : CategoryWithCofibrations DualizingMap.{u} := ⟨(fib ⊓ weak).llp⟩
  have htriv : trivialCofibrations DualizingMap.{u} = fib.llp := by
    change (fib ⊓ weak).llp ⊓ weak = fib.llp
    apply le_antisymm
    · intro X Y p hp
      obtain ⟨hc, hw⟩ := hp
      let a := factorizationData fib.llp fib p
      have haw : weak a.i := hacyclic _ a.hi
      have hpw : weak a.p := of_precomp weak _ _ haw (by rw [a.fac]; exact hw)
      haveI : HasLiftingProperty p a.p := hc _ ⟨a.hp, hpw⟩
      exact of_retract (RetractArrow.ofLeftLiftingProperty a.fac) a.hi
    · intro X Y p hp
      refine ⟨?_, hacyclic _ hp⟩
      change (fib ⊓ weak).llp p
      intro A B q hq
      exact hp q hq.1
  letI : IsWeakFactorizationSystem (trivialCofibrations DualizingMap.{u}) (fibrations DualizingMap.{u}) := by
    change IsWeakFactorizationSystem (trivialCofibrations DualizingMap.{u}) fib.{u}
    rw [htriv]
    exact IsWeakFactorizationSystem.mk' _ _ (fun _ p hi hp => hi p hp)
  letI : IsWeakFactorizationSystem (cofibrations DualizingMap.{u})
      (trivialFibrations DualizingMap.{u}) :=
    show IsWeakFactorizationSystem (fib.{u} ⊓ weak.{u}).llp (fib.{u} ⊓ weak.{u}) from
      IsWeakFactorizationSystem.mk' _ _ (fun _ p hi hp => hi p hp)
  letI : (weakEquivalences DualizingMap.{u}).HasTwoOutOfThreeProperty :=
    show weak.{u}.HasTwoOutOfThreeProperty from inferInstance
  exact ModelCategory.mk' _

end OMA.DualizingProof

namespace OMA.DualizingProof


private noncomputable def explicitTerminalIso [HasTerminal DualizingMap.{u}] :
    (⊤_ DualizingMap.{u}) ≅ limitObject (Functor.empty.{u} DualizingMap.{u}) :=
  terminalIsoIsTerminal
    (isLimitChangeEmptyCone _ (limitConeIsLimit (Functor.empty.{u} DualizingMap.{u}))
      _ (Iso.refl _))

private theorem terminalIsFib [HasTerminal DualizingMap.{u}] (X : DualizingMap.{u}) :
    fib (terminal.from X) := by
  let e := explicitTerminalIso.{u}
  apply (fib_iff _).2
  constructor <;> intro n x <;> refine ⟨0, ?_⟩
  · have h : e.hom.f.f n ((terminal.from X).f.f n 0) = e.hom.f.f n x := by
      apply Subtype.ext
      funext j
      exact j.as.elim
    have w := ConcreteCategory.congr_hom
      (congrArg (fun q : (⊤_ DualizingMap.{u}) ⟶ (⊤_ DualizingMap.{u}) => q.f.f n)
        e.hom_inv_id)
    exact (w _).symm.trans ((congrArg (fun z => e.inv.f.f n z) h).trans (w _))
  · have h : e.hom.g.f n ((terminal.from X).g.f n 0) = e.hom.g.f n x := by
      apply Subtype.ext
      funext j
      exact j.as.elim
    have w := ConcreteCategory.congr_hom
      (congrArg (fun q : (⊤_ DualizingMap.{u}) ⟶ (⊤_ DualizingMap.{u}) => q.g.f n)
        e.hom_inv_id)
    exact (w _).symm.trans ((congrArg (fun z => e.inv.g.f n z) h).trans (w _))

private abbrev Poly (V : Type u) [Zero V] := ℕ →₀ V

noncomputable section

section Polynomial

variable {V W : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

private def polyDeriv : Poly V →ₗ[ℚ] Poly V :=
  Finsupp.lsum ℚ fun n => (n : ℚ) • Finsupp.lsingle (n - 1)

private def polyIntegral : Poly V →ₗ[ℚ] Poly V :=
  Finsupp.lsum ℚ fun n => ((n + 1 : ℚ)⁻¹) • Finsupp.lsingle (n + 1)

private def polyEval (t : ℚ) : Poly V →ₗ[ℚ] V :=
  Finsupp.lsum ℚ fun n => (t ^ n) • LinearMap.id

private abbrev polyMap (f : V →ₗ[ℚ] W) : Poly V →ₗ[ℚ] Poly W :=
  Finsupp.mapRange.linearMap f

private lemma polyMap_coeff (f : V →ₗ[ℚ] W) (a : Poly V) (n : ℕ) :
    polyMap f a n = f (a n) := rfl

private lemma polyDeriv_coeff (a : Poly V) (n : ℕ) :
    polyDeriv a n = ((n : ℚ) + 1) • a (n + 1) := by
  have h : (Finsupp.lapply n : Poly V →ₗ[ℚ] V).comp polyDeriv =
      ((n : ℚ) + 1) • Finsupp.lapply (n + 1) := by
    apply Finsupp.lhom_ext
    intro k v
    cases k with
    | zero => simp [polyDeriv, Finsupp.lsum_single, Finsupp.single_eq_of_ne (Nat.succ_ne_zero n)]
    | succ k =>
      by_cases h : k = n
      · subst k
        simp [polyDeriv, Finsupp.lsum_single, Finsupp.smul_single]
      · simp [polyDeriv, Finsupp.lsum_single, Finsupp.smul_single,
          Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne ((show n + 1 ≠ k + 1 by omega))]
  exact LinearMap.congr_fun h a

private lemma polyIntegral_coeff_zero (a : Poly V) : polyIntegral a 0 = 0 := by
  have h : (Finsupp.lapply 0 : Poly V →ₗ[ℚ] V).comp polyIntegral = 0 := by
    apply Finsupp.lhom_ext
    intro k v
    simp [polyIntegral, Finsupp.lsum_single, Finsupp.smul_single,
      Finsupp.single_eq_of_ne (show (0 : ℕ) ≠ k + 1 by omega)]
  exact LinearMap.congr_fun h a

private lemma polyIntegral_coeff_succ (a : Poly V) (n : ℕ) :
    polyIntegral a (n + 1) = (((n : ℚ) + 1)⁻¹) • a n := by
  have h : (Finsupp.lapply (n + 1) : Poly V →ₗ[ℚ] V).comp polyIntegral =
      (((n : ℚ) + 1)⁻¹) • Finsupp.lapply n := by
    apply Finsupp.lhom_ext
    intro k v
    by_cases h : k = n
    · subst k
      simp [polyIntegral, Finsupp.lsum_single, Finsupp.smul_single]
    · simp [polyIntegral, Finsupp.lsum_single, Finsupp.smul_single,
        Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne ((show n + 1 ≠ k + 1 by omega))]
  exact LinearMap.congr_fun h a

private lemma polyEval_zero (a : Poly V) : polyEval 0 a = a 0 := by
  have h : (polyEval 0 : Poly V →ₗ[ℚ] V) = Finsupp.lapply 0 := by
    apply Finsupp.lhom_ext
    intro k v
    cases k <;> simp [polyEval, Finsupp.lsum_single, Finsupp.single_eq_of_ne (Nat.succ_ne_zero _).symm]
  exact LinearMap.congr_fun h a

private lemma polyEval_map (t : ℚ) (f : V →ₗ[ℚ] W) (a : Poly V) :
    polyEval t (polyMap f a) = f (polyEval t a) := by
  have h : (polyEval t).comp (polyMap f) = f.comp (polyEval t) := by
    apply Finsupp.lhom_ext
    intro k v
    simp [polyMap, Finsupp.mapRange_single, polyEval, Finsupp.lsum_single]
  exact LinearMap.congr_fun h a

private lemma polyEval_single (t : ℚ) (n : ℕ) (v : V) :
    polyEval t (Finsupp.single n v) = t ^ n • v := by
  simp [polyEval, Finsupp.lsum_single]

end Polynomial

private abbrev shiftLM (K : RationalComplex.{u}) {i j : ℤ} (e : i = j) :
    K.X i →ₗ[ℚ] K.X j := (K.XIsoOfEq e).hom.hom

private lemma shiftLM_apply (K : RationalComplex.{u}) {i j : ℤ} (e : i = j) (x : K.X i) :
    shiftLM K e x = reindex K e x := by
  subst e
  rfl

private lemma d_shift_in (K : RationalComplex.{u}) {i j : ℤ} (e : i = j)
    (k : ℤ) (x : K.X i) : K.d j k (shiftLM K e x) = K.d i k x := by
  subst e
  rfl

private lemma shift_d (K : RationalComplex.{u}) {j k : ℤ} (e : j = k)
    (i : ℤ) (x : K.X i) : shiftLM K e (K.d i j x) = K.d i k x := by
  subst e
  rfl

private lemma map_shift {K L : RationalComplex.{u}} (f : K ⟶ L) {i j : ℤ} (e : i = j)
    (x : K.X i) : f.f j (shiftLM K e x) = shiftLM L e (f.f i x) := by
  subst e
  rfl

private lemma path_d_natural {K L : RationalComplex.{u}} (p : K ⟶ L) (i j : ℤ)
    (x : K.X i) : L.d i j (p.f i x) = p.f j (K.d i j x) :=
  ConcreteCategory.congr_hom (p.comm i j) x

private lemma path_d_squared (K : RationalComplex.{u}) (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 := ConcreteCategory.congr_hom (K.d_comp_d i j k) x

private abbrev PathDegree (K : RationalComplex.{u}) (n : ℤ) :=
  Poly (K.X n) × Poly (K.X (n - 1))

private def pathD (K : RationalComplex.{u}) (n : ℤ) :
    PathDegree K n →ₗ[ℚ] PathDegree K (n + 1) :=
  ((polyMap (K.d n (n + 1)).hom).comp (LinearMap.fst _ _ _)).prod
    ((polyMap (shiftLM K (show n = n + 1 - 1 by omega))).comp
      (polyDeriv.comp (LinearMap.fst _ _ _) -
        (polyMap (K.d (n - 1) n).hom).comp (LinearMap.snd _ _ _)))

private lemma pathD_fst (K : RationalComplex.{u}) (n : ℤ) (x : PathDegree K n)
    (m : ℕ) :
    (pathD K n x).1 m = K.d n (n + 1) (x.1 m) := rfl

private lemma pathD_snd (K : RationalComplex.{u}) (n : ℤ) (x : PathDegree K n)
    (m : ℕ) :
    (pathD K n x).2 m = shiftLM K (show n = n + 1 - 1 by omega)
      (((m : ℚ) + 1) • x.1 (m + 1) - K.d (n - 1) n (x.2 m)) := by
  change shiftLM K _ (polyDeriv x.1 m - _) = _
  rw [polyDeriv_coeff]
  rfl

private lemma pathD_squared (K : RationalComplex.{u}) (n : ℤ) :
    ModuleCat.ofHom (pathD K n) ≫ ModuleCat.ofHom (pathD K (n + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change pathD K (n + 1) (pathD K n x) = 0
  apply Prod.ext
  · apply Finsupp.ext
    intro m
    rw [pathD_fst, pathD_fst, path_d_squared]
    rfl
  · apply Finsupp.ext
    intro m
    rw [pathD_snd, pathD_fst, pathD_snd, d_shift_in]
    have h : (K.d n (n + 1)).hom (((m : ℚ) + 1) • x.1 (m + 1) -
        K.d (n - 1) n (x.2 m)) = ((m : ℚ) + 1) • K.d n (n + 1) (x.1 (m + 1)) := by
      rw [map_sub, map_smul]
      change _ - K.d n (n + 1) (K.d (n - 1) n (x.2 m)) = _
      rw [path_d_squared, sub_zero]
    change shiftLM K _ (_ - (K.d n (n + 1)).hom (_ - _)) = 0
    rw [h, sub_self, map_zero]

private abbrev pathComplex (K : RationalComplex.{u}) : RationalComplex.{u} :=
  CochainComplex.of (fun n => ModuleCat.of ℚ (PathDegree K n))
    (fun n => ModuleCat.ofHom (pathD K n)) (pathD_squared K)

private lemma pathComplex_d (K : RationalComplex.{u}) (n : ℤ) (x : PathDegree K n) :
    (pathComplex K).d n (n + 1) x = pathD K n x := by
  exact ConcreteCategory.congr_hom
    (CochainComplex.of_d (fun n => ModuleCat.of ℚ (PathDegree K n))
      (fun n => ModuleCat.ofHom (pathD K n)) n) x

private def pathConstLM (K : RationalComplex.{u}) (n : ℤ) :
    K.X n →ₗ[ℚ] PathDegree K n :=
  (Finsupp.lsingle 0).prod 0

private def pathConst (K : RationalComplex.{u}) : K ⟶ pathComplex K :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (pathConstLM K n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (pathComplex K).d n (n + 1) (pathConstLM K n x) =
      pathConstLM K (n + 1) (K.d n (n + 1) x)
    rw [pathComplex_d]
    apply Prod.ext <;> apply Finsupp.ext <;> intro m
    · rw [pathD_fst]
      change K.d n (n + 1) (Finsupp.single 0 x m) = Finsupp.single 0 _ m
      rw [← Finsupp.mapRange_single (f := (K.d n (n + 1)).hom)
        (hf := (K.d n (n + 1)).hom.map_zero)]
      rfl
    · rw [pathD_snd]
      change shiftLM K _ (_ • Finsupp.single 0 x (m + 1) - (K.d _ _).hom 0) = 0
      rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero m), smul_zero, map_zero, sub_zero, map_zero])

private def pathEval (K : RationalComplex.{u}) (t : ℚ) : pathComplex K ⟶ K :=
  CochainComplex.ofHom
    (fun _ => ModuleCat.ofHom ((polyEval t).comp (LinearMap.fst _ _ _))) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change K.d n (n + 1) (polyEval t x.1) =
        polyEval t ((pathComplex K).d n (n + 1) x).1
      rw [pathComplex_d]
      exact (polyEval_map t (K.d n (n + 1)).hom x.1).symm)

private def pathHomotopyLM (K : RationalComplex.{u}) (n : ℤ) :
    PathDegree K n →ₗ[ℚ] PathDegree K (n - 1) :=
  (polyIntegral.comp (LinearMap.snd _ _ _)).prod 0

private lemma shift_fst (K : RationalComplex.{u}) {i j : ℤ} (e : i = j)
    (x : PathDegree K i) (n : ℕ) :
    (shiftLM (pathComplex K) e x).1 n = shiftLM K e (x.1 n) := by
  subst e
  rfl

private lemma shift_snd (K : RationalComplex.{u}) {i j : ℤ} (e : i = j)
    (x : PathDegree K i) (n : ℕ) :
    (shiftLM (pathComplex K) e x).2 n =
      shiftLM K (congrArg (fun n : ℤ => n - 1) e) (x.2 n) := by
  subst e
  rfl

private lemma shift_comp (K : RationalComplex.{u}) {i j k : ℤ}
    (e : i = j) (f : j = k) (x : K.X i) :
    shiftLM K f (shiftLM K e x) = shiftLM K (e.trans f) x := by
  subst e
  subst f
  rfl

private lemma pathDiff_fst (K : RationalComplex.{u}) {i j : ℤ} (e : i + 1 = j)
    (x : PathDegree K i) (n : ℕ) :
    ((pathComplex K).d i j x).1 n = K.d i j (x.1 n) := by
  subst j
  rw [pathComplex_d, pathD_fst]

private lemma pathDiff_snd (K : RationalComplex.{u}) {i j : ℤ} (e : i + 1 = j)
    (x : PathDegree K i) (n : ℕ) :
    ((pathComplex K).d i j x).2 n = shiftLM K (show i = j - 1 by omega)
      (((n : ℚ) + 1) • x.1 (n + 1) - K.d (i - 1) i (x.2 n)) := by
  subst j
  rw [pathComplex_d, pathD_snd]

private def pathHomotopy (K : RationalComplex.{u}) :
    Homotopy (𝟙 (pathComplex K)) (pathEval K 0 ≫ pathConst K) where
  hom i j := if e : i - 1 = j then
    ModuleCat.ofHom (pathHomotopyLM K i) ≫ ((pathComplex K).XIsoOfEq e).hom
    else 0
  zero i j h := by
    have hn : i - 1 ≠ j := by
      intro e
      apply h
      rw [ComplexShape.up_Rel]
      omega
    simp [hn]
  comm n := by
    have next : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    have prev : (ComplexShape.up ℤ).Rel (n - 1) n := by
      rw [ComplexShape.up_Rel]
      omega
    have hn : n + 1 - 1 = n := by omega
    have hp : n - 1 + 1 = n := by omega
    rw [dNext_eq _ next, prevD_eq _ prev, dif_pos hn, dif_pos rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x =
      shiftLM (pathComplex K) hn
        (pathHomotopyLM K (n + 1) ((pathComplex K).d n (n + 1) x)) +
      (pathComplex K).d (n - 1) n (pathHomotopyLM K n x) +
      pathConstLM K n (polyEval 0 x.1)
    apply Prod.ext
    · apply Finsupp.ext
      intro m
      simp only [Prod.fst_add, Finsupp.add_apply]
      rw [shift_fst K hn, pathDiff_fst K hp]
      change x.1 m = shiftLM K hn
          (polyIntegral (((pathComplex K).d n (n + 1) x).2) m) +
        K.d (n - 1) n (polyIntegral x.2 m) + Finsupp.single 0 (polyEval 0 x.1) m
      cases m with
      | zero =>
        rw [polyIntegral_coeff_zero, polyIntegral_coeff_zero, polyEval_zero]
        simp
      | succ m =>
        rw [polyIntegral_coeff_succ, polyIntegral_coeff_succ, map_smul,
          pathDiff_snd K rfl, shift_comp]
        change x.1 (m + 1) =
          (((m : ℚ) + 1)⁻¹) • (((m : ℚ) + 1) • x.1 (m + 1) -
            K.d (n - 1) n (x.2 m)) +
          (K.d (n - 1) n).hom ((((m : ℚ) + 1)⁻¹) • x.2 m) +
          Finsupp.single 0 (polyEval 0 x.1) (m + 1)
        have hm : (m : ℚ) + 1 ≠ 0 := by positivity
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm, one_smul, map_smul,
          sub_add_cancel, Finsupp.single_eq_of_ne (Nat.succ_ne_zero m), add_zero]
    · apply Finsupp.ext
      intro m
      simp only [Prod.snd_add, Finsupp.add_apply]
      rw [shift_snd K hn, pathDiff_snd K hp]
      change x.2 m = shiftLM K _ 0 +
        (((m : ℚ) + 1) • polyIntegral x.2 (m + 1) - (K.d _ _).hom 0) + 0
      have hm : (m : ℚ) + 1 ≠ 0 := by positivity
      rw [map_zero, map_zero, polyIntegral_coeff_succ, smul_smul, mul_inv_cancel₀ hm,
        one_smul, sub_zero, zero_add, add_zero]

private lemma pathConst_eval (K : RationalComplex.{u}) (t : ℚ) :
    pathConst K ≫ pathEval K t = 𝟙 K := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change polyEval t (Finsupp.single 0 x) = x
  rw [polyEval_single, pow_zero, one_smul]

private lemma pathConstQuasiIso (K : RationalComplex.{u}) : QuasiIso (pathConst K) := by
  let e : HomotopyEquiv K (pathComplex K) :=
    { hom := pathConst K
      inv := pathEval K 0
      homotopyHomInvId := Homotopy.ofEq (pathConst_eval K 0)
      homotopyInvHomId := (pathHomotopy K).symm }
  exact e.quasiIso_hom

private def pathMapLM {K L : RationalComplex.{u}} (f : K ⟶ L) (n : ℤ) :
    PathDegree K n →ₗ[ℚ] PathDegree L n :=
  (polyMap (f.f n).hom).prodMap (polyMap (f.f (n - 1)).hom)

private def pathMap {K L : RationalComplex.{u}} (f : K ⟶ L) :
    pathComplex K ⟶ pathComplex L :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (pathMapLM f n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (pathComplex L).d n (n + 1) (pathMapLM f n x) =
      pathMapLM f (n + 1) ((pathComplex K).d n (n + 1) x)
    rw [pathComplex_d, pathComplex_d]
    apply Prod.ext <;> apply Finsupp.ext <;> intro m
    · rw [pathD_fst]
      change L.d n (n + 1) (f.f n (x.1 m)) =
        f.f (n + 1) ((pathD K n x).1 m)
      rw [pathD_fst, path_d_natural]
    · rw [pathD_snd]
      change shiftLM L _ (((m : ℚ) + 1) • f.f n (x.1 (m + 1)) -
        L.d (n - 1) n (f.f (n - 1) (x.2 m))) = f.f (n + 1 - 1) ((pathD K n x).2 m)
      rw [pathD_snd, map_shift, path_d_natural]
      change _ = shiftLM L _ ((f.f n).hom (_ - _))
      simp only [map_sub, map_smul])

private lemma pathConst_natural {K L : RationalComplex.{u}} (f : K ⟶ L) :
    pathConst K ≫ pathMap f = f ≫ pathConst L := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change pathMapLM f n (pathConstLM K n x) = pathConstLM L n (f.f n x)
  apply Prod.ext
  · change polyMap (f.f n).hom (Finsupp.single 0 x) = Finsupp.single 0 (f.f n x)
    exact Finsupp.mapRange_single (hf := (f.f n).hom.map_zero)
  · change polyMap (f.f (n - 1)).hom 0 = 0
    exact map_zero _

private lemma pathEval_natural {K L : RationalComplex.{u}} (f : K ⟶ L) (t : ℚ) :
    pathMap f ≫ pathEval L t = pathEval K t ≫ f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact polyEval_map t (f.f n).hom x.1

section BilinearPolynomial

variable {A B C A' B' C' : Type u}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module ℚ A'] [Module ℚ B'] [Module ℚ C']

private def polyBilin (m : A →ₗ[ℚ] B →ₗ[ℚ] C) : Poly A →ₗ[ℚ] Poly B →ₗ[ℚ] Poly C :=
  Finsupp.lsum ℚ fun i =>
    (Finsupp.lsum ℚ).toLinearMap.comp
      (LinearMap.pi fun j =>
        (LinearMap.llcomp ℚ B C (Poly C) (Finsupp.lsingle (i + j))).comp m)

private lemma polyBilin_single (m : A →ₗ[ℚ] B →ₗ[ℚ] C)
    (i j : ℕ) (x : A) (y : B) :
    polyBilin m (Finsupp.single i x) (Finsupp.single j y) =
      Finsupp.single (i + j) (m x y) := by
  simp [polyBilin, Finsupp.lsum_single]

private lemma polyInduction {P : Poly A → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (n : ℕ) (a : A), P (Finsupp.single n a)) (x : Poly A) : P x :=
  Finsupp.induction x zero (fun n a y _ _ hy => add _ _ (single n a) hy)

private lemma polyBilin_map (m : A →ₗ[ℚ] B →ₗ[ℚ] C)
    (m' : A' →ₗ[ℚ] B' →ₗ[ℚ] C')
    (f : A →ₗ[ℚ] A') (g : B →ₗ[ℚ] B') (h : C →ₗ[ℚ] C')
    (hm : ∀ a b, h (m a b) = m' (f a) (g b))
    (x : Poly A) (y : Poly B) :
    polyMap h (polyBilin m x y) = polyBilin m' (polyMap f x) (polyMap g y) := by
  induction x using polyInduction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single i a =>
    induction y using polyInduction with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single j b =>
      simp only [polyBilin_single, polyMap, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single, hm]

private lemma polyEval_bilin (m : A →ₗ[ℚ] B →ₗ[ℚ] C) (t : ℚ)
    (x : Poly A) (y : Poly B) :
    polyEval t (polyBilin m x y) = m (polyEval t x) (polyEval t y) := by
  induction x using polyInduction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single i a =>
    induction y using polyInduction with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single j b =>
      simp only [polyBilin_single, polyEval_single, pow_add, map_smul,
        LinearMap.smul_apply, smul_smul, mul_comm (t ^ j) (t ^ i)]

private lemma polyBilin_const (m : A →ₗ[ℚ] B →ₗ[ℚ] C) (a : A) (y : Poly B) :
    polyBilin m (Finsupp.single 0 a) y = polyMap (m a) y := by
  induction y using polyInduction with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | single j b => simp [polyBilin_single, polyMap, Finsupp.mapRange_single]

private lemma polyBilin_const_right (m : A →ₗ[ℚ] B →ₗ[ℚ] C) (b : B) (x : Poly A) :
    polyBilin m x (Finsupp.single 0 b) = polyMap (m.flip b) x := by
  induction x using polyInduction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single i a => simp [polyBilin_single, polyMap, Finsupp.mapRange_single]

private lemma polyDeriv_single (n : ℕ) (a : A) :
    polyDeriv (Finsupp.single n a) = Finsupp.single (n - 1) ((n : ℚ) • a) := by
  simp [polyDeriv, Finsupp.lsum_single, Finsupp.smul_single]

private lemma polyDeriv_bilin (m : A →ₗ[ℚ] B →ₗ[ℚ] C) (x : Poly A) (y : Poly B) :
    polyDeriv (polyBilin m x y) =
      polyBilin m (polyDeriv x) y + polyBilin m x (polyDeriv y) := by
  induction x using polyInduction with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']
    abel
  | single i a =>
    induction y using polyInduction with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, hy, hy']
      abel
    | single j b =>
      simp only [polyBilin_single, polyDeriv_single, map_smul, LinearMap.smul_apply]
      cases i with
      | zero => simp
      | succ i =>
        cases j with
        | zero => simp
        | succ j =>
          have h₁ : i + 1 + (j + 1) - 1 = i + (j + 1) := by omega
          have h₂ : i + 1 + (j + 1 - 1) = i + (j + 1) := by omega
          rw [h₁, h₂, Nat.add_sub_cancel]
          rw [← Finsupp.single_add, ← add_smul, Nat.cast_add]

end BilinearPolynomial

private abbrev GradedBilinear (A B C : RationalComplex.{u}) :=
  ∀ i j : ℤ, A.X i →ₗ[ℚ] B.X j →ₗ[ℚ] C.X (i + j)

private abbrev polyShift (K : RationalComplex.{u}) {i j : ℤ} (e : i = j) :
    Poly (K.X i) →ₗ[ℚ] Poly (K.X j) :=
  polyMap (shiftLM K e)

private lemma polyShift_rfl (K : RationalComplex.{u}) {i : ℤ} (a : Poly (K.X i)) :
    polyShift K rfl a = a := by
  apply Finsupp.ext
  intro n
  rfl

private lemma polyShift_trans (K : RationalComplex.{u}) {i j k : ℤ}
    (e : i = j) (f : j = k) (x : Poly (K.X i)) :
    polyShift K f (polyShift K e x) = polyShift K (e.trans f) x := by
  apply Finsupp.ext
  intro n
  exact shift_comp K e f (x n)

private def polyOp {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    {i j k : ℤ} (e : i + j = k) : Poly (A.X i) →ₗ[ℚ] Poly (B.X j) →ₗ[ℚ] Poly (C.X k) :=
  (LinearMap.llcomp ℚ (Poly (B.X j)) (Poly (C.X (i + j))) (Poly (C.X k))
    (polyShift C e)).comp (polyBilin (m i j))

private lemma polyOp_shift {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    {i j k l : ℤ} (e : i + j = k) (f : k = l) (x : Poly (A.X i)) (y : Poly (B.X j)) :
    polyShift C f (polyOp m e x y) = polyOp m (e.trans f) x y :=
  polyShift_trans C e f (polyBilin (m i j) x y)

private lemma polyOp_shift_left {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    {i i' j k : ℤ} (e : i' + j = k) (f : i = i') (x : Poly (A.X i)) (y : Poly (B.X j)) :
    polyOp m e (polyShift A f x) y = polyOp m ((congrArg (· + j) f).trans e) x y := by
  subst i'
  rw [polyShift_rfl]

private lemma polyOp_shift_right {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    {i j j' k : ℤ} (e : i + j' = k) (f : j = j') (x : Poly (A.X i)) (y : Poly (B.X j)) :
    polyOp m e x (polyShift B f y) = polyOp m ((congrArg (i + ·) f).trans e) x y := by
  subst j'
  rw [polyShift_rfl]

private lemma pathReindex_fst (K : RationalComplex.{u}) {i j : ℤ}
    (e : i = j) (x : PathDegree K i) :
    (reindex (pathComplex K) e x).1 = polyShift K e x.1 := by
  subst j
  exact (polyShift_rfl K x.1).symm

private lemma pathReindex_snd (K : RationalComplex.{u}) {i j : ℤ}
    (e : i = j) (x : PathDegree K i) :
    (reindex (pathComplex K) e x).2 = polyShift K (congrArg (· - 1) e) x.2 := by
  subst j
  exact (polyShift_rfl K x.2).symm

private def pathOp {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (i j : ℤ) : PathDegree A i →ₗ[ℚ] PathDegree B j →ₗ[ℚ] PathDegree C (i + j) :=
  bilinearMap
    (fun x y => ⟨polyOp m rfl x.1 y.1,
      polyOp m (by omega) x.2 y.1 + ((-1 : ℚ) ^ i) • polyOp m (by omega) x.1 y.2⟩)
    (fun x y z => by
      apply Prod.ext
      · change polyOp m rfl (x.1 + y.1) z.1 = _
        rw [map_add, LinearMap.add_apply]
        rfl
      · change polyOp m _ (x.2 + y.2) z.1 + ((-1 : ℚ) ^ i) •
          polyOp m _ (x.1 + y.1) z.2 = _
        simp only [map_add, LinearMap.add_apply, smul_add]
        change _ = (_ + _) + (_ + _)
        abel)
    (fun r x y => by
      apply Prod.ext
      · change polyOp m rfl (r • x.1) y.1 = _
        rw [map_smul, LinearMap.smul_apply]
        rfl
      · change polyOp m _ (r • x.2) y.1 + ((-1 : ℚ) ^ i) •
          polyOp m _ (r • x.1) y.2 = _
        simp only [map_smul, LinearMap.smul_apply, smul_comm ((-1 : ℚ) ^ i) r]
        exact (smul_add _ _ _).symm)
    (fun x y z => by
      apply Prod.ext
      · change polyOp m rfl x.1 (y.1 + z.1) = _
        rw [map_add]
        rfl
      · change polyOp m _ x.2 (y.1 + z.1) + ((-1 : ℚ) ^ i) •
          polyOp m _ x.1 (y.2 + z.2) = _
        simp only [map_add, smul_add]
        change _ = (_ + _) + (_ + _)
        abel)
    (fun r x y => by
      apply Prod.ext
      · change polyOp m rfl x.1 (r • y.1) = _
        rw [map_smul]
        rfl
      · change polyOp m _ x.2 (r • y.1) + ((-1 : ℚ) ^ i) •
          polyOp m _ x.1 (r • y.2) = _
        simp only [map_smul, smul_comm ((-1 : ℚ) ^ i) r]
        exact (smul_add _ _ _).symm)

private lemma pathOp_fst {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (i j : ℤ) (x : PathDegree A i) (y : PathDegree B j) :
    (pathOp m i j x y).1 = polyOp m rfl x.1 y.1 := rfl

private lemma pathOp_snd {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (i j : ℤ) (x : PathDegree A i) (y : PathDegree B j) :
    (pathOp m i j x y).2 =
      polyOp m (by omega) x.2 y.1 + ((-1 : ℚ) ^ i) • polyOp m (by omega) x.1 y.2 := rfl

private lemma polyOp_single {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    {i j k : ℤ} (e : i + j = k) (r s : ℕ) (x : A.X i) (y : B.X j) :
    polyOp m e (Finsupp.single r x) (Finsupp.single s y) =
      Finsupp.single (r + s) (shiftLM C e (m i j x y)) := by
  change polyShift C e (polyBilin (m i j) _ _) = _
  simp only [polyBilin_single, polyShift, polyMap, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single]

private lemma polyOp_assoc {A B : RationalComplex.{u}}
    (m : GradedBilinear A A A) (a : GradedBilinear A B B)
    (h : ∀ i j k x y z,
      reindex B (add_assoc i j k) (a (i + j) k (m i j x y) z) =
        a i (j + k) x (a j k y z))
    {i j k l : ℤ} (e : i + j + k = l)
    (x : Poly (A.X i)) (y : Poly (A.X j)) (z : Poly (B.X k)) :
    polyOp a e (polyOp m rfl x y) z =
      polyOp a ((add_assoc i j k).symm.trans e) x (polyOp a rfl y z) := by
  induction x using polyInduction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single r x =>
    induction y using polyInduction with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single s y =>
      induction z using polyInduction with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | single t z =>
        simp only [polyOp_single, Nat.add_assoc, shiftLM_apply A rfl, shiftLM_apply B rfl]
        change Finsupp.single (r + (s + t)) (shiftLM B e (a (i+j) k (m i j x y) z)) = _
        have hh := congrArg (shiftLM B ((add_assoc i j k).symm.trans e))
          (h i j k x y z)
        rw [← shiftLM_apply, shift_comp] at hh
        exact congrArg (Finsupp.single (r + (s + t))) hh

private lemma polyOp_assoc_gen {A B : RationalComplex.{u}}
    (m : GradedBilinear A A A) (a : GradedBilinear A B B)
    (h : ∀ i j k x y z,
      reindex B (add_assoc i j k) (a (i + j) k (m i j x y) z) =
        a i (j + k) x (a j k y z))
    {i j k ij jk l : ℤ} (e₁ : i+j=ij) (e₂ : j+k=jk) (e : ij+k=l)
    (x : Poly (A.X i)) (y : Poly (A.X j)) (z : Poly (B.X k)) :
    polyOp a e (polyOp m e₁ x y) z =
      polyOp a (by omega) x (polyOp a e₂ y z) := by
  subst ij
  subst jk
  exact polyOp_assoc m a h e x y z

private lemma polyOp_comm {A : RationalComplex.{u}} (m : GradedBilinear A A A)
    (h : ∀ i j x y, m i j x y = ((-1 : ℚ) ^ (i * j)) •
      reindex A (add_comm j i) (m j i y x))
    {i j k : ℤ} (e : i + j = k) (x : Poly (A.X i)) (y : Poly (A.X j)) :
    polyOp m e x y =
      ((-1 : ℚ) ^ (i * j)) • polyOp m ((add_comm j i).trans e) y x := by
  induction x using polyInduction with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
  | single r x =>
    induction y using polyInduction with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, smul_add, hy, hy']
    | single s y =>
      simp only [polyOp_single, Nat.add_comm s r, Finsupp.smul_single]
      congr 1
      rw [h, map_smul, ← shiftLM_apply, shift_comp]

private lemma negOnePowAdd (i j : ℤ) :
    ((-1 : ℚ) ^ (i + j)) = (-1 : ℚ) ^ i * (-1 : ℚ) ^ j :=
  zpow_add₀ (by norm_num) i j

private lemma pathOp_assoc {A B : RationalComplex.{u}}
    (m : GradedBilinear A A A) (a : GradedBilinear A B B)
    (h : ∀ i j k x y z,
      reindex B (add_assoc i j k) (a (i + j) k (m i j x y) z) =
        a i (j + k) x (a j k y z))
    (i j k : ℤ) (x : PathDegree A i) (y : PathDegree A j) (z : PathDegree B k) :
    reindex (pathComplex B) (add_assoc i j k) (pathOp a (i + j) k (pathOp m i j x y) z) =
      pathOp a i (j + k) x (pathOp a j k y z) := by
  apply Prod.ext
  · simp only [pathReindex_fst, pathOp_fst, polyOp_shift]
    exact polyOp_assoc m a h _ _ _ _
  · simp only [pathReindex_snd, pathOp_snd, pathOp_fst, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, polyOp_shift]
    rw [polyOp_assoc_gen m a h _ (show j+k=j+k from rfl) _ x.2 y.1 z.1,
      polyOp_assoc_gen m a h _ (show (j-1)+k=j+k-1 by omega) _ x.1 y.2 z.1,
      polyOp_assoc_gen m a h _ (show j+(k-1)=j+k-1 by omega) _ x.1 y.1 z.2,
      negOnePowAdd, mul_smul, smul_add]
    abel

private lemma pathOp_comm {A : RationalComplex.{u}} (m : GradedBilinear A A A)
    (h : ∀ i j x y, m i j x y = ((-1 : ℚ) ^ (i * j)) •
      reindex A (add_comm j i) (m j i y x))
    (i j : ℤ) (x : PathDegree A i) (y : PathDegree A j) :
    pathOp m i j x y = ((-1 : ℚ) ^ (i * j)) •
      reindex (pathComplex A) (add_comm j i) (pathOp m j i y x) := by
  apply Prod.ext
  · change _ = ((-1 : ℚ) ^ (i*j)) • (reindex (pathComplex A) _ (pathOp m j i y x)).1
    simp only [pathReindex_fst, pathOp_fst, polyOp_shift]
    exact polyOp_comm m h _ _ _
  · change _ = ((-1 : ℚ) ^ (i*j)) • (reindex (pathComplex A) _ (pathOp m j i y x)).2
    simp only [pathReindex_snd, pathOp_snd, map_add, map_smul, polyOp_shift, smul_add,
      smul_smul]
    rw [polyOp_comm m h _ x.2 y.1, polyOp_comm m h _ x.1 y.2, smul_smul,
      ← negOnePowAdd, ← negOnePowAdd]
    have hi : i + i*(j-1) = i*j := by ring
    -- The first mixed coefficient differs from the double interchange by 2j.
    have hp : ((-1 : ℚ) ^ ((i-1)*j)) = (-1 : ℚ) ^ (i*j+j) := by
      have he : i*j+j = (i-1)*j + 2*j := by ring
      have ht : (-1 : ℚ) ^ (2 * j) = 1 := by
        rw [zpow_mul, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      rw [he, negOnePowAdd, ht, mul_one]
    simp only [hp, hi]
    exact add_comm _ _

private abbrev polyD (K : RationalComplex.{u}) (i j : ℤ) :
    Poly (K.X i) →ₗ[ℚ] Poly (K.X j) := polyMap (K.d i j).hom

private lemma polyD_shift (K : RationalComplex.{u}) {i j : ℤ}
    (e : i = j) (l : ℤ) (x : Poly (K.X i)) :
    polyD K j l (polyShift K e x) = polyD K i l x := by
  apply Finsupp.ext
  intro n
  exact d_shift_in K e l (x n)

private lemma polyShift_d (K : RationalComplex.{u}) {j k : ℤ}
    (e : j = k) (i : ℤ) (x : Poly (K.X i)) :
    polyShift K e (polyD K i j x) = polyD K i k x := by
  apply Finsupp.ext
  intro n
  exact shift_d K e i (x n)

private lemma pathDiff_poly_fst (K : RationalComplex.{u}) {i j : ℤ} (e : i + 1 = j)
    (x : PathDegree K i) :
    ((pathComplex K).d i j x).1 = polyD K i j x.1 := by
  apply Finsupp.ext
  exact pathDiff_fst K e x

private lemma pathDiff_poly_snd (K : RationalComplex.{u}) {i j : ℤ} (e : i + 1 = j)
    (x : PathDegree K i) :
    ((pathComplex K).d i j x).2 =
      polyShift K (show i = j - 1 by omega) (polyDeriv x.1) - polyD K (i-1) (j-1) x.2 := by
  apply Finsupp.ext
  intro n
  rw [pathDiff_snd K e, map_sub]
  simp only [Finsupp.sub_apply, polyMap_coeff, polyDeriv_coeff, shift_d]

private lemma polyDeriv_op {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    {i j k : ℤ} (e : i + j = k) (x : Poly (A.X i)) (y : Poly (B.X j)) :
    polyDeriv (polyOp m e x y) = polyOp m e (polyDeriv x) y + polyOp m e x (polyDeriv y) := by
  subst k
  change polyDeriv (polyShift C rfl (polyBilin (m i j) x y)) = _
  simp only [polyOp, LinearMap.comp_apply, LinearMap.llcomp_apply, polyShift_rfl]
  exact polyDeriv_bilin _ _ _

private lemma polyD_op {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (h : ∀ i j x y, C.d (i+j) (i+j+1) (m i j x y) =
      reindex C (by omega) (m (i+1) j (A.d i (i+1) x) y) +
        ((-1 : ℚ)^i) • reindex C (by omega) (m i (j+1) x (B.d j (j+1) y)))
    {i j k l : ℤ} (e : i+j=k) (f : k+1=l)
    (x : Poly (A.X i)) (y : Poly (B.X j)) :
    polyD C k l (polyOp m e x y) =
      polyOp m (by omega) (polyD A i (i+1) x) y +
        ((-1 : ℚ)^i) • polyOp m (by omega) x (polyD B j (j+1) y) := by
  subst k
  subst l
  induction x using polyInduction with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
    abel
  | single r x =>
    induction y using polyInduction with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, smul_add, hy, hy']
      abel
    | single s y =>
      simp only [polyD, polyOp_single, polyMap, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single, shiftLM_apply, Finsupp.smul_single, ← Finsupp.single_add]
      exact congrArg (Finsupp.single (r+s)) (h i j x y)

private lemma polyD_op_to {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (h : ∀ i j x y, C.d (i+j) (i+j+1) (m i j x y) =
      reindex C (by omega) (m (i+1) j (A.d i (i+1) x) y) +
        ((-1 : ℚ)^i) • reindex C (by omega) (m i (j+1) x (B.d j (j+1) y)))
    {i j k l i' j' : ℤ} (e : i+j=k) (f : k+1=l) (ei : i+1=i') (ej : j+1=j')
    (x : Poly (A.X i)) (y : Poly (B.X j)) :
    polyD C k l (polyOp m e x y) =
      polyOp m (by omega) (polyD A i i' x) y +
        ((-1 : ℚ)^i) • polyOp m (by omega) x (polyD B j j' y) := by
  subst i'
  subst j'
  exact polyD_op m h e f x y

private lemma negOnePowSucc (i : ℤ) : (-1 : ℚ) ^ (i + 1) = -((-1 : ℚ) ^ i) := by
  rw [negOnePowAdd, zpow_one, mul_neg, mul_one]

private lemma negOnePowPred (i : ℤ) : (-1 : ℚ) ^ (i - 1) = -((-1 : ℚ) ^ i) := by
  have h := negOnePowSucc (i - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

private lemma pathOp_leibniz {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (h : ∀ i j x y, C.d (i+j) (i+j+1) (m i j x y) =
      reindex C (by omega) (m (i+1) j (A.d i (i+1) x) y) +
        ((-1 : ℚ)^i) • reindex C (by omega) (m i (j+1) x (B.d j (j+1) y)))
    (i j : ℤ) (x : PathDegree A i) (y : PathDegree B j) :
    (pathComplex C).d (i+j) (i+j+1) (pathOp m i j x y) =
      reindex (pathComplex C) (by omega) (pathOp m (i+1) j ((pathComplex A).d i (i+1) x) y) +
        ((-1 : ℚ)^i) • reindex (pathComplex C) (by omega)
          (pathOp m i (j+1) x ((pathComplex B).d j (j+1) y)) := by
  apply Prod.ext
  · change _ = (reindex (pathComplex C) _ _).1 + ((-1 : ℚ)^i) • (reindex (pathComplex C) _ _).1
    simp only [pathDiff_poly_fst _ rfl, pathOp_fst, pathReindex_fst, polyOp_shift]
    exact polyD_op m h rfl rfl x.1 y.1
  · change _ = (reindex (pathComplex C) _ _).2 + ((-1 : ℚ)^i) • (reindex (pathComplex C) _ _).2
    simp only [pathDiff_poly_snd _ rfl, pathDiff_poly_fst _ rfl, pathOp_fst, pathOp_snd,
      pathReindex_snd, polyDeriv_op, map_add, map_sub, map_smul, LinearMap.sub_apply,
      polyOp_shift, polyShift_trans, polyOp_shift_left, polyOp_shift_right]
    rw [polyD_op_to m h _ (by omega) (show i-1+1=i+1-1 by omega) rfl x.2 y.1,
      polyD_op_to m h _ (by omega) rfl (show j-1+1=j+1-1 by omega) x.1 y.2]
    have hsq : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by
      rw [← negOnePowAdd, show i+i=2*i by ring, zpow_mul]
      norm_num
    simp only [polyShift_rfl, negOnePowSucc, negOnePowPred, neg_smul,
      smul_add, smul_sub, smul_smul, hsq, one_smul]
    abel

private lemma polyOp_one_left {A B : RationalComplex.{u}} (m : GradedBilinear A B B)
    (one : A.X 0) (h : ∀ j x, reindex B (zero_add j) (m 0 j one x) = x)
    (j : ℤ) (y : Poly (B.X j)) :
    polyOp m (zero_add j) (Finsupp.single 0 one) y = y := by
  change polyShift B (zero_add j) (polyBilin (m 0 j) (Finsupp.single 0 one) y) = y
  rw [polyBilin_const]
  apply Finsupp.ext
  intro n
  exact (shiftLM_apply B _ _).trans (h j (y n))

private lemma polyOp_one_right {A : RationalComplex.{u}} (m : GradedBilinear A A A)
    (one : A.X 0) (h : ∀ i x, reindex A (add_zero i) (m i 0 x one) = x)
    (i : ℤ) (x : Poly (A.X i)) :
    polyOp m (add_zero i) x (Finsupp.single 0 one) = x := by
  change polyShift A (add_zero i) (polyBilin (m i 0) x (Finsupp.single 0 one)) = x
  rw [polyBilin_const_right]
  apply Finsupp.ext
  intro n
  exact (shiftLM_apply A _ _).trans (h i (x n))

private lemma pathOp_one_left {A B : RationalComplex.{u}} (m : GradedBilinear A B B)
    (one : A.X 0) (h : ∀ j x, reindex B (zero_add j) (m 0 j one x) = x)
    (j : ℤ) (y : PathDegree B j) :
    reindex (pathComplex B) (zero_add j) (pathOp m 0 j (pathConstLM A 0 one) y) = y := by
  apply Prod.ext
  · simp only [pathReindex_fst, pathOp_fst, polyOp_shift]
    exact polyOp_one_left m one h j y.1
  · simp only [pathReindex_snd, pathOp_snd, map_add, map_smul, polyOp_shift]
    change polyOp m _ (0 : Poly (A.X (0-1))) y.1 +
      (-1 : ℚ) ^ (0 : ℤ) • polyOp m _ (Finsupp.single 0 one) y.2 = y.2
    simp only [map_zero, LinearMap.zero_apply, zpow_zero, one_smul, zero_add]
    exact polyOp_one_left m one h (j-1) y.2

private lemma pathOp_one_right {A : RationalComplex.{u}} (m : GradedBilinear A A A)
    (one : A.X 0) (h : ∀ i x, reindex A (add_zero i) (m i 0 x one) = x)
    (i : ℤ) (x : PathDegree A i) :
    reindex (pathComplex A) (add_zero i) (pathOp m i 0 x (pathConstLM A 0 one)) = x := by
  apply Prod.ext
  · simp only [pathReindex_fst, pathOp_fst, polyOp_shift]
    exact polyOp_one_right m one h i x.1
  · simp only [pathReindex_snd, pathOp_snd, map_add, map_smul, polyOp_shift]
    change polyOp m _ x.2 (Finsupp.single 0 one) +
      (-1 : ℚ) ^ i • polyOp m _ x.1 (0 : Poly (A.X (0-1))) = x.2
    simp only [map_zero, smul_zero, add_zero]
    exact polyOp_one_right m one h (i-1) x.2

private lemma polyMap_op {A B C A' B' C' : RationalComplex.{u}} (m : GradedBilinear A B C)
    (m' : GradedBilinear A' B' C') (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (hm : ∀ i j x y, h.f (i+j) (m i j x y) = m' i j (f.f i x) (g.f j y))
    {i j k : ℤ} (e : i+j=k) (x : Poly (A.X i)) (y : Poly (B.X j)) :
    polyMap (h.f k).hom (polyOp m e x y) =
      polyOp m' e (polyMap (f.f i).hom x) (polyMap (g.f j).hom y) := by
  subst k
  change polyMap (h.f (i+j)).hom (polyShift C rfl (polyBilin (m i j) x y)) =
    polyShift C' rfl (polyBilin (m' i j) _ _)
  simp only [polyShift_rfl]
  exact polyBilin_map _ _ _ _ _ (hm i j) x y

private lemma pathMap_op {A B C A' B' C' : RationalComplex.{u}} (m : GradedBilinear A B C)
    (m' : GradedBilinear A' B' C') (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (hm : ∀ i j x y, h.f (i+j) (m i j x y) = m' i j (f.f i x) (g.f j y))
    (i j : ℤ) (x : PathDegree A i) (y : PathDegree B j) :
    (pathMap h).f (i+j) (pathOp m i j x y) =
      pathOp m' i j ((pathMap f).f i x) ((pathMap g).f j y) := by
  apply Prod.ext
  · exact polyMap_op m m' f g h hm rfl x.1 y.1
  · change polyMap (h.f (i+j-1)).hom
      (polyOp m _ x.2 y.1 + (-1 : ℚ)^i • polyOp m _ x.1 y.2) =
        polyOp m' _ (polyMap (f.f (i-1)).hom x.2) (polyMap (g.f j).hom y.1) +
          (-1 : ℚ)^i • polyOp m' _ (polyMap (f.f i).hom x.1) (polyMap (g.f (j-1)).hom y.2)
    simp only [map_add, map_smul, polyMap_op m m' f g h hm]

private def dualizingPath (X : DualizingMap.{u}) : DualizingMap.{u} where
  algebra :=
    { complex := pathComplex X.algebra.complex
      one := pathConstLM X.algebra.complex 0 X.algebra.one
      mul := pathOp X.algebra.mul
      one_mul := pathOp_one_left _ _ X.algebra.one_mul
      mul_one := pathOp_one_right _ _ X.algebra.mul_one
      mul_assoc := pathOp_assoc _ _ X.algebra.mul_assoc
      mul_comm := pathOp_comm _ X.algebra.mul_comm
      d_one := by
        have hh := path_d_natural (pathConst X.algebra.complex) 0 1 X.algebra.one
        change (pathComplex X.algebra.complex).d 0 1 ((pathConst X.algebra.complex).f 0 X.algebra.one) = _
        rw [hh, X.algebra.d_one, map_zero]
      leibniz := pathOp_leibniz _ X.algebra.leibniz }
  moduleComplex := pathComplex X.moduleComplex
  act := pathOp X.act
  one_act := pathOp_one_left _ _ X.one_act
  mul_act := pathOp_assoc _ _ X.mul_act
  leibniz := pathOp_leibniz _ X.leibniz
  h := pathMap X.h
  h_act i j x y := by
    have hh := pathMap_op X.act X.algebra.mul (𝟙 _) X.h X.h
      (fun i j x y => X.h_act i j x y) i j x y
    have hid : (pathMap (𝟙 X.algebra.complex)).f i x = x := by
      apply Prod.ext <;> apply Finsupp.ext <;> intro n <;> rfl
    exact hh.trans (congrArg (fun z => pathOp X.algebra.mul i j z ((pathMap X.h).f j y)) hid)

private lemma pathOp_const {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (i j : ℤ) (x : A.X i) (y : B.X j) :
    pathConstLM C (i+j) (m i j x y) =
      pathOp m i j (pathConstLM A i x) (pathConstLM B j y) := by
  apply Prod.ext
  · change Finsupp.single 0 (m i j x y) = polyOp m rfl (Finsupp.single 0 x) (Finsupp.single 0 y)
    rw [polyOp_single]
    rfl
  · change (0 : Poly (C.X (i+j-1))) = polyOp m _ (0 : Poly (A.X (i-1))) (Finsupp.single 0 y) +
      (-1 : ℚ)^i • polyOp m _ (Finsupp.single 0 x) (0 : Poly (B.X (j-1)))
    simp

private def dualizingPathConst (X : DualizingMap.{u}) : X ⟶ dualizingPath X where
  f := pathConst X.moduleComplex
  g := pathConst X.algebra.complex
  g_one := rfl
  g_mul := pathOp_const X.algebra.mul
  f_act := pathOp_const X.act
  comm := (pathConst_natural X.h).symm

private lemma pathOp_eval {A B C : RationalComplex.{u}} (m : GradedBilinear A B C)
    (t : ℚ) (i j : ℤ) (x : PathDegree A i) (y : PathDegree B j) :
    polyEval t (pathOp m i j x y).1 = m i j (polyEval t x.1) (polyEval t y.1) := by
  change polyEval t (polyShift C rfl (polyBilin (m i j) x.1 y.1)) = _
  rw [polyShift_rfl, polyEval_bilin]

private def dualizingPathEval (X : DualizingMap.{u}) (t : ℚ) : dualizingPath X ⟶ X where
  f := pathEval X.moduleComplex t
  g := pathEval X.algebra.complex t
  g_one := by
    change polyEval t (Finsupp.single 0 X.algebra.one) = _
    rw [polyEval_single, pow_zero, one_smul]
  g_mul := pathOp_eval X.algebra.mul t
  f_act := pathOp_eval X.act t
  comm := pathEval_natural X.h t

private lemma pathEval_pair_surjective (K : RationalComplex.{u}) (n : ℤ)
    (x y : K.X n) : ∃ z : PathDegree K n, (pathEval K 0).f n z = x ∧ (pathEval K 1).f n z = y := by
  refine ⟨⟨Finsupp.single 0 x + Finsupp.single 1 (y-x), 0⟩, ?_, ?_⟩
  · change polyEval 0 (Finsupp.single 0 x + Finsupp.single 1 (y-x)) = x
    simp only [map_add, polyEval_single, pow_zero, pow_one, one_smul, zero_smul, add_zero]
  · change polyEval 1 (Finsupp.single 0 x + Finsupp.single 1 (y-x)) = y
    simp only [map_add, polyEval_single, one_pow, one_smul]
    abel

private abbrev twoDiagram (X : DualizingMap.{u}) :=
  (Functor.const (Discrete (ULift.{u} Bool))).obj X

private abbrev twoCone {P X : DualizingMap.{u}} (l r : P ⟶ X) : Cone (twoDiagram X) where
  pt := P
  π :=
    { app := fun j => Bool.rec l r j.as.down
      naturality := by
        intro j k f
        have h := Discrete.eq_of_hom f
        cases j
        cases k
        cases h
        simp }

private abbrev twoLeft : Discrete (ULift.{u} Bool) := ⟨⟨false⟩⟩
private abbrev twoRight : Discrete (ULift.{u} Bool) := ⟨⟨true⟩⟩

private def explicitPairComparison [HasBinaryProducts DualizingMap.{u}] (X : DualizingMap.{u}) :
    limitObject (twoDiagram X) ≅ X ⨯ X where
  hom := prod.lift (limitProj (twoDiagram X) twoLeft) (limitProj (twoDiagram X) twoRight)
  inv := limitLift (twoCone prod.fst prod.snd)
  hom_inv_id := by
    apply (limitConeIsLimit (twoDiagram X)).hom_ext
    rintro ⟨⟨b⟩⟩
    cases b
    · change (prod.lift (limitProj (twoDiagram X) twoLeft) (limitProj (twoDiagram X) twoRight) ≫
          limitLift (twoCone (prod.fst : X ⨯ X ⟶ X) prod.snd)) ≫
        limitProj (twoDiagram X) twoLeft = 𝟙 _ ≫ limitProj (twoDiagram X) twoLeft
      rw [Category.assoc]
      have h := (limitConeIsLimit (twoDiagram X)).fac
        (twoCone (prod.fst : X ⨯ X ⟶ X) prod.snd) twoLeft
      change limitLift (twoCone (prod.fst : X ⨯ X ⟶ X) prod.snd) ≫
        limitProj (twoDiagram X) twoLeft = prod.fst at h
      rw [h]
      exact (prod.lift_fst _ _).trans (Category.id_comp _).symm
    · change (prod.lift (limitProj (twoDiagram X) twoLeft) (limitProj (twoDiagram X) twoRight) ≫
          limitLift (twoCone (prod.fst : X ⨯ X ⟶ X) prod.snd)) ≫
        limitProj (twoDiagram X) twoRight = 𝟙 _ ≫ limitProj (twoDiagram X) twoRight
      rw [Category.assoc]
      have h := (limitConeIsLimit (twoDiagram X)).fac
        (twoCone (prod.fst : X ⨯ X ⟶ X) prod.snd) twoRight
      change limitLift (twoCone (prod.fst : X ⨯ X ⟶ X) prod.snd) ≫
        limitProj (twoDiagram X) twoRight = prod.snd at h
      rw [h]
      exact (prod.lift_snd _ _).trans (Category.id_comp _).symm
  inv_hom_id := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst]
      exact ((limitConeIsLimit (twoDiagram X)).fac (twoCone prod.fst prod.snd) twoLeft).trans
        (Category.id_comp _).symm
    · rw [Category.assoc, prod.lift_snd]
      exact ((limitConeIsLimit (twoDiagram X)).fac (twoCone prod.fst prod.snd) twoRight).trans
        (Category.id_comp _).symm

private lemma explicitEndpointsFib (X : DualizingMap.{u}) :
    fib (limitLift (twoCone (dualizingPathEval X 0) (dualizingPathEval X 1))) := by
  apply (fib_iff _).2
  constructor
  · intro n y
    obtain ⟨z, hl, hr⟩ := pathEval_pair_surjective X.moduleComplex n
      (y.val twoLeft) (y.val twoRight)
    exact ⟨z, Subtype.ext (funext fun ⟨⟨b⟩⟩ => Bool.rec hl hr b)⟩
  · intro n y
    obtain ⟨z, hl, hr⟩ := pathEval_pair_surjective X.algebra.complex n
      (y.val twoLeft) (y.val twoRight)
    exact ⟨z, Subtype.ext (funext fun ⟨⟨b⟩⟩ => Bool.rec hl hr b)⟩

private def standardPathData [HasBinaryProducts DualizingMap.{u}] (X : DualizingMap.{u}) :
    PathData X where
  P := dualizingPath X
  c := dualizingPathConst X
  e := limitLift (twoCone (dualizingPathEval X 0) (dualizingPathEval X 1)) ≫
    (explicitPairComparison X).hom
  fac := by
    apply prod.hom_ext
    · simp only [explicitPairComparison, Category.assoc, prod.lift_fst]
      change _ ≫ (limitConeIsLimit (twoDiagram X)).lift
        (twoCone (dualizingPathEval X 0) (dualizingPathEval X 1)) ≫
        (limitCone (twoDiagram X)).π.app twoLeft = _
      rw [IsLimit.fac]
      apply square_ext <;> apply pathConst_eval
    · simp only [explicitPairComparison, Category.assoc, prod.lift_snd]
      change _ ≫ (limitConeIsLimit (twoDiagram X)).lift
        (twoCone (dualizingPathEval X 0) (dualizingPathEval X 1)) ≫
        (limitCone (twoDiagram X)).π.app twoRight = _
      rw [IsLimit.fac]
      apply square_ext <;> apply pathConst_eval
  hc := (weak_iff _).2 ⟨pathConstQuasiIso _, pathConstQuasiIso _⟩
  he := by
    apply comp_mem fib _ _ (explicitEndpointsFib X)
    exact fib.of_isIso _


end


section Kernel

private abbrev componentKernel {K L : RationalComplex.{u}} (p : K ⟶ L) (i : ℤ) :=
  LinearMap.ker (p.f i).hom

private def kernelD {K L : RationalComplex.{u}} (p : K ⟶ L) (i j : ℤ) :
    componentKernel p i →ₗ[ℚ] componentKernel p j :=
  (((K.d i j).hom).comp (componentKernel p i).subtype).codRestrict _ (fun x => by
    change p.f j (K.d i j x.val) = 0
    rw [← d_natural, show p.f i x.val = 0 from x.property, map_zero])

private def kernelComplex {K L : RationalComplex.{u}} (p : K ⟶ L) : RationalComplex.{u} where
  X i := ModuleCat.of ℚ (componentKernel p i)
  d i j := ModuleCat.ofHom (kernelD p i j)
  shape i j hij := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext (by
    change K.d i j x.val = 0
    rw [K.shape i j hij]
    rfl)
  d_comp_d' i j k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext (d_squared K i j k x.val)

private def kernelInc {K L : RationalComplex.{u}} (p : K ⟶ L) : kernelComplex p ⟶ K where
  f i := ModuleCat.ofHom (componentKernel p i).subtype
  comm' _ _ _ := rfl

private def kernelSequence {K L : RationalComplex.{u}} (p : K ⟶ L) :
    ShortComplex RationalComplex.{u} :=
  ShortComplex.mk (kernelInc p) p (HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => x.property)

private lemma kernelSequence_shortExact {K L : RationalComplex.{u}} (p : K ⟶ L)
    (hs : ∀ i, Function.Surjective (p.f i)) : (kernelSequence p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.moduleCat_exact_iff _).2
    have h (x : K.X i) (hx : p.f i x = 0) :
        ∃ y : componentKernel p i, y.val = x := ⟨⟨x,hx⟩, rfl⟩
    exact h
  · apply (ModuleCat.mono_iff_injective _).2
    exact (Subtype.val_injective : Function.Injective (fun x : componentKernel p i => x.val))
  · exact (ModuleCat.epi_iff_surjective _).2 (hs i)

private lemma kernelExact_iff {K L : RationalComplex.{u}} (p : K ⟶ L) (i : ℤ) :
    (kernelComplex p).ExactAt (i+1) ↔
    ∀ (z : K.X (i+1)), p.f (i+1) z = 0 → K.d (i+1) (i+1+1) z = 0 →
      ∃ w : K.X i, p.f i w = 0 ∧ K.d i (i+1) w = z := by
  have h₁ : (ComplexShape.up ℤ).prev (i+1) = i := by simp
  have h₂ : (ComplexShape.up ℤ).next (i+1) = i+1+1 := by simp
  rw [HomologicalComplex.exactAt_iff' (kernelComplex p) i (i+1) (i+1+1) h₁ h₂,
    ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h z hz hd
    obtain ⟨w, hw⟩ := h ⟨z,hz⟩ (Subtype.ext hd)
    exact ⟨w.val, w.property, congrArg Subtype.val hw⟩
  · intro h z hz
    obtain ⟨w, hw, hd⟩ := h z.val z.property (congrArg Subtype.val hz)
    exact ⟨⟨w,hw⟩, Subtype.ext hd⟩

private lemma quasiIso_iff_kernelAcyclic {K L : RationalComplex.{u}} (p : K ⟶ L)
    (hs : ∀ i, Function.Surjective (p.f i)) :
    QuasiIso p ↔ (kernelComplex p).Acyclic := by
  have h := kernelSequence_shortExact p hs
  constructor
  · exact h.acyclic_X₁
  · intro a
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have z (j : ℤ) : IsZero ((kernelComplex p).homology j) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (a j)
    have hm : Mono (HomologicalComplex.homologyMap p i) :=
      (h.homology_exact₂ i).mono_g ((z i).eq_of_src _ _)
    have he : Epi (HomologicalComplex.homologyMap p i) :=
      (h.homology_exact₃ i (i+1) (by simp)).epi_f ((z (i+1)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

open OMA.DualizingPresentation in
private lemma trivialFib_iff {A B : DualizingMap.{u}} (p : A ⟶ B) :
    (fib ⊓ weak) p ↔ (∀ s : Gr, Function.Surjective (onValue p s)) ∧ KernelFill p := by
  have surj : fib p ↔ ∀ s : Gr, Function.Surjective (onValue p s) := by
    rw [fib_iff]
    constructor
    · rintro ⟨hf,hg⟩ ⟨b,i⟩
      cases b
      · exact hf i
      · exact hg i
    · intro h
      exact ⟨fun i => h (mod i), fun i => h (alg i)⟩
  have acyclic (b : Bool) :
      (kernelComplex (onComplex p b)).Acyclic ↔
        ∀ (i : ℤ) (z : KernelCycle p b (i+1)),
          ∃ w : carrier A (b,i), onValue p (b,i) w = 0 ∧ (complex A b).d i (i+1) w = z.val := by
    constructor
    · intro h i z
      exact (kernelExact_iff (onComplex p b) i).1 (h (i+1)) z.val z.property.1 z.property.2
    · intro h j
      have e : j-1+1 = j := by omega
      rw [← e]
      apply (kernelExact_iff (onComplex p b) (j-1)).2
      exact fun z hz hd => h (j-1) ⟨z,hz,hd⟩
  change (fib p ∧ weak p) ↔ _
  rw [surj, weak_iff]
  refine and_congr_right (fun hs => ?_)
  rw [quasiIso_iff_kernelAcyclic p.f (fun i => hs (mod i)),
    quasiIso_iff_kernelAcyclic p.g (fun i => hs (alg i))]
  constructor
  · intro h b
    cases b
    · exact (acyclic false).1 h.1
    · exact (acyclic true).1 h.2
  · intro h
    exact ⟨(acyclic false).2 (h false), (acyclic true).2 (h true)⟩

end Kernel

open OMA.DualizingPresentation in
private theorem standardFibFactorization : HasFactorization fib.{u}.llp fib.{u} where
  nonempty_mapFactorizationData {A B} p := ⟨
    { Z := presentation (factorRel A B)
      i := factorIn A B
      p := factorOut p
      fac := factorIn_out p
      hi := by
        intro C D q hq
        have h := (fib_iff q).1 hq
        refine ⟨fun {f g} sq => ?_⟩
        have hsurj (s : Gr) : Function.Surjective (onValue q s) := by
          rcases s with ⟨b,n⟩
          cases b
          · exact h.1 n
          · exact h.2 n
        obtain ⟨l, hl, hr⟩ := factorIn_lift q hsurj f g sq
        exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hr }
      hp := (fib_iff _).2 ⟨fun n => factorOut_surj p (mod n), fun n => factorOut_surj p (alg n)⟩ }⟩

open OMA.DualizingPresentation in
private theorem standardTrivialFibFactorization :
    HasFactorization (fib.{u} ⊓ weak.{u}).llp (fib.{u} ⊓ weak.{u}) where
  nonempty_mapFactorizationData {A B} p :=
    ⟨{ Z := seqObject (cycleTower p)
       i := factorIn A B ≫ seqIn (cycleTower p) 0
       p := cycleTowerOut p
       fac := by rw [Category.assoc, cycleTower_fac]; exact factorIn_out p
       hi := by
         intro C D q hq
         have ⟨hs,hk⟩ := (trivialFib_iff q).1 hq
         refine ⟨fun {f g} sq => ?_⟩
         have sq₀ : CommSq f (factorIn A B) q (seqIn (cycleTower p) 0 ≫ g) :=
           ⟨sq.w.trans (Category.assoc _ _ _)⟩
         obtain ⟨l₀,hl₀,hr₀⟩ := factorIn_lift q hs f (seqIn (cycleTower p) 0 ≫ g) sq₀
         obtain ⟨l,hl,hr⟩ := cycleTower_lift p q hs hk l₀ g ⟨hr₀⟩
         exact CommSq.HasLift.mk' { l := l, fac_left := by rw [Category.assoc, hl, hl₀], fac_right := hr }
       hp := (trivialFib_iff _).2 ⟨cycleTower_surj p,cycleTower_kills p⟩ }⟩

end OMA.DualizingProof

open OMA.DualizingProof in
theorem OMA.solution : type_of% @OMA.S_mo_77094.main := by
  letI := dualizingHasLimits
  letI := OMA.DualizingPresentation.dualizingHasColimits
  letI := standardFibFactorization
  letI := standardTrivialFibFactorization
  exact ⟨inferInstance, inferInstance, modelFromFactorizations (path_argument terminalIsFib standardPathData),
    fun _ _ p => weak_iff p⟩
