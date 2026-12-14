-- Credit: @zhibuzhibu
import OMAStatements.S_mo_130667

namespace OMA.Work

instance primeThree : Fact (Nat.Prime 3) := ⟨by decide +kernel⟩
instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩

structure H where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq, Fintype

def op (x y : H) : H :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩

def hinv (x : H) : H :=
  ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

private theorem op_assoc (x y z : H) :
    op (op x y) z = op x (op y z) := by
  cases x
  cases y
  cases z
  dsimp [op]
  congr 1 <;> ring

private theorem zero_op (x : H) : op ⟨0, 0, 0⟩ x = x := by
  cases x
  dsimp [op]
  congr 1 <;> ring

private theorem op_zero (x : H) : op x ⟨0, 0, 0⟩ = x := by
  cases x
  dsimp [op]
  congr 1 <;> ring

private theorem hinv_op (x : H) : op (hinv x) x = ⟨0, 0, 0⟩ := by
  cases x
  dsimp [op, hinv]
  congr 1 <;> ring

instance : Group H where
  mul := op
  one := ⟨0, 0, 0⟩
  inv := hinv
  mul_assoc := op_assoc
  one_mul := zero_op
  mul_one := op_zero
  inv_mul_cancel := hinv_op

def z : H := ⟨0, 0, 1⟩
def gx : H := ⟨1, 0, 0⟩
def gy : H := ⟨0, 1, 0⟩

set_option maxRecDepth 4096 in
private theorem center_iff (x : H) :
    x ∈ Subgroup.center H ↔ x.a = 0 ∧ x.b = 0 := by
  revert x
  simp only [Subgroup.mem_center_iff]
  decide +kernel

private theorem z_central : z ∈ Subgroup.center H :=
  (center_iff z).mpr ⟨rfl, rfl⟩

private theorem z_comm (x : H) : z * x = x * z := by
  revert x
  decide +kernel

private theorem center_choices (x : H) (hx : x ∈ Subgroup.center H) :
    x = 1 ∨ x = z ∨ x = z * z := by
  revert x
  simp only [center_iff]
  decide +kernel

private theorem center_le_of_z_mem (M : Subgroup H) (hz : z ∈ M) :
    Subgroup.center H ≤ M := by
  intro x hx
  rcases center_choices x hx with h | h | h
  · rw [h]
    exact M.one_mem
  · rw [h]
    exact hz
  · rw [h]
    exact M.mul_mem hz hz

def centerEquiv : Subgroup.center H ≃ ZMod 3 where
  toFun x := x.1.c
  invFun c := ⟨⟨0, 0, c⟩, (center_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨a, b, c⟩, hx⟩
    rcases (center_iff (⟨a, b, c⟩ : H)).mp hx with ⟨ha, hb⟩
    apply Subtype.ext
    change (⟨0, 0, c⟩ : H) = ⟨a, b, c⟩
    change a = 0 at ha
    change b = 0 at hb
    rw [ha, hb]
  right_inv _ := rfl

theorem center_card : Nat.card (Subgroup.center H) = 3 := by
  calc
    Nat.card (Subgroup.center H) = Nat.card (ZMod 3) :=
      Nat.card_congr centerEquiv
    _ = 3 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel

theorem cardH : Nat.card H = 3 ^ (2 * 1 + 1) := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem center_ne_top : Subgroup.center H ≠ ⊤ := by
  intro heq
  have hx : gx ∈ Subgroup.center H := by
    rw [heq]
    trivial
  exact one_ne_zero ((center_iff gx).mp hx).1

def comm (x y : H) : H :=
  x * y * x⁻¹ * y⁻¹

set_option maxRecDepth 4096 in
private theorem comm_central (x y : H) :
    comm x y ∈ Subgroup.center H := by
  revert x y
  simp only [center_iff]
  decide +kernel

set_option maxRecDepth 4096 in
private theorem comm_choices (x y : H) :
    x * y = y * x ∨ comm x y = z ∨ comm x y * comm x y = z := by
  revert x y
  decide +kernel

private theorem z_mem_commutator : z ∈ commutator H := by
  change z ∈ Subgroup.closure _
  apply Subgroup.subset_closure
  exact ⟨gx, by trivial, gy, by trivial, by decide +kernel⟩

theorem commutator_eq_center : commutator H = Subgroup.center H := by
  apply le_antisymm
  · change Subgroup.closure _ ≤ Subgroup.center H
    unfold Subgroup.closure
    apply sInf_le
    rintro x ⟨a, _, b, _, rfl⟩
    exact comm_central a b
  · exact center_le_of_z_mem (commutator H) z_mem_commutator

def centralizerOf (x : H) : Subgroup H where
  carrier := {y | y * x = x * y}
  one_mem' := by simp
  mul_mem' := by
    intro y w hy hw
    change y * x = x * y at hy
    change w * x = x * w at hw
    change (y * w) * x = x * (y * w)
    calc
      (y * w) * x = y * (w * x) := mul_assoc _ _ _
      _ = y * (x * w) := by rw [hw]
      _ = (y * x) * w := (mul_assoc _ _ _).symm
      _ = (x * y) * w := by rw [hy]
      _ = x * (y * w) := mul_assoc _ _ _
  inv_mem' := by
    intro y hy
    change y * x = x * y at hy
    change y⁻¹ * x = x * y⁻¹
    apply mul_left_cancel (a := y)
    calc
      y * (y⁻¹ * x) = x := by simp
      _ = (x * y) * y⁻¹ := by simp
      _ = (y * x) * y⁻¹ := by rw [hy]
      _ = y * (x * y⁻¹) := mul_assoc _ _ _

private theorem z_mem_of_isCoatom (M : Subgroup H) (hM : IsCoatom M) :
    z ∈ M := by
  classical
  by_contra hz
  have hcomm : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
    intro x hx y hy
    have hc : comm x y ∈ M :=
      M.mul_mem
        (M.mul_mem (M.mul_mem hx hy) (M.inv_mem hx))
        (M.inv_mem hy)
    rcases comm_choices x y with h | h | h
    · exact h
    · exfalso
      apply hz
      rw [← h]
      exact hc
    · exfalso
      apply hz
      rw [← h]
      exact M.mul_mem hc hc
  have hleCenter : M ≤ Subgroup.center H := by
    intro x hx
    have hle : M ≤ centralizerOf x := by
      intro y hy
      change y * x = x * y
      exact hcomm y hy x hx
    have hzC : z ∈ centralizerOf x := z_comm x
    have hlt : M < centralizerOf x :=
      lt_iff_le_not_ge.mpr ⟨hle, fun hback => hz (hback hzC)⟩
    have htop : centralizerOf x = ⊤ := by
      apply hM.2
      exact hlt
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : y ∈ centralizerOf x := by
      rw [htop]
      trivial
    change y * x = x * y at hy
    simpa only [eq_comm] using hy
  have hlt : M < Subgroup.center H :=
    lt_iff_le_not_ge.mpr
      ⟨hleCenter, fun hback => hz (hback z_central)⟩
  apply center_ne_top
  apply hM.2
  exact hlt

def coordinate : Bool → H → ZMod 3
  | false, x => x.b
  | true, x => x.a

private theorem coordinate_mul (i : Bool) (x y : H) :
    coordinate i (x * y) = coordinate i x + coordinate i y := by
  cases i <;> rfl

private theorem coordinate_inv (i : Bool) (x : H) :
    coordinate i (x⁻¹) = -coordinate i x := by
  cases i <;> rfl

def hyperplane (i : Bool) : Subgroup H where
  carrier := {x | coordinate i x = 0}
  one_mem' := by
    cases i <;> rfl
  mul_mem' := by
    intro x y hx hy
    change coordinate i x = 0 at hx
    change coordinate i y = 0 at hy
    change coordinate i (x * y) = 0
    rw [coordinate_mul, hx, hy, add_zero]
  inv_mem' := by
    intro x hx
    change coordinate i x = 0 at hx
    change coordinate i (x⁻¹) = 0
    rw [coordinate_inv, hx, neg_zero]

private theorem coordinate_nonzero :
    ∀ i : Bool, ∃ x : H, coordinate i x ≠ 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem coordinate_cover :
    ∀ (i : Bool) (x y : H), coordinate i x ≠ 0 →
      coordinate i y = 0 ∨
      coordinate i (x⁻¹ * y) = 0 ∨
      coordinate i ((x * x)⁻¹ * y) = 0 := by
  decide +kernel

private theorem hyperplane_isCoatom (i : Bool) :
    IsCoatom (hyperplane i) := by
  classical
  constructor
  · intro htop
    rcases coordinate_nonzero i with ⟨x, hx⟩
    have hxP : x ∈ hyperplane i := by
      rw [htop]
      trivial
    exact hx hxP
  · intro M hlt
    have hle : hyperplane i ≤ M := le_of_lt hlt
    have hex : ∃ x : H, x ∈ M ∧ coordinate i x ≠ 0 := by
      by_contra hn
      have hback : M ≤ hyperplane i := by
        intro x hx
        change coordinate i x = 0
        by_contra hxa
        exact hn ⟨x, hx, hxa⟩
      exact (ne_of_lt hlt) (le_antisymm hle hback)
    rcases hex with ⟨x, hx, hxa⟩
    apply le_antisymm le_top
    intro y _
    rcases coordinate_cover i x y hxa with hy | hy | hy
    · exact hle hy
    · simpa only [mul_inv_cancel_left] using
        M.mul_mem hx (hle hy)
    · simpa only [mul_inv_cancel_left] using
        M.mul_mem (M.mul_mem hx hx) (hle hy)

private theorem mem_frattini (x : H) :
    x ∈ frattini H ↔
      ∀ M : Subgroup H, IsCoatom M → x ∈ M := by
  simp [frattini, Order.radical]

theorem frattini_eq_center : frattini H = Subgroup.center H := by
  apply le_antisymm
  · intro x hx
    apply (center_iff x).mpr
    constructor
    · exact (mem_frattini x).mp hx
        (hyperplane true) (hyperplane_isCoatom true)
    · exact (mem_frattini x).mp hx
        (hyperplane false) (hyperplane_isCoatom false)
  · intro x hx
    apply (mem_frattini x).mpr
    intro M hM
    exact center_le_of_z_mem M (z_mem_of_isCoatom M hM) hx

theorem extraspecial : OMA.S_mo_130667.Extraspecial H 3 :=
  ⟨center_card, commutator_eq_center, frattini_eq_center⟩

def twist (x : H) : H :=
  ⟨x.b, -x.a, x.c - x.a * x.b⟩

def untwist (x : H) : H :=
  ⟨-x.b, x.a, x.c - x.a * x.b⟩

def autom : H ≃* H where
  toFun := twist
  invFun := untwist
  left_inv := by
    intro x
    cases x
    dsimp [twist, untwist]
    congr 1 <;> ring
  right_inv := by
    intro x
    cases x
    dsimp [twist, untwist]
    congr 1 <;> ring
  map_mul' := by
    intro x y
    change twist (op x y) = op (twist x) (twist y)
    cases x
    cases y
    dsimp [twist, op]
    congr 1 <;> ring

theorem fixes_center : OMA.S_mo_130667.FixesCenter autom := by
  intro x hx
  rcases x with ⟨a, b, c⟩
  rcases (center_iff (⟨a, b, c⟩ : H)).mp hx with ⟨ha, hb⟩
  change a = 0 at ha
  change b = 0 at hb
  change twist (⟨a, b, c⟩ : H) = ⟨a, b, c⟩
  rw [ha, hb]
  simp [twist]

def root (c : ZMod 3) : ZMod 7 :=
  2 ^ c.val

def matrix (x : H) : Matrix (Fin 4) (Fin 4) (ZMod 7) :=
  if x.a = 0 then
    !![root x.c, 0, 0, 0;
       0, root (x.c + x.b), 0, 0;
       0, 0, root (x.c + x.b + x.b), 0;
       0, 0, 0, root x.a]
  else if x.a = 1 then
    !![0, root x.c, 0, 0;
       0, 0, root (x.c + x.b), 0;
       root (x.c + x.b + x.b), 0, 0, 0;
       0, 0, 0, root x.a]
  else
    !![0, 0, root x.c, 0;
       root (x.c + x.b), 0, 0, 0;
       0, root (x.c + x.b + x.b), 0, 0;
       0, 0, 0, root x.a]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul00 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨0, 0, c⟩ y) = matrix ⟨0, 0, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul01 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨0, 1, c⟩ y) = matrix ⟨0, 1, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul02 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨0, 2, c⟩ y) = matrix ⟨0, 2, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul10 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨1, 0, c⟩ y) = matrix ⟨1, 0, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul11 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨1, 1, c⟩ y) = matrix ⟨1, 1, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul12 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨1, 2, c⟩ y) = matrix ⟨1, 2, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul20 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨2, 0, c⟩ y) = matrix ⟨2, 0, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul21 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨2, 1, c⟩ y) = matrix ⟨2, 1, c⟩ * matrix y := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_mul22 :
    ∀ (c : ZMod 3) (y : H),
      matrix (op ⟨2, 2, c⟩ y) = matrix ⟨2, 2, c⟩ * matrix y := by
  decide +kernel

private theorem matrix_mul (x y : H) :
    matrix (x * y) = matrix x * matrix y := by
  rcases x with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;>
    first
    | exact matrix_mul00 c y
    | exact matrix_mul01 c y
    | exact matrix_mul02 c y
    | exact matrix_mul10 c y
    | exact matrix_mul11 c y
    | exact matrix_mul12 c y
    | exact matrix_mul20 c y
    | exact matrix_mul21 c y
    | exact matrix_mul22 c y

private theorem matrix_one : matrix (1 : H) = 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem matrix_injective : Function.Injective matrix := by
  decide +kernel

def representationUnit (x : H) :
    Matrix.GeneralLinearGroup (Fin 4) (ZMod 7) where
  val := matrix x
  inv := matrix (x⁻¹)
  val_inv := by
    rw [← matrix_mul, mul_inv_cancel, matrix_one]
  inv_val := by
    rw [← matrix_mul, inv_mul_cancel, matrix_one]

def rho : H →* Matrix.GeneralLinearGroup (Fin 4) (ZMod 7) where
  toFun := representationUnit
  map_one' := by
    apply Units.ext
    exact matrix_one
  map_mul' x y := by
    apply Units.ext
    exact matrix_mul x y

theorem rho_injective : Function.Injective rho := by
  intro x y h
  apply matrix_injective
  exact congrArg
    (fun u : Matrix.GeneralLinearGroup (Fin 4) (ZMod 7) =>
      (u : Matrix (Fin 4) (Fin 4) (ZMod 7))) h

private theorem trace_neq :
    Matrix.trace (matrix (autom gx)) ≠ Matrix.trace (matrix gx) := by
  decide +kernel

theorem not_induced : ¬ OMA.S_mo_130667.InducedBySL rho autom := by
  rintro ⟨s, hs⟩
  let u : Matrix.GeneralLinearGroup (Fin 4) (ZMod 7) :=
    Matrix.SpecialLinearGroup.toGL s
  have ht := congrArg
    (fun v : Matrix.GeneralLinearGroup (Fin 4) (ZMod 7) =>
      Matrix.trace (v : Matrix (Fin 4) (Fin 4) (ZMod 7)))
    (hs gx)
  change Matrix.trace (matrix (autom gx)) =
    Matrix.trace
      ((u : Matrix (Fin 4) (Fin 4) (ZMod 7)) * matrix gx *
        (↑(u⁻¹) : Matrix (Fin 4) (Fin 4) (ZMod 7))) at ht
  have hcancel :
      (↑(u⁻¹) : Matrix (Fin 4) (Fin 4) (ZMod 7)) *
        (u : Matrix (Fin 4) (Fin 4) (ZMod 7)) = 1 :=
    u.inv_val
  apply trace_neq
  calc
    Matrix.trace (matrix (autom gx)) =
        Matrix.trace
          ((u : Matrix (Fin 4) (Fin 4) (ZMod 7)) * matrix gx *
            (↑(u⁻¹) : Matrix (Fin 4) (Fin 4) (ZMod 7))) := ht
    _ = Matrix.trace
          ((↑(u⁻¹) : Matrix (Fin 4) (Fin 4) (ZMod 7)) *
            ((u : Matrix (Fin 4) (Fin 4) (ZMod 7)) * matrix gx)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace
          (((↑(u⁻¹) : Matrix (Fin 4) (Fin 4) (ZMod 7)) *
            (u : Matrix (Fin 4) (Fin 4) (ZMod 7))) * matrix gx) := by
      rw [mul_assoc]
    _ = Matrix.trace (matrix gx) := by
      rw [hcancel, one_mul]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130667.main) := by
  intro h
  have hbad :=
    (h OMA.Work.H 3 1
      (by decide +kernel)
      (by exact ⟨1, rfl⟩)
      OMA.Work.cardH OMA.Work.extraspecial
      (ZMod 7) (Fin 4) OMA.Work.rho OMA.Work.rho_injective).1
  exact OMA.Work.not_induced
    (hbad OMA.Work.autom OMA.Work.fixes_center)
