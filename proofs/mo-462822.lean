import OMAStatements.S_mo_462822
import Mathlib

namespace Counter462822
structure H where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

lemma eqH (x y : H) (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  simp_all

instance : Group H where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    apply eqH
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c + x.a * y.b) + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b); ring
  one_mul x := by
    apply eqH
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c + 0 * x.b = x.c; ring
  mul_one x := by
    apply eqH
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 + x.a * 0 = x.c; ring
  inv_mul_cancel x := by
    apply eqH
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change (-x.c + x.a * x.b) + x.c + (-x.a) * x.b = 0; ring

def t (k : ℤ) : H := ⟨0, 0, k⟩
def X (k : ℤ) : H := ⟨k, 0, 0⟩
def Y : H := ⟨0, 1, 0⟩

@[simp] lemma ma (x y : H) : (x*y).a = x.a+y.a := rfl
@[simp] lemma mb (x y : H) : (x*y).b = x.b+y.b := rfl
@[simp] lemma mc (x y : H) : (x*y).c = x.c+y.c+x.a*y.b := rfl
@[simp] lemma ia (x : H) : x⁻¹.a = -x.a := rfl
@[simp] lemma ib (x : H) : x⁻¹.b = -x.b := rfl
@[simp] lemma ic (x : H) : x⁻¹.c = -x.c+x.a*x.b := rfl

lemma central (k : ℤ) : t k ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro x
  apply eqH <;> simp [t, add_comm]

lemma comm_central (x y : H) : x*y*x⁻¹*y⁻¹ ∈ Subgroup.center H := by
  have he : x*y*x⁻¹*y⁻¹ = t (x.a * y.b - y.a * x.b) := by
    apply eqH <;> simp [t] <;> ring
  rw [he]
  exact central _

lemma nilH : Group.IsNilpotent H := by
  rw [Group.isNilpotent_iff]
  refine ⟨2, ?_⟩
  apply le_antisymm
  · exact le_top
  · intro x hx
    rw [show 2 = 1 + 1 by norm_num, Subgroup.mem_upperCentralSeries_succ_iff,
      Subgroup.upperCentralSeries_one]
    intro y
    exact comm_central x y

def A : H ≃* H where
  toFun x := ⟨-x.a, -x.b, x.c⟩
  invFun x := ⟨-x.a, -x.b, x.c⟩
  left_inv x := by apply eqH <;> simp
  right_inv x := by apply eqH <;> simp
  map_mul' x y := by apply eqH <;> simp <;> ring

lemma of_t (k : ℤ) : Abelianization.of (t k) = 1 := by
  have e : t k = X k * Y * (X k)⁻¹ * Y⁻¹ := by
    apply eqH <;> simp [t, X, Y] <;> ring
  rw [e]
  simp only [map_mul, map_inv]
  rw [mul_right_comm (Abelianization.of (X k)) (Abelianization.of Y), mul_inv_cancel]
  simp

lemma hyp (x : H) : ∃ n : ℕ, 0 < n ∧ ∃ y : H,
    Abelianization.of (x ^ n) = Abelianization.of (A y * y⁻¹) := by
  refine ⟨2, by decide, x⁻¹, ?_⟩
  have e : x ^ 2 = (A x⁻¹ * (x⁻¹)⁻¹) * t (2 * x.c - x.a * x.b) := by
    rw [pow_two]
    apply eqH <;> simp [A, t] <;> ring
  rw [e, map_mul, of_t, mul_one]

lemma fixC (w : H) (hw : w ∈ Subgroup.center H) : A w = w := by
  have h := congrArg H.c (Subgroup.mem_center_iff.mp hw Y)
  have g := congrArg H.c (Subgroup.mem_center_iff.mp hw (X 1))
  simp [Y] at h
  simp [X] at g
  apply eqH
  · change -w.a = w.a
    omega
  · change -w.b = w.b
    omega
  · rfl

lemma pow_t (n : ℕ) : (t 1)^n = t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, ih]
      apply eqH <;> simp [t]

end Counter462822

open Counter462822 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462822.main) := by
  intro h
  obtain ⟨n, hn, w, hw, e⟩ := h H nilH A hyp (t 1) (central 1)
  rw [fixC w hw, mul_inv_cancel, pow_t] at e
  have hc := congrArg H.c e
  change (n : ℤ) = 0 at hc
  omega
