import OMAStatements.S_mo_387329
/- References:
Mikhail Borovoi, Neutral cohomology classes and restriction maps for H^2 in group cohomology, 2021, https://mathoverflow.net/questions/387329
-/

-- Problem: mo-387329 (statement written in this run, statements/mo-387329.lean)
-- Credit: @julianibarz

namespace OMA.MO387329

abbrev F := ZMod 2
abbrev V := F × F

theorem add_self_F (a : F) : a + a = 0 := by
  calc
    a + a = (2 : F) * a := by ring
    _ = 0 := by rw [show (2 : F) = 0 by decide, zero_mul]

theorem double_V (v : V) : v + v = 0 :=
  Prod.ext (add_self_F v.1) (add_self_F v.2)

-- This bilinear term defines the quaternion multiplication and is invariant under rotation.
def pairing (v w : V) : F :=
  v.1 * w.1 + v.2 * w.2 + v.1 * w.2

@[simp] theorem pairing_zero_left (v : V) : pairing 0 v = 0 := by simp [pairing]
@[simp] theorem pairing_zero_right (v : V) : pairing v 0 = 0 := by simp [pairing]

theorem pairing_add_left (v w u : V) : pairing (v + w) u = pairing v u + pairing w u := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]
  ring

theorem pairing_add_right (v w u : V) : pairing v (w + u) = pairing v w + pairing v u := by
  simp only [pairing, Prod.fst_add, Prod.snd_add]
  ring

def rotate (k : ZMod 3) (v : V) : V :=
  if k = 0 then v else if k = 1 then (v.2, v.1 + v.2) else (v.1 + v.2, v.1)

@[simp] theorem rotate_zero (v : V) : rotate 0 v = v := by simp [rotate]

@[simp] theorem rotate_origin (k : ZMod 3) : rotate k 0 = 0 := by
  unfold rotate
  split_ifs <;> simp

theorem rotate_vector_add (k : ZMod 3) (v w : V) :
    rotate k (v + w) = rotate k v + rotate k w := by
  unfold rotate
  split_ifs <;> simp [add_left_comm, add_comm]

theorem rotate_index_add (k l : ZMod 3) (v : V) :
    rotate (k + l) v = rotate k (rotate l v) := by
  have bound : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h12 : (1 : ZMod 3) + 2 = 0 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h'21 : (2 : ZMod 3) ≠ 1 := by decide
  have cancel₁ (a b : F) : a + (b + a) = b := by
    rw [add_comm b a, ← add_assoc, add_self_F, zero_add]
  have cancel₂ (a b : F) : (a + b) + a = b := by
    rw [add_assoc, cancel₁]
  rcases bound k with rfl | rfl | rfl <;> rcases bound l with rfl | rfl | rfl <;>
    simp [rotate, h11, h12, h21, h22, h20, h'21, cancel₁, cancel₂]

theorem pairing_rotate (k : ZMod 3) (v w : V) :
    pairing (rotate k v) (rotate k w) = pairing v w := by
  unfold rotate
  split_ifs <;> simp only [pairing] <;>
    ring_nf <;> simp [show (2 : F) = 0 by decide, show (3 : F) = 1 by decide]

structure Quaternion where
  v : V
  t : F

instance : One Quaternion := ⟨⟨0, 0⟩⟩
instance : Mul Quaternion :=
  ⟨fun a b => ⟨a.v + b.v, a.t + b.t + pairing a.v b.v⟩⟩
instance : Inv Quaternion :=
  ⟨fun a => ⟨-a.v, -a.t - pairing (-a.v) a.v⟩⟩

theorem quaternion_ext {a b : Quaternion} (hv : a.v = b.v) (ht : a.t = b.t) : a = b := by
  cases a
  cases b
  simp_all

@[simp] theorem quaternion_one_v : (1 : Quaternion).v = 0 := rfl
@[simp] theorem quaternion_one_t : (1 : Quaternion).t = 0 := rfl
@[simp] theorem quaternion_mul_v (a b : Quaternion) : (a * b).v = a.v + b.v := rfl
@[simp] theorem quaternion_mul_t (a b : Quaternion) :
    (a * b).t = a.t + b.t + pairing a.v b.v := rfl
@[simp] theorem quaternion_inv_v (a : Quaternion) : a⁻¹.v = -a.v := rfl
@[simp] theorem quaternion_inv_t (a : Quaternion) :
    a⁻¹.t = -a.t - pairing (-a.v) a.v := rfl

instance : Group Quaternion := Group.ofLeftAxioms
  (fun a b c => quaternion_ext (by simp [add_assoc]) (by
    simp only [quaternion_mul_t, quaternion_mul_v, pairing_add_left, pairing_add_right]
    abel))
  (fun a => quaternion_ext (by simp) (by simp))
  (fun a => quaternion_ext (by simp) (by
    simp only [quaternion_mul_t, quaternion_inv_t, quaternion_inv_v, quaternion_one_t]
    abel))

def quaternionEquiv : Quaternion ≃ V × F where
  toFun a := (a.v, a.t)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Quaternion := Finite.of_injective _ quaternionEquiv.injective

theorem quaternion_center_iff (a : Quaternion) : a ∈ Subgroup.center Quaternion ↔ a.v = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hx := congrArg Quaternion.t (h ⟨(1, 0), 0⟩)
    have hy := congrArg Quaternion.t (h ⟨(0, 1), 0⟩)
    simp [pairing, add_comm, add_left_comm] at hx hy
    apply Prod.ext
    · change a.v.1 = 0
      exact add_left_cancel (a := a.v.2) (by simpa [add_assoc, add_comm, add_left_comm] using hy)
    · change a.v.2 = 0
      exact add_left_cancel (a := a.v.1) (by simpa [add_assoc, add_comm, add_left_comm] using hx)
  · intro h g
    exact quaternion_ext (by simp [h]) (by simp [h, add_comm])

theorem quaternion_sq (a : Quaternion) (h : a.v = 0) : a * a = 1 :=
  quaternion_ext (by simp [h]) (by simp [h, add_self_F])

structure Tetrahedral where
  v : V
  k : ZMod 3

instance : One Tetrahedral := ⟨⟨0, 0⟩⟩
instance : Mul Tetrahedral :=
  ⟨fun a b => ⟨a.v + rotate a.k b.v, a.k + b.k⟩⟩
instance : Inv Tetrahedral :=
  ⟨fun a => ⟨-rotate (-a.k) a.v, -a.k⟩⟩

theorem tetrahedral_ext {a b : Tetrahedral} (hv : a.v = b.v) (hk : a.k = b.k) : a = b := by
  cases a
  cases b
  simp_all

@[simp] theorem tetrahedral_one_v : (1 : Tetrahedral).v = 0 := rfl
@[simp] theorem tetrahedral_one_k : (1 : Tetrahedral).k = 0 := rfl
@[simp] theorem tetrahedral_mul_v (a b : Tetrahedral) :
    (a * b).v = a.v + rotate a.k b.v := rfl
@[simp] theorem tetrahedral_mul_k (a b : Tetrahedral) : (a * b).k = a.k + b.k := rfl
@[simp] theorem tetrahedral_inv_v (a : Tetrahedral) : a⁻¹.v = -rotate (-a.k) a.v := rfl
@[simp] theorem tetrahedral_inv_k (a : Tetrahedral) : a⁻¹.k = -a.k := rfl

instance : Group Tetrahedral := Group.ofLeftAxioms
  (fun a b c => tetrahedral_ext (by simp [rotate_index_add, rotate_vector_add, add_assoc])
    (by simp [add_assoc]))
  (fun a => tetrahedral_ext (by simp) (by simp))
  (fun a => tetrahedral_ext (by simp) (by simp))

def tetrahedralEquiv : Tetrahedral ≃ V × ZMod 3 where
  toFun a := (a.v, a.k)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Tetrahedral := Finite.of_injective _ tetrahedralEquiv.injective

end OMA.MO387329

namespace OMA.MO387329

open OMA.S_mo_387329

instance : TopologicalSpace Quaternion := ⊥
instance : DiscreteTopology Quaternion := ⟨rfl⟩
instance : TopologicalSpace Tetrahedral := ⊥
instance : DiscreteTopology Tetrahedral := ⟨rfl⟩

instance : IsTopologicalGroup Quaternion where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

instance : IsTopologicalGroup Tetrahedral where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

instance : MulDistribMulAction Tetrahedral Quaternion where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

instance : ContinuousSMul Tetrahedral Quaternion where
  continuous_smul := continuous_snd

@[simp] theorem trivial_smul (g : Tetrahedral) (a : Quaternion) : g • a = a := rfl

def klein : Subgroup Tetrahedral where
  carrier := {g | g.k = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.k = 0 at ha
    change b.k = 0 at hb
    change a.k + b.k = 0
    simp [ha, hb]
  inv_mem' {a} ha := by
    change a.k = 0 at ha
    change -a.k = 0
    simp [ha]

def cyclic : Subgroup Tetrahedral where
  carrier := {g | g.v = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.v = 0 at ha
    change b.v = 0 at hb
    change a.v + rotate a.k b.v = 0
    simp [ha, hb]
  inv_mem' {a} ha := by
    change a.v = 0 at ha
    change -rotate (-a.k) a.v = 0
    simp [ha]

theorem klein_index : klein.index = 3 := by
  let e : klein ≃ V :=
    { toFun := fun g => g.1.v
      invFun := fun v => ⟨⟨v, 0⟩, rfl⟩
      left_inv := fun g => Subtype.ext (tetrahedral_ext rfl g.2.symm)
      right_inv := fun _ => rfl }
  have h := klein.index_mul_card
  rw [Nat.card_congr e, Nat.card_congr tetrahedralEquiv] at h
  simp only [V, F, Nat.card_prod, Nat.card_zmod] at h
  omega

theorem cyclic_index : cyclic.index = 4 := by
  let e : cyclic ≃ ZMod 3 :=
    { toFun := fun g => g.1.k
      invFun := fun k => ⟨⟨0, k⟩, rfl⟩
      left_inv := fun g => Subtype.ext (tetrahedral_ext g.2.symm rfl)
      right_inv := fun _ => rfl }
  have h := cyclic.index_mul_card
  rw [Nat.card_congr e, Nat.card_congr tetrahedralEquiv] at h
  simp only [V, F, Nat.card_prod, Nat.card_zmod] at h
  omega

def central (t : F) : Subgroup.center Quaternion :=
  ⟨⟨0, t⟩, (quaternion_center_iff _).2 rfl⟩

-- Use the section with zero central coordinate in the binary tetrahedral extension.
def cocycle : Cocycle2 Tetrahedral Quaternion :=
  ⟨⟨fun p => central (pairing p.1.v (rotate p.1.k p.2.v)), continuous_of_discreteTopology⟩,
    fun g h i => quaternion_ext rfl (by
      change pairing h.v (rotate h.k i.v) +
          pairing g.v (rotate g.k (h.v + rotate h.k i.v)) + pairing 0 0 =
        pairing (g.v + rotate g.k h.v) (rotate (g.k + h.k) i.v) +
          pairing g.v (rotate g.k h.v) + pairing 0 0
      rw [rotate_vector_add, rotate_index_add, pairing_add_right, pairing_add_left, pairing_rotate]
      abel)⟩

def cls : H2Cont Tetrahedral Quaternion := Quotient.mk _ cocycle

theorem neutral_from_cochain (H : Subgroup Tetrahedral) (s : H → Quaternion)
    (hs : ∀ g h : H, (cocycle.1 (g.1, h.1) : Quaternion) = s g * s h * (s (g * h))⁻¹) :
    IsNeutral H Quaternion (res Tetrahedral Quaternion H cls) := by
  refine ⟨_, ⟨fun g => QuotientGroup.mk (s g), continuous_of_discreteTopology⟩,
    ⟨s, continuous_of_discreteTopology⟩, rfl, fun _ => rfl, ?_⟩
  exact hs

theorem klein_neutral : IsNeutral klein Quaternion (res Tetrahedral Quaternion klein cls) := by
  apply neutral_from_cochain klein (fun g => ⟨g.1.v, 0⟩)
  intro g h
  have hg : g.1.k = 0 := g.2
  have hp : (g * h : klein).1.v = g.1.v + h.1.v := by simp [hg]
  have he : (⟨(g * h : klein).1.v, 0⟩ : Quaternion) =
      ⟨g.1.v + h.1.v, 0⟩ := congrArg (fun v => Quaternion.mk v 0) hp
  rw [he, eq_mul_inv_iff_mul_eq]
  apply quaternion_ext
  · change 0 + (g.1.v + h.1.v) = g.1.v + h.1.v
    simp
  · change pairing g.1.v (rotate g.1.k h.1.v) + 0 + pairing 0 _ =
        0 + 0 + pairing g.1.v h.1.v
    simp [hg]

theorem cyclic_neutral : IsNeutral cyclic Quaternion (res Tetrahedral Quaternion cyclic cls) := by
  apply neutral_from_cochain cyclic (fun _ => 1)
  intro g h
  have hg : g.1.v = 0 := g.2
  change (central (pairing g.1.v (rotate g.1.k h.1.v)) : Quaternion) = 1 * 1 * 1⁻¹
  simp [hg]
  rfl

def x : Tetrahedral := ⟨(1, 0), 0⟩
def y : Tetrahedral := ⟨(0, 1), 0⟩
def r : Tetrahedral := ⟨0, 1⟩

theorem x_sq : x * x = 1 := tetrahedral_ext
  (by change ((1, 0) : V) + (1, 0) = 0; exact double_V _) (by decide)

theorem ry_eq : r * y = (x * y) * r := by
  apply tetrahedral_ext <;> decide

theorem cochain_v_add (s : Tetrahedral → Quaternion)
    (hs : ∀ g h, s g * s h * (s (g * h))⁻¹ ∈ Subgroup.center Quaternion)
    (g h : Tetrahedral) : (s (g * h)).v = (s g).v + (s h).v := by
  have hz := (quaternion_center_iff _).mp (hs g h)
  simp only [quaternion_mul_v, quaternion_inv_v, ← sub_eq_add_neg, sub_eq_zero] at hz
  exact hz.symm

-- The relation r * y = (x * y) * r makes every additive projection vanish on x.
theorem cochain_x (s : Tetrahedral → Quaternion)
    (hs : ∀ g h, (s (g * h)).v = (s g).v + (s h).v) : (s x).v = 0 := by
  have he := hs r y
  rw [ry_eq, hs (x * y) r, hs x y] at he
  have hz : (s x).v + ((s y).v + (s r).v) = 0 + ((s y).v + (s r).v) := by
    simpa [add_assoc, add_comm, add_left_comm] using he
  exact add_right_cancel hz

theorem global_nonneutral : ¬ IsNeutral Tetrahedral Quaternion cls := by
  rintro ⟨c, _, s, hc, _, hs⟩
  obtain ⟨b, hb⟩ : CoboundaryRel Tetrahedral Quaternion c cocycle := Quotient.exact hc
  have hproj := cochain_v_add s (fun g h => by
    rw [← show (c.1 (g, h) : Quaternion) = s g * s h * (s (g * h))⁻¹ from hs g h]
    exact (c.1 (g, h)).2)
  have hss := quaternion_sq (s x) (cochain_x s hproj)
  have hbb := quaternion_sq (b x) ((quaternion_center_iff _).mp (b x).2)
  have base : (cocycle.1 (1, 1) : Quaternion) = 1 := rfl
  -- The equations at the identity fix the central correction used at (x, x).
  have h1 := hb 1 1
  have hs1 := hs 1 1
  simp only [trivial_smul, mul_one, base, inv_one, mul_inv_cancel_right] at h1 hs1
  have hsame : s 1 = (b 1 : Quaternion) := hs1.symm.trans h1
  have h2 := hb x x
  have hs2 := hs x x
  simp only [trivial_smul, x_sq, hss, hbb, one_mul] at h2 hs2
  rw [hs2, hsame] at h2
  have hbad : (cocycle.1 (x, x) : Quaternion) ≠ 1 := by
    intro he
    have he' := congrArg Quaternion.t he
    change (1 : F) = 0 at he'
    exact one_ne_zero he'
  exact hbad (inv_eq_one.mp (mul_left_cancel (h2.trans (mul_one _).symm)))

end OMA.MO387329

open OMA.MO387329 in
theorem OMA.solution : type_of% @OMA.S_mo_387329.main := by
  refine ⟨Tetrahedral, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Quaternion, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, klein, cyclic, cls,
    isOpen_discrete _, isOpen_discrete _, ?_, ?_, ?_, klein_neutral, cyclic_neutral,
    global_nonneutral⟩
  all_goals norm_num [klein_index, cyclic_index, Nat.gcd]
