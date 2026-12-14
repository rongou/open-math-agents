import OMAStatements.S_mo_296479
import Mathlib
-- Credit: @pankajarm
namespace X187w3A

open OMA.S_mo_296479

def grpToGroup {A : Type} (Gr : Grp A) : Group A where
  mul := Gr.mul
  one := Gr.one
  inv := Gr.inv
  mul_assoc := Gr.mul_assoc
  one_mul := Gr.one_mul
  mul_one := Gr.mul_one
  inv_mul_cancel := Gr.inv_mul

instance instGroupObj (G : SimplicialGroup) (n : Nat) : Group (G.obj n) := grpToGroup (G.grp n)

section
variable {G : SimplicialGroup}

@[simp] lemma mul_def {n : Nat} (a b : G.obj n) : (G.grp n).mul a b = a * b := rfl
@[simp] lemma one_def {n : Nat} : (G.grp n).one = (1 : G.obj n) := rfl
@[simp] lemma inv_def {n : Nat} (a : G.obj n) : (G.grp n).inv a = a⁻¹ := rfl
@[simp] lemma comm_def {n : Nat} (a b : G.obj n) :
    comm (G.grp n) a b = a * b * a⁻¹ * b⁻¹ := rfl
@[simp] lemma conj_def {n : Nat} (a b : G.obj n) :
    conj (G.grp n) a b = a * b * a⁻¹ := rfl

lemma dM {n i : Nat} (h : i ≤ n + 1) (a b : G.obj (n + 1)) :
    G.d n i (a * b) = G.d n i a * G.d n i b := G.d_mul n i a b h
lemma dI {n i : Nat} (h : i ≤ n + 1) (a : G.obj (n + 1)) :
    G.d n i a⁻¹ = (G.d n i a)⁻¹ := G.d_inv n i a h
lemma dO {n i : Nat} (h : i ≤ n + 1) : G.d n i (1 : G.obj (n + 1)) = 1 := G.d_one n i h
lemma sM {n i : Nat} (h : i ≤ n) (a b : G.obj n) :
    G.s n i (a * b) = G.s n i a * G.s n i b := G.s_mul n i a b h
lemma sI {n i : Nat} (h : i ≤ n) (a : G.obj n) :
    G.s n i a⁻¹ = (G.s n i a)⁻¹ := G.s_inv n i a h
lemma sO {n i : Nat} (h : i ≤ n) : G.s n i (1 : G.obj n) = 1 := G.s_one n i h

/-- The Moore chain condition unfolded. -/
lemma chain_iff (m : Nat) (u : G.obj (m + 1)) :
    IsMooreChain G (m + 1) u ↔ ∀ i, 1 ≤ i → i ≤ m + 1 → G.d m i u = 1 := Iff.rfl

lemma cycle_iff (m : Nat) (u : G.obj (m + 1)) :
    IsMooreCycle G (m + 1) u ↔ ∀ i, i ≤ m + 1 → G.d m i u = 1 := Iff.rfl

lemma chainD {m i : Nat} {u : G.obj (m + 1)} (hu : IsMooreChain G (m + 1) u) (h1 : 1 ≤ i)
    (h2 : i ≤ m + 1) : G.d m i u = 1 := hu i h1 h2

lemma B_one (m : Nat) : IsMooreBoundary G m 1 :=
  ⟨1, fun i _ hi => dO hi, dO (Nat.zero_le _)⟩

lemma B_mul {m : Nat} {x y : G.obj m} (hx : IsMooreBoundary G m x)
    (hy : IsMooreBoundary G m y) : IsMooreBoundary G m (x * y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨u * v, fun i h1 h2 => ?_, dM (Nat.zero_le _) u v⟩
  show _ = (1 : G.obj m)
  rw [dM h2, chainD hu h1 h2, chainD hv h1 h2, one_mul]

lemma B_inv {m : Nat} {x : G.obj m} (hx : IsMooreBoundary G m x) :
    IsMooreBoundary G m x⁻¹ := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨u⁻¹, fun i h1 h2 => ?_, dI (Nat.zero_le _) u⟩
  show _ = (1 : G.obj m)
  rw [dI h2, chainD hu h1 h2, inv_one]

lemma B_conj {m : Nat} (g : G.obj m) {x : G.obj m} (hx : IsMooreBoundary G m x) :
    IsMooreBoundary G m (g * x * g⁻¹) := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨G.s m 0 g * u * (G.s m 0 g)⁻¹, fun i h1 h2 => ?_, ?_⟩
  · show _ = (1 : G.obj m)
    rw [dM h2, dM h2, dI h2, chainD hu h1 h2, mul_one, mul_inv_cancel]
  · rw [dM (Nat.zero_le _), dM (Nat.zero_le _), dI (Nat.zero_le _), G.ds_eq m 0 g (Nat.zero_le _)]

lemma B_of_eq {m : Nat} {x y : G.obj m} (hx : IsMooreBoundary G m x) (h : x = y) :
    IsMooreBoundary G m y := h ▸ hx

lemma homotopic_iff (m : Nat) (x y : G.obj m) :
    Homotopic G m x y ↔ IsMooreBoundary G m (x * y⁻¹) := Iff.rfl

lemma H_refl (m : Nat) (x : G.obj m) : Homotopic G m x x := by
  rw [homotopic_iff, mul_inv_cancel]; exact B_one m

lemma H_symm {m : Nat} {x y : G.obj m} (h : Homotopic G m x y) : Homotopic G m y x := by
  rw [homotopic_iff] at *
  exact B_of_eq (B_inv h) (by group)

lemma H_trans {m : Nat} {x y z : G.obj m} (h1 : Homotopic G m x y) (h2 : Homotopic G m y z) :
    Homotopic G m x z := by
  rw [homotopic_iff] at *
  exact B_of_eq (B_mul h1 h2) (by group)

lemma H_mul {m : Nat} {x₁ x₂ y₁ y₂ : G.obj m} (h1 : Homotopic G m x₁ x₂)
    (h2 : Homotopic G m y₁ y₂) : Homotopic G m (x₁ * y₁) (x₂ * y₂) := by
  rw [homotopic_iff] at *
  exact B_of_eq (B_mul h1 (B_conj x₂ h2)) (by group)

lemma H_of_eq {m : Nat} {x y : G.obj m} (h : x = y) : Homotopic G m x y := h ▸ H_refl m x

/-- The key commutator lemma. -/
lemma commB (m : Nat) (g z : G.obj (m + 1)) (h0 : G.d m 0 g = 1) (h1 : G.d m 1 z = 1)
    (hi : ∀ i, 2 ≤ i → i ≤ m + 1 → G.d m i g = 1 ∨ G.d m i z = 1) :
    IsMooreBoundary G (m + 1) (g * z * g⁻¹ * z⁻¹) := by
  refine ⟨G.s (m + 1) 0 (g * z * g⁻¹ * z⁻¹) *
      (G.s (m + 1) 1 g * G.s (m + 1) 0 z * (G.s (m + 1) 1 g)⁻¹ * (G.s (m + 1) 0 z)⁻¹)⁻¹,
    ?_, ?_⟩
  · intro i hi1 hi2
    show _ = (1 : G.obj (m + 1))
    have hd : i ≤ m + 1 + 1 := hi2
    simp only [dM hd, dI hd]
    rcases Nat.lt_or_ge i 3 with h3 | h3
    · interval_cases i
      · rw [G.ds_succ (m + 1) 0 _ (Nat.zero_le _), G.ds_succ (m + 1) 0 _ (Nat.zero_le _),
          G.ds_eq (m + 1) 1 _ (by omega)]
        group
      · rw [G.ds_gt m 2 0 _ (by omega) (by omega), G.ds_gt m 2 0 _ (by omega) (by omega),
          G.ds_succ (m + 1) 1 _ (by omega)]
        have e1 : G.d m 1 (g * z * g⁻¹ * z⁻¹) = 1 := by
          have h1' : 1 ≤ m + 1 := by omega
          rw [dM h1', dM h1', dM h1', dI h1', dI h1', h1]; group
        simp only [Nat.add_one_sub_one, e1, h1, sO (Nat.zero_le m)]
        group
    · rw [G.ds_gt m i 0 _ (by omega) (by omega), G.ds_gt m i 0 _ (by omega) (by omega),
        G.ds_gt m i 1 _ (by omega) (by omega)]
      have hle : i - 1 ≤ m + 1 := by omega
      have e1 : G.d m (i - 1) (g * z * g⁻¹ * z⁻¹) = 1 := by
        rw [dM hle, dM hle, dM hle, dI hle, dI hle]
        rcases hi (i - 1) (by omega) (by omega) with h | h <;> rw [h] <;> group
      have e2 : G.s m 1 (G.d m (i - 1) g) * G.s m 0 (G.d m (i - 1) z) *
          (G.s m 1 (G.d m (i - 1) g))⁻¹ * (G.s m 0 (G.d m (i - 1) z))⁻¹ = 1 := by
        rcases hi (i - 1) (by omega) (by omega) with h | h
        · rw [h, sO (by omega : 1 ≤ m)]; group
        · rw [h, sO (Nat.zero_le m)]; group
      rw [e1, sO (Nat.zero_le m), e2]; group
  · have hd : 0 ≤ m + 1 + 1 := Nat.zero_le _
    simp only [dM hd, dI hd]
    rw [G.ds_eq (m + 1) 0 _ (Nat.zero_le _), G.ds_eq (m + 1) 0 _ (Nat.zero_le _),
      G.ds_lt m 0 1 _ (by omega) (by omega), Nat.add_one_sub_one, h0, sO (Nat.zero_le m)]
    group

lemma conjH (m : Nat) (g z : G.obj (m + 1)) (h0 : G.d m 0 g = 1)
    (hz : IsMooreCycle G (m + 1) z) : Homotopic G (m + 1) (g * z * g⁻¹) z := by
  rw [homotopic_iff]
  exact commB m g z h0 (hz 1 (by omega)) (fun i _ h => Or.inr (hz i h))

/-! Concrete simplicial identities in low dimensions. -/

lemma e10 (x : G.obj 1) : G.d 1 0 (G.s 1 0 x) = x := G.ds_eq 1 0 x (by omega)
lemma e11 (x : G.obj 1) : G.d 1 1 (G.s 1 0 x) = x := G.ds_succ 1 0 x (by omega)
lemma e12 (x : G.obj 1) : G.d 1 2 (G.s 1 0 x) = G.s 0 0 (G.d 0 1 x) :=
  G.ds_gt 0 2 0 x (by omega) (by omega)
lemma f10 (x : G.obj 1) : G.d 1 0 (G.s 1 1 x) = G.s 0 0 (G.d 0 0 x) :=
  G.ds_lt 0 0 1 x (by omega) (by omega)
lemma f11 (x : G.obj 1) : G.d 1 1 (G.s 1 1 x) = x := G.ds_eq 1 1 x (by omega)
lemma f12 (x : G.obj 1) : G.d 1 2 (G.s 1 1 x) = x := G.ds_succ 1 1 x (by omega)

lemma g00 (u : G.obj 2) : G.d 2 0 (G.s 2 0 u) = u := G.ds_eq 2 0 u (by omega)
lemma g01 (u : G.obj 2) : G.d 2 1 (G.s 2 0 u) = u := G.ds_succ 2 0 u (by omega)
lemma g02 (u : G.obj 2) : G.d 2 2 (G.s 2 0 u) = G.s 1 0 (G.d 1 1 u) :=
  G.ds_gt 1 2 0 u (by omega) (by omega)
lemma g03 (u : G.obj 2) : G.d 2 3 (G.s 2 0 u) = G.s 1 0 (G.d 1 2 u) :=
  G.ds_gt 1 3 0 u (by omega) (by omega)
lemma g10 (u : G.obj 2) : G.d 2 0 (G.s 2 1 u) = G.s 1 0 (G.d 1 0 u) :=
  G.ds_lt 1 0 1 u (by omega) (by omega)
lemma g11 (u : G.obj 2) : G.d 2 1 (G.s 2 1 u) = u := G.ds_eq 2 1 u (by omega)
lemma g12 (u : G.obj 2) : G.d 2 2 (G.s 2 1 u) = u := G.ds_succ 2 1 u (by omega)
lemma g13 (u : G.obj 2) : G.d 2 3 (G.s 2 1 u) = G.s 1 1 (G.d 1 2 u) :=
  G.ds_gt 1 3 1 u (by omega) (by omega)
lemma g20 (u : G.obj 2) : G.d 2 0 (G.s 2 2 u) = G.s 1 1 (G.d 1 0 u) :=
  G.ds_lt 1 0 2 u (by omega) (by omega)
lemma g21 (u : G.obj 2) : G.d 2 1 (G.s 2 2 u) = G.s 1 1 (G.d 1 1 u) :=
  G.ds_lt 1 1 2 u (by omega) (by omega)
lemma g22 (u : G.obj 2) : G.d 2 2 (G.s 2 2 u) = u := G.ds_eq 2 2 u (by omega)
lemma g23 (u : G.obj 2) : G.d 2 3 (G.s 2 2 u) = u := G.ds_succ 2 2 u (by omega)

lemma s00 : G.s 0 0 (1 : G.obj 0) = 1 := sO (Nat.zero_le 0)
lemma s10 : G.s 1 0 (1 : G.obj 1) = 1 := sO (Nat.zero_le 1)
lemma s11 : G.s 1 1 (1 : G.obj 1) = 1 := sO (le_refl 1)

lemma samelson_eq (x y : G.obj 1) : samelson11 G x y =
    (G.s 1 1 x * G.s 1 0 y * (G.s 1 1 x)⁻¹ * (G.s 1 0 y)⁻¹) *
    (G.s 1 0 x * G.s 1 1 y * (G.s 1 0 x)⁻¹ * (G.s 1 1 y)⁻¹)⁻¹ := rfl

lemma samelson_cycle (x y : G.obj 1) (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreCycle G 2 (samelson11 G x y) := by
  have hx0 : G.d 0 0 x = 1 := hx 0 (by omega)
  have hx1 : G.d 0 1 x = 1 := hx 1 (by omega)
  have hy0 : G.d 0 0 y = 1 := hy 0 (by omega)
  have hy1 : G.d 0 1 y = 1 := hy 1 (by omega)
  intro i hi
  show _ = (1 : G.obj 1)
  rw [samelson_eq]
  have hd : i ≤ 1 + 1 := hi
  simp only [dM hd, dI hd]
  interval_cases i
  · simp only [e10, f10, hx0, hy0, s00]; group
  · simp only [e11, f11]; group
  · simp only [e12, f12, hx1, hy1, s00]; group

lemma cyc1D {x : G.obj 1} {i : Nat} (hx : IsMooreCycle G 1 x) (hi : i ≤ 0 + 1) :
    G.d 0 i x = 1 := hx i hi

lemma cyc1 {x : G.obj 1} (hx : IsMooreCycle G 1 x) : G.d 0 0 x = 1 ∧ G.d 0 1 x = 1 :=
  ⟨hx 0 (by omega), hx 1 (by omega)⟩

lemma samelson_symm (x y : G.obj 1) (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    Homotopic G 2 (samelson11 G y x) (samelson11 G x y) := by
  have hc := samelson_cycle x y hx hy
  obtain ⟨hy0, -⟩ := cyc1 hy
  set A := G.s 1 1 y * G.s 1 0 x * (G.s 1 1 y)⁻¹ * (G.s 1 0 x)⁻¹ with hA
  have hA0 : G.d 1 0 A = 1 := by
    rw [hA]; simp only [dM (by omega : 0 ≤ 1 + 1), dI (by omega : 0 ≤ 1 + 1), f10, e10, hy0, s00]
    group
  have h := commB 1 A (samelson11 G x y) hA0 (hc 1 (by omega)) (fun i _ h => Or.inr (hc i h))
  rw [homotopic_iff]
  refine B_of_eq h ?_
  rw [samelson_eq, samelson_eq, hA]
  group


lemma cycle_mul1 {x y : G.obj 1} (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreCycle G 1 (x * y) := by
  intro i hi
  show _ = (1 : G.obj 0)
  rw [dM hi, (cyc1D hx hi), (cyc1D hy hi), one_mul]

lemma bdry_cycle1 {x : G.obj 1} (hx : IsMooreBoundary G 1 x) : IsMooreCycle G 1 x := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hu1 : G.d 1 1 u = 1 := chainD hu (by omega) (by omega)
  have hu2 : G.d 1 2 u = 1 := chainD hu (by omega) (by omega)
  intro i hi
  show _ = (1 : G.obj 0)
  interval_cases i
  · have := G.dd 0 0 1 u (by omega) (by omega)
    simp only [Nat.sub_self] at this
    erw [← this, hu1]; exact dO (by omega)
  · have := G.dd 0 0 2 u (by omega) (by omega)
    erw [← this, hu2]; exact dO (by omega)

lemma part3core (a1 a2 b1 b2 c e : G.obj 2)
    (hP : IsMooreCycle G 2
      ((a1 * a2) * c * (a1 * a2)⁻¹ * c⁻¹ * ((b1 * b2) * e * (b1 * b2)⁻¹ * e⁻¹)⁻¹))
    (hS : IsMooreCycle G 2 (a1 * c * a1⁻¹ * c⁻¹ * (b1 * e * b1⁻¹ * e⁻¹)⁻¹))
    (ha1 : G.d 1 0 a1 = 1) (hX : G.d 1 0 (a2 * c * a2⁻¹ * c⁻¹) = 1)
    (hY0 : G.d 1 0 (b2 * e * b2⁻¹ * e⁻¹)⁻¹ = 1) (hY2 : G.d 1 2 (b2 * e * b2⁻¹ * e⁻¹)⁻¹ = 1)
    (hw1 : G.d 1 1 (a1⁻¹ * b1) = 1) :
    Homotopic G 2
      ((a1 * a2) * c * (a1 * a2)⁻¹ * c⁻¹ * ((b1 * b2) * e * (b1 * b2)⁻¹ * e⁻¹)⁻¹)
      ((a1 * c * a1⁻¹ * c⁻¹ * (b1 * e * b1⁻¹ * e⁻¹)⁻¹) *
        (a2 * c * a2⁻¹ * c⁻¹ * (b2 * e * b2⁻¹ * e⁻¹)⁻¹)) := by
  have ha1' : G.d 1 0 a1⁻¹ = 1 := by
    rw [dI (by omega : 0 ≤ 1 + 1), ha1, inv_one]
  have h1 := conjH 1 a1⁻¹ _ ha1' hP
  have h2 := conjH 1 a1⁻¹ _ ha1' hS
  have h3 := conjH 1 _ _ hX hS
  have h4 := commB 1 _ (a1⁻¹ * b1) hY0 hw1 (fun i h1 h2 => by
    have : i = 2 := by omega
    subst this; exact Or.inl hY2)
  have h5 : Homotopic G 2 ((a2 * c * a2⁻¹ * c⁻¹) * (a1⁻¹ * b1) * (b2 * e * b2⁻¹ * e⁻¹)⁻¹ *
      (a1⁻¹ * b1)⁻¹) ((a2 * c * a2⁻¹ * c⁻¹) * (b2 * e * b2⁻¹ * e⁻¹)⁻¹) := by
    rw [homotopic_iff]
    exact B_of_eq (B_conj (a2 * c * a2⁻¹ * c⁻¹) (B_inv h4)) (by group)
  refine H_trans (H_symm h1) ?_
  refine H_trans (H_of_eq (?_ : _ = (a2 * c * a2⁻¹ * c⁻¹) *
    (a1⁻¹ * (a1 * c * a1⁻¹ * c⁻¹ * (b1 * e * b1⁻¹ * e⁻¹)⁻¹) * a1⁻¹⁻¹) *
    ((a1⁻¹ * b1) * (b2 * e * b2⁻¹ * e⁻¹)⁻¹ * (a1⁻¹ * b1)⁻¹))) ?_
  · group
  refine H_trans (H_mul (H_mul (H_refl _ _) h2) (H_refl _ _)) ?_
  refine H_trans (H_of_eq (?_ : _ = ((a2 * c * a2⁻¹ * c⁻¹) *
    (a1 * c * a1⁻¹ * c⁻¹ * (b1 * e * b1⁻¹ * e⁻¹)⁻¹) * (a2 * c * a2⁻¹ * c⁻¹)⁻¹) *
    ((a2 * c * a2⁻¹ * c⁻¹) * (a1⁻¹ * b1) * (b2 * e * b2⁻¹ * e⁻¹)⁻¹ * (a1⁻¹ * b1)⁻¹))) ?_
  · group
  refine H_trans (H_mul h3 h5) (H_of_eq ?_)
  group

lemma part3a (x₁ x₂ y : G.obj 1) (h1 : IsMooreCycle G 1 x₁) (h2 : IsMooreCycle G 1 x₂)
    (hy : IsMooreCycle G 1 y) :
    Homotopic G 2 (samelson11 G (x₁ * x₂) y) (samelson11 G x₁ y * samelson11 G x₂ y) := by
  have hP := samelson_cycle (x₁ * x₂) y (cycle_mul1 h1 h2) hy
  have hS := samelson_cycle x₁ y h1 hy
  obtain ⟨h10, h11⟩ := cyc1 h1
  obtain ⟨h20, h21⟩ := cyc1 h2
  obtain ⟨hy0, hy1⟩ := cyc1 hy
  rw [samelson_eq, sM (le_refl 1), sM (Nat.zero_le 1)] at hP ⊢
  rw [samelson_eq] at hS ⊢
  rw [samelson_eq]
  have h0 : (0 : Nat) ≤ 1 + 1 := by omega
  have h2' : (2 : Nat) ≤ 1 + 1 := by omega
  have h1' : (1 : Nat) ≤ 1 + 1 := by omega
  apply part3core _ _ _ _ _ _ hP hS
  · rw [f10, h10, s00]
  · simp only [dM h0, dI h0, f10, e10, h20, hy0, s00]; group
  · simp only [dM h0, dI h0, f10, e10, h20, hy0, s00]; group
  · simp only [dM h2', dI h2', f12, e12, h21, hy1, s00]; group
  · simp only [dM h1', dI h1', f11, e11]; group

lemma part3b (x y₁ y₂ : G.obj 1) (hx : IsMooreCycle G 1 x) (h1 : IsMooreCycle G 1 y₁)
    (h2 : IsMooreCycle G 1 y₂) :
    Homotopic G 2 (samelson11 G x (y₁ * y₂)) (samelson11 G x y₁ * samelson11 G x y₂) :=
  H_trans (H_symm (samelson_symm x (y₁ * y₂) hx (cycle_mul1 h1 h2)))
    (H_trans (part3a y₁ y₂ x h1 h2 hx)
      (H_mul (samelson_symm x y₁ hx h1) (samelson_symm x y₂ hx h2)))

lemma part4a (x y : G.obj 1) (hx : IsMooreBoundary G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreBoundary G 2 (samelson11 G x y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hu1 : G.d 1 1 u = 1 := chainD hu (by omega) (by omega)
  have hu2 : G.d 1 2 u = 1 := chainD hu (by omega) (by omega)
  obtain ⟨hy0, hy1⟩ := cyc1 hy
  refine ⟨(G.s 2 2 u * G.s 2 0 (G.s 1 0 y) * (G.s 2 2 u)⁻¹ * (G.s 2 0 (G.s 1 0 y))⁻¹) *
      (G.s 2 1 u * G.s 2 2 (G.s 1 0 y) * (G.s 2 1 u)⁻¹ * (G.s 2 2 (G.s 1 0 y))⁻¹)⁻¹ *
      (G.s 2 0 u * G.s 2 1 (G.s 1 1 y) * (G.s 2 0 u)⁻¹ * (G.s 2 1 (G.s 1 1 y))⁻¹), ?_, ?_⟩
  · intro i hi1 hi2
    show _ = (1 : G.obj 2)
    have hd : i ≤ 2 + 1 := hi2
    simp only [dM hd, dI hd]
    interval_cases i
    · simp only [g21, g01, g11, g01, g11, e11, hu1, s11]; group
    · simp only [g22, g02, g12, g22, g02, e11, hu1, s10]; group
    · simp only [g23, g03, g13, g23, g03, g13, e12, f12, hu2, hy1, s00, s10, s11]; group
  · have hd : 0 ≤ 2 + 1 := by omega
    simp only [dM hd, dI hd, g20, g00, g10, e10, f10, hy0, s00, s10, samelson_eq]
    group

lemma L4 (x₁ x₂ y : G.obj 1) (h1 : IsMooreCycle G 1 x₁) (h2 : IsMooreCycle G 1 x₂)
    (hy : IsMooreCycle G 1 y) (h : Homotopic G 1 x₁ x₂) :
    Homotopic G 2 (samelson11 G x₁ y) (samelson11 G x₂ y) := by
  rw [homotopic_iff] at h
  have hb := bdry_cycle1 h
  have e : x₁ = x₁ * x₂⁻¹ * x₂ := by group
  rw [e]
  refine H_trans (part3a _ _ y hb h2 hy) ?_
  have h4 : Homotopic G 2 (samelson11 G (x₁ * x₂⁻¹) y) 1 := by
    rw [homotopic_iff, inv_one, mul_one]; exact part4a _ y h hy
  exact H_trans (H_mul h4 (H_refl _ _)) (H_of_eq (one_mul _))

lemma part4b (x₁ x₂ y₁ y₂ : G.obj 1) (hx1 : IsMooreCycle G 1 x₁) (hx2 : IsMooreCycle G 1 x₂)
    (hy1 : IsMooreCycle G 1 y₁) (hy2 : IsMooreCycle G 1 y₂) (hx : Homotopic G 1 x₁ x₂)
    (hy : Homotopic G 1 y₁ y₂) :
    Homotopic G 2 (samelson11 G x₁ y₁) (samelson11 G x₂ y₂) :=
  H_trans (L4 x₁ x₂ y₁ hx1 hx2 hy1 hx)
    (H_trans (samelson_symm y₁ x₂ hy1 hx2)
      (H_trans (L4 y₁ y₂ x₂ hy1 hy2 hx2 hy) (samelson_symm x₂ y₂ hx2 hy2)))

end

end X187w3A

open X187w3A OMA.S_mo_296479 in
theorem OMA.solution : type_of% @OMA.S_mo_296479.main := by
  intro G
  refine ⟨⟨fun m g z h0 hz => ⟨?_, ?_⟩, fun m x y hx hy => ?_, fun m x => H_refl m x,
    fun m x y h => H_symm h, fun m x y z h1 h2 => H_trans h1 h2,
    fun m x₁ x₂ y₁ y₂ _ _ _ _ h1 h2 => H_mul h1 h2⟩,
    ⟨samelson_cycle, samelson_symm⟩, ⟨part3a, part3b⟩, ⟨part4a, part4b⟩⟩
  · exact commB m g z h0 (hz 1 (by omega)) (fun i _ h => Or.inr (hz i h))
  · exact conjH m g z h0 hz
  · show Homotopic G (m + 1) (x * y) (y * x)
    rw [homotopic_iff]
    exact B_of_eq (commB m x y (hx 0 (by omega)) (hy 1 (by omega))
      (fun i _ h => Or.inr (hy i h))) (by group)
