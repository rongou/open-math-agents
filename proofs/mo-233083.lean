import OMAStatements.S_mo_233083
import Mathlib

-- Problem: mo-233083
-- Upstream: https://mathoverflow.net/questions/233083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_233083

theorem OMA.mo233083_P0 (N : Fin 5 → Fin 5 → ℚ) :
    pfaff5 N 0 = N 1 2 * N 3 4 - N 1 3 * N 2 4 + N 1 4 * N 2 3 := rfl
theorem OMA.mo233083_P1 (N : Fin 5 → Fin 5 → ℚ) :
    pfaff5 N 1 = -(N 0 2 * N 3 4 - N 0 3 * N 2 4 + N 0 4 * N 2 3) := rfl
theorem OMA.mo233083_P2 (N : Fin 5 → Fin 5 → ℚ) :
    pfaff5 N 2 = N 0 1 * N 3 4 - N 0 3 * N 1 4 + N 0 4 * N 1 3 := rfl
theorem OMA.mo233083_P3 (N : Fin 5 → Fin 5 → ℚ) :
    pfaff5 N 3 = -(N 0 1 * N 2 4 - N 0 2 * N 1 4 + N 0 4 * N 1 2) := rfl
theorem OMA.mo233083_P4 (N : Fin 5 → Fin 5 → ℚ) :
    pfaff5 N 4 = N 0 1 * N 2 3 - N 0 2 * N 1 3 + N 0 3 * N 1 2 := rfl

theorem OMA.mo233083_F (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i; decide

theorem OMA.mo233083_K (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x = fun i j =>
    ![![0, x 3, lam * x 1, -(lam * x 4), -x 2],
      ![-x 3, 0, x 4, lam * x 2, -(lam * x 0)],
      ![-(lam * x 1), -x 4, 0, x 0, lam * x 3],
      ![lam * x 4, -(lam * x 2), -x 0, 0, x 1],
      ![x 2, lam * x 0, -(lam * x 3), -x 1, 0]] i j := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.mo233083_J (μ u v : ℚ) : jacobiPencilMat μ u v = fun i j =>
    ![![u, 0, μ * v, 0], ![0, v, 0, μ * u], ![μ * v, 0, u, 0], ![0, μ * u, 0, v]] i j := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.mo233083_S4 (x : Fin 4 → ℚ) : shift4 x = ![x 1, x 2, x 3, x 0] := by
  funext i; fin_cases i <;> rfl

theorem OMA.mo233083_M4 (x : Fin 4 → ℚ) : modSign4 x = ![x 0, -x 1, x 2, -x 3] := by
  funext i; fin_cases i <;> rfl

theorem OMA.mo233083_S5 (x : Fin 5 → ℚ) : shift5 x = ![x 1, x 2, x 3, x 4, x 0] := by
  funext i; fin_cases i <;> rfl

theorem OMA.mo233083_kf (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5) : pfaff5 (kleinMat lam x) i =
         x (i + 1) * x (i + 4) - lam ^ 2 * x (i + 2) * x (i + 3) - lam * x i * x i := by
  rcases OMA.mo233083_F i with rfl | rfl | rfl | rfl | rfl <;>
    simp [OMA.mo233083_P0, OMA.mo233083_P1,
    OMA.mo233083_P2, OMA.mo233083_P3, OMA.mo233083_P4, OMA.mo233083_K] <;> ring

theorem OMA.mo233083_sh0 (b : Fin 5) (hab : (0 : Fin 5) ≠ b) (t : ℚ) :
    IsPfaffEquiv5 (shear5 0 b t) 1 := by
  intro M hM j
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  rcases OMA.mo233083_F b with rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hab) <;>
  rcases OMA.mo233083_F j with rfl | rfl | rfl | rfl | rfl <;>
    simp [sum5, conj5, shear5, OMA.mo233083_P0, OMA.mo233083_P1, OMA.mo233083_P2,
      OMA.mo233083_P3, OMA.mo233083_P4, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4] <;> ring

theorem OMA.mo233083_sh1 (b : Fin 5) (hab : (1 : Fin 5) ≠ b) (t : ℚ) :
    IsPfaffEquiv5 (shear5 1 b t) 1 := by
  intro M hM j
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  rcases OMA.mo233083_F b with rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hab) <;>
  rcases OMA.mo233083_F j with rfl | rfl | rfl | rfl | rfl <;>
    simp [sum5, conj5, shear5, OMA.mo233083_P0, OMA.mo233083_P1, OMA.mo233083_P2,
      OMA.mo233083_P3, OMA.mo233083_P4, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4] <;> ring

theorem OMA.mo233083_sh2 (b : Fin 5) (hab : (2 : Fin 5) ≠ b) (t : ℚ) :
    IsPfaffEquiv5 (shear5 2 b t) 1 := by
  intro M hM j
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  rcases OMA.mo233083_F b with rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hab) <;>
  rcases OMA.mo233083_F j with rfl | rfl | rfl | rfl | rfl <;>
    simp [sum5, conj5, shear5, OMA.mo233083_P0, OMA.mo233083_P1, OMA.mo233083_P2,
      OMA.mo233083_P3, OMA.mo233083_P4, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4] <;> ring

theorem OMA.mo233083_sh3 (b : Fin 5) (hab : (3 : Fin 5) ≠ b) (t : ℚ) :
    IsPfaffEquiv5 (shear5 3 b t) 1 := by
  intro M hM j
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  rcases OMA.mo233083_F b with rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hab) <;>
  rcases OMA.mo233083_F j with rfl | rfl | rfl | rfl | rfl <;>
    simp [sum5, conj5, shear5, OMA.mo233083_P0, OMA.mo233083_P1, OMA.mo233083_P2,
      OMA.mo233083_P3, OMA.mo233083_P4, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4] <;> ring

theorem OMA.mo233083_sh4 (b : Fin 5) (hab : (4 : Fin 5) ≠ b) (t : ℚ) :
    IsPfaffEquiv5 (shear5 4 b t) 1 := by
  intro M hM j
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  rcases OMA.mo233083_F b with rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hab) <;>
  rcases OMA.mo233083_F j with rfl | rfl | rfl | rfl | rfl <;>
    simp [sum5, conj5, shear5, OMA.mo233083_P0, OMA.mo233083_P1, OMA.mo233083_P2,
      OMA.mo233083_P3, OMA.mo233083_P4, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4] <;> ring

theorem OMA.mo233083_diag (d : Fin 5 → ℚ) :
    IsPfaffEquiv5 (diag5 d) (d 0 * d 1 * d 2 * d 3 * d 4) := by
  intro M hM j
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  rcases OMA.mo233083_F j with rfl | rfl | rfl | rfl | rfl <;>
    simp [sum5, conj5, diag5, OMA.mo233083_P0, OMA.mo233083_P1, OMA.mo233083_P2,
      OMA.mo233083_P3, OMA.mo233083_P4, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4] <;> ring

theorem OMA.mo233083_syz (M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) (i : Fin 5) :
    sum5 (fun j => M i j * pfaff5 M j) = 0 := by
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  rcases OMA.mo233083_F i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [sum5, OMA.mo233083_P0, OMA.mo233083_P1, OMA.mo233083_P2,
      OMA.mo233083_P3, OMA.mo233083_P4, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4] <;> ring

theorem OMA.mo233083_cs (g M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) : IsSkew5 (conj5 g M) := by
  obtain ⟨hd, ha⟩ := hM
  have e10 := ha 1 0; have e20 := ha 2 0; have e30 := ha 3 0; have e40 := ha 4 0
  have e21 := ha 2 1; have e31 := ha 3 1; have e41 := ha 4 1
  have e32 := ha 3 2; have e42 := ha 4 2; have e43 := ha 4 3
  have z0 := hd 0; have z1 := hd 1; have z2 := hd 2; have z3 := hd 3; have z4 := hd 4
  constructor
  · intro i
    simp only [conj5, sum5, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4]
    ring
  · intro i j
    simp only [conj5, sum5, e10, e20, e30, e40, e21, e31, e41, e32, e42, e43,
      z0, z1, z2, z3, z4]
    ring

theorem OMA.mo233083_cm (g1 g2 M : Fin 5 → Fin 5 → ℚ) :
    conj5 (mul5 g1 g2) M = conj5 g1 (conj5 g2 M) := by
  funext i j
  simp only [conj5, mul5, sum5]
  ring

theorem OMA.mo233083_comp (g1 g2 : Fin 5 → Fin 5 → ℚ) (δ1 δ2 : ℚ)
    (h1 : IsPfaffEquiv5 g1 δ1) (h2 : IsPfaffEquiv5 g2 δ2) :
    IsPfaffEquiv5 (mul5 g1 g2) (δ1 * δ2) := by
  intro M hM j
  have hs := OMA.mo233083_cs g2 M hM
  rw [OMA.mo233083_cm]
  have e1 : ∀ l, sum5 (fun k => g1 k l * pfaff5 (conj5 g1 (conj5 g2 M)) k) =
      δ1 * pfaff5 (conj5 g2 M) l := h1 _ hs
  have e2 := h2 M hM j
  calc sum5 (fun k => mul5 g1 g2 k j * pfaff5 (conj5 g1 (conj5 g2 M)) k)
      = sum5 (fun l => g2 l j * sum5 (fun k => g1 k l * pfaff5 (conj5 g1 (conj5 g2 M)) k)) := by
        simp only [sum5, mul5]; ring
    _ = δ1 * sum5 (fun l => g2 l j * pfaff5 (conj5 g2 M) l) := by
        simp only [e1]; simp only [sum5]; ring
    _ = δ1 * δ2 * pfaff5 M j := by rw [e2]; ring

theorem OMA.mo233083_zl (g gInv M : Fin 5 → Fin 5 → ℚ) (δ : ℚ) (hM : IsSkew5 M)
    (hinv : mul5 g gInv = id5) (hg : IsPfaffEquiv5 g δ) (hδ : δ ≠ 0) :
    ((∀ j : Fin 5, pfaff5 M j = 0) ↔ (∀ k : Fin 5, pfaff5 (conj5 g M) k = 0)) := by
  have h := hg M hM
  constructor
  · intro h0 k
    have hz : ∀ l, sum5 (fun i => g i l * pfaff5 (conj5 g M) i) = 0 := fun l => by
      rw [h l, h0 l, mul_zero]
    have hid : ∀ i, sum5 (fun l => g i l * gInv l k) = id5 i k := fun i =>
      congrFun (congrFun hinv i) k
    calc pfaff5 (conj5 g M) k = sum5 (fun i => id5 i k * pfaff5 (conj5 g M) i) := by
          rcases OMA.mo233083_F k with rfl | rfl | rfl | rfl | rfl <;> simp [sum5, id5]
      _ = sum5 (fun i => sum5 (fun l => g i l * gInv l k) * pfaff5 (conj5 g M) i) := by
          simp only [hid]
      _ = sum5 (fun l => gInv l k * sum5 (fun i => g i l * pfaff5 (conj5 g M) i)) := by
          simp only [sum5]; ring
      _ = 0 := by simp only [hz]; simp [sum5]
  · intro h0 j
    have := h j
    simp only [h0, mul_zero, sum5, add_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hδ

theorem OMA.mo233083_dv (n : ℕ) : 2 ∣ n * (n - 3) := by
  rcases Nat.even_or_odd' n with ⟨r, h | h⟩
  · exact Dvd.dvd.mul_right ⟨r, by omega⟩ _
  · exact Dvd.dvd.mul_left ⟨r - 1, by omega⟩ _

theorem OMA.mo233083_s2 (n : ℕ) (hn : 3 ≤ n) : dimSym2 n = 2 * n + dimIdealQuadrics n := by
  unfold dimSym2 dimIdealQuadrics
  have h1 : n * (n + 1) = n * (n - 3) + 4 * n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have h2 := Nat.div_mul_cancel (OMA.mo233083_dv n)
  generalize n * (n + 1) = A at *
  generalize n * (n - 3) = B at *
  omega

theorem OMA.mo233083_gr (n : ℕ) (hn : 4 ≤ n) :
    dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 * (n - 3) := by
  rw [OMA.mo233083_s2 n (by omega)]
  unfold dimGrassmannian dimIdealQuadrics
  have h2 := Nat.div_mul_cancel (OMA.mo233083_dv n)
  rw [Nat.add_sub_cancel]
  calc n * (n - 3) / 2 * (2 * n) = n * (n * (n - 3) / 2 * 2) := by ring
    _ = n ^ 2 * (n - 3) := by rw [h2]; ring

theorem OMA.solution : type_of% @OMA.S_mo_233083.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun n hn => OMA.mo233083_s2 n hn
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num [dimSym3, dimGrassmannian, dimIdealQuadrics, dimSym2]
  · intro n hn
    have := Nat.one_le_pow 2 n hn
    omega
  · intro n hn
    rw [OMA.mo233083_gr n hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 3 = m + 1 by omega]
    refine ⟨rfl, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · have h' : (m + 4) ^ 2 * (m + 1) = (m + 4) ^ 2 * 1 := by rw [h, mul_one]
      have := Nat.eq_of_mul_eq_mul_left (by positivity) h'
      omega
    · have : m = 0 := by omega
      subst this; norm_num
    · have hm : 0 < m := by omega
      nlinarith [Nat.mul_pos (by positivity : 0 < (m + 4) ^ 2) hm]
  · intro μ c0 c1 h
    have h0 := h ![1, 0, 0, 0]
    have h1 := h ![0, 1, 0, 0]
    simp [jacobiQ0, jacobiQ1] at h0 h1
    exact ⟨h0, h1⟩
  · intro μ x
    rw [OMA.mo233083_S4, OMA.mo233083_M4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jacobiQ0, jacobiQ1] <;> ring
  · intro μ u v
    rw [OMA.mo233083_J]
    simp [det4]
    ring
  · intro μ
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun h => h0 (by linarith), fun h => ?_, fun h => ?_⟩
      · have h' : (μ - 1) * (μ + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact h1 (by linarith)
        · exact h2 (by linarith)
      · nlinarith [sq_nonneg μ]
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun h => h0 (by subst h; norm_num), fun h => h1 (by subst h; norm_num),
        fun h => h1 (by subst h; norm_num)⟩
  · exact fun M hM i => OMA.mo233083_syz M hM i
  · exact OMA.mo233083_diag
  · intro a b hab t
    rcases OMA.mo233083_F a with rfl | rfl | rfl | rfl | rfl
    · exact OMA.mo233083_sh0 b hab t
    · exact OMA.mo233083_sh1 b hab t
    · exact OMA.mo233083_sh2 b hab t
    · exact OMA.mo233083_sh3 b hab t
    · exact OMA.mo233083_sh4 b hab t
  · exact OMA.mo233083_comp
  · exact OMA.mo233083_zl
  · intro lam x
    rw [OMA.mo233083_K]
    constructor
    · intro i
      rcases OMA.mo233083_F i with rfl | rfl | rfl | rfl | rfl <;> simp
    · intro i j
      rcases OMA.mo233083_F i with rfl | rfl | rfl | rfl | rfl <;>
      rcases OMA.mo233083_F j with rfl | rfl | rfl | rfl | rfl <;> simp
  · exact OMA.mo233083_kf
  · intro lam x i
    rw [OMA.mo233083_kf, OMA.mo233083_kf, OMA.mo233083_S5]
    rcases OMA.mo233083_F i with rfl | rfl | rfl | rfl | rfl <;> simp <;> ring
  · intro lam hlam c h i
    rcases OMA.mo233083_F i with rfl | rfl | rfl | rfl | rfl
    · simpa [sum5, OMA.mo233083_kf, hlam] using h ![1, 0, 0, 0, 0]
    · simpa [sum5, OMA.mo233083_kf, hlam] using h ![0, 1, 0, 0, 0]
    · simpa [sum5, OMA.mo233083_kf, hlam] using h ![0, 0, 1, 0, 0]
    · simpa [sum5, OMA.mo233083_kf, hlam] using h ![0, 0, 0, 1, 0]
    · simpa [sum5, OMA.mo233083_kf, hlam] using h ![0, 0, 0, 0, 1]
  · intro x
    have hP : ∀ i, pfaff5 (kleinMat 0 x) i = x (i + 1) * x (i + 4) := fun i => by
      rw [OMA.mo233083_kf]; ring
    constructor
    · intro h
      have q0 := h 0
      have q1 := h 1
      have q2 := h 2
      have q3 := h 3
      have q4 := h 4
      rw [hP] at q0 q1 q2 q3 q4
      clear h hP
      simp at q0 q1 q2 q3 q4
      rcases q0 with a | a <;> rcases q1 with b | b <;> rcases q2 with c | c <;>
      rcases q3 with d | d <;> rcases q4 with e | e <;>
      first
        | (refine ⟨0, ?_⟩; simp [onNeronLine5, *]; done)
        | (refine ⟨1, ?_⟩; simp [onNeronLine5, *]; done)
        | (refine ⟨2, ?_⟩; simp [onNeronLine5, *]; done)
        | (refine ⟨3, ?_⟩; simp [onNeronLine5, *]; done)
        | (refine ⟨4, ?_⟩; simp [onNeronLine5, *]; done)
    · rintro ⟨k, a, b, c⟩ i
      rw [hP]
      clear hP
      rcases OMA.mo233083_F k with rfl | rfl | rfl | rfl | rfl <;>
      rcases OMA.mo233083_F i with rfl | rfl | rfl | rfl | rfl <;> simp_all
