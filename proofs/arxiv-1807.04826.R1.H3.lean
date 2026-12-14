import OMAReductions.R_arxiv_1807_04826_R1

-- Step arxiv-1807.04826.R1.H3: hypothesis H3 of reduction arxiv-1807.04826.R1
-- Credit: @dr-jun
-- H3 := ∀ (r : ℕ) (E : Family), 3 ≤ r → (∀ e ∈ E, IsSeg r e) →     E.Nonempty → Intersecting E → UniqueSupports r E → tau E ≤ r - 1

section Arxiv180704826R1H3

private abbrev Pt := ℤ × ℤ

private def seg (r : ℕ) (p d : Pt) : Finset Pt :=
  (Finset.range r).image (fun i : ℕ => p + (i : ℤ) • d)

private def zline (p d : Pt) : Set Pt :=
  Set.range (fun k : ℤ => p + k • d)

private def det2 (u v : Pt) : ℤ :=
  u.1 * v.2 - u.2 * v.1

private def area2 (a b c : Pt) : ℕ :=
  (det2 (b - a) (c - a)).natAbs

@[simp]
private lemma pt_smul_fst (k : ℤ) (x : Pt) : (k • x).1 = k * x.1 := smul_eq_mul k x.1

@[simp]
private lemma pt_smul_snd (k : ℤ) (x : Pt) : (k • x).2 = k * x.2 := smul_eq_mul k x.2

private lemma det2_self (u : Pt) : det2 u u = 0 := by
  simp [det2]; ring

private lemma det2_swap (u v : Pt) : det2 u v = -det2 v u := by
  simp [det2]; ring

private lemma det2_smul_left (k : ℤ) (u v : Pt) : det2 (k • u) v = k * det2 u v := by
  simp [det2]; ring

private lemma det2_smul_right (k : ℤ) (u v : Pt) : det2 u (k • v) = k * det2 u v := by
  simp [det2]; ring

private lemma det2_add_left (u₁ u₂ v : Pt) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp [det2]; ring

private lemma det2_add_right (u v₁ v₂ : Pt) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring

private lemma det2_linear_comb (u v : Pt) (a b c d : ℤ) :
    det2 (a • u + b • v) (c • u + d • v) = (a * d - b * c) * det2 u v := by
  simp [det2]; ring

private lemma area2_pos_iff {a b c : Pt} : 0 < area2 a b c ↔ det2 (b - a) (c - a) ≠ 0 :=
  Int.natAbs_pos

private lemma area2_perm_acb (a b c : Pt) : area2 a c b = area2 a b c := by
  simp only [area2, det2_swap (c - a) (b - a), Int.natAbs_neg]

private lemma area2_perm_bca (a b c : Pt) : area2 b c a = area2 a b c := by
  have h : det2 (c - b) (a - b) = det2 (b - a) (c - a) := by
    simp [det2]; ring
  simp [area2, h]

private lemma cramer2 (u v x : Pt) : det2 u v • x = det2 x v • u + det2 u x • v := by
  ext <;> simp [det2] <;> ring

private lemma pt_zsmul_right_inj {u : Pt} (hu : u ≠ 0) {k₁ k₂ : ℤ} (h : k₁ • u = k₂ • u) :
    k₁ = k₂ := by
  have h1 : (k₁ - k₂) * u.1 = 0 := by
    have := congrArg Prod.fst h
    simp only [pt_smul_fst] at this
    linarith
  have h2 : (k₁ - k₂) * u.2 = 0 := by
    have := congrArg Prod.snd h
    simp only [pt_smul_snd] at this
    linarith
  rcases mul_eq_zero.mp h1 with hk | hu1
  · linarith
  · rcases mul_eq_zero.mp h2 with hk | hu2
    · linarith
    · exfalso; apply hu; ext <;> assumption

private lemma pt_basis_repr_unique {u v : Pt} (huv : det2 u v ≠ 0) {k₁ m₁ k₂ m₂ : ℤ}
    (h : k₁ • u + m₁ • v = k₂ • u + m₂ • v) : k₁ = k₂ ∧ m₁ = m₂ := by
  have hdiff : (k₁ - k₂) • u + (m₁ - m₂) • v = 0 := by
    ext
    · have := congrArg Prod.fst h; simp at this ⊢; linarith
    · have := congrArg Prod.snd h; simp at this ⊢; linarith
  have hk : (k₁ - k₂) * det2 u v = 0 := by
    have := congrArg (fun z => det2 z v) hdiff
    rw [det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero] at this
    simpa [det2] using this
  have hm : (m₁ - m₂) * det2 u v = 0 := by
    have := congrArg (fun z => det2 u z) hdiff
    rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add] at this
    simpa [det2] using this
  rcases mul_eq_zero.mp hk with hk0 | h0
  · rcases mul_eq_zero.mp hm with hm0 | h0
    · exact ⟨by linarith, by linarith⟩
    · exact (huv h0).elim
  · exact (huv h0).elim

private lemma det2_eq_zero_of_primitive {d v : Pt} (hd : Int.gcd d.1 d.2 = 1) (hdet : det2 v d = 0) :
    ∃ k : ℤ, v = k • d := by
  have hbez : d.1 * Int.gcdA d.1 d.2 + d.2 * Int.gcdB d.1 d.2 = 1 := by
    have h := Int.gcd_eq_gcd_ab d.1 d.2
    rw [hd] at h
    exact h.symm
  refine ⟨Int.gcdA d.1 d.2 * v.1 + Int.gcdB d.1 d.2 * v.2, ?_⟩
  have hdet' : v.1 * d.2 - v.2 * d.1 = 0 := hdet
  ext
  · simp only [pt_smul_fst]
    linear_combination -v.1 * hbez + Int.gcdB d.1 d.2 * hdet'
  · simp only [pt_smul_snd]
    linear_combination -v.2 * hbez - Int.gcdA d.1 d.2 * hdet'

private lemma det2_eq_zero_iff_mem_zline {p d x : Pt} (hd : Int.gcd d.1 d.2 = 1) :
    det2 (x - p) d = 0 ↔ x ∈ zline p d := by
  constructor
  · intro h
    rcases det2_eq_zero_of_primitive hd h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    ext
    · have := congrArg Prod.fst hk; simp at this ⊢; linarith
    · have := congrArg Prod.snd hk; simp at this ⊢; linarith
  · rintro ⟨k, rfl⟩
    rw [add_sub_cancel_left, det2_smul_left, det2_self, mul_zero]

private lemma mem_zline_of_mem_seg {r : ℕ} {p d x : Pt} (hx : x ∈ seg r p d) : x ∈ zline p d := by
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact ⟨(i : ℤ), rfl⟩

private lemma det2_seg_points {r : ℕ} {p d x y z : Pt}
    (hx : x ∈ seg r p d) (hy : y ∈ seg r p d) (hz : z ∈ seg r p d) :
    det2 (y - x) (z - x) = 0 := by
  rcases Finset.mem_image.mp hx with ⟨ix, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨iy, _, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨iz, _, rfl⟩
  simp [det2]
  ring

private lemma seg_sub_eq_smul {r : ℕ} {p d x y : Pt}
    (hx : x ∈ seg r p d) (hy : y ∈ seg r p d) :
    ∃ k : ℤ, y - x = k • d := by
  rcases Finset.mem_image.mp hx with ⟨ix, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨iy, _, rfl⟩
  refine ⟨(iy : ℤ) - (ix : ℤ), ?_⟩
  ext <;> simp <;> ring

private def IsTriangle (E : Finset (Finset Pt)) (e₁ e₂ e₃ : Finset Pt) (a b c : Pt) : Prop :=
  e₁ ∈ E ∧ e₂ ∈ E ∧ e₃ ∈ E ∧ a ∈ e₁ ∧ a ∈ e₂ ∧ b ∈ e₂ ∧ b ∈ e₃ ∧ c ∈ e₁ ∧ c ∈ e₃ ∧ 0 < area2 a b c

private lemma isTriangle_swap12 {E : Finset (Finset Pt)} {e₁ e₂ e₃ : Finset Pt} {a b c : Pt}
    (h : IsTriangle E e₁ e₂ e₃ a b c) : IsTriangle E e₂ e₁ e₃ a c b := by
  rcases h with ⟨h1, h2, h3, ha1, ha2, hb2, hb3, hc1, hc3, harea⟩
  refine ⟨h2, h1, h3, ha2, ha1, hc1, hc3, hb2, hb3, ?_⟩
  rw [area2_perm_acb]
  exact harea

private lemma isTriangle_rot {E : Finset (Finset Pt)} {e₁ e₂ e₃ : Finset Pt} {a b c : Pt}
    (h : IsTriangle E e₁ e₂ e₃ a b c) : IsTriangle E e₃ e₁ e₂ c a b := by
  rcases h with ⟨h1, h2, h3, ha1, ha2, hb2, hb3, hc1, hc3, harea⟩
  refine ⟨h3, h1, h2, hc3, hc1, ha1, ha2, hb3, hb2, ?_⟩
  rw [area2_perm_bca, area2_perm_bca]
  exact harea

private lemma isTriangle_distinct_pts {E : Finset (Finset Pt)} {e₁ e₂ e₃ : Finset Pt} {a b c : Pt}
    (h : IsTriangle E e₁ e₂ e₃ a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hdet : det2 (b - a) (c - a) ≠ 0 := area2_pos_iff.mp h.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hdet (by simp [det2])
  · rintro rfl; exact hdet (by simp [det2])
  · rintro rfl; exact hdet (by simp [det2]; ring)

private lemma isTriangle_distinct_edges {E : Finset (Finset Pt)} {e₁ e₂ e₃ : Finset Pt} {a b c : Pt}
    (r : ℕ) (hseg : ∀ e ∈ E, OMA.S_arxiv_1807_04826.IsSeg r e) (h : IsTriangle E e₁ e₂ e₃ a b c) :
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  rcases h with ⟨h1, h2, h3, ha1, ha2, hb2, hb3, hc1, hc3, harea⟩
  have hdet : det2 (b - a) (c - a) ≠ 0 := area2_pos_iff.mp harea
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rcases hseg e₁ h1 with ⟨p, d, _, rfl⟩
    exact hdet (det2_seg_points ha1 hb2 hc1)
  · rintro rfl
    rcases hseg e₁ h1 with ⟨p, d, _, rfl⟩
    exact hdet (det2_seg_points ha1 hb3 hc1)
  · rintro rfl
    rcases hseg e₂ h2 with ⟨p, d, _, rfl⟩
    exact hdet (det2_seg_points ha2 hb2 hc3)

private lemma claim1_arith {N d x y : ℤ} (hN : 2 ≤ N) (hd : 0 < d) (_hx : x ≠ 0) (_hy : y ≠ 0)
    (heq : (N - 1) * x * d + y * d = N * x * y) :
    x.natAbs < (N * d).natAbs ∨ ((N - 1) * y).natAbs < (N * d).natAbs := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨hx_ge, hy_ge⟩
  have hNd : 0 < N * d := by nlinarith
  have hx_abs : N * d ≤ |x| := by
    have h := Int.ofNat_le.mpr hx_ge
    rwa [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_of_pos hNd] at h
  have hy_abs : N * d ≤ |(N - 1) * y| := by
    have h := Int.ofNat_le.mpr hy_ge
    rwa [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, abs_of_pos hNd] at h
  have hx_cases : N * d ≤ x ∨ x ≤ -(N * d) := (le_abs'.mp hx_abs).symm
  have hy_cases : N * d ≤ (N - 1) * y ∨ (N - 1) * y ≤ -(N * d) := (le_abs'.mp hy_abs).symm
  have hfac : (N * x - d) * (N * (N - 1) * y - (N - 1) * (N - 1) * d) = (N - 1) * (N - 1) * d * d := by
    linear_combination -N * (N - 1) * heq
  rcases hx_cases with hx1 | hx2 <;> rcases hy_cases with hy1 | hy2
  · have hA : (N * N - 1) * d ≤ N * x - d := by nlinarith
    have hB : (2 * N - 1) * d ≤ N * (N - 1) * y - (N - 1) * (N - 1) * d := by nlinarith
    have hA0 : 0 ≤ (N * N - 1) * d := by nlinarith
    have hB0 : 0 ≤ N * (N - 1) * y - (N - 1) * (N - 1) * d := by
      have : 0 ≤ (2 * N - 1) * d := by nlinarith
      linarith
    have hp : (N * N - 1) * d * ((2 * N - 1) * d) ≤
        (N * x - d) * (N * (N - 1) * y - (N - 1) * (N - 1) * d) :=
      mul_le_mul hA hB (by nlinarith) (by linarith)
    have h1 : 0 < N * N * (N - 1) := by nlinarith
    have h2 : 0 < (N * N * (N - 1)) * (d * d) := mul_pos h1 (mul_pos hd hd)
    have hdiff : (N * N - 1) * d * ((2 * N - 1) * d) - (N - 1) * (N - 1) * d * d =
        2 * ((N * N * (N - 1)) * (d * d)) := by ring
    linarith [hfac, hp, h2, hdiff]
  · have hA : 0 < N * x - d := by nlinarith
    have hB : N * (N - 1) * y - (N - 1) * (N - 1) * d < 0 := by nlinarith
    have hAB : (N * x - d) * (N * (N - 1) * y - (N - 1) * (N - 1) * d) < 0 :=
      mul_neg_of_pos_of_neg hA hB
    have hsq : 0 ≤ ((N - 1) * d) * ((N - 1) * d) := mul_self_nonneg _
    linarith [hfac, hAB, hsq]
  · have hA : N * x - d < 0 := by nlinarith
    have hB : 0 < N * (N - 1) * y - (N - 1) * (N - 1) * d := by nlinarith
    have hAB : (N * x - d) * (N * (N - 1) * y - (N - 1) * (N - 1) * d) < 0 :=
      mul_neg_of_neg_of_pos hA hB
    have hsq : 0 ≤ ((N - 1) * d) * ((N - 1) * d) := mul_self_nonneg _
    linarith [hfac, hAB, hsq]
  · have hxy1 : x < 0 := by nlinarith
    have hy1 : y < 0 := by nlinarith
    have hxd : x * d < 0 := mul_neg_of_neg_of_pos hxy1 hd
    have hyd : y * d < 0 := mul_neg_of_neg_of_pos hy1 hd
    have hxy : 0 < x * y := mul_pos_of_neg_of_neg hxy1 hy1
    nlinarith

private lemma int_mul_eq_2_cases {a b : ℤ} (h : a * b = 2) :
    a = 1 ∨ a = 2 ∨ a = -1 ∨ a = -2 := by
  have hlo : -2 ≤ a := by
    by_contra hlt
    have : a ≤ -3 := by omega
    rcases lt_trichotomy b 0 with hb | hb | hb <;> nlinarith
  have hhi : a ≤ 2 := by
    by_contra hgt
    have : 3 ≤ a := by omega
    rcases lt_trichotomy b 0 with hb | hb | hb <;> nlinarith
  by_cases h0 : a = 0
  · subst h0; simp at h
  · omega

private lemma int_mul_eq_2_of_ge2 {a b : ℤ} (ha : 2 ≤ a) (hb : 1 ≤ b) (h : a * b = 2) :
    a = 2 ∧ b = 1 := by
  have hb1 : b = 1 := by
    by_contra hbn
    have : 2 ≤ b := by omega
    nlinarith
  subst hb1
  exact ⟨by omega, rfl⟩

private lemma adjacent_seg_coords {r : ℕ} {e : Finset Pt} {p d a c : Pt}
    (hd : Int.gcd d.1 d.2 = 1) (he : e = seg r p d)
    {ia ic : ℕ} (hia : ia < r) (hic : ic < r)
    (ha : a = p + (ia : ℤ) • d) (hc : c = p + (ic : ℤ) • d)
    (hadj : ia + 1 = ic ∨ ic + 1 = ia) :
    Int.gcd (c - a).1 (c - a).2 = 1 ∧
      ∃ k₀ : ℤ, k₀ ≤ 0 ∧ 1 < k₀ + (r : ℤ) ∧
        ∀ z : Pt, z ∈ e ↔ ∃ k : ℤ, k₀ ≤ k ∧ k < k₀ + (r : ℤ) ∧ z = a + k • (c - a) := by
  rcases hadj with hinc | hdec
  · have hicz : (ic : ℤ) = (ia : ℤ) + 1 := by omega
    have hca : c - a = d := by
      rw [hc, ha]
      ext <;> simp [hicz] <;> ring
    refine ⟨by simpa [hca] using hd, -(ia : ℤ), by omega, by omega, ?_⟩
    intro z
    rw [he, hca]
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨iz, hiz, rfl⟩
      rw [Finset.mem_range] at hiz
      refine ⟨(iz : ℤ) - (ia : ℤ), by omega, by omega, ?_⟩
      rw [ha]
      ext <;> simp <;> ring
    · rintro ⟨k, hk0, hk1, rfl⟩
      refine Finset.mem_image.mpr ⟨(k + (ia : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      have hkz : ((k + (ia : ℤ)).toNat : ℤ) = k + (ia : ℤ) := by omega
      rw [hkz, ha]
      ext <;> simp <;> ring
  · have hiaz : (ia : ℤ) = (ic : ℤ) + 1 := by omega
    have hca : c - a = -d := by
      rw [hc, ha]
      ext <;> simp [hiaz] <;> ring
    have hgcd_neg : Int.gcd (-d).1 (-d).2 = 1 := by
      simpa [Int.gcd] using hd
    refine ⟨by simpa [hca] using hgcd_neg, (ia : ℤ) + 1 - (r : ℤ), by omega, by omega, ?_⟩
    intro z
    rw [he, hca]
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨iz, hiz, rfl⟩
      rw [Finset.mem_range] at hiz
      refine ⟨(ia : ℤ) - (iz : ℤ), by omega, by omega, ?_⟩
      rw [ha]
      ext <;> simp <;> ring
    · rintro ⟨k, hk0, hk1, rfl⟩
      refine Finset.mem_image.mpr ⟨((ia : ℤ) - k).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      have hkz : (((ia : ℤ) - k).toNat : ℤ) = (ia : ℤ) - k := by omega
      rw [hkz, ha]
      ext <;> simp <;> ring

private structure TriGrid (r : ℕ) (E : Finset (Finset Pt)) where
  e₁ : Finset Pt
  e₂ : Finset Pt
  e₃ : Finset Pt
  a : Pt
  b : Pt
  c : Pt
  tri : IsTriangle E e₁ e₂ e₃ a b c
  k₀ : ℤ
  m₀ : ℤ
  s₀ : ℤ
  hk₀ : k₀ ≤ 0
  hk₁ : 1 < k₀ + (r : ℤ)
  hm₀ : m₀ ≤ 0
  hm₁ : 1 < m₀ + (r : ℤ)
  hs₀ : s₀ ≤ 0
  hs₁ : 1 < s₀ + (r : ℤ)
  he₁_iff : ∀ z : Pt, z ∈ e₁ ↔ ∃ k : ℤ, k₀ ≤ k ∧ k < k₀ + (r : ℤ) ∧ z = a + k • (c - a)
  he₂_iff : ∀ z : Pt, z ∈ e₂ ↔ ∃ m : ℤ, m₀ ≤ m ∧ m < m₀ + (r : ℤ) ∧ z = a + m • (b - a)
  he₃_iff : ∀ z : Pt, z ∈ e₃ ↔ ∃ s : ℤ, s₀ ≤ s ∧ s < s₀ + (r : ℤ) ∧ z = a + (1 - s) • (c - a) + s • (b - a)

private def triGridRot {r : ℕ} {E : Finset (Finset Pt)} (g : TriGrid r E) : TriGrid r E where
  e₁ := g.e₃
  e₂ := g.e₁
  e₃ := g.e₂
  a := g.c
  b := g.a
  c := g.b
  tri := isTriangle_rot g.tri
  k₀ := g.s₀
  m₀ := 2 - (g.k₀ + (r : ℤ))
  s₀ := 2 - (g.m₀ + (r : ℤ))
  hk₀ := g.hs₀
  hk₁ := g.hs₁
  hm₀ := by linarith [g.hk₁]
  hm₁ := by linarith [g.hk₀]
  hs₀ := by linarith [g.hm₁]
  hs₁ := by linarith [g.hm₀]
  he₁_iff := by
    intro z
    rw [g.he₃_iff]
    constructor <;> rintro ⟨s, hs0, hs1, rfl⟩
    · refine ⟨s, hs0, hs1, ?_⟩
      ext <;> simp <;> ring
    · refine ⟨s, hs0, hs1, ?_⟩
      ext <;> simp <;> ring
  he₂_iff := by
    intro z
    rw [g.he₁_iff]
    constructor
    · rintro ⟨k, hk0, hk1, rfl⟩
      refine ⟨1 - k, by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring
    · rintro ⟨m, hm0, hm1, rfl⟩
      refine ⟨1 - m, by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring
  he₃_iff := by
    intro z
    rw [g.he₂_iff]
    constructor
    · rintro ⟨m, hm0, hm1, rfl⟩
      refine ⟨1 - m, by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring
    · rintro ⟨s, hs0, hs1, rfl⟩
      refine ⟨1 - s, by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring

private def triGridSwap12 {r : ℕ} {E : Finset (Finset Pt)} (g : TriGrid r E) : TriGrid r E where
  e₁ := g.e₂
  e₂ := g.e₁
  e₃ := g.e₃
  a := g.a
  b := g.c
  c := g.b
  tri := isTriangle_swap12 g.tri
  k₀ := g.m₀
  m₀ := g.k₀
  s₀ := 2 - (g.s₀ + (r : ℤ))
  hk₀ := g.hm₀
  hk₁ := g.hm₁
  hm₀ := g.hk₀
  hm₁ := g.hk₁
  hs₀ := by linarith [g.hs₁]
  hs₁ := by linarith [g.hs₀]
  he₁_iff := g.he₂_iff
  he₂_iff := g.he₁_iff
  he₃_iff := by
    intro z
    rw [g.he₃_iff]
    constructor
    · rintro ⟨s, hs0, hs1, rfl⟩
      refine ⟨1 - s, by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring
    · rintro ⟨s, hs0, hs1, rfl⟩
      refine ⟨1 - s, by linarith, by linarith, ?_⟩
      ext <;> simp <;> ring

private structure SegCtx (r : ℕ) (E : Finset (Finset Pt)) where
  hseg : ∀ e ∈ E, OMA.S_arxiv_1807_04826.IsSeg r e
  hint : ∀ e ∈ E, ∀ f ∈ E, ¬ Disjoint e f
  huniq : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ p q d u : Pt,
      Int.gcd d.1 d.2 = 1 → Int.gcd u.1 u.2 = 1 →
      e = seg r p d → f = seg r q u → zline p d ≠ zline q u
  hiso : ∀ e ∈ E, ∀ v ∈ e, ∃ f ∈ E, f ≠ e ∧ v ∈ f

private lemma inter_pt {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {e f : Finset Pt} (he : e ∈ E) (hf : f ∈ E) : ∃ v : Pt, v ∈ e ∧ v ∈ f :=
  Finset.not_disjoint_iff.mp (ctx.hint e he f hf)

private lemma inter_sub {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {e f : Finset Pt} (he : e ∈ E) (hf : f ∈ E) (hef : e ≠ f)
    {x y : Pt} (hxe : x ∈ e) (hye : y ∈ e) (hxf : x ∈ f) (hyf : y ∈ f) : x = y := by
  by_contra hxy
  rcases ctx.hseg e he with ⟨p, d, hd, rfl⟩
  rcases ctx.hseg f hf with ⟨q, u, hu, rfl⟩
  exact ctx.huniq _ he _ hf hef p q d u hd hu rfl rfl
    (OMA.R_arxiv_1807_04826_R1.zline_eq_of_two_points p q d u hd hu x y hxy
      (mem_zline_of_mem_seg hxe) (mem_zline_of_mem_seg hye)
      (mem_zline_of_mem_seg hxf) (mem_zline_of_mem_seg hyf))

private lemma det_dir_ne {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {e f : Finset Pt} (he : e ∈ E) (hf : f ∈ E) (hef : e ≠ f)
    {p q d u : Pt} (hd : Int.gcd d.1 d.2 = 1) (hu : Int.gcd u.1 u.2 = 1)
    (hpe : e = seg r p d) (hqf : f = seg r q u) : det2 d u ≠ 0 := by
  intro hdet
  rcases inter_pt ctx he hf with ⟨x, hxe, hxf⟩
  have hx_p : x ∈ zline p d := mem_zline_of_mem_seg (hpe ▸ hxe)
  have hx_q : x ∈ zline q u := mem_zline_of_mem_seg (hqf ▸ hxf)
  have hd0 : d ≠ 0 := OMA.R_arxiv_1807_04826_R1.primitive_ne_zero hd
  let y : Pt := x + d
  have hxy : x ≠ y := by
    intro h
    apply hd0
    have : y - x = 0 := by rw [← h, sub_self]
    simpa [y, add_sub_cancel_left] using this
  have hy_p : y ∈ zline p d := by
    rcases hx_p with ⟨k, rfl⟩
    refine ⟨k + 1, ?_⟩
    ext <;> simp [y] <;> ring
  have hy_q : y ∈ zline q u := by
    apply (det2_eq_zero_iff_mem_zline hu).mp
    have hsub : y - q = (x - q) + d := by
      ext <;> simp [y] <;> ring
    rw [hsub, det2_add_left, (det2_eq_zero_iff_mem_zline hu).mpr hx_q, hdet, add_zero]
  exact ctx.huniq e he f hf hef p q d u hd hu hpe hqf
    (OMA.R_arxiv_1807_04826_R1.zline_eq_of_two_points p q d u hd hu x y hxy hx_p hy_p hx_q hy_q)

private lemma det_pts_ne {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {e f : Finset Pt} (he : e ∈ E) (hf : f ∈ E) (hef : e ≠ f)
    {a₁ b₁ a₂ b₂ : Pt} (ha₁ : a₁ ∈ e) (hb₁ : b₁ ∈ e) (h1 : a₁ ≠ b₁)
    (ha₂ : a₂ ∈ f) (hb₂ : b₂ ∈ f) (h2 : a₂ ≠ b₂) : det2 (b₁ - a₁) (b₂ - a₂) ≠ 0 := by
  intro hdet
  rcases ctx.hseg e he with ⟨p, d, hd, he_eq⟩
  rcases ctx.hseg f hf with ⟨q, u, hu, hf_eq⟩
  rcases seg_sub_eq_smul (he_eq ▸ ha₁) (he_eq ▸ hb₁) with ⟨k₁, hk₁⟩
  rcases seg_sub_eq_smul (hf_eq ▸ ha₂) (hf_eq ▸ hb₂) with ⟨k₂, hk₂⟩
  have hk₁0 : k₁ ≠ 0 := by
    rintro rfl
    simp at hk₁
    exact h1 (sub_eq_zero.mp hk₁).symm
  have hk₂0 : k₂ ≠ 0 := by
    rintro rfl
    simp at hk₂
    exact h2 (sub_eq_zero.mp hk₂).symm
  rw [hk₁, hk₂, det2_smul_left, det2_smul_right] at hdet
  rcases mul_eq_zero.mp hdet with hk1 | hdet'
  · exact hk₁0 hk1
  · rcases mul_eq_zero.mp hdet' with hk2 | hdu
    · exact hk₂0 hk2
    · exact det_dir_ne ctx he hf hef hd hu he_eq hf_eq hdu

private lemma col_in_seg {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {e : Finset Pt} (he : e ∈ E) {a b x : Pt} (ha : a ∈ e) (hb : b ∈ e) (hx : x ∈ e) :
    det2 (b - a) (x - a) = 0 := by
  rcases ctx.hseg e he with ⟨p, d, _, rfl⟩
  exact det2_seg_points ha hb hx

private lemma claim1_adjacent {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {kmin : ℕ} (hmin : ∀ e₁' e₂' e₃' : Finset Pt, ∀ a' b' c' : Pt,
      IsTriangle E e₁' e₂' e₃' a' b' c' → kmin ≤ area2 a' b' c')
    {e₁ e₂ e₃ : Finset Pt} {a b c : Pt}
    (htri : IsTriangle E e₁ e₂ e₃ a b c) (harea_m : area2 a b c = kmin)
    {p₁ d₁ : Pt} (he₁_eq : e₁ = seg r p₁ d₁)
    {ia ic : ℕ} (hia : ia < r) (hic : ic < r)
    (ha_eq : a = p₁ + (ia : ℤ) • d₁) (hc_eq : c = p₁ + (ic : ℤ) • d₁) :
    ia + 1 = ic ∨ ic + 1 = ia := by
  rcases htri with ⟨he₁, he₂, he₃, ha₁, ha₂, hb₂, hb₃, hc₁, hc₃, harea⟩
  have hdist_pts := isTriangle_distinct_pts ⟨he₁, he₂, he₃, ha₁, ha₂, hb₂, hb₃, hc₁, hc₃, harea⟩
  have hdist_edges := isTriangle_distinct_edges r ctx.hseg ⟨he₁, he₂, he₃, ha₁, ha₂, hb₂, hb₃, hc₁, hc₃, harea⟩
  by_contra hnot
  have hiac : ia ≠ ic := by
    rintro rfl
    apply hdist_pts.2.1
    rw [ha_eq, hc_eq]
  have hqN : ∃ q ∈ e₁, ∃ N : ℤ, 2 ≤ N ∧ N • (q - a) = c - a := by
    rcases lt_or_gt_of_ne hiac with hlt | hgt
    · have hle : ia + 2 ≤ ic := by omega
      let iq : ℕ := ia + 1
      refine ⟨p₁ + (iq : ℤ) • d₁, ?_, (ic : ℤ) - (ia : ℤ), by omega, ?_⟩
      · rw [he₁_eq]
        exact Finset.mem_image.mpr ⟨iq, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [ha_eq, hc_eq]
        have hiqz : (iq : ℤ) = (ia : ℤ) + 1 := by omega
        ext <;> simp [hiqz] <;> ring
    · have hle : ic + 2 ≤ ia := by omega
      let iq : ℕ := ia - 1
      refine ⟨p₁ + (iq : ℤ) • d₁, ?_, (ia : ℤ) - (ic : ℤ), by omega, ?_⟩
      · rw [he₁_eq]
        exact Finset.mem_image.mpr ⟨iq, Finset.mem_range.mpr (by omega), rfl⟩
      · have hiq_z : (iq : ℤ) = (ia : ℤ) - 1 := by omega
        rw [ha_eq, hc_eq]
        ext <;> simp [hiq_z] <;> ring
  rcases hqN with ⟨q, hq₁, N, hN2, hNq⟩
  have hqa : q ≠ a := by
    rintro rfl
    simp only [sub_self, smul_zero] at hNq
    exact hdist_pts.2.1 (sub_eq_zero.mp hNq.symm).symm
  have hqc : q ≠ c := by
    intro hqc_eq
    have hNq' : N • (c - a) = c - a := hqc_eq ▸ hNq
    have h1 : (N - 1) * (c - a).1 = 0 := by
      have := congrArg Prod.fst hNq'; simp only [pt_smul_fst] at this; linarith
    have h2 : (N - 1) * (c - a).2 = 0 := by
      have := congrArg Prod.snd hNq'; simp only [pt_smul_snd] at this; linarith
    have hN1 : N - 1 ≠ 0 := by omega
    have hc1 : (c - a).1 = 0 := (mul_eq_zero.mp h1).resolve_left hN1
    have hc2 : (c - a).2 = 0 := (mul_eq_zero.mp h2).resolve_left hN1
    exact hdist_pts.2.1 (sub_eq_zero.mp (Prod.ext hc1 hc2)).symm
  rcases ctx.hiso e₁ he₁ q hq₁ with ⟨e₄, he₄, he₄₁, hq₄⟩
  have he₄₂ : e₄ ≠ e₂ := by
    rintro rfl
    exact hqa (inter_sub ctx he₁ he₂ hdist_edges.1 hq₁ ha₁ hq₄ ha₂)
  have he₄₃ : e₄ ≠ e₃ := by
    rintro rfl
    exact hqc (inter_sub ctx he₁ he₃ hdist_edges.2.1 hq₁ hc₁ hq₄ hc₃)
  rcases inter_pt ctx he₂ he₄ with ⟨u, hu₂, hu₄⟩
  rcases inter_pt ctx he₃ he₄ with ⟨v, hv₃, hv₄⟩
  have hua : u ≠ a := by
    rintro rfl
    exact hqa (inter_sub ctx he₁ he₄ he₄₁.symm hq₁ ha₁ hq₄ hu₄)
  have hvc : v ≠ c := by
    rintro rfl
    exact hqc (inter_sub ctx he₁ he₄ he₄₁.symm hq₁ hc₁ hq₄ hv₄)
  let Δ : ℤ := det2 (b - a) (c - a)
  have hΔ : Δ ≠ 0 := area2_pos_iff.mp harea
  let αu : ℤ := det2 (u - a) (c - a)
  let αv : ℤ := det2 (v - c) (a - c)
  have hcol_u : det2 (b - a) (u - a) = 0 := col_in_seg ctx he₂ ha₂ hb₂ hu₂
  have hcr_u : Δ • (u - a) = αu • (b - a) := by
    have h := cramer2 (b - a) (c - a) (u - a)
    simpa [Δ, αu, hcol_u] using h
  have hαu0 : αu ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hcr_u
    have h1 : Δ * (u - a).1 = 0 := by simpa only [pt_smul_fst, Prod.fst_zero] using congrArg Prod.fst hcr_u
    have h2 : Δ * (u - a).2 = 0 := by simpa only [pt_smul_snd, Prod.snd_zero] using congrArg Prod.snd hcr_u
    have hx1 : (u - a).1 = 0 := (mul_eq_zero.mp h1).resolve_left hΔ
    have hx2 : (u - a).2 = 0 := (mul_eq_zero.mp h2).resolve_left hΔ
    exact hua (sub_eq_zero.mp (Prod.ext hx1 hx2))
  have hdet_uq : N * det2 (u - a) (q - a) = αu := by
    have hlhs : det2 (Δ • (u - a)) (N • (q - a)) = Δ * (N * det2 (u - a) (q - a)) := by
      rw [det2_smul_left, det2_smul_right]
    have hrhs : det2 (αu • (b - a)) (c - a) = Δ * αu := by
      rw [det2_smul_left]; simp [Δ]; ring
    have heq' : det2 (Δ • (u - a)) (N • (q - a)) = det2 (αu • (b - a)) (c - a) := by
      rw [hcr_u, hNq]
    rw [hlhs, hrhs] at heq'
    exact mul_left_cancel₀ hΔ heq'
  have hdet_bc_ac : det2 (b - c) (a - c) = -Δ := by
    simp [Δ, det2]; ring
  have hcol_v : det2 (b - c) (v - c) = 0 := col_in_seg ctx he₃ hc₃ hb₃ hv₃
  have hcr_v : (-Δ) • (v - c) = αv • (b - c) := by
    have h := cramer2 (b - c) (a - c) (v - c)
    simpa [hdet_bc_ac, αv, hcol_v] using h
  have hαv0 : αv ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hcr_v
    have hΔn : -Δ ≠ 0 := neg_ne_zero.mpr hΔ
    have h1 : (-Δ) * (v - c).1 = 0 := by simpa only [pt_smul_fst, Prod.fst_zero] using congrArg Prod.fst hcr_v
    have h2 : (-Δ) * (v - c).2 = 0 := by simpa only [pt_smul_snd, Prod.snd_zero] using congrArg Prod.snd hcr_v
    have hx1 : (v - c).1 = 0 := (mul_eq_zero.mp h1).resolve_left hΔn
    have hx2 : (v - c).2 = 0 := (mul_eq_zero.mp h2).resolve_left hΔn
    exact hvc (sub_eq_zero.mp (Prod.ext hx1 hx2))
  have hNqc : N • (q - c) = (N - 1) • (a - c) := by
    ext
    · have := congrArg Prod.fst hNq; simp at this ⊢; linarith
    · have := congrArg Prod.snd hNq; simp at this ⊢; linarith
  have hdet_vq : N * det2 (v - c) (q - c) = (N - 1) * αv := by
    have hlhs : det2 ((-Δ) • (v - c)) (N • (q - c)) = (-Δ) * (N * det2 (v - c) (q - c)) := by
      rw [det2_smul_left, det2_smul_right]
    have hrhs : det2 (αv • (b - c)) ((N - 1) • (a - c)) = (-Δ) * ((N - 1) * αv) := by
      rw [det2_smul_left, det2_smul_right, hdet_bc_ac]; ring
    have heq' : det2 ((-Δ) • (v - c)) (N • (q - c)) = det2 (αv • (b - c)) ((N - 1) • (a - c)) := by
      rw [hcr_v, hNqc]
    rw [hlhs, hrhs] at heq'
    exact mul_left_cancel₀ (neg_ne_zero.mpr hΔ) heq'
  have hcol_uqv : det2 (u - q) (v - q) = 0 := col_in_seg ctx he₄ hq₄ hu₄ hv₄
  have hvec1 : (N * Δ) • (u - q) = (N * αu) • (b - a) + (-Δ) • (c - a) := by
    ext
    · have hu1 := congrArg Prod.fst hcr_u; have hq1 := congrArg Prod.fst hNq
      simp only [pt_smul_fst, Prod.fst_sub, Prod.fst_add] at hu1 hq1 ⊢
      linear_combination N * hu1 - Δ * hq1
    · have hu2 := congrArg Prod.snd hcr_u; have hq2 := congrArg Prod.snd hNq
      simp only [pt_smul_snd, Prod.snd_sub, Prod.snd_add] at hu2 hq2 ⊢
      linear_combination N * hu2 - Δ * hq2
  have hvec2 : (N * Δ) • (v - q) = (-N * αv) • (b - a) + (N * αv + (N - 1) * Δ) • (c - a) := by
    ext
    · have hv1 := congrArg Prod.fst hcr_v; have hq1 := congrArg Prod.fst hNqc
      simp only [pt_smul_fst, Prod.fst_sub, Prod.fst_add] at hv1 hq1 ⊢
      linear_combination -N * hv1 - Δ * hq1
    · have hv2 := congrArg Prod.snd hcr_v; have hq2 := congrArg Prod.snd hNqc
      simp only [pt_smul_snd, Prod.snd_sub, Prod.snd_add] at hv2 hq2 ⊢
      linear_combination -N * hv2 - Δ * hq2
  have heq_alg : (N - 1) * αu * Δ + (-αv) * Δ = N * αu * (-αv) := by
    have hzero : det2 ((N * Δ) • (u - q)) ((N * Δ) • (v - q)) = 0 := by
      rw [det2_smul_left, det2_smul_right, hcol_uqv, mul_zero, mul_zero]
    have hzero' : ((N * αu) * (N * αv + (N - 1) * Δ) - (-Δ) * (-N * αv)) * Δ = 0 := by
      simpa only [hvec1, hvec2, det2_linear_comb] using hzero
    have hfac : N * Δ * ((N - 1) * αu * Δ + (-αv) * Δ - N * αu * (-αv)) = 0 := by
      linear_combination hzero'
    rcases mul_eq_zero.mp hfac with hNΔ | hlin
    · exact (mul_ne_zero (by omega) hΔ hNΔ).elim
    · linarith
  have harith : αu.natAbs < (N * Δ).natAbs ∨ ((N - 1) * αv).natAbs < (N * Δ).natAbs := by
    rcases lt_or_gt_of_ne hΔ with hΔ_neg | hΔ_pos
    · have hres := claim1_arith hN2 (show 0 < -Δ by omega) (neg_ne_zero.mpr hαu0) hαv0
        (by linear_combination heq_alg)
      simpa [Int.natAbs_neg, mul_neg] using hres
    · have hres := claim1_arith hN2 hΔ_pos hαu0 (neg_ne_zero.mpr hαv0) heq_alg
      simpa [mul_neg, Int.natAbs_neg] using hres
  rcases harith with hu_lt | hv_lt
  · have harea_pos' : 0 < area2 a u q := by
      rw [area2_pos_iff]
      intro h0
      rw [h0, mul_zero] at hdet_uq
      exact hαu0 hdet_uq.symm
    have hmul : N.natAbs * area2 a u q = αu.natAbs := by
      rw [area2, ← Int.natAbs_mul, hdet_uq]
    have hmul_rhs : N.natAbs * area2 a b c = (N * Δ).natAbs := by
      rw [area2, ← Int.natAbs_mul]
    have hlt' : area2 a u q < area2 a b c := by
      have : N.natAbs * area2 a u q < N.natAbs * area2 a b c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hle' := hmin e₁ e₂ e₄ a u q ⟨he₁, he₂, he₄, ha₁, ha₂, hu₂, hu₄, hq₁, hq₄, harea_pos'⟩
    omega
  · have harea_pos' : 0 < area2 c v q := by
      rw [area2_pos_iff]
      intro h0
      rw [h0, mul_zero] at hdet_vq
      exact hαv0 ((mul_eq_zero.mp hdet_vq.symm).resolve_left (by omega))
    have hmul : N.natAbs * area2 c v q = ((N - 1) * αv).natAbs := by
      rw [area2, ← Int.natAbs_mul, hdet_vq]
    have hmul_rhs : N.natAbs * area2 a b c = (N * Δ).natAbs := by
      rw [area2, ← Int.natAbs_mul]
    have hlt' : area2 c v q < area2 a b c := by
      have : N.natAbs * area2 c v q < N.natAbs * area2 a b c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hle' := hmin e₁ e₃ e₄ c v q ⟨he₁, he₃, he₄, hc₁, hc₃, hv₃, hv₄, hq₁, hq₄, harea_pos'⟩
    omega

private lemma mk_tri_grid {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {kmin : ℕ} (hmin : ∀ e₁' e₂' e₃' : Finset Pt, ∀ a' b' c' : Pt,
      IsTriangle E e₁' e₂' e₃' a' b' c' → kmin ≤ area2 a' b' c')
    {e₁ e₂ e₃ : Finset Pt} {a b c : Pt}
    (htri : IsTriangle E e₁ e₂ e₃ a b c) (harea_m : area2 a b c = kmin) :
    ∃ g : TriGrid r E, area2 g.a g.b g.c = kmin := by
  rcases htri with ⟨he₁, he₂, he₃, ha₁, ha₂, hb₂, hb₃, hc₁, hc₃, harea⟩
  have htri' : IsTriangle E e₁ e₂ e₃ a b c := ⟨he₁, he₂, he₃, ha₁, ha₂, hb₂, hb₃, hc₁, hc₃, harea⟩
  have hside1 : ∃ k₀ : ℤ, k₀ ≤ 0 ∧ 1 < k₀ + (r : ℤ) ∧
      ∀ z : Pt, z ∈ e₁ ↔ ∃ k : ℤ, k₀ ≤ k ∧ k < k₀ + (r : ℤ) ∧ z = a + k • (c - a) := by
    rcases ctx.hseg e₁ he₁ with ⟨p₁, d₁, hd₁, he₁_eq⟩
    rcases Finset.mem_image.mp (he₁_eq ▸ ha₁) with ⟨ia, hia, ha_eq⟩
    rcases Finset.mem_image.mp (he₁_eq ▸ hc₁) with ⟨ic, hic, hc_eq⟩
    rw [Finset.mem_range] at hia hic
    exact (adjacent_seg_coords hd₁ he₁_eq hia hic ha_eq.symm hc_eq.symm
      (claim1_adjacent ctx hmin htri' harea_m he₁_eq hia hic ha_eq.symm hc_eq.symm)).2
  have hside2 : ∃ m₀ : ℤ, m₀ ≤ 0 ∧ 1 < m₀ + (r : ℤ) ∧
      ∀ z : Pt, z ∈ e₂ ↔ ∃ m : ℤ, m₀ ≤ m ∧ m < m₀ + (r : ℤ) ∧ z = a + m • (b - a) := by
    rcases ctx.hseg e₂ he₂ with ⟨p₂, d₂, hd₂, he₂_eq⟩
    rcases Finset.mem_image.mp (he₂_eq ▸ ha₂) with ⟨ia, hia, ha_eq⟩
    rcases Finset.mem_image.mp (he₂_eq ▸ hb₂) with ⟨ib, hib, hb_eq⟩
    rw [Finset.mem_range] at hia hib
    have harea_sw : area2 a c b = kmin := by rw [area2_perm_acb]; exact harea_m
    exact (adjacent_seg_coords hd₂ he₂_eq hia hib ha_eq.symm hb_eq.symm
      (claim1_adjacent ctx hmin (isTriangle_swap12 htri') harea_sw he₂_eq hia hib ha_eq.symm hb_eq.symm)).2
  have hside3 : ∃ s₀ : ℤ, s₀ ≤ 0 ∧ 1 < s₀ + (r : ℤ) ∧
      ∀ z : Pt, z ∈ e₃ ↔ ∃ s : ℤ, s₀ ≤ s ∧ s < s₀ + (r : ℤ) ∧ z = a + (1 - s) • (c - a) + s • (b - a) := by
    rcases ctx.hseg e₃ he₃ with ⟨p₃, d₃, hd₃, he₃_eq⟩
    rcases Finset.mem_image.mp (he₃_eq ▸ hc₃) with ⟨ic, hic, hc_eq⟩
    rcases Finset.mem_image.mp (he₃_eq ▸ hb₃) with ⟨ib, hib, hb_eq⟩
    rw [Finset.mem_range] at hic hib
    have harea_rot : area2 c a b = kmin := by rw [area2_perm_bca, area2_perm_bca]; exact harea_m
    rcases (adjacent_seg_coords hd₃ he₃_eq hic hib hc_eq.symm hb_eq.symm
      (claim1_adjacent ctx hmin (isTriangle_rot htri') harea_rot he₃_eq hic hib hc_eq.symm hb_eq.symm)).2 with
      ⟨s₀, hs₀, hs₁, hiff⟩
    refine ⟨s₀, hs₀, hs₁, fun z => ?_⟩
    rw [hiff z]
    constructor <;> rintro ⟨s, hs_lo, hs_hi, rfl⟩ <;> refine ⟨s, hs_lo, hs_hi, ?_⟩
    · ext <;> simp <;> ring
    · ext <;> simp <;> ring
  rcases hside1 with ⟨k₀, hk₀, hk₁, he₁_iff⟩
  rcases hside2 with ⟨m₀, hm₀, hm₁, he₂_iff⟩
  rcases hside3 with ⟨s₀, hs₀, hs₁, he₃_iff⟩
  exact ⟨⟨e₁, e₂, e₃, a, b, c, htri', k₀, m₀, s₀, hk₀, hk₁, hm₀, hm₁, hs₀, hs₁, he₁_iff, he₂_iff, he₃_iff⟩, harea_m⟩

private lemma col_kms {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    (g : TriGrid r E) {f : Finset Pt} {k m s : ℤ}
    (hk : (g.a + k • (g.c - g.a)) ∈ f) (hm : (g.a + m • (g.b - g.a)) ∈ f)
    (hs : (g.a + (1 - s) • (g.c - g.a) + s • (g.b - g.a)) ∈ f) (hf : f ∈ E) :
    m * (k + s - 1) = k * s := by
  rcases ctx.hseg f hf with ⟨pf, df, _, hf_eq⟩
  have hdet0 := det2_seg_points (hf_eq ▸ hk) (hf_eq ▸ hm) (hf_eq ▸ hs)
  have hΔ : det2 (g.c - g.a) (g.b - g.a) ≠ 0 := by
    have h := area2_pos_iff.mp g.tri.2.2.2.2.2.2.2.2.2
    rw [det2_swap]
    exact neg_ne_zero.mpr h
  have hid : det2 ((g.a + m • (g.b - g.a)) - (g.a + k • (g.c - g.a)))
      ((g.a + (1 - s) • (g.c - g.a) + s • (g.b - g.a)) - (g.a + k • (g.c - g.a))) =
      (m * (k + s - 1) - k * s) * det2 (g.c - g.a) (g.b - g.a) := by
    simp [det2]; ring
  rw [hid] at hdet0
  rcases mul_eq_zero.mp hdet0 with h0 | h0
  · linarith
  · exact (hΔ h0).elim

private lemma case_II_hit_step {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {kmin : ℕ} (hmin : ∀ e₁' e₂' e₃' : Finset Pt, ∀ a' b' c' : Pt,
      IsTriangle E e₁' e₂' e₃' a' b' c' → kmin ≤ area2 a' b' c')
    (g : TriGrid r E) (harea_eq : area2 g.a g.b g.c = kmin)
    (hk_neg : g.k₀ ≤ -1) (j : ℤ) (f₁ : Finset Pt)
    (hf₁ : f₁ ∈ E) (hf₁_e₁ : f₁ ≠ g.e₁)
    (hp₁_f₁ : (g.a + (-1 : ℤ) • (g.c - g.a)) ∈ f₁)
    (hq₁_e₂ : (g.a + (-(j + 1) : ℤ) • (g.b - g.a)) ∈ g.e₂)
    (hq₁_f₁ : (g.a + (-(j + 1) : ℤ) • (g.b - g.a)) ∈ f₁)
    (hj_range : j = 1 ∨ j = 2)
    (hj_min : j = 2 → ∀ f ∈ E, f ≠ g.e₁ → (g.a + (-1 : ℤ) • (g.c - g.a)) ∈ f →
      (g.a + (-2 : ℤ) • (g.b - g.a)) ∉ f) :
    False := by
  let u := g.c - g.a
  let v := g.b - g.a
  let q₁ := g.a + (-(j + 1) : ℤ) • v
  let q := g.a + (-j : ℤ) • v
  have htri := g.tri
  have hdist_pts := isTriangle_distinct_pts htri
  have hdist_edges := isTriangle_distinct_edges r ctx.hseg htri
  have hΔ : det2 v u ≠ 0 := area2_pos_iff.mp htri.2.2.2.2.2.2.2.2.2
  have huv : det2 u v ≠ 0 := by rw [det2_swap]; exact neg_ne_zero.mpr hΔ
  have hu0 : u ≠ 0 := fun h => hdist_pts.2.1 (sub_eq_zero.mp h).symm
  have hv0 : v ≠ 0 := fun h => hdist_pts.1 (sub_eq_zero.mp h).symm
  have hp₁_mem : g.a + (-1 : ℤ) • u ∈ g.e₁ :=
    (g.he₁_iff _).mpr ⟨-1, hk_neg, by linarith [g.hk₁], rfl⟩
  have hp₁_ne_a : g.a + (-1 : ℤ) • u ≠ g.a := by
    intro h
    have h0 : (-1 : ℤ) • u = (0 : ℤ) • u := by rw [zero_smul]; exact (add_eq_left.mp h)
    exact absurd (pt_zsmul_right_inj hu0 h0) (by omega)
  have hm_le : g.m₀ ≤ -(j + 1) := by
    rcases (g.he₂_iff q₁).mp hq₁_e₂ with ⟨m', hm0, _, hm_eq⟩
    have heq_smul : (-(j + 1) : ℤ) • v = m' • v := by
      ext
      · have := congrArg Prod.fst hm_eq; simp only [q₁, Prod.fst_add] at this; linarith
      · have := congrArg Prod.snd hm_eq; simp only [q₁, Prod.snd_add] at this; linarith
    rw [pt_zsmul_right_inj hv0 heq_smul]
    exact hm0
  have hq_e₂ : q ∈ g.e₂ :=
    (g.he₂_iff q).mpr ⟨-j, by omega, by rcases hj_range with rfl | rfl <;> linarith [g.hm₁], rfl⟩
  have hq_ne_a : q ≠ g.a := by
    intro h
    have h0 : (-j : ℤ) • v = (0 : ℤ) • v := by rw [zero_smul]; exact add_eq_left.mp h
    have := pt_zsmul_right_inj hv0 h0
    rcases hj_range with rfl | rfl <;> omega
  have hq_ne_q₁ : q ≠ q₁ := by
    intro h
    have h0 : (-j : ℤ) • v = (-(j + 1) : ℤ) • v := by
      ext
      · have := congrArg Prod.fst h; simp only [q, q₁, Prod.fst_add] at this; linarith
      · have := congrArg Prod.snd h; simp only [q, q₁, Prod.snd_add] at this; linarith
    have := pt_zsmul_right_inj hv0 h0
    omega
  have hp₁_ne_q₁ : g.a + (-1 : ℤ) • u ≠ q₁ := by
    intro h
    have heq_uv : (-1 : ℤ) • u + (0 : ℤ) • v = (0 : ℤ) • u + (-(j + 1) : ℤ) • v := by
      ext
      · have := congrArg Prod.fst h; simp only [q₁, Prod.fst_add, pt_smul_fst] at this ⊢; linarith
      · have := congrArg Prod.snd h; simp only [q₁, Prod.snd_add, pt_smul_snd] at this ⊢; linarith
    exact absurd (pt_basis_repr_unique huv heq_uv).1 (by omega)
  have hf₁_e₂ : f₁ ≠ g.e₂ := by
    rintro rfl
    exact hp₁_ne_a (inter_sub ctx htri.1 htri.2.1 hdist_edges.1 hp₁_mem htri.2.2.2.1 hp₁_f₁ htri.2.2.2.2.1)
  rcases ctx.hiso g.e₂ htri.2.1 q hq_e₂ with ⟨f', hf', hf'_e₂, hq_f'⟩
  have hf'_e₁ : f' ≠ g.e₁ := by
    rintro rfl
    exact hq_ne_a (inter_sub ctx htri.1 htri.2.1 hdist_edges.1 hq_f' htri.2.2.2.1 hq_e₂ htri.2.2.2.2.1)
  have hf'_f₁ : f' ≠ f₁ := by
    rintro rfl
    exact hq_ne_q₁ (inter_sub ctx htri.2.1 hf₁ hf₁_e₂.symm hq_e₂ hq₁_e₂ hq_f' hq₁_f₁)
  rcases inter_pt ctx htri.1 hf' with ⟨x', hx'_e₁, hx'_f'⟩
  rcases (g.he₁_iff x').mp hx'_e₁ with ⟨k, _, _, hx'_eq⟩
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    have hxa : x' = g.a := by simpa using hx'_eq
    rw [hxa] at hx'_f'
    exact hq_ne_a (inter_sub ctx htri.2.1 hf' hf'_e₂.symm hq_e₂ htri.2.2.2.2.1 hq_f' hx'_f')
  have hk_ne_neg1 : k ≠ -1 := by
    intro hk_n1
    have hp₁_f' : g.a + (-1 : ℤ) • u ∈ f' := by
      have : x' = g.a + (-1 : ℤ) • u := by rw [hx'_eq, hk_n1]
      exact this ▸ hx'_f'
    rcases hj_range with rfl | rfl
    · have hqp₁_ne : q ≠ g.a + (-1 : ℤ) • u := by
        intro h
        have heq_uv : (0 : ℤ) • u + (-1 : ℤ) • v = (-1 : ℤ) • u + (0 : ℤ) • v := by
          ext
          · have := congrArg Prod.fst h; simp only [q, Prod.fst_add, pt_smul_fst] at this ⊢; linarith
          · have := congrArg Prod.snd h; simp only [q, Prod.snd_add, pt_smul_snd] at this ⊢; linarith
        exact absurd (pt_basis_repr_unique huv heq_uv).1 (by omega)
      have hf'_e₃ : f' = g.e₃ := by
        by_contra hf'_ne₃
        have hne0 := det_pts_ne ctx hf' htri.2.2.1 hf'_ne₃ hp₁_f' hq_f' hqp₁_ne.symm
          htri.2.2.2.2.2.2.2.2.1 htri.2.2.2.2.2.2.1 hdist_pts.2.2.symm
        apply hne0
        simp [q, u, v, det2]; ring
      have hq_e₃ : q ∈ g.e₃ := hf'_e₃ ▸ hq_f'
      rcases (g.he₃_iff q).mp hq_e₃ with ⟨s, _, _, hs_eq⟩
      have heq_uv : (0 : ℤ) • u + (-1 : ℤ) • v = (1 - s) • u + s • v := by
        ext
        · have := congrArg Prod.fst hs_eq; simp only [q, Prod.fst_add, pt_smul_fst] at this ⊢; linarith
        · have := congrArg Prod.snd hs_eq; simp only [q, Prod.snd_add, pt_smul_snd] at this ⊢; linarith
      have hs_pair := pt_basis_repr_unique huv heq_uv
      omega
    · exact hj_min rfl f' hf' hf'_e₁ hp₁_f' hq_f'
  rcases inter_pt ctx hf₁ hf' with ⟨w, hw_f₁, hw_f'⟩
  let Δ : ℤ := det2 v u
  let α : ℤ := det2 (w - g.a) v
  let β : ℤ := det2 u (w - g.a)
  have hcram : (-Δ) • (w - g.a) = α • u + β • v := by
    have h := cramer2 u v (w - g.a)
    have huv_eq : det2 u v = -Δ := det2_swap u v
    simpa [huv_eq, α, β] using h
  have hcol1 : det2 (q₁ - (g.a + (-1 : ℤ) • u)) (w - (g.a + (-1 : ℤ) • u)) = 0 :=
    col_in_seg ctx hf₁ hp₁_f₁ hq₁_f₁ hw_f₁
  have heq1_vec1 : q₁ - (g.a + (-1 : ℤ) • u) = (1 : ℤ) • u + (-(j + 1) : ℤ) • v := by
    ext <;> simp [q₁] <;> ring
  have heq1_vec2 : (-Δ) • (w - (g.a + (-1 : ℤ) • u)) = (α - Δ) • u + β • v := by
    ext
    · have hc1 := congrArg Prod.fst hcram; simp at hc1 ⊢; linarith
    · have hc2 := congrArg Prod.snd hcram; simp at hc2 ⊢; linarith
  have hlin1 : β + (j + 1) * (α - Δ) = 0 := by
    have h0 : det2 (q₁ - (g.a + (-1 : ℤ) • u)) ((-Δ) • (w - (g.a + (-1 : ℤ) • u))) = 0 := by
      rw [det2_smul_right, hcol1, mul_zero]
    rw [heq1_vec1, heq1_vec2, det2_linear_comb] at h0
    have huv_neg : det2 u v = -Δ := det2_swap u v
    rw [huv_neg] at h0
    have hfac : (-Δ) * (β + (j + 1) * (α - Δ)) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hΔ)
  have hcol2 : det2 (q - x') (w - x') = 0 :=
    col_in_seg ctx hf' hx'_f' hq_f' hw_f'
  have heq2_vec1 : q - x' = (-k) • u + (-j) • v := by
    rw [hx'_eq]
    ext <;> simp [q, u, v] <;> ring
  have heq2_vec2 : (-Δ) • (w - x') = (α + k * Δ) • u + β • v := by
    rw [hx'_eq]
    ext
    · have hc1 := congrArg Prod.fst hcram; simp only [u, v] at *; simp at hc1 ⊢; linarith
    · have hc2 := congrArg Prod.snd hcram; simp only [u, v] at *; simp at hc2 ⊢; linarith
  have hlin2 : j * (α + k * Δ) - k * β = 0 := by
    have h0 : det2 (q - x') ((-Δ) • (w - x')) = 0 := by
      rw [det2_smul_right, hcol2, mul_zero]
    rw [heq2_vec1, heq2_vec2, det2_linear_comb] at h0
    have huv_neg : det2 u v = -Δ := det2_swap u v
    rw [huv_neg] at h0
    have hfac : (-Δ) * (j * (α + k * Δ) - k * β) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hΔ)
  let M : ℤ := j + k * (j + 1)
  have hM_alpha : M * α = k * Δ := by
    linear_combination hlin2 + k * hlin1
  have hdet_wq : det2 (w - q₁) (q - q₁) = α := by
    have h1 : w - q₁ = (w - g.a) + (j + 1) • v := by
      ext <;> simp [q₁] <;> ring
    have h2 : q - q₁ = v := by
      ext <;> simp [q, q₁] <;> ring
    rw [h1, h2, det2_add_left, det2_smul_left, det2_self, mul_zero, add_zero]
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM_alpha
    exact mul_ne_zero hk_ne0 hΔ hM_alpha.symm
  have harea_new_pos : 0 < area2 q₁ w q := by
    rw [area2_pos_iff, hdet_wq]
    exact hα_ne0
  have hM_cmp : 0 < k.natAbs ∧ k.natAbs < M.natAbs := by
    rcases hj_range with rfl | rfl <;> change 0 < k.natAbs ∧ k.natAbs < (_ + k * _).natAbs <;> omega
  have hmul_eq : M.natAbs * area2 q₁ w q = k.natAbs * area2 g.a g.b g.c := by
    rw [area2, hdet_wq, area2, ← Int.natAbs_mul, ← Int.natAbs_mul, hM_alpha]
  have hlt_new : area2 q₁ w q < area2 g.a g.b g.c := by
    have hmul_lt : M.natAbs * area2 q₁ w q < M.natAbs * area2 g.a g.b g.c := by
      rw [hmul_eq]
      exact Nat.mul_lt_mul_of_pos_right hM_cmp.2 htri.2.2.2.2.2.2.2.2.2
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hle_min := hmin g.e₂ f₁ f' q₁ w q ⟨htri.2.1, hf₁, hf', hq₁_e₂, hq₁_f₁, hw_f₁, hw_f', hq_e₂, hq_f', harea_new_pos⟩
  omega

private lemma case_II_hit_contra {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {kmin : ℕ} (hmin : ∀ e₁' e₂' e₃' : Finset Pt, ∀ a' b' c' : Pt,
      IsTriangle E e₁' e₂' e₃' a' b' c' → kmin ≤ area2 a' b' c')
    (g : TriGrid r E) (harea_eq : area2 g.a g.b g.c = kmin)
    (hk_neg : g.k₀ ≤ -1)
    (hex_f1 : ∃ f₁ ∈ E, f₁ ≠ g.e₁ ∧ (g.a + (-1 : ℤ) • (g.c - g.a)) ∈ f₁ ∧
      (((g.a + (-2 : ℤ) • (g.b - g.a)) ∈ g.e₂ ∧ (g.a + (-2 : ℤ) • (g.b - g.a)) ∈ f₁) ∨
       ((g.a + (-3 : ℤ) • (g.b - g.a)) ∈ g.e₂ ∧ (g.a + (-3 : ℤ) • (g.b - g.a)) ∈ f₁))) :
    False := by
  let u := g.c - g.a
  let v := g.b - g.a
  have hv0 : v ≠ 0 := fun h => (isTriangle_distinct_pts g.tri).1 (sub_eq_zero.mp h).symm
  rcases hex_f1 with ⟨f₁, hf₁, hf₁_e₁, hp₁_f₁, hhits⟩
  by_cases hhit2 : ∃ f₂ ∈ E, f₂ ≠ g.e₁ ∧ (g.a + (-1 : ℤ) • u) ∈ f₂ ∧
      (g.a + (-2 : ℤ) • v) ∈ g.e₂ ∧ (g.a + (-2 : ℤ) • v) ∈ f₂
  · rcases hhit2 with ⟨f₂, hf₂, hf₂_e₁, hp₁_f₂, hq2_e₂, hq2_f₂⟩
    exact case_II_hit_step ctx hmin g harea_eq hk_neg 1 f₂ hf₂ hf₂_e₁ hp₁_f₂ hq2_e₂ hq2_f₂
      (Or.inl rfl) (fun h => by omega)
  · rcases hhits with ⟨hq2_e₂, hq2_f₁⟩ | ⟨hq3_e₂, hq3_f₁⟩
    · exact hhit2 ⟨f₁, hf₁, hf₁_e₁, hp₁_f₁, hq2_e₂, hq2_f₁⟩
    · refine case_II_hit_step ctx hmin g harea_eq hk_neg 2 f₁ hf₁ hf₁_e₁ hp₁_f₁ hq3_e₂ hq3_f₁
        (Or.inr rfl) ?_
      intro _ f hf hf_e₁ hp₁_f hq2_f
      apply hhit2
      refine ⟨f, hf, hf_e₁, hp₁_f, ?_, hq2_f⟩
      rcases (g.he₂_iff _).mp hq3_e₂ with ⟨m', hm0, _, hm_eq⟩
      have heq_smul : (-3 : ℤ) • v = m' • v := by
        ext
        · have := congrArg Prod.fst hm_eq; simp only [v, Prod.fst_add, Prod.fst_sub, pt_smul_fst] at this ⊢; linarith
        · have := congrArg Prod.snd hm_eq; simp only [v, Prod.snd_add, Prod.snd_sub, pt_smul_snd] at this ⊢; linarith
      have hm3 : g.m₀ ≤ -3 := by rw [pt_zsmul_right_inj hv0 heq_smul]; exact hm0
      exact (g.he₂_iff _).mpr ⟨-2, by omega, by linarith [g.hm₁], rfl⟩

private lemma case_II_contra {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {kmin : ℕ} (hmin : ∀ e₁' e₂' e₃' : Finset Pt, ∀ a' b' c' : Pt,
      IsTriangle E e₁' e₂' e₃' a' b' c' → kmin ≤ area2 a' b' c')
    (g : TriGrid r E) (harea_eq : area2 g.a g.b g.c = kmin)
    (hk_neg : g.k₀ ≤ -1) (hm_neg : g.m₀ ≤ -1) : False := by
  let u := g.c - g.a
  let v := g.b - g.a
  have htri := g.tri
  have hdist_pts := isTriangle_distinct_pts htri
  have hdist_edges := isTriangle_distinct_edges r ctx.hseg htri
  have hΔ : det2 v u ≠ 0 := area2_pos_iff.mp htri.2.2.2.2.2.2.2.2.2
  have huv : det2 u v ≠ 0 := by rw [det2_swap]; exact neg_ne_zero.mpr hΔ
  have hu0 : u ≠ 0 := fun h => hdist_pts.2.1 (sub_eq_zero.mp h).symm
  have hv0 : v ≠ 0 := fun h => hdist_pts.1 (sub_eq_zero.mp h).symm
  have hp₁_mem : g.a + (-1 : ℤ) • u ∈ g.e₁ :=
    (g.he₁_iff _).mpr ⟨-1, hk_neg, by linarith [g.hk₁], rfl⟩
  have hp₁_ne_a : g.a + (-1 : ℤ) • u ≠ g.a := by
    intro h
    have h0 : (-1 : ℤ) • u = (0 : ℤ) • u := by rw [zero_smul]; exact add_eq_left.mp h
    exact absurd (pt_zsmul_right_inj hu0 h0) (by omega)
  rcases ctx.hiso g.e₁ htri.1 _ hp₁_mem with ⟨f₁, hf₁, hf₁_e₁, hp₁_f₁⟩
  rcases inter_pt ctx htri.2.1 hf₁ with ⟨y₁, hy₁_e₂, hy₁_f₁⟩
  rcases inter_pt ctx htri.2.2.1 hf₁ with ⟨z₁, hz₁_e₃, hz₁_f₁⟩
  rcases (g.he₂_iff y₁).mp hy₁_e₂ with ⟨m₁, _, _, hy₁_eq⟩
  rcases (g.he₃_iff z₁).mp hz₁_e₃ with ⟨s₁, _, _, hz₁_eq⟩
  have hm₁_ne0 : m₁ ≠ 0 := by
    rintro rfl
    have hy_a : y₁ = g.a := by simpa using hy₁_eq
    rw [hy_a] at hy₁_f₁
    exact hp₁_ne_a (inter_sub ctx htri.1 hf₁ hf₁_e₁.symm hp₁_mem htri.2.2.2.1 hp₁_f₁ hy₁_f₁)
  have hm₁_eq : (m₁ + 1) * (2 - s₁) = 2 := by
    have hc := col_kms ctx g hp₁_f₁ (hy₁_eq ▸ hy₁_f₁) (hz₁_eq ▸ hz₁_f₁) hf₁
    linarith
  have hm₁_cases : m₁ = 1 ∨ m₁ = -2 ∨ m₁ = -3 := by
    rcases int_mul_eq_2_cases hm₁_eq with h1 | h2 | hn1 | hn2
    · exact absurd (by omega : m₁ = 0) hm₁_ne0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases hm₁_cases with hm₁_1 | hm₁_n2 | hm₁_n3
  · have hb_f₁ : g.b ∈ f₁ := by
      have : y₁ = g.b := by rw [hy₁_eq, hm₁_1]; simp
      exact this ▸ hy₁_f₁
    have hp₂_mem : g.a + (-1 : ℤ) • v ∈ g.e₂ :=
      (g.he₂_iff _).mpr ⟨-1, hm_neg, by linarith [g.hm₁], rfl⟩
    have hp₂_ne_a : g.a + (-1 : ℤ) • v ≠ g.a := by
      intro h
      have h0 : (-1 : ℤ) • v = (0 : ℤ) • v := by rw [zero_smul]; exact add_eq_left.mp h
      exact absurd (pt_zsmul_right_inj hv0 h0) (by omega)
    rcases ctx.hiso g.e₂ htri.2.1 _ hp₂_mem with ⟨f₂, hf₂, hf₂_e₂, hp₂_f₂⟩
    rcases inter_pt ctx htri.1 hf₂ with ⟨x₂, hx₂_e₁, hx₂_f₂⟩
    rcases inter_pt ctx htri.2.2.1 hf₂ with ⟨z₂, hz₂_e₃, hz₂_f₂⟩
    rcases (g.he₁_iff x₂).mp hx₂_e₁ with ⟨k₂, _, _, hx₂_eq⟩
    rcases (g.he₃_iff z₂).mp hz₂_e₃ with ⟨s₂, _, _, hz₂_eq⟩
    have hk₂_ne0 : k₂ ≠ 0 := by
      rintro rfl
      have hx_a : x₂ = g.a := by simpa using hx₂_eq
      rw [hx_a] at hx₂_f₂
      exact hp₂_ne_a (inter_sub ctx htri.2.1 hf₂ hf₂_e₂.symm hp₂_mem htri.2.2.2.2.1 hp₂_f₂ hx₂_f₂)
    have hk₂_eq : (k₂ + 1) * (s₂ + 1) = 2 := by
      have hc := col_kms ctx g (hx₂_eq ▸ hx₂_f₂) hp₂_f₂ (hz₂_eq ▸ hz₂_f₂) hf₂
      linarith
    have hk₂_cases : k₂ = 1 ∨ k₂ = -2 ∨ k₂ = -3 := by
      rcases int_mul_eq_2_cases hk₂_eq with h1 | h2 | hn1 | hn2
      · exact absurd (by omega : k₂ = 0) hk₂_ne0
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    rcases hk₂_cases with hk₂_1 | hk₂_n2 | hk₂_n3
    · have hc_f₂ : g.c ∈ f₂ := by
        have : x₂ = g.c := by rw [hx₂_eq, hk₂_1]; simp
        exact this ▸ hx₂_f₂
      have hp₁_ne_b : g.a + (-1 : ℤ) • u ≠ g.b := by
        intro h
        have heq_uv : (-1 : ℤ) • u + (0 : ℤ) • v = (0 : ℤ) • u + (1 : ℤ) • v := by
          ext
          · have := congrArg Prod.fst h; simp only [u, v, Prod.fst_add, Prod.fst_sub, pt_smul_fst] at this ⊢; linarith
          · have := congrArg Prod.snd h; simp only [u, v, Prod.snd_add, Prod.snd_sub, pt_smul_snd] at this ⊢; linarith
        exact absurd (pt_basis_repr_unique huv heq_uv).1 (by omega)
      have hp₂_ne_c : g.a + (-1 : ℤ) • v ≠ g.c := by
        intro h
        have heq_uv : (0 : ℤ) • u + (-1 : ℤ) • v = (1 : ℤ) • u + (0 : ℤ) • v := by
          ext
          · have := congrArg Prod.fst h; simp only [u, v, Prod.fst_add, Prod.fst_sub, pt_smul_fst] at this ⊢; linarith
          · have := congrArg Prod.snd h; simp only [u, v, Prod.snd_add, Prod.snd_sub, pt_smul_snd] at this ⊢; linarith
        exact absurd (pt_basis_repr_unique huv heq_uv).1 (by omega)
      have hf₁_ne_f₂ : f₁ ≠ f₂ := by
        rintro rfl
        have hdet0 := col_in_seg ctx hf₁ hp₁_f₁ hb_f₁ hp₂_f₂
        have hval : det2 (g.b - (g.a + (-1 : ℤ) • u)) (g.a + (-1 : ℤ) • v - (g.a + (-1 : ℤ) • u)) = 2 * det2 v u := by
          simp [u, v, det2]; ring
        rw [hval] at hdet0
        exact hΔ ((mul_eq_zero.mp hdet0).resolve_left (by omega))
      have hpar := det_pts_ne ctx hf₁ hf₂ hf₁_ne_f₂ hp₁_f₁ hb_f₁ hp₁_ne_b hp₂_f₂ hc_f₂ hp₂_ne_c
      apply hpar
      simp [u, v, det2]; ring
    · let gsw := triGridSwap12 g
      have harea_sw : area2 gsw.a gsw.b gsw.c = kmin := by
        dsimp [gsw, triGridSwap12]
        rw [area2_perm_acb]
        exact harea_eq
      have hm_e₂ : gsw.a + (-2 : ℤ) • (gsw.b - gsw.a) ∈ gsw.e₂ := by
        dsimp [gsw, triGridSwap12]; rw [← hk₂_n2, ← hx₂_eq]; exact hx₂_e₁
      have hm_f₂ : gsw.a + (-2 : ℤ) • (gsw.b - gsw.a) ∈ f₂ := by
        dsimp [gsw, triGridSwap12]; rw [← hk₂_n2, ← hx₂_eq]; exact hx₂_f₂
      exact case_II_hit_contra ctx hmin gsw harea_sw hm_neg ⟨f₂, hf₂, hf₂_e₂, hp₂_f₂, Or.inl ⟨hm_e₂, hm_f₂⟩⟩
    · let gsw := triGridSwap12 g
      have harea_sw : area2 gsw.a gsw.b gsw.c = kmin := by
        dsimp [gsw, triGridSwap12]
        rw [area2_perm_acb]
        exact harea_eq
      have hm_e₂ : gsw.a + (-3 : ℤ) • (gsw.b - gsw.a) ∈ gsw.e₂ := by
        dsimp [gsw, triGridSwap12]; rw [← hk₂_n3, ← hx₂_eq]; exact hx₂_e₁
      have hm_f₂ : gsw.a + (-3 : ℤ) • (gsw.b - gsw.a) ∈ f₂ := by
        dsimp [gsw, triGridSwap12]; rw [← hk₂_n3, ← hx₂_eq]; exact hx₂_f₂
      exact case_II_hit_contra ctx hmin gsw harea_sw hm_neg ⟨f₂, hf₂, hf₂_e₂, hp₂_f₂, Or.inr ⟨hm_e₂, hm_f₂⟩⟩
  · refine case_II_hit_contra ctx hmin g harea_eq hk_neg ⟨f₁, hf₁, hf₁_e₁, hp₁_f₁, Or.inl ⟨?_, ?_⟩⟩
    · rw [← hm₁_n2, ← hy₁_eq]; exact hy₁_e₂
    · rw [← hm₁_n2, ← hy₁_eq]; exact hy₁_f₁
  · refine case_II_hit_contra ctx hmin g harea_eq hk_neg ⟨f₁, hf₁, hf₁_e₁, hp₁_f₁, Or.inr ⟨?_, ?_⟩⟩
    · rw [← hm₁_n3, ← hy₁_eq]; exact hy₁_e₂
    · rw [← hm₁_n3, ← hy₁_eq]; exact hy₁_f₁

private lemma case_I_core_contra {r : ℕ} {E : Finset (Finset Pt)} (ctx : SegCtx r E)
    {kmin : ℕ} (hmin : ∀ e₁' e₂' e₃' : Finset Pt, ∀ a' b' c' : Pt,
      IsTriangle E e₁' e₂' e₃' a' b' c' → kmin ≤ area2 a' b' c')
    (g : TriGrid r E) (harea_eq : area2 g.a g.b g.c = kmin)
    (hk_neg : g.k₀ ≤ -1) (hk_hi : g.k₀ + (r : ℤ) ≤ 2)
    (hm_lo : 0 ≤ g.m₀) (hs_neg : g.s₀ ≤ -1) (hs_hi : g.s₀ + (r : ℤ) ≤ 2) : False := by
  let u := g.c - g.a
  let v := g.b - g.a
  have htri := g.tri
  have hdist_pts := isTriangle_distinct_pts htri
  have hΔ : det2 v u ≠ 0 := area2_pos_iff.mp htri.2.2.2.2.2.2.2.2.2
  have huv : det2 u v ≠ 0 := by rw [det2_swap]; exact neg_ne_zero.mpr hΔ
  have hu0 : u ≠ 0 := fun h => hdist_pts.2.1 (sub_eq_zero.mp h).symm
  have hp₁_mem : g.a + (-1 : ℤ) • u ∈ g.e₁ :=
    (g.he₁_iff _).mpr ⟨-1, hk_neg, by linarith [g.hk₁], rfl⟩
  have hp₁_ne_a : g.a + (-1 : ℤ) • u ≠ g.a := by
    intro h
    have h0 : (-1 : ℤ) • u = (0 : ℤ) • u := by rw [zero_smul]; exact add_eq_left.mp h
    exact absurd (pt_zsmul_right_inj hu0 h0) (by omega)
  rcases ctx.hiso g.e₁ htri.1 _ hp₁_mem with ⟨f₁, hf₁, hf₁_e₁, hp₁_f₁⟩
  rcases inter_pt ctx htri.2.1 hf₁ with ⟨y₁, hy₁_e₂, hy₁_f₁⟩
  rcases inter_pt ctx htri.2.2.1 hf₁ with ⟨z₁, hz₁_e₃, hz₁_f₁⟩
  rcases (g.he₂_iff y₁).mp hy₁_e₂ with ⟨m₁, hm1_lo, _, hy₁_eq⟩
  rcases (g.he₃_iff z₁).mp hz₁_e₃ with ⟨s₁, _, hs1_hi, hz₁_eq⟩
  have hm₁_ne0 : m₁ ≠ 0 := by
    rintro rfl
    have hy_a : y₁ = g.a := by simpa using hy₁_eq
    rw [hy_a] at hy₁_f₁
    exact hp₁_ne_a (inter_sub ctx htri.1 hf₁ hf₁_e₁.symm hp₁_mem htri.2.2.2.1 hp₁_f₁ hy₁_f₁)
  have hm₁_ge1 : 1 ≤ m₁ := by omega
  have hs₁_le1 : s₁ ≤ 1 := by omega
  have heq_f1 : (m₁ + 1) * (2 - s₁) = 2 := by
    have hc := col_kms ctx g hp₁_f₁ (hy₁_eq ▸ hy₁_f₁) (hz₁_eq ▸ hz₁_f₁) hf₁
    linarith
  have hm₁_1 : m₁ = 1 := by
    have := (int_mul_eq_2_of_ge2 (by omega) (by omega) heq_f1).1
    omega
  have hb_f₁ : g.b ∈ f₁ := by
    have : y₁ = g.b := by rw [hy₁_eq, hm₁_1]; simp
    exact this ▸ hy₁_f₁
  let p₃ := g.a + (1 - (-1 : ℤ)) • u + (-1 : ℤ) • v
  have hp₃_mem : p₃ ∈ g.e₃ :=
    (g.he₃_iff p₃).mpr ⟨-1, hs_neg, by linarith [g.hs₁], rfl⟩
  have hp₃_ne_c : p₃ ≠ g.c := by
    intro h
    have heq_uv : (2 : ℤ) • u + (-1 : ℤ) • v = (1 : ℤ) • u + (0 : ℤ) • v := by
      ext
      · have := congrArg Prod.fst h; simp only [p₃, u, v, Prod.fst_add, Prod.fst_sub, pt_smul_fst] at this ⊢; linarith
      · have := congrArg Prod.snd h; simp only [p₃, u, v, Prod.snd_add, Prod.snd_sub, pt_smul_snd] at this ⊢; linarith
    exact absurd (pt_basis_repr_unique huv heq_uv).1 (by omega)
  rcases ctx.hiso g.e₃ htri.2.2.1 p₃ hp₃_mem with ⟨f₃, hf₃, hf₃_e₃, hp₃_f₃⟩
  rcases inter_pt ctx htri.1 hf₃ with ⟨x₃, hx₃_e₁, hx₃_f₃⟩
  rcases inter_pt ctx htri.2.1 hf₃ with ⟨y₃, hy₃_e₂, hy₃_f₃⟩
  rcases (g.he₁_iff x₃).mp hx₃_e₁ with ⟨k₃, _, hk3_hi, hx₃_eq⟩
  rcases (g.he₂_iff y₃).mp hy₃_e₂ with ⟨m₃, hm3_lo, _, hy₃_eq⟩
  have hk₃_ne1 : k₃ ≠ 1 := by
    intro hkx
    have hx_c : x₃ = g.c := by rw [hx₃_eq, hkx]; simp
    rw [hx_c] at hx₃_f₃
    exact hp₃_ne_c (inter_sub ctx htri.2.2.1 hf₃ hf₃_e₃.symm hp₃_mem htri.2.2.2.2.2.2.2.2.1 hp₃_f₃ hx₃_f₃)
  have hk₃_le0 : k₃ ≤ 0 := by omega
  have hm₃_ge0 : 0 ≤ m₃ := by omega
  have heq_f3 : (2 - k₃) * (m₃ + 1) = 2 := by
    have hc := col_kms ctx g (hx₃_eq ▸ hx₃_f₃) (hy₃_eq ▸ hy₃_f₃) hp₃_f₃ hf₃
    linarith
  have hk₃_0 : k₃ = 0 := by
    have := (int_mul_eq_2_of_ge2 (by omega) (by omega) heq_f3).1
    omega
  have ha_f₃ : g.a ∈ f₃ := by
    have : x₃ = g.a := by rw [hx₃_eq, hk₃_0]; simp
    exact this ▸ hx₃_f₃
  have hp₁_ne_b : g.a + (-1 : ℤ) • u ≠ g.b := by
    intro h
    have heq_uv : (-1 : ℤ) • u + (0 : ℤ) • v = (0 : ℤ) • u + (1 : ℤ) • v := by
      ext
      · have := congrArg Prod.fst h; simp only [u, v, Prod.fst_add, Prod.fst_sub, pt_smul_fst] at this ⊢; linarith
      · have := congrArg Prod.snd h; simp only [u, v, Prod.snd_add, Prod.snd_sub, pt_smul_snd] at this ⊢; linarith
    exact absurd (pt_basis_repr_unique huv heq_uv).1 (by omega)
  have ha_ne_p₃ : g.a ≠ p₃ := by
    intro h
    have heq_uv : (0 : ℤ) • u + (0 : ℤ) • v = (2 : ℤ) • u + (-1 : ℤ) • v := by
      ext
      · have := congrArg Prod.fst h; simp only [p₃, Prod.fst_add, pt_smul_fst] at this ⊢; linarith
      · have := congrArg Prod.snd h; simp only [p₃, Prod.snd_add, pt_smul_snd] at this ⊢; linarith
    exact absurd (pt_basis_repr_unique huv heq_uv).1 (by omega)
  have hf₁_ne_f₃ : f₁ ≠ f₃ := by
    rintro rfl
    have hdet0 := col_in_seg ctx hf₁ hp₁_f₁ hb_f₁ hp₃_f₃
    have hval : det2 (g.b - (g.a + (-1 : ℤ) • u)) (p₃ - (g.a + (-1 : ℤ) • u)) = 4 * det2 v u := by
      simp [p₃, u, v, det2]; ring
    rw [hval] at hdet0
    exact hΔ ((mul_eq_zero.mp hdet0).resolve_left (by omega))
  rcases inter_pt ctx hf₁ hf₃ with ⟨q, hq_f₁, hq_f₃⟩
  let Δ : ℤ := det2 v u
  let α : ℤ := det2 (q - g.a) v
  let β : ℤ := det2 u (q - g.a)
  have hcram : (-Δ) • (q - g.a) = α • u + β • v := by
    have h := cramer2 u v (q - g.a)
    have huv_eq : det2 u v = -Δ := det2_swap u v
    simpa [huv_eq, α, β] using h
  have hcol_q1 : det2 (g.b - (g.a + (-1 : ℤ) • u)) (q - (g.a + (-1 : ℤ) • u)) = 0 :=
    col_in_seg ctx hf₁ hp₁_f₁ hb_f₁ hq_f₁
  have hvec1a : g.b - (g.a + (-1 : ℤ) • u) = (1 : ℤ) • u + (1 : ℤ) • v := by
    ext <;> simp [u, v] <;> ring
  have hvec1b : (-Δ) • (q - (g.a + (-1 : ℤ) • u)) = (α - Δ) • u + β • v := by
    ext
    · have hc1 := congrArg Prod.fst hcram; simp at hc1 ⊢; linarith
    · have hc2 := congrArg Prod.snd hcram; simp at hc2 ⊢; linarith
  have hlin1 : β = α - Δ := by
    have h0 : det2 (g.b - (g.a + (-1 : ℤ) • u)) ((-Δ) • (q - (g.a + (-1 : ℤ) • u))) = 0 := by
      rw [det2_smul_right, hcol_q1, mul_zero]
    rw [hvec1a, hvec1b, det2_linear_comb] at h0
    have huv_neg : det2 u v = -Δ := det2_swap u v
    rw [huv_neg] at h0
    have hfac : (-Δ) * (β - (α - Δ)) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hΔ)]
  have hcol_q3 : det2 (p₃ - g.a) (q - g.a) = 0 :=
    col_in_seg ctx hf₃ ha_f₃ hp₃_f₃ hq_f₃
  have hvec3a : p₃ - g.a = (2 : ℤ) • u + (-1 : ℤ) • v := by
    ext <;> simp [p₃] <;> ring
  have hlin3 : α = -2 * β := by
    have h0 : det2 (p₃ - g.a) ((-Δ) • (q - g.a)) = 0 := by
      rw [det2_smul_right, hcol_q3, mul_zero]
    rw [hvec3a, hcram, det2_linear_comb] at h0
    have huv_neg : det2 u v = -Δ := det2_swap u v
    rw [huv_neg] at h0
    have hfac : (-Δ) * (2 * β + α) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hΔ)]
  have h3beta : -3 * β = Δ := by linarith
  have hdet_new : det2 (q - (g.a + (-1 : ℤ) • u)) (g.a - (g.a + (-1 : ℤ) • u)) = -β := by
    have hp_sub1 : q - (g.a + (-1 : ℤ) • u) = (q - g.a) + u := by
      ext <;> simp <;> ring
    have hp_sub2 : g.a - (g.a + (-1 : ℤ) • u) = u := by
      ext <;> simp <;> ring
    rw [hp_sub1, hp_sub2, det2_add_left, det2_self, add_zero, det2_swap]
  have harea_new_pos : 0 < area2 (g.a + (-1 : ℤ) • u) q g.a := by
    rw [area2_pos_iff, hdet_new]
    intro h0
    exact hΔ (by linarith)
  have harea_triple : 3 * area2 (g.a + (-1 : ℤ) • u) q g.a = area2 g.a g.b g.c := by
    rw [area2, hdet_new, area2]
    change (3 : ℤ).natAbs * (-β).natAbs = Δ.natAbs
    rw [← Int.natAbs_mul, ← h3beta]
    congr 1; ring
  have hle_min := hmin g.e₁ f₁ f₃ (g.a + (-1 : ℤ) • u) q g.a
    ⟨htri.1, hf₁, hf₃, hp₁_mem, hp₁_f₁, hq_f₁, hq_f₃, htri.2.2.2.1, ha_f₃, harea_new_pos⟩
  omega

end Arxiv180704826R1H3

theorem OMA.solution : OMA.R_arxiv_1807_04826_R1.H3 := by
  intro r E hr3 hseg hne hint huniq
  classical
  have hseg_unfold : ∀ e ∈ E, ∃ p d : Pt, Int.gcd d.1 d.2 = 1 ∧ e = seg r p d := hseg
  by_cases hcommon : ∃ v : Pt, ∀ e ∈ E, v ∈ e
  · rcases hcommon with ⟨v, hv⟩
    have hcov : ∀ e ∈ E, ∃ w ∈ ({v} : Finset Pt), w ∈ e :=
      fun e he => ⟨v, Finset.mem_singleton_self v, hv e he⟩
    have htau : OMA.S_arxiv_1807_04826.tau E ≤ ({v} : Finset Pt).card :=
      OMA.R_arxiv_1807_04826_R1.tau_le_cover hcov
    have hcard : ({v} : Finset Pt).card = 1 := Finset.card_singleton v
    omega
  push Not at hcommon
  by_cases hiso : ∃ e ∈ E, ∃ v ∈ e, ∀ f ∈ E, f ≠ e → v ∉ f
  · rcases hiso with ⟨e, he, v, hv, hviso⟩
    let T : Finset Pt := e.erase v
    have hcard_e : e.card = r := by
      rcases hseg_unfold e he with ⟨p, d, hd, rfl⟩
      exact OMA.R_arxiv_1807_04826_R1.segment_card r p d (OMA.R_arxiv_1807_04826_R1.primitive_ne_zero hd)
    have hcard_T : T.card = r - 1 := by
      rw [Finset.card_erase_of_mem hv, hcard_e]
    have hcov : ∀ f ∈ E, ∃ w ∈ T, w ∈ f := by
      intro f hf
      by_cases hfe : f = e
      · subst hfe
        have hpos : 0 < T.card := by omega
        rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
        exact ⟨w, hw, Finset.mem_of_mem_erase hw⟩
      · rcases Finset.not_disjoint_iff.mp (hint e he f hf) with ⟨w, hwe, hwf⟩
        have hwv : w ≠ v := by
          rintro rfl
          exact hviso f hf hfe hwf
        exact ⟨w, Finset.mem_erase.mpr ⟨hwv, hwe⟩, hwf⟩
    have htau : OMA.S_arxiv_1807_04826.tau E ≤ T.card :=
      OMA.R_arxiv_1807_04826_R1.tau_le_cover hcov
    omega
  push Not at hiso
  let ctx : SegCtx r E := ⟨hseg, hint, huniq, hiso⟩
  have hex_tri : ∃ k : ℕ, 0 < k ∧ ∃ e₁ e₂ e₃ : Finset Pt, ∃ a b c : Pt,
      IsTriangle E e₁ e₂ e₃ a b c ∧ area2 a b c = k := by
    rcases hne with ⟨e₁, he₁⟩
    rcases hseg_unfold e₁ he₁ with ⟨p₁, d₁, _, he₁_eq⟩
    have ha₀_mem : p₁ ∈ e₁ := by
      rw [he₁_eq]
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp
    rcases hiso e₁ he₁ p₁ ha₀_mem with ⟨e₂, he₂, he₂₁, ha₀_e₂⟩
    rcases hcommon p₁ with ⟨e₃, he₃, ha₀_not⟩
    have he₃₁ : e₃ ≠ e₁ := by rintro rfl; exact ha₀_not ha₀_mem
    have he₃₂ : e₃ ≠ e₂ := by rintro rfl; exact ha₀_not ha₀_e₂
    rcases inter_pt ctx he₂ he₃ with ⟨b, hb₂, hb₃⟩
    rcases inter_pt ctx he₁ he₃ with ⟨c, hc₁, hc₃⟩
    have hbp : b ≠ p₁ := by rintro rfl; exact ha₀_not hb₃
    have hcp : c ≠ p₁ := by rintro rfl; exact ha₀_not hc₃
    have hdet0 : det2 (b - p₁) (c - p₁) ≠ 0 :=
      det_pts_ne ctx he₂ he₁ he₂₁ ha₀_e₂ hb₂ hbp.symm ha₀_mem hc₁ hcp.symm
    have harea_pos : 0 < area2 p₁ b c := area2_pos_iff.mpr hdet0
    exact ⟨area2 p₁ b c, harea_pos, e₁, e₂, e₃, p₁, b, c,
      ⟨he₁, he₂, he₃, ha₀_mem, ha₀_e₂, hb₂, hb₃, hc₁, hc₃, harea_pos⟩, rfl⟩
  let kmin := Nat.find hex_tri
  have hkmin_spec := Nat.find_spec hex_tri
  rcases hkmin_spec with ⟨_, e₁_m, e₂_m, e₃_m, a_m, b_m, c_m, htri_m, harea_m⟩
  have hmin : ∀ e₁' e₂' e₃' : Finset Pt, ∀ a' b' c' : Pt,
      IsTriangle E e₁' e₂' e₃' a' b' c' → kmin ≤ area2 a' b' c' := by
    intro e₁' e₂' e₃' a' b' c' htri'
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex_tri hlt ⟨htri'.2.2.2.2.2.2.2.2.2, e₁', e₂', e₃', a', b', c', htri', rfl⟩
  rcases mk_tri_grid ctx hmin htri_m harea_m with ⟨g0, harea_g0⟩
  by_cases hc1 : g0.k₀ ≤ -1 ∧ g0.m₀ ≤ -1
  · exact False.elim (case_II_contra ctx hmin g0 harea_g0 hc1.1 hc1.2)
  by_cases hc2 : 2 < g0.k₀ + (r : ℤ) ∧ g0.s₀ ≤ -1
  · let g1 := triGridRot g0
    have harea1 : area2 g1.a g1.b g1.c = kmin := by
      dsimp [g1, triGridRot]
      rw [area2_perm_bca, area2_perm_bca]
      exact harea_g0
    exact False.elim (case_II_contra ctx hmin g1 harea1 hc2.2 (by dsimp [g1, triGridRot]; omega))
  by_cases hc3 : 2 < g0.m₀ + (r : ℤ) ∧ 2 < g0.s₀ + (r : ℤ)
  · let g2 := triGridRot (triGridRot g0)
    have harea2 : area2 g2.a g2.b g2.c = kmin := by
      dsimp [g2, triGridRot]
      rw [area2_perm_bca, area2_perm_bca, area2_perm_bca, area2_perm_bca]
      exact harea_g0
    exact False.elim (case_II_contra ctx hmin g2 harea2
      (by dsimp [g2, triGridRot]; omega) (by dsimp [g2, triGridRot]; omega))
  exfalso
  by_cases hk_neg : g0.k₀ ≤ -1
  · have hm_not : ¬ (g0.m₀ ≤ -1) := fun h => hc1 ⟨hk_neg, h⟩
    have hm_lo : 0 ≤ g0.m₀ := by omega
    have hm_gt2 : 2 < g0.m₀ + (r : ℤ) := by have := g0.hm₀; omega
    have hs_not : ¬ (2 < g0.s₀ + (r : ℤ)) := fun h => hc3 ⟨hm_gt2, h⟩
    have hs_hi : g0.s₀ + (r : ℤ) ≤ 2 := by omega
    have hs_neg : g0.s₀ ≤ -1 := by omega
    have hk_not : ¬ (2 < g0.k₀ + (r : ℤ)) := fun h => hc2 ⟨h, hs_neg⟩
    have hk_hi : g0.k₀ + (r : ℤ) ≤ 2 := by omega
    exact case_I_core_contra ctx hmin g0 harea_g0 hk_neg hk_hi hm_lo hs_neg hs_hi
  · have hk_eq0 : g0.k₀ = 0 := by have := g0.hk₀; omega
    have hk_gt2 : 2 < g0.k₀ + (r : ℤ) := by omega
    have hs_not : ¬ (g0.s₀ ≤ -1) := fun h => hc2 ⟨hk_gt2, h⟩
    have hs_eq0 : g0.s₀ = 0 := by have := g0.hs₀; omega
    have hs_gt2 : 2 < g0.s₀ + (r : ℤ) := by omega
    have hm_not : ¬ (2 < g0.m₀ + (r : ℤ)) := fun h => hc3 ⟨h, hs_gt2⟩
    have hm_hi : g0.m₀ + (r : ℤ) ≤ 2 := by omega
    have hm_neg : g0.m₀ ≤ -1 := by omega
    let gsw := triGridSwap12 g0
    have harea_sw : area2 gsw.a gsw.b gsw.c = kmin := by
      dsimp [gsw, triGridSwap12]
      rw [area2_perm_acb]
      exact harea_g0
    exact case_I_core_contra ctx hmin gsw harea_sw hm_neg hm_hi
      (by dsimp [gsw, triGridSwap12]; omega)
      (by dsimp [gsw, triGridSwap12]; omega)
      (by dsimp [gsw, triGridSwap12]; omega)
