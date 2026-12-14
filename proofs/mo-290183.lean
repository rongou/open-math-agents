import OMAStatements.S_mo_290183

-- Crux. For every group G acting on ℂ, every compact set K ⊆ ℂ such that
-- ∀ z : ℂ, ∃ y ∈ K, ∃ g : G, g • y = z, every ρ, h : G →* PU2, and every
-- A : ℂ → PGL2, if A is holomorphic and
-- ∀ g : G, ∀ z : ℂ, A (g • z) * (ρ g).val = (h g).val * A z,
-- then ∀ z : ℂ, A z = A 0.

open OMA.S_mo_290183
open scoped MatrixGroups ContDiff Manifold
open Matrix Set Filter Topology
open Matrix.ProjGenLinGroup
open scoped BigOperators

universe u v

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

private lemma scalar_right (a : GL2) (c : ℂˣ) :
    (a * Matrix.GeneralLinearGroup.scalar (Fin 2) c).val = (c : ℂ) • a.val := by
  change a.val * Matrix.diagonal (fun _ => (c : ℂ)) = _
  exact (Matrix.smul_eq_mul_diagonal _ _).symm

private lemma scalar_left (a : GL2) (c : ℂˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c * a).val = (c : ℂ) • a.val := by
  change Matrix.diagonal (fun _ => (c : ℂ)) * a.val = _
  exact (Matrix.smul_eq_diagonal_mul _ _).symm

private def entryProduct (a : GL2) (i j k l : Fin 2) : ℂ :=
  a.val i j * a⁻¹.val k l

private noncomputable def projectiveEntry (a : PGL2) (i j k l : Fin 2) : ℂ :=
  entryProduct (mk_surjective a).choose i j k l

private lemma projectiveEntry_mk (a : GL2) (i j k l : Fin 2) :
    projectiveEntry (mk a) i j k l = entryProduct a i j k l := by
  let b := (mk_surjective (mk a : PGL2)).choose
  have hb : mk b = mk a := (mk_surjective (mk a : PGL2)).choose_spec
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.mp hb.symm
  change entryProduct b i j k l = _
  rw [← hc, entryProduct, _root_.mul_inv_rev, ← map_inv, scalar_right, scalar_left]
  simp only [Matrix.smul_apply, smul_eq_mul, entryProduct]
  calc
    ((c : ℂ) * a.val i j) * ((↑c⁻¹ : ℂ) * a⁻¹.val k l) =
        ((c : ℂ) * ↑c⁻¹) * (a.val i j * a⁻¹.val k l) := by ring
    _ = _ := by simp

private lemma val_ne_zero (a : GL2) : a.val ≠ 0 := by
  intro h
  have := a.val_inv
  rw [h, zero_mul] at this
  exact zero_ne_one this

private lemma projectiveEntry_ext {a b : PGL2}
    (hab : ∀ i j k l, projectiveEntry a i j k l = projectiveEntry b i j k l) : a = b := by
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  simp only [projectiveEntry_mk, entryProduct] at hab
  obtain ⟨k, l, hn⟩ : ∃ k l, a⁻¹.val k l ≠ 0 := by
    by_contra! h
    exact val_ne_zero a⁻¹ (Matrix.ext h)
  have hm : b⁻¹.val k l ≠ 0 := by
    intro h
    apply val_ne_zero a
    ext i j
    exact (mul_eq_zero.mp (by simpa [h] using hab i j k l)).resolve_right hn
  let c := Units.mk0 (a⁻¹.val k l / b⁻¹.val k l) (div_ne_zero hn hm)
  apply mk_eq_mk_iff.mpr
  refine ⟨c, Units.ext ?_⟩
  rw [scalar_right]
  ext i j
  change (a⁻¹.val k l / b⁻¹.val k l) * a.val i j = b.val i j
  apply (div_mul_eq_mul_div ..).trans
  exact (div_eq_iff hm).2 (by rw [mul_comm _ (a.val i j)]; exact hab i j k l)

private lemma diff_inverse_entry {U : Set ℂ} {B : ℂ → GL2}
    (hB : ∀ i j, DifferentiableOn ℂ (fun z => (B z).val i j) U) (i j : Fin 2) :
    DifferentiableOn ℂ (fun z => (B z)⁻¹.val i j) U := by
  have hd : DifferentiableOn ℂ (fun z => (B z).val.det) U := by
    simp only [Matrix.det_fin_two]
    exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
  have hdet (z : ℂ) : (B z).val.det ≠ 0 := (B z).det_ne_zero
  have hi (z : ℂ) : (B z)⁻¹.val =
      (B z).val.det⁻¹ • (B z).val.adjugate := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [hi, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  refine (hd.inv (fun z _ => hdet z)).mul ?_
  fin_cases i <;> fin_cases j
  · exact hB 1 1
  · exact (hB 0 1).neg
  · exact (hB 1 0).neg
  · exact hB 0 0

private lemma diff_projectiveEntry {A : ℂ → PGL2} (hA : Holomorphic A) (i j k l : Fin 2) :
    Differentiable ℂ (fun z => projectiveEntry (A z) i j k l) := by
  intro z
  obtain ⟨U, B, hU, hz, hB, hq⟩ := hA z
  have hd (i j) : DifferentiableOn ℂ (fun t => (B t).val i j) U :=
    mdifferentiableOn_iff_differentiableOn.mp (hB i j)
  apply DifferentiableAt.congr_of_eventuallyEq
    (((hd i j).mul (diff_inverse_entry hd k l)).differentiableAt (hU.mem_nhds hz))
  filter_upwards [hU.mem_nhds hz] with t ht
  rw [← hq t ht, projectiveEntry_mk]
  rfl

private lemma lift_unitary (a : PU2) :
    ∃ b : GL2, mk b = a.val ∧ b.val ∈ unitaryGroup (Fin 2) ℂ := by
  obtain ⟨b, hb⟩ := a.property
  exact ⟨_, hb, b.property⟩

private lemma inv_unitary (a : GL2) (ha : a.val ∈ unitaryGroup (Fin 2) ℂ) :
    a⁻¹.val ∈ unitaryGroup (Fin 2) ℂ := by
  let u : unitaryGroup (Fin 2) ℂ := ⟨a.val, ha⟩
  let F := (unitaryGroup (Fin 2) ℂ).subtype.toHomUnits
  have hu : F u = a := Units.ext rfl
  rw [← hu, ← map_inv]
  exact (u⁻¹).property

private lemma bound_products (u v b d : Fin 2 → ℂ) (M : ℝ)
    (hu : ∀ s, ‖u s‖ ≤ 1) (hv : ∀ t, ‖v t‖ ≤ 1)
    (hb : ∀ s t, ‖b s * d t‖ ≤ M) :
    ‖(∑ s, u s * b s) * (∑ t, v t * d t)‖ ≤ 4 * M := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ s, ∑ t, ‖(u s * b s) * (v t * d t)‖ :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun s _ => norm_sum_le ..)
    _ ≤ ∑ _s : Fin 2, ∑ _t : Fin 2, M := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
      have he : (u s * b s) * (v t * d t) = (u s * v t) * (b s * d t) := by ring
      rw [he, norm_mul (u s * v t), norm_mul (u s)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hu s) (norm_nonneg _) (hv t))).trans
        (hb s t)
    _ = _ := by simp [Fin.sum_univ_two]; ring

private lemma bound_entry_left (a b : GL2) (ha : a.val ∈ unitaryGroup (Fin 2) ℂ) (M : ℝ)
    (hb : ∀ i j k l, ‖entryProduct b i j k l‖ ≤ M) (i j k l : Fin 2) :
    ‖entryProduct (a * b) i j k l‖ ≤ 4 * M := by
  simp only [entryProduct, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  simp_rw [mul_comm (b⁻¹.val k _)]
  exact bound_products (a.val i) (fun t => a⁻¹.val t l)
    (fun s => b.val s j) (b⁻¹.val k) M (fun s => entry_norm_bound_of_unitary ha i s)
    (fun t => entry_norm_bound_of_unitary (inv_unitary a ha) t l) (fun s t => hb s j k t)

private lemma bound_entry_right (b c : GL2) (hc : c.val ∈ unitaryGroup (Fin 2) ℂ) (M : ℝ)
    (hb : ∀ i j k l, ‖entryProduct b i j k l‖ ≤ M) (i j k l : Fin 2) :
    ‖entryProduct (b * c) i j k l‖ ≤ 4 * M := by
  simp only [entryProduct, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  simp_rw [mul_comm (b.val i _)]
  exact bound_products (fun s => c.val s j) (c⁻¹.val k) (b.val i)
    (fun t => b⁻¹.val t l) M (fun s => entry_norm_bound_of_unitary hc s j)
    (fun t => entry_norm_bound_of_unitary (inv_unitary c hc) k t) (fun s t => hb i s t l)

private lemma constant_intertwiner {G : Type*} [Group G] [MulAction G ℂ]
    {K : Set ℂ} (hK : IsCompact K) (horbit : ∀ z : ℂ, ∃ y ∈ K, ∃ g : G, g • y = z)
    {ρ h : G →* PU2} {A : ℂ → PGL2} (hA : Holomorphic A)
    (heq : ∀ (g : G) (y : ℂ), A (g • y) * (ρ g).val = (h g).val * A y) :
    ∀ z, A z = A 0 := by
  let F (z : ℂ) (q : Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
    projectiveEntry (A z) q.1 q.2.1 q.2.2.1 q.2.2.2
  have hF : Continuous F := continuous_pi fun q =>
    (diff_projectiveEntry hA q.1 q.2.1 q.2.2.1 q.2.2.2).continuous
  obtain ⟨M, hM⟩ := (hK.image hF).isBounded.exists_norm_le
  intro z
  apply projectiveEntry_ext
  intro i j k l
  refine (diff_projectiveEntry hA i j k l).apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨16 * M, ?_⟩) z 0
  rintro _ ⟨w, rfl⟩
  obtain ⟨y, hy, g, rfl⟩ := horbit w
  obtain ⟨a, ha, hau⟩ := lift_unitary (h g)
  obtain ⟨c, hc, hcu⟩ := lift_unitary ((ρ g)⁻¹)
  obtain ⟨b, hb⟩ := mk_surjective (A y)
  have he : A (g • y) = mk (a * b * c) := by
    simp only [map_mul, ha, hb, hc, Subgroup.coe_inv]
    exact eq_mul_inv_of_mul_eq (heq g y)
  change ‖projectiveEntry (A (g • y)) i j k l‖ ≤ 16 * M
  rw [he, projectiveEntry_mk]
  have hbM (i j k l : Fin 2) : ‖entryProduct b i j k l‖ ≤ M := by
    rw [← projectiveEntry_mk, hb]
    exact (norm_le_pi_norm (F y) (i, j, k, l)).trans (hM _ ⟨y, hy, rfl⟩)
  convert bound_entry_right (a * b) c hcu (4 * M) (bound_entry_left a b hau M hbM) i j k l
    using 1 <;> ring

private def signMatrix : M₂ := !![1, 0; 0, -1]

private def swapMatrix : M₂ := !![0, 1; 1, 0]

private lemma sign_unitary : signMatrix ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma swap_unitary : swapMatrix ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def unitLift (m : M₂) (hm : m ∈ unitaryGroup (Fin 2) ℂ) : GL2 :=
  (unitaryGroup (Fin 2) ℂ).subtype.toHomUnits ⟨m, hm⟩

private def unitProject (m : M₂) (hm : m ∈ unitaryGroup (Fin 2) ℂ) : PU2 :=
  ⟨mk (unitLift m hm), ⟨⟨m, hm⟩, rfl⟩⟩

private def diagonalUnit : PU2 := unitProject signMatrix sign_unitary
private def swapUnit : PU2 := unitProject swapMatrix swap_unitary

private lemma diagonal_swap_commute : Commute diagonalUnit swapUnit := by
  apply Subtype.ext
  change mk (unitLift signMatrix sign_unitary) * mk (unitLift swapMatrix swap_unitary) =
    mk (unitLift swapMatrix swap_unitary) * mk (unitLift signMatrix sign_unitary)
  rw [← map_mul, ← map_mul]
  refine mk_eq_mk_iff.mpr ⟨-1, Units.ext ?_⟩
  rw [scalar_right]
  change (-1 : ℂ) • (signMatrix * swapMatrix) = swapMatrix * signMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signMatrix, swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagonal_swap_irreducible {G : Type*} [Group G] (ρ : G →* PU2)
    (gD gS : G) (hD : ρ gD = diagonalUnit) (hS : ρ gS = swapUnit) : Irreducible ρ := by
  intro ⟨q, hq⟩
  induction q using Projectivization.ind with
  | h v hv =>
    have hd := hq gD
    have hs := hq gS
    rw [hD] at hd
    rw [hS] at hs
    change mk (unitLift signMatrix sign_unitary) • _ = _ at hd
    change mk (unitLift swapMatrix swap_unitary) • _ = _ at hs
    rw [Projectivization.PGL.mk_smul_mk] at hd hs
    obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff' ℂ ..).mp hd
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' ℂ ..).mp hs
    change d • v = signMatrix *ᵥ v at hd
    change s • v = swapMatrix *ᵥ v at hs
    have hd0 := congrFun hd 0
    have hd1 := congrFun hd 1
    have hs0 := congrFun hs 0
    have hs1 := congrFun hs 1
    simp [signMatrix, swapMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hd0 hd1 hs0 hs1
    apply hv
    by_cases hn : v 0 = 0
    · ext i
      fin_cases i
      · exact hn
      · simpa [hn] using hs0.symm
    · have hd1' : d = 1 := mul_right_cancel₀ hn (by simpa using hd0)
      have hz : v 1 = 0 := by rw [hd1', one_mul] at hd1; linear_combination hd1 / 2
      exact False.elim (hn (by simpa [hz] using hs1.symm))

private lemma normSq_unitary_det (u : M₂) (hu : u ∈ unitaryGroup (Fin 2) ℂ) :
    Complex.normSq u.det = 1 := by
  have hs : uᴴ * u = 1 := (mem_unitaryGroup_iff'.mp hu)
  have he := congrArg Matrix.det hs
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at he
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
  exact he

private lemma conjugacy_gram (a d u : GL2) (hd : d.val ∈ unitaryGroup (Fin 2) ℂ)
    (hu : u.val ∈ unitaryGroup (Fin 2) ℂ) (he : mk (a * d) = mk (u * a)) :
    a.valᴴ * a.val * d.val = d.val * (a.valᴴ * a.val) := by
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.mp he
  have hmat : (c : ℂ) • (a.val * d.val) = u.val * a.val := by
    calc
      _ = (a * d * Matrix.GeneralLinearGroup.scalar (Fin 2) c).val :=
        (scalar_right (a * d) c).symm
      _ = _ := congrArg Units.val hc
  have hdet : (c : ℂ)^2 * d.val.det = u.val.det := by
    apply mul_right_cancel₀ a.det_ne_zero
    have hp := congrArg Matrix.det hmat
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul] at hp
    simp only [Fintype.card_fin] at hp
    calc
      _ = (c : ℂ) ^ 2 * (a.val.det * d.val.det) := by ring
      _ = _ := hp
  have hnorm : Complex.normSq (c : ℂ) = 1 := by
    apply (sq_eq_sq₀ (Complex.normSq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    have hn := congrArg Complex.normSq hdet
    simpa only [map_mul, map_pow, normSq_unitary_det _ hd, normSq_unitary_det _ hu,
      mul_one, one_pow] using hn
  have hcc : star (c : ℂ) * (c : ℂ) = 1 := by
    change (starRingEnd ℂ) (c : ℂ) * (c : ℂ) = 1
    rw [← Complex.normSq_eq_conj_mul_self, hnorm, Complex.ofReal_one]
  have hleft : d.val * d.valᴴ = 1 := (mem_unitaryGroup_iff.mp hd)
  have hright : u.valᴴ * u.val = 1 := (mem_unitaryGroup_iff'.mp hu)
  have hg : d.valᴴ * ((a.valᴴ * a.val) * d.val) = a.valᴴ * a.val := by
    calc
      _ = ((c : ℂ) • (a.val * d.val))ᴴ * ((c : ℂ) • (a.val * d.val)) := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hcc, one_smul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = (u.val * a.val)ᴴ * (u.val * a.val) := by rw [hmat]
      _ = _ := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc a.valᴴ, ← Matrix.mul_assoc u.valᴴ,
          hright, Matrix.one_mul]
  have h := congrArg (fun m => d.val * m) hg
  simpa only [← Matrix.mul_assoc, hleft, Matrix.one_mul] using h

private lemma gram_scalar (a : GL2)
    (hD : a.valᴴ * a.val * signMatrix = signMatrix * (a.valᴴ * a.val))
    (hS : a.valᴴ * a.val * swapMatrix = swapMatrix * (a.valᴴ * a.val)) :
    ∃ r : ℝ, 0 < r ∧ a.valᴴ * a.val = (r : ℂ) • (1 : M₂) := by
  let T := a.valᴴ * a.val
  have h01 := congrFun (congrFun hD 0) 1
  have h10 := congrFun (congrFun hD 1) 0
  have h11 := congrFun (congrFun hS 0) 1
  change (T * signMatrix) 0 1 = (signMatrix * T) 0 1 at h01
  change (T * signMatrix) 1 0 = (signMatrix * T) 1 0 at h10
  change (T * swapMatrix) 0 1 = (swapMatrix * T) 0 1 at h11
  simp [signMatrix, swapMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h11
  have hz01 : T 0 1 = 0 := by linear_combination -h01 / 2
  have hz10 : T 1 0 = 0 := by linear_combination h10 / 2
  let r := Complex.normSq (a.val 0 0) + Complex.normSq (a.val 1 0)
  have hcoord : T 0 0 = (r : ℂ) := by
    simp [T, r, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]
  have hcol : a.val 0 0 ≠ 0 ∨ a.val 1 0 ≠ 0 := by
    by_contra! hn
    have hh := congrFun (congrFun a.inv_val 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hn.1, hn.2] at hh
  refine ⟨r, ?_, ?_⟩
  · rcases hcol with h | h
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)
  · change T = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hcoord, hz01, hz10, ← h11]

private lemma unitary_class_of_gram (a : GL2) {r : ℝ} (hr : 0 < r)
    (hgram : a.valᴴ * a.val = (r : ℂ) • (1 : M₂)) : mk a ∈ PU2 := by
  let f : ℝ := (Real.sqrt r)⁻¹
  have hf : f ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hr).ne'
  have hfC : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hs : (f : ℂ) * (f : ℂ) * (r : ℂ) = 1 := by
    norm_cast
    dsimp [f]
    rw [← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  have hm : (f : ℂ) • a.val ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, hgram, smul_smul, smul_smul]
    rw [Complex.star_def, Complex.conj_ofReal, hs, one_smul]
  have hc : mk a = mk (unitLift ((f : ℂ) • a.val) hm) :=
    mk_eq_mk_iff.mpr ⟨Units.mk0 _ hfC, Units.ext (scalar_right a _)⟩
  rw [hc]
  exact (unitProject _ hm).property

private lemma unitary_conjugator (a : GL2) (u v : PU2)
    (hD : mk a * diagonalUnit.val = u.val * mk a)
    (hS : mk a * swapUnit.val = v.val * mk a) : mk a ∈ PU2 := by
  obtain ⟨d, hd, hdu⟩ := lift_unitary u
  obtain ⟨s, hs, hsu⟩ := lift_unitary v
  let D := unitLift signMatrix sign_unitary
  let S := unitLift swapMatrix swap_unitary
  change mk a * mk D = u.val * mk a at hD
  change mk a * mk S = v.val * mk a at hS
  have hd' : mk (a * D) = mk (d * a) := by
    simpa only [map_mul, hd] using hD
  have hs' : mk (a * S) = mk (s * a) := by
    simpa only [map_mul, hs] using hS
  have hDgram := conjugacy_gram a D d sign_unitary hdu hd'
  have hSgram := conjugacy_gram a S s swap_unitary hsu hs'
  obtain ⟨r, hr, hgram⟩ := gram_scalar a hDgram hSgram
  exact unitary_class_of_gram a hr hgram

private noncomputable abbrev lattice :=
  (Submodule.span ℤ (Set.range Complex.basisOneI)).toAddSubgroup

private instance latticeDiscrete : DiscreteTopology lattice :=
  inferInstanceAs (DiscreteTopology
    (Submodule.span ℤ (Set.range Complex.basisOneI)).toAddSubgroup)

private abbrev Torus := ULift.{u} (ℂ ⧸ lattice)

private noncomputable def projection : ℂ → Torus.{u} :=
  Homeomorph.ulift.symm ∘ QuotientAddGroup.mk

private lemma quotientCover : IsAddQuotientCoveringMap projection.{u} lattice := by
  have hdiscrete : IsDiscrete (lattice : Set ℂ) :=
    ⟨latticeDiscrete⟩
  exact (lattice.isAddQuotientCoveringMap_of_comm hdiscrete).homeomorph_comp
    Homeomorph.ulift.symm

private instance torusSecondCountable : SecondCountableTopology Torus.{u} :=
  Homeomorph.ulift.secondCountableTopology

private lemma proj_add (a : lattice) (z : ℂ) : projection.{u} (a.val + z) = projection.{u} z :=
  quotientCover.{u}.apply_eq_iff_mem_orbit.mpr ⟨a, rfl⟩

private noncomputable def coverChart (z : ℂ) : OpenPartialHomeomorph Torus.{u} ℂ :=
  quotientCover.{u}.isCoveringMap.isLocalHomeomorph.localInverseAt z

private lemma coverChart_symm (z : ℂ) :
    ((coverChart.{u} z).symm : ℂ → Torus.{u}) = projection.{u} :=
  quotientCover.{u}.isCoveringMap.isLocalHomeomorph.localInverseAt_symm z

private lemma section_of_chart {x : ℂ} {y : Torus.{u}} (hy : y ∈ (coverChart.{u} x).source) :
    projection.{u} (coverChart.{u} x y) = y := by
  rw [← congrFun (coverChart_symm.{u} x)]
  exact (coverChart.{u} x).left_inv hy

private noncomputable instance torusCharted : ChartedSpace ℂ Torus.{u} where
  atlas := range coverChart.{u}
  chartAt x := coverChart.{u} (quotientCover.{u}.surjective x).choose
  mem_chart_source x := by
    let z := (quotientCover.{u}.surjective x).choose
    have hz : projection.{u} z = x := (quotientCover.{u}.surjective x).choose_spec
    change x ∈ (coverChart.{u} z).source
    rw [← hz]
    exact quotientCover.{u}.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := z)
  chart_mem_atlas x := mem_range_self _

private lemma chart_change (a b : ℂ) :
    ContDiffOn ℂ ω ((coverChart.{u} a).symm ≫ₕ coverChart.{u} b)
      ((coverChart.{u} a).symm ≫ₕ coverChart.{u} b).source := by
  intro z hz
  let e := (coverChart.{u} a).symm ≫ₕ coverChart.{u} b
  have htarget (w : ℂ) (hw : w ∈ e.source) : projection.{u} w ∈ (coverChart.{u} b).source := by
    rw [← congrFun (coverChart_symm.{u} a)]
    exact hw.2
  obtain ⟨d, hd⟩ := quotientCover.{u}.apply_eq_iff_mem_orbit.mp
    (section_of_chart.{u} (htarget z hz))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_source z hz
  have hzball : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have transl : ContDiff ℂ ω (fun w : ℂ => d.val + w) := contDiff_const.add contDiff_id
  have heq : EqOn e (fun w : ℂ => d.val + w) (Metric.ball z r) := by
    refine quotientCover.{u}.isCoveringMap.eqOn_of_comp_eqOn
      (convex_ball z r).isPreconnected (e.continuousOn.mono hball)
      transl.continuous.continuousOn (fun w hw => ?_) hzball ?_
    · have hew : e w = coverChart.{u} b (projection.{u} w) := by
        change coverChart.{u} b ((coverChart.{u} a).symm w) = _
        rw [congrFun (coverChart_symm.{u} a)]
      change projection.{u} (e w) = projection.{u} (d.val + w)
      rw [hew, section_of_chart.{u} (htarget w (hball hw)), proj_add.{u}]
    · change coverChart.{u} b ((coverChart.{u} a).symm z) = d.val + z
      rw [congrFun (coverChart_symm.{u} a)]
      exact hd.symm
  apply (transl.contDiffAt.congr_of_eventuallyEq _).contDiffWithinAt
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact heq hw

private instance torusManifold : IsManifold 𝓘(ℂ) ω Torus.{u} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simpa only [mfld_simps] using chart_change.{u} a b

private lemma local_bihol : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω projection.{u} := by
  intro z
  have hm : coverChart.{u} z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Torus.{u} :=
    StructureGroupoid.subset_maximalAtlas _ (mem_range_self z)
  let e : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) Torus.{u} ℂ ω :=
    { toPartialEquiv := (coverChart.{u} z).toPartialEquiv
      open_source := (coverChart.{u} z).open_source
      open_target := (coverChart.{u} z).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hm
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hm }
  refine ⟨e.symm, ?_, fun y _ => ?_⟩
  · exact quotientCover.{u}.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
  · exact (congrFun (coverChart_symm.{u} z) y).symm

private noncomputable abbrev square : Set ℂ := Complex.basisOneI.parallelepiped

private lemma compact_square : IsCompact square :=
  Complex.basisOneI.parallelepiped.isCompact

private lemma fiber_square (z : ℂ) : ∃ y ∈ square, projection.{u} y = projection.{u} z := by
  obtain ⟨d, hd, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain Complex.basisOneI z
  exact ⟨d.val + z, ZSpan.fundamentalDomain_subset_parallelepiped _ hd,
    proj_add.{u} ⟨d.val, d.property⟩ z⟩

private instance torusCompact : CompactSpace Torus.{u} := by
  refine ⟨?_⟩
  convert compact_square.image quotientCover.{u}.continuous using 1
  refine (Set.eq_univ_of_forall fun t => ?_).symm
  obtain ⟨z, rfl⟩ := quotientCover.{u}.surjective t
  exact fiber_square.{u} z

private instance torusConnected : ConnectedSpace Torus.{u} :=
  quotientCover.{u}.surjective.connectedSpace quotientCover.{u}.continuous

private noncomputable def basePoint : Torus.{u} := projection.{u} 0

private def unopEquiv {G : Type*} [CommGroup G] : Gᵐᵒᵖ ≃* G :=
  { toEquiv := MulOpposite.opEquiv.symm
    map_mul' := fun x y => by
      change (x * y).unop = x.unop * y.unop
      rw [MulOpposite.unop_mul, mul_comm] }

private noncomputable def loops : FundamentalGroup Torus.{u} basePoint.{u} ≃* Multiplicative lattice :=
  (quotientCover.{u}.fundamentalGroupEquiv ⟨0, rfl⟩).trans unopEquiv

private noncomputable instance markedAction : MulAction (FundamentalGroup Torus.{u} basePoint.{u}) ℂ :=
  MulAction.compHom ℂ loops.{u}.toMonoidHom

private lemma markedAction_eq (g : FundamentalGroup Torus.{u} basePoint.{u}) (z : ℂ) :
    g • z = (loops.{u} g).toAdd.val + z := rfl

private lemma deck_trans (y z : ℂ) (hz : projection.{u} y = projection.{u} z) :
    ∃! g : FundamentalGroup Torus.{u} basePoint.{u}, g • y = z := by
  obtain ⟨d, hd⟩ := quotientCover.{u}.apply_eq_iff_mem_orbit.mp hz.symm
  refine ⟨loops.{u}.symm (Multiplicative.ofAdd d), ?_, fun g hg => ?_⟩
  · change loops.{u}.symm (Multiplicative.ofAdd d) • y = z
    rw [markedAction_eq.{u}, loops.{u}.apply_symm_apply]
    exact hd
  · change g • y = z at hg
    rw [markedAction_eq.{u}] at hg
    apply loops.{u}.injective
    rw [loops.{u}.apply_symm_apply]
    exact congrArg Multiplicative.ofAdd (Subtype.ext (add_right_cancel (hg.trans hd.symm)))

private lemma universal : IsUniversalCover basePoint.{u} projection.{u} :=
  ⟨quotientCover.{u}.surjective, quotientCover.{u}.isCoveringMap, local_bihol.{u},
    fun g => by simp only [markedAction_eq.{u}]; exact continuous_const.add continuous_id,
    fun g z => by rw [markedAction_eq.{u}, proj_add.{u}], deck_trans.{u}⟩

private lemma orbit_square (z : ℂ) :
    ∃ y ∈ square, ∃ g : FundamentalGroup Torus.{u} basePoint.{u}, g • y = z := by
  obtain ⟨y, hy, he⟩ := fiber_square.{u} z
  obtain ⟨g, hg, -⟩ := deck_trans.{u} y z he
  exact ⟨y, hy, g, hg⟩

private noncomputable abbrev latticeBasis :=
  Complex.basisOneI.restrictScalars ℤ

private lemma commute_powers {G : Type*} [Group G] (a b : G) (h : Commute a b)
    (i j k l : ℤ) :
    a ^ i * a ^ j * (b ^ k * b ^ l) = a ^ i * b ^ k * (a ^ j * b ^ l) :=
  (h.zpow_zpow j k).mul_mul_mul_comm (a ^ i) (b ^ l)

private noncomputable def latticeRepresentation : Multiplicative lattice →* PU2 where
  toFun x := diagonalUnit ^ (latticeBasis.repr x.toAdd 0) *
    swapUnit ^ (latticeBasis.repr x.toAdd 1)
  map_one' := by
    change diagonalUnit ^ (latticeBasis.repr 0 0) * swapUnit ^ (latticeBasis.repr 0 1) = 1
    simp
  map_mul' x y := by
    change diagonalUnit ^ (latticeBasis.repr (x.toAdd + y.toAdd) 0) *
      swapUnit ^ (latticeBasis.repr (x.toAdd + y.toAdd) 1) = _
    simp only [map_add, Finsupp.add_apply, _root_.zpow_add]
    exact commute_powers diagonalUnit swapUnit diagonal_swap_commute
      (latticeBasis.repr x.toAdd 0) (latticeBasis.repr y.toAdd 0)
      (latticeBasis.repr x.toAdd 1) (latticeBasis.repr y.toAdd 1)

private noncomputable def representation : FundamentalGroup Torus.{u} basePoint.{u} →* PU2 :=
  latticeRepresentation.comp loops.{u}.toMonoidHom

private noncomputable def generator (i : Fin 2) : FundamentalGroup Torus.{u} basePoint.{u} :=
  loops.{u}.symm (Multiplicative.ofAdd (latticeBasis i))

private lemma representation_diagonal : representation.{u} (generator.{u} 0) = diagonalUnit := by
  change latticeRepresentation (loops.{u} (loops.{u}.symm _)) = _
  rw [loops.{u}.apply_symm_apply]
  change diagonalUnit ^ (latticeBasis.repr (latticeBasis 0) 0) *
    swapUnit ^ (latticeBasis.repr (latticeBasis 0) 1) = _
  simp

private lemma representation_swap : representation.{u} (generator.{u} 1) = swapUnit := by
  change latticeRepresentation (loops.{u} (loops.{u}.symm _)) = _
  rw [loops.{u}.apply_symm_apply]
  change diagonalUnit ^ (latticeBasis.repr (latticeBasis 1) 0) *
    swapUnit ^ (latticeBasis.repr (latticeBasis 1) 1) = _
  simp

private abbrev Plane := ULift.{v} ℂ

private noncomputable def planeHomeomorph : Plane.{v} ≃ₜ ℂ := Homeomorph.ulift

private lemma planeEmbedding : IsOpenEmbedding (planeHomeomorph.{v} : Plane.{v} → ℂ) :=
  planeHomeomorph.isOpenEmbedding

private noncomputable instance planeCharted : ChartedSpace ℂ Plane.{v} :=
  planeEmbedding.singletonChartedSpace

private instance planeManifold : IsManifold 𝓘(ℂ) ω Plane.{v} :=
  planeEmbedding.isManifold_singleton

private instance planeSimplyConnected : SimplyConnectedSpace Plane.{v} :=
  planeHomeomorph.toHomotopyEquiv.simplyConnectedSpace

private noncomputable def planeDiffeomorph : Plane.{v} ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ where
  toEquiv := planeHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_isOpenEmbedding planeEmbedding
  contMDiff_invFun :=
    ContMDiff.of_comp_isOpenEmbedding planeEmbedding (by
      change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ => z)
      exact contMDiff_id)

private noncomputable instance liftedAction : MulAction (FundamentalGroup Torus.{u} basePoint.{u})
    Plane.{v} where
  smul g y := ULift.up (g • y.down)
  one_smul y := by
    change ULift.up ((1 : FundamentalGroup Torus.{u} basePoint.{u}) • y.down) = y
    rw [one_smul]
  mul_smul g h y := by
    change ULift.up ((g * h) • y.down) = ULift.up (g • (h • y.down))
    rw [mul_smul]

private noncomputable def liftedProjection : Plane.{v} → Torus.{u} :=
  projection.{u} ∘ planeHomeomorph.{v}

private lemma liftedUniversal : IsUniversalCover basePoint.{u} liftedProjection.{u,v} := by
  refine ⟨quotientCover.surjective.comp planeHomeomorph.surjective,
    quotientCover.isCoveringMap.comp_homeomorph planeHomeomorph,
    fun y => IsLocalDiffeomorphAt.comp 𝓘(ℂ) Torus.{u}
      (planeDiffeomorph.isLocalDiffeomorph y) (local_bihol y.down),
    ?_, ?_, ?_⟩
  · intro g
    exact planeHomeomorph.continuous_symm.comp (universal.2.2.2.1 g |>.comp
      planeHomeomorph.continuous)
  · intro g y
    exact universal.2.2.2.2.1 g y.down
  · intro y z hy
    obtain ⟨g, hg, hu⟩ := deck_trans y.down z.down hy
    refine ⟨g, ?_, fun h hh => ?_⟩
    · exact congrArg ULift.up hg
    · exact hu h (congrArg ULift.down hh)

private lemma holomorphic_on_plane {A : Plane.{v} → PGL2} (hA : Holomorphic A) :
    Holomorphic (fun z : ℂ => A (ULift.up z)) := by
  intro z
  obtain ⟨U, B, hU, hz, hd, hq⟩ := hA (ULift.up z)
  refine ⟨ULift.up ⁻¹' U, B ∘ ULift.up,
    hU.preimage planeHomeomorph.continuous_symm, hz, ?_, ?_⟩
  · intro i j
    exact (hd i j).comp
      (planeDiffeomorph.symm.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
      (Subset.rfl)
  · intro w hw
    exact hq (ULift.up w) hw

set_option maxHeartbeats 500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290183.main) := by
  intro H
  obtain ⟨h, ⟨A, hA, he⟩, hne⟩ :=
    H basePoint liftedProjection liftedUniversal representation
      (diagonal_swap_irreducible representation (generator 0) (generator 1)
        representation_diagonal representation_swap)
  let B (z : ℂ) := A (ULift.up z)
  have hconst : ∀ z, B z = B 0 :=
    constant_intertwiner compact_square orbit_square (holomorphic_on_plane hA)
      (fun g z => he g (ULift.up z))
  have hc (g : _) :
      B 0 * (representation g).val = (h g).val * B 0 := by
    have hcg := he g (ULift.up (0 : ℂ))
    change B (g • (0 : ℂ)) * (representation g).val = (h g).val * B 0 at hcg
    rw [hconst (g • (0 : ℂ))] at hcg
    exact hcg
  obtain ⟨a, ha⟩ := mk_surjective (B 0)
  have hau : mk a ∈ PU2 := unitary_conjugator a (h (generator 0)) (h (generator 1))
    (by rw [ha, ← representation_diagonal]; exact hc _)
    (by rw [ha, ← representation_swap]; exact hc _)
  apply hne
  refine ⟨⟨mk a, hau⟩, fun g => Subtype.ext ?_⟩
  change (h g).val = mk a * (representation g).val * (mk a)⁻¹
  rw [ha, hc, mul_assoc, mul_inv_cancel, mul_one]
