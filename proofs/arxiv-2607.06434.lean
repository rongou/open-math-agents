import OMAStatements.S_arxiv_2607_06434

open OMA.S_arxiv_2607_06434

namespace OMA.P_arxiv_2607_06434

lemma affinePerm_decomp {p : ℕ} (a : (ZMod p)ˣ) (b : ZMod p) :
    affinePerm a b = affinePerm 1 b * affinePerm a 0 := by
  ext x
  simp [affinePerm, Equiv.Perm.mul_apply]

lemma affinePerm_one_pow {p : ℕ} (b x : ZMod p) (n : ℕ) :
    ((affinePerm (1 : (ZMod p)ˣ) b) ^ n) x = x + n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [affinePerm]
    ring

lemma sign_affinePerm_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (b : ZMod p) :
    Equiv.Perm.sign (affinePerm (1 : (ZMod p)ˣ) b) = 1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hpow : (affinePerm (1 : (ZMod p)ˣ) b) ^ p = 1 := by
    ext x
    rw [affinePerm_one_pow, ZMod.natCast_self, zero_mul, add_zero, Equiv.Perm.one_apply]
  have hs : (Equiv.Perm.sign (affinePerm (1 : (ZMod p)ˣ) b)) ^ p = 1 := by
    rw [← map_pow, hpow, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (affinePerm (1 : (ZMod p)ˣ) b)) with h | h
  · exact h
  · rw [h, hp_odd.neg_one_pow] at hs
    exact absurd hs (by decide)

def mulPermHom (p : ℕ) : (ZMod p)ˣ →* Equiv.Perm (ZMod p) where
  toFun a := affinePerm a 0
  map_one' := by
    ext x
    simp [affinePerm]
  map_mul' a b := by
    ext x
    simp [affinePerm, Equiv.Perm.mul_apply, mul_assoc]

def diagGLHom (p : ℕ) : (ZMod p)ˣ →* GL (Fin 2) (ZMod p) where
  toFun g :=
    { val := Matrix.of ![![(g : ZMod p), 0], ![0, 1]]
      inv := Matrix.of ![![(g⁻¹ : ZMod p), 0], ![0, 1]]
      val_inv := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp
      inv_val := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp }
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

lemma generator_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : g ≠ 1 := by
  intro hg1
  have hneg : (-1 : (ZMod p)ˣ) = 1 := by
    rcases Subgroup.mem_zpowers_iff.mp (hg (-1)) with ⟨k, hk⟩
    rw [← hk, hg1, one_zpow]
  have hneg' : (-1 : ZMod p) = 1 := congr_arg Units.val hneg
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hneg']
      _ = 0 := neg_add_cancel 1
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) h2
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact hp2 (le_antisymm hp_le hp_ge)

lemma sign_affinePerm_generator {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    Equiv.Perm.sign (affinePerm g 0) = -1 := by
  have hg1 : g ≠ 1 := generator_ne_one hp2 hg
  have hg1' : (g : ZMod p) ≠ 1 := fun h => hg1 (Units.ext h)
  have hcyc : (affinePerm g 0).IsCycle := by
    refine ⟨1, ?_, ?_⟩
    · show (g : ZMod p) * 1 + 0 ≠ 1
      simpa using hg1'
    · intro y hy
      have hy0 : y ≠ 0 := by
        intro h0
        apply hy
        show (g : ZMod p) * y + 0 = y
        simp [h0]
      let u : (ZMod p)ˣ := Units.mk0 y hy0
      rcases Subgroup.mem_zpowers_iff.mp (hg u) with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change ((mulPermHom p g) ^ i) 1 = y
      rw [← map_zpow, hi]
      show (u : ZMod p) * 1 + 0 = y
      simp [u]
  have hsupp : (affinePerm g 0).support = Finset.univ.erase (0 : ZMod p) := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true, affinePerm,
      Equiv.coe_fn_mk, add_zero]
    constructor
    · intro hx h0
      exact hx (by simp [h0])
    · intro hx hgx
      have : (g : ZMod p) * x = 1 * x := by simpa using hgx
      exact hg1' (mul_right_cancel₀ hx this)
  have hcard : (affinePerm g 0).support.card = p - 1 := by
    rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have heven : Even (p - 1) := by
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  rw [hcyc.sign, hcard, heven.neg_one_pow]

lemma even_of_neg_one_zpow_eq_one {i : ℤ} (hi : (-1 : ℤˣ) ^ i = 1) : Even i := by
  rcases Int.even_or_odd i with h | h
  · exact h
  · rcases h with ⟨k, rfl⟩
    have hpow : (-1 : ℤˣ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add, zpow_mul, zpow_one]
      have : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
      rw [this, one_zpow, one_mul]
    rw [hpow] at hi
    exact absurd hi (by decide)

open scoped Classical in
lemma not_pgl_le_alternating {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    ¬ (MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p))).range ≤
      alternatingGroup (OnePoint (ZMod p)) := by
  intro hle
  have hg1 : g ≠ 1 := generator_ne_one hp2 hg
  have hg1' : (g : ZMod p) ≠ 1 := fun h => hg1 (Units.ext h)
  let σ : Equiv.Perm (OnePoint (ZMod p)) :=
    MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p)) (diagGLHom p g)
  have hσ_mem : σ ∈ alternatingGroup (OnePoint (ZMod p)) := hle ⟨diagGLHom p g, rfl⟩
  have hσ_sign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ_mem
  have hσ_infty : σ (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
    change diagGLHom p g • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty
    rw [OnePoint.smul_infty_eq_ite]
    have h10 : diagGLHom p g 1 0 = 0 := rfl
    rw [if_pos h10]
  have hσ_coe : ∀ (a : (ZMod p)ˣ) (x : ZMod p),
      MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p)) (diagGLHom p a)
        (x : OnePoint (ZMod p)) = (((a : ZMod p) * x : ZMod p) : OnePoint (ZMod p)) := by
    intro a x
    change diagGLHom p a • (x : OnePoint (ZMod p)) = (((a : ZMod p) * x : ZMod p) : OnePoint (ZMod p))
    rw [OnePoint.smul_some_eq_ite]
    have h00 : diagGLHom p a 0 0 = a := rfl
    have h01 : diagGLHom p a 0 1 = 0 := rfl
    have h10 : diagGLHom p a 1 0 = 0 := rfl
    have h11 : diagGLHom p a 1 1 = 1 := rfl
    rw [h00, h01, h10, h11]
    simp
  have hcyc : σ.IsCycle := by
    refine ⟨((1 : ZMod p) : OnePoint (ZMod p)), ?_, ?_⟩
    · rw [hσ_coe g 1, mul_one]
      intro h
      exact hg1' (OnePoint.coe_injective h)
    · intro y hy
      cases y with
      | infty => exact absurd hσ_infty hy
      | coe y =>
        have hy0 : y ≠ 0 := by
          intro h0
          apply hy
          rw [h0, hσ_coe g 0, mul_zero]
        let u : (ZMod p)ˣ := Units.mk0 y hy0
        rcases Subgroup.mem_zpowers_iff.mp (hg u) with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        have hpow : σ ^ i =
            MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p)) (diagGLHom p (g ^ i)) := by
          simp only [σ, ← map_zpow]
        rw [hpow, hi, hσ_coe u 1, mul_one]
        rfl
  have hsupp : σ.support =
      (Finset.univ.erase (0 : ZMod p)).image (fun x : ZMod p => (x : OnePoint (ZMod p))) := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    cases y with
    | infty =>
      simp [hσ_infty]
    | coe x =>
      rw [hσ_coe g x]
      constructor
      · intro hx
        refine ⟨x, ?_, rfl⟩
        intro h0
        apply hx
        simp [h0]
      · rintro ⟨x', hx', hxx'⟩
        have hx0 : x ≠ 0 := by
          have := OnePoint.coe_injective hxx'
          rwa [← this]
        intro hgx
        have hgx' : (g : ZMod p) * x = 1 * x := by
          simpa using OnePoint.coe_injective hgx
        exact hg1' (mul_right_cancel₀ hx0 hgx')
  have hcard : σ.support.card = p - 1 := by
    rw [hsupp, Finset.card_image_of_injective _ OnePoint.coe_injective,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have heven : Even (p - 1) := by
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hneg : Equiv.Perm.sign σ = -1 := by
    rw [hcyc.sign, hcard, heven.neg_one_pow]
  rw [hneg] at hσ_sign
  exact absurd hσ_sign (by decide)

end OMA.P_arxiv_2607_06434

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06434.main := by
  intro p _ hp2
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨?_, OMA.P_arxiv_2607_06434.not_pgl_le_alternating hp2 hg⟩
  intro a b
  rw [Equiv.Perm.mem_alternatingGroup, OMA.P_arxiv_2607_06434.affinePerm_decomp, map_mul,
    OMA.P_arxiv_2607_06434.sign_affinePerm_one hp2 b, one_mul]
  constructor
  · intro hsign
    rcases Subgroup.mem_zpowers_iff.mp (hg a) with ⟨i, hi⟩
    have hpow : (-1 : ℤˣ) ^ i = 1 := by
      have h1 : Equiv.Perm.sign (OMA.P_arxiv_2607_06434.mulPermHom p (g ^ i)) = 1 := by
        rwa [hi]
      rw [map_zpow, map_zpow] at h1
      change (Equiv.Perm.sign (affinePerm g 0)) ^ i = 1 at h1
      rw [OMA.P_arxiv_2607_06434.sign_affinePerm_generator hp2 hg] at h1
      exact h1
    rcases OMA.P_arxiv_2607_06434.even_of_neg_one_zpow_eq_one hpow with ⟨k, hk⟩
    refine ⟨g ^ k, ?_⟩
    rw [← hi, hk, zpow_add]
  · rintro ⟨c, rfl⟩
    change Equiv.Perm.sign (OMA.P_arxiv_2607_06434.mulPermHom p (c * c)) = 1
    rw [map_mul, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (OMA.P_arxiv_2607_06434.mulPermHom p c)) with h | h <;>
      simp [h]
