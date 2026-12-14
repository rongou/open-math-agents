import OMAStatements.S_arxiv_2506_06932

open OMA.S_arxiv_2506_06932

namespace OMA.P_arxiv_2506_06932

lemma mem_lattice (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ) (x : Matrix d d ℤ_[p]) :
    x ∈ lattice p d m ↔ ∃ y : Matrix d d ℤ_[p], ((p : ℤ_[p]) ^ m) • y = x := by
  simp [lattice, scale, LinearMap.mem_range]

lemma p_ne (p : ℕ) [hp : Fact p.Prime] : (p : ℤ_[p]) ≠ 0 := by
  exact_mod_cast hp.out.ne_zero

noncomputable def mulP (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ) :
    lattice p d m →ₗ[ℤ_[p]] lattice p d (m + 1) :=
  LinearMap.codRestrict (lattice p d (m + 1)) ((p : ℤ_[p]) • (lattice p d m).subtype) (by
    intro A
    obtain ⟨y, hy⟩ := (mem_lattice p d m A.val).1 A.2
    refine (mem_lattice p d (m + 1) _).2 ⟨y, ?_⟩
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, ← hy, smul_smul, pow_succ, mul_comm])

lemma mulP_val (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ) (A : lattice p d m) :
    (mulP p d m A).val = (p : ℤ_[p]) • A.val := rfl

lemma mulP_bij (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ) : Function.Bijective (mulP p d m) := by
  constructor
  · intro A A' h
    apply Subtype.ext
    have h' : (p : ℤ_[p]) • A.val = (p : ℤ_[p]) • A'.val := by
      rw [← mulP_val, ← mulP_val, h]
    funext i j
    have := congrFun (congrFun h' i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (p_ne p) this
  · intro B
    obtain ⟨y, hy⟩ := (mem_lattice p d (m + 1) B.val).1 B.2
    refine ⟨⟨((p : ℤ_[p]) ^ m) • y, (mem_lattice p d m _).2 ⟨y, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [mulP_val, ← hy, smul_smul, pow_succ, mul_comm]

end OMA.P_arxiv_2506_06932

open OMA.P_arxiv_2506_06932 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06932.main := by
  intro p _ d m
  let f : lattice p d m ≃ₗ[ℤ_[p]] lattice p d (m + 1) :=
    LinearEquiv.ofBijective (mulP p d m) (mulP_bij p d m)
  have hf : (nextLattice p d m).map (f : lattice p d m →ₗ[ℤ_[p]] lattice p d (m + 1)) =
      nextLattice p d (m + 1) := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      change A.val ∈ lattice p d (m + 1) at hA
      change (p : ℤ_[p]) • A.val ∈ lattice p d (m + 1 + 1)
      obtain ⟨y, hy⟩ := (mem_lattice p d (m + 1) A.val).1 hA
      refine (mem_lattice p d (m + 1 + 1) _).2 ⟨y, ?_⟩
      rw [← hy, smul_smul, pow_succ (p : ℤ_[p]) (m + 1), mul_comm]
    · intro hB
      change B.val ∈ lattice p d (m + 1 + 1) at hB
      obtain ⟨y, hy⟩ := (mem_lattice p d (m + 1 + 1) B.val).1 hB
      have hA : ((p : ℤ_[p]) ^ (m + 1)) • y ∈ lattice p d m := by
        refine (mem_lattice p d m _).2 ⟨(p : ℤ_[p]) • y, ?_⟩
        rw [smul_smul, pow_succ, mul_comm]
      refine ⟨⟨_, hA⟩, ?_, ?_⟩
      · change ((p : ℤ_[p]) ^ (m + 1)) • y ∈ lattice p d (m + 1)
        exact (mem_lattice p d (m + 1) _).2 ⟨y, rfl⟩
      · apply Subtype.ext
        change (p : ℤ_[p]) • (((p : ℤ_[p]) ^ (m + 1)) • y) = B.val
        rw [← hy, smul_smul, pow_succ (p : ℤ_[p]) (m + 1), mul_comm]
  refine ⟨Submodule.Quotient.equiv _ _ f hf, ?_⟩
  intro A B hAB
  rw [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  rw [hAB]
  rfl
