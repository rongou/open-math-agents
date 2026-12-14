import OMAStatements.S_mo_424864

open OMA.S_mo_424864

namespace OMA.P_mo_424864

lemma entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (i j : Fin n) :
    (σ.permMatrix ℂ * Matrix.diagonal d) i j = if σ i = j then d j else 0 := by
  rw [Matrix.mul_diagonal]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

lemma mem_iff {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    U ∈ M m n ↔ ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ),
      (∀ i, d i ^ m = 1) ∧ ∀ i j, U i j = if σ i = j then d j else 0 := by
  constructor
  · rintro ⟨σ, d, hd, rfl⟩
    exact ⟨σ, d, hd, entry σ d⟩
  · rintro ⟨σ, d, hd, h⟩
    refine ⟨σ, d, hd, ?_⟩
    ext i j
    rw [h, entry]

lemma mul_mem {m n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ M m n) (hB : B ∈ M m n) :
    A * B ∈ M m n := by
  rw [mem_iff] at hA hB ⊢
  obtain ⟨σ, d, hd, hA⟩ := hA
  obtain ⟨τ, e, he, hB⟩ := hB
  refine ⟨σ.trans τ, fun k => d (τ.symm k) * e k,
    fun k => by rw [mul_pow, hd, he, one_mul], fun i k => ?_⟩
  rw [Matrix.mul_apply]
  simp only [hA, hB]
  by_cases h : τ (σ i) = k
  · subst h
    simp
  · rw [Equiv.trans_apply, if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : σ i = x
    · subst hx
      simp [h]
    · simp [hx]

lemma one_mem {m n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ M m n := by
  rw [mem_iff]
  exact ⟨1, fun _ => 1, fun _ => one_pow m, fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩

lemma star_mem {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ M m n) :
    star A ∈ M m n := by
  rw [mem_iff] at hA ⊢
  obtain ⟨σ, d, hd, hA⟩ := hA
  refine ⟨σ.symm, fun j => star (d (σ j)),
    fun j => by rw [← star_pow, hd, star_one], fun i j => ?_⟩
  rw [Matrix.star_apply, hA]
  by_cases h : σ j = i
  · subst h
    simp
  · have h' : ¬ σ.symm i = j := fun e => h (by rw [← e, Equiv.apply_symm_apply])
    simp [h, h']

lemma mul_star_eq_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m = 1) :
    z * (starRingEnd ℂ) z = 1 := by
  have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

lemma unitary_of_mem {m n : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ M m n) :
    A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [mem_iff] at hA
  obtain ⟨σ, d, hd, hA⟩ := hA
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, hA]
  by_cases h : i = k
  · subst h
    simpa using mul_star_eq_one hm (hd (σ i))
  · have h' : ¬ k = i := fun e => h e.symm
    simp [h, h']

def H (m n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {U | (U : Matrix (Fin n) (Fin n) ℂ) ∈ M m n}
  mul_mem' := fun ha hb => mul_mem ha hb
  one_mem' := one_mem
  inv_mem' := fun ha => star_mem ha

lemma g_inj {m n : ℕ} (σ τ : Equiv.Perm (Fin n)) (d e : Fin n → rootsOfUnity m ℂ)
    (h : σ.permMatrix ℂ * Matrix.diagonal (fun i => ((d i : ℂˣ) : ℂ)) =
         τ.permMatrix ℂ * Matrix.diagonal (fun i => ((e i : ℂˣ) : ℂ))) : σ = τ ∧ d = e := by
  have h2 := fun i j => congrFun (congrFun h i) j
  simp only [entry] at h2
  have hσ : σ = τ := by
    refine Equiv.ext fun i => ?_
    by_contra hne
    have hne' : ¬ τ i = σ i := fun e => hne e.symm
    exact absurd (h2 i (σ i)) (by simp [hne'])
  refine ⟨hσ, funext fun j => ?_⟩
  have := h2 (σ.symm j) j
  have e1 : σ (σ.symm j) = j := σ.apply_symm_apply j
  have e2 : τ (σ.symm j) = j := by rw [← hσ]; exact e1
  rw [if_pos e1, if_pos e2] at this
  exact Subtype.ext (Units.ext this)

end OMA.P_mo_424864

theorem OMA.solution : type_of% @OMA.S_mo_424864.main := by
  intro m n hm hn
  have : NeZero m := ⟨by omega⟩
  refine ⟨OMA.P_mo_424864.H m n, fun U => Iff.rfl,
    fun U hU => OMA.P_mo_424864.unitary_of_mem hm hU, ?_⟩
  have hg : ∀ p : Equiv.Perm (Fin n) × (Fin n → rootsOfUnity m ℂ),
      p.1.permMatrix ℂ * Matrix.diagonal (fun i => ((p.2 i : ℂˣ) : ℂ)) ∈ M m n := fun p =>
    ⟨p.1, _, fun i => by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 (p.2 i).2, Units.val_one], rfl⟩
  have key : Function.Bijective (fun p : Equiv.Perm (Fin n) × (Fin n → rootsOfUnity m ℂ) =>
      (⟨⟨_, OMA.P_mo_424864.unitary_of_mem hm (hg p)⟩, hg p⟩ : OMA.P_mo_424864.H m n)) := by
    constructor
    · intro p q hpq
      have h := congrArg (fun x : OMA.P_mo_424864.H m n =>
        ((x : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) hpq
      obtain ⟨h1, h2⟩ := OMA.P_mo_424864.g_inj _ _ _ _ h
      exact Prod.ext h1 h2
    · rintro ⟨⟨U, hU⟩, hUM⟩
      obtain ⟨σ, d, hd, rfl⟩ : U ∈ M m n := hUM
      refine ⟨(σ, fun i => rootsOfUnity.mkOfPowEq (d i) (hd i)), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rfl
  rw [← Nat.card_eq_of_bijective _ key, Nat.card_prod, Nat.card_perm, Nat.card_fun,
    Complex.card_rootsOfUnity, Nat.card_fin]
