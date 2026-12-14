import OMAStatements.S_mo_413362
import Mathlib

private def genA : FreeGroup (Fin 2) := FreeGroup.of 0
private def genB : FreeGroup (Fin 2) := FreeGroup.of 1
private def genC : FreeGroup (Fin 2) := genB⁻¹ * genA * genB

private def phi : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)

private lemma phi_genA : phi genA = Multiplicative.ofAdd (1 : ℤ) := by
  simp [phi, genA]

private lemma phi_genB : phi genB = 1 := by
  simp [phi, genB]

private lemma phi_genC : phi genC = Multiplicative.ofAdd (1 : ℤ) := by
  simp [genC, map_mul, map_inv, phi_genA, phi_genB]

private lemma genC_pow (k : ℕ) : genC ^ k = genB⁻¹ * genA ^ k * genB := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, genC, pow_succ]
    group

private lemma addRight_zpow (z : ℤ) : ∀ x : ℤ, ((Equiv.addRight (1 : ℤ)) ^ z) x = x + z := by
  induction z using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    change x + 1 + (n : ℤ) = x + ((n : ℤ) + 1)
    ring
  | pred n ih =>
    intro x
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ih]
    change (x - 1) + (-↑n) = x + (-↑n - 1)
    ring

private def psi : FreeGroup (Fin 2) →* Equiv.Perm ℤ :=
  FreeGroup.lift (fun i => if i = 0 then Equiv.addRight (1 : ℤ) else Equiv.swap (0 : ℤ) 1)

private lemma genC_pow_not_mem_zpowers {k : ℕ} (hk : 1 ≤ k) :
    genC ^ k ∉ Subgroup.zpowers genA := by
  intro ⟨m, hm⟩
  rw [genC_pow] at hm
  have hpsi : psi (genA ^ m) = psi (genB⁻¹ * genA ^ k * genB) := congrArg psi hm
  have hA : psi genA = Equiv.addRight (1 : ℤ) := by simp [psi, genA]
  have hB : psi genB = Equiv.swap (0 : ℤ) 1 := by simp [psi, genB]
  have hBinv : (Equiv.swap (0 : ℤ) 1)⁻¹ = Equiv.swap (0 : ℤ) 1 := Equiv.swap_inv 0 1
  simp only [map_mul, map_inv, map_zpow, map_pow, hA, hB, hBinv] at hpsi
  have h0 : ((Equiv.addRight (1 : ℤ)) ^ m) 0 =
      (Equiv.swap (0 : ℤ) 1 * (Equiv.addRight (1 : ℤ)) ^ k * Equiv.swap (0 : ℤ) 1) 0 :=
    congrArg (fun e : Equiv.Perm ℤ => e 0) hpsi
  have h1 : ((Equiv.addRight (1 : ℤ)) ^ m) 1 =
      (Equiv.swap (0 : ℤ) 1 * (Equiv.addRight (1 : ℤ)) ^ k * Equiv.swap (0 : ℤ) 1) 1 :=
    congrArg (fun e : Equiv.Perm ℤ => e 1) hpsi
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← zpow_natCast, addRight_zpow] at h0 h1
  have h0' : m = (1 : ℤ) + (k : ℤ) := by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at h0
    omega
  by_cases hk1 : k = 1
  · subst hk1
    simp at h1
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at h1
    omega

theorem OMA.solution : type_of% @OMA.S_mo_413362.main := by
  let Y : Finset (FreeGroup (Fin 2)) := {genA, genA⁻¹, genB, genB⁻¹, genC, genC⁻¹}
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [eq_top_iff]
    intro g _
    refine FreeGroup.induction_on g (Subgroup.one_mem _) ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact Subgroup.subset_closure (by simp [Y, genA])
      · exact Subgroup.subset_closure (by simp [Y, genB])
    · intro i _
      fin_cases i
      · exact Subgroup.subset_closure (by simp [Y, genA])
      · exact Subgroup.subset_closure (by simp [Y, genB])
    · intro x y hx hy
      exact Subgroup.mul_mem _ hx hy
  · intro n
    refine ⟨List.replicate n genC, by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_replicate] at hx
      rw [hx.2]
      simp [Y]
    · intro w' hw' hprod
      rw [List.length_replicate]
      have hphi_w : Multiplicative.toAdd (phi (List.replicate n genC).prod) = (n : ℤ) := by
        rw [List.prod_replicate, map_pow, phi_genC]
        simp
      have hphi_le : ∀ l : List (FreeGroup (Fin 2)), (∀ x ∈ l, x ∈ Y) →
          Multiplicative.toAdd (phi l.prod) ≤ (l.length : ℤ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.prod_cons, map_mul, toAdd_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hx : Multiplicative.toAdd (phi x) ≤ 1 := by
            have hxY := hl x (List.mem_cons_self ..)
            simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hxY
            rcases hxY with rfl | rfl | rfl | rfl | rfl | rfl
            · simp [phi_genA]
            · simp [map_inv, phi_genA]
            · simp [phi_genB]
            · simp [map_inv, phi_genB]
            · simp [phi_genC]
            · simp [map_inv, phi_genC]
          have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
          linarith
      have hle := hphi_le w' hw'
      rw [hprod, hphi_w] at hle
      exact_mod_cast hle
    · intro u v t huv hv
      have hv_rep : v = List.replicate v.length genC := by
        refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
        have hx' : x ∈ List.replicate n genC := by
          rw [huv]
          simp [hx]
        exact (List.mem_replicate.mp hx').2
      rw [hv_rep, List.prod_replicate]
      have hlen : 1 ≤ v.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hv).ne'
      exact genC_pow_not_mem_zpowers hlen
    · refine ⟨[genB⁻¹, genA ^ n, genB], by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · left; simp [Y]
        · right; exact ⟨(n : ℤ), by simp [genA]⟩
        · left; simp [Y]
      · simp [List.prod_replicate, genC_pow, mul_assoc]
