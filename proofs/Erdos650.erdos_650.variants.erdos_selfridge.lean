import FormalConjectures.ErdosProblems.«650»

/-! Shorter proof of Erdős–Selfridge (`Erdos650.f m ≤ 2 * m`) via CRT on pairwise-coprime
`a(i, j) = u(i) + v(j) = (m^2)! * (2 * m^2 + i + m * j) + 1`. -/

private lemma exists_modEq_finset {ι : Type*} (s : Finset ι) (r a : ι → ℕ)
    (hcop : (↑s : Set ι).Pairwise fun i j => Nat.Coprime (a i) (a j)) :
    ∃ M : ℕ, ∀ i ∈ s, M ≡ r i [MOD a i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨M₀, hM₀⟩ := ih (hcop.mono (Finset.coe_subset.2 (Finset.subset_insert i s)))
    obtain ⟨M, h1, h2⟩ := Nat.chineseRemainder (Nat.Coprime.prod_left fun j hj =>
      hcop (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) fun h => hi (h ▸ hj)) M₀ (r i)
    exact ⟨M, fun j hj => (Finset.mem_insert.1 hj).elim (· ▸ h2) fun hj =>
      (h1.of_dvd (Finset.dvd_prod_of_mem a hj)).trans (hM₀ j hj)⟩

theorem OMA.solution : type_of% @Erdos650.erdos_650.variants.erdos_selfridge := by
  intro m
  refine csSup_le ⟨0, fun _ _ _ _ _ _ => ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩ fun r hr => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain ⟨fa, _, _, _, hfa, _, _⟩ := hr 1 ∅ (Finset.empty_subset _) (by simp) 1 le_rfl
    by_contra hr0; exact absurd (hfa ⟨0, by omega⟩) (by simp)
  let K := (m ^ 2).factorial
  have hK : 0 < K := Nat.factorial_pos _
  let u (i : Fin m) := K * (m ^ 2 + i.1) + 1
  let v (j : Fin m) := K * (m ^ 2 + m * j.1)
  let d (p : Fin m × Fin m) := p.1.1 + m * p.2.1
  let a (p : Fin m × Fin m) := u p.1 + v p.2
  let N := 3 * m ^ 2 * K
  have ha_eq (p) : a p = K * (2 * m ^ 2 + d p) + 1 := by dsimp [a, u, v, d]; ring
  have hd_lt (p) : d p < m ^ 2 := by
    dsimp [d]; nlinarith [p.1.2, p.2.2]
  have hd_inj : Function.Injective d := fun ⟨i1, j1⟩ ⟨i2, j2⟩ h => by
    have hmod := congrArg (· % m) h
    simp only [d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i1.2, Nat.mod_eq_of_lt i2.2] at hmod
    have hi : i1 = i2 := Fin.ext hmod
    subst hi; exact Prod.ext rfl (Fin.ext (Nat.mul_left_cancel hm_pos (Nat.add_left_cancel h)))
  have ha_inj : Function.Injective a := fun p q h =>
    hd_inj (by
      have h1 : 2 * m ^ 2 + d p = 2 * m ^ 2 + d q :=
        Nat.mul_left_cancel hK (Nat.add_right_cancel (by simpa only [ha_eq] using h))
      omega)
  let A := (Finset.univ : Finset (Fin m × Fin m)).image a
  have hA_card : A.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hA_sub : A ⊆ Finset.Icc 1 N := fun y hy => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_Icc, ha_eq]; exact ⟨Nat.succ_pos _, by dsimp [N]; nlinarith [hd_lt p]⟩
  have ha_cop : (↑(Finset.univ : Finset (Fin m × Fin m)) : Set _).Pairwise fun p q => Nat.Coprime (a p) (a q) := by
    intro p _ q _ hpq
    by_contra hnc
    set k := (Nat.gcd (a p) (a q)).minFac
    have hk : k.Prime := Nat.minFac_prime hnc
    have hkp : k ∣ a p := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hkq : k ∣ a q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hndK : ¬ k ∣ K := fun h => hk.not_dvd_one
      ((Nat.dvd_add_right (h.mul_right (2 * m ^ 2 + d p))).1 (by simpa only [ha_eq] using hkp))
    have hkgt : m ^ 2 < k := by_contra fun h => hndK (Nat.dvd_factorial hk.pos (not_lt.1 h))
    have hsub {x y : Fin m × Fin m} (hx : k ∣ a x) (hy : k ∣ a y) (hlt : d y < d x) : False := by
      have hdvd : k ∣ K * (d x - d y) := by
        have heq : a x = a y + K * (d x - d y) := by
          rw [ha_eq, ha_eq, Nat.add_right_comm, ← Nat.mul_add, Nat.add_assoc, Nat.add_sub_cancel' hlt.le]
        exact (show a x - a y = K * (d x - d y) by omega) ▸ Nat.dvd_sub hx hy
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((hk.dvd_mul.1 hdvd).resolve_left hndK)
      have := hd_lt x; omega
    rcases lt_or_gt_of_ne fun e => hpq (hd_inj e) with hlt | hlt
    · exact hsub hkq hkp hlt
    · exact hsub hkp hkq hlt
  obtain ⟨M₀, hM₀⟩ := exists_modEq_finset Finset.univ (fun p => u p.1) a ha_cop
  let P := ∏ p : Fin m × Fin m, a p
  have hP : 0 < P := Finset.prod_pos fun p _ => by rw [ha_eq]; exact Nat.succ_pos _
  let M := M₀ + (N + 1) * P
  have hM_ge : N + 1 ≤ M := le_trans (Nat.le_mul_of_pos_right _ hP) (Nat.le_add_left _ _)
  have hu_le (i : Fin m) : u i ≤ N := by dsimp [u, N]; nlinarith [i.2, show m ≤ m ^ 2 by nlinarith]
  have hdvdL (p : Fin m × Fin m) : a p ∣ M - u p.1 := by
    have hMmod : M ≡ u p.1 [MOD a p] := by
      have h0 : (N + 1) * P % a p = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem a (Finset.mem_univ p)) _)
      exact (show M ≡ M₀ [MOD a p] by simp [Nat.ModEq, M, Nat.add_mod, h0]).trans (hM₀ p (Finset.mem_univ p))
    exact (Nat.modEq_iff_dvd' (le_trans (hu_le p.1) (by omega))).1 hMmod.symm
  have hdvdR (p : Fin m × Fin m) : a p ∣ M + v p.2 := by
    have : M + v p.2 = (M - u p.1) + a p := by dsimp [a]; have := hu_le p.1; omega
    exact this ▸ dvd_add (hdvdL p) dvd_rfl
  obtain ⟨fa, fb, _, hfb_inj, hfa_mem, hfb_mem, hdvd⟩ :=
    hr N A hA_sub hA_card ((M - N : ℕ) : ℝ) (by exact_mod_cast (show 1 ≤ M - N by omega))
  let B := (Finset.univ.image fun i : Fin m => M - u i) ∪ (Finset.univ.image fun j : Fin m => M + v j)
  have hfb_B (k : Fin r) : fb k ∈ B := by
    obtain ⟨p, _, hpa⟩ := Finset.mem_image.1 (hfa_mem k)
    have hdy : a p ∣ fb k := hpa ▸ hdvd k
    obtain ⟨hlo, hhi⟩ := hfb_mem k
    have hy1 : M - N < fb k := by exact_mod_cast hlo
    have hy2 : fb k < M + N := by
      have hMN : ((M - N : ℕ) : ℝ) + 2 * (N : ℝ) = ((M + N : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : N ≤ M)]; push_cast; ring
      rw [hMN] at hhi; exact_mod_cast hhi
    have huM := le_trans (hu_le p.1) (show N ≤ M by omega)
    have h1 : N < 2 * u p.1 + v p.2 := by
      have : 2 * u p.1 + v p.2 = N + (2 * (K * p.1.1) + K * (m * p.2.1) + 2) := by dsimp [u, v, N]; ring
      omega
    have h2 : N < u p.1 + 2 * v p.2 := by
      have : u p.1 + 2 * v p.2 = N + (K * p.1.1 + 2 * (K * (m * p.2.1)) + 1) := by dsimp [u, v, N]; ring
      omega
    have hap : a p = u p.1 + v p.2 := rfl
    rcases lt_trichotomy (fb k) (M - u p.1) with h | h | h
    · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (hdvdL p) hdy); omega
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, h.symm⟩)
    · rcases lt_trichotomy (fb k) (M + v p.2) with h' | h' | h'
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdy (hdvdL p)); omega
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p.2, Finset.mem_univ _, h'.symm⟩)
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdy (hdvdR p)); omega
  have hrB : r ≤ B.card := by
    simpa using Fintype.card_le_of_injective (fun k : Fin r => (⟨fb k, hfb_B k⟩ : B))
      fun _ _ h => hfb_inj (congrArg Subtype.val h)
  exact hrB.trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans_eq (by simp [two_mul])))
