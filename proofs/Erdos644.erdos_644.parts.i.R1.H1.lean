import OMAReductions.R_Erdos644_erdos_644_parts_i_R1

/-! Apply the two estimates to the least integer transversal bound, then clear the error term. -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_i_R1.H1 := by
  classical
  rintro ⟨upper, lower⟩
  refine isLittleO_iff.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / (3*ε))
  have pos : 0 < (m : ℝ) := (by positivity : 0 < 4 / (3*ε)).trans hm
  have hnat : 1 ≤ m := mod_cast pos
  have gap := (div_lt_iff₀ (by positivity : 0 < 3*ε)).1 hm
  obtain ⟨U, hu⟩ := upper m hnat
  obtain ⟨L, hl⟩ := lower m hnat
  refine eventually_atTop.2 ⟨max U L, fun k hk => ?_⟩
  let valid (b : ℕ) := ∀ (V : Type) (F : Set (Finset V)), (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (E : Set _) ⊆ F → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) → F.HasFiniteTransversal b
  have works : valid ((3*m+4)*k/(4*m)) := by
    intro V F hF hE
    obtain ⟨T, ht, hits⟩ := hu k (by omega) V F hF hE
    exact ⟨T, (Nat.le_div_iff_mul_le (by omega)).2 (by simpa only [mul_comm T.card (4*m)] using ht), hits⟩
  have ex : ∃ b, valid b := ⟨_, works⟩
  let b := Nat.find ex
  have eqn : Hypergraph.subfamilyTransversalBound k 7 2 = (b : ℕ∞) :=
    le_antisymm (iInf₂_le b (Nat.find_spec ex)) (le_iInf₂ fun j hj => mod_cast Nat.find_min' ex hj)
  have hi : 4*m*b ≤ (3*m+4)*k := mul_comm (4*m) b ▸ (Nat.le_div_iff_mul_le (by omega)).1 (Nat.find_min' ex works)
  obtain ⟨V, F, hF, hE, bad⟩ := hl k (by omega)
  obtain ⟨T, size, hits⟩ := Nat.find_spec ex V F hF hE
  have lo : 3*m*k ≤ 4*m*b + 4*k :=
    (bad T hits).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)
  have : 4*(m:ℝ)*b ≤ (3*m+4)*k := mod_cast hi
  have : 3*(m:ℝ)*k ≤ 4*m*b + 4*k := mod_cast lo
  simp only [Pi.sub_apply, eqn, ENat.toNat_natCast, Real.norm_eq_abs, abs_le,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 3/4*k)]
  constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith [mul_le_mul_of_nonneg_right gap.le k.cast_nonneg]
