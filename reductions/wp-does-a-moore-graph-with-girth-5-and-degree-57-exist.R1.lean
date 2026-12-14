import OMAStatements.S_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist

namespace OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R1

open scoped BigOperators
open OMA.S_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist

/-- Spectral Hoffman-Singleton existence hypothesis: there is a symmetric, zero-diagonal
`{0, 1}`-valued `3250 x 3250` matrix with all row sums equal to `57`, irreducible (connected),
satisfying the cubic Hoffman-Singleton polynomial `(A - 57 I)(A^2 + A - 56 I) = 0`. -/
def H1 : Prop :=
  ∃ A : Matrix (Fin 3250) (Fin 3250) ℝ,
    (∀ i j, A i j = A j i) ∧
    (∀ i, A i i = 0) ∧
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i, ∑ j : Fin 3250, A i j = 57) ∧
    (∀ S : Finset (Fin 3250), S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v, v ∉ S ∧ A u v = 1) ∧
    (A - (57 : ℝ) • (1 : Matrix (Fin 3250) (Fin 3250) ℝ)) *
      (A * A + A - (56 : ℝ) • (1 : Matrix (Fin 3250) (Fin 3250) ℝ)) = 0

/-- Simplicity of the top eigenvalue for connected `57`-regular `{0, 1}`-matrices:
every `57`-eigenvector of an irreducible symmetric `{0, 1}`-matrix with row sum `57` is constant. -/
def H2 : Prop :=
  ∀ A : Matrix (Fin 3250) (Fin 3250) ℝ,
    (∀ i j, A i j = A j i) →
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∀ i, ∑ j : Fin 3250, A i j = 57) →
    (∀ S : Finset (Fin 3250), S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, ∃ v, v ∉ S ∧ A u v = 1) →
    ∀ v : Fin 3250 → ℝ,
      (∀ i, ∑ j : Fin 3250, A i j * v j = 57 * v i) →
      ∀ i j, v i = v j

private lemma entry_nonneg {A : Matrix (Fin 3250) (Fin 3250) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (i j : Fin 3250) : 0 ≤ A i j := by
  rcases h01 i j with h | h <;> linarith

private lemma prod_nonneg {A : Matrix (Fin 3250) (Fin 3250) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (i k j : Fin 3250) : 0 ≤ A i k * A k j :=
  mul_nonneg (entry_nonneg h01 i k) (entry_nonneg h01 k j)

theorem main : H1 → H2 → type_of% @OMA.S_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist.main := by
  classical
  rintro ⟨A, hSymm, hDiag, h01, hRow, hConn, hCubic⟩ hPF
  let I : Matrix (Fin 3250) (Fin 3250) ℝ := 1
  let B : Matrix (Fin 3250) (Fin 3250) ℝ := A * A + A - (56 : ℝ) • I
  have hAB : A * B = (57 : ℝ) • B := by
    have hsub : A * B - (57 : ℝ) • B = 0 := by
      have h1 : (A - (57 : ℝ) • I) * B = A * B - ((57 : ℝ) • I) * B := Matrix.sub_mul A _ B
      have h2 : ((57 : ℝ) • I) * B = (57 : ℝ) • B := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [← h2, ← h1]
      exact hCubic
    exact sub_eq_zero.mp hsub
  have hB_col_const : ∀ j i₁ i₂ : Fin 3250, B i₁ j = B i₂ j := by
    intro j
    apply hPF A hSymm h01 hRow hConn (fun i => B i j)
    intro i
    have hmul : (A * B) i j = ((57 : ℝ) • B) i j := congrFun (congrFun hAB i) j
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hmul
  have hB_symm : ∀ i j : Fin 3250, B i j = B j i := by
    intro i j
    have hAA : (A * A) i j = (A * A) j i := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [hSymm i k, hSymm k j, mul_comm]
    have hI : I i j = I j i := by
      simp only [I, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h']
    simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hAA, hSymm i j, hI]
  have hB_all_const : ∀ i j : Fin 3250, B i j = B 0 0 := by
    intro i j
    calc
      B i j = B 0 j := hB_col_const j i 0
      _ = B j 0 := hB_symm 0 j
      _ = B 0 0 := hB_col_const 0 j 0
  have hB_val : B 0 0 = 1 := by
    have hsum1 : ∑ j : Fin 3250, B 0 j = (3250 : ℝ) * B 0 0 := by
      calc
        ∑ j : Fin 3250, B 0 j = ∑ _j : Fin 3250, B 0 0 :=
          Finset.sum_congr rfl (fun j _ => hB_all_const 0 j)
        _ = (3250 : ℝ) * B 0 0 := by simp
    have hsumAA : ∑ j : Fin 3250, (A * A) 0 j = 3249 := by
      calc
        ∑ j : Fin 3250, (A * A) 0 j
            = ∑ j : Fin 3250, ∑ k : Fin 3250, A 0 k * A k j := by
              simp [Matrix.mul_apply]
        _ = ∑ k : Fin 3250, ∑ j : Fin 3250, A 0 k * A k j := Finset.sum_comm
        _ = ∑ k : Fin 3250, A 0 k * ∑ j : Fin 3250, A k j := by
              refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ k : Fin 3250, A 0 k * 57 := by
              refine Finset.sum_congr rfl (fun k _ => by rw [hRow k])
        _ = (∑ k : Fin 3250, A 0 k) * 57 := (Finset.sum_mul _ _ _).symm
        _ = 57 * 57 := by rw [hRow 0]
        _ = 3249 := by norm_num
    have hsumI : ∑ j : Fin 3250, I 0 j = 1 := by
      simp [I, Matrix.one_apply]
    have hsum2 : ∑ j : Fin 3250, B 0 j = 3250 := by
      have hdecomp : ∑ j : Fin 3250, B 0 j =
          (∑ j : Fin 3250, (A * A) 0 j) + (∑ j : Fin 3250, A 0 j) -
            56 * (∑ j : Fin 3250, I 0 j) := by
        simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hdecomp, hsumAA, hRow 0, hsumI]
      norm_num
    linarith
  have hMooreEq : ∀ i j : Fin 3250, i ≠ j →
      (∑ k : Fin 3250, A i k * A k j) + A i j = 1 := by
    intro i j hij
    have hBij : B i j = 1 := by rw [hB_all_const i j, hB_val]
    have hIij : I i j = 0 := by simp [I, hij]
    have hexp : B i j = (∑ k : Fin 3250, A i k * A k j) + A i j - 56 * I i j := by
      simp [B, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  let G : SimpleGraph (Fin 3250) := {
    Adj := fun u v => A u v = 1
    symm := ⟨fun u v h => by rw [hSymm v u]; exact h⟩
    loopless := ⟨fun v h => by have hd := hDiag v; linarith⟩
  }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro v
    have hcast : ((Finset.univ.filter (fun w : Fin 3250 => G.Adj v w)).card : ℝ) = 57 := by
      have hsum_ind : ∑ w : Fin 3250, A v w =
          ∑ w : Fin 3250, if G.Adj v w then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro w _
        by_cases hadj : G.Adj v w
        · rw [if_pos hadj]; exact hadj
        · rcases h01 v w with h0 | h1
          · rw [if_neg hadj, h0]
          · exact False.elim (hadj h1)
      have hfilt : (∑ w : Fin 3250, if G.Adj v w then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun w : Fin 3250 => G.Adj v w)).card : ℝ) := by
        rw [Finset.sum_boole]
      rw [← hfilt, ← hsum_ind, hRow v]
    exact_mod_cast hcast
  · intro a b c ⟨hab, hbc, hca⟩
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have heq := hMooreEq a b hab_ne
    have hAab : A a b = 1 := hab
    have hsum0 : ∑ k : Fin 3250, A a k * A k b = 0 := by linarith
    have hle : A a c * A c b ≤ ∑ k : Fin 3250, A a k * A k b :=
      Finset.single_le_sum (fun k _ => prod_nonneg h01 a k b) (Finset.mem_univ c)
    have hAac : A a c = 1 := by rw [hSymm a c]; exact hca
    have hAcb : A c b = 1 := by rw [hSymm c b]; exact hbc
    rw [hAac, hAcb, hsum0] at hle
    norm_num at hle
  · intro a b c d hab hbc hcd hda ⟨hac, hbd⟩
    have hno_ac : ¬ G.Adj a c := by
      intro hac_adj
      have heq := hMooreEq a c hac
      have hAac : A a c = 1 := hac_adj
      have hsum0 : ∑ k : Fin 3250, A a k * A k c = 0 := by linarith
      have hle : A a b * A b c ≤ ∑ k : Fin 3250, A a k * A k c :=
        Finset.single_le_sum (fun k _ => prod_nonneg h01 a k c) (Finset.mem_univ b)
      have hAab : A a b = 1 := hab
      have hAbc : A b c = 1 := hbc
      rw [hAab, hAbc, hsum0] at hle
      norm_num at hle
    have hAac0 : A a c = 0 := by
      rcases h01 a c with h0 | h1
      · exact h0
      · exact False.elim (hno_ac h1)
    have heq := hMooreEq a c hac
    have hsum1 : ∑ k : Fin 3250, A a k * A k c = 1 := by linarith
    have hpair_le : ∑ k ∈ ({b, d} : Finset (Fin 3250)), A a k * A k c ≤
        ∑ k : Fin 3250, A a k * A k c :=
      Finset.sum_le_univ_sum_of_nonneg (fun k => prod_nonneg h01 a k c)
    have hpair_val : ∑ k ∈ ({b, d} : Finset (Fin 3250)), A a k * A k c = 2 := by
      rw [Finset.sum_pair hbd]
      have hAab : A a b = 1 := hab
      have hAbc : A b c = 1 := hbc
      have hAad : A a d = 1 := by rw [hSymm a d]; exact hda
      have hAdc : A d c = 1 := by rw [hSymm d c]; exact hcd
      rw [hAab, hAbc, hAad, hAdc]
      norm_num
    linarith

end OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R1
