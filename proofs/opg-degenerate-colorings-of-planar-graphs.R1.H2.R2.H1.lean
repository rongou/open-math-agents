import OMAReductions.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2

-- Step opg-degenerate-colorings-of-planar-graphs.R1.H2.R2.H1: hypothesis H1 of reduction opg-degenerate-colorings-of-planar-graphs.R1.H2.R2
-- Credit: @MatEE404
-- H1 := finite subgraphs of a rooted forest times a path have a degenerate five-coloring.
-- Proof: order vertices by rank = depth * M + col (M above every column) and color v by
-- (col v + 3 * depth v) mod 5. Adjacent vertices get different ranks and colors. The earlier
-- neighbors of v are its left neighbor in the row and up to three vertices in the parent row,
-- with colors c - 1 and c - 4, c - 3, c - 2 (mod 5) relative to v, so equal colors force equal
-- vertices. The in-file theorem BorodinOrder.of_earlier_colors then gives degeneracy.

namespace OMA.DegenerateForestPath

theorem rank_cmp {M d1 d2 c1 c2 : ℕ} (h1 : c1 < M) (h2 : c2 < M)
    (h : d1 * M + c1 < d2 * M + c2) : d1 < d2 ∨ (d1 = d2 ∧ c1 < c2) := by
  rcases lt_trichotomy d1 d2 with hd | hd | hd
  · exact Or.inl hd
  · subst hd
    right
    omega
  · exfalso
    have := Nat.mul_le_mul (show d2 + 1 ≤ d1 by omega) (le_refl M)
    rw [Nat.add_mul, one_mul] at this
    omega

end OMA.DegenerateForestPath

open OMA.DegenerateForestPath in
theorem OMA.solution : OMA.R_opg_degenerate_colorings_of_planar_graphs_R1_H2_R2.H1 := by
  intro m H hex
  obtain ⟨row, col, parent, depth, hinj, hadj⟩ := hex
  classical
  set M := (Finset.univ.sup col) + 1 with hM
  have hcol : ∀ x, col x < M := by
    intro x
    have := Finset.le_sup (f := col) (Finset.mem_univ x)
    omega
  let rank : Fin m → ℕ := fun x => depth (row x) * M + col x
  have hrank : ∀ x, rank x = depth (row x) * M + col x := fun x => rfl
  let f : Fin m → Fin 5 := fun x => ⟨(col x + 3 * depth (row x)) % 5, Nat.mod_lt _ (by norm_num)⟩
  have valid : ∀ {v w : Fin m}, H.Adj v w → f v ≠ f w := by
    intro v w h heq
    have e : (col v + 3 * depth (row v)) % 5 = (col w + 3 * depth (row w)) % 5 :=
      congrArg Fin.val heq
    rcases hadj v w h with ⟨hr, hc⟩ | ⟨_, hd, h1, h2⟩ | ⟨_, hd, h1, h2⟩
    · rw [hr] at e
      omega
    · omega
    · omega
  let C : H.Coloring (Fin 5) := SimpleGraph.Coloring.mk f valid
  have hCv : ∀ x, C x = f x := fun x => rfl
  have strict : ∀ v w, H.Adj v w → rank v ≠ rank w := by
    intro v w h heq
    rw [hrank, hrank] at heq
    have hv := hcol v
    have hw := hcol w
    rcases hadj v w h with ⟨hr, hc⟩ | ⟨_, hd, h1, h2⟩ | ⟨_, hd, h1, h2⟩
    · rw [hr] at heq
      omega
    · rw [hd, Nat.add_mul, one_mul] at heq
      omega
    · rw [hd, Nat.add_mul, one_mul] at heq
      omega
  have earlier : ∀ v x, H.Adj v x → rank x < rank v →
      (row x = row v ∧ col x + 1 = col v) ∨
      (parent (row v) = row x ∧ depth (row v) = depth (row x) + 1 ∧
        col v ≤ col x + 1 ∧ col x ≤ col v + 1) := by
    intro v x h hlt
    rw [hrank, hrank] at hlt
    have hv := hcol v
    have hx := hcol x
    rcases hadj v x h with ⟨hr, hc⟩ | hp | ⟨_, hd, h1, h2⟩
    · left
      rw [hr] at hlt
      refine ⟨hr.symm, ?_⟩
      omega
    · exact Or.inr hp
    · exfalso
      rw [hd, Nat.add_mul, one_mul] at hlt
      omega
  have different : ∀ v a b, H.Adj v a → H.Adj v b → rank a < rank v → rank b < rank v →
      C a = C b → a = b := by
    intro v a b hva hvb ha hb hC
    have e : (col a + 3 * depth (row a)) % 5 = (col b + 3 * depth (row b)) % 5 := by
      rw [hCv, hCv] at hC
      exact congrArg Fin.val hC
    apply hinj
    show (row a, col a) = (row b, col b)
    rcases earlier v a hva ha with ⟨hra, hca⟩ | ⟨hra, hda, h1, h2⟩ <;>
      rcases earlier v b hvb hb with ⟨hrb, hcb⟩ | ⟨hrb, hdb, h3, h4⟩
    · rw [hra, hrb]
      congr 1
      omega
    · exfalso
      rw [hra] at e
      omega
    · exfalso
      rw [hrb] at e
      omega
    · have hr : row a = row b := hra.symm.trans hrb
      rw [hr] at e ⊢
      congr 1
      omega
  exact ⟨C, fun K _ _ => BorodinOrder.of_earlier_colors C rank strict different K⟩
