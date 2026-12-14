import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1

-- Step Erdos61.erdos_61.R2.H2.R1.H1
-- Credit: @AssamTx

/-!
# Proof of `Erdos61.erdos_61.R2.H2.R1.H1`

Proves the small-graph (`m ≤ 3`) Erdős–Hajnal bound, complement symmetry, and half-edge-density
dichotomy for `Erdos61.erdos_61.R2.H2.R1.H1`.
-/

namespace OMA.Erdos61R2H2R1H1

open Filter SimpleGraph
open scoped Classical

private lemma compl_sym (m : ℕ) (H : SimpleGraph (Fin m))
    (h : ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, Hᶜ = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  obtain ⟨k, hk, hev⟩ := h
  refine ⟨k, hk, hev.mono fun n hn G hG => ?_⟩
  have hGc : ¬∃ g : Fin m ↪ Fin n, Hᶜ = Gᶜ.comap g := by
    rintro ⟨g, hg⟩
    have hcom : Gᶜ.comap g = (G.comap g)ᶜ := by
      ext x y; simp [comap_adj, compl_adj, g.injective.ne_iff]
    rw [hcom] at hg
    exact hG ⟨g, by simpa using congrArg compl hg⟩
  simpa [indepNum_compl, cliqueNum_compl, or_comm] using hn Gᶜ hGc

private lemma greedy {n B : ℕ} (G : SimpleGraph (Fin n))
    (hB : ∀ v, (insert v (Finset.univ.filter (G.Adj v))).card ≤ B) :
    n ≤ G.indepNum * B := by
  have aux : ∀ S : Finset (Fin n), ∃ I ⊆ S, G.IsIndepSet (I : Set (Fin n)) ∧ S.card ≤ I.card * B := by
    intro S
    induction hc : S.card using Nat.strong_induction_on generalizing S with
    | _ c ih =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact ⟨∅, Finset.empty_subset _, by simp, by simp [← hc]⟩
      · let S' := S.filter fun u => u ≠ v ∧ ¬G.Adj v u
        have hsub : S' ⊆ S := Finset.filter_subset _ _
        have hv' : v ∉ S' := by simp [S']
        have hlt : S'.card < c := hc ▸ Finset.card_lt_card ⟨hsub, fun h => hv' (h hv)⟩
        obtain ⟨I, hIS, hIind, hIc⟩ := ih _ hlt S' rfl
        have hvI : v ∉ I := fun h => hv' (hIS h)
        refine ⟨insert v I, Finset.insert_subset hv (hIS.trans hsub), ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hIS hy')).2.2
          · exact fun h => (Finset.mem_filter.mp (hIS hx')).2.2 h.symm
          · exact hIind hx' hy' hxy
        · have hdiff : S \ S' ⊆ insert v (Finset.univ.filter (G.Adj v)) := by
            intro u hu
            obtain ⟨huS, huN⟩ := Finset.mem_sdiff.mp hu
            by_cases huv : u = v
            · exact Finset.mem_insert.mpr (Or.inl huv)
            · have hadj : G.Adj v u := by
                by_contra hna; exact huN (Finset.mem_filter.mpr ⟨huS, huv, hna⟩)
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
          have hle := (Finset.card_le_card hdiff).trans (hB v)
          have hsum := Finset.card_sdiff_add_card_eq_card hsub
          rw [Finset.card_insert_of_notMem hvI, Nat.add_mul, one_mul]
          omega
  obtain ⟨I, _, hI, hIc⟩ := aux Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hIc
  exact hIc.trans (Nat.mul_le_mul_right B hI.card_le_indepNum)

private lemma k3_case (H : SimpleGraph (Fin 3)) (h01 : H.Adj 0 1) (h02 : H.Adj 0 2) (h12 : H.Adj 1 2) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin 3 ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  refine ⟨3, by decide, eventually_atTop.mpr ⟨4, fun n hn G hG => Or.inl ?_⟩⟩
  have htf : ∀ a b c : Fin n, G.Adj a b → G.Adj a c → ¬G.Adj b c := by
    intro a b c hab hac hbc
    let f : Fin 3 → Fin n := ![a, b, c]
    have hne : ∀ i j : Fin 3, i ≠ j → G.Adj (f i) (f j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hij ⊢
    refine hG ⟨⟨f, fun i j h => by_contra fun hij => G.ne_of_adj (hne i j hij) h⟩, ?_⟩
    ext i j
    simp only [comap_adj]
    refine ⟨fun h => hne i j (H.ne_of_adj h), fun h => ?_⟩
    have hij : i ≠ j := fun e => G.ne_of_adj h (congrArg f e)
    fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h01.symm, h02.symm, h12.symm] at hij ⊢
  have hlin : n ≤ G.indepNum * (G.indepNum + 1) := greedy G fun v => by
    have hN : G.IsIndepSet ((Finset.univ.filter (G.Adj v) : Finset (Fin n)) : Set (Fin n)) :=
      fun x hx y hy _ => htf v x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hN.card_le_indepNum 1)
  have h2 : 2 ≤ G.indepNum := by
    by_contra! h
    interval_cases G.indepNum <;> simp at hlin <;> omega
  calc n ≤ G.indepNum * (G.indepNum + 1) := hlin
    _ ≤ G.indepNum * G.indepNum ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = G.indepNum ^ 3 := by ring

private lemma p3_case (H : SimpleGraph (Fin 3)) (p c q : Fin 3)
    (hpc : p ≠ c) (hcq : c ≠ q) (hpq : p ≠ q)
    (h1 : H.Adj p c) (h2 : H.Adj c q) (h3 : ¬H.Adj p q) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin 3 ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  have hcov : ∀ t : Fin 3, t = p ∨ t = c ∨ t = q := fun t => by omega
  have h3' : ¬H.Adj q p := fun h => h3 h.symm
  refine ⟨3, by decide, eventually_atTop.mpr ⟨0, fun n _ G hG => ?_⟩⟩
  have hp3 : ∀ a b d : Fin n, a ≠ d → G.Adj a b → G.Adj b d → G.Adj a d := by
    intro a b d had hab hbd
    by_contra hnad
    have hnad' : ¬G.Adj d a := fun h => hnad h.symm
    let f : Fin 3 → Fin n := fun t => if t = p then a else if t = c then b else d
    have hfp : f p = a := if_pos rfl
    have hfc : f c = b := by simp [f, hpc.symm]
    have hfq : f q = d := by simp [f, hpq.symm, hcq.symm]
    have hinj : Function.Injective f := by
      intro x y hxy
      rcases hcov x with rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl <;>
        simp [hfp, hfc, hfq] at hxy ⊢
      · exact absurd hxy (G.ne_of_adj hab)
      · exact absurd hxy had
      · exact absurd hxy.symm (G.ne_of_adj hab)
      · exact absurd hxy (G.ne_of_adj hbd)
      · exact absurd hxy.symm had
      · exact absurd hxy.symm (G.ne_of_adj hbd)
    refine hG ⟨⟨f, hinj⟩, ?_⟩
    ext x y
    rcases hcov x with rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl <;>
      simp [comap_adj, hfp, hfc, hfq, h1, h2, h3, h3', h1.symm, h2.symm,
        hab, hbd, hab.symm, hbd.symm, hnad, hnad']
  have hprod : n ≤ G.indepNum * G.cliqueNum := greedy G fun v => by
    have hcl : G.IsClique ((insert v (Finset.univ.filter (G.Adj v)) : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp hy').2
      · exact (Finset.mem_filter.mp hx').2.symm
      · exact hp3 x v y hxy (Finset.mem_filter.mp hx').2.symm (Finset.mem_filter.mp hy').2
    exact hcl.card_le_cliqueNum
  have hsq : ∀ x : ℕ, x * x ≤ x ^ 3 := fun x => by
    cases x with
    | zero => decide
    | succ x =>
      calc (x + 1) * (x + 1) = (x + 1) * (x + 1) * 1 := (mul_one _).symm
        _ ≤ (x + 1) * (x + 1) * (x + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos x)
        _ = (x + 1) ^ 3 := by ring
  rcases le_total G.indepNum G.cliqueNum with hle | hle
  · right; exact hprod.trans ((Nat.mul_le_mul_right _ hle).trans (hsq _))
  · left; exact hprod.trans ((Nat.mul_le_mul_left _ hle).trans (hsq _))

private lemma small_m (m : ℕ) (hm : m ≤ 3) (H : SimpleGraph (Fin m)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  match m with
  | 0 =>
    refine ⟨1, by decide, eventually_atTop.mpr ⟨0, fun n _ G hG => ?_⟩⟩
    exact absurd ⟨⟨Fin.elim0, fun x => x.elim0⟩, by ext x; exact x.elim0⟩ hG
  | 1 =>
    refine ⟨1, by decide, eventually_atTop.mpr ⟨1, fun n hn G hG => ?_⟩⟩
    refine absurd ⟨⟨fun _ => ⟨0, by omega⟩, fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩ hG
    ext x y; cases Subsingleton.elim x y; simp
  | 2 =>
    have hK2 : ∀ H' : SimpleGraph (Fin 2), H'.Adj 0 1 →
        ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
          (¬∃ g : Fin 2 ↪ Fin n, H' = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
      intro H' h01
      refine ⟨1, by decide, eventually_atTop.mpr ⟨0, fun n _ G hG => Or.inl ?_⟩⟩
      rw [pow_one]
      have hind : G.IsIndepSet ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
        intro u _ v _ _ huv
        let f : Fin 2 → Fin n := ![u, v]
        have hinj : Function.Injective f := by
          intro i j h; fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
          · exact absurd h (G.ne_of_adj huv)
          · exact absurd h.symm (G.ne_of_adj huv)
        refine hG ⟨⟨f, hinj⟩, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [f, h01, h01.symm, huv, huv.symm]
      simpa [Fintype.card_fin] using hind.card_le_indepNum
    by_cases h01 : H.Adj 0 1
    · exact hK2 H h01
    · exact compl_sym 2 H (hK2 Hᶜ ⟨by decide, h01⟩)
  | 3 =>
    by_cases h01 : H.Adj 0 1 <;> by_cases h02 : H.Adj 0 2 <;> by_cases h12 : H.Adj 1 2
    · exact k3_case H h01 h02 h12
    · exact p3_case H 1 0 2 (by decide) (by decide) (by decide) h01.symm h02 h12
    · exact p3_case H 0 1 2 (by decide) (by decide) (by decide) h01 h12 h02
    · exact compl_sym 3 H (p3_case Hᶜ 0 2 1 (by decide) (by decide) (by decide)
        ⟨by decide, h02⟩ ⟨by decide, fun h => h12 h.symm⟩ fun h => h.2 h01)
    · exact p3_case H 0 2 1 (by decide) (by decide) (by decide) h02 h12.symm h01
    · exact compl_sym 3 H (p3_case Hᶜ 0 1 2 (by decide) (by decide) (by decide)
        ⟨by decide, h01⟩ ⟨by decide, h12⟩ fun h => h.2 h02)
    · exact compl_sym 3 H (p3_case Hᶜ 1 0 2 (by decide) (by decide) (by decide)
        ⟨by decide, fun h => h01 h.symm⟩ ⟨by decide, h02⟩ fun h => h.2 h12)
    · exact compl_sym 3 H (k3_case Hᶜ ⟨by decide, h01⟩ ⟨by decide, h02⟩ ⟨by decide, h12⟩)
  | _ + 4 => omega

private lemma half_edges (m : ℕ) (H : SimpleGraph (Fin m)) :
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) ∨
    2 * (Finset.univ.filter fun p : Fin m × Fin m => Hᶜ.Adj p.1 p.2).card ≤ m * (m - 1) := by
  let A := Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2
  let B := Finset.univ.filter fun p : Fin m × Fin m => Hᶜ.Adj p.1 p.2
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun p hA hB => (Finset.mem_filter.mp hB).2.2 (Finset.mem_filter.mp hA).2
  have hun : A ∪ B = (Finset.univ : Finset (Fin m)).offDiag := by
    ext ⟨i, j⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, compl_adj]
    exact ⟨fun h => h.elim H.ne_of_adj And.left, fun h => (em (H.Adj i j)).imp_right (fun hna => ⟨h, hna⟩)⟩
  have hsum : A.card + B.card = m * (m - 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  change 2 * A.card ≤ m * (m - 1) ∨ 2 * B.card ≤ m * (m - 1)
  omega

end OMA.Erdos61R2H2R1H1

open OMA.Erdos61R2H2R1H1 in
theorem OMA.solution : OMA.R_Erdos61_erdos_61_R2_H2_R1.H1 :=
  ⟨small_m, compl_sym, half_edges⟩
