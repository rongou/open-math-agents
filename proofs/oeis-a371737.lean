import OMAStatements.S_oeis_a371737
open Finset

/-!
Proof of A371737 Conjecture (1): for n >= 1, a(n) = 0 iff n is in A327782.

Both `a n > 0` and `¬ InA327782 n` are equivalent to the existence of `s >= 1`
such that `s ∣ n`, `2 <= n / s`, and `n / s <= (s + 1) / 2`.
-/

namespace OMA.S_oeis_a371737.Proof

private lemma sum_Icc_one (m : ℕ) : 2 * (Finset.Icc 1 m).sum id = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    simp only [id_eq] at ih ⊢
    linarith

private lemma card_mul_le_two_sum :
    ∀ (m : ℕ) (T : Finset ℕ), T.card = m → (∀ x ∈ T, 0 < x) → m * (m + 1) ≤ 2 * T.sum id := by
  intro m
  induction m with
  | zero =>
    intro T _ _
    simp
  | succ m ih =>
    intro T hcard hpos
    have hne : T.Nonempty := card_pos.mp (by omega)
    let M := T.max' hne
    have hM_mem : M ∈ T := max'_mem T hne
    have hT_sub : T ⊆ Finset.Icc 1 M := by
      intro x hx
      exact mem_Icc.mpr ⟨hpos x hx, le_max' T x hx⟩
    have hm_le_M : m + 1 ≤ M := by
      calc m + 1 = T.card := hcard.symm
        _ ≤ (Finset.Icc 1 M).card := card_le_card hT_sub
        _ = M := by simp
    have herase_card : (T.erase M).card = m := by
      rw [card_erase_of_mem hM_mem, hcard]
      simp
    have herase_pos : ∀ x ∈ T.erase M, 0 < x := fun x hx => hpos x (mem_of_mem_erase hx)
    have hih := ih (T.erase M) herase_card herase_pos
    have hsum : (T.erase M).sum id + M = T.sum id := by
      have := add_sum_erase T id hM_mem
      simpa [id_eq, Nat.add_comm] using this
    linarith

private lemma exists_s_of_quanimous {n : ℕ} (hn : 1 ≤ n)
    (hy : ∃ y ∈ strictPartitions n, Quanimous y) :
    ∃ s : ℕ, 1 ≤ s ∧ s ∣ n ∧ 2 ≤ n / s ∧ n / s ≤ (s + 1) / 2 := by
  rcases hy with ⟨y, hy_mem, B, hB_card, hB_ne, hB_disj, hB_union, s, hB_sum⟩
  have hy_sub : y ⊆ Finset.Icc 1 n := (mem_filter.mp hy_mem).1 |> mem_powerset.mp
  have hy_sum : y.sum id = n := (mem_filter.mp hy_mem).2
  have hn_eq : B.card * s = n := by
    calc B.card * s = B.sum (fun _ => s) := by simp
      _ = B.sum (fun b => b.sum id) := sum_congr rfl (fun b hb => (hB_sum b hb).symm)
      _ = (B.biUnion id).sum id := (sum_biUnion (fun b hb c hc hbc => hB_disj b hb c hc hbc)).symm
      _ = y.sum id := by rw [hB_union]
      _ = n := hy_sum
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_zero : s = 0 := by omega
    rw [hs_zero, mul_zero] at hn_eq
    omega
  have hs_dvd : s ∣ n := ⟨B.card, by rw [← hn_eq, mul_comm]⟩
  have hdiv : n / s = B.card := by
    rw [← hn_eq]
    exact Nat.mul_div_left B.card hs_pos
  have hcard_ge_two : ∀ b ∈ B, b ≠ ({s} : Finset ℕ) → 2 ≤ b.card := by
    intro b hb hne_s
    have hge1 : 1 ≤ b.card := Finset.Nonempty.card_pos (hB_ne b hb)
    by_contra hlt2
    have hcard1 : b.card = 1 := by omega
    rcases card_eq_one.mp hcard1 with ⟨x, rfl⟩
    have hx : x = s := by simpa using hB_sum {x} hb
    exact hne_s (by rw [hx])
  have hy_card_lb : 2 * B.card - 1 ≤ y.card := by
    have hcard_eq : y.card = B.sum card := by
      rw [← hB_union]
      exact card_biUnion (fun b hb c hc hbc => hB_disj b hb c hc hbc)
    rw [hcard_eq]
    by_cases hs_mem : ({s} : Finset ℕ) ∈ B
    · have hsum_erase : B.sum card = 1 + (B.erase {s}).sum card := by
        have := add_sum_erase B card hs_mem
        simpa using this.symm
      have herase_lb : 2 * (B.erase {s}).card ≤ (B.erase {s}).sum card := by
        calc 2 * (B.erase {s}).card
            = (B.erase {s}).sum (fun _ => 2) := by simp [mul_comm]
          _ ≤ (B.erase {s}).sum card := by
              refine sum_le_sum (fun b hb => ?_)
              exact hcard_ge_two b (mem_of_mem_erase hb) (ne_of_mem_erase hb)
      have herase_card : (B.erase {s}).card = B.card - 1 := card_erase_of_mem hs_mem
      omega
    · have hB_lb : 2 * B.card ≤ B.sum card := by
        calc 2 * B.card = B.sum (fun _ => 2) := by simp [mul_comm]
          _ ≤ B.sum card := by
              refine sum_le_sum (fun b hb => ?_)
              exact hcard_ge_two b hb (fun h => hs_mem (h ▸ hb))
      omega
  have hy_pos : ∀ x ∈ y, 0 < x := fun x hx => (mem_Icc.mp (hy_sub hx)).1
  have hsum_lb := card_mul_le_two_sum y.card y rfl hy_pos
  have hchain : (2 * B.card - 1) * (2 * B.card) ≤ 2 * (B.card * s) := by
    have h1 : (2 * B.card - 1) * (2 * B.card) ≤ y.card * (y.card + 1) := by
      apply Nat.mul_le_mul hy_card_lb
      omega
    linarith
  have hmul_le : 2 * B.card * (2 * B.card - 1) ≤ 2 * B.card * s := by
    calc 2 * B.card * (2 * B.card - 1)
        = (2 * B.card - 1) * (2 * B.card) := Nat.mul_comm _ _
      _ ≤ 2 * (B.card * s) := hchain
      _ = 2 * B.card * s := by ring
  have hk_le : 2 * B.card - 1 ≤ s := Nat.le_of_mul_le_mul_left hmul_le (by omega)
  refine ⟨s, hs_pos, hs_dvd, ?_, ?_⟩
  · rw [hdiv]; exact hB_card
  · rw [hdiv]; omega

private lemma exists_s_of_not_inA327782 {n : ℕ} (hn : 1 ≤ n) (hnot : ¬ InA327782 n) :
    ∃ s : ℕ, 1 ≤ s ∧ s ∣ n ∧ 2 ≤ n / s ∧ n / s ≤ (s + 1) / 2 := by
  have hT : ∃ T : Finset ℕ, 2 ≤ T.card ∧ (∀ x ∈ T, 0 < x) ∧ T.sum id = n ∧
      ∃ L ∈ T, (∀ x ∈ T, x ≤ L) ∧ L ∣ n := by
    by_contra h
    exact hnot ⟨hn, h⟩
  rcases hT with ⟨T, hT_card, hT_pos, hT_sum, L, hL_mem, hL_max, hL_dvd⟩
  have hL_pos : 1 ≤ L := hT_pos L hL_mem
  rcases hL_dvd with ⟨k, hk_eq⟩
  have hk_div : n / L = k := by
    rw [hk_eq, mul_comm]
    exact Nat.mul_div_left k hL_pos
  have hL_lt_n : L < n := by
    have herase_card : 1 ≤ (T.erase L).card := by
      rw [card_erase_of_mem hL_mem]
      omega
    rcases card_pos.mp (by omega : 0 < (T.erase L).card) with ⟨x, hx⟩
    have hx_pos : 0 < x := hT_pos x (mem_of_mem_erase hx)
    have hle : x ≤ (T.erase L).sum id :=
      single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    have hsum : (T.erase L).sum id + L = T.sum id := by
      have := add_sum_erase T id hL_mem
      simpa [id_eq, Nat.add_comm] using this
    omega
  have hk_ge2 : 2 ≤ k := by
    by_contra hk_lt
    have hk_le1 : k ≤ 1 := by omega
    have hn_le_L : n ≤ L := by
      calc n = L * k := hk_eq
        _ ≤ L * 1 := Nat.mul_le_mul_left L hk_le1
        _ = L := mul_one L
    omega
  have hT_sub : T ⊆ Finset.Icc 1 L := fun x hx => mem_Icc.mpr ⟨hT_pos x hx, hL_max x hx⟩
  have hn_le_sum : 2 * n ≤ L * (L + 1) := by
    calc 2 * n = 2 * T.sum id := by rw [hT_sum]
      _ ≤ 2 * (Finset.Icc 1 L).sum id := Nat.mul_le_mul_left 2 (sum_le_sum_of_subset hT_sub)
      _ = L * (L + 1) := sum_Icc_one L
  have h2k_le : L * (2 * k) ≤ L * (L + 1) := by
    calc L * (2 * k) = 2 * (L * k) := by ring
      _ = 2 * n := by rw [← hk_eq]
      _ ≤ L * (L + 1) := hn_le_sum
  have hk_le : 2 * k ≤ L + 1 := Nat.le_of_mul_le_mul_left h2k_le hL_pos
  refine ⟨L, hL_pos, ⟨k, hk_eq⟩, ?_, ?_⟩
  · rw [hk_div]; exact hk_ge2
  · rw [hk_div]; omega

private lemma witnesses_of_exists_s {n : ℕ}
    (hs : ∃ s : ℕ, 1 ≤ s ∧ s ∣ n ∧ 2 ≤ n / s ∧ n / s ≤ (s + 1) / 2) :
    (∃ y ∈ strictPartitions n, Quanimous y) ∧ ¬ InA327782 n := by
  rcases hs with ⟨s, hs_pos, hs_dvd, hk_ge2, hk_le⟩
  let k := n / s
  have hks : k * s = n := Nat.div_mul_cancel hs_dvd
  have h2k_le : 2 * k ≤ s + 1 := by omega
  let f : ℕ → Finset ℕ := fun i => {i, s - i}
  let Bpairs : Finset (Finset ℕ) := (Finset.Icc 1 (k - 1)).image f
  let B : Finset (Finset ℕ) := insert {s} Bpairs
  let y : Finset ℕ := B.biUnion id
  have hpair_lt : ∀ i ∈ Finset.Icc 1 (k - 1), i < s - i ∧ s - i < s := by
    intro i hi
    have hi_mem := mem_Icc.mp hi
    omega
  have hs_not_mem : ({s} : Finset ℕ) ∉ Bpairs := by
    intro hmem
    rcases mem_image.mp hmem with ⟨i, hi, his⟩
    have hlt := hpair_lt i hi
    have hi_in : i ∈ ({s} : Finset ℕ) := by
      rw [← his]
      exact mem_insert_self i {s - i}
    rw [mem_singleton] at hi_in
    omega
  have hf_inj : ∀ i ∈ Finset.Icc 1 (k - 1), ∀ j ∈ Finset.Icc 1 (k - 1), f i = f j → i = j := by
    intro i hi j hj hij
    have hlt_i := hpair_lt i hi
    have hlt_j := hpair_lt j hj
    have hi_mem : i ∈ f j := by
      rw [← hij]
      exact mem_insert_self i {s - i}
    rcases mem_insert.mp hi_mem with h1 | h2
    · exact h1
    · rw [mem_singleton] at h2
      have hi_le := (mem_Icc.mp hi).2
      have hj_le := (mem_Icc.mp hj).2
      omega
  have hB_card : 2 ≤ B.card := by
    rw [card_insert_of_notMem hs_not_mem]
    have hbp : Bpairs.card = k - 1 := by
      rw [card_image_of_injOn]
      · simp
      · intro i hi j hj hij
        exact hf_inj i hi j hj hij
    omega
  have hB_ne : ∀ b ∈ B, b.Nonempty := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb_p
    · exact ⟨s, mem_singleton_self s⟩
    · rcases mem_image.mp hb_p with ⟨i, _, rfl⟩
      exact ⟨i, mem_insert_self i {s - i}⟩
  have hB_disj : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint b c := by
    intro b hb c hc hbc
    rw [disjoint_left]
    intro x hxb hxc
    rcases mem_insert.mp hb with rfl | hb_p <;> rcases mem_insert.mp hc with rfl | hc_p
    · exact hbc rfl
    · rw [mem_singleton] at hxb
      rcases mem_image.mp hc_p with ⟨j, hj, rfl⟩
      have hlt_j := hpair_lt j hj
      rcases mem_insert.mp hxc with h1 | h2
      · omega
      · rw [mem_singleton] at h2; omega
    · rw [mem_singleton] at hxc
      rcases mem_image.mp hb_p with ⟨i, hi, rfl⟩
      have hlt_i := hpair_lt i hi
      rcases mem_insert.mp hxb with h1 | h2
      · omega
      · rw [mem_singleton] at h2; omega
    · rcases mem_image.mp hb_p with ⟨i, hi, rfl⟩
      rcases mem_image.mp hc_p with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h => hbc (by rw [h])
      have hi_mem := mem_Icc.mp hi
      have hj_mem := mem_Icc.mp hj
      have hlt_i := hpair_lt i hi
      have hlt_j := hpair_lt j hj
      rcases mem_insert.mp hxb with h1 | h2 <;> rcases mem_insert.mp hxc with h3 | h4
      · exact hij (h1.symm.trans h3)
      · rw [mem_singleton] at h4; omega
      · rw [mem_singleton] at h2; omega
      · rw [mem_singleton] at h2 h4; omega
  have hB_sum : ∀ b ∈ B, b.sum id = s := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb_p
    · simp
    · rcases mem_image.mp hb_p with ⟨i, hi, rfl⟩
      have hlt := hpair_lt i hi
      have hne : i ≠ s - i := by omega
      rw [sum_pair hne]
      simp only [id_eq]
      omega
  have hy_sub : y ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩
    have hs_le_n : s ≤ n := by
      calc s = 1 * s := (one_mul s).symm
        _ ≤ k * s := Nat.mul_le_mul_right s (by omega)
        _ = n := hks
    rcases mem_insert.mp hb with rfl | hb_p
    · simp only [id_eq, mem_singleton] at hxb
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases mem_image.mp hb_p with ⟨i, hi, rfl⟩
      have hi_mem := mem_Icc.mp hi
      have hlt := hpair_lt i hi
      simp only [id_eq] at hxb
      rcases mem_insert.mp hxb with rfl | h2
      · exact mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [mem_singleton] at h2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hy_sum : y.sum id = n := by
    have hB_card_eq : B.card = k := by
      rw [card_insert_of_notMem hs_not_mem]
      have hbp : Bpairs.card = k - 1 := by
        rw [card_image_of_injOn]
        · simp
        · intro i hi j hj hij
          exact hf_inj i hi j hj hij
      omega
    calc y.sum id = (B.biUnion id).sum id := rfl
      _ = B.sum (fun b => b.sum id) := sum_biUnion hB_disj
      _ = B.sum (fun _ => s) := sum_congr rfl hB_sum
      _ = B.card * s := by simp
      _ = k * s := by rw [hB_card_eq]
      _ = n := hks
  have hy_mem : y ∈ strictPartitions n :=
    mem_filter.mpr ⟨mem_powerset.mpr hy_sub, hy_sum⟩
  have hy_quan : Quanimous y := ⟨B, hB_card, hB_ne, hB_disj, rfl, s, hB_sum⟩
  have hs_in_y : s ∈ y :=
    mem_biUnion.mpr ⟨{s}, mem_insert_self {s} Bpairs, mem_singleton_self s⟩
  have h1_in_y : 1 ∈ y := by
    have h1_mem : 1 ∈ Finset.Icc 1 (k - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hf1_mem : f 1 ∈ B :=
      mem_insert_of_mem (mem_image.mpr ⟨1, h1_mem, rfl⟩)
    exact mem_biUnion.mpr ⟨f 1, hf1_mem, mem_insert_self 1 {s - 1}⟩
  have hy_card_ge2 : 2 ≤ y.card := by
    have h1_ne_s : (1 : ℕ) ≠ s := by omega
    have hpair_sub : ({1, s} : Finset ℕ) ⊆ y := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx2
      · exact h1_in_y
      · rw [mem_singleton] at hx2; rw [hx2]; exact hs_in_y
    calc 2 = ({1, s} : Finset ℕ).card := (card_pair h1_ne_s).symm
      _ ≤ y.card := card_le_card hpair_sub
  have hy_pos : ∀ x ∈ y, 0 < x := fun x hx => (mem_Icc.mp (hy_sub hx)).1
  have hy_le_s : ∀ x ∈ y, x ≤ s := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨b, hb, hxb⟩
    rcases mem_insert.mp hb with rfl | hb_p
    · simp only [id_eq, mem_singleton] at hxb; omega
    · rcases mem_image.mp hb_p with ⟨i, hi, rfl⟩
      have hlt := hpair_lt i hi
      simp only [id_eq] at hxb
      rcases mem_insert.mp hxb with rfl | h2
      · omega
      · rw [mem_singleton] at h2; omega
  have hnot_in : ¬ InA327782 n := by
    intro ⟨_, hno⟩
    exact hno ⟨y, hy_card_ge2, hy_pos, hy_sum, s, hs_in_y, hy_le_s, hs_dvd⟩
  exact ⟨⟨y, hy_mem, hy_quan⟩, hnot_in⟩

end OMA.S_oeis_a371737.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a371737.main := by
  intro n hn
  have ha_zero_iff : OMA.S_oeis_a371737.a n = 0 ↔
      ¬ ∃ y ∈ OMA.S_oeis_a371737.strictPartitions n, OMA.S_oeis_a371737.Quanimous y := by
    simp [OMA.S_oeis_a371737.a, card_eq_zero, filter_eq_empty_iff]
  rw [ha_zero_iff]
  constructor
  · intro hno
    by_contra hnot_in
    exact hno (OMA.S_oeis_a371737.Proof.witnesses_of_exists_s
      (OMA.S_oeis_a371737.Proof.exists_s_of_not_inA327782 hn hnot_in)).1
  · intro hin hq
    exact (OMA.S_oeis_a371737.Proof.witnesses_of_exists_s
      (OMA.S_oeis_a371737.Proof.exists_s_of_quanimous hn hq)).2 hin
