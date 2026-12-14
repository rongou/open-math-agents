import FormalConjectures.ErdosProblems.«349»

open Set Filter

namespace OMA349

private lemma brown_complete {v : ℕ → ℤ} (hv : StrictMono v) (h0 : v 0 = 1)
    (hb : ∀ n, v (n + 1) ≤ 1 + ∑ i ∈ Finset.range (n + 1), v i) : IsAddComplete (range v) := by
  classical
  have cov (n : ℕ) : ∀ x : ℤ, 0 ≤ x → x ≤ ∑ i ∈ Finset.range (n + 1), v i →
      ∃ I ⊆ Finset.range (n + 1), x = ∑ i ∈ I, v i := by
    induction n with
    | zero =>
      intro x hx hsum; have : x ≤ 1 := by simpa [h0] using hsum
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · exact ⟨∅, by simp, by simp⟩
      · exact ⟨{0}, by simp, by simp [h0]⟩
    | succ n ih =>
      intro x hx hsum; rw [Finset.sum_range_succ] at hsum
      by_cases h : x ≤ ∑ i ∈ Finset.range (n + 1), v i
      · obtain ⟨I, hI, heq⟩ := ih x hx h
        exact ⟨I, hI.trans (Finset.range_mono (by omega)), heq⟩
      · have := hb n
        obtain ⟨I, hI, heq⟩ := ih (x - v (n + 1)) (by omega) (by omega)
        have hf : n + 1 ∉ I := fun hi => Finset.notMem_range_self (hI hi)
        exact ⟨insert (n + 1) I, Finset.insert_subset (Finset.mem_range.mpr (by omega))
          (hI.trans (Finset.range_mono (by omega))), by rw [Finset.sum_insert hf]; omega⟩
  refine eventually_atTop.mpr ⟨0, fun x hx => ?_⟩
  have hle : x ≤ ∑ i ∈ Finset.range (x.toNat + 1), v i :=
    (show x ≤ ∑ _ ∈ Finset.range (x.toNat + 1), (1 : ℤ) by simp; omega).trans
      (Finset.sum_le_sum fun i _ => h0 ▸ hv.monotone (Nat.zero_le i))
  obtain ⟨I, _, heq⟩ := cov x.toNat x hx hle
  exact ⟨I.image v, fun y hy => let ⟨i, _, hi⟩ := Finset.mem_image.mp hy; ⟨i, hi⟩,
    by rw [Finset.sum_image fun _ _ _ _ h => hv.injective h]; exact heq⟩

private lemma folkman_not_complete {v : ℕ → ℤ} (hv : StrictMono v) (h0 : 0 < v 0)
    (hfib : ∀ i, v i + v (i + 1) ≤ v (i + 2)) {m : ℤ} {r : ℕ}
    (hm : m ∉ subsetSums (range v)) (hlo : ∑ i ∈ Finset.range r, v i < m) (hhi : m < v (r + 1)) :
    ¬IsAddComplete (range v) := by
  classical
  have hpos (i : ℕ) : 0 < v i := h0.trans_le (hv.monotone (Nat.zero_le i))
  have step {m : ℤ} {r : ℕ} (hm : m ∉ subsetSums (range v)) (hlo : ∑ i ∈ Finset.range r, v i < m) (hhi : m < v (r + 1)) :
      m + v (r + 2) ∉ subsetSums (range v) ∧ ∑ i ∈ Finset.range (r + 2), v i < m + v (r + 2) ∧ m + v (r + 2) < v (r + 3) := by
    have hlow : ∑ i ∈ Finset.range (r + 2), v i < m + v (r + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [hfib r]
    have hupp : m + v (r + 2) < v (r + 3) := by have := hfib (r + 1); rw [show r + 1 + 1 = r + 2 by omega, show r + 1 + 2 = r + 3 by omega] at this; omega
    refine ⟨?_, hlow, hupp⟩
    rintro ⟨B, hB, hsum⟩
    by_cases hmem : v (r + 2) ∈ B
    · exact hm ⟨B.erase (v (r + 2)), fun _ hx => hB (Finset.mem_of_mem_erase hx),
        add_right_cancel (hsum.trans (Finset.sum_erase_add B id hmem).symm)⟩
    · have hsub : B ⊆ (Finset.range (r + 2)).image v := fun x hx => by
        obtain ⟨i, rfl⟩ := hB hx
        have hle : v i ≤ ∑ j ∈ B, j := Finset.single_le_sum (fun j hj => let ⟨k, hk⟩ := hB hj; hk ▸ (hpos k).le) hx
        have hi : i < r + 3 := hv.lt_iff_lt.mp (hle.trans_lt (hsum ▸ hupp))
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have : i ≠ r + 2 := fun e => hmem (e ▸ hx); omega), rfl⟩
      have hbd := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => let ⟨k, _, hk⟩ := Finset.mem_image.mp hj; hk ▸ (hpos k).le
      rw [Finset.sum_image fun _ _ _ _ h => hv.injective h] at hbd; omega
  have gaps (s : ℕ) : ∃ (b : ℤ) (j : ℕ), m + s ≤ b ∧ b ∉ subsetSums (range v) ∧
      ∑ i ∈ Finset.range j, v i < b ∧ b < v (j + 1) := by
    induction s with
    | zero => exact ⟨m, r, by simp, hm, hlo, hhi⟩
    | succ s ih =>
      obtain ⟨b, j, hbs, hb, hl, hu⟩ := ih; obtain ⟨hb', hl', hu'⟩ := step hb hl hu
      exact ⟨b + v (j + 2), j + 2, by have := hpos (j + 2); omega, hb', hl', hu'⟩
  rw [IsAddComplete, not_eventually, frequently_atTop]
  intro N; obtain ⟨b, _, hb, hgap, _⟩ := gaps (N - m).toNat; exact ⟨b, by omega, hgap⟩

private lemma good_normalized {α : ℝ} (h1 : 44 / 25 ≤ α) (h2 : α ≤ 183 / 100) :
    IsAddComplete (range fun i : ℕ => ⌊(13 / 10 : ℝ) * α ^ i⌋) := by
  have hsq1 : (44 / 25 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hsq2 : α ^ 2 ≤ (183 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have hcu1 : (44 / 25 : ℝ) ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have hcu2 : α ^ 3 ≤ (183 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
  norm_num at hsq1 hsq2 hcu1 hcu2
  have hsm : ⌊(13 / 10 : ℝ) * α ^ 0⌋ = 1 ∧ ⌊(13 / 10 : ℝ) * α ^ 1⌋ = 2 ∧
      ⌊(13 / 10 : ℝ) * α ^ 2⌋ = 4 ∧ ⌊(13 / 10 : ℝ) * α ^ 3⌋ = 7 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;>
      (try simp only [pow_zero, pow_one]) <;> linarith
  have hmono : StrictMono fun i : ℕ => ⌊(13 / 10 : ℝ) * α ^ i⌋ := strictMono_nat_of_lt_succ fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · show ⌊(13 / 10 : ℝ) * α ^ 0⌋ < ⌊(13 / 10 : ℝ) * α ^ 1⌋; rw [hsm.1, hsm.2.1]; norm_num
    · have hA : (44 / 25 : ℝ) ≤ α ^ i := h1.trans (by simpa using pow_le_pow_right₀ (by linarith) hi)
      have := mul_le_mul hA (show (19 / 25 : ℝ) ≤ α - 1 by linarith) (by norm_num) (by linarith)
      have key : (13 / 10 : ℝ) * α ^ i + 1 ≤ (13 / 10 : ℝ) * α ^ (i + 1) := by rw [pow_succ]; nlinarith
      rw [← Int.add_one_le_iff, Int.le_floor]; push_cast; linarith [Int.floor_le ((13 / 10 : ℝ) * α ^ i)]
  have hdbl (m : ℕ) (hm : 3 ≤ m) : ⌊(13 / 10 : ℝ) * α ^ (m + 1)⌋ ≤ 2 * ⌊(13 / 10 : ℝ) * α ^ m⌋ := by
    have h3 : 7 ≤ ⌊(13 / 10 : ℝ) * α ^ m⌋ := hsm.2.2.2 ▸ hmono.monotone hm
    set a := ⌊(13 / 10 : ℝ) * α ^ m⌋
    have h7r : (7 : ℝ) ≤ a := by exact_mod_cast h3
    have key : (13 / 10 : ℝ) * α ^ (m + 1) < 2 * a + 1 := by
      rw [pow_succ, ← mul_assoc]
      calc (13 / 10 : ℝ) * α ^ m * α < (a + 1) * α := mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) (by linarith)
        _ ≤ 2 * a + 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h7r) (by linarith : (0 : ℝ) ≤ 2 - α)]
    have : ⌊(13 / 10 : ℝ) * α ^ (m + 1)⌋ < 2 * a + 1 := by rw [Int.floor_lt]; push_cast; exact key
    omega
  refine brown_complete hmono hsm.1 fun n => ?_
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · show ⌊(13 / 10 : ℝ) * α ^ 1⌋ ≤ 1 + ∑ i ∈ Finset.range 1, ⌊(13 / 10 : ℝ) * α ^ i⌋
    rw [Finset.sum_range_one, hsm.1, hsm.2.1]; norm_num
  · show ⌊(13 / 10 : ℝ) * α ^ 2⌋ ≤ 1 + ∑ i ∈ Finset.range 2, ⌊(13 / 10 : ℝ) * α ^ i⌋
    rw [Finset.sum_range_succ, Finset.sum_range_one, hsm.1, hsm.2.1, hsm.2.2.1]; norm_num
  · induction n, hn using Nat.le_induction with
    | base =>
      show ⌊(13 / 10 : ℝ) * α ^ 3⌋ ≤ 1 + ∑ i ∈ Finset.range 3, ⌊(13 / 10 : ℝ) * α ^ i⌋
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hsm.1, hsm.2.1, hsm.2.2.1, hsm.2.2.2]; norm_num
    | succ n hn ih => rw [Finset.sum_range_succ]; linarith [hdbl (n + 1) (by omega)]

private lemma bad_normalized {β : ℝ} (h1 : 7 / 4 ≤ β) (h2 : β < 2) :
    ¬IsAddComplete (range fun i : ℕ => ⌊β ^ i⌋) := by
  classical
  have hsq1 : (7 / 4 : ℝ) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hsq2 : β ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ h2 (by linarith) (by norm_num)
  have hcu1 : (7 / 4 : ℝ) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  norm_num at hsq1 hsq2 hcu1
  have e0 : ⌊β ^ 0⌋ = 1 := by simp
  have e1 : ⌊β ^ 1⌋ = 1 := by rw [Int.floor_eq_iff]; push_cast; simp only [pow_one]; constructor <;> linarith
  have e2 : ⌊β ^ 2⌋ = 3 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have e3 : 5 ≤ ⌊β ^ 3⌋ := by rw [Int.le_floor]; push_cast; linarith
  let v (i : ℕ) : ℤ := ⌊β ^ (i + 1)⌋
  have hfib (i : ℕ) : v i + v (i + 1) ≤ v (i + 2) := by
    have hpi : (0 : ℝ) ≤ β ^ (i + 1) := pow_nonneg (by linarith) _
    have key : β ^ (i + 1) + β ^ (i + 2) ≤ β ^ (i + 3) := by
      rw [show β ^ (i + 2) = β ^ (i + 1) * β by ring, show β ^ (i + 3) = β ^ (i + 1) * β ^ 2 by ring]
      nlinarith [show β + 1 ≤ β ^ 2 by nlinarith]
    rw [show v (i + 2) = ⌊β ^ (i + 3)⌋ from rfl, Int.le_floor]; push_cast
    linarith [Int.floor_le (β ^ (i + 1)), Int.floor_le (β ^ (i + 2))]
  have hstep (i : ℕ) : 1 ≤ v i ∧ v i < v (i + 1) := by
    induction i with
    | zero => show 1 ≤ ⌊β ^ 1⌋ ∧ ⌊β ^ 1⌋ < ⌊β ^ 2⌋; rw [e1, e2]; norm_num
    | succ i ih => have := hfib i; rw [show i + 1 + 1 = i + 2 by omega]; omega
  have hmono : StrictMono v := strictMono_nat_of_lt_succ fun i => (hstep i).2
  have hsub : range (fun i : ℕ => ⌊β ^ i⌋) ⊆ range v := by
    rintro _ ⟨i, rfl⟩; rcases i with _ | i
    · exact ⟨0, by show ⌊β ^ 1⌋ = ⌊β ^ 0⌋; rw [e0, e1]⟩
    · exact ⟨i, rfl⟩
  intro hc
  refine folkman_not_complete hmono (by show 0 < ⌊β ^ 1⌋; rw [e1]; norm_num) hfib (m := 2) (r := 1) ?_
    (by show ∑ i ∈ Finset.range 1, v i < 2; rw [Finset.sum_range_one]; change ⌊β ^ 1⌋ < 2; omega) (by show (2 : ℤ) < ⌊β ^ 3⌋; omega) (hc.mono hsub)
  rintro ⟨B, hB, hsum⟩
  have hB1 : B ⊆ {1} := fun x hx => by
    obtain ⟨i, rfl⟩ := hB hx
    have hle : v i ≤ ∑ y ∈ B, y := Finset.single_le_sum (fun y hy => let ⟨l, hl⟩ := hB hy; hl ▸ le_trans (by norm_num) (hstep l).1) hx
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [v, e1]
    · have : 3 ≤ v i := e2 ▸ hmono.monotone hi; omega
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => y) hB1 fun y hy _ => by simp at hy; omega
  simp at this; omega

end OMA349

open OMA349 in
theorem OMA.solution : type_of% @Erdos349.exists_t_for_k_disjoint_segments := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp⟩
  set X : ℝ := (44 / 25 : ℝ) ^ (17 * k)
  have hX0 : 0 < X := by positivity
  have hX1 : 13 / 10 < X := by
    have : (44 / 25 : ℝ) ^ 17 ≤ X := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (13 / 10 : ℝ) < (44 / 25 : ℝ) ^ 17 := by norm_num
    linarith
  refine ⟨(13 / 10 : ℝ) / X, ⟨by positivity, (div_lt_one hX0).2 hX1⟩, ?_⟩
  intro S
  have root {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) : ∃ r : ℝ, 0 < r ∧ r ^ n = x :=
    ⟨x ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos hx _, Real.rpow_inv_natCast_pow hx.le hn⟩
  choose f hf0 hfX using fun i : ℕ => root hX0 (show 16 * k + i + 1 ≠ 0 by omega)
  choose g hg0 hgX using fun i : ℕ => root (show 0 < X / (13 / 10) by positivity) (show 16 * k + i ≠ 0 by omega)
  have hfS (i : ℕ) (hi : i < k) : f i ∈ S := by
    have h1 : 44 / 25 ≤ f i := by
      by_contra h; push Not at h
      have := pow_lt_pow_left₀ h (hf0 i).le (show 16 * k + i + 1 ≠ 0 by omega)
      have : (44 / 25 : ℝ) ^ (16 * k + i + 1) ≤ X := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hfX i]
    have h2 : f i ≤ 183 / 100 := by
      by_contra h; push Not at h
      have := pow_lt_pow_left₀ h (by norm_num) (show 16 * k + i + 1 ≠ 0 by omega)
      have : (183 / 100 : ℝ) ^ (16 * k) ≤ (183 / 100 : ℝ) ^ (16 * k + i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : X ≤ (183 / 100 : ℝ) ^ (16 * k) := by rw [show X = ((44 / 25 : ℝ) ^ 17) ^ k by rw [← pow_mul], pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      linarith [hfX i]
    refine ⟨hf0 i, (good_normalized h1 h2).mono ?_⟩
    rintro _ ⟨m, rfl⟩; refine ⟨m + (16 * k + i + 1), ?_⟩
    show ⌊(13 / 10 : ℝ) / X * f i ^ (m + (16 * k + i + 1))⌋ = ⌊(13 / 10 : ℝ) * f i ^ m⌋
    congr 1; rw [pow_add, hfX i]; field_simp
  have hg1 (i : ℕ) (hi : i < k) : 7 / 4 ≤ g i ∧ g i < 2 := by
    constructor
    · by_contra h; push Not at h
      have h1 := pow_lt_pow_left₀ h (hg0 i).le (show 16 * k + i ≠ 0 by omega)
      have h2 : (7 / 4 : ℝ) ^ (16 * k + i) ≤ (44 / 25 : ℝ) ^ (16 * k + i) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h3 : (44 / 25 : ℝ) ^ (16 * k + i) * (44 / 25) ≤ X := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (44 / 25 : ℝ) ^ (16 * k + i) < X / (13 / 10) := by rw [lt_div_iff₀ (by norm_num)]; nlinarith [show (0 : ℝ) < (44 / 25) ^ (16 * k + i) by positivity]
      linarith [hgX i]
    · by_contra h; push Not at h
      have h1 : (2 : ℝ) ^ (16 * k + i) ≤ g i ^ (16 * k + i) := pow_le_pow_left₀ (by norm_num) h _
      have h2 : (2 : ℝ) ^ (16 * k) ≤ (2 : ℝ) ^ (16 * k + i) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : X ≤ (2 : ℝ) ^ (16 * k) := by rw [show X = ((44 / 25 : ℝ) ^ 17) ^ k by rw [← pow_mul], pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h4 : X / (13 / 10) < X := by rw [div_lt_iff₀ (by norm_num)]; linarith
      linarith [hgX i]
  have hgS (i : ℕ) (hi : i < k) : g i ∉ S := fun hS => by
    classical
    refine bad_normalized (hg1 i hi).1 (hg1 i hi).2 ?_
    have hsub : range (fun n : ℕ => ⌊(13 / 10 : ℝ) / X * g i ^ n⌋) ⊆ insert 0 (range fun m : ℕ => ⌊g i ^ m⌋) := by
      rintro _ ⟨n, rfl⟩; rcases le_or_gt (16 * k + i) n with hle | hlt
      · right; refine ⟨n - (16 * k + i), ?_⟩
        show ⌊g i ^ (n - (16 * k + i))⌋ = ⌊(13 / 10 : ℝ) / X * g i ^ n⌋
        congr 1; rw [show g i ^ n = g i ^ (n - (16 * k + i)) * g i ^ (16 * k + i) by rw [← pow_add, Nat.sub_add_cancel hle], hgX i]
        field_simp
      · left; show ⌊(13 / 10 : ℝ) / X * g i ^ n⌋ = 0
        rw [Int.floor_eq_iff]; push_cast
        have := pow_lt_pow_right₀ (show 1 < g i by linarith [(hg1 i hi).1]) hlt
        have hmul : (13 / 10 : ℝ) / X * g i ^ (16 * k + i) = 1 := by rw [hgX i]; field_simp
        have := hg0 i
        exact ⟨by positivity, by nlinarith [show (0 : ℝ) < (13 / 10) / X by positivity]⟩
    filter_upwards [hS.2.mono hsub] with x hx
    rcases hx with ⟨B, hB, hsum⟩
    exact ⟨B.erase 0, fun y hy => let hy' := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
      (hB (Finset.mem_coe.mpr hy'.2)).resolve_left hy'.1, hsum.trans (Finset.sum_erase B (f := id) rfl).symm⟩
  let F (i : ℕ) : Set ℝ := connectedComponentIn S (f i)
  have hneq (i i' : ℕ) (hii' : i < i') (hi' : i' < k) : F i ≠ F i' := fun heq => by
    have hsep1 : f i' < g i' := by
      by_contra h; push Not at h
      have h1 := pow_le_pow_left₀ (hg0 i').le h (16 * k + i' + 1)
      rw [pow_succ, hgX i', hfX i'] at h1
      have : X < X / (13 / 10) * g i' := by rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]; nlinarith [(hg1 i' hi').1]
      linarith
    have hsep2 : g i' < f i := by
      by_contra h; push Not at h
      have h1 := pow_le_pow_left₀ (hf0 i).le h (16 * k + i + 1)
      have h2 : g i' ^ (16 * k + i + 1) ≤ g i' ^ (16 * k + i') := pow_le_pow_right₀ (by linarith [(hg1 i' hi').1]) (by omega)
      rw [hfX i] at h1; rw [hgX i'] at h2
      have : X / (13 / 10) < X := by rw [div_lt_iff₀ (by norm_num)]; linarith
      linarith
    have hIcc : Icc (f i') (f i) ⊆ F i := isPreconnected_connectedComponentIn.Icc_subset
      (by change f i' ∈ F i; rw [heq]; exact mem_connectedComponentIn (hfS i' hi')) (mem_connectedComponentIn (hfS i (by omega)))
    exact hgS i' hi' (connectedComponentIn_subset S (f i) (hIcc ⟨hsep1.le, hsep2.le⟩))
  have hinj : InjOn F (Finset.range k : Set ℕ) := fun i hi i' hi' heq => by
    simp only [Finset.coe_range, mem_Iio] at hi hi'
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd heq (hneq i i' h hi')
    · exact h
    · exact absurd heq.symm (hneq i' i h hi)
  calc (k : ℕ∞) = (Finset.range k : Set ℕ).encard := by rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
    _ = (F '' (Finset.range k : Set ℕ)).encard := hinj.encard_image.symm
    _ ≤ _ := encard_le_encard (by rintro _ ⟨i, hi, rfl⟩; exact ⟨f i, hfS i (by simpa using hi), rfl⟩)
