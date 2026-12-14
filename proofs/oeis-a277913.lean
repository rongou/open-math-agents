import OMAStatements.S_oeis_a277913

open OMA.S_oeis_a277913 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a277913.main := by
  have q (k : ℕ) (hk : 0 < k) : qualifies (k ^ 2 + 2 * k) :=
    ⟨by omega, fun ⟨a, ha⟩ => Nat.not_exists_sq (m := k) (by nlinarith) (by nlinarith) ⟨a, ha.symm⟩,
      1, ⟨⟨one_pos, k + 1, by ring⟩, fun _ h => h.1⟩, one_dvd _⟩
  have hi : (Set.ofPred qualifies).Infinite :=
    Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by have := hb (q (b + 1) b.succ_pos); omega
  have hm : StrictMono term := Nat.nth_strictMono hi
  have hu : Tendsto (fun n => (1 + 2 / (Nat.sqrt (term n) : ℝ)) ^ 2) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow, Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_atTop.2 fun k =>
        (eventually_ge_atTop (k ^ 2)).mono fun n hn => Nat.le_sqrt'.2 (hn.trans (hm.id_le n))))).pow 2
  refine tendsto_const_nhds.squeeze hu (fun n => (one_le_div (Nat.cast_pos.2
    (Nat.nth_mem_of_infinite hi n).1)).2 (by exact_mod_cast hm.monotone n.le_succ)) fun n => ?_
  dsimp only
  have h0 : term n < (Nat.sqrt (term n) + 1) ^ 2 := Nat.sqrt_lt'.1 (by omega)
  have h2 := Nat.sqrt_le' (term n)
  have h3 : 0 < Nat.sqrt (term n) := Nat.sqrt_pos.2 (Nat.nth_mem_of_infinite hi n).1
  generalize Nat.sqrt (term n) = r at *
  have h1 : term (n + 1) ≤ (r + 1) ^ 2 + 2 * (r + 1) := le_of_not_gt fun h => by
    have : _ ≤ term n := Nat.le_nth_of_lt_nth_succ h (q (r + 1) r.succ_pos); omega
  have hr : (0 : ℝ) < r := by exact_mod_cast h3
  calc (term (n + 1) : ℝ) / term n ≤ ((r : ℝ) + 2) ^ 2 / r ^ 2 :=
        div_le_div₀ (by positivity) (by exact_mod_cast (by nlinarith : term (n + 1) ≤ (r + 2) ^ 2))
          (pow_pos hr 2) (by exact_mod_cast h2)
    _ = _ := by rw [← div_pow, add_div, div_self hr.ne']
