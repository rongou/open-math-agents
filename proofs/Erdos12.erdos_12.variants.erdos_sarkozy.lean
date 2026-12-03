import FormalConjectures.ErdosProblems.«12»

-- Problem: Erdős Problem 12 — Erdős–Sárközy dense good sets (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/12.lean:106 (declaration Erdos12.erdos_12.variants.erdos_sarkozy)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @michielkosters)

/-!
# A good set that is infinitely often denser than `N / f N`

Choose `C B` with `B < f b` for all `b ≥ C B`. Put `M y = max y (C (2 * y!))`, `x 0 = 2` and
`x (k+1) = 1 + 2 (x k)! M (x k)`. Block `k` is `{(x k)! t + 1 : M ≤ t < 2M}` with `M = M (x k)`;
it lies strictly between `x k` and `x (k+1)`. Let `A` be the union of the blocks.

Goodness: take `a < b`, `a < c` in `A` with `a ∣ b + c`. An element of a later block is `1 mod a`
(as `a ≤ x (k+1)` divides the next factorial). Both later gives `a ∣ 2`. One in `a`'s block gives
`a ∣ b + 1` with `a < b + 1 < 2a`. Both in `a`'s block forces `b + c = 3a`, so `(x k)! ∣ 1`.

Density: at `N = 2 (x k)! M`, block `k` contributes `M` elements and `f N > 2 (x k)!`.
-/

open Filter Set Nat

theorem OMA.solution : type_of% @Erdos12.erdos_12.variants.erdos_sarkozy := by
  intro f hf
  choose C hC using fun B => eventually_atTop.1 (hf.eventually_gt_atTop B)
  set M := fun y => max y (C (2 * y !))
  set x := fun k => (fun y => 1 + 2 * y ! * M y)^[k] 2
  have hs k : x (k + 1) = 1 + 2 * (x k)! * M (x k) := Function.iterate_succ_apply' _ _ _
  have hM k : x k ≤ M (x k) := le_max_left _ _
  have hC' k : C (2 * (x k)!) ≤ M (x k) := le_max_right _ _
  have hL k := (x k).factorial_pos
  have hLM k := Nat.le_mul_of_pos_left (M (x k)) (hL k)
  have hx : StrictMono x := strictMono_nat_of_lt_succ fun k => by rw [hs]; linarith [hM k, hLM k]
  have h2 k : 2 ≤ x k := hx.monotone (zero_le k)
  set B := fun k => (Finset.Ico (M (x k)) (2 * M (x k))).image ((x k)! * · + 1)
  have mem {k a} : a ∈ B k ↔ ∃ t, M (x k) ≤ t ∧ t < 2 * M (x k) ∧ (x k)! * t + 1 = a := by simp [B, and_assoc]
  have rng {k a} (h : a ∈ B k) : x k < a ∧ a < x (k + 1) := by
    obtain ⟨t, h1, h2, rfl⟩ := mem.1 h; rw [hs]; constructor <;> nlinarith [hM k, hL k]
  have ord {i j a b} (ha : a ∈ B i) (hb : b ∈ B j) (h : a < b) : i ≤ j := by
    by_contra hji
    linarith [rng ha, rng hb, hx.monotone (Nat.succ_le_of_lt (not_le.1 hji))]
  have dvd {i j a b} (ha : a ∈ B i) (hb : b ∈ B j) (h : i < j) : ∃ q, b = a * q + 1 := by
    obtain ⟨s, -, -, rfl⟩ := mem.1 hb
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (by linarith [rng ha]) ((rng ha).2.le.trans (hx.monotone h))
    exact ⟨q * s, by rw [hq, mul_assoc]⟩
  refine ⟨⋃ k, ↑(B k), ⟨infinite_of_forall_exists_gt fun n => ⟨_, mem_iUnion.2 ⟨n, mem.2
    ⟨_, le_rfl, by linarith [hM n, h2 n], rfl⟩⟩, Nat.lt_succ_of_le ((hx.id_le n).trans ((hM n).trans (hLM n)))⟩, ?_⟩, ?_⟩
  · intro a ha b hb c hc hd hab hac
    exfalso
    simp only [mem_iUnion, Finset.mem_coe] at ha hb hc
    obtain ⟨i, ha⟩ := ha; obtain ⟨j, hb⟩ := hb; obtain ⟨l, hc⟩ := hc
    obtain ⟨t, ht1, ht2, rfl⟩ := mem.1 ha
    have := Nat.self_le_factorial (x i)
    have := h2 i
    rcases (ord ha hb hab).lt_or_eq with hij | rfl <;> rcases (ord ha hc hac).lt_or_eq with hil | rfl
    · obtain ⟨q, rfl⟩ := dvd ha hb hij; obtain ⟨r, rfl⟩ := dvd ha hc hil
      have := Nat.le_of_dvd two_pos ((Nat.dvd_add_right (dvd_mul_right _ (q + r))).1 (by convert hd using 1; ring))
      linarith [rng ha]
    · obtain ⟨q, rfl⟩ := dvd ha hb hij; obtain ⟨r, -, hr, rfl⟩ := mem.1 hc
      obtain ⟨s, hs⟩ := (Nat.dvd_add_right (dvd_mul_right _ q)).1 (by convert hd using 1; ring : _ ∣ _ * q + ((x i)! * r + 2))
      have := Nat.mul_lt_mul_of_pos_left (show r < 2 * t by omega) (hL i)
      rcases Nat.lt_or_ge s 2 with h | h
      · nlinarith [Nat.mul_le_mul_left ((x i)! * t + 1) (show s ≤ 1 by omega)]
      · nlinarith [Nat.mul_le_mul_left ((x i)! * t + 1) h]
    · obtain ⟨q, rfl⟩ := dvd ha hc hil; obtain ⟨r, -, hr, rfl⟩ := mem.1 hb
      obtain ⟨s, hs⟩ := (Nat.dvd_add_right (dvd_mul_right _ q)).1 (by convert hd using 1; ring : _ ∣ _ * q + ((x i)! * r + 2))
      have := Nat.mul_lt_mul_of_pos_left (show r < 2 * t by omega) (hL i)
      rcases Nat.lt_or_ge s 2 with h | h
      · nlinarith [Nat.mul_le_mul_left ((x i)! * t + 1) (show s ≤ 1 by omega)]
      · nlinarith [Nat.mul_le_mul_left ((x i)! * t + 1) h]
    · obtain ⟨r, -, hr, rfl⟩ := mem.1 hb; obtain ⟨u, -, hu, rfl⟩ := mem.1 hc
      obtain ⟨k, hk⟩ := hd
      have := Nat.mul_lt_mul_of_pos_left (show r < 2 * t by omega) (hL i)
      have := Nat.mul_lt_mul_of_pos_left (show u < 2 * t by omega) (hL i)
      obtain rfl : k = 3 := by
        have := Nat.lt_of_mul_lt_mul_left (a := (x i)! * t + 1) (by linarith : ((x i)! * t + 1) * 2 < ((x i)! * t + 1) * k)
        have := Nat.lt_of_mul_lt_mul_left (a := (x i)! * t + 1) (by linarith : ((x i)! * t + 1) * k < ((x i)! * t + 1) * 4)
        omega
      have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (dvd_mul_right (x i)! (3 * t))).1 ⟨r + u, by linarith⟩)
      linarith
  · refine infinite_of_forall_exists_gt fun n => ⟨2 * (x n)! * M (x n), ?_, (hx.id_le n).trans_lt ((hM n).trans_lt ((hLM n).trans_lt (by rw [mul_assoc]; linarith [hLM n, h2 n, hM n])))⟩
    have hf' := hC (2 * (x n)!) (2 * (x n)! * M (x n)) (by linarith [hC' n, hLM n])
    have hsub : (B n : Set ℕ) ⊆ (⋃ k, (B k : Set ℕ)) ∩ Icc 1 (2 * (x n)! * M (x n)) := fun y hy => ⟨mem_iUnion.2 ⟨n, hy⟩, by
      obtain ⟨t, -, h2, rfl⟩ := mem.1 hy; constructor <;> nlinarith [hL n]⟩
    have := ncard_le_ncard hsub ((finite_Icc _ _).subset inter_subset_right)
    rw [ncard_coe_finset, Finset.card_image_of_injective _ fun a b h => by simpa [(hL n).ne'] using h, Nat.card_Ico, two_mul, Nat.add_sub_cancel] at this
    rw [mem_ofPred_eq, div_lt_iff₀ (by exact_mod_cast (zero_le _).trans_lt hf')]
    exact_mod_cast ((Nat.mul_lt_mul_of_pos_right hf' (by linarith [hM n, h2 n])).trans_le (Nat.mul_le_mul_left _ this)).trans_eq (mul_comm _ _)
