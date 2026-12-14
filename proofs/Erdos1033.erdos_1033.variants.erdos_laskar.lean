import FormalConjectures.ErdosProblems.«1033»

/-! A common translation argument counts both parts of the regular bipartite graph. -/

def A {a m : ℕ} (r : ℕ) : Fin a ⊕ Fin m ⊕ Fin m → Fin a ⊕ Fin m ⊕ Fin m → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (.inl x), .inr (.inr y) => (y - x).1 < r
  | .inr (.inr y), .inr (.inl x) => (y - x).1 < r
  | _, _ => False

open SimpleGraph Finset Filter
open scoped Classical
set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @Erdos1033.erdos_1033.variants.erdos_laskar := by
  refine ⟨6, eventually_atTop.2 ⟨100, fun n hn => ?_⟩⟩
  let s := Real.sqrt 3
  have h : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  have hL : 17 / 10 < s := by nlinarith
  have hU : s < 7 / 4 := by nlinarith
  have hN : (100 : ℝ) ≤ n := by exact_mod_cast hn
  let m := ⌊(n : ℝ) / (2 * s)⌋₊
  have hl : (m : ℝ) * (2 * s) ≤ n := (le_div_iff₀ (by linarith)).1 (Nat.floor_le (by positivity))
  have hi : (n : ℝ) < (m + 1) * (2 * s) :=
    (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have h8 : 8 ≤ m := Nat.le_floor ((le_div_iff₀ (by linarith)).2 (by push_cast; linarith))
  have h9 : (8 : ℝ) ≤ m := by exact_mod_cast h8
  have h2 : 2 * m ≤ n := by exact_mod_cast (by nlinarith : (2 : ℝ) * m ≤ n)
  let a := n - 2 * m
  have ha : n = a + 2 * m := by omega
  have hA : (n : ℝ) = a + 2 * m := by exact_mod_cast ha
  let r := ⌊(7 - 4 * s) * m⌋₊ + 1
  have hr : (7 - 4 * s) * m < r := by simpa [r] using Nat.lt_floor_add_one ((7 - 4 * s) * (m : ℝ))
  have hR : (r : ℝ) ≤ (7 - 4 * s) * m + 1 := by
    simpa [r] using Nat.floor_le (mul_nonneg (by linarith) (by positivity) : 0 ≤ (7 - 4 * s) * (m : ℝ))
  have hm : r ≤ m := by exact_mod_cast (by nlinarith : (r : ℝ) ≤ m)
  have : NeZero m := ⟨by omega⟩
  let H : SimpleGraph (Fin a ⊕ Fin m ⊕ Fin m) :=
    ⟨A r, ⟨fun u v h => by rcases u with u | u | u <;> rcases v with v | v | v <;> exact h⟩,
      ⟨fun u h => by rcases u with u | u | u <;> exact h⟩⟩
  have hc : Nat.card {v : Fin m // v.1 < r} = r := by
    rw [Nat.card_congr ⟨fun v => ⟨v.1.1, v.2⟩, fun v => ⟨Fin.castLE hm v, v.2⟩,
      fun _ => rfl, fun _ => rfl⟩, Nat.card_fin]
  have hd (u : Fin a ⊕ Fin m ⊕ Fin m) :
      H.degree u = match u with | .inl _ => 2 * m | .inr _ => a + r := by
    have hp {A B : Type} [Fintype A] [Fintype B] (p : A ⊕ B → Prop) :
        Nat.card {v // p v} = Nat.card {v : A // p (.inl v)} + Nat.card {v : B // p (.inr v)} := by
      rw [Nat.card_congr (Equiv.subtypeSum (p := p)), Nat.card_sum]
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    change Nat.card {v // H.Adj u v} = _; rw [hp, hp]
    have hk (e : Fin m ≃ Fin m) : Nat.card {v : Fin m // (e v).1 < r} = r :=
      (Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)).trans hc
    rcases u with u | u | u
    · simp [H, A, two_mul]
    · simpa [H, A] using congrArg (a + ·) (hk (Equiv.subRight u))
    · simpa [H, A] using congrArg (a + ·) (hk (Equiv.subLeft u))
  let e : Fin a ⊕ Fin m ⊕ Fin m ≃ Fin n :=
    (Fintype.equivFin _).trans (finCongr (by simp [ha, two_mul]))
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin n), H.comap e.symm = G := ⟨_, rfl⟩
  have i : G ≃g H := hG ▸ Iso.comap e.symm H
  refine ⟨G, ?_, fun t ht => ?_⟩
  · rw [i.card_edgeFinset_eq]
    have hs := H.sum_degrees_eq_twice_card_edges
    simp only [hd, Fintype.sum_sum_type, sum_const, card_univ, Fintype.card_sum,
      Fintype.card_fin, smul_eq_mul] at hs
    have hq : (4 * (m : ℝ) - n) ^ 2 ≤ ((4 - 2 * s) * m) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    have hE : (4 * (m : ℝ) - n) ^ 2 < 4 * m * r :=
      (hq.trans_eq (by linear_combination 4 * (m : ℝ) ^ 2 * h :
        _ = 4 * m * ((7 - 4 * s) * m))).trans_lt (mul_lt_mul_of_pos_left hr (by positivity))
    have hF : (n : ℝ) ^ 2 < 4 * (2 * m * a + m * r) := by nlinarith [hE, hA]
    norm_cast at hF; linarith
  · obtain ⟨x, y, z, p, q, w, rfl⟩ := is3Clique_iff.1 ht
    have P := i.map_adj_iff.2 p; have Q := i.map_adj_iff.2 q
    have W := i.map_adj_iff.2 w
    have hts : ∑ v ∈ ({x, y, z} : Finset (Fin n)), G.degree v = 2 * m + 2 * (a + r) := by
      rw [sum_insert (by simp [p.ne, q.ne]), sum_pair w.ne,
        ← i.degree_eq x, ← i.degree_eq y, ← i.degree_eq z, hd]
      rcases hx : i x with _ | _ | _ <;> rcases hy : i y with _ | _ | _ <;>
        rcases hz : i z with _ | _ | _ <;> simp_all [H, A] <;> omega
    rw [← Nat.cast_sum, hts]; push_cast
    change 2 * (m : ℝ) + 2 * (a + (r : ℝ)) ≤ 2 * (s - 1) * n + 6
    nlinarith only [hA, hR, h, hl, hi, hL, hU,
      mul_nonneg (sub_nonneg.mpr (by nlinarith only [hl]))
        (by linarith only [hL] : 0 ≤ 2 * s - 3)]
