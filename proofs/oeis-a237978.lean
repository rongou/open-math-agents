import OMAStatements.S_oeis_a237978

-- Problem: A237978: Number of partitions of n having depth 3; see Comments.
-- Upstream: formal-conjectures statements/oeis-a237978.lean:0 (declaration OMA.S_oeis_a237978.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea. Lower bound: a repeated part y of f(t) is m1*x1 = m2*x2 for distinct parts.
-- Both multiplicities cannot be one, so some repeated input part x satisfies y >= 2*x.
-- By induction every repeated part of c(j,P) is at least 2^j. If P has depth d >= 1, c(d-1,P)
-- has a repeated part y >= 2^(d-1), so n = sum of c(d-1,P) >= 2^d. Witness: with U(0) = {} and
-- U(k+1) = {2} + 2*U(k), the partition D(k) = {1, 1} + U(k) of 2^(k+1) satisfies
-- f(D(k+1)) = 2*D(k); f commutes with doubling, so D(k) has depth k+1 by induction on k.

open OMA.S_oeis_a237978 in
theorem OMA.solution : type_of% @OMA.S_oeis_a237978.main := by
  -- a repeated part of f t comes from a repeated part of t
  have Fstep : ∀ (t : Multiset ℕ) (y : ℕ), 2 ≤ (f t).count y →
      ∃ x, 2 ≤ t.count x ∧ t.count x * x = y := by
    intro t y hy
    have hcount : (f t).count y = (t.toFinset.filter (fun x => y = t.count x * x)).card :=
      Multiset.count_map _ _ _
    rw [hcount] at hy
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hy
    rw [Finset.mem_filter, Multiset.mem_toFinset] at ha hb
    by_cases hc : 2 ≤ t.count a
    · exact ⟨a, hc, ha.2.symm⟩
    · refine ⟨b, ?_, hb.2.symm⟩
      by_contra hb'
      have ha0 := Multiset.count_pos.mpr ha.1
      have hb0 := Multiset.count_pos.mpr hb.1
      obtain ⟨hca, hcb⟩ : t.count a = 1 ∧ t.count b = 1 := by omega
      exact hab (by simpa only [hca, hcb, one_mul] using ha.2.symm.trans hb.2)
  -- every repeated part of c(j,s) is at least 2^j
  have Key : ∀ (s : Multiset ℕ), (∀ x ∈ s, 0 < x) →
      ∀ j y, 2 ≤ (f^[j] s).count y → 2 ^ j ≤ y := by
    intro s hs j
    induction j with
    | zero =>
      intro y hy
      have hpos : 0 < s.count y := by
        have e0 : f^[0] s = s := rfl
        rw [e0] at hy
        omega
      have hy0 := hs y (Multiset.count_pos.mp hpos)
      rw [pow_zero]
      omega
    | succ j ih =>
      intro y hy
      rw [Function.iterate_succ_apply'] at hy
      obtain ⟨x, hx2, hxy⟩ := Fstep _ y hy
      have hx := ih x hx2
      have h1 : 2 * x ≤ (f^[j] s).count x * x := Nat.mul_le_mul_right x hx2
      rw [pow_succ]
      omega
  -- f keeps the sum
  have Fsum : ∀ t : Multiset ℕ, (f t).sum = t.sum := by
    intro t
    unfold f
    rw [← Finset.sum_eq_multiset_sum, Finset.sum_multiset_count t]
    simp only [smul_eq_mul]
  have Isum : ∀ (t : Multiset ℕ) (j : ℕ), (f^[j] t).sum = t.sum := by
    intro t j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Fsum, ih]
  -- the lower bound
  have Lower : ∀ d n : ℕ, 1 ≤ n → n < 2 ^ d → ∀ P : Nat.Partition n, ¬ HasDepth P.parts d := by
    intro d n hn hlt P hP
    cases d with
    | zero =>
      rw [pow_zero] at hlt
      omega
    | succ e =>
      obtain ⟨-, hP2⟩ := hP
      have hnd : ¬ (f^[e] P.parts).Nodup := hP2 e (by omega)
      rw [Multiset.nodup_iff_count_le_one] at hnd
      simp only [not_forall, not_le] at hnd
      obtain ⟨y, hy⟩ := hnd
      have hy2 : 2 ≤ (f^[e] P.parts).count y := by omega
      have hky := Key P.parts (fun x hx => P.parts_pos hx) e y hy2
      have hrep : Multiset.replicate 2 y ≤ f^[e] P.parts := Multiset.le_count_iff_replicate_le.mp hy2
      obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hrep
      have hs : (f^[e] P.parts).sum = n := by rw [Isum, P.parts_sum]
      rw [hu, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
      rw [pow_succ] at hlt
      omega
  -- the witnesses
  obtain ⟨U, hU0, hUs⟩ : ∃ U : ℕ → Multiset ℕ, U 0 = 0 ∧
      ∀ k, U (k + 1) = 2 ::ₘ (U k).map (fun x => 2 * x) :=
    ⟨fun k => Nat.rec (motive := fun _ => Multiset ℕ) 0
      (fun _ u => 2 ::ₘ u.map (fun x => 2 * x)) k, rfl, fun k => rfl⟩
  have hinj2 : Function.Injective (fun x : ℕ => 2 * x) := mul_right_injective₀ two_ne_zero
  have Ufacts : ∀ k, (∀ x ∈ U k, 2 ≤ x) ∧ (U k).Nodup ∧ (U k).sum + 2 = 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [hU0]
    | succ k ih =>
      obtain ⟨hge, hnd, hsum⟩ := ih
      have h2s : ((U k).map (fun x => 2 * x)).sum = 2 * (U k).sum := by
        simpa using Multiset.sum_map_mul_left (s := U k) (a := 2) (f := id)
      rw [hUs k]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · obtain ⟨z, hz, hzx⟩ := Multiset.mem_map.mp hx
          have hzx' : 2 * z = x := hzx
          have := hge z hz
          omega
      · refine Multiset.Nodup.cons (fun h2 => ?_)
          ((Multiset.nodup_map_iff_of_injective hinj2).mpr hnd)
        obtain ⟨z, hz, hz2⟩ := Multiset.mem_map.mp h2
        have hz2' : 2 * z = 2 := hz2
        have := hge z hz
        omega
      · rw [Multiset.sum_cons, h2s, pow_succ]
        omega
  -- f on {1, 1} + V
  have F2 : ∀ V : Multiset ℕ, V.Nodup → (∀ x ∈ V, 2 ≤ x) → f (1 ::ₘ 1 ::ₘ V) = 2 ::ₘ V := by
    intro V hVn hV
    have h1V : (1 : ℕ) ∉ V := fun h => absurd (hV 1 h) (by norm_num)
    have h1V' : (1 : ℕ) ∉ V.toFinset := by
      rw [Multiset.mem_toFinset]
      exact h1V
    have hc1 : (1 ::ₘ 1 ::ₘ V).count 1 = 2 := by
      have h0 := Multiset.count_eq_zero.mpr h1V
      rw [Multiset.count_cons_self, Multiset.count_cons_self]
      omega
    have hcx : ∀ x ∈ V, (1 ::ₘ 1 ::ₘ V).count x = 1 := by
      intro x hx
      have hx1 : x ≠ 1 := fun h => by
        have := hV x hx
        omega
      rw [Multiset.count_cons_of_ne hx1, Multiset.count_cons_of_ne hx1,
        Multiset.count_eq_one_of_mem hVn hx]
    unfold f
    rw [Multiset.toFinset_cons, Multiset.toFinset_cons,
      Finset.insert_eq_of_mem (Finset.mem_insert_self (1 : ℕ) _), Finset.insert_val_of_notMem h1V',
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hVn, Multiset.map_cons, hc1, mul_one]
    congr 1
    conv_rhs => rw [← Multiset.map_id' V]
    apply Multiset.map_congr rfl
    intro x hx
    show (1 ::ₘ 1 ::ₘ V).count x * x = x
    rw [hcx x hx, one_mul]
  -- f commutes with doubling
  have F3 : ∀ s : Multiset ℕ, f (s.map (fun x => 2 * x)) = (f s).map (fun x => 2 * x) := by
    intro s
    unfold f
    rw [Multiset.toFinset_map, Finset.image_val_of_injOn (fun a _ b _ h => hinj2 h),
      Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    show (s.map (fun x => 2 * x)).count (2 * x) * (2 * x) = 2 * (s.count x * x)
    rw [Multiset.count_map_eq_count' _ _ hinj2 x]
    ring
  have Fiter : ∀ (j : ℕ) (s : Multiset ℕ),
      f^[j] (s.map (fun x => 2 * x)) = (f^[j] s).map (fun x => 2 * x) := by
    intro j
    induction j with
    | zero => intro s; rfl
    | succ j ih =>
      intro s
      rw [Function.iterate_succ_apply, F3, ih, ← Function.iterate_succ_apply]
  -- D(k) = {1, 1} + U(k) has depth k + 1
  have Dd : ∀ k, HasDepth (1 ::ₘ 1 ::ₘ U k) (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · rw [Function.iterate_one, hU0, F2 0 (by simp) (by simp)]
        simp
      · intro j hj
        interval_cases j
        simp [hU0]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have e : f (1 ::ₘ 1 ::ₘ U (k + 1)) = (1 ::ₘ 1 ::ₘ U k).map (fun x => 2 * x) := by
        rw [F2 _ (Ufacts (k + 1)).2.1 (Ufacts (k + 1)).1, hUs k]
        simp only [Multiset.map_cons, mul_one]
      constructor
      · rw [Function.iterate_succ_apply, e, Fiter,
          Multiset.nodup_map_iff_of_injective hinj2]
        exact ih1
      · intro j hj
        cases j with
        | zero => simp
        | succ i =>
          rw [Function.iterate_succ_apply, e, Fiter,
            Multiset.nodup_map_iff_of_injective hinj2]
          exact ih2 i (by omega)
  have Exist : ∀ d : ℕ, ∃ P : Nat.Partition (2 ^ d), HasDepth P.parts d := by
    intro d
    cases d with
    | zero =>
      refine ⟨⟨{1}, by simp, by simp⟩, ?_, fun j hj => by omega⟩
      simp
    | succ k =>
      obtain ⟨hge, hnd, hsum⟩ := Ufacts k
      refine ⟨⟨1 ::ₘ 1 ::ₘ U k, fun hi => ?_, ?_⟩, Dd k⟩
      · rw [Multiset.mem_cons, Multiset.mem_cons] at hi
        rcases hi with rfl | rfl | h
        · omega
        · omega
        · have := hge _ h
          omega
      · rw [Multiset.sum_cons, Multiset.sum_cons]
        omega
  intro d
  exact ⟨Exist d, Lower d⟩
