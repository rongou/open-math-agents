import OMAStatements.S_mo_511413
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Sum

private abbrev CounterR : Type := ∀ n : ℕ, ZMod (2 ^ (n + 1))

private lemma ideal_sup_pow_eq_bot {R : Type*} [CommRing R] {J K : Ideal R} {m n : ℕ}
    (hJ : J ^ m = ⊥) (hK : K ^ n = ⊥) : (J ⊔ K) ^ (m + n) = ⊥ := by
  change (J + K) ^ (m + n) = 0
  rw [add_pow]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : m ≤ i
  · have hJi : J ^ i = 0 := by
      have h1 : J ^ i ≤ J ^ m := Ideal.pow_le_pow_right h
      exact le_antisymm (h1.trans_eq hJ) bot_le
    simp [hJi]
  · have hKi : K ^ (m + n - i) = 0 := by
      have h1 : K ^ (m + n - i) ≤ K ^ n := Ideal.pow_le_pow_right (by omega)
      exact le_antisymm (h1.trans_eq hK) bot_le
    simp [hKi]

private lemma span_finset_pow_eq_bot {R : Type*} [CommRing R] (s : Finset R)
    (hs : ∀ a ∈ s, IsNilpotent a) : ∃ N : ℕ, (Ideal.span (s : Set R)) ^ N = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := hs a (Finset.mem_insert_self a s)
    obtain ⟨n, hn⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
    refine ⟨m + n, ?_⟩
    rw [Finset.coe_insert, ← Set.union_singleton, Set.union_comm, Ideal.span_union]
    apply ideal_sup_pow_eq_bot _ hn
    rw [Ideal.span_singleton_pow, hm, Ideal.span_singleton_eq_bot]

theorem OMA.solution : type_of% @OMA.S_mo_511413.main := by
  constructor
  · intro R _ _ I
    constructor
    · rintro ⟨N, hN⟩ x hx
      refine ⟨N, ?_⟩
      have hxN : x ^ N ∈ I ^ N := Ideal.pow_mem_pow hx N
      rw [hN, Ideal.mem_bot] at hxN
      exact hxN
    · intro hnil
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
      rw [← hs]
      apply span_finset_pow_eq_bot
      intro a ha
      exact hnil a (hs ▸ Ideal.subset_span (Finset.mem_coe.mpr ha))
  · let I : Ideal CounterR :=
      { carrier := {f : CounterR | (∀ n, (2 : ZMod (2 ^ (n + 1))) ∣ f n) ∧ Set.Finite {n : ℕ | f n ≠ 0}}
        zero_mem' := ⟨fun _ => dvd_zero _, by simp⟩
        add_mem' := by
          intro a b ha hb
          refine ⟨fun n => dvd_add (ha.1 n) (hb.1 n), ?_⟩
          refine (ha.2.union hb.2).subset fun n hn => ?_
          by_contra h
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
          exact hn (by simp [h.1, h.2])
        smul_mem' := by
          intro c x hx
          refine ⟨fun n => dvd_mul_of_dvd_right (hx.1 n) (c n), ?_⟩
          refine hx.2.subset fun n hn => ?_
          intro hx0
          exact hn (by simp [smul_eq_mul, hx0]) }
    refine ⟨CounterR, inferInstance, I, ?_, ?_⟩
    · intro f hf
      classical
      let S : Finset ℕ := hf.2.toFinset
      let M : ℕ := S.sup id + 1
      refine ⟨M, ?_⟩
      funext n
      simp only [Pi.pow_apply, Pi.zero_apply]
      by_cases hn : n ∈ S
      · have hle : n + 1 ≤ M := by
          have : n ≤ S.sup id := Finset.le_sup (f := id) hn
          omega
        obtain ⟨c, hc⟩ := hf.1 n
        rw [hc, mul_pow]
        have h2pow : (2 : ZMod (2 ^ (n + 1))) ^ M = 0 := by
          rw [show (2 : ZMod (2 ^ (n + 1))) ^ M = ((2 ^ M : ℕ) : ZMod (2 ^ (n + 1))) by push_cast; rfl]
          rw [ZMod.natCast_eq_zero_iff]
          exact Nat.pow_dvd_pow 2 hle
        rw [h2pow, zero_mul]
      · have hf0 : f n = 0 := by
          by_contra hne
          exact hn (hf.2.mem_toFinset.mpr hne)
        rw [hf0, zero_pow (by omega)]
    · intro N hN
      by_cases hN0 : N = 0
      · subst hN0
        rw [pow_zero, Ideal.one_eq_top] at hN
        have h1 : (1 : CounterR) ∈ (⊥ : Ideal CounterR) := hN ▸ Submodule.mem_top
        rw [Ideal.mem_bot] at h1
        have h10 := congrFun h1 0
        have : (1 : ZMod 2) ≠ 0 := by decide
        exact this h10
      · let e : CounterR := fun n => if h : n = N then (2 : ZMod (2 ^ (n + 1))) else 0
        have heI : e ∈ I := by
          refine ⟨fun n => ?_, ?_⟩
          · dsimp only [e]
            split_ifs
            · exact dvd_refl _
            · exact dvd_zero _
          · refine (Set.finite_singleton N).subset fun n hn => ?_
            dsimp only [e] at hn
            by_contra hne
            exact hn (dif_neg hne)
        have heN : e ^ N ∈ I ^ N := Ideal.pow_mem_pow heI N
        rw [hN, Ideal.mem_bot] at heN
        have hval := congrFun heN N
        simp only [Pi.pow_apply, Pi.zero_apply, e, ↓reduceDIte] at hval
        rw [show (2 : ZMod (2 ^ (N + 1))) ^ N = ((2 ^ N : ℕ) : ZMod (2 ^ (N + 1))) by push_cast; rfl] at hval
        rw [ZMod.natCast_eq_zero_iff] at hval
        have hle : 2 ^ (N + 1) ≤ 2 ^ N := Nat.le_of_dvd (by positivity) hval
        have hlt : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N)
        omega
