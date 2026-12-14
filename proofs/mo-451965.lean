import OMAStatements.S_mo_451965
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Range

open OMA.S_mo_451965

private lemma exists_lt_max (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ r : ℕ, 0 < r → ∃ k < r, ∀ l < r, ¬ lt k l := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, by omega, fun l hl => ?_⟩
      have : l = 0 := by omega
      subst this
      exact irrefl 0
    · obtain ⟨k, hkr, hkmax⟩ := ih (by omega)
      rcases trichotomous (r := lt) k r with hlt | heq | hgt
      · refine ⟨r, by omega, fun l hl hrl => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlr | rfl
        · exact hkmax l hlr (_root_.trans hlt hrl)
        · exact irrefl l hrl
      · omega
      · refine ⟨k, by omega, fun l hl hkl => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlr | rfl
        · exact hkmax l hlr hkl
        · exact asymm hgt hkl

private lemma lt_of_nextVal (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt]
    {v m : ℕ} (h : nextVal lt v = some m) : v < m := by
  classical
  by_cases hex : ∃ m' : ℕ, ∀ k ≤ v, ∃ l < m', lt k l
  · simp only [nextVal, dif_pos hex] at h
    injection h with hm
    have hspec : ∀ k ≤ v, ∃ l < m, lt k l :=
      hm ▸ @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex
    by_contra hle
    have hm_le : m ≤ v := Nat.le_of_not_lt hle
    have hm_pos : 0 < m := by
      obtain ⟨l, hl, _⟩ := hspec 0 (Nat.zero_le v)
      omega
    obtain ⟨k, hkm, hkmax⟩ := exists_lt_max lt m hm_pos
    obtain ⟨l, hlm, hkl⟩ := hspec k (by omega)
    exact hkmax l hlm hkl
  · simp only [nextVal, dif_neg hex] at h
    cases h

private lemma seq_strictMono (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ {i j vi vj : ℕ}, i < j → seq lt i = some vi → seq lt j = some vj → vi < vj := by
  intro i j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro vi vj hij hi hj
    simp only [seq] at hj
    cases hseqj : seq lt j with
    | none => simp [hseqj] at hj
    | some u =>
      simp only [hseqj, Option.bind_some] at hj
      have huv : u < vj := lt_of_nextVal lt hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
      · exact Nat.lt_trans (ih hlt hi hseqj) huv
      · rw [hi] at hseqj
        injection hseqj with hvu
        omega

private lemma le_of_seq (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ {n v : ℕ}, seq lt n = some v → n ≤ v := by
  intro n
  induction n with
  | zero => intro v hv; simp [seq] at hv; omega
  | succ n ih =>
    intro v hv
    simp only [seq] at hv
    cases hseq : seq lt n with
    | none => simp [hseq] at hv
    | some u =>
      simp only [hseq, Option.bind_some] at hv
      have hu := ih hseq
      have huv := lt_of_nextVal lt hv
      omega

private lemma seq_none_of_le {lt : ℕ → ℕ → Prop} {k n : ℕ}
    (hk : seq lt k = none) (hkn : k ≤ n) : seq lt n = none := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; exact hk
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · exact hk
    · simp only [seq, ih (by omega), Option.bind_none]

theorem OMA.solution : type_of% @OMA.S_mo_451965.main := by
  classical
  intro lt _
  constructor
  · intro hinf x
    by_contra hno
    have hmax : ∀ y : ℕ, ¬ lt x y := fun y hy => hno ⟨y, hy⟩
    have hnone : seq lt (x + 1) = none := by
      cases hval : seq lt (x + 1) with
      | none => rfl
      | some m =>
        simp only [seq] at hval
        cases hx : seq lt x with
        | none => simp [hx] at hval
        | some v =>
          simp only [hx, Option.bind_some] at hval
          have hxv : x ≤ v := le_of_seq lt hx
          by_cases hex : ∃ m' : ℕ, ∀ k ≤ v, ∃ l < m', lt k l
          · obtain ⟨l, _, hxl⟩ := (Nat.find_spec hex) x hxv
            exact False.elim (hmax l hxl)
          · simp only [nextVal, dif_neg hex] at hval
            cases hval
    have hsub : {v : ℕ | ∃ n : ℕ, seq lt n = some v} ⊆
        (fun n => (seq lt n).getD 0) '' ((Finset.range (x + 1) : Finset ℕ) : Set ℕ) := by
      intro v ⟨n, hn⟩
      have hlt : n < x + 1 := by
        by_contra hge
        have := seq_none_of_le hnone (Nat.le_of_not_lt hge)
        rw [this] at hn
        simp at hn
      exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), by simp [hn]⟩
    exact hinf ((((Finset.range (x + 1) : Finset ℕ).finite_toSet).image _).subset hsub)
  · intro hno
    have hex_bound : ∀ v : ℕ, ∃ m : ℕ, ∀ k ≤ v, ∃ l < m, lt k l := by
      intro v
      induction v with
      | zero =>
        obtain ⟨y, hy⟩ := hno 0
        exact ⟨y + 1, fun k hk => ⟨y, by omega, by rw [Nat.le_zero.mp hk]; exact hy⟩⟩
      | succ v ih =>
        obtain ⟨m₁, hm₁⟩ := ih
        obtain ⟨y, hy⟩ := hno (v + 1)
        refine ⟨max m₁ (y + 1), fun k hk => ?_⟩
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · obtain ⟨l, hl, hkl⟩ := hm₁ k (Nat.lt_succ_iff.mp hlt)
          exact ⟨l, lt_of_lt_of_le hl (le_max_left _ _), hkl⟩
        · exact ⟨y, lt_of_lt_of_le (by omega) (le_max_right _ _), hy⟩
    have hdef : ∀ n : ℕ, ∃ v : ℕ, seq lt n = some v := by
      intro n
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        obtain ⟨v, hv⟩ := ih
        simp only [seq, hv, Option.bind_some, nextVal]
        rw [dif_pos (hex_bound v)]
        exact ⟨_, rfl⟩
    let f : ℕ → ℕ := fun n => (seq lt n).getD 0
    have hf_eq : ∀ n : ℕ, seq lt n = some (f n) := by
      intro n
      obtain ⟨v, hv⟩ := hdef n
      simp [f, hv]
    have hf_mono : StrictMono f := fun i j hij =>
      seq_strictMono lt hij (hf_eq i) (hf_eq j)
    have hsub : Set.range f ⊆ {v : ℕ | ∃ n : ℕ, seq lt n = some v} := by
      rintro v ⟨n, rfl⟩
      exact ⟨n, hf_eq n⟩
    exact (Set.infinite_range_of_injective hf_mono.injective).mono hsub
