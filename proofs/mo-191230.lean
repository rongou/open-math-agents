import OMAStatements.S_mo_191230
import Mathlib
open OMA.S_mo_191230 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_191230.main := by
  classical
  intro G B E _ _ _ _ _ _ _ d θ P hs hd hp hsum herg
  let A := avoid d θ P
  have bounds : ∀ n a g q, 0 ≤ A a n g q ∧ A a n g q ≤ 1 := by
    intro n
    induction n with
    | zero => simp [A, avoid]
    | succ n ih =>
      intro a g q
      simp only [A, avoid]
      split_ifs
      · norm_num
      · constructor
        · exact Finset.sum_nonneg fun r _ => mul_nonneg (hp q r) (ih _ _ _).1
        · calc
            _ ≤ ∑ r, P q r * 1 := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ih _ _ _).2 (hp q r)
            _ = 1 := by simpa using hsum q
  have crit : ∀ n a g q, path d θ P a n g q ↔ A a n g q < 1 := by
    intro n
    induction n with
    | zero => simp [path,A,avoid]
    | succ n ih =>
      intro a g q
      simp only [path,A,avoid]
      split_ifs with h
      · simp [h]
      · simp only [h,false_or]
        constructor
        · rintro ⟨r,hr,hh⟩
          rw [← hsum q]
          apply Finset.sum_lt_sum
          · intro i _
            simpa using mul_le_mul_of_nonneg_left (bounds n a (d g (θ q)) i).2 (hp q i)
          · exact ⟨r, Finset.mem_univ _, by simpa using mul_lt_mul_of_pos_left ((ih _ _ _).1 hh) hr⟩
        · intro hh
          by_contra! hn
          have eq : ∀ i, P q i * A a n (d g (θ q)) i = P q i := by
            intro i
            by_cases hi : 0 < P q i
            · have he := mt (ih a (d g (θ q)) i).2 (hn i hi)
              rw [le_antisymm (bounds _ _ _ _).2 (le_of_not_gt he),mul_one]
            · rw [le_antisymm (le_of_not_gt hi) (hp q i),zero_mul]
          change ∑ i, P q i * A a n (d g (θ q)) i < 1 at hh
          simp_rw [eq,hsum] at hh
          exact lt_irrefl _ hh
  constructor
  · intro h
    have ev : ∀ᶠ n : ℕ in atTop, ∀ a g q, A a n g q < 1 := by
      simp only [Filter.eventually_all]
      intro a g q
      exact (h a g q).eventually_lt_const (by norm_num)
    obtain ⟨N,hN⟩ := ev.exists
    exact ⟨N,fun a g q => (crit _ _ _ _).2 (hN _ _ _)⟩
  · rintro ⟨L,H⟩
    have hL : 0 < L := by
      cases L with
      | zero => exact False.elim (H (Classical.arbitrary G) (Classical.arbitrary G) (Classical.arbitrary B))
      | succ => omega
    let f := fun z : G × G × B => A z.1 L z.2.1 z.2.2
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let b := f z
    have hb : b < 1 := (crit _ _ _ _).1 (H _ _ _)
    have hpos : 0 ≤ b := (bounds _ _ _ _).1
    have ub (a g q) : A a L g q ≤ b := hz (a,g,q) (Finset.mem_univ _)
    have block (a : G) (k : ℕ) (c : ℝ) (hk : ∀ g q, A a k g q ≤ c) : ∀ m g q, A a (k+m) g q ≤ A a m g q * c := by
      intro m
      induction m with
      | zero => simpa [A, avoid] using hk
      | succ m ih =>
        intro g q
        simp only [Nat.add_succ, A, avoid]
        split_ifs
        · simp
        · rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro r _
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih _ _) (hp _ _)
    intro a g q
    have est : ∀ t s g q, A a (s + t*L) g q ≤ b^t := by
      intro t
      induction t with
      | zero => simpa using fun (s : ℕ) (g : G) (q : B) => (bounds s a g q).2
      | succ t ih =>
        intro s g q
        rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ, mul_comm (b^t)]
        exact (block a _ _ (ih s) L g q).trans (mul_le_mul_of_nonneg_right (ub _ _ _) (pow_nonneg hpos _))
    have hdiv : Tendsto (fun n : ℕ => n / L) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun i => ⟨i*L, fun _ hn => (Nat.le_div_iff_mul_le hL).2 hn⟩)
    refine squeeze_zero (fun n => (bounds n a g q).1) ?_ ((tendsto_pow_atTop_nhds_zero_of_lt_one hpos hb).comp hdiv)
    intro n
    have he := est (n/L) (n%L) g q
    rw [Nat.mul_comm (n/L), Nat.mod_add_div] at he
    exact he
