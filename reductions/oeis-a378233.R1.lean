import OMAStatements.S_oeis_a378233
-- A378233 was proposed by David James Sycamore and Michael De Vlieger.
-- Sudharsan Rajendiran supplied its Lean statement.
namespace PrimeGap378233
open OMA.S_oeis_a378233

@[simp] theorem terms_length (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih,Nat.add_assoc]

private theorem old_lookup {k i : ℕ} (hi : i<k+2) :
    (terms (k+1)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  simp only [terms,List.reverse_cons,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]

@[simp] theorem a_one : a 1 = 1 := rfl
@[simp] theorem a_two : a 2 = 2 := rfl

theorem step_value (k : ℕ) : a (k+3) = OMA.S_oeis_a378233.next (terms k) := by
  unfold a
  rw [old_lookup (k:=k+2) (by omega),old_lookup (k:=k+1) (by omega)]
  simp only [terms,List.reverse_cons,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem history_eq (k : ℕ) : terms k = ((List.range (k+2)).map fun i => a (i+1)).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega,List.range_succ,List.map_append,List.reverse_append]
    simp [terms,ih.symm,step_value]

theorem in_history {k i : ℕ} (hi : 1 ≤ i) (hb : i ≤ k+2) : a i ∈ terms k := by
  rw [history_eq,List.mem_reverse,List.mem_map]
  exact ⟨i-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hi]⟩

theorem history_index {k v : ℕ} (h : v ∈ terms k) : ∃ i, 1 ≤ i ∧ i ≤ k+2 ∧ a i = v := by
  rw [history_eq,List.mem_reverse,List.mem_map] at h
  obtain ⟨i,hi,eq⟩ := h
  have := List.mem_range.mp hi
  exact ⟨i+1,by omega,by omega,eq⟩

theorem first_pair (k : ℕ) : (terms k).getD 0 0 = a (k+2) ∧ (terms k).getD 1 0 = a (k+1) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ⟨(step_value k).symm,ih.1⟩

end PrimeGap378233

/-! Arithmetic of the selector in David James Sycamore's A378233, with
numerical investigations by Michael De Vlieger. The registered statement
is due to Sudharsan Rajendiran. -/
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem prime_factor_le_gpf {x q : ℕ} (hx : 0 < x) (hq : q.Prime) (qx : q ∣ x) :
    q ≤ gpf x := Finset.le_sup (f:=id) (hq.mem_primeFactors qx hx.ne')

theorem kernel_isLeast {x : ℕ} (hx : 0 < x) (kernel : PrimorialKernel x) :
    IsLeast {p : ℕ | p.Prime ∧ ¬ p ∣ x} (thePrime x) := by
  obtain ⟨q,large,hq⟩ := Nat.exists_infinite_primes (x+1)
  have present : ({p : ℕ | p.Prime ∧ ¬p ∣ x} : Set ℕ).Nonempty :=
    ⟨q,hq,fun d => by have := Nat.le_of_dvd hx d; omega⟩
  rw [thePrime,if_pos kernel]
  exact ⟨Nat.sInf_mem present,fun _ mem => Nat.sInf_le mem⟩

theorem gap_isGreatest {x : ℕ} (hx : 0 < x) (gap : ¬PrimorialKernel x) :
    IsGreatest {p : ℕ | p.Prime ∧ p < gpf x ∧ ¬p ∣ x} (thePrime x) := by
  have nonempty : ({p : ℕ | p.Prime ∧ p < gpf x ∧ ¬p ∣ x} : Set ℕ).Nonempty := by
    unfold PrimorialKernel at gap
    push Not at gap
    obtain ⟨p,q,hp,hq,pq,qx,miss⟩ := gap
    have bound := prime_factor_le_gpf hx hq qx
    have ne : p ≠ q := fun eq => miss (eq ▸ qx)
    exact ⟨p,hp,by omega,miss⟩
  have bound : BddAbove {p : ℕ | p.Prime ∧ p < gpf x ∧ ¬p ∣ x} :=
    ⟨gpf x,fun _ m => m.2.1.le⟩
  rw [thePrime,if_neg gap]
  exact ⟨Nat.sSup_mem nonempty bound,fun _ mem => le_csSup bound mem⟩

theorem thePrime_spec {x : ℕ} (hx : 0 < x) : (thePrime x).Prime ∧ ¬thePrime x ∣ x := by
  by_cases kernel : PrimorialKernel x
  · exact (kernel_isLeast hx kernel).1
  · have mem := (gap_isGreatest hx kernel).1
    exact ⟨mem.1,mem.2.2⟩

theorem missing_le_thePrime {x p q : ℕ} (hx : 0 < x) (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (qx : q ∣ x) (px : ¬p ∣ x) : p ≤ thePrime x := by
  have gap : ¬ PrimorialKernel x := fun kernel => px (kernel p q hp hq pq.le qx)
  exact (gap_isGreatest hx gap).2 ⟨hp,lt_of_lt_of_le pq (prime_factor_le_gpf hx hq qx),px⟩

/-- A newly maximal factor selects its predecessor as soon as that
predecessor is missing from the two-term product. -/
theorem selects_predecessor {x p q : ℕ} (hx : 0 < x) (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) (qx : q ∣ x) (px : ¬p ∣ x) (top : gpf x ≤ q)
    (neighbors : ∀ s : ℕ, s.Prime → s < q → s ≤ p) : thePrime x = p := by
  have gap : ¬PrimorialKernel x := fun kernel => px (kernel p q hp hq pq.le qx)
  have selected := (gap_isGreatest hx gap).1
  exact le_antisymm (neighbors _ selected.1 (lt_of_lt_of_le selected.2.1 top))
    (missing_le_thePrime hx hp hq pq qx px)

end PrimeGap378233
namespace PrimeGap378233
open OMA.S_oeis_a378233


theorem next_min (l : List ℕ) (hp : 0 < thePrime (l.getD 1 0 * l.getD 0 0)) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ l ∧ thePrime (l.getD 1 0 * l.getD 0 0) ∣ m}
      (OMA.S_oeis_a378233.next l) := by
  let d := thePrime (l.getD 1 0 * l.getD 0 0)
  have bound : l.foldr max 0 < d*(l.foldr max 0+1) := by
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hp)
  have miss : d*(l.foldr max 0+1) ∉ l := by
    intro mem
    have all_le (s : List ℕ) {z : ℕ} (hz : z ∈ s) : z ≤ s.foldr max 0 := by
      induction s with
      | nil => simp at hz
      | cons b s ih =>
        rcases List.mem_cons.mp hz with rfl|hm
        · exact le_max_left _ _
        · exact (ih hm).trans (le_max_right _ _)
    exact (not_lt_of_ge (all_le l mem)) bound
  have ne : ({m : ℕ | 0 < m ∧ m ∉ l ∧ d ∣ m} : Set ℕ).Nonempty :=
    ⟨_,Nat.mul_pos hp (by omega : 0 < l.foldr max 0+1),miss,dvd_mul_right ..⟩
  exact ⟨Nat.sInf_mem ne, fun _ hm => Nat.sInf_le hm⟩

theorem all_pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · interval_cases n <;> simp_all
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    have xp := Nat.mul_pos (ih (k+1) (by omega) (by omega)) (ih (k+2) (by omega) (by omega))
    have d := (thePrime_spec xp).1.pos
    rw [step_value]
    apply (next_min _ ?_).1.1
    simpa only [(first_pair k).1,(first_pair k).2] using d

theorem output_spec (k : ℕ) : ((thePrime (a (k+1)*a (k+2)))).Prime ∧
    IsLeast {m : ℕ | 0 < m ∧ m ∉ terms k ∧ (thePrime (a (k+1)*a (k+2))) ∣ m} (a (k+3)) := by
  have sel := (thePrime_spec (Nat.mul_pos (all_pos (k+1) (by omega)) (all_pos (k+2) (by omega)))).1
  refine ⟨sel,?_⟩
  rw [step_value]
  simpa only [(first_pair k).1,(first_pair k).2] using
    next_min (terms k) (by simpa only [(first_pair k).1,(first_pair k).2] using sel.pos)

theorem earlier_ne {m n : ℕ} (hm : 0 < m) (mn : m < n) : a m ≠ a n := by
  by_cases small : n ≤ 2
  · obtain rfl : m=1 := by omega
    obtain rfl : n=2 := by omega
    decide
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  exact fun eq => (output_spec k).2.1.2.1 (eq ▸ in_history hm (by omega : m ≤ k+2))

theorem same_kernel_order {m n : ℕ} (hm : 1 ≤ m) (mn : m < n)
    (eq : rad (a m) = rad (a n)) : a m < a n := by
  have hn := all_pos n (by omega)
  have ne := earlier_ne hm mn
  by_cases small : m ≤ 2
  · have one : a n ≠ 1 := by simpa using (earlier_ne (m:=1) (by decide) (by omega : 1 < n)).symm
    interval_cases m <;> simp_all <;> omega
  obtain ⟨k,rfl⟩ : ∃ k, m=k+3 := ⟨m-3,by omega⟩
  obtain ⟨prime,spec⟩ := output_spec k
  have dv : (thePrime (a (k+1)*a (k+2))) ∣ rad (a (k+3)) :=
    Finset.dvd_prod_of_mem id (prime.mem_primeFactors spec.1.2.2 (all_pos _ (by omega)).ne')
  rw [eq] at dv
  have un : a n ∉ terms k := by
    intro mem
    obtain ⟨i,hi,b,ev⟩ := history_index mem
    exact earlier_ne hi (by omega) ev
  exact lt_of_le_of_ne (spec.2 ⟨hn,un,dv.trans (Nat.prod_primeFactors_dvd _)⟩) ne
end PrimeGap378233
namespace PrimeGap378233
open OMA.S_oeis_a378233

theorem inject_on : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim (earlier_ne hi lt e)
  · exact eq
  · exact False.elim (earlier_ne hj gt e.symm)

theorem eventually_large (B : ℕ) : ∃ N, ∀ i ≥ N, B < a i := by
  have avoids (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, a i ≠ m := by
    by_cases hit : ∃ j, 1 ≤ j ∧ a j = m
    · obtain ⟨j,hj,rfl⟩ := hit
      exact ⟨j+1,fun i hi eq => earlier_ne hj (by omega) eq.symm⟩
    · exact ⟨1,fun i hi eq => hit ⟨i,hi,eq⟩⟩
  induction B with
  | zero => exact ⟨1,fun i hi => all_pos i hi⟩
  | succ b ih =>
    obtain ⟨N,hn⟩ := ih
    obtain ⟨M,hm⟩ := avoids (b+1)
    exact ⟨max M N,fun i hi => by have := hn i (by omega); have := hm i (by omega); omega⟩

end PrimeGap378233
namespace OMA.R_oeis_a378233_R1
open OMA.S_oeis_a378233 PrimeGap378233

/-- Every positive modulus divides sequence terms arbitrarily far out. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ j > N, m ∣ a j

/-- Repeated appearances of multiples force the selection of a divisor
of the modulus arbitrarily late. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → (∀ N : ℕ, ∃ j > N, m ∣ a j) →
  ∀ N : ℕ, ∃ k ≥ N, thePrime (a (k+1)*a (k+2)) ∣ m

/-- At the first selection of a still unused prime, each smaller prime
has already occurred as a term. -/
def H3 : Prop := ∀ k : ℕ, thePrime (a (k+1)*a (k+2)) ∉ terms k →
  ∀ p : ℕ, p.Prime → p < thePrime (a (k+1)*a (k+2)) → p ∈ terms k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a378233.main := by
  intro recur bridge prior
  constructor
  · refine ⟨fun i hi => all_pos i hi,inject_on,?_⟩
    intro m hm
    change 1 ≤ m at hm
    by_cases one : m=1
    · exact ⟨1,by decide,one ▸ a_one⟩
    obtain ⟨N,large⟩ := eventually_large m
    obtain ⟨k,hk,div⟩ := bridge m (by omega) (recur m hm) N
    have mem : m ∈ terms k := by
      by_contra absent
      have le := (output_spec k).2.2 (show m ∈ _ from ⟨hm,absent,div⟩)
      have lt := large (k+3) (by omega)
      omega
    obtain ⟨i,hi,_,eq⟩ := history_index mem
    exact ⟨i,hi,eq⟩
  · refine ⟨?_,fun _ _ hi lt eq => same_kernel_order hi lt eq⟩
    intro m n hm mn pm pn
    by_cases small : m ≤ 2
    · have two : m=2 := by
        by_contra neq
        obtain rfl : m=1 := by omega
        exact Nat.not_prime_one (by simpa only [a_one] using pm)
      rw [two,a_two]
      have neq := earlier_ne (m:=2) (by decide) (by omega : 2 < n)
      rw [a_two] at neq
      have := pn.two_le
      omega
    obtain ⟨k,rfl⟩ : ∃ k, m=k+3 := ⟨m-3,by omega⟩
    have spec := output_spec k
    have eq : (thePrime (a (k+1)*a (k+2))) = a (k+3) := (Nat.prime_dvd_prime_iff_eq spec.1 pm).mp spec.2.1.2.2
    have unused : (thePrime (a (k+1)*a (k+2))) ∉ terms k := eq ▸ spec.2.1.2.1
    by_contra! le
    have lt : a n < (thePrime (a (k+1)*a (k+2))) := lt_of_le_of_ne (eq ▸ le) (eq ▸ (earlier_ne hm mn).symm)
    obtain ⟨i,hi,ib,ev⟩ := history_index (prior k unused _ pn lt)
    exact earlier_ne hi (by omega) ev
end OMA.R_oeis_a378233_R1
