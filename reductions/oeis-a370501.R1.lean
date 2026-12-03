import OMAStatements.S_oeis_a370501
import Mathlib

/-!
# A370501 reduces to recurrence of compatible predecessors

The greedy step is defined for every prefix: multiply the previous term by a
prime larger than its sum of prime factors and all entries of the prefix.
This also gives arbitrarily large neighbors of any fixed integer above one.

The sequence is injective and positive. A number with arbitrarily late
compatible predecessors must eventually be selected, because every time it
is available the greedy choice is at most that number and cannot be repeated.
The remaining conditions ask for arbitrarily late multiples of each prime
whose sum of prime factors avoids any prescribed common factor. For the
converse, such multiples are unbounded in the integers: multiply an odd
prime by a power of two so its sum of prime factors is a larger prime.
For the prime two, start from six instead.
-/

namespace OMA.R_oeis_a370501_R1

open OMA.S_oeis_a370501

private theorem sopfr_pos {n : ℕ} (hn : 1 < n) : 0 < sopfr n := by
  unfold sopfr
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (Nat.primeFactorsList_ne_nil n |>.2 hn)
  exact (Nat.prime_of_mem_primeFactorsList hp).pos.trans_le (List.le_sum_of_mem hp)

private theorem arbitrarily_large_compatible (m B : ℕ) (hm : 1 < m) :
    ∃ n : ℕ, B < n ∧ (1 < Nat.gcd n m ∧ Nat.Coprime (sopfr n) (sopfr m)) := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max B (sopfr m) + 1)
  have hqB : B < q := by omega
  have hqs : sopfr m < q := by omega
  have hcp : Nat.Coprime q (sopfr m) := hprime.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hqs) (Nat.le_of_dvd (sopfr_pos hm) hd))
  have he : sopfr (m*q) = sopfr m + q := by
    unfold sopfr
    rw [(Nat.perm_primeFactorsList_mul (show m ≠ 0 by omega) hprime.ne_zero).sum_eq,
      List.sum_append, Nat.primeFactorsList_prime hprime, List.sum_singleton]
  refine ⟨m*q, hqB.trans_le ?_, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_left q (by omega)
  · simpa using hm
  · rw [he, Nat.Coprime, add_comm, Nat.gcd_add_self_left]
    exact hcp

private theorem next_isLeast (l : List ℕ) (hl : 1 < l.headD 0) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ l ∧ (1 < Nat.gcd m (l.headD 0) ∧ Nat.Coprime (sopfr m) (sopfr (l.headD 0)))} (next l) := by
  classical
  let B := l.toFinset.sup id
  obtain ⟨n, hn, hc⟩ := arbitrarily_large_compatible (l.headD 0) B hl
  have hn' : n ∉ l := fun h => (not_le_of_gt hn) (Finset.le_sup (f := id) (List.mem_toFinset.mpr h))
  exact isLeast_csInf ⟨n, by omega, hn', hc⟩

private theorem terms_head_gt (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 1 < next (terms k)
    have h := (next_isLeast _ ih).1
    exact h.2.2.1.trans_le (Nat.gcd_le_left _ h.1)

private theorem terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    exact List.nodup_cons.mpr ⟨(next_isLeast _ (terms_head_gt k)).1.2.1, ih⟩

private theorem terms_pos (k : ℕ) : ∀ m ∈ terms k, 0 < m := by
  induction k with
  | zero =>
    intro m hm
    change m ∈ ([2,1] : List ℕ) at hm
    simp at hm
    omega
  | succ k ih =>
    intro m hm
    change m ∈ next (terms k) :: terms k at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (next_isLeast _ (terms_head_gt k)).1.1
    · exact ih m hm

private theorem terms_length (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => decide
  | succ k ih => simp only [terms, List.length_cons, ih]

private theorem reverse_prefix {k l : ℕ} (h : k ≤ l) :
    ∃ tail : List ℕ, (terms l).reverse = (terms k).reverse ++ tail := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  induction j with
  | zero => exact ⟨[], by simp⟩
  | succ j ih =>
    obtain ⟨tail, htail⟩ := ih (by omega)
    refine ⟨tail ++ [next (terms (k+j))], ?_⟩
    simp [terms, htail, List.append_assoc]

private theorem a_eq_getD {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k+2) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  let l := max n k
  have hn' : n-1 < (terms n).reverse.length := by simp [terms_length]; omega
  have hk' : n-1 < (terms k).reverse.length := by simp [terms_length]; omega
  obtain ⟨ta,hta⟩ := reverse_prefix (le_max_left n k)
  obtain ⟨tb,htb⟩ := reverse_prefix (le_max_right n k)
  unfold a
  calc
    _ = (terms l).reverse.getD (n-1) 0 := by
      rw [hta, List.getD_append _ _ _ _ hn']
    _ = _ := by rw [htb, List.getD_append _ _ _ _ hk']

private theorem a_from_head (k : ℕ) : a (k+2) = (terms k).headD 0 := by
  rw [a_eq_getD (by omega) (by omega : k+2 ≤ k+2),
    List.getD_reverse _ (by simpa only [terms_length] using (show k+2-1 < k+2 by omega))]
  rw [show (terms k).length - 1 - (k+2-1) = 0 by rw [terms_length]; omega]
  cases h : terms k <;> rfl

private theorem a_one : a 1 = 1 := by
  rw [a_eq_getD (by decide) (by decide : 1 ≤ 0+2)]
  rfl

private theorem a_mem_terms {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k+2) : a n ∈ terms k := by
  have hidx : n-1 < (terms k).reverse.length := by simp [terms_length]; omega
  rw [a_eq_getD hn hk, List.getD_eq_getElem _ _ hidx, ← List.mem_reverse]
  exact List.getElem_mem hidx

theorem a_injOn : Set.InjOn a {n | 1 ≤ n} := by
  intro n hn m hm h
  let k := max n m
  have hn' : n ≤ k+2 := (le_max_left n m).trans (by omega)
  have hm' : m ≤ k+2 := (le_max_right n m).trans (by omega)
  have hin : n-1 < (terms k).reverse.length := by simp [terms_length]; omega
  have him : m-1 < (terms k).reverse.length := by simp [terms_length]; omega
  rw [a_eq_getD hn hn', a_eq_getD hm hm', List.getD_eq_getElem _ _ hin,
    List.getD_eq_getElem _ _ him] at h
  have hd : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
  have he := (hd.getElem_inj_iff (hi := hin) (hj := him)).mp h
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  omega

/-- Along the even terms, the factor sums are repeatedly coprime to each positive modulus. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Even (a n) ∧
    Nat.Coprime d (sopfr (a n))

/-- For each odd prime, the same recurrence holds along its multiples. -/
def H2 : Prop :=
  ∀ p d : ℕ, p.Prime → Odd p → 0 < d → ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ p ∣ a n ∧ Nat.Coprime d (sopfr (a n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370501.main := by
  intro heven hodd
  have h (m : ℕ) (hm : 1 < m) (N : ℕ) :
      ∃ n : ℕ, N ≤ n ∧ 1 < Nat.gcd m (a n) ∧ Nat.Coprime (sopfr m) (sopfr (a n)) := by
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have aux (n : ℕ) (hn : N ≤ n) (hpn : p ∣ a n)
        (hc : Nat.Coprime (sopfr m) (sopfr (a n))) :
        N ≤ n ∧ 1 < Nat.gcd m (a n) ∧ Nat.Coprime (sopfr m) (sopfr (a n)) := by
      exact ⟨hn, hp.one_lt.trans_le
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hpm hpn)), hc⟩
    by_cases h₂ : p = 2
    · obtain ⟨n,hn,hnₑ,hc⟩ := heven (sopfr m) (sopfr_pos hm) N
      exact ⟨n, aux n hn (h₂ ▸ even_iff_two_dvd.mp hnₑ) hc⟩
    · obtain ⟨n,hn,hpn,hc⟩ := hodd p (sopfr m) hp (hp.odd_of_ne_two h₂) (sopfr_pos hm) N
      exact ⟨n, aux n hn hpn hc⟩
  refine ⟨fun n hn => terms_pos n _ (a_mem_terms hn (by omega)), a_injOn, ?_⟩
  intro m hm
  by_cases h1 : m = 1
  · subst m
    exact ⟨1, by decide, a_one⟩
  by_contra! hmiss
  let S : Set ℕ := {n | 1 ≤ n ∧ a n ≤ m}
  have hs : S.Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_le_nat m).subset (by rintro _ ⟨n,hn,rfl⟩; exact hn.2)
    · exact a_injOn.mono (fun _ hn => hn.1)
  obtain ⟨B,hB⟩ := hs.bddAbove
  obtain ⟨n,hn,hc⟩ := h m (by exact lt_of_le_of_ne hm (Ne.symm h1)) (max 2 (B+1))
  have hn2 : 2 ≤ n := (le_max_left 2 (B+1)).trans hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn2
  have hhead : a n = (terms k).headD 0 := by rw [hk, add_comm]; exact a_from_head k
  have hnot : m ∉ terms k := by
    intro hmem
    have hrev : m ∈ (terms k).reverse := by simpa using hmem
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hrev
    have hn' : i+1 ≤ k+2 := by simpa [terms_length] using (Nat.succ_le_of_lt hi)
    have ha := a_eq_getD (by omega : 1 ≤ i+1) hn'
    rw [show i+1-1=i by omega, List.getD_eq_getElem _ _ hi, hei] at ha
    exact hmiss ⟨i+1, by show 1 ≤ i+1; omega, ha⟩
  have hnxt := (next_isLeast _ (terms_head_gt k)).2
    (show m ∈ {m' : ℕ | 0 < m' ∧ m' ∉ terms k ∧ (1 < Nat.gcd m' ((terms k).headD 0) ∧ Nat.Coprime (sopfr m') (sopfr ((terms k).headD 0)))} from
      ⟨by exact Nat.zero_lt_of_lt (lt_of_le_of_ne hm (Ne.symm h1)), hnot, hhead ▸ hc⟩)
  have hanxt : a (n+1) = next (terms k) := by
    have he : n+1 = (k+1)+2 := by omega
    rw [he, a_from_head]
    rfl
  have hbound : n+1 ≤ B := hB (show n+1 ∈ S from ⟨by omega, hanxt ▸ hnxt⟩)
  omega

private theorem unbounded_prime_factor_sum {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (B : ℕ) :
    ∃ v : ℕ, B < v ∧ p ∣ v ∧ Nat.Coprime d (sopfr v) := by
  let m := if p = 2 then 6 else p
  have hm : 0 < m := by dsimp [m]; split <;> have := hp.pos <;> omega
  have hdiv : p ∣ m := by
    dsimp [m]
    split
    · rename_i h; subst p; decide
    · exact dvd_refl p
  have hodd : Odd (sopfr m) := by
    dsimp [m]
    split
    · refine ⟨2, ?_⟩
      change sopfr (2*3) = 2*2+1
      unfold sopfr
      rw [(Nat.perm_primeFactorsList_mul (by decide : (2:ℕ) ≠ 0)
        (by decide : (3:ℕ) ≠ 0)).sum_eq, List.sum_append,
        Nat.primeFactorsList_prime Nat.prime_two, Nat.primeFactorsList_prime Nat.prime_three]
      decide
    · rename_i h
      show Odd (sopfr p)
      rw [sopfr, Nat.primeFactorsList_prime hp, List.sum_singleton]
      exact hp.odd_of_ne_two h
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (max (sopfr m+2*(B+1)) (max d 2)+1)
  have hqo : Odd q := hqp.odd_of_ne_two (by omega)
  have hco : Nat.Coprime d q := (hqp.coprime_iff_not_dvd.mpr
    (fun h => (show ¬ q ≤ d by omega) (Nat.le_of_dvd hd h))).symm
  obtain ⟨e, he⟩ : ∃ e : ℕ, q = sopfr m+2*e := by
    obtain ⟨a,ha⟩ := hqo
    obtain ⟨b,hb⟩ := hodd
    exact ⟨a-b, by omega⟩
  have hlarge : B < e := by omega
  refine ⟨m*2^e, hlarge.trans (e.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ hm)),
    hdiv.trans (dvd_mul_right _ _), ?_⟩
  have hs : sopfr (m*2^e) = q := by
    unfold sopfr
    rw [(Nat.perm_primeFactorsList_mul hm.ne' (by positivity : (2:ℕ)^e ≠ 0)).sum_eq,
      List.sum_append, Nat.prime_two.primeFactorsList_pow, List.sum_replicate]
    exact (by simpa [sopfr, nsmul_eq_mul, mul_comm] using he.symm)
  rwa [hs]

/-- Surjectivity would also imply both prime recurrence conditions. -/
theorem recurrence_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a370501.main := by
  refine ⟨fun h => main h.1 h.2, ?_⟩
  intro h
  have recur (p d : ℕ) (hp : p.Prime) (hd : 0 < d) (N : ℕ) :
      ∃ n : ℕ, N ≤ n ∧ p ∣ a n ∧ Nat.Coprime d (sopfr (a n)) := by
    classical
    let B := (terms N).toFinset.sup id
    obtain ⟨v,hv,hpdiv,hc⟩ := unbounded_prime_factor_sum hp hd B
    obtain ⟨n,hn,he⟩ := h.surjOn (show 1 ≤ v from (Nat.succ_le_succ (Nat.zero_le B)).trans (Nat.succ_le_of_lt hv))
    have hn' : N ≤ n := by
      by_contra! hlt
      have hmem := a_mem_terms hn (show n ≤ N+2 by omega)
      rw [he] at hmem
      exact (not_le_of_gt hv) (Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem))
    exact ⟨n,hn',he.symm ▸ hpdiv,he.symm ▸ hc⟩
  refine ⟨fun d hd N => ?_, fun p d hp _ hd N => recur p d hp hd N⟩
  obtain ⟨n,hn,hp,hc⟩ := recur 2 d Nat.prime_two hd N
  exact ⟨n,hn,even_iff_two_dvd.mpr hp,hc⟩

end OMA.R_oeis_a370501_R1
