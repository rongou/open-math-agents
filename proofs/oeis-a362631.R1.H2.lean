import OMAReductions.R_oeis_a362631_R1

/-! If a prime `p` is still unused, the first term divisible by any prime
larger than `p` must be composite. It is coprime to `p` and has an earlier
multiple of `p`. The last earlier multiple makes the rule select `p` before
a larger prime can appear as a term. -/

namespace OMA.GreedyPrimeOrder

open OMA.S_oeis_a362631

private def switches (x y : ℕ) : Finset ℕ := y.primeFactors.filter (fun p => ¬ p ∣ x)

private def divisorChoice (x y : ℕ) : ℕ :=
  if h : (switches x y).Nonempty then (switches x y).max' h else 1

private def allowed (d : ℕ) (l : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ l ∧ d ∣ m}

private theorem next_eq_inf (x y : ℕ) (l : List ℕ) :
    next (x :: y :: l) = sInf (allowed (divisorChoice x y) (x :: y :: l)) := by
  classical
  by_cases h : (y.primeFactors.filter (fun p => ¬ p ∣ x)).Nonempty <;>
    simp [next, divisorChoice, allowed, switches, h]

private theorem divisor_spec (x y : ℕ) :
    divisorChoice x y = 1 ∨ (divisorChoice x y).Prime ∧ divisorChoice x y ∣ y := by
  unfold divisorChoice
  split
  · rename_i h
    have hm := Finset.max'_mem (switches x y) h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hm).1
    exact Or.inr ⟨hp, hd⟩
  · exact Or.inl rfl

private theorem divisor_pos (x y : ℕ) : 0 < divisorChoice x y := by
  rcases divisor_spec x y with h | ⟨h, _⟩
  · simp [h]
  · exact h.pos

private theorem allowed_nonempty (d : ℕ) (l : List ℕ) (hd : 0 < d) : (allowed d l).Nonempty := by
  let M := l.toFinset.sup id
  have hgt : M < d * (M + 1) := lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_mul_of_pos_left _ hd)
  refine ⟨d * (M + 1), by omega, ?_, dvd_mul_right _ _⟩
  intro h
  have hle : d * (M + 1) ≤ M := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
  omega

private theorem next_valid (x y : ℕ) (l : List ℕ) :
    next (x :: y :: l) ∈ allowed (divisorChoice x y) (x :: y :: l) := by
  rw [next_eq_inf]
  exact Nat.sInf_mem (allowed_nonempty _ _ (divisor_pos x y))

private theorem next_le {x y m : ℕ} {l : List ℕ}
    (hm : m ∈ allowed (divisorChoice x y) (x :: y :: l)) : next (x :: y :: l) ≤ m := by
  rw [next_eq_inf]
  exact Nat.sInf_le hm

private theorem forcing {p x y : ℕ} {l : List ℕ} (hp : p.Prime) (hy : 0 < y)
    (hpy : p ∣ y) (hpx : ¬ p ∣ x) (hmax : ∀ r, r.Prime → r ∣ y → r ≤ p)
    (hnew : p ∉ x :: y :: l) : next (x :: y :: l) = p := by
  have hm : p ∈ switches x y :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpy, hy.ne'⟩, hpx⟩
  have hn : (switches x y).Nonempty := ⟨p, hm⟩
  have hd : divisorChoice x y = p := by
    rw [divisorChoice, dif_pos hn]
    refine le_antisymm (Finset.max'_le _ _ _ fun r hr => ?_) (Finset.le_max' _ _ hm)
    obtain ⟨hrp, hry, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1
    exact hmax r hrp hry
  have hvalid := next_valid x y l
  have hmpos : 0 < next (x :: y :: l) := hvalid.1
  have hdiv : p ∣ next (x :: y :: l) := by simpa only [hd] using hvalid.2.2
  exact le_antisymm (next_le ⟨hp.pos, hnew, by rw [hd]⟩) (Nat.le_of_dvd hmpos hdiv)

private theorem first_large {p r x y : ℕ} {l : List ℕ}
    (hp : p.Prime) (hr : r.Prime) (hlt : p < r)
    (hsmall : ∀ v ∈ x :: y :: l, ∀ s, s.Prime → s ∣ v → s ≤ p)
    (hpnew : p ∉ x :: y :: l) (hrd : r ∣ next (x :: y :: l)) :
    ¬ (next (x :: y :: l)).Prime ∧ ¬ p ∣ next (x :: y :: l) ∧
      ∃ v ∈ x :: y :: l, p ∣ v := by
  let d := divisorChoice x y
  let m := next (x :: y :: l)
  have hvalid : m ∈ allowed d (x :: y :: l) := next_valid x y l
  obtain ⟨hm, _, hdm⟩ := hvalid
  have hrle : r ≤ m := Nat.le_of_dvd hm hrd
  have hndp : ¬ d ∣ p := by
    intro hdp
    have hle : m ≤ p := next_le ⟨hp.pos, hpnew, hdp⟩
    omega
  have hm' : d.Prime ∧ d ∣ y := by
    rcases divisor_spec x y with hd | hd
    · exact False.elim (hndp (by change d = 1 at hd; simp [hd]))
    · exact hd
  obtain ⟨hd, hdy⟩ := hm'
  have hdle : d ≤ p := hsmall y (by simp) d hd hdy
  have hdlt : d < p := lt_of_le_of_ne hdle (fun he => hndp (by rw [he]))
  have hnew : d*r ∉ x :: y :: l :=
    fun h => (not_le_of_gt hlt) (hsmall (d*r) h r hr (dvd_mul_left _ _))
  have hup : m ≤ d*r := next_le ⟨Nat.mul_pos hd.pos hr.pos, hnew, dvd_mul_right _ _⟩
  have hdown : d*r ≤ m := Nat.le_of_dvd hm
    (Nat.Prime.dvd_mul_of_dvd_ne (by omega) hd hr hdm hrd)
  have hvalue : m = d*r := le_antisymm hup hdown
  refine ⟨?_, ?_, ?_⟩
  · change ¬ m.Prime
    rw [hvalue]
    exact Nat.not_prime_mul hd.ne_one hr.ne_one
  · change ¬ p ∣ m
    rw [hvalue]
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact (not_le_of_gt hdlt) (Nat.le_of_dvd hd.pos h)
    · exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
  · by_contra! h
    have hnew' : d*p ∉ x :: y :: l := fun hmem => h (d*p) hmem (dvd_mul_left _ _)
    have hle : m ≤ d*p := next_le ⟨Nat.mul_pos hd.pos hp.pos, hnew', dvd_mul_right _ _⟩
    rw [hvalue] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hlt hd.pos)) hle

private noncomputable def step (k : ℕ) : ℕ := next (terms k)

private theorem prefix_succ (k : ℕ) : terms (k+1) = step k :: terms k := rfl

private theorem prefix_pair (k : ℕ) : ∃ x y l, terms k = x :: y :: l := by
  induction k with
  | zero => exact ⟨3, 2, [1], rfl⟩
  | succ k ih =>
    obtain ⟨x, y, l, he⟩ := ih
    exact ⟨step k, x, y :: l, (prefix_succ k).trans (congrArg (List.cons (step k)) he)⟩

private theorem step_valid (k : ℕ) : 0 < step k ∧ step k ∉ terms k := by
  obtain ⟨x, y, l, he⟩ := prefix_pair k
  rw [step, he]
  exact ⟨(next_valid x y l).1, (next_valid x y l).2.1⟩

private theorem term_step (k : ℕ) : a (k+4) = step k := by
  simp [a, show ¬ k+4 ≤ 3 by omega, show k+4-3 = k+1 by omega, prefix_succ]

private theorem prefix_mem (k v : ℕ) :
    v ∈ terms k ↔ (1 ≤ v ∧ v ≤ 3) ∨ ∃ t < k, step t = v := by
  induction k with
  | zero => simp [terms]; omega
  | succ k ih =>
    rw [prefix_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | h | ⟨t, ht, he⟩)
      · exact Or.inr ⟨k, by omega, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, he⟩
    · rintro (h | ⟨t, ht, he⟩)
      · exact Or.inr (Or.inl h)
      · by_cases h : t = k
        · subst t
          exact Or.inl he.symm
        · exact Or.inr (Or.inr ⟨t, by omega, he⟩)

private theorem index_of_mem {k v : ℕ} (hv : v ∈ terms k) :
    ∃ j, 0 < j ∧ j ≤ k+3 ∧ a j = v := by
  rcases (prefix_mem k v).mp hv with h | ⟨t, ht, he⟩
  · exact ⟨v, by omega, by omega, by simp [a, h.2]⟩
  · exact ⟨t+4, by omega, by omega, (term_step t).trans he⟩

private theorem term_mem {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k+3) : a j ∈ terms k := by
  apply (prefix_mem k (a j)).mpr
  by_cases h : j ≤ 3
  · simp only [a, if_pos h]
    exact Or.inl ⟨hj, h⟩
  · refine Or.inr ⟨j-4, by omega, ?_⟩
    rw [← term_step, Nat.sub_add_cancel (by omega : 4 ≤ j)]

private theorem term_distinct {i j : ℕ} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  intro he
  by_cases h : j ≤ 3
  · have hi3 := (le_of_lt hij).trans h
    simp [a, h, hi3] at he
    omega
  · have hj : j - 4 + 4 = j := by omega
    have hs : a j = step (j-4) := by simpa only [hj] using term_step (j-4)
    have hm : a i ∈ terms (j-4) := term_mem hi (by omega)
    rw [he, hs] at hm
    exact (step_valid (j-4)).2 hm

private theorem force_after_gap {p t : ℕ} (hp : p.Prime) (hpt : p ∣ step t)
    (hg : ¬ p ∣ step (t+1)) (hmax : ∀ r, r.Prime → r ∣ step t → r ≤ p)
    (hnew : p ∉ terms (t+2)) : step (t+2) = p := by
  have he : terms (t+2) = step (t+1) :: step t :: terms t := by
    rw [show t+2 = t+1+1 by omega, prefix_succ, prefix_succ]
  rw [he] at hnew
  rw [step, he]
  exact forcing hp (step_valid t).1 hpt hg hmax hnew

private theorem earlier_term {i j : ℕ} (_hi : 0 < i) (hj : 0 < j)
    (hp : (a i).Prime) (hq : (a j).Prime) (hpq : a i < a j) : i < j := by
  classical
  by_contra! hij
  let p := a i
  let q := a j
  change p.Prime at hp
  change q.Prime at hq
  change p < q at hpq
  by_cases hp3 : p ≤ 3
  · have hjp : p < j := by
      by_contra! h
      have hqj : q = j := by simp [q, a, h.trans hp3]
      omega
    have hpi : a p = p := by simp [a, hp3]
    exact (term_distinct hp.pos (hjp.trans_le hij)) hpi
  have hj3 : 3 < j := by
    by_contra! h
    have hqj : q = j := by simp [q, a, h]
    omega
  have missing (l : ℕ) (hl : l+3 < j) : p ∉ terms l := by
    intro hm
    obtain ⟨t, ht, htl, hval⟩ := index_of_mem hm
    exact (term_distinct ht (by omega : t < i)) hval
  let large (k : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ step k
  have hjstep : step (j-4) = q := by
    rw [← term_step, Nat.sub_add_cancel (by omega : 4 ≤ j)]
  have hJ : large (j-4) := ⟨q, hq, hpq, hjstep.symm ▸ dvd_refl q⟩
  have found : ∃ k, large k := ⟨j-4, hJ⟩
  let k := Nat.find found
  have hk : k ≤ j-4 := Nat.find_min' found hJ
  obtain ⟨r, hr, hpr, hrd⟩ := Nat.find_spec found
  change r ∣ step k at hrd
  have hbefore (t : ℕ) (ht : t < k) (s : ℕ) (hsp : s.Prime) (hsd : s ∣ step t) : s ≤ p := by
    by_contra! hgt
    exact Nat.find_min found ht ⟨s, hsp, hgt, hsd⟩
  have hsmall (v : ℕ) (hv : v ∈ terms k) (s : ℕ) (hs : s.Prime) (hsd : s ∣ v) : s ≤ p := by
    rcases (prefix_mem k v).mp hv with ⟨hv1, hv3⟩ | ⟨t, ht, he⟩
    · have hle := Nat.le_of_dvd (by omega : 0 < v) hsd
      omega
    · exact hbefore t ht s hs (he.symm ▸ hsd)
  have hlarge : ¬ (step k).Prime ∧ ¬ p ∣ step k ∧ ∃ v ∈ terms k, p ∣ v := by
    have hm := missing k (by omega)
    obtain ⟨x, y, l, hxy⟩ := prefix_pair k
    rw [step, hxy] at hrd ⊢
    rw [hxy] at hsmall hm
    exact first_large hp hr hpr hsmall hm hrd
  have hkj : k+4 < j := by
    by_contra! h
    have he : k = j-4 := by omega
    exact hlarge.1 (by rwa [he, hjstep])
  obtain ⟨v, hv, hvd⟩ := hlarge.2.2
  have firstMultiple : ∃ t < k, p ∣ step t := by
    rcases (prefix_mem k v).mp hv with ⟨hv1, hv3⟩ | ⟨t, ht, he⟩
    · have hle := Nat.le_of_dvd (by omega : 0 < v) hvd
      omega
    · exact ⟨t, ht, he.symm ▸ hvd⟩
  let multiples := (Finset.range k).filter (fun t => p ∣ step t)
  have hmultiples : multiples.Nonempty := by
    obtain ⟨t, ht, hd⟩ := firstMultiple
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hd⟩⟩
  let t := multiples.max' hmultiples
  have htm : t ∈ multiples := Finset.max'_mem _ _
  obtain ⟨ht', htd⟩ := Finset.mem_filter.mp htm
  have ht := Finset.mem_range.mp ht'
  have hgap : ¬ p ∣ step (t+1) := by
    by_cases htk : t+1 < k
    · intro hd
      have hmem : t+1 ∈ multiples := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, hd⟩
      have hle : t+1 ≤ t := Finset.le_max' _ _ hmem
      omega
    · have he : t+1 = k := by omega
      simpa only [he] using hlarge.2.1
  have hpstep : step (t+2) = p :=
    force_after_gap hp htd hgap (hbefore t ht) (missing (t+2) (by omega))
  have hpidx : a (t+6) = p := by simpa [Nat.add_assoc] using (term_step (t+2)).trans hpstep
  have hit : i = t+6 := by
    by_contra hne
    exact (term_distinct (by omega) (by omega : t+6 < i)) hpidx
  have he : i = j := by omega
  change a i < a j at hpq
  rw [he] at hpq
  exact (lt_irrefl (a j)) hpq

end OMA.GreedyPrimeOrder

theorem OMA.solution : OMA.R_oeis_a362631_R1.H2 := by
  intro i j hi hj hp hq hpq
  exact OMA.GreedyPrimeOrder.earlier_term hi hj hp hq hpq
