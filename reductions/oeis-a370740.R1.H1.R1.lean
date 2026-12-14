import OMAReductions.R_oeis_a370740_R1

-- Credit: @antidepersonalizationer

/-!
# A370740: coverage reduces to the powers of primes

If the greedy rule selects a power of a prime p exceeding the primorial up to
x, every positive multiple x of p has already been used. The primorial target
then contains all prime factors of x, so an unused x would be a smaller
eligible term. This reduces bijectivity to unbounded occurrences of powers of
2 and unbounded occurrences for each odd prime.

Source: https://oeis.org/A370740
-/

namespace PrimorialGreedy

open OMA.S_oeis_a370740

private theorem le_sum_of_entry {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

theorem target_spec (L : List ℕ) : IsPrimorial ((sInf {q : ℕ | IsPrimorial q ∧ q ∉ L})) ∧ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) ∉ L := by
  apply Nat.sInf_mem (s := {q : ℕ | IsPrimorial q ∧ q ∉ L})
  refine ⟨primorial (L.sum + 1), ⟨L.sum + 1, rfl⟩, ?_⟩
  intro h
  have := le_sum_of_entry h
  have hbound : L.sum + 1 ≤ primorial (L.sum + 1) := le_primorial_self
  omega

theorem target_le {L : List ℕ} {q : ℕ} (h : IsPrimorial q) (hn : q ∉ L) : (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) ≤ q :=
  Nat.sInf_le (show q ∈ {k : ℕ | IsPrimorial k ∧ k ∉ L} from ⟨h, hn⟩)

theorem target_pos (L : List ℕ) : 0 < (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) := by
  obtain ⟨m, hm⟩ := (target_spec L).1
  rw [hm]
  exact primorial_pos m

theorem primorial_dvd_of_le {p q : ℕ} (hp : IsPrimorial p) (hq : IsPrimorial q) (h : p ≤ q) :
    p ∣ q := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rcases le_total i j with hij | hji
  · exact primorial_dvd_primorial hij
  · rw [le_antisymm h (primorial_mono hji)]

theorem target_mono {L K : List ℕ} (h : L ⊆ K) : (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) ≤ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ K}) :=
  target_le (target_spec K).1 (fun hL => (target_spec K).2 (h hL))

theorem target_dvd_of_subset {L K : List ℕ} (h : L ⊆ K) : (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ K}) :=
  primorial_dvd_of_le (target_spec L).1 (target_spec K).1 (target_mono h)

theorem rad_prime_dvd {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (hpx : p ∣ x) : p ∣ rad x :=
  Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx⟩)

theorem rad_dvd_rad_mul {k x : ℕ} (hk : 0 < k) (hx : 0 < x) : rad k ∣ rad (k * x) := by
  unfold rad
  apply Finset.prod_dvd_prod_of_subset
  exact Nat.primeFactors_mono (dvd_mul_right k x) (Nat.mul_ne_zero hk.ne' hx.ne')

theorem rad_primorial_mul {t x : ℕ} (ht : IsPrimorial t) (hx : 0 < x) (hdiv : rad x ∣ t) :
    rad (t * x) = t := by
  obtain ⟨m, rfl⟩ := ht
  have hm := primorial_ne_zero m
  have hsub : x.primeFactors ⊆ (primorial m).primeFactors := (Nat.prod_primeFactors_dvd_iff hm).mp hdiv
  unfold rad
  rw [Nat.primeFactors_mul hm hx.ne', Finset.union_eq_left.mpr hsub]
  exact Nat.prod_primeFactors_of_squarefree (squarefree_primorial m)

private theorem last_mem {L : List ℕ} (h : (1 ∈ L ∧ L.Nodup ∧ ∀ x ∈ L, 0 < x ∧ rad x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}))) : L.getLastD 1 ∈ L := by
  have hne := List.ne_nil_of_mem h.1
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_mem hne

private theorem target_eligible {L : List ℕ} (h : (1 ∈ L ∧ L.Nodup ∧ ∀ x ∈ L, 0 < x ∧ rad x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}))) : (0 < ((sInf {q : ℕ | IsPrimorial q ∧ q ∉ L})) ∧ ((sInf {q : ℕ | IsPrimorial q ∧ q ∉ L})) ∉ L ∧ rad (((sInf {q : ℕ | IsPrimorial q ∧ q ∉ L})) * L.getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L})) := by
  obtain ⟨hpos, hdiv⟩ := h.2.2 _ (last_mem h)
  exact ⟨target_pos L, (target_spec L).2, rad_primorial_mul (target_spec L).1 hpos hdiv⟩

private theorem next_eligible {L : List ℕ} (h : (1 ∈ L ∧ L.Nodup ∧ ∀ x ∈ L, 0 < x ∧ rad x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}))) : (0 < (next L) ∧ (next L) ∉ L ∧ rad ((next L) * L.getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L})) :=
  Nat.sInf_mem (s := {k | (0 < k ∧ k ∉ L ∧ rad (k * L.getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}))}) ⟨(sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}), target_eligible h⟩

private theorem good_append {L : List ℕ} (h : (1 ∈ L ∧ L.Nodup ∧ ∀ x ∈ L, 0 < x ∧ rad x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}))) : (1 ∈ (L ++ [next L]) ∧ (L ++ [next L]).Nodup ∧ ∀ x ∈ (L ++ [next L]), 0 < x ∧ rad x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (L ++ [next L])})) := by
  have hs := next_eligible h
  obtain ⟨hn, hfresh, hr⟩ := hs
  have hsubset : L ⊆ L ++ [next L] := fun _ hx => List.mem_append_left _ hx
  have hdiv := target_dvd_of_subset hsubset
  refine ⟨hsubset h.1, List.nodup_append.mpr ⟨h.2.1, by simp, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun hab => hfresh (hab ▸ ha)
  · intro x hx
    rcases List.mem_append.mp hx with hold | hnew
    · obtain ⟨hp, hd⟩ := h.2.2 _ hold
      exact ⟨hp, hd.trans hdiv⟩
    · obtain rfl := List.mem_singleton.mp hnew
      have hd := rad_dvd_rad_mul hn (h.2.2 _ (last_mem h)).1
      rw [hr] at hd
      exact ⟨hn, hd.trans hdiv⟩

private theorem history_good (n : ℕ) : (1 ∈ (terms n) ∧ (terms n).Nodup ∧ ∀ x ∈ (terms n), 0 < x ∧ rad x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (terms n)})) := by
  induction n with
  | zero =>
    refine ⟨by simp [terms], by simp [terms], ?_⟩
    intro x hx
    have hx1 : x = 1 := List.mem_singleton.mp hx
    simp [hx1, rad]
  | succ n ih => exact good_append ih

theorem step_spec (n : ℕ) : (0 < (next (terms n)) ∧ (next (terms n)) ∉ (terms n) ∧ rad ((next (terms n)) * (terms n).getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (terms n)})) := next_eligible (history_good n)

theorem step_le (n : ℕ) {k : ℕ} (h : (0 < k ∧ k ∉ (terms n) ∧ rad (k * (terms n).getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (terms n)}))) : next (terms n) ≤ k :=
  Nat.sInf_le (s := {k | (0 < k ∧ k ∉ (terms n) ∧ rad (k * (terms n).getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (terms n)}))}) h

theorem next_le_target (n : ℕ) : next (terms n) ≤ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (terms n)}) :=
  step_le n (target_eligible (history_good n))

theorem one_mem_terms (n : ℕ) : 1 ∈ terms n := (history_good n).1

theorem terms_nodup (n : ℕ) : (terms n).Nodup := (history_good n).2.1

theorem term_pos {n x : ℕ} (hx : x ∈ terms n) : 0 < x := ((history_good n).2.2 _ hx).1

theorem term_rad_dvd {n x : ℕ} (hx : x ∈ terms n) : rad x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (terms n)}) :=
  ((history_good n).2.2 _ hx).2

theorem term_prime_dvd {n x p : ℕ} (hx : x ∈ terms n) (hp : p.Prime) (hpx : p ∣ x) :
    p ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ (terms n)}) := (rad_prime_dvd (term_pos hx).ne' hp hpx).trans (term_rad_dvd hx)

theorem last_mem_terms (n : ℕ) : (terms n).getLastD 1 ∈ terms n := last_mem (history_good n)

theorem history_length (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem at_index (i j : ℕ) (hij : i ≤ j) : (terms j).getD (i - 1) 0 = a i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with he | hl
    · subst i
      rfl
    · rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [history_length]; omega),
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

theorem history_pairwise_to_a {r : ℕ → ℕ → Prop} (h : ∀ n, (terms n).Pairwise r)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : r (a i) (a j) := by
  have hi' : i - 1 < (terms j).length := by rw [history_length]; omega
  have hj' : j - 1 < (terms j).length := by rw [history_length]; omega
  have hh := List.pairwise_iff_getElem.mp (h j) (i - 1) (j - 1) hi' hj' (by omega)
  have ei := at_index i j hij.le
  have ej := at_index j j le_rfl
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj', Option.getD_some] at ei ej
  rwa [ei, ej] at hh

end PrimorialGreedy

namespace PrimorialGreedy

open OMA.S_oeis_a370740

theorem at_index_of_le_succ {i n : ℕ} (h : i ≤ n + 1) : (terms n).getD (i - 1) 0 = a i := by
  by_cases hi : i ≤ n
  · exact at_index i n hi
  · have he : i = n + 1 := by omega
    subst i
    show (terms n).getD n 0 = (terms n ++ [next (terms n)]).getD n 0
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [history_length]; omega)]

theorem a_mem_prefix {i n : ℕ} (hi : 1 ≤ i) (h : i ≤ n + 1) : a i ∈ terms n := by
  have hlt : i - 1 < (terms n).length := by rw [history_length]; omega
  have he := at_index_of_le_succ h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at he
  rw [← he]
  exact List.getElem_mem hlt

theorem exists_index_of_mem {n x : ℕ} (hx : x ∈ terms n) :
    ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = x := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hx
  have hk' : k + 1 ≤ n + 1 := by rw [history_length] at hk; omega
  have hat := at_index_of_le_succ hk'
  have hh : (terms n).getD k 0 = a (k + 1) := hat
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hh
  exact ⟨k + 1, by omega, hk', hh.symm.trans he⟩

theorem a_injOn_positive : Set.InjOn a {i : ℕ | 1 ≤ i} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | h | hji
  · exact (history_pairwise_to_a (r := fun x y => x ≠ y) terms_nodup hi hij he).elim
  · exact h
  · exact (history_pairwise_to_a (r := fun x y => x ≠ y) terms_nodup hj hji he.symm).elim

theorem a_add_two (n : ℕ) : a (n + 2) = next (terms n) := by
  calc
    a (n + 2) = (terms n ++ [next (terms n)]).getD (terms n).length 0 := by
      rw [history_length]
      exact (at_index_of_le_succ (i := n + 2) (n := n + 1) le_rfl).symm
    _ = next (terms n) := by simp [List.getD_eq_getElem?_getD]

theorem a_mapsTo_positive : Set.MapsTo a {i : ℕ | 1 ≤ i} {x : ℕ | 1 ≤ x} := by
  intro i hi
  exact term_pos (a_mem_prefix (n := i) hi (by omega))

theorem exists_next_of_a_gt_one {i : ℕ} (hi : 1 ≤ i) (h : 1 < a i) :
    ∃ n, next (terms n) = a i := by
  have hi2 : 2 ≤ i := by
    by_contra! hsmall
    have he : i = 1 := by omega
    rw [he] at h
    exact (Nat.lt_irrefl 1) h
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  exact ⟨n, (a_add_two n).symm⟩

end PrimorialGreedy

namespace PrimorialCoverage

open OMA.S_oeis_a370740 PrimorialGreedy

/-- When a selected power of p exceeds the primorial up to x, every positive
multiple x of p must already occur: otherwise x is a smaller eligible term. -/
theorem mem_before_larger_power {n x p e : ℕ} (hx : 0 < x) (hp : p.Prime) (hpx : p ∣ x)
    (he : 1 ≤ e) (hlarge : primorial x < p^e) (hnext : next (terms n) = p^e) :
    x ∈ terms n := by
  let L := terms n
  have hs := step_spec n
  have hprev : 0 < L.getLastD 1 := term_pos (last_mem_terms n)
  have hpow : 0 < p ^ e := pow_pos hp.pos _
  have hrad : rad (p^e * L.getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) := hnext ▸ hs.2.2
  have hle : primorial x ≤ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) := hlarge.le.trans (hnext ▸ next_le_target n)
  have hdiv : primorial x ∣ (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) := primorial_dvd_of_le ⟨x, rfl⟩ (target_spec L).1 hle
  have htarget : (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) ∣ p^e * L.getLastD 1 := hrad ▸ Nat.prod_primeFactors_dvd _
  have hsub : x.primeFactors ⊆ (p^e * L.getLastD 1).primeFactors := by
    intro q hq
    obtain ⟨hprime, hqx, _⟩ := Nat.mem_primeFactors.mp hq
    have hqprime : q ∣ primorial x := hprime.dvd_primorial_iff.mpr (Nat.le_of_dvd hx hqx)
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, hqprime.trans (hdiv.trans htarget), Nat.mul_ne_zero hpow.ne' hprev.ne'⟩
  have hpowsub : (p^e).primeFactors ⊆ x.primeFactors := by
    rw [Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp, Finset.singleton_subset_iff]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpx, hx.ne'⟩
  have heq : (x * L.getLastD 1).primeFactors = (p^e * L.getLastD 1).primeFactors := by
    rw [Nat.primeFactors_mul hpow.ne' hprev.ne'] at hsub
    rw [Nat.primeFactors_mul hx.ne' hprev.ne', Nat.primeFactors_mul hpow.ne' hprev.ne']
    exact le_antisymm (Finset.union_subset hsub Finset.subset_union_right)
      (Finset.union_subset (hpowsub.trans Finset.subset_union_left) Finset.subset_union_right)
  by_contra hmissing
  have hequal : rad (x * L.getLastD 1) = (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) := by
    rw [← hrad]
    unfold rad
    rw [heq]
  have hstep := step_le n (k := x) ⟨hx, hmissing, hequal⟩
  have hxle : x ≤ primorial x := le_primorial_self
  omega

/-- The remaining surjectivity assertion is equivalent to unbounded occurrence
of the powers of each individual prime. -/
theorem bijective_iff_unbounded_prime_powers :
    OMA.R_oeis_a370740_R1.H1 ↔
    (∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ i e : ℕ, 1 ≤ i ∧ 1 ≤ e ∧ B < p ^ e ∧ a i = p ^ e) := by
  constructor
  · intro hbij p hp B
    have hg : B < p^(B+1) := by
      have hz : B+1 < p^(B+1) := Nat.lt_pow_self hp.one_lt
      omega
    obtain ⟨i, hi, hai⟩ := hbij.surjOn (show p^(B+1) ∈ {k : ℕ | 1 ≤ k} from
      pow_pos hp.pos _)
    exact ⟨i, B+1, hi, by omega, hg, hai⟩
  · intro hunbound
    refine ⟨a_mapsTo_positive, a_injOn_positive, ?_⟩
    intro x hx
    change 1 ≤ x at hx
    by_cases hone : x = 1
    · exact ⟨1, by decide, hone.symm⟩
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hone
    obtain ⟨i, e, hi, he, hlarge, hai⟩ := hunbound p hp (primorial x)
    have ha : 1 < a i := by
      rw [hai]
      exact lt_of_le_of_lt (primorial_pos x) hlarge
    obtain ⟨n, hn⟩ := exists_next_of_a_gt_one hi ha
    have hmem := mem_before_larger_power hx hp hpx he hlarge (hn.trans hai)
    obtain ⟨j, hj, _, hje⟩ := exists_index_of_mem hmem
    exact ⟨j, hj, hje⟩

end PrimorialCoverage

namespace OMA.R_oeis_a370740_R1_H1_R1

open OMA.S_oeis_a370740

/-- Powers of two occurring in A370740 are unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ i e : ℕ, 1 ≤ i ∧ 1 ≤ e ∧ B < 2 ^ e ∧ a i = 2 ^ e

/-- For each odd prime p, the powers of p occurring in A370740 are unbounded. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ B : ℕ,
    ∃ i e : ℕ, 1 ≤ i ∧ 1 ≤ e ∧ B < p ^ e ∧ a i = p ^ e

theorem main : H1 → H2 → OMA.R_oeis_a370740_R1.H1 := by
  intro htwo hodd
  apply PrimorialCoverage.bijective_iff_unbounded_prime_powers.mpr
  intro p hp
  rcases hp.two_le.eq_or_lt with he | hlt
  · subst p
    exact htwo
  · exact hodd p hp hlt

end OMA.R_oeis_a370740_R1_H1_R1
