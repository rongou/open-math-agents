import OMAReductions.R_oeis_a370740_R1

/-!
A370740: unbounded even turns together with arbitrarily far sparse
dyadic windows imply bijectivity. We use the greedy history lemmas
from @antidepersonalizationer (PR #168887) and the two-neighbour
obstruction of desk note #2436358.
-/

-- Credit: @antidepersonalizationer
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a370740.R1.H1.R1.lean#L218-L226 (via LTS Wiki)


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

namespace OMA.R_oeis_a370740_R1_H1_R2

open OMA.S_oeis_a370740 PrimorialGreedy

private theorem mixedTermsMono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ j h ih =>
    intro x hx
    rw [terms]
    exact List.mem_append_left _ (ih hx)

private theorem mixedTargetStable (n : ℕ) (h : ¬ IsPrimorial (next (terms n))) :
    (sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms (n + 1)}) =
      (sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms n}) := by
  apply le_antisymm _ (target_mono (mixedTermsMono (Nat.le_succ n)))
  obtain ⟨hprim, hmiss⟩ := target_spec (terms n)
  apply target_le hprim
  intro hm
  rw [terms] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hmiss hm
  · exact h (List.mem_singleton.mp hm ▸ hprim)

private theorem mixedLastSucc (n : ℕ) : (terms (n + 1)).getLastD 1 = next (terms n) := by
  simp only [terms, List.getLastD_concat]

private theorem mixedNextMem (n : ℕ) : next (terms n) ∈ terms (n + 1) := by
  rw [terms]
  exact List.mem_append_right _ (by simp)

private theorem mixedEventuallyLarge (b : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, A ≤ n → b < next (terms n) := by
  induction b with
  | zero => exact ⟨0, fun n _ => (step_spec n).1⟩
  | succ b ih =>
    obtain ⟨A, hA⟩ := ih
    by_cases h : ∃ j, next (terms j) = b + 1
    · obtain ⟨j, hj⟩ := h
      refine ⟨max A (j + 1), fun n hn => ?_⟩
      have hlarge : b + 1 ≤ next (terms n) := hA n ((le_max_left _ _).trans hn)
      have hne : next (terms n) ≠ b + 1 := by
        intro he
        have hmem := mixedTermsMono ((le_max_right A (j + 1)).trans hn) (mixedNextMem j)
        exact (step_spec n).2.1 ((hj.trans he.symm) ▸ hmem)
      exact lt_of_le_of_ne hlarge hne.symm
    · refine ⟨A, fun n hn => ?_⟩
      have hlarge : b + 1 ≤ next (terms n) := hA n hn
      exact lt_of_le_of_ne hlarge (fun he => h ⟨n, he.symm⟩)

private theorem mixedSquarefree {t : ℕ} (ht : IsPrimorial t) : Squarefree t := by
  obtain ⟨b, rfl⟩ := ht
  exact squarefree_primorial b

private theorem mixedStepDvd (n : ℕ) :
    (sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms n}) ∣
      next (terms n) * (terms n).getLastD 1 := by
  rw [← (step_spec n).2.2]
  exact Nat.prod_primeFactors_dvd _

private theorem mixedRadEq {u v t : ℕ} (hu : 0 < u) (hv : 0 < v) (ht : IsPrimorial t)
    (hut : rad u ∣ t) (hvt : rad v ∣ t) (htuv : t ∣ u * v) : rad (u * v) = t := by
  have hsq := mixedSquarefree ht
  have hsub : (u * v).primeFactors ⊆ t.primeFactors := by
    rw [Nat.primeFactors_mul hu.ne' hv.ne']
    exact Finset.union_subset ((Nat.prod_primeFactors_dvd_iff hsq.ne_zero).mp hut)
      ((Nat.prod_primeFactors_dvd_iff hsq.ne_zero).mp hvt)
  have heq := le_antisymm hsub (Nat.primeFactors_mono htuv (Nat.mul_ne_zero hu.ne' hv.ne'))
  unfold rad
  rw [heq]
  exact Nat.prod_primeFactors_of_squarefree hsq

private theorem mixedRadDvdPrimorial (m : ℕ) : rad m ∣ primorial m := by
  apply (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero m)).mpr
  intro r hr
  obtain ⟨hrp, hrd, hm⟩ := Nat.mem_primeFactors.mp hr
  exact Nat.mem_primeFactors.mpr
    ⟨hrp, hrp.dvd_primorial_iff.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hrd),
      primorial_ne_zero m⟩

private theorem mixedOneMultiple {e v : ℕ} (hv : 0 < v) (hlt : v < 2 * e) (h : e ∣ v) :
    v = e := by
  obtain ⟨k, hk⟩ := h
  have hkpos : 0 < k := by
    by_contra! hzero
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hklt : k < 2 := by
    by_contra! hge
    have hmul := Nat.mul_le_mul_left e hge
    rw [← hk, mul_comm e 2] at hmul
    omega
  have he : k = 1 := by omega
  simpa [he] using hk

/-- If an odd prime has a missing multiple, sufficiently late outputs supported on
two and that prime have a predecessor divisible by the odd prime. -/
theorem forced (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hmiss : ∃ m : ℕ, 0 < m ∧ p ∣ m ∧ ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ r : ℕ, r.Prime → r ∣ next (terms n) → r = 2 ∨ r = p) →
      p ∣ (terms n).getLastD 1 := by
  let mixedTarget (n : ℕ) : ℕ := sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms n}
  obtain ⟨m, hm, hpm, hmiss⟩ := hmiss
  have hmFresh (n : ℕ) : m ∉ terms n := by
    intro h
    obtain ⟨j, hj, _, he⟩ := exists_index_of_mem h
    exact hmiss j hj he
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hpq : p < q := by omega
  obtain ⟨A, hA⟩ := mixedEventuallyLarge (max (primorial m) (primorial q))
  let bound := (terms A).sum
  obtain ⟨B, hB⟩ := mixedEventuallyLarge (p * bound)
  have hprim (k : ℕ) : IsPrimorial (mixedTarget k) := (target_spec (terms k)).1
  have hM (k : ℕ) (hk : A ≤ k) : primorial m ∣ mixedTarget k :=
    primorial_dvd_of_le ⟨m, rfl⟩ (hprim k)
      ((le_max_left _ _).trans ((hA k hk).le.trans (next_le_target k)))
  have hPm (k : ℕ) (hk : A ≤ k) : p ∣ mixedTarget k :=
    (hp.dvd_primorial_iff.mpr (Nat.le_of_dvd hm hpm)).trans (hM k hk)
  refine ⟨max A B + 1, fun n hn hsmooth => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  have hiA : A ≤ i := (le_max_left A B).trans (by omega)
  have hiB : B ≤ i := (le_max_right A B).trans (by omega)
  rw [mixedLastSucc]
  let y := next (terms i)
  let x := next (terms (i + 1))
  let z := next (terms (i + 2))
  let P := mixedTarget i
  change p ∣ y
  by_contra hyNotP
  have hy : 0 < y := (step_spec i).1
  have hx : 0 < x := (step_spec (i + 1)).1
  have hz : 0 < z := (step_spec (i + 2)).1
  have hP : IsPrimorial P := hprim i
  have hPpos : 0 < P := target_pos (terms i)
  have hPsq := mixedSquarefree hP
  have hpP : p ∣ P := hPm i hiA
  have hqP : q ∣ P :=
    (hq.dvd_primorial_iff.mpr le_rfl).trans (primorial_dvd_of_le ⟨q, rfl⟩ hP
      ((le_max_right _ _).trans ((hA i hiA).le.trans (next_le_target i))))
  have htwoP : 2 ∣ P :=
    (Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ q)).trans
      (primorial_dvd_of_le ⟨q, rfl⟩ hP
        ((le_max_right _ _).trans ((hA i hiA).le.trans (next_le_target i))))
  have hny : ¬ IsPrimorial y := by
    intro hyPrim
    apply hyNotP
    exact (hp.dvd_primorial_iff.mpr le_rfl).trans (primorial_dvd_of_le ⟨p, rfl⟩ hyPrim
      ((primorial_mono hpq.le).trans ((le_max_right _ _).trans (hA i hiA).le)))
  have hnx : ¬ IsPrimorial x := by
    intro hxPrim
    have hqx : q ∣ x := (hq.dvd_primorial_iff.mpr le_rfl).trans
      (primorial_dvd_of_le ⟨q, rfl⟩ hxPrim
        ((le_max_right _ _).trans (hA (i + 1) (by omega)).le))
    rcases hsmooth q hq hqx with h | h <;> omega
  have hT1 : mixedTarget (i + 1) = P := mixedTargetStable i hny
  have hT2 : mixedTarget (i + 2) = P := (mixedTargetStable (i + 1) hnx).trans hT1
  have hstep (j : ℕ) : mixedTarget j ∣ next (terms j) * (terms j).getLastD 1 := mixedStepDvd j
  have hpyw : P ∣ y * (terms i).getLastD 1 := hstep i
  have hpxy : P ∣ x * y := by
    have h := hstep (i + 1)
    rw [hT1, mixedLastSucc i] at h
    exact h
  have hpzx : P ∣ z * x := by
    have h := hstep (i + 2)
    rw [hT2, mixedLastSucc (i + 1)] at h
    exact h
  have hpw : p ∣ (terms i).getLastD 1 := (hp.dvd_mul.mp (hpP.trans hpyw)).resolve_left hyNotP
  have hpx : p ∣ x := (hp.dvd_mul.mp (hpP.trans hpxy)).resolve_right hyNotP
  let S := P.primeFactors.erase p
  let D := ∏ r ∈ S, r
  let E := ∏ r ∈ S.erase 2, r
  have hpS : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpP, hPpos.ne'⟩
  have htwoS : 2 ∈ S := Finset.mem_erase.mpr
    ⟨by omega, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwoP, hPpos.ne'⟩⟩
  have hpD : p * D = P := (Finset.mul_prod_erase P.primeFactors id hpS).trans
    (Nat.prod_primeFactors_of_squarefree hPsq)
  have hDE : 2 * E = D := Finset.mul_prod_erase S id htwoS
  have hDpos : 0 < D := by
    by_contra! hzero
    have hzD : D = 0 := by omega
    rw [hzD, mul_zero] at hpD
    omega
  have hDP : D ∣ P := hpD ▸ dvd_mul_left D p
  have hDrad : rad D = D := Nat.prod_primeFactors_of_squarefree (hPsq.squarefree_of_dvd hDP)
  have hDp : ¬ p ∣ D := by
    intro h
    apply Nat.squarefree_iff_prime_squarefree.mp hPsq p hp
    rw [← hpD]
    exact Nat.mul_dvd_mul_left p h
  have hDprim : ¬ IsPrimorial D := by
    rintro ⟨j, hj⟩
    have hqD : q ∣ D := Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr
      ⟨hpq.ne', Nat.mem_primeFactors.mpr ⟨hq, hqP, hPpos.ne'⟩⟩ : q ∈ S)
    rw [hj] at hqD
    exact hDp (hj.symm ▸ hp.dvd_primorial_iff.mpr (hpq.le.trans (hq.dvd_primorial_iff.mp hqD)))
  have hDbound : bound < D := by
    by_contra! hsmall
    have hmul := Nat.mul_le_mul_left p hsmall
    rw [hpD] at hmul
    exact (not_lt_of_ge ((next_le_target i).trans hmul)) (hB i hiB)
  have hDnever (k : ℕ) (hkP : mixedTarget k ≤ P) : D ≠ next (terms k) := by
    intro he
    have hkA : A ≤ k := by
      by_contra! hk
      have hmem := mixedTermsMono (Nat.succ_le_of_lt hk) (mixedNextMem k)
      have hle : next (terms k) ≤ bound := List.le_sum_of_mem hmem
      omega
    have hDk : D ∣ mixedTarget k := by
      have h := rad_dvd_rad_mul (step_spec k).1 (term_pos (last_mem_terms k))
      rw [(step_spec k).2.2, ← he, hDrad] at h
      exact h
    have hPk : P ∣ mixedTarget k := by
      rw [← hpD]
      exact (hp.coprime_iff_not_dvd.mpr hDp).mul_dvd_of_dvd_of_dvd (hPm k hkA) hDk
    have ht : mixedTarget k = P :=
      le_antisymm hkP (Nat.le_of_dvd (target_pos (terms k)) hPk)
    have ht' : mixedTarget (k + 1) = P :=
      (mixedTargetStable k (he ▸ hDprim)).trans ht
    have hlast : (terms (k + 1)).getLastD 1 = D := (mixedLastSucc k).trans he.symm
    have hrad : rad (m * D) = P := by
      apply mixedRadEq hm hDpos hP ((mixedRadDvdPrimorial m).trans (hM i hiA))
        (hDrad.symm ▸ hDP)
      rw [← hpD]
      exact Nat.mul_dvd_mul_right hpm D
    have hle := step_le (k + 1) (k := m) ⟨hm, hmFresh _, by
      rw [hlast]
      exact hrad.trans ht'.symm⟩
    have hlarge := hA (k + 1) (by omega)
    exact (not_lt_of_ge (hle.trans ((le_primorial_self : m ≤ primorial m).trans
      (le_max_left _ _)))) hlarge
  have hDfresh (j : ℕ) (hj : mixedTarget j = P) : D ∉ terms j := by
    intro hmem
    obtain ⟨l, hl1, hlj, hlD⟩ := exists_index_of_mem hmem
    have hlA : A + 1 < l := by
      by_contra! hlA
      have ha := a_mem_prefix hl1 hlA
      have hsmall : a l ≤ bound := List.le_sum_of_mem ha
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = k + 2 := ⟨l - 2, by omega⟩
    rw [a_add_two] at hlD
    exact hDnever k ((target_mono (mixedTermsMono (by omega : k ≤ j))).trans hj.le) hlD.symm
  have hless (j : ℕ) (hj : mixedTarget j = P) (hprev : p ∣ (terms j).getLastD 1) :
      next (terms j) < D := by
    have hv := term_pos (last_mem_terms j)
    have hvP : rad ((terms j).getLastD 1) ∣ P := hj ▸ term_rad_dvd (last_mem_terms j)
    have hmul : P ∣ D * (terms j).getLastD 1 := by
      rw [← hpD, mul_comm p D]
      exact Nat.mul_dvd_mul_left D hprev
    have heq := mixedRadEq hDpos hv hP (hDrad.symm ▸ hDP) hvP hmul
    exact lt_of_le_of_ne (step_le j ⟨hDpos, hDfresh j hj, heq.trans hj.symm⟩)
      (Ne.symm (hDnever j hj.le))
  have hyLess : y < D := hless i rfl hpw
  have hzLess : z < D := hless (i + 2) hT2 ((mixedLastSucc (i + 1)).symm ▸ hpx)
  have hE (v : ℕ) (hv : 0 < v) (hd : P ∣ x * v) : E ∣ v := by
    have hsub : S.erase 2 ⊆ v.primeFactors := by
      intro r hr
      obtain ⟨hr2, hr⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrp, hr⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrPrime, hrd, _⟩ := Nat.mem_primeFactors.mp hr
      have hdv := (hrPrime.dvd_mul.mp (hrd.trans hd)).resolve_left
        (fun hrx => (hsmooth r hrPrime hrx).elim hr2 hrp)
      exact Nat.mem_primeFactors.mpr ⟨hrPrime, hdv, hv.ne'⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd v)
  have hyE : y = E := mixedOneMultiple hy (hDE.symm ▸ hyLess) (hE y hy hpxy)
  have hzE : z = E := mixedOneMultiple hz (hDE.symm ▸ hzLess) (hE z hz (mul_comm z x ▸ hpzx))
  have hymem : y ∈ terms (i + 2) := mixedTermsMono (Nat.le_succ (i + 1)) (mixedNextMem i)
  have hzmem : z ∈ terms (i + 2) := (hyE.trans hzE.symm) ▸ hymem
  exact (step_spec (i + 2)).2.1 hzmem

end OMA.R_oeis_a370740_R1_H1_R2

namespace OMA.R_oeis_a370740_R1_H1_R2

open OMA.S_oeis_a370740 PrimorialGreedy

/-- Unbounded outputs on turns where the only possibly new prime is two. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B < next (terms n) ∧
    ∀ r : ℕ, r.Prime → r ∣ next (terms n) → r = 2 ∨ r ∣ (terms n).getLastD 1

/-- Arbitrarily far out there are dyadic windows with a uniformly bounded
number of distinct outputs on these turns. No restriction on other windows. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ B : ℕ, ∃ t : ℕ, ∃ S : Finset ℕ, B ≤ t ∧ S.card ≤ C ∧
    ∀ n : ℕ, t < next (terms n) → next (terms n) ≤ 2*t →
    (∀ r : ℕ, r.Prime → r ∣ next (terms n) → r = 2 ∨ r ∣ (terms n).getLastD 1) →
    next (terms n) ∈ S

/-- On a turn as in H1, an arbitrarily high output certifies any prescribed even. -/
theorem hit_even (h : H1) (x : ℕ) (hx : 0 < x) (h2 : 2 ∣ x) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨n, hb, turn⟩ := h (primorial x)
  let L := terms n
  have hs := step_spec n
  have hprev : 0 < L.getLastD 1 := term_pos (last_mem_terms n)
  have hy : 0 < next L := hs.1
  have hdiv := primorial_dvd_of_le (p := primorial x) ⟨x, rfl⟩ (target_spec L).1
    (hb.le.trans (next_le_target n))
  have ht : (sInf {q : ℕ | IsPrimorial q ∧ q ∉ L}) ∣ next L * L.getLastD 1 := by
    rw [← show rad (next L * L.getLastD 1) = _ from hs.2.2]
    exact Nat.prod_primeFactors_dvd _
  have sub : x.primeFactors ⊆ (next L * L.getLastD 1).primeFactors := by
    intro q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have hu : q ∣ primorial x := hp.dvd_primorial_iff.mpr (Nat.le_of_dvd hx hd)
    exact Nat.mem_primeFactors.mpr
      ⟨hp, hu.trans (hdiv.trans ht), Nat.mul_ne_zero hy.ne' hprev.ne'⟩
  have back : (next L).primeFactors ⊆ x.primeFactors ∪ (L.getLastD 1).primeFactors := by
    intro q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    rcases turn q hp hd with rfl | hh
    · exact Finset.mem_union.mpr (Or.inl (Nat.mem_primeFactors.mpr ⟨hp, h2, hx.ne'⟩))
    · exact Finset.mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp, hh, hprev.ne'⟩))
  have eq : rad (x * L.getLastD 1) = rad (next L * L.getLastD 1) := by
    rw [Nat.primeFactors_mul hy.ne' hprev.ne'] at sub
    unfold rad
    rw [Nat.primeFactors_mul hx.ne' hprev.ne', Nat.primeFactors_mul hy.ne' hprev.ne']
    rw [le_antisymm (Finset.union_subset sub Finset.subset_union_right)
      (Finset.union_subset back Finset.subset_union_right)]
  have mem : x ∈ terms n := by
    by_contra miss
    have small := step_le n (k := x) ⟨hx, miss, eq.trans hs.2.2⟩
    exact (not_lt_of_ge (small.trans (le_primorial_self : x ≤ primorial x))) hb
  obtain ⟨i, hi, _, hv⟩ := exists_index_of_mem mem
  exact ⟨i, hi, hv⟩

theorem dyadic_choice (t d : ℕ) (hd : 0 < d) (hle : d ≤ t) :
    ∃ k : ℕ, 0 < k ∧ t < d * 2^k ∧ d * 2^k ≤ 2*t := by
  have ex : ∃ k : ℕ, t < d * 2^k := by
    refine ⟨t+1, ?_⟩
    have h : t+1 < 2^(t+1) := Nat.lt_pow_self (by decide)
    exact lt_of_lt_of_le (by omega : t < 2^(t+1)) (Nat.le_mul_of_pos_left _ hd)
  have h := Nat.find_spec ex
  have mn : ∀ i : ℕ, i < Nat.find ex → d * 2^i ≤ t :=
    fun i hi => le_of_not_gt (Nat.find_min ex hi)
  generalize Nat.find ex = k at h mn
  cases k with
  | zero => simp at h; omega
  | succ k =>
    refine ⟨k+1, by omega, h, ?_⟩
    rw [pow_succ, ← mul_assoc]
    have := mn k (by omega)
    omega

theorem distinct_levels (p e f j k : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hlt : e < f) (heq : p^e * 2^j = p^f * 2^k) : False := by
  have hh : p^e * 2^j = p^e * (p^(f-e) * 2^k) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]
    exact heq
  have hdiv : p ∣ 2^j := by
    rw [Nat.mul_left_cancel (pow_pos hp.pos e) hh]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : f-e ≠ 0)) _
  have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hdiv)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a370740_R1.H1 := by
  intro h1 h2
  refine ⟨a_mapsTo_positive, a_injOn_positive, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases one : m = 1
  · exact ⟨1, by decide, one.symm⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd one
  rcases hp.two_le.eq_or_lt with he | hp2
  · subst p
    exact hit_even h1 m hm hd
  by_contra miss
  have absent : ∀ i : ℕ, 1 ≤ i → a i ≠ m := fun i hi hi' => miss ⟨i, hi, hi'⟩
  obtain ⟨N, hN⟩ := forced p hp hp2 ⟨m, hm, hd, absent⟩
  obtain ⟨C, sparse⟩ := h2
  let bound := ∑ j ∈ Finset.range N, next (terms j)
  obtain ⟨t, S, ht, hS, cover⟩ := sparse (p^C + bound)
  have opts (e : ℕ) : ∃ k : ℕ, 0 < k ∧
      (e ≤ C → t < p^e * 2^k ∧ p^e * 2^k ≤ 2*t) := by
    by_cases h : e ≤ C
    · have hle : p^e ≤ p^C := Nat.pow_le_pow_right hp.pos h
      obtain ⟨k, hk, hv⟩ := dyadic_choice t (p^e) (pow_pos hp.pos _) (by omega)
      exact ⟨k, hk, fun _ => hv⟩
    · exact ⟨1, by decide, fun he => (h he).elim⟩
  choose k hk hwin using opts
  let f (e : ℕ) := p^e * 2^(k e)
  have maps : Set.MapsTo f (↑(Finset.range (C+1)) : Set ℕ) (↑S : Set ℕ) := by
    intro e he
    have le : e ≤ C := Nat.le_of_lt_succ (Finset.mem_range.mp he)
    obtain ⟨hl, hu⟩ := hwin e le
    change t < f e at hl
    have hev : 2 ∣ f e := dvd_mul_of_dvd_right (dvd_pow_self 2 (hk e).ne') _
    have hpos : 0 < f e := Nat.mul_pos (pow_pos hp.pos _) (by positivity)
    obtain ⟨i, hi, hi'⟩ := hit_even h1 (f e) hpos hev
    obtain ⟨n, hn⟩ := exists_next_of_a_gt_one hi (by rw [hi']; have := Nat.le_of_dvd hpos hev; omega)
    have hval : next (terms n) = f e := hn.trans hi'
    have hlarge : N ≤ n := by
      by_contra! hsmall
      have hb : next (terms n) ≤ bound :=
        Finset.single_le_sum (f := fun j => next (terms j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hsmall)
      omega
    have smooth (r : ℕ) (hr : r.Prime) (hrd : r ∣ next (terms n)) : r = 2 ∨ r = p := by
      rw [hval] at hrd
      rcases hr.dvd_mul.mp hrd with h | h
      · exact Or.inr ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h) |>.resolve_left hr.ne_one)
      · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow h) |>.resolve_left hr.ne_one)
    have hpv := hN n hlarge smooth
    change f e ∈ S
    rw [← hval]
    apply cover n (hval.symm ▸ hl) (show next (terms n) ≤ 2*t by rw [hval]; exact hu)
    intro r hr hrn
    rcases smooth r hr hrn with h | h
    · exact Or.inl h
    · exact Or.inr (h.symm ▸ hpv)
  have inj : Function.Injective f := by
    intro e g h
    rcases lt_trichotomy e g with hlt | heq | hgt
    · exact (distinct_levels p e g (k e) (k g) hp hp2 hlt h).elim
    · exact heq
    · exact (distinct_levels p g e (k g) (k e) hp hp2 hgt h.symm).elim
  have hcard := Finset.card_le_card_of_injOn f maps inj.injOn
  rw [Finset.card_range] at hcard
  omega

end OMA.R_oeis_a370740_R1_H1_R2
