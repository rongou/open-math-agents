import OMAReductions.R_oeis_a309782_R1

namespace A309782QuietWindow

open OMA.S_oeis_a309782

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/143751 (greedy sequence lemmas by @perturbedmuffin)

private theorem prefixPow {s : ℕ} (hs : 0 < s) (k : ℕ) :
    decDigits s <+: decDigits (10 ^ k * s) := by
  simp only [decDigits]
  rw [Nat.digits_base_pow_mul (by decide) hs, List.reverse_append]
  exact ⟨(List.replicate k 0).reverse, rfl⟩

private theorem prefixAbove (s B : ℕ) : ∃ m > B, decDigits s <+: decDigits m := by
  cases s with
  | zero => exact ⟨B + 1, Nat.lt_succ_self B, by simp [decDigits]⟩
  | succ s =>
    have hpow : B < 10 ^ B := Nat.lt_pow_self (by decide)
    have hle : 10 ^ B ≤ 10 ^ B * s.succ := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
    exact ⟨10^B * s.succ, hpow.trans_le hle, prefixPow (Nat.succ_pos s) B⟩

private theorem prefixInfinite (s : ℕ) : {m : ℕ | 0 < m ∧ decDigits s <+: decDigits m}.Infinite := by
  intro h
  obtain ⟨B, hB⟩ := h.bddAbove
  obtain ⟨m, hmB, hm⟩ := prefixAbove s B
  exact (not_le_of_gt hmB) (hB (show m ∈ {m : ℕ | 0 < m ∧ decDigits s <+: decDigits m} from
    ⟨Nat.zero_le B |>.trans_lt hmB, hm⟩))

private theorem prefixUnused (s : ℕ) (l : List ℕ) :
    ∃ m, 0 < m ∧ m ∉ l ∧ decDigits s <+: decDigits m := by
  obtain ⟨m, hm, hnot⟩ := (prefixInfinite s).exists_notMem_finset l.toFinset
  exact ⟨m, hm.1, by simpa using hnot, hm.2⟩

private theorem nextSpec (l : List ℕ) :
    let s := l.getD (l.length - 2) 0 % 10 + (decDigits (l.getD (l.length - 1) 0)).headD 0
    0 < next l ∧ next l ∉ l ∧ decDigits s <+: decDigits (next l) := by
  let s := l.getD (l.length - 2) 0 % 10 + (decDigits (l.getD (l.length - 1) 0)).headD 0
  obtain ⟨m, hm⟩ := prefixUnused s l
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ decDigits s <+: decDigits m}) ⟨m, hm⟩

private theorem nextLe (l : List ℕ) {m : ℕ} (hm : 0 < m) (hnot : m ∉ l)
    (hpre : decDigits
      (l.getD (l.length - 2) 0 % 10 + (decDigits (l.getD (l.length - 1) 0)).headD 0)
      <+: decDigits m) : next l ≤ m := by
  unfold next
  exact Nat.sInf_le ⟨hm,hnot,hpre⟩

private theorem tabLength (k : ℕ) : (tab k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tab, List.length_append, List.length_singleton, ih]

private theorem tabPrefix {i j : ℕ} (hij : i ≤ j) : tab i <+: tab j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j hj ih => exact ih.trans ⟨[next (tab j)], rfl⟩

private theorem tabGetDPersist {i j t : ℕ} (hij : i ≤ j) (ht : t < i + 2) :
    (tab j).getD t 0 = (tab i).getD t 0 := by
  obtain ⟨l, hl⟩ := tabPrefix hij
  rw [← hl]
  exact List.getD_append _ _ _ _ (by simpa only [tabLength] using ht)

private theorem tabMemPersist {i j m : ℕ} (hij : i ≤ j) (hm : m ∈ tab i) : m ∈ tab j := by
  obtain ⟨l, hl⟩ := tabPrefix hij
  rw [← hl]
  exact List.mem_append_left _ hm

private theorem nextAtInjective : Function.Injective (fun k => next (tab k)) := by
  have key {i j : ℕ} (hij : i < j) : next (tab i) ≠ next (tab j) := by
    intro he
    have hmem : next (tab i) ∈ tab (i + 1) := by rw [tab]; simp
    exact (nextSpec (tab j)).2.1 (he ▸ tabMemPersist hij hmem)
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => key h he.symm) (le_of_not_gt fun h => key h he)

private theorem decDigitsNonempty {m : ℕ} (hm : 0 < m) : decDigits m ≠ [] := by
  exact List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')

private theorem leadingDigitBounds {m : ℕ} (hm : 0 < m) :
    1 ≤ (decDigits m).headD 0 ∧ (decDigits m).headD 0 ≤ 9 := by
  have hne := decDigitsNonempty hm
  have hd (l : List ℕ) (hl : l ≠ []) : l.headD 0 = l.head hl := by
    cases l with
    | nil => contradiction
    | cons x xs => rfl
  have h0 := Nat.getLast_digit_ne_zero 10 hm.ne'
  rw [List.getLast_eq_head_reverse] at h0
  have hpos : 0 < (decDigits m).headD 0 := by
    rw [hd _ hne]
    exact Nat.pos_of_ne_zero h0
  have hmem : (decDigits m).headD 0 ∈ Nat.digits 10 m := by
    rw [hd _ hne, ← List.mem_reverse]
    exact List.head_mem hne
  have hlt := Nat.digits_lt_base (by decide : 1 < 10) hmem
  omega

private theorem aAt {k i : ℕ} (hi : i < k + 2) :
    a (i + 1) = (tab k).getD i 0 := by
  simp only [a, Nat.add_sub_cancel]
  rcases le_total (i + 1) k with h | h
  · exact (tabGetDPersist h (by omega)).symm
  · exact tabGetDPersist h hi

private theorem aNext (k : ℕ) : a (k + 3) = next (tab k) := by
  change a ((k + 2) + 1) = _
  rw [aAt (k := k + 1) (by omega), tab]
  rw [List.getD_append_right _ _ _ _ (by rw [tabLength]), tabLength, Nat.sub_self]
  rfl

private theorem getDPenultimate (k : ℕ) :
    (tab k).getD ((tab k).length - 2) 0 = a (k + 1) := by
  rw [tabLength, Nat.add_sub_cancel]
  exact (aAt (by omega)).symm

private theorem getDLast (k : ℕ) :
    (tab k).getD ((tab k).length - 1) 0 = a (k + 2) := by
  rw [tabLength]
  change (tab k).getD (k + 1) 0 = a ((k + 1) + 1)
  exact (aAt (by omega)).symm

private theorem tabPositive (k : ℕ) {m : ℕ} (hm : m ∈ tab k) : 0 < m := by
  induction k with
  | zero =>
    simp [tab] at hm
    rcases hm with rfl | rfl <;> decide
  | succ k ih =>
    rw [tab, List.mem_append, List.mem_singleton] at hm
    rcases hm with h | rfl
    · exact ih h
    · exact (nextSpec (tab k)).1

private theorem aPositive (i : ℕ) : 0 < a (i + 1) := by
  have hi : i < (tab i).length := by rw [tabLength]; omega
  rw [aAt (k := i) (by omega), List.getD_eq_getElem _ _ hi]
  exact tabPositive i (List.getElem_mem _)

private def begins (p x : ℕ) : Prop := decDigits p <+: decDigits x

private theorem begins_iff_block {p x : ℕ} (hp : 0 < p) :
    begins p x ↔ ∃ e : ℕ, p * 10 ^ e ≤ x ∧ x < (p + 1) * 10 ^ e := by
  constructor
  · rintro ⟨tail, h⟩
    have hd : Nat.digits 10 x = tail.reverse ++ Nat.digits 10 p := by
      simpa [decDigits, List.reverse_append] using (congrArg List.reverse h).symm
    have hval : x = Nat.ofDigits 10 tail.reverse + p * 10 ^ tail.length := by
      conv_lhs => rw [← Nat.ofDigits_digits 10 x, hd, Nat.ofDigits_append,
        Nat.ofDigits_digits, List.length_reverse, Nat.mul_comm (10 ^ tail.length) p]
    have hrem : Nat.ofDigits 10 tail.reverse < 10 ^ tail.length := by
      rw [← List.length_reverse (as := tail)]
      apply Nat.ofDigits_lt_base_pow_length (by decide)
      intro d hd'
      exact Nat.digits_lt_base (by decide) (hd ▸ List.mem_append_left _ hd')
    refine ⟨tail.length, ?_, ?_⟩
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  · rintro ⟨e, hlo, hhi⟩
    let u := x - p * 10 ^ e
    let tail := Nat.digitsAppend 10 e u
    have hu : u < 10 ^ e := by
      rw [Nat.add_mul, Nat.one_mul] at hhi
      dsimp [u]
      omega
    have hlen : tail.length = e := Nat.length_digitsAppend (by decide) e hu
    have hval : Nat.ofDigits 10 tail = u := by
      simp [tail, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
    have heq : Nat.ofDigits 10 (tail ++ Nat.digits 10 p) = x := by
      rw [Nat.ofDigits_append, hlen, hval, Nat.ofDigits_digits, Nat.mul_comm (10 ^ e) p]
      exact Nat.sub_add_cancel hlo
    have hne : Nat.digits 10 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne'
    have hd : Nat.digits 10 x = tail ++ Nat.digits 10 p := by
      rw [← heq]
      apply Nat.digits_ofDigits 10 (by decide)
      · intro d hm
        rcases List.mem_append.mp hm with hm | hm
        · exact Nat.lt_of_mem_digitsAppend (by decide) e d hm
        · exact Nat.digits_lt_base (by decide) hm
      · intro hn
        rw [List.getLast_append_right hne]
        exact Nat.getLast_digit_ne_zero 10 hp.ne'
    exact ⟨tail.reverse, by simp [decDigits, hd]⟩

/-- Once the first prefix value has been passed, successive prefix values
either differ by one or cross from a final 9 to an initial 0. -/
private theorem nextPrefixValue {p x : ℕ} (hp : 0 < p) (hpx : p < x)
    (hx : begins p x) :
    ∃ y : ℕ, x < y ∧ begins p y ∧ (∀ z, x < z → begins p z → y ≤ z) ∧
      y % 10 = (x % 10 + 1) % 10 := by
  obtain ⟨e, helo, hehi⟩ := (begins_iff_block hp).mp hx
  have hen : e ≠ 0 := by
    rintro rfl
    simp at hehi
    omega
  by_cases h : x + 1 < (p + 1) * 10 ^ e
  · exact ⟨x + 1, by omega, (begins_iff_block hp).mpr ⟨e, by omega, h⟩,
      fun z hz _ => by omega, by omega⟩
  have htop : x + 1 = (p + 1) * 10 ^ e := by omega
  have hle : (p + 1) * 10 ^ e ≤ p * 10 ^ (e + 1) := by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm p (10 ^ e), Nat.mul_assoc,
      Nat.mul_comm (10 ^ e) (p * 10)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨p * 10 ^ (e + 1), hehi.trans_le hle,
    (begins_iff_block hp).mpr ⟨e + 1, le_rfl, ?_⟩, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · intro z hz hzpre
    obtain ⟨f, hflo, hfhi⟩ := (begins_iff_block hp).mp hzpre
    by_cases hf : f ≤ e
    · have hpow : 10 ^ f ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) hf
      have hbound := Nat.mul_le_mul_left (p + 1) hpow
      omega
    · exact (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) (by omega))).trans hflo
  · have hy : 10 ∣ p * 10 ^ (e + 1) :=
      dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega)) p
    have hz : 10 ∣ x + 1 := by
      rw [htop]
      exact dvd_mul_of_dvd_right (dvd_pow_self 10 hen) (p + 1)
    have hy' := Nat.mod_eq_zero_of_dvd hy
    have hz' := Nat.mod_eq_zero_of_dvd hz
    omega


private noncomputable def request (k : ℕ) : ℕ :=
  a (k + 1) % 10 + (decDigits (a (k + 2))).headD 0

private noncomputable def output (k : ℕ) : ℕ := a (k + 3)

private theorem request_tab (k : ℕ) :
    request k = (tab k).getD ((tab k).length - 2) 0 % 10 +
      (decDigits ((tab k).getD ((tab k).length - 1) 0)).headD 0 := by
  rw [getDPenultimate, getDLast]
  rfl

private theorem request_bounds (k : ℕ) : 1 ≤ request k ∧ request k ≤ 18 := by
  have hlead : 1 ≤ (decDigits (a (k + 2))).headD 0 ∧
      (decDigits (a (k + 2))).headD 0 ≤ 9 := leadingDigitBounds (aPositive (k + 1))
  have hmod := Nat.mod_lt (a (k + 1)) (by decide : 0 < 10)
  unfold request
  omega

private theorem output_spec (k : ℕ) :
    0 < output k ∧ output k ∉ tab k ∧ begins (request k) (output k) := by
  simpa only [output, aNext, begins, request_tab] using nextSpec (tab k)

private theorem output_le {k x : ℕ} (hx : 0 < x) (habs : x ∉ tab k)
    (hpre : begins (request k) x) : output k ≤ x := by
  rw [output, aNext]
  exact nextLe (tab k) hx habs (by simpa only [begins, request_tab] using hpre)

private theorem output_injective : Function.Injective output := by
  intro i j h
  exact nextAtInjective (by simpa only [output, aNext] using h)

private theorem past_output_mem {r s : ℕ} (h : r < s) : output r ∈ tab s := by
  apply tabMemPersist (Nat.succ_le_of_lt h)
  simp [output, aNext, tab]

private theorem future_output_absent {r s : ℕ} (h : r ≤ s) : output s ∉ tab r :=
  fun hm => (output_spec s).2.1 (tabMemPersist h hm)

private theorem output_strictMono_on_request {r s : ℕ} (hrs : r < s)
    (heq : request r = request s) : output r < output s := by
  have hpre : begins (request r) (output s) := by rw [heq]; exact (output_spec s).2.2
  exact (output_le (output_spec s).1 (future_output_absent hrs.le) hpre).lt_of_ne
    (fun h => hrs.ne (output_injective h))

private theorem output_origin {n x : ℕ} (hm : x ∈ tab n) :
    x = 1 ∨ x = 2 ∨ ∃ k < n, output k = x := by
  induction n with
  | zero => simpa [tab] using hm
  | succ n ih =>
    rw [tab, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | h
    · rcases ih hm with h | h | ⟨k, hk, he⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨k, by omega, he⟩)
    · exact Or.inr (Or.inr ⟨n, Nat.lt_succ_self n, by simpa only [output, aNext] using h.symm⟩)

/-- Among the relevant request prefixes, only request 1 overlaps
another class. The additional prefix 19 is used to choose the windows. -/
private theorem compatible_prefixes {p q x : ℕ} (hp : 1 ≤ p ∧ p ≤ 18)
    (hq : 2 ≤ q ∧ q ≤ 19) (hpx : begins p x) (hqx : begins q x) :
    p = q ∨ (p = 1 ∧ 10 ≤ q) := by
  have cases :
      ∀ (i : Fin 19) (j : Fin 20), 1 ≤ i.val → 2 ≤ j.val →
      (decDigits i.val <+: decDigits j.val ∨ decDigits j.val <+: decDigits i.val) →
      i.val = j.val ∨ (i.val = 1 ∧ 10 ≤ j.val) := by decide
  exact cases ⟨p, by omega⟩ ⟨q, by omega⟩ hp.1 hq.1
    (List.prefix_or_prefix_of_prefix hpx hqx)

private theorem begins_one_of_nineteen {x : ℕ} (h : begins 19 x) : begins 1 x :=
  List.IsPrefix.trans (show begins 1 19 by unfold begins; decide) h

private theorem request_one_of_nineteen {k : ℕ} (h : begins 19 (output k)) :
    request k = 1 := by
  rcases compatible_prefixes (request_bounds k) (by decide : 2 ≤ 19 ∧ 19 ≤ 19)
    (output_spec k).2.2 h with hbad | hok
  · have hr := (request_bounds k).2
    omega
  · exact hok.1

private theorem output_nineteen
    (hinf : {k : ℕ | request k = 1}.Infinite) {x : ℕ} (hx : 2 < x)
    (hpre : begins 19 x) : ∃ k : ℕ, request k = 1 ∧ output k = x := by
  by_contra h
  have habs (k : ℕ) : x ∉ tab k := by
    intro hm
    rcases output_origin hm with he | he | ⟨j, _, hj⟩
    · omega
    · omega
    · apply h
      refine ⟨j, request_one_of_nineteen ?_, hj⟩
      rwa [hj]
  apply hinf.image output_injective.injOn
  refine (Set.finite_Iic x).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  have hq : request k = 1 := hk
  apply output_le (by omega) (habs k)
  rw [hq]
  exact begins_one_of_nineteen hpre

/-- There are arbitrarily late windows in which prefix-1 requests all
output values in a single block beginning with 19. -/
private theorem quiet_window (B N : ℕ) :
    ∃ t ≥ B, ∃ e : ℕ, ∀ k, t ≤ k → k < t + N → request k = 1 →
      19 * 10 ^ e ≤ output k ∧ output k < 20 * 10 ^ e := by
  classical
  by_cases hf : {k : ℕ | request k = 1}.Finite
  · obtain ⟨U, hU⟩ := hf.bddAbove
    refine ⟨max B (U + 1), le_max_left _ _, 0, ?_⟩
    intro k hk _ hq
    have hbad : k ≤ U := hU hq
    have hle := (le_max_right B (U + 1)).trans hk
    omega
  let e := max N ((tab B).toFinset.sup id)
  let width := 10 ^ e
  have hwidth : e < width := Nat.lt_pow_self (by decide)
  have hN : N < width := (le_max_left _ _).trans_lt hwidth
  have hw : 0 < width := by omega
  have hbelow (x : ℕ) (hx : x ∈ tab B) : x < width :=
    ((Finset.le_sup (f := id) (List.mem_toFinset.mpr hx)).trans (le_max_right _ _)).trans_lt hwidth
  have hx (j : Fin width) :
      ∃ k : ℕ, request k = 1 ∧ output k = 19 * width + j.val := by
    apply output_nineteen hf (by omega)
    exact (begins_iff_block (by decide : 0 < 19)).mpr ⟨e, by omega, by omega⟩
  choose time tq tv using hx
  have hmono : StrictMono time := by
    intro i j hij
    by_contra! h
    rcases lt_or_eq_of_le h with hlt | he
    · have hlt' := output_strictMono_on_request hlt ((tq j).trans (tq i).symm)
      rw [tv j, tv i] at hlt'
      change i.val < j.val at hij
      omega
    · have he' := congrArg output he
      rw [tv j, tv i] at he'
      change i.val < j.val at hij
      omega
  let t := time ⟨0, hw⟩
  have htB : B ≤ t := by
    by_contra! h
    have hh := hbelow _ (past_output_mem h)
    have heq := tv ⟨0, hw⟩
    change output t = 19 * width + 0 at heq
    omega
  have hdist (i : ℕ) (hi : i < width) : t + i ≤ time ⟨i, hi⟩ := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have hi' : i < width := by omega
      have hh := hmono (show (⟨i, hi'⟩ : Fin width) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      have hprev := ih hi'
      omega
  refine ⟨t, htB, e, ?_⟩
  intro k htk hkN hq
  have hl : output t ≤ output k := by
    rcases eq_or_lt_of_le htk with h | h
    · rw [h]
    · exact (output_strictMono_on_request h ((tq ⟨0, hw⟩).trans hq.symm)).le
  have hr : output k < output (time ⟨N, hN⟩) :=
    output_strictMono_on_request (hkN.trans_le (hdist N hN)) (hq.trans (tq ⟨N, hN⟩).symm)
  have he := tv ⟨0, hw⟩
  change output t = 19 * width + 0 at he
  rw [tv ⟨N, hN⟩] at hr
  change 19 * width ≤ output k ∧ output k < 20 * width
  omega


/-- A candidate above the first output remains available at the second
request if any earlier use would have used the first output as well, and
any intervening use would have required the same request. -/
private theorem next_output_le {r s z : ℕ}
    (hno : ∀ k, r < k → k < s → request k ≠ request r)
    (hlarge : 2 < z) (hlt : output r < z) (hz : begins (request s) z)
    (hbefore : ∀ k, output k = z → begins (request k) (output r))
    (hbetween : ∀ k, r < k → k < s → output k = z → request k = request r) :
    output s ≤ z := by
  apply output_le (by omega) ?_ hz
  intro hm
  rcases output_origin hm with h | h | ⟨k, hks, hk⟩
  · omega
  · omega
  rcases lt_trichotomy k r with hkr | hkr | hrk
  · have hle := output_le (output_spec r).1
      (future_output_absent hkr.le) (hbefore k hk)
    omega
  · subst k
    omega
  · exact hno k hrk hks (hbetween k hrk hks hk)

private theorem begins_one_of_tens {p : ℕ} (hlo : 10 ≤ p) (hhi : p ≤ 18) :
    begins 1 p := by
  unfold begins
  interval_cases p <;> decide

private theorem digits_advance {t N e r s : ℕ} (hr : t ≤ r) (hrs : r < s)
    (hs : s < t + N) (heq : request r = request s)
    (hno : ∀ k, r < k → k < s → request k ≠ request r)
    (hlarge : 18 < output r)
    (hwindow : ∀ k, t ≤ k → k < t + N → request k = 1 →
      19 * 10 ^ e ≤ output k ∧ output k < 20 * 10 ^ e) :
    output s % 10 = (output r % 10 + 1) % 10 := by
  have hinc := output_strictMono_on_request hrs heq
  have hp := request_bounds r
  by_cases hq : request r = 1
  · have hrwin := hwindow r hr (hrs.trans hs) hq
    have hswin := hwindow s (hr.trans hrs.le) hs (heq.symm.trans hq)
    have hz19 : begins 19 (output r + 1) :=
      (begins_iff_block (by decide : 0 < 19)).mpr ⟨e, by omega, by omega⟩
    have hforce (k : ℕ) (hk : output k = output r + 1) : request k = 1 :=
      request_one_of_nineteen (hk.symm ▸ hz19)
    have hle : output s ≤ output r + 1 := by
      apply next_output_le hno (by omega) (by omega)
      · rw [← heq, hq]
        exact begins_one_of_nineteen hz19
      · intro k hk
        rw [hforce k hk, ← hq]
        exact (output_spec r).2.2
      · intro k _ _ hk
        exact (hforce k hk).trans hq.symm
    have h := Nat.le_antisymm hle (show output r + 1 ≤ output s by omega)
    omega
  · have hq₂ : 2 ≤ request r ∧ request r ≤ 19 := by omega
    obtain ⟨z, hzr, hz, hzleast, hten⟩ :=
      nextPrefixValue (by omega : 0 < request r)
        (by omega : request r < output r) (output_spec r).2.2
    have hcontrol (k : ℕ) (hk : output k = z) :
        request k = request r ∨ (request k = 1 ∧ 10 ≤ request r) :=
      compatible_prefixes (request_bounds k) hq₂ (output_spec k).2.2 (hk.symm ▸ hz)
    have hle : output s ≤ z := by
      apply next_output_le hno (by omega) hzr
      · rwa [← heq]
      · intro k hk
        rcases hcontrol k hk with h | ⟨h, hten'⟩
        · rw [h]
          exact (output_spec r).2.2
        · rw [h]
          exact List.IsPrefix.trans (begins_one_of_tens hten' hp.2) (output_spec r).2.2
      · intro k hkr hks hk
        rcases hcontrol k hk with h | ⟨h, _⟩
        · exact h
        have hwin := hwindow k (hr.trans hkr.le) (hks.trans hs) h
        have h19 : begins 19 (output k) :=
          (begins_iff_block (by decide : 0 < 19)).mpr ⟨e, hwin⟩
        have hbad := compatible_prefixes hp (by decide : 2 ≤ 19 ∧ 19 ≤ 19)
          (hk.symm ▸ hz) h19
        omega
    have hs_pre : begins (request r) (output s) := by
      rw [heq]
      exact (output_spec s).2.2
    have h := Nat.le_antisymm hle (hzleast (output s) hinc hs_pre)
    rwa [h]

theorem mainWindow : OMA.R_oeis_a309782_R1.H2 := by
  intro B N
  have hsmall : {k : ℕ | output k ≤ 18}.Finite :=
    Set.Finite.preimage output_injective.injOn (Set.finite_Iic 18)
  obtain ⟨U, hU⟩ := hsmall.bddAbove
  obtain ⟨t, ht, e, hw⟩ := quiet_window (max B (U + 1)) N
  refine ⟨t, (le_max_left B (U + 1)).trans ht, ?_⟩
  change ∀ i j, i < j → j < N → request (t + i) = request (t + j) →
    (∀ k, i < k → k < j → request (t + k) ≠ request (t + i)) →
    output (t + j) % 10 = (output (t + i) % 10 + 1) % 10
  intro i j hij hj hreq hno
  apply digits_advance (t := t) (N := N) (e := e)
    (by omega) (by omega) (by omega) hreq ?_ ?_ hw
  · intro k hk₁ hk₂
    have htk : t ≤ k := by omega
    have he : t + (k - t) = k := by omega
    simpa only [he] using hno (k - t) (by omega) (by omega)
  · by_contra! h
    have hle : t + i ≤ U := hU h
    have hgt : U + 1 ≤ t := (le_max_right B (U + 1)).trans ht
    omega

end A309782QuietWindow

theorem OMA.solution : OMA.R_oeis_a309782_R1.H2 := by
  exact A309782QuietWindow.mainWindow
