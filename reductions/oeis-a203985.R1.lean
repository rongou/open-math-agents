import OMAStatements.S_oeis_a203985

namespace OMA.R_oeis_a203985_R1

open OMA.S_oeis_a203985

namespace Support

lemma nd_cons (a t : ℕ) (d : List ℕ) (h : a ≤ t) :
    newDiag (a :: d) t = t :: newDiag d (t - a) := by
  simp [newDiag, Int.natAbs_natCast_sub_natCast_of_ge h]

lemma nd_bounds {d : List ℕ} {t x : ℕ} (h : d.sum ≤ t) (hx : x ∈ newDiag d t) :
    t - d.sum ≤ x ∧ x ≤ t := by
  induction d generalizing t with
  | nil =>
    have hxt : x = t := by simpa [newDiag] using hx
    simp [hxt]
  | cons a d ih =>
    simp only [List.sum_cons] at h ⊢
    rw [nd_cons a t d (by omega), List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have hh := ih (show d.sum ≤ t - a by omega) hx
      omega

lemma nd_nodup {d : List ℕ} {t : ℕ} (h : d.sum ≤ t) (hp : ∀ x ∈ d, 0 < x) :
    (newDiag d t).Nodup := by
  induction d generalizing t with
  | nil => simp [newDiag]
  | cons a d ih =>
    have ha := hp a (by simp)
    simp only [List.sum_cons] at h
    have hh : d.sum ≤ t - a := by omega
    rw [nd_cons a t d (by omega), List.nodup_cons]
    exact ⟨fun hx => by have := (nd_bounds hh hx).2; omega,
      ih hh (fun x hx => hp x (by simp [hx]))⟩

lemma nd_even_prefix {d : List ℕ} {z t : ℕ}
    (h : (d ++ [z]).sum ≤ t) (hpar : t % 2 = 0)
    (he : ∀ x ∈ d, x % 2 = 0) :
    ∃ L : List ℕ, newDiag (d ++ [z]) t = L ++ [t - (d ++ [z]).sum] ∧
      (∀ x ∈ L, x % 2 = 0) := by
  induction d generalizing t with
  | nil =>
    simp only [List.nil_append, List.sum_cons, List.sum_nil, add_zero] at h ⊢
    exact ⟨[t], by rw [nd_cons z t [] h]; rfl, by simpa using hpar⟩
  | cons a d ih =>
    simp only [List.cons_append, List.sum_cons] at h ⊢
    have he' : a % 2 = 0 := he a (by simp)
    obtain ⟨L, hL, hLpar⟩ := ih (t := t - a) (by omega) (by omega) (by
      intro x hx; exact he x (by simp [hx]))
    refine ⟨t :: L, ?_, ?_⟩
    · have hs : t - a - (d ++ [z]).sum = t - (a + (d ++ [z]).sum) := by omega
      rw [nd_cons a t _ (by omega), hL, List.cons_append, hs]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpar
      · exact hLpar x hx

lemma nd_par (a t : ℕ) :
    Int.natAbs ((t : ℤ) - a) % 2 = (t + a) % 2 := by
  rcases le_total a t with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    omega

lemma nd_parity_even {d : List ℕ} {z t : ℕ} (ht : t % 2 = 0) (hz : z % 2 = 1)
    (h : ∀ x ∈ d, x % 2 = 0) :
    ∃ L c, newDiag (d ++ [z]) t = L ++ [c] ∧
      (∀ x ∈ L, x % 2 = 0) ∧ c % 2 = 1 := by
  induction d generalizing t with
  | nil =>
    have hpar := nd_par z t
    exact ⟨[t], _, rfl, by simpa using ht, by omega⟩
  | cons a d ih =>
    have ha := h a (by simp)
    have hpar := nd_par a t
    obtain ⟨L, c, he, hL, hc⟩ := ih (t := Int.natAbs ((t : ℤ) - a))
      (by omega) (fun x hx => h x (by simp [hx]))
    refine ⟨t :: L, c, ?_, ?_, hc⟩
    · rw [List.cons_append, newDiag, he, List.cons_append]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ht
      · exact hL x hx

lemma exists_valid_of_tail (d : List ℕ) (used : Finset ℕ) (hp : ∀ x ∈ d, 0 < x)
    (hs : 0 < d.sum)
    (htail : ∀ t, d.sum ≤ t → t % 2 = 1 →
      ∃ e : List ℕ, (newDiag d t).tail = e ++ [t - d.sum] ∧
        ∀ x ∈ e, x % 2 = 0) :
    ∃ t, Valid d used t := by
  obtain ⟨p, hpgt, hp'⟩ := Nat.exists_infinite_primes (d.sum + 2)
  have hco : d.sum.Coprime p := Nat.coprime_comm.mp (hp'.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hs h; omega))
  let B := p + used.sup id + d.sum + 2
  obtain ⟨t, ht, htp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B hp'.ne_zero hco
  have hts : d.sum ≤ t := by dsimp [B] at ht; omega
  have htpar : t % 2 = 1 := by rcases htp.eq_two_or_odd with hh | hh
                                           <;> (dsimp [B] at ht; omega)
  obtain ⟨e, he, hepar⟩ := htail t hts htpar
  refine ⟨t, htp, ?_, nd_nodup hts hp, ?_⟩
  · intro x hx hxu
    have hle : x ≤ used.sup id := Finset.le_sup (f := id) hxu
    have hb := (nd_bounds hts hx).1
    dsimp [B] at ht
    omega
  · intro x hx hxprime
    have hwhole : x ∈ newDiag d t := List.mem_of_mem_tail hx
    have hb := (nd_bounds hts hwhole).1
    rw [he, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hpar := hepar x hx
      rcases hxprime.eq_two_or_odd with hh | hh
      · dsimp [B] at ht; omega
      · omega
    · have hdiv : p ∣ t - d.sum := hmod.symm.dvd'
      rcases hxprime.eq_one_or_self_of_dvd p hdiv with hh | hh
      · exact hp'.ne_one hh
      · dsimp [B] at ht; omega

lemma tail_shape {d : List ℕ} (h : (d = [2] ∨ ∃ (a : ℕ) (M : List ℕ) (z : ℕ),
      d = a :: (M ++ [z]) ∧ a % 2 = 1 ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0)) {t : ℕ}
    (ht : d.sum ≤ t) (ho : t % 2 = 1) :
    ∃ e : List ℕ, (newDiag d t).tail = e ++ [t - d.sum] ∧
      ∀ x ∈ e, x % 2 = 0 := by
  rcases h with rfl | ⟨a, M, z, rfl, ha, _, hM⟩
  · refine ⟨[], ?_, by simp⟩
    rw [nd_cons 2 t [] (by simpa using ht)]
    simp [newDiag]
  · simp only [List.sum_cons] at ht ⊢
    obtain ⟨L, hL, he⟩ := nd_even_prefix (d := M) (z := z) (t := t - a)
      (by omega) (by omega) hM
    have hs : t - a - (M ++ [z]).sum = t - (a + (M ++ [z]).sum) := by omega
    refine ⟨L, ?_, he⟩
    rw [nd_cons a t _ (by omega)]
    rw [hs] at hL
    exact hL

lemma shape_of_next {d : List ℕ} (h : (d = [2] ∨ ∃ (a : ℕ) (M : List ℕ) (z : ℕ),
      d = a :: (M ++ [z]) ∧ a % 2 = 1 ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0)) {t : ℕ} (ht : t % 2 = 1) :
    ∃ M z, newDiag d t = t :: (M ++ [z]) ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0 := by
  rcases h with rfl | ⟨a, M, z, rfl, ha, hz, hM⟩
  · have hpar := nd_par 2 t
    exact ⟨[], _, rfl, by omega, by simp⟩
  · have hpar := nd_par a t
    obtain ⟨L, c, hL, he, hc⟩ := nd_parity_even (d := M) (z := z)
      (t := Int.natAbs ((t : ℤ) - a)) (by omega) hz hM
    exact ⟨L, c, by rw [newDiag, hL], hc, he⟩

lemma st_succ (n : ℕ) : st (n + 1) = step (st n) := by
  simp only [st, Function.iterate_succ_apply']

lemma st_one : st 1 = ([2], {2}) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, st_succ]
  have hv : 2 ∈ {t : ℕ | Valid [] ∅ t} := by
    norm_num [Valid, newDiag]
  have hl : sInf {t : ℕ | Valid [] ∅ t} = 2 :=
    le_antisymm (Nat.sInf_le hv) (Nat.sInf_mem ⟨2, hv⟩).1.two_le
  change step ([], ∅) = _
  simp [step, hl, newDiag]

lemma st_two : st 2 = ([3, 1], {1, 2, 3}) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, st_succ, st_one]
  have hv : 3 ∈ {t : ℕ | Valid [2] {2} t} := by
    norm_num [Valid, newDiag]
  let p := sInf {t : ℕ | Valid [2] {2} t}
  have hp : Valid [2] {2} p :=
    Nat.sInf_mem (s := {t : ℕ | Valid [2] {2} t}) ⟨3, hv⟩
  have hb : p ≤ 3 := Nat.sInf_le hv
  have h2 : p ≠ 2 := fun h => hp.2.1 p (by simp [newDiag]) (by simp [h])
  have hlo := hp.1.two_le
  have he : p = 3 := by omega
  change step ([2], {2}) = _
  unfold step
  change (newDiag [2] p, {2} ∪ (newDiag [2] p).toFinset) = _
  rw [he]
  decide

lemma nd_positive {d : List ℕ} {t : ℕ} {used : Finset ℕ}
    (ht : 0 < t) (hused : ∀ a ∈ d, a ∈ used)
    (hfresh : ∀ x ∈ newDiag d t, x ∉ used) :
    ∀ x ∈ newDiag d t, 0 < x := by
  induction d generalizing t with
  | nil =>
    intro x hx
    have : x = t := by simpa [newDiag] using hx
    simpa [this] using ht
  | cons a d ih =>
    have hat : a ≠ t := fun h => hfresh t (by simp [newDiag]) (by
      simpa [h] using hused a (by simp))
    have hd : 0 < Int.natAbs ((t : ℤ) - a) := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hz := Int.natAbs_eq_zero.mp hzero
      exact hat (by omega)
    intro x hx
    simp only [newDiag, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ht
    · exact ih hd (fun y hy => hused y (List.mem_cons_of_mem _ hy))
        (fun y hy => hfresh y (List.mem_cons_of_mem _ hy)) x hx

lemma shape_sum_pos {d : List ℕ} (hshape : (d = [2] ∨ ∃ (a : ℕ) (M : List ℕ) (z : ℕ),
      d = a :: (M ++ [z]) ∧ a % 2 = 1 ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0)) : 0 < d.sum := by
  rcases hshape with rfl | ⟨a, M, z, rfl, ha, _, _⟩
  · simp
  · simp only [List.sum_cons]
    omega

lemma mem_newDiag_head (d : List ℕ) (t : ℕ) : t ∈ newDiag d t := by
  cases d <;> simp [newDiag]

lemma chosen_valid {d : List ℕ} {used : Finset ℕ}
    (hshape : (d = [2] ∨ ∃ (a : ℕ) (M : List ℕ) (z : ℕ),
      d = a :: (M ++ [z]) ∧ a % 2 = 1 ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0)) (hpos : ∀ x ∈ d, 0 < x) :
    Valid d used (sInf {t : ℕ | Valid d used t}) :=
  Nat.sInf_mem (s := {t : ℕ | Valid d used t})
    (exists_valid_of_tail d used hpos (shape_sum_pos hshape)
      (fun _ h h' => tail_shape hshape h h'))

lemma valid_odd {d : List ℕ} {used : Finset ℕ} {p : ℕ}
    (hp : Valid d used p) (htwo : 2 ∈ used) : p % 2 = 1 :=
  hp.1.eq_two_or_odd.resolve_left (fun h => hp.2.1 p (mem_newDiag_head d p) (h ▸ htwo))

/-- Each noninitial step has a valid candidate. The chosen column retains
the parity pattern, and all its entries are positive. -/
lemma st_invariants (n : ℕ) :
    ((st (n + 1)).1 = [2] ∨ ∃ (a : ℕ) (M : List ℕ) (z : ℕ),
      (st (n + 1)).1 = a :: (M ++ [z]) ∧ a % 2 = 1 ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0) ∧ 2 ∈ (st (n + 1)).2 ∧
      (∀ x ∈ (st (n + 1)).1, 0 < x ∧ x ∈ (st (n + 1)).2) := by
  induction n with
  | zero => simp [st_one]
  | succ n ih =>
    rw [st_succ (n + 1)]
    obtain ⟨hshape, htwo, hpos⟩ := ih
    let d := (st (n + 1)).1
    let used := (st (n + 1)).2
    let p := sInf {t : ℕ | Valid d used t}
    have hp : Valid d used p := chosen_valid hshape (fun x hx => (hpos x hx).1)
    have hpo : p % 2 = 1 := valid_odd hp htwo
    obtain ⟨M, z, hD, hz, hM⟩ := shape_of_next hshape hpo
    change (newDiag d p = [2] ∨ ∃ (a : ℕ) (M : List ℕ) (z : ℕ),
      newDiag d p = a :: (M ++ [z]) ∧ a % 2 = 1 ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0) ∧ 2 ∈ used ∪ (newDiag d p).toFinset ∧
        ∀ x ∈ newDiag d p, 0 < x ∧ x ∈ used ∪ (newDiag d p).toFinset
    refine ⟨Or.inr ⟨p, M, z, hD, hpo, hz, hM⟩, Finset.mem_union.mpr (Or.inl htwo), ?_⟩
    intro x hx
    exact ⟨nd_positive hp.1.pos (fun y hy => (hpos y hy).2) hp.2.1 x hx,
      Finset.mem_union.mpr (Or.inr (by simpa using hx))⟩

lemma st_next (n : ℕ) :
    ∃ (p : ℕ) (M : List ℕ) (z : ℕ),
      Valid (st (n + 1)).1 (st (n + 1)).2 p ∧
      (st (n + 2)).1 = newDiag (st (n + 1)).1 p ∧
      (st (n + 2)).1 = p :: (M ++ [z]) ∧ z % 2 = 1 ∧ ∀ x ∈ M, x % 2 = 0 := by
  obtain ⟨hshape, htwo, hpos⟩ := st_invariants n
  let d := (st (n + 1)).1
  let used := (st (n + 1)).2
  let p := sInf {t : ℕ | Valid d used t}
  have hp : Valid d used p := chosen_valid hshape (fun x hx => (hpos x hx).1)
  obtain ⟨M, z, hd, hz, hM⟩ := shape_of_next hshape (valid_odd hp htwo)
  have hnext : (st (n + 2)).1 = newDiag d p := by
    rw [st_succ (n + 1)]
    rfl
  exact ⟨p, M, z, hp, hnext, hnext.trans hd, hz, hM⟩

lemma prime_head (n : ℕ) (hn : 1 ≤ n) : (a n).Prime := by
  rcases n with _ | _ | n
  · omega
  · simpa [a, st_one] using Nat.prime_two
  · obtain ⟨p, _, _, hp, _, hd, _, _⟩ := st_next n
    simpa [a, hd] using hp.1

lemma tail_positive_nonprime (n x : ℕ) (hx : x ∈ (st n).1.tail) :
    0 < x ∧ ¬ x.Prime := by
  rcases n with _ | _ | n
  · simp [st] at hx
  · simp [st_one] at hx
  · obtain ⟨p, M, z, hp, hd, _, _, _⟩ := st_next n
    refine ⟨(st_invariants (n + 1)).2.2 x (List.mem_of_mem_tail hx) |>.1, ?_⟩
    apply hp.2.2.2 x
    rw [hd] at hx
    exact hx

end Support

open Support

/-- Odd primes are exhausted by the column heads. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- Positive even nonprimes are exhausted by the interiors. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → ¬ x.Prime → x % 2 = 0 →
  ∃ n : ℕ, x ∈ ((st (n + 2)).1.tail.dropLast)

/-- Odd composite numbers are exhausted by the corners. -/
def H3 : Prop := ∀ x : ℕ, 1 < x → ¬ x.Prime → x % 2 = 1 →
  ∃ n : ℕ, (st (n + 2)).1.getLast? = some x

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a203985.main := by
  intro h1 h2 h3
  constructor
  · ext p
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact prime_head n hn
    · intro hp
      by_cases ht : p = 2
      · exact ⟨1, by omega, by simp [a, st_one, ht]⟩
      · exact h1 p hp ht
  · ext x
    constructor
    · rintro ⟨n, hx⟩
      exact tail_positive_nonprime n x hx
    · intro hx
      change 0 < x ∧ ¬ x.Prime at hx
      by_cases he : x % 2 = 0
      · obtain ⟨n, hn⟩ := h2 x hx.1 hx.2 he
        exact ⟨n + 2, List.mem_of_mem_dropLast hn⟩
      · by_cases h1x : x = 1
        · exact ⟨2, by simp [st_two, h1x]⟩
        · obtain ⟨n, hn⟩ := h3 x (by omega) hx.2 (by omega)
          obtain ⟨p, M, z, _, _, hd, _, _⟩ := st_next n
          have hz : x = z := by
            rw [hd, ← List.cons_append, List.getLast?_concat] at hn
            exact (Option.some.inj hn).symm
          exact ⟨n + 2, by simp [hd, hz]⟩

/-- The subgoals retain exactly the original exhaustion obligations. -/
theorem converse
    (h : {p : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a n = p} = {p : ℕ | p.Prime} ∧
      {m : ℕ | ∃ n : ℕ, m ∈ (st n).1.tail} = {m : ℕ | 0 < m ∧ ¬ m.Prime}) :
    H1 ∧ H2 ∧ H3 := by
  have get (x : ℕ) (hx : 0 < x) (hnp : ¬ x.Prime) :
      ∃ n : ℕ, x ∈ (st (n + 2)).1.tail := by
    have hx' : x ∈ {m : ℕ | 0 < m ∧ ¬ m.Prime} := ⟨hx, hnp⟩
    rw [← h.2] at hx'
    obtain ⟨n, hn⟩ := hx'
    rcases n with _ | _ | n
    · simp [st] at hn
    · simp [st_one] at hn
    · exact ⟨n, hn⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp _
    have hp' : p ∈ {p : ℕ | p.Prime} := hp
    rwa [← h.1] at hp'
  · intro x hx hnp he
    obtain ⟨n, hn⟩ := get x hx hnp
    obtain ⟨p, M, z, _, _, hd, ho, _⟩ := st_next n
    rw [hd, List.tail_cons, List.mem_append, List.mem_singleton] at hn
    have hm : x ∈ M := hn.resolve_right (fun e => by omega)
    exact ⟨n, by simpa [hd] using hm⟩
  · intro x hx hnp ho
    obtain ⟨n, hn⟩ := get x (by omega) hnp
    obtain ⟨p, M, z, _, _, hd, _, he⟩ := st_next n
    rw [hd, List.tail_cons, List.mem_append, List.mem_singleton] at hn
    have hz : x = z := hn.resolve_left (fun hm => by have := he x hm; omega)
    exact ⟨n, by rw [hd, ← List.cons_append, List.getLast?_concat, hz]⟩

end OMA.R_oeis_a203985_R1
