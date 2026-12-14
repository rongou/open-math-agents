import OMAStatements.S_oeis_a369272

/- A369272. The computation records five frontiers of used multiples. After
   the transient, two different translations preserve every transition.
   The sieve below bounds all other choices, so these never disturb a
   frontier. At the end we use CRT at period boundaries to force every
   remaining prime infinitely often. -/

/- Basic facts about the greedy sequence. -/
section

open Finset OMA.S_oeis_a369272

namespace Original369

noncomputable section

def pr (n : ℕ) := lpnd (n * a (n - 1))
def past (n : ℕ) := (terms (n - 2)).toFinset

theorem len (n : ℕ) : (terms n).length = n + 1 := by
  induction n <;> simp [terms, *]

theorem at_prev (k : ℕ) : a (k + 1) = (terms k).getLastD 0 := by
  unfold a
  rw [terms, List.getD_append _ _ _ _ (by rw [len]; omega)]
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms, List.getD_append_right _ _ _ _ (by rw [len]; omega), len]
    simp

theorem at_step (k : ℕ) :
    a (k + 2) = OMA.S_oeis_a369272.next (k + 2) (terms k) := by
  rw [at_prev, terms]
  simp

theorem gate_mem {v : ℕ} (hv : 0 < v) :
    (lpnd v).Prime ∧ ¬lpnd v ∣ v := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (v + 1)
  exact Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬q ∣ v}) ⟨p, hp',
    fun h ↦ by have := Nat.le_of_dvd hv h; omega⟩

theorem gate_le {p v : ℕ} (hp : Nat.Prime p) (h : ¬p ∣ v) : lpnd v ≤ p :=
  Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬q ∣ v}) ⟨hp, h⟩

theorem positive (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      rw [at_step]
      let p := lpnd ((k+2) * (terms k).getLastD 0)
      have hp : 0 < p := (gate_mem (by
        rw [← at_prev]
        exact Nat.mul_pos (by omega) (ih (by omega)))).1.pos
      let y := (terms k).sum + 1
      have hu : p*y ∉ terms k := by
        intro h
        have := List.le_sum_of_mem h
        exact (Nat.not_succ_le_self _)
          (le_trans (Nat.le_mul_of_pos_left y hp) this)
      exact (Nat.sInf_mem
        (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ p ∣ m})
        ⟨p*y, by positivity, hu, dvd_mul_right _ _⟩).1

theorem prime_info {n : ℕ} (hn : 2 ≤ n) :
    (pr n).Prime ∧ ¬pr n ∣ n * a (n - 1) :=
  gate_mem (Nat.mul_pos (by omega) (positive _ (by omega)))

theorem pr_le {n q : ℕ} (h : q.Prime) (hd : ¬q ∣ n * a (n - 1)) : pr n ≤ q :=
  gate_le h hd

theorem smaller {n q : ℕ} (hq : q.Prime) (h : q < pr n) : q ∣ n * a (n - 1) := by
  by_contra hn
  exact h.not_ge (pr_le hq hn)

theorem next_spec {n : ℕ} (h : 2 ≤ n) :
    a n ∉ past n ∧ pr n ∣ a n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  have hq := (prime_info (show 2 ≤ k+2 by omega)).1.pos
  let p := pr (k+2)
  let y := (terms k).sum + 1
  have hu : p*y ∉ terms k := by
    intro h
    exact Nat.not_succ_le_self _ ((Nat.le_mul_of_pos_left y hq).trans
      (List.le_sum_of_mem h))
  have ht := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ p ∣ m})
    ⟨p*y, Nat.mul_pos hq (by simp [y]), hu, dvd_mul_right _ _⟩
  simp only [at_step, past, Nat.add_sub_cancel, List.mem_toFinset]
  have e : p = lpnd ((k+2) * (terms k).getLastD 0) := by
    simp [p, pr, at_prev]
  rw [show pr (k+2) = p by rfl]
  rw [e] at ht ⊢
  exact ht.2

theorem least {n m : ℕ} (h : 2 ≤ n) (hm : 0 < m) (hu : m ∉ past n)
    (hd : pr n ∣ m) : a n ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [at_step]
  simp only [past, Nat.add_sub_cancel, List.mem_toFinset] at hu
  rw [pr, show k + 2 - 1 = k + 1 by omega, at_prev] at hd
  exact Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧
    lpnd ((k+2)*(terms k).getLastD 0) ∣ x}) ⟨hm,hu,hd⟩

theorem past_step {n : ℕ} (hn : 2 ≤ n) :
    past (n+1) = insert (a n) (past n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [past, show k+2+1-2 = k+1 by omega, Nat.add_sub_cancel, terms, at_step]
  ext x
  simp [or_comm]

theorem past_mem {n m : ℕ} (hn : 2 ≤ n) :
    m ∈ past n ↔ ∃ i, 1 ≤ i ∧ i < n ∧ a i = m := by
  induction n,hn using Nat.le_induction with
  | base =>
    change m ∈ ({1} : Finset ℕ) ↔ _
    rw [mem_singleton]
    exact ⟨fun h ↦ ⟨1,by omega,by omega,by rw [h];rfl⟩,fun ⟨i,h1,h2,he⟩ ↦
      by rw [← he, show i = 1 by omega];rfl⟩
  | succ n hn ih =>
    rw [past_step hn, mem_insert, ih]
    exact ⟨fun h ↦ by
      rcases h with h | ⟨i,hi,hi',rfl⟩
      · exact ⟨n,by omega,by omega,h.symm⟩
      · exact ⟨i,hi,by omega,rfl⟩,
      fun ⟨i,hi,hi',he⟩ ↦ by
        rcases eq_or_lt_of_le (show i ≤ n by omega) with h|h
        · left; rw [← he,h]
        · exact .inr ⟨i,hi,h,he⟩⟩

theorem injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((next_spec (n:=j) (by omega)).1
      ((past_mem (by omega)).2 ⟨i,hi,h,he⟩))
  · exact h
  · exact False.elim ((next_spec (n:=i) (by omega)).1
      ((past_mem (by omega)).2 ⟨j,hj,h,he.symm⟩))

end
end Original369

end

/- Two-sided elementary sieve with explicit error. -/
section

open Finset OMA.S_oeis_a369272

namespace Original369

def smalls (p : ℕ) := (range p).filter Nat.Prime
def piP (s : Finset ℕ) := ∏ r ∈ s, r
def phiP (s : Finset ℕ) := ∏ r ∈ s, (r - 1)
def errP (s : Finset ℕ) := 2 ^ #s

theorem mem_smalls {p r : ℕ} : r ∈ smalls p ↔ r < p ∧ r.Prime := by
  simp [smalls]

theorem piP_pos {s : Finset ℕ} (hs : ∀ r ∈ s, Nat.Prime r) : 0 < piP s :=
  prod_pos fun r hr ↦ (hs r hr).pos

theorem piP_dvd {s : Finset ℕ} {n : ℕ} (hs : ∀ r ∈ s, Nat.Prime r)
    (hd : ∀ r ∈ s, r ∣ n) : piP s ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp [piP]
  | @insert r s hr ih =>
    rw [forall_mem_insert] at hs hd
    have cop : r.Coprime (piP s) := by
      refine Nat.Coprime.prod_right ?_
      exact fun t ht ↦ (Nat.coprime_primes hs.1 (hs.2 t ht)).2
        (fun he ↦ hr (he ▸ ht))
    rw [piP, prod_insert hr]
    exact cop.mul_dvd_of_dvd_of_dvd hd.1 (ih hs.2 hd.2)

def bag (s : Finset ℕ) (m n : ℕ) :=
  (Icc 1 n).filter fun x ↦ m*x ≤ n ∧ ∀ r ∈ s, ¬r ∣ x

theorem mem_bag {s : Finset ℕ} {m n x : ℕ} (hm : 0 < m) :
    x ∈ bag s m n ↔ 0 < x ∧ m*x ≤ n ∧ ∀ r ∈ s, ¬r ∣ x := by
  simp only [bag, mem_filter, mem_Icc]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun h ↦
    ⟨⟨h.1, (Nat.le_mul_of_pos_left x hm).trans h.2.1⟩, h.2⟩⟩

theorem split_bag {s : Finset ℕ} {r m n : ℕ} (hr : r.Prime) (hs : ∀ t ∈ s, Nat.Prime t)
    (h : r ∉ s) (hm : 0 < m) :
    #(bag (insert r s) m n) + #(bag s (m*r) n) = #(bag s m n) := by
  have left : bag (insert r s) m n = (bag s m n).filter (fun x ↦ ¬r ∣ x) := by
    ext x
    simp only [mem_filter, mem_bag hm, forall_mem_insert]
    tauto
  have right : #(bag s (m*r) n) = #((bag s m n).filter (fun x ↦ r ∣ x)) := by
    refine card_bij (fun x _ ↦ r*x) ?_ ?_ ?_
    · intro x hx
      rw [mem_bag (by exact Nat.mul_pos hm hr.pos)] at hx
      rw [mem_filter, mem_bag hm]
      refine ⟨⟨Nat.mul_pos hr.pos hx.1, by rw [← mul_assoc]; exact hx.2.1, ?_⟩,
        dvd_mul_right _ _⟩
      intro t ht hd
      rcases (hs t ht).dvd_mul.mp hd with hd | hd
      · exact h (((Nat.prime_dvd_prime_iff_eq (hs t ht) hr).mp hd) ▸ ht)
      · exact hx.2.2 t ht hd
    · exact fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hr.pos he
    · intro y hy
      rw [mem_filter, mem_bag hm] at hy
      obtain ⟨⟨hy,hmy,hcop⟩,z,rfl⟩ := hy
      refine ⟨z, (mem_bag (Nat.mul_pos hm hr.pos)).2 ⟨Nat.pos_of_mul_pos_left hy,
        by rw [mul_assoc]; exact hmy, ?_⟩,rfl⟩
      exact fun t ht hd ↦ hcop t ht (dvd_mul_of_dvd_right hd r)
  rw [left, right, add_comm, card_filter_add_card_filter_not]

theorem sieve (s : Finset ℕ) (m n : ℕ) (hm : 0 < m) (hs : ∀ r ∈ s, Nat.Prime r) :
    n * phiP s ≤ (#(bag s m n) + errP s) * m * piP s ∧
    #(bag s m n) * m * piP s ≤ n * phiP s + errP s * m * piP s := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have hb : bag ∅ m n = Icc 1 (n / m) := by
      ext x
      simp only [mem_bag hm, mem_Icc, Nat.le_div_iff_mul_le hm, mul_comm x m]
      simp; omega
    simp only [hb, Nat.card_Icc, Nat.add_sub_cancel, phiP, piP, errP, prod_empty,
      card_empty, pow_zero, mul_one]
    have h1 := Nat.div_mul_le_self n m
    have h2 := Nat.mod_lt n hm
    have h3 := Nat.mod_add_div n m
    rw [mul_comm m] at h3
    rw [add_mul, one_mul]
    omega
  | @insert r s hr ih =>
    rw [forall_mem_insert] at hs
    have h1 := ih m hm hs.2
    have h2 := ih (m*r) (Nat.mul_pos hm hs.1.pos) hs.2
    have he := split_bag (n:=n) hs.1 hs.2 hr hm
    have hphi : phiP (insert r s) = (r-1)*phiP s := prod_insert hr
    have hp : piP (insert r s) = r*piP s := prod_insert hr
    have hd : errP (insert r s) = 2 * errP s := by
      rw [errP, card_insert_of_notMem hr, pow_succ', errP]
    rw [hphi, hp, hd, Nat.mul_sub_right_distrib, one_mul, Nat.mul_sub_left_distrib]
    have hv : phiP s ≤ r * phiP s := Nat.le_mul_of_pos_left _ hs.1.pos
    have hv' := Nat.mul_le_mul_left n hv
    rw [← he] at h1
    constructor
    · rw [Nat.sub_le_iff_le_add]
      nlinarith only [Nat.mul_le_mul_left r h1.1, h2.2]
    · rw [← Nat.sub_add_comm (Nat.mul_le_mul_left n hv)]
      rw [Nat.le_sub_iff_add_le (le_trans hv' (Nat.le_add_right _ _))]
      nlinarith only [Nat.mul_le_mul_left r h1.2, h2.1]

end Original369

end

/- Counting large gates by splitting small prime factors. -/
section

open Finset OMA.S_oeis_a369272

namespace Original369

noncomputable section

def fires (p n : ℕ) := (Ico 2 n).filter fun i ↦ p ≤ pr i

theorem fires_mem {p n i : ℕ} :
    i ∈ fires p n ↔ 2 ≤ i ∧ i < n ∧ p ≤ pr i := by
  simp only [fires, mem_filter, mem_Ico, and_assoc]

theorem fire_step {n : ℕ} (p : ℕ) (hn : 2 ≤ n) :
    #(fires p (n + 1)) = #(fires p n) + if p ≤ pr n then 1 else 0 := by
  by_cases h : p ≤ pr n
  · have he : fires p (n+1) = insert n (fires p n) := by
      ext x
      rw [fires_mem, mem_insert, fires_mem]
      constructor
      · rintro ⟨h1,h2,h3⟩
        exact (eq_or_lt_of_le (Nat.le_of_lt_succ h2)).imp id fun e ↦ ⟨h1,e,h3⟩
      · rintro (rfl|⟨h1,h2,h3⟩)
        · exact ⟨hn, by omega,h⟩
        · exact ⟨h1,by omega,h3⟩
    rw [he, card_insert_of_notMem (by simp [fires_mem]), if_pos h]
  · have he : fires p (n+1) = fires p n := by
      ext x
      rw [fires_mem, fires_mem]
      by_cases he : x = n
      · simp [he,h]
      · have e : x < n+1 ↔ x < n := by omega
        rw [e]
    rw [he, if_neg h, add_zero]

theorem multi_count (f : ℕ → ℕ) (s : Finset ℕ) {d m : ℕ} (hd : 0 < d)
    (hf : Set.InjOn f s) (hh : ∀ x ∈ s, 0 < f x ∧ f x ≤ m ∧ d ∣ f x) :
    #s * d ≤ m := by
  rw [← Nat.le_div_iff_mul_le hd]
  have hle : #s ≤ #(Icc 1 (m / d)) := by
    apply card_le_card_of_injOn (fun x ↦ f x / d)
    · intro x hx
      obtain ⟨h,h',h''⟩ := hh x hx
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h h'') hd,
        Nat.div_le_div_right h'⟩
    · intro x hx y hy he
      apply hf hx hy
      change f x / d = f y / d at he
      rw [← Nat.div_mul_cancel (hh x hx).2.2, ← Nat.div_mul_cancel (hh y hy).2.2, he]
  simpa using hle

theorem some_fiber {s : Finset ℕ} {t : Finset (Finset ℕ)} {f : ℕ → Finset ℕ}
    (hs : 0 < #s) (ht : 0 < #t) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, #s ≤ #t * #(s.filter fun x ↦ f x = y) := by
  have he : #t • ((#s - 1) / #t) < (#s : ℕ) := by
    rw [smul_eq_mul, mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  obtain ⟨y,hy,h⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to hf he
  simp only [Nat.cast_id] at h
  rw [Nat.div_lt_iff_lt_mul ht] at h
  exact ⟨y,hy,by rw [mul_comm];omega⟩

theorem rare (n p : ℕ) (hbound : ∀ i, 1 ≤ i → i < n → 2 * a i ≤ 3 * n) :
    2 * #(fires p n)^2 * piP (smalls p) ≤ 3 * n^2 * (errP (smalls p))^2 := by
  let s := smalls p
  let F := fires p n
  let f := fun i : ℕ ↦ s.filter fun r ↦ r ∣ i
  have hs : ∀ r ∈ s, Nat.Prime r := fun r hr ↦ (mem_smalls.mp hr).2
  have hi : ∀ i ∈ F, f i ∈ s.powerset :=
    fun i _ ↦ mem_powerset.mpr (filter_subset _ _)
  have hc : #s.powerset = errP s := card_powerset s
  by_cases hf : #F = 0
  · change 2 * #F^2 * piP s ≤ _
    simp [hf]
  obtain ⟨y,hy,hy'⟩ := some_fiber (Nat.pos_of_ne_zero hf)
    (by rw [hc]; unfold errP; positivity) hi
  rw [hc] at hy'
  let G := F.filter fun i ↦ f i = y
  have hb : ∀ t ∈ y, Nat.Prime t := fun t ht ↦ hs t (mem_powerset.mp hy ht)
  have hc' : ∀ t ∈ s \ y, Nat.Prime t := fun t ht ↦ hs t (mem_sdiff.mp ht).1
  have h1 : #G * piP y ≤ n := by
    apply multi_count id G (piP_pos hb) (Set.injOn_id _)
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨hi1,hi2,_⟩ := fires_mem.mp h
    refine ⟨by simpa using (show 0 < i by omega),hi2.le,piP_dvd hb ?_⟩
    intro r hr
    rw [← h'] at hr
    exact (mem_filter.mp hr).2
  have h2 : #G * piP (s \ y) ≤ 3*n / 2 := by
    apply multi_count (fun i ↦ a (i-1)) G (piP_pos hc')
    · intro i hi j hj h
      have hi' := (fires_mem.mp (mem_filter.mp hi).1).1
      have hj' := (fires_mem.mp (mem_filter.mp hj).1).1
      have := injective (i:=i-1) (j:=j-1) (by omega) (by omega) h
      omega
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨hi1,hi2,hi3⟩ := fires_mem.mp h
    refine ⟨positive _ (by omega),by have := hbound (i-1) (by omega) (by omega); omega,
      piP_dvd hc' ?_⟩
    intro r hr
    obtain ⟨hr1,hr2⟩ := mem_sdiff.mp hr
    obtain ⟨hr3,hr4⟩ := mem_smalls.mp hr1
    refine (hr4.dvd_mul.mp (smaller hr4 (hr3.trans_le hi3))).resolve_left ?_
    intro hd
    exact hr2 (h' ▸ (show r ∈ f i from mem_filter.mpr ⟨hr1,hd⟩))
  have hxy : piP (s \ y) * piP y = piP s := prod_sdiff (mem_powerset.mp hy)
  have h2' : 2 * (#G * piP (s \ y)) ≤ 3*n := by omega
  have h3 : 2 * #G^2 * piP s ≤ 3*n^2 := by
    rw [← hxy]
    nlinarith only [Nat.mul_le_mul h2' h1]
  change 2 * #F^2 * piP s ≤ 3 * n^2 * (errP s)^2
  calc
    _ ≤ 2 * (errP s * #G)^2 * piP s := by gcongr
    _ = (2 * #G^2 * piP s) * (errP s)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

end
end Original369

end

/- An upper bound for the value selected at every large gate. -/
section

open Finset OMA.S_oeis_a369272
namespace Original369

theorem totient_gap {p : ℕ} (hp : p.Prime) (hn : 41 ≤ p) :
    5 * (errP (smalls p))^2 * piP (smalls p) * p^2 < (phiP (smalls p))^2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases eq_or_lt_of_le hn with he | he
    · subst p; decide +kernel
    have h41 : 41 ∈ smalls p := mem_smalls.mpr ⟨he, by decide⟩
    let q := (smalls p).max' ⟨41,h41⟩
    obtain ⟨hq,hqp⟩ := mem_smalls.mp (show q ∈ smalls p from max'_mem _ _)
    have h41q : 41 ≤ q := le_max' _ _ h41
    have h2 : p ≤ 2*q := by
      obtain ⟨r,hr,hqr,hrq⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
      by_contra! h
      exact hqr.not_ge (le_max' (smalls p) _ (mem_smalls.mpr ⟨by omega,hr⟩))
    have hs : smalls p = insert q (smalls q) := by
      ext x
      constructor
      · intro hx
        exact mem_insert.mpr ((eq_or_lt_of_le (le_max' (smalls p) x hx)).imp id
          (fun he ↦ mem_smalls.mpr ⟨he,(mem_smalls.mp hx).2⟩))
      · rw [mem_insert]
        rintro (rfl | hx)
        · exact mem_smalls.mpr ⟨hq,hqp⟩
        · exact mem_smalls.mpr ⟨(mem_smalls.mp hx).1.trans hq,(mem_smalls.mp hx).2⟩
    have hq' : q ∉ smalls q := by simp [mem_smalls]
    have he' : errP (smalls p) = 2 * errP (smalls q) := by
      rw [hs, errP, card_insert_of_notMem hq', pow_succ', errP]
    have hr : piP (smalls p) = q * piP (smalls q) := by rw [hs]; exact prod_insert hq'
    have ht : phiP (smalls p) = (q-1) * phiP (smalls q) := by rw [hs]; exact prod_insert hq'
    rw [he', hr, ht]
    have hsq : 16*q ≤ (q-1)^2 := by
      have : q = q-1 + 1 := by omega
      nlinarith [show 40 ≤ q-1 by omega]
    calc
      _ ≤ 5 * (2 * errP (smalls q))^2 * (q * piP (smalls q)) * (2*q)^2 := by gcongr
      _ = 16*q * (5 * (errP (smalls q))^2 * piP (smalls q) * q^2) := by ring
      _ < 16*q * (phiP (smalls q))^2 :=
          Nat.mul_lt_mul_of_pos_left (ih q hq hqp h41q) (by omega)
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ hsq

theorem two_sq (x y : ℕ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
  rcases le_total x y with h | h
  · have e : x+(y-x) = y := Nat.add_sub_of_le h
    nlinarith
  · have e : y+(x-y) = x := Nat.add_sub_of_le h
    nlinarith

theorem estimate {p P H t D n : ℕ} (hn : 0 < n) (_hP : 0 < P)
    (large : 5 * D^2 * P * p^2 < t^2)
    (prod : 2 * P ≤ 3 * n^2)
    (many : 2 * H^2 * P ≤ 3 * n^2 * D^2) :
    (H+D) * (8*p) * P < 9*n*t := by
  have h : (H+D)^2 * P ≤ 6 * n^2 * D^2 := by
    refine le_trans (Nat.mul_le_mul_right P (two_sq H D)) ?_
    nlinarith only [many, Nat.mul_le_mul_right (D^2) prod]
  have hsq : ((H+D)*(8*p)*P)^2 < (9*n*t)^2 := by
    calc
      _ = 64 * p^2 * P * ((H+D)^2 * P) := by ring
      _ ≤ 64 * p^2 * P * (6 * n^2 * D^2) := Nat.mul_le_mul_left _ h
      _ ≤ 81 * n^2 * (5 * D^2 * P * p^2) := by ring_nf; gcongr; norm_num
      _ < 81 * n^2 * t^2 := Nat.mul_lt_mul_of_pos_left large (by positivity)
      _ = _ := by ring
  exact lt_of_not_ge (fun hh ↦ hsq.not_ge (Nat.pow_le_pow_left hh 2))

noncomputable section

theorem no_bag {n p b : ℕ} (hn : 2 ≤ n) (hp : pr n = p) (hb : b ≤ p)
    (hi : 9*n < 8*a n) :
    #(bag (smalls b) (8*p) (9*n)) ≤ #(fires b n) := by
  have hpp := hp ▸ (prime_info hn).1
  have hpos := (show p.Prime from hpp).pos
  let S := bag (smalls b) (8*p) (9*n)
  have ex : ∀ k ∈ S, ∃ i, i ∈ fires b n ∧ a i = p*k := by
    intro k hk
    obtain ⟨hk',hk'',hcop⟩ := (mem_bag (by positivity : 0 < 8*p)).mp hk
    have hlt : p*k < a n := by rw [mul_assoc] at hk''; omega
    have hmem : p*k ∈ past n := by
      by_contra hu
      exact hlt.not_ge (least hn (Nat.mul_pos hpos hk') hu (hp ▸ dvd_mul_right p k))
    obtain ⟨i, hi1, hi2, ha⟩ := (past_mem hn).mp hmem
    have h2 : 2 ≤ i := by
      by_contra! hh
      rw [show i=1 by omega, show a 1=1 by rfl] at ha
      have := Nat.le_mul_of_pos_right p hk'
      have := (show p.Prime from hpp).two_le
      omega
    refine ⟨i,fires_mem.mpr ⟨h2,hi2,?_⟩,ha⟩
    by_contra! hl
    have hd := (next_spec h2).2
    rw [ha] at hd
    have hr := (prime_info h2).1
    rcases hr.dvd_mul.mp hd with hd | hd
    · have := (Nat.prime_dvd_prime_iff_eq hr hpp).mp hd; omega
    · exact hcop _ (mem_smalls.mpr ⟨hl,hr⟩) hd
  choose! f hf using ex
  apply card_le_card_of_injOn f
  · exact fun k hk ↦ (hf k hk).1
  · intro k hk l hl he
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← (hf k hk).2, ← (hf l hl).2, he]

theorem high_small {n : ℕ} (hn : 50001 ≤ n) (hp : 13 ≤ pr n)
    (hbound : ∀ i, 1 ≤ i → i < n → 2 * a i ≤ 3*n)
    (h13 : 120 * #(fires 13 n) ≤ n) (h17 : 175 * (#(fires 17 n) + 64) ≤ n) :
    8*a n ≤ 9*n := by
  set p := pr n with he
  have h2 : 2 ≤ n := by omega
  have hpp : p.Prime := (prime_info h2).1
  by_contra! hi
  have hs (b : ℕ) (hb : b ≤ p) :
      9*n * phiP (smalls b) ≤ (#(fires b n) + errP (smalls b)) * (8*p) * piP (smalls b) := by
    refine le_trans (sieve (smalls b) (8*p) (9*n) (by have := hpp.pos; positivity)
      (fun _ h ↦ (mem_smalls.mp h).2)).1 ?_
    have hu := no_bag h2 he.symm hb hi
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu _))
  by_cases hl : 41 ≤ p
  · have hpr : 2 * piP (smalls p) ≤ 3*n^2 := by
      have hd : piP (smalls p) ∣ n * a (n-1) := by
        apply piP_dvd (fun t ht ↦ (mem_smalls.mp ht).2)
        exact fun t ht ↦ smaller (mem_smalls.mp ht).2 (mem_smalls.mp ht).1
      have h0 := Nat.le_of_dvd (Nat.mul_pos (by omega)
        (positive _ (by omega : 0 < n-1))) hd
      nlinarith only [h0, Nat.mul_le_mul_left n (hbound (n-1) (by omega) (by omega))]
    exact (estimate (p:=p) (by omega : 0<n) (piP_pos fun _ h ↦ (mem_smalls.mp h).2)
      (totient_gap hpp hl) hpr (rare n p hbound)).not_ge (hs p le_rfl)
  have hcases : p = 13 ∨ (17 ≤ p ∧ p ≤ 37) := by
    have : ∀ j < 41, Nat.Prime j → 13 ≤ j → j = 13 ∨ (17 ≤ j ∧ j ≤ 37) := by decide
    exact this p (by omega) hpp hp
  rcases hcases with he'|⟨hle,hge⟩
  · have h := hs 13 hp
    rw [show phiP (smalls 13) = 480 by decide +kernel,
      show errP (smalls 13) = 32 by decide +kernel,
      show piP (smalls 13) = 2310 by decide +kernel, he'] at h
    omega
  · have h := hs 17 hle
    rw [show phiP (smalls 17) = 5760 by decide +kernel,
      show errP (smalls 17) = 64 by decide +kernel,
      show piP (smalls 17) = 30030 by decide +kernel] at h
    have hm := Nat.mul_le_mul_right 30030 (Nat.mul_le_mul_left (#(fires 17 n)+64)
      (Nat.mul_le_mul_left 8 hge))
    omega

end
end Original369

end

/- Reduced transition on five frontiers. -/
section

namespace Wheel369

/-- Before index n, the five entries are the last multiples chosen using each
small prime. The value 1 in z stands for a preceding term coprime to 2310.
Zero signals failure, including any exhaustion of a bounded search. -/
structure W where
  n : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  z : ℕ
  h : ℕ
  j : ℕ
  deriving Repr, DecidableEq

def dv (x p : ℕ) : Bool := Nat.beq (Nat.mod x p) 0
def cut (x p f : ℕ) : Bool := Nat.ble x f && dv x p

def seek (skip : ℕ → Bool) (p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => match skip x with
    | false => x
    | true => seek skip p (Nat.add x p) m

def gtest (b c d x : ℕ) : Bool := cut x 3 b || cut x 5 c || cut x 7 d
def htest (a e x : ℕ) : Bool := dv x 3 || dv x 5 || dv x 7 || cut x 2 a || cut x 11 e

inductive Gate
  | f2 | f3 | f5 | f7 | f11 | big
  deriving Repr, DecidableEq

def scan (v : ℕ) : Gate :=
  match dv v 2 with
  | false => .f2
  | true => match dv v 3 with
    | false => .f3
    | true => match dv v 5 with
      | false => .f5
      | true => match dv v 7 with
        | false => .f7
        | true => match dv v 11 with
          | false => .f11
          | true => .big

def step (s : W) : W :=
  let v := Nat.mul s.n s.z
  let n := Nat.add s.n 1
  let g := gtest s.b s.c s.d
  let h := htest s.a s.e
  match scan v with
  | .f2 =>
    let y := seek h 2 (Nat.add s.a 2) 16
    ⟨n,y,s.b,s.c,s.d,s.e,y,s.h,s.j⟩
  | .f3 =>
    let y := seek g 3 (Nat.add s.b 3) 16
    ⟨n,s.a,y,s.c,s.d,s.e,y,s.h,s.j⟩
  | .f5 =>
    let y := seek g 5 (Nat.add s.c 5) 16
    ⟨n,s.a,s.b,y,s.d,s.e,y,s.h,s.j⟩
  | .f7 =>
    let y := seek g 7 (Nat.add s.d 7) 16
    ⟨n,s.a,s.b,s.c,y,s.e,y,s.h,s.j⟩
  | .f11 =>
    let y := seek h 11 (Nat.add s.e 11) 16
    ⟨n,s.a,s.b,s.c,s.d,y,y,s.h,s.j⟩
  | .big =>
    let y := match Nat.ble s.z 1 with
      | true => 0
      | false => 1
    let j := match dv v 13 with
      | true => Nat.add s.j 1
      | false => s.j
    ⟨n,s.a,s.b,s.c,s.d,s.e,y,Nat.add s.h 1,j⟩

def run (s : W) : ℕ → W
  | 0 => s
  | k + 1 => run (step s) k

def weq (s t : W) : Bool :=
  Nat.beq s.n t.n && Nat.beq s.a t.a && Nat.beq s.b t.b && Nat.beq s.c t.c &&
  Nat.beq s.d t.d && Nat.beq s.e t.e && Nat.beq s.z t.z &&
  Nat.beq s.h t.h && Nat.beq s.j t.j

def first : W := ⟨50001,59936,63873,63890,63847,60016,63847,376,60⟩
def second : W := ⟨2217600,2659064,2834544,2834655,2834524,2659063,2834655,15786,2332⟩
def third : W := ⟨3236310,3878744,4137384,4137495,4137364,3878743,4137495,23112,3376⟩

end Wheel369

end

/- Extending endpoint checks to every intermediate step. -/
section

namespace Wheel369

theorem weq_iff {s t : W} : weq s t = true ↔ s = t := by
  cases s
  cases t
  simp [weq, Nat.beq_eq, and_assoc]

theorem seek_ge {g : ℕ → Bool} {p x k : ℕ} (h : 0 < seek g p x k) :
    x ≤ seek g p x k := by
  induction k generalizing x with
  | zero => simp [seek] at h
  | succ k ih =>
    rw [seek] at *
    cases e : g x <;> simp only [e] at *
    · exact le_rfl
    · exact le_trans (Nat.le_add_right x p) (ih h)

theorem step_n (s : W) : (step s).n = s.n + 1 := by
  cases he : scan (Nat.mul s.n s.z) <;> simp only [step, he, Nat.add_eq]

theorem step_live {s : W} (h : 0 < (step s).z) : 0 < s.z := by
  by_contra! h'
  have hz : s.z = 0 := by omega
  simp [step, hz, Nat.mul_eq, scan, dv] at h

def Inc (s t : W) : Prop :=
  s.a ≤ t.a ∧ s.b ≤ t.b ∧ s.c ≤ t.c ∧ s.d ≤ t.d ∧ s.e ≤ t.e ∧ s.h ≤ t.h ∧ s.j ≤ t.j

theorem inc_refl (s : W) : Inc s s := by simp [Inc]

theorem Inc.trans {s t u : W} (h : Inc s t) (j : Inc t u) : Inc s u := by
  unfold Inc at *
  omega

theorem step_inc {s : W} (h : 0 < (step s).z) : Inc s (step s) := by
  cases he : scan (Nat.mul s.n s.z) <;>
    simp only [step, he, Inc, Nat.le_refl, true_and, and_true] at h ⊢
  all_goals first
    | exact le_trans (Nat.le_add_right _ _) (seek_ge h)
    | split <;> simp [Nat.add_eq]

theorem run_add (s : W) (i j : ℕ) : run s (i + j) = run (run s i) j := by
  induction i generalizing s with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add, run, run, ih]

theorem run_n (s : W) (k : ℕ) : (run s k).n = s.n + k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [run, ih, step_n]; omega

theorem run_mono {s : W} {k : ℕ} (h : 0 < (run s k).z) :
    0 < s.z ∧ Inc s (run s k) := by
  induction k generalizing s with
  | zero => exact ⟨h, inc_refl s⟩
  | succ k ih =>
    rw [run] at *
    obtain ⟨hz, hm⟩ := ih h
    exact ⟨step_live hz, (step_inc hz).trans hm⟩

def Room (s t : W) : Prop :=
  9 * t.n < 8 * s.a ∧ 9 * t.n < 8 * s.e ∧
  t.a < s.b ∧ t.a < s.c ∧ t.a < s.d ∧ t.e < s.b ∧ t.e < s.c ∧ t.e < s.d ∧
  2 * t.b + 3 ≤ 3 * s.n ∧ 2 * t.c + 3 ≤ 3 * s.n ∧ 2 * t.d + 3 ≤ 3 * s.n ∧
  120 * t.h ≤ s.n ∧ 175 * (t.j + 64) ≤ s.n

instance (s t : W) : Decidable (Room s t) := by unfold Room; infer_instance

def Valid (s : W) := 0 < s.z ∧ Room s s

def Path (s t : W) : Prop :=
  s.n ≤ t.n ∧ run s (t.n - s.n) = t ∧
    ∀ k ≤ t.n - s.n, Valid (run s k)

theorem part {s t : W} (h : weq (run s (t.n - s.n)) t = true)
    (hl : 0 < t.z) (b : Room s t) : Path s t := by
  have he := weq_iff.mp h
  have hn := run_n s (t.n - s.n)
  rw [he] at hn
  refine ⟨by omega, he, ?_⟩
  intro k hk
  have hf : run (run s k) (t.n - s.n - k) = t := by
    rw [← run_add, Nat.add_sub_of_le hk, he]
  have hr := run_mono (s := run s k) (k := t.n - s.n - k) (by rwa [hf])
  rw [hf] at hr
  have hr' := (run_mono hr.1).2
  have hnk := run_n s k
  have hl' := hr.2
  refine ⟨hr.1, ?_⟩
  unfold Room at *
  unfold Inc at hr' hl'
  omega

theorem Path.join {s t u : W} (h : Path s t) (g : Path t u) : Path s u := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨d, e, f⟩ := g
  refine ⟨by omega, ?_, ?_⟩
  · rw [show u.n - s.n = t.n - s.n + (u.n - t.n) by omega, run_add, b, e]
  · intro k hk
    by_cases l : k ≤ t.n - s.n
    · exact c k l
    rw [show k = t.n - s.n + (k - (t.n - s.n)) by omega, run_add, b]
    apply f
    omega

end Wheel369

end

/- Correctness of a bounded search and its divisibility tests. -/
section

open OMA.S_oeis_a369272 Original369

namespace Wheel369

theorem dv_iff {x p : ℕ} : dv x p = true ↔ p ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]
  exact Iff.of_eq Nat.beq_eq

theorem cut_iff {x p f : ℕ} : cut x p f = true ↔ x ≤ f ∧ p ∣ x := by
  rw [cut, Bool.and_eq_true, Nat.ble_eq, dv_iff]

theorem seek_ok {g : ℕ → Bool} {p x k : ℕ} (hy : 0 < seek g p x k) (hx : p ∣ x) :
    x ≤ seek g p x k ∧ p ∣ seek g p x k ∧ g (seek g p x k) = false ∧
      ∀ u, x ≤ u → u < seek g p x k → p ∣ u → g u = true := by
  induction k generalizing x with
  | zero => simp [seek] at hy
  | succ k ih =>
    rw [seek] at *
    cases hg : g x <;> simp only [hg] at hy ⊢
    · exact ⟨le_rfl,hx,trivial,fun _ h h' _ ↦ False.elim (h'.not_ge h)⟩
    obtain ⟨hl,hd,hg',hu⟩ := ih hy (dvd_add hx (dvd_refl p))
    refine ⟨le_trans (Nat.le_add_right _ _) hl,hd,hg',?_⟩
    intro u h h' hdiv
    rcases eq_or_lt_of_le h with rfl | h
    · exact hg
    have hle := Nat.le_of_dvd (by omega : 0 < u-x) (Nat.dvd_sub hdiv hx)
    exact hu u (by rw [Nat.add_eq]; omega) h' hdiv

theorem pick {g : ℕ → Bool} {p f k n y : ℕ}
    (hn : 2 ≤ n) (hp : pr n = p) (hd : p ∣ f)
    (he : y = seek g p (f+p) k) (hy : 0 < y)
    (hfull : ∀ x, 0 < x → p ∣ x → x ≤ f → x ∈ past n)
    (htest : ∀ x, p ∣ x → f < x → x ≤ y → (g x = true ↔ x ∈ past n)) :
    a n = y := by
  subst y
  have hpp : Nat.Prime p := hp ▸ (prime_info hn).1
  obtain ⟨hl,hd',hg,hu⟩ := seek_ok hy (dvd_add hd (dvd_refl p))
  have hle : f < seek g p (f+p) k :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right hpp.pos) hl
  have hny : seek g p (f+p) k ∉ past n :=
    fun h ↦ Bool.false_ne_true (hg.symm.trans ((htest _ hd' hle le_rfl).2 h))
  have hna := least hn hy hny (hp.symm ▸ hd')
  refine le_antisymm hna (le_of_not_gt fun h ↦ ?_)
  have ha : p ∣ a n := hp ▸ (next_spec hn).2
  have hf : f < a n := lt_of_not_ge fun hh ↦
    (next_spec hn).1 (hfull _ (positive n (by omega)) ha hh)
  have hle' := Nat.le_of_dvd (by omega : 0 < a n - f) (Nat.dvd_sub ha hd)
  exact (next_spec hn).1 ((htest _ ha hf hna).1 (hu _ (by omega) h ha))

theorem updated {n p y x : ℕ} (hn : 2 ≤ n) (hp : pr n = p) (he : a n = y)
    (hx : 0 < x) :
    x ∈ past (n+1) ↔ x ∈ past n ∨ (x ≤ y ∧ p ∣ x) := by
  rw [past_step hn, Finset.mem_insert]
  constructor
  · rintro (rfl|h)
    · exact .inr ⟨he.le,hp ▸ (next_spec hn).2⟩
    · exact .inl h
  · rintro (h|⟨h,h'⟩)
    · exact .inr h
    by_cases h0 : x ∈ past n
    · exact .inr h0
    exact .inl (by have := least hn hx h0 (hp.symm ▸ h'); omega)

def Small (x : ℕ) : Prop := 2 ∣ x ∨ 3 ∣ x ∨ 5 ∣ x ∨ 7 ∣ x ∨ 11 ∣ x

def Pattern (n z : ℕ) : Prop := z = a (n-1) ∨ (z = 1 ∧ ¬ Small (a (n-1)))

theorem scan_spec {n z : ℕ} (hn : 2 ≤ n) (hz : Pattern n z) :
    match scan (Nat.mul n z) with
    | .f2 => pr n = 2
    | .f3 => pr n = 3
    | .f5 => pr n = 5
    | .f7 => pr n = 7
    | .f11 => pr n = 11
    | .big => 13 ≤ pr n := by
  have eq (p : ℕ) (hp : p.Prime) (ht : p ≤ 11) :
      dv (Nat.mul n z) p = true ↔ p ∣ n*a (n-1) := by
    rw [dv_iff, Nat.mul_eq]
    rcases hz with rfl|⟨rfl,h⟩
    · simp
    rw [mul_one, hp.dvd_mul]
    have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      exact (by decide : ∀ r < 12, Nat.Prime r →
        r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11) p (by omega) hp
    rcases this with rfl|rfl|rfl|rfl|rfl <;> unfold Small at h <;> tauto
  have info := prime_info hn
  have alt : pr n = 2 ∨ pr n = 3 ∨ pr n = 5 ∨ pr n = 7 ∨ pr n = 11 ∨ 13 ≤ pr n := by
    by_cases h : 13 ≤ pr n
    · tauto
    have h' : ∀ r < 13, Nat.Prime r →
        r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ 13 ≤ r := by decide
    exact h' _ (by omega) info.1
  have f (p : ℕ) (hp : p.Prime) (ht : p ≤ 11) :
      (dv (Nat.mul n z) p = false → pr n ≤ p) ∧
      (dv (Nat.mul n z) p = true → pr n ≠ p) := by
    constructor
    · intro h
      apply pr_le hp
      rw [← eq p hp ht, h]
      simp
    · intro h he
      apply info.2
      rw [he]
      exact (eq p hp ht).mp h
  have h2 := f 2 (by decide) (by decide)
  have h3 := f 3 (by decide) (by decide)
  have h5 := f 5 (by decide) (by decide)
  have h7 := f 7 (by decide) (by decide)
  have h11 := f 11 (by decide) (by decide)
  unfold scan
  split
  all_goals grind

end Wheel369

end

/- Exact transitions for the initial segment. -/
section

open Original369 OMA.S_oeis_a369272
namespace Wheel369
namespace Start

structure E where
  n : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  i : ℕ
  z : ℕ
  h : ℕ
  j : ℕ
  deriving Repr, DecidableEq

def mark (s : E) (x : ℕ) : Bool :=
  cut x 2 s.a || cut x 3 s.b || cut x 5 s.c ||
  cut x 7 s.d || cut x 11 s.e || cut x 13 s.f ||
  cut x 17 s.g || cut x 19 s.i
def which (v : ℕ) : ℕ :=
  match scan v with
  | .f2 => 2
  | .f3 => 3
  | .f5 => 5
  | .f7 => 7
  | .f11 => 11
  | .big => match dv v 13 with
    | false => 13
    | true => match dv v 17 with
      | false => 17
      | true => match dv v 19 with
        | false => 19
        | true => 0

def front (s : E) (p : ℕ) : ℕ :=
  match p with
  | 2 => s.a
  | 3 => s.b
  | 5 => s.c
  | 7 => s.d
  | 11 => s.e
  | 13 => s.f
  | 17 => s.g
  | 19 => s.i
  | _ => 0

def put (s : E) (p y : ℕ) : E :=
  let t := Nat.add s.n 1
  match p with
  | 2 => ⟨t,y,s.b,s.c,s.d,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 3 => ⟨t,s.a,y,s.c,s.d,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 5 => ⟨t,s.a,s.b,y,s.d,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 7 => ⟨t,s.a,s.b,s.c,y,s.e,s.f,s.g,s.i,y,s.h,s.j⟩
  | 11 => ⟨t,s.a,s.b,s.c,s.d,y,s.f,s.g,s.i,y,s.h,s.j⟩
  | 13 => ⟨t,s.a,s.b,s.c,s.d,s.e,y,s.g,s.i,y,Nat.add s.h 1,s.j⟩
  | 17 => ⟨t,s.a,s.b,s.c,s.d,s.e,s.f,y,s.i,y,Nat.add s.h 1,Nat.add s.j 1⟩
  | 19 => ⟨t,s.a,s.b,s.c,s.d,s.e,s.f,s.g,y,y,Nat.add s.h 1,Nat.add s.j 1⟩
  | _ => { s with n := t, z := 0 }

def advance (s : E) : E :=
  let p := which (Nat.mul s.n s.z)
  put s p (seek (mark s) p (Nat.add (front s p) p) 64)

def moves (s : E) : ℕ → E
  | 0 => s
  | k+1 => moves (advance s) k

def eqb (s t : E) : Bool :=
  Nat.beq s.n t.n && Nat.beq s.a t.a && Nat.beq s.b t.b &&
  Nat.beq s.c t.c && Nat.beq s.d t.d && Nat.beq s.e t.e &&
  Nat.beq s.f t.f && Nat.beq s.g t.g && Nat.beq s.i t.i &&
  Nat.beq s.z t.z && Nat.beq s.h t.h && Nat.beq s.j t.j
def init : E := ⟨2,0,0,0,0,0,0,0,0,1,0,0⟩
def last : E := ⟨50001,59936,63873,63890,63847,60016,19513,4607,779,63847,376,60⟩
theorem eqb_iff {s t : E} : eqb s t = true ↔ s = t := by
  cases s
  cases t
  simp [eqb, Nat.beq_eq, and_assoc]

theorem moves_add (s : E) (i j : ℕ) :
    moves s (i+j) = moves (moves s i) j := by
  induction i generalizing s with
  | zero => simp [moves]
  | succ i ih => rw [Nat.succ_add, moves, moves, ih]

end Start
end Wheel369

end

/- Verify independent stretches at once, with exact natural-number operations.
   All the checkpoint equalities below are reduced by the Lean kernel.
   The digit lemmas prove that carries cannot pass between stretches. -/
namespace Wheel369
namespace Batch

def Q : ℕ := 8388608
def D : ℕ := 70368744177664

def spike (u x : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land x (Nat.mul u Q)) 23

def le (u x y : ℕ) : ℕ :=
  spike u (Nat.add (Nat.add (Nat.xor x (Nat.mul u 8388607)) u) y)

def flip (u x : ℕ) : ℕ := Nat.xor u x
def pickV (b x y : ℕ) : ℕ :=
  Nat.xor y (Nat.land (Nat.mul b 70368744177663) (Nat.xor x y))

def miss (u x k c : ℕ) : ℕ :=
  spike u (Nat.add (Nat.land (Nat.mul x k) (Nat.mul u 8388607)) (Nat.mul u c))
def m2 (u x : ℕ) : ℕ := Nat.land u x
def m3 (u x : ℕ) : ℕ := miss u x 2796203 5592405
def m5 (u x : ℕ) : ℕ := miss u x 5033165 6710886
def m7 (u x : ℕ) : ℕ := miss u x 5991863 7190235
def m11 (u x : ℕ) : ℕ := miss u x 3050403 7626007
def m13 (u x : ℕ) : ℕ := miss u x 7098053 7743330

def blocked (u : ℕ) (s : W) (l x : ℕ) : ℕ :=
  let v3 := Nat.land (flip u (m3 u x)) (Nat.lor l (le u x s.b))
  let v5 := Nat.land (flip u (m5 u x)) (Nat.lor l (le u x s.c))
  let v7 := Nat.land (flip u (m7 u x)) (Nat.lor l (le u x s.d))
  let v2 := Nat.land (flip u (m2 u x)) (le u x s.a)
  let v11 := Nat.land (flip u (m11 u x)) (le u x s.e)
  Nat.lor (Nat.lor v3 (Nat.lor v5 v7)) (Nat.land l (Nat.lor v2 v11))

def findV (bad : ℕ → ℕ) (p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let b := bad x
    match Nat.beq b 0 with
    | true => x
    | false => findV bad p (Nat.add x (pickV b p 0)) k

structure Masks where
  f2 : ℕ
  f3 : ℕ
  f5 : ℕ
  f7 : ℕ
  f11 : ℕ
  big : ℕ

def masks (u : ℕ) (s : W) : Masks :=
  let f2 := Nat.land (m2 u s.n) (m2 u s.z)
  let g2 := flip u f2
  let f3 := Nat.land g2 (Nat.land (m3 u s.n) (m3 u s.z))
  let g3 := Nat.xor g2 f3
  let f5 := Nat.land g3 (Nat.land (m5 u s.n) (m5 u s.z))
  let g5 := Nat.xor g3 f5
  let f7 := Nat.land g5 (Nat.land (m7 u s.n) (m7 u s.z))
  let g7 := Nat.xor g5 f7
  let f11 := Nat.land g7 (Nat.land (m11 u s.n) (m11 u s.z))
  let big := Nat.xor g7 f11
  ⟨f2,f3,f5,f7,f11,big⟩

def groupV (m : Masks) : ℕ := Nat.lor m.f2 m.f11

def strideV (u : ℕ) (m : Masks) : ℕ :=
  pickV m.f2 (Nat.mul u 2) (pickV m.f3 (Nat.mul u 3) (pickV m.f5 (Nat.mul u 5)
    (pickV m.f7 (Nat.mul u 7) (pickV m.f11 (Nat.mul u 11) 0))))

def baseV (s : W) (m : Masks) : ℕ :=
  pickV m.f2 s.a (pickV m.f3 s.b (pickV m.f5 s.c (pickV m.f7 s.d s.e)))

def nextV (u : ℕ) (s : W) (m : Masks) : ℕ :=
  let p := strideV u m
  findV (blocked u s (groupV m)) p (Nat.add (baseV s m) p) 16

def updateV (u : ℕ) (s : W) (m : Masks) (y : ℕ) : W :=
  let j := Nat.land m.big (flip u (Nat.land (m13 u s.n) (m13 u s.z)))
  ⟨Nat.add s.n u,pickV m.f2 y s.a,pickV m.f3 y s.b,pickV m.f5 y s.c,pickV m.f7 y s.d,
    pickV m.f11 y s.e,pickV m.big (flip u (le u s.z u)) y,Nat.add s.h m.big,Nat.add s.j j⟩

def vstep (u : ℕ) (s : W) : W :=
  let m := masks u s
  updateV u s m (nextV u s m)

def vrun (u : ℕ) (s : W) : ℕ → W
  | 0 => s
  | k + 1 => vrun u (vstep u s) k

end Batch
end Wheel369

namespace Wheel369.Batch

/- A lane has 46 bits. Its ordinary data occupy the low 23, leaving space
   for a comparison bit or the product by an inverse modulo 2^23. -/

def atD (i x : ℕ) : ℕ := x / 2^(46*i) % D

def UnitV (l u : ℕ) : Prop := ∀ i < l, atD i u = 1
def Tiny (l x : ℕ) : Prop := ∀ i < l, atD i x < Q
def Flags (l x : ℕ) (f : ℕ → Bool) : Prop := ∀ i < l, atD i x = (f i).toNat

variable {i l u x y r : ℕ} {f g : ℕ → Bool}

theorem dlim (i x : ℕ) : atD i x < D := Nat.mod_lt _ (by decide)

theorem dz (i : ℕ) : atD i 0 = 0 := by simp [atD]

theorem d0 (x : ℕ) : atD 0 x = x % D := by simp [atD]

theorem ds (i x : ℕ) : atD (i+1) x = atD i (x/D) := by
  unfold atD
  rw [Nat.div_div_eq_div_mul, mul_add, mul_one, pow_add, mul_comm (2^(46*i))]
  rfl

theorem da (i x y : ℕ) : atD i (Nat.land x y) = atD i x &&& atD i y := by
  unfold atD
  change (x &&& y) / 2^(46*i) % 2^46 = _
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rfl

theorem dor (i x y : ℕ) : atD i (Nat.lor x y) = atD i x ||| atD i y := by
  unfold atD
  change (x ||| y) / 2^(46*i) % 2^46 = _
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow]
  rfl

theorem dx (i x y : ℕ) : atD i (Nat.xor x y) = atD i x ^^^ atD i y := by
  unfold atD
  change (x ^^^ y) / 2^(46*i) % 2^46 = _
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
  rfl

theorem dadd (hi : i < l) (h : ∀ j < l, atD j x + atD j y < D) :
    atD i (Nat.add x y) = atD i x + atD i y := by
  rw [Nat.add_eq]
  induction i generalizing l x y with
  | zero =>
    specialize h 0 hi
    rw [d0, d0] at h
    rw [d0, d0, d0, Nat.add_mod, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have hd : (x+y)/D = x/D + y/D := by
      have h0 := h 0 (by omega)
      rw [d0, d0] at h0
      unfold D at *
      omega
    rw [ds, ds, ds, hd]
    exact ih (l:=l-1) (by omega) fun j hj ↦ by
      rw [← ds, ← ds]
      exact h _ (by omega)

theorem dmul (hi : i < l) (h : ∀ j < l, atD j x * r < D) :
    atD i (Nat.mul x r) = atD i x * r := by
  rw [Nat.mul_eq]
  induction i generalizing l x with
  | zero =>
    specialize h 0 hi
    rw [d0] at h
    rw [d0, d0, ← Nat.mod_mul_mod, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have hd : (x*r)/D = x/D*r := by
      have h0 := h 0 (by omega)
      rw [d0] at h0
      calc
        _ = (x%D*r + D*(x/D*r))/D := by
          rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h0,zero_add]
    rw [ds, ds, hd]
    exact ih (l:=l-1) (by omega) fun j hj ↦ by
      rw [← ds]
      exact h _ (by omega)

theorem dscale (hu : UnitV l u) (hi : i < l) (hr : r < D) :
    atD i (Nat.mul u r) = r := by
  rw [dmul hi (fun j hj ↦ by rw [hu j hj,one_mul]; exact hr),hu i hi,one_mul]

theorem spike_eq (hu : UnitV l u) (hi : i < l) (x : ℕ) :
    atD i (spike u x) = atD i x / Q % 2 := by
  have e : Nat.mul u Q = u <<< 23 := by rw [Nat.shiftLeft_eq,Nat.mul_eq]; rfl
  unfold spike
  rw [e,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib,
      Nat.shiftLeft_shiftRight]
  rw [← Nat.land_eq,da,hu i hi,Nat.and_one_is_mod]
  rw [Nat.shiftRight_eq_div_pow]
  unfold atD
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ D),Nat.div_div_eq_div_mul,mul_comm (2^23),
      ← Nat.div_div_eq_div_mul]
  change _ / Q % 2 = _
  unfold Q D
  omega

theorem low_xor {v : ℕ} (hv : v < Q) : v ^^^ 8388607 = 8388607-v := by
  change v ^^^ (2^23-1) = 2^23-1-v
  rw [Nat.sub_sub,add_comm 1]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_succ hv]
  by_cases hj : j < 23
  · simp [hj]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show v < 2^23 from hv) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 23 ≤ j by omega)))]
    simp [hj]

theorem Flags.andV (hx : Flags l x f) (hy : Flags l y g) :
    Flags l (Nat.land x y) (fun i ↦ f i && g i) := by
  intro i hi
  rw [da,hx i hi,hy i hi]
  dsimp only
  cases f i <;> cases g i <;> rfl

theorem Flags.orV (hx : Flags l x f) (hy : Flags l y g) :
    Flags l (Nat.lor x y) (fun i ↦ f i || g i) := by
  intro i hi
  rw [dor,hx i hi,hy i hi]
  dsimp only
  cases f i <;> cases g i <;> rfl

theorem Flags.xorV (hx : Flags l x f) (hy : Flags l y g) :
    Flags l (Nat.xor x y) (fun i ↦ f i ^^ g i) := by
  intro i hi
  rw [dx,hx i hi,hy i hi]
  dsimp only
  cases f i <;> cases g i <;> rfl

theorem Flags.inv (hx : Flags l x f) (hu : UnitV l u) :
    Flags l (flip u x) (fun i ↦ !(f i)) := by
  intro i hi
  rw [flip,dx,hu i hi,hx i hi]
  dsimp only
  cases f i <;> rfl

theorem selectV (hr : Flags l r f) (hi : i < l) (x y : ℕ) :
    atD i (pickV r x y) = cond (f i) (atD i x) (atD i y) := by
  unfold pickV
  have hh : ∀ j < l, atD j r * 70368744177663 < D := by
    intro j hj
    rw [hr j hj]
    cases f j <;> decide
  rw [dx, da, dmul hi hh, dx, hr i hi]
  cases f i
  · simp
  · simp only [Bool.toNat_true,one_mul,cond_true]
    change _ ^^^ ((2^46-1) &&& _) = _
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt
      (show atD i x ^^^ atD i y < 2^46 by rw [← dx]; exact dlim i _)]
    rw [Nat.xor_comm (atD i x), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

end Wheel369.Batch

namespace Wheel369.Batch
variable {i l u x y p k c : ℕ}

theorem le_ok (hu : UnitV l u) (hx : Tiny l x) (hy : Tiny l y) :
    Flags l (le u x y) (fun i ↦ Nat.ble (atD i x) (atD i y)) := by
  have a : ∀ j < l, atD j (Nat.add (Nat.xor x (Nat.mul u 8388607)) u) =
      8388607 - atD j x + 1 := by
    intro i hi
    rw [dadd hi,dx,dscale hu hi (by decide),low_xor (hx i hi),hu i hi]
    intro j hj
    rw [dx,dscale hu hj (by decide),low_xor (hx j hj),hu j hj]
    unfold D
    omega
  intro i hi
  rw [le, spike_eq hu hi, dadd hi, a i hi]
  · have h := hx i hi
    have g := hy i hi
    dsimp only
    unfold Q at *
    by_cases e : atD i x ≤ atD i y
    · rw [Nat.ble_eq_true_of_le e, Bool.toNat_true]
      omega
    · have he : Nat.ble (atD i x) (atD i y) = false := Bool.eq_false_iff.mpr (fun t ↦ e (Nat.le_of_ble_eq_true t))
      rw [he,Bool.toNat_false]
      omega
  intro j hj
  rw [a j hj]
  have g := hy j hj
  unfold Q D at *
  omega

/- Multiplication by the inverse modulo Q maps the multiples of p in [0,Q)
   precisely onto the interval [0,(Q-1)/p]. -/
theorem inv_test (hp : 0 < p) (hinv : p*k % Q = 1) (hx : x < Q) :
    x*k % Q ≤ 8388607 / p ↔ p ∣ x := by
  have hm (a : ℕ) : a * (p*k) % Q = a % Q := by
    rw [← Nat.mul_mod_mod,hinv,mul_one]
  rw [Nat.le_div_iff_mul_le hp]
  constructor
  · intro h
    have he : x*k % Q * p = x := by
      have e : x*k % Q * p < Q := by unfold Q at *; omega
      rw [← Nat.mod_eq_of_lt e,Nat.mod_mul_mod,mul_assoc,mul_comm k p,hm,Nat.mod_eq_of_lt hx]
    exact ⟨_, (mul_comm _ _).trans he |>.symm⟩
  · rintro ⟨z,rfl⟩
    have hz : z < Q := lt_of_le_of_lt (Nat.le_mul_of_pos_left z hp) hx
    rw [mul_comm p z,mul_assoc,hm,Nat.mod_eq_of_lt hz,mul_comm]
    unfold Q at hx
    omega

theorem miss_ok (hu : UnitV l u) (hx : Tiny l x) (hp : 0 < p) (hk : k < Q)
    (hinv : p*k % Q = 1) (hc : c = 8388607 - 8388607/p) :
    Flags l (miss u x k c) (fun i ↦ !(dv (atD i x) p)) := by
  have hq : 8388607 / p ≤ 8388607 := Nat.div_le_self _ _
  have hn : 0 ≤ 8388607 / p := Nat.zero_le _
  have hcd : c < D := by unfold D; omega
  have a : ∀ j < l, atD j (Nat.land (Nat.mul x k) (Nat.mul u 8388607)) = atD j x * k % Q := by
    intro j hj
    rw [da,dmul hj,dscale hu hj (by decide)]
    · exact Nat.and_two_pow_sub_one_eq_mod _ 23
    intro r hr
    exact Nat.mul_lt_mul_of_lt_of_lt (hx r hr) hk
  intro i hi
  rw [miss,spike_eq hu hi,dadd hi,a i hi,dscale hu hi hcd]
  · have h := inv_test hp hinv (hx i hi)
    dsimp only
    rw [← dv_iff] at h
    cases he : dv (atD i x) p <;> simp only [he, Bool.not_true,Bool.not_false,
      Bool.toNat_true,Bool.toNat_false, Bool.false_eq_true, iff_false, iff_true] at h ⊢ <;>
      unfold Q at * <;> omega
  intro j hj
  rw [a j hj,dscale hu hj hcd]
  unfold D Q at *
  omega

theorem m2_ok (hu : UnitV l u) (x : ℕ) :
    Flags l (m2 u x) (fun i ↦ !(dv (atD i x) 2)) := by
  intro i hi
  rw [m2,da,hu i hi,Nat.one_and_eq_mod_two]
  change _ = (!Nat.beq (atD i x % 2) 0).toNat
  rcases Nat.mod_two_eq_zero_or_one (atD i x) with h | h <;> rw [h] <;> rfl

theorem m3_ok (hu : UnitV l u) (hx : Tiny l x) :
    Flags l (m3 u x) (fun i ↦ !(dv (atD i x) 3)) := by
  unfold m3
  exact miss_ok hu hx (by decide) (by decide) (by decide) (by decide)

theorem m5_ok (hu : UnitV l u) (hx : Tiny l x) :
    Flags l (m5 u x) (fun i ↦ !(dv (atD i x) 5)) := by
  unfold m5
  exact miss_ok hu hx (by decide) (by decide) (by decide) (by decide)

theorem m7_ok (hu : UnitV l u) (hx : Tiny l x) :
    Flags l (m7 u x) (fun i ↦ !(dv (atD i x) 7)) := by
  unfold m7
  exact miss_ok hu hx (by decide) (by decide) (by decide) (by decide)

theorem m11_ok (hu : UnitV l u) (hx : Tiny l x) :
    Flags l (m11 u x) (fun i ↦ !(dv (atD i x) 11)) := by
  unfold m11
  exact miss_ok hu hx (by decide) (by decide) (by decide) (by decide)

theorem m13_ok (hu : UnitV l u) (hx : Tiny l x) :
    Flags l (m13 u x) (fun i ↦ !(dv (atD i x) 13)) := by
  unfold m13
  exact miss_ok hu hx (by decide) (by decide) (by decide) (by decide)

theorem product {a b : ℕ} (hp : Nat.Prime p)
    (ha : Flags l x (fun i ↦ !(dv (atD i a) p)))
    (hb : Flags l y (fun i ↦ !(dv (atD i b) p))) :
    Flags l (Nat.land x y) (fun i ↦ !(dv (Nat.mul (atD i a) (atD i b)) p)) := by
  intro i hi
  rw [ha.andV hb i hi]
  have e : dv (Nat.mul (atD i a) (atD i b)) p = (dv (atD i a) p || dv (atD i b) p) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true,dv_iff,dv_iff,dv_iff,Nat.mul_eq,hp.dvd_mul]
  dsimp only
  rw [e]
  simp

end Wheel369.Batch

namespace Wheel369.Batch
variable {i l u x r p b t : ℕ} {s : W} {f : ℕ → Bool}

def lane (i : ℕ) (s : W) : W :=
  ⟨atD i s.n,atD i s.a,atD i s.b,atD i s.c,atD i s.d,atD i s.e,atD i s.z,atD i s.h,atD i s.j⟩

def Bound (s : W) (b : ℕ) : Prop :=
  s.n ≤ b ∧ s.a ≤ b ∧ s.b ≤ b ∧ s.c ≤ b ∧ s.d ≤ b ∧ s.e ≤ b ∧ s.z ≤ b ∧ s.h ≤ b ∧ s.j ≤ b

instance (s : W) (b : ℕ) : Decidable (Bound s b) := by unfold Bound; infer_instance

def Box (l : ℕ) (s : W) (b : ℕ) := ∀ i < l, Bound (lane i s) b

theorem smalls (hs : Box l s b) (hb : b < Q) :
    Tiny l s.n ∧ Tiny l s.a ∧ Tiny l s.b ∧ Tiny l s.c ∧ Tiny l s.d ∧ Tiny l s.e ∧ Tiny l s.z := by
  repeat' apply And.intro
  all_goals
    intro i hi
    have h := hs i hi
    dsimp only [Bound,lane] at h
    omega

def test (s : W) (f : Bool) (x : ℕ) : Bool :=
  cond f (htest s.a s.e x) (gtest s.b s.c s.d x)

theorem blocked_ok (hu : UnitV l u) (hs : Box l s b) (hb : b < Q)
    (hf : Flags l r f) (hx : Tiny l x) :
    Flags l (blocked u s r x) (fun i ↦ test (lane i s) (f i) (atD i x)) := by
  obtain ⟨_,ha,hb,hc,hd,he,_⟩ := smalls hs hb
  have t3 := ((m3_ok hu hx).inv hu).andV (hf.orV (le_ok hu hx hb))
  have t5 := ((m5_ok hu hx).inv hu).andV (hf.orV (le_ok hu hx hc))
  have t7 := ((m7_ok hu hx).inv hu).andV (hf.orV (le_ok hu hx hd))
  have t2 := ((m2_ok hu x).inv hu).andV (le_ok hu hx ha)
  have t11 := ((m11_ok hu hx).inv hu).andV (le_ok hu hx he)
  intro i hi
  unfold blocked
  dsimp only
  rw [((t3.orV (t5.orV t7)).orV (hf.andV (t2.orV t11))) i hi]
  dsimp only [test,lane]
  cases f i <;> simp [htest,gtest,cut,Bool.or_assoc,Bool.and_comm]

/- A lane that passes the test stays fixed while the other lanes advance.
   If the common fuel runs out, all lanes return zero. Only positive
   endpoints will be used to certify steps. -/
theorem find_ok {bad : ℕ → ℕ} {skip : ℕ → ℕ → Bool}
    (hb : ∀ {v}, Tiny l v → Flags l (bad v) (fun i ↦ skip i (atD i v)))
    (hp : ∀ j < l, atD j p ≤ 19) (ht : t < Q)
    (k : ℕ) (hx : ∀ j < l, atD j x + 19*k ≤ t) (hi : i < l) :
    atD i (findV bad p x k) ≤ t ∧
    (0 < atD i (findV bad p x k) → atD i (findV bad p x k) =
      seek (skip i) (atD i p) (atD i x) k) := by
  induction k generalizing x with
  | zero => simp [findV,dz]
  | succ k ih =>
    have h := hb (v:=x) (fun j hj ↦ by have := hx j hj; omega)
    rw [findV]
    cases he : Nat.beq (bad x) 0 with
    | true =>
      have hh := h i hi
      rw [Nat.eq_of_beq_eq_true he,dz] at hh
      have ht0 : skip i (atD i x) = false := by
        dsimp only at hh
        cases e : skip i (atD i x) <;> simp_all only [Bool.toNat_true, Nat.zero_ne_one]
      have := hx i hi
      simp only [seek,ht0]
      exact ⟨by omega,fun _ ↦ trivial⟩
    | false =>
      let x' := Nat.add x (pickV (bad x) p 0)
      have e : ∀ j < l, atD j x' = atD j x +
          cond (skip j (atD j x)) (atD j p) 0 := by
        intro j hj
        unfold x'
        rw [dadd hj,selectV h hj,dz]
        intro a ha
        rw [selectV h ha,dz]
        have := hx a ha
        have := hp a ha
        cases skip a (atD a x) <;> simp only [cond_true,cond_false] <;> unfold Q D at * <;> omega
      have h' : ∀ j < l, atD j x' + 19*k ≤ t := by
        intro j hj
        rw [e j hj]
        have := hp j hj
        have := hx j hj
        cases skip j (atD j x) <;> simp only [cond_true,cond_false] <;> omega
      obtain ⟨h1,h2⟩ := ih h'
      refine ⟨h1, fun hz ↦ ?_⟩
      change atD i (findV bad p x' k) = _
      rw [h2 hz,e i hi,seek]
      cases hc : skip i (atD i x) with
      | true => rfl
      | false =>
        cases k with
        | zero => simp [findV,dz] at hz
        | succ k => simp only [cond_false,add_zero,seek,hc]

end Wheel369.Batch

namespace Wheel369.Batch
variable {i l u b : ℕ} {s : W} {m : Masks}

def gateAt (s : W) (i : ℕ) := scan (Nat.mul (atD i s.n) (atD i s.z))

structure Correct (l : ℕ) (s : W) (m : Masks) : Prop where
  h2 : Flags l m.f2 (fun i ↦ decide (gateAt s i = .f2))
  h3 : Flags l m.f3 (fun i ↦ decide (gateAt s i = .f3))
  h5 : Flags l m.f5 (fun i ↦ decide (gateAt s i = .f5))
  h7 : Flags l m.f7 (fun i ↦ decide (gateAt s i = .f7))
  h11 : Flags l m.f11 (fun i ↦ decide (gateAt s i = .f11))
  big : Flags l m.big (fun i ↦ decide (gateAt s i = .big))

theorem masks_ok (hu : UnitV l u) (hs : Box l s b) (hb : b < Q) :
    Correct l s (masks u s) := by
  obtain ⟨hn,_,_,_,_,_,hz⟩ := smalls hs hb
  have h2 := product (by decide : Nat.Prime 2) (m2_ok hu s.n) (m2_ok hu s.z)
  have g2 := h2.inv hu
  have h3 := g2.andV (product (by decide : Nat.Prime 3) (m3_ok hu hn) (m3_ok hu hz))
  have g3 := g2.xorV h3
  have h5 := g3.andV (product (by decide : Nat.Prime 5) (m5_ok hu hn) (m5_ok hu hz))
  have g5 := g3.xorV h5
  have h7 := g5.andV (product (by decide : Nat.Prime 7) (m7_ok hu hn) (m7_ok hu hz))
  have g7 := g5.xorV h7
  have h11 := g7.andV (product (by decide : Nat.Prime 11) (m11_ok hu hn) (m11_ok hu hz))
  have big := g7.xorV h11
  constructor
  all_goals intro i hi; dsimp only [masks]
  case' h2 => rw [h2 i hi]
  case' h3 => rw [h3 i hi]
  case' h5 => rw [h5 i hi]
  case' h7 => rw [h7 i hi]
  case' h11 => rw [h11 i hi]
  case' big => rw [big i hi]
  all_goals
    dsimp only
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    unfold gateAt
    generalize Nat.mul (atD i s.n) (atD i s.z) = v
    cases a : dv v 2 <;> simp [scan,a]
  all_goals cases dv v 3 <;> simp
  all_goals cases dv v 5 <;> simp
  all_goals cases dv v 7 <;> simp
  all_goals cases dv v 11 <;> simp

def stride : Gate → ℕ
  | .f2 => 2 | .f3 => 3 | .f5 => 5 | .f7 => 7 | .f11 => 11 | .big => 0

def front (s : W) : Gate → ℕ
  | .f2 => s.a | .f3 => s.b | .f5 => s.c | .f7 => s.d | _ => s.e

def group (a : Gate) : Bool := decide (a = .f2) || decide (a = .f11)

theorem stride_ok (hu : UnitV l u) (h : Correct l s m) (hi : i < l) :
    atD i (strideV u m) = stride (gateAt s i) := by
  rw [strideV, selectV h.h2 hi,selectV h.h3 hi,selectV h.h5 hi,selectV h.h7 hi,
    selectV h.h11 hi, dz,dscale hu hi (by decide),dscale hu hi (by decide),
    dscale hu hi (by decide),dscale hu hi (by decide),dscale hu hi (by decide)]
  cases gateAt s i <;> rfl

theorem base_ok (h : Correct l s m) (hi : i < l) :
    atD i (baseV s m) = front (lane i s) (gateAt s i) := by
  rw [baseV, selectV h.h2 hi,selectV h.h3 hi,selectV h.h5 hi,selectV h.h7 hi]
  cases gateAt s i <;> rfl

theorem next_ok (hu : UnitV l u) (hs : Box l s b) (hb : b+323 < Q)
    (h : Correct l s m) (hi : i < l) :
    atD i (nextV u s m) ≤ b+323 ∧
    (0 < atD i (nextV u s m) → atD i (nextV u s m) =
      seek (test (lane i s) (group (gateAt s i))) (stride (gateAt s i))
        (front (lane i s) (gateAt s i) + stride (gateAt s i)) 16) := by
  have hp : ∀ j < l, atD j (strideV u m) ≤ 11 := by
    intro j hj
    rw [stride_ok hu h hj]
    cases gateAt s j <;> decide
  have ha : ∀ j < l, atD j (baseV s m) ≤ b := by
    intro j hj
    rw [base_ok h hj]
    have := hs j hj
    unfold Bound at this
    cases gateAt s j <;> simp only [front] <;> omega
  have hadd : ∀ j < l, atD j (Nat.add (baseV s m) (strideV u m)) =
      atD j (baseV s m) + atD j (strideV u m) :=
    fun _ hj ↦ dadd hj (fun r hr ↦ by
      have := ha r hr
      have := hp r hr
      unfold D Q at *
      omega)
  have hf : Flags l (groupV m) (fun j ↦ group (gateAt s j)) := h.h2.orV h.h11
  have res := find_ok (skip:=fun j ↦ test (lane j s) (group (gateAt s j)))
    (bad:=blocked u s (groupV m)) (p:=strideV u m)
    (fun hx ↦ blocked_ok hu hs (by omega) hf hx)
    (fun j hj ↦ le_trans (hp j hj) (by decide)) hb 16
    (x := Nat.add (baseV s m) (strideV u m)) (fun j hj ↦ by
      rw [hadd j hj]
      have := ha j hj
      have := hp j hj
      omega) hi
  rw [hadd i hi,base_ok h hi,stride_ok hu h hi] at res
  exact res

end Wheel369.Batch

namespace Wheel369.Batch
variable {i l u b x y : ℕ} {s : W} {m : Masks} {f : ℕ → Bool}

def updated (s : W) (g : Gate) (y : ℕ) : W :=
  ⟨s.n+1,cond (decide (g = .f2)) y s.a,cond (decide (g = .f3)) y s.b,
   cond (decide (g = .f5)) y s.c,cond (decide (g = .f7)) y s.d,cond (decide (g = .f11)) y s.e,
   cond (decide (g = .big)) (!Nat.ble s.z 1).toNat y,
   s.h + (decide (g = .big)).toNat,
   s.j + (decide (g = .big) && dv (Nat.mul s.n s.z) 13).toNat⟩

theorem add_flag (hx : Tiny l x) (hy : Flags l y f) (hi : i < l) :
    atD i (Nat.add x y) = atD i x + (f i).toNat := by
  rw [dadd hi,hy i hi]
  intro j hj
  rw [hy j hj]
  have := hx j hj
  cases f j <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> unfold Q D at * <;> omega

theorem update_ok (hu : UnitV l u) (hs : Box l s b) (hb : b < Q) (h : Correct l s m)
    (hi : i < l) (y : ℕ) :
    lane i (updateV u s m y) = updated (lane i s) (gateAt s i) (atD i y) := by
  obtain ⟨hn,_,_,_,_,_,hz⟩ := smalls hs hb
  have hj : Tiny l s.j := fun r hr ↦ by
    have := hs r hr
    dsimp only [Bound,lane] at this
    omega
  have hh : Tiny l s.h := fun r hr ↦ by
    have := hs r hr
    dsimp only [Bound,lane] at this
    omega
  have h1 : Tiny l u := fun r hr ↦ by rw [hu r hr]; decide
  have hf : Flags l u (fun _ ↦ true) := hu
  have ht := h.big.andV ((product (by decide : Nat.Prime 13) (m13_ok hu hn) (m13_ok hu hz)).inv hu)
  have hl := (le_ok hu hz h1).inv hu
  dsimp only [lane,updateV,updated]
  rw [add_flag hn hf hi,selectV h.h2 hi,selectV h.h3 hi,selectV h.h5 hi,selectV h.h7 hi,
      selectV h.h11 hi,selectV h.big hi,hl i hi,add_flag hh h.big hi,add_flag hj ht hi]
  simp only [hu i hi, Bool.not_not, Bool.toNat_true]

theorem updated_ok (hs : Bound s b) (hy : y ≤ b+323) (g : Gate)
    (hg : scan (Nat.mul s.n s.z) = g)
    (h : 0 < y → y = seek (test s (group g)) (stride g) (front s g + stride g) 16) :
    Bound (updated s g y) (b+323) ∧
    (0 < (updated s g y).z → updated s g y = step s) := by
  constructor
  · unfold Bound at *
    have hb : ∀ a : Bool, a.toNat ≤ 1 := by intro a; cases a <;> decide
    have := hb (!Nat.ble s.z 1)
    have := hb (dv (s.n * s.z) 13)
    cases g <;> simp [updated] <;> omega
  · cases g with
    | big =>
      cases e : Nat.ble s.z 1 <;> cases d : dv (Nat.mul s.n s.z) 13 <;>
        simp only [step,hg,updated,e,d] <;> intro <;> rfl
    | _ =>
      intro ht
      have eq := h ht
      simp only [step,hg,updated]
      all_goals congr 1

theorem vstep_ok (hu : UnitV l u) (hs : Box l s b) (hb : b+323 < Q) (hi : i < l) :
    Bound (lane i (vstep u s)) (b+323) ∧
    (0 < (lane i (vstep u s)).z → lane i (vstep u s) = step (lane i s)) := by
  have h := masks_ok hu hs (by omega)
  obtain ⟨hy,h'⟩ := next_ok hu hs hb h hi
  unfold vstep
  rw [update_ok hu hs (by omega) h hi]
  exact updated_ok (hs i hi) hy _ rfl h'

set_option maxRecDepth 2048 in
theorem vrun_ok (hu : UnitV l u) (hs : Box l s b) (k : ℕ) (hb : b+323*k < Q)
    (hi : i < l) (hz : 0 < (lane i (vrun u s k)).z) :
    lane i (vrun u s k) = run (lane i s) k := by
  induction k generalizing s b with
  | zero => rfl
  | succ k ih =>
    rw [vrun] at hz ⊢
    have h := fun {j} (hj : j < l) ↦ vstep_ok hu hs (by omega) hj
    have hs' : Box l (vstep u s) (b+323) := fun _ hj ↦ (h hj).1
    have e := ih hs' (by omega) hz
    rw [e] at hz ⊢
    rw [(h hi).2 (run_mono hz).1]; rfl

end Wheel369.Batch

namespace Wheel369.Batch

/- The input is a list of successive checkpoints. The two packed vectors
   use the same list shifted by one checkpoint so that adjacent paths join. -/
def digit (a x : ℕ) : ℕ := Nat.add a (Nat.mul x D)

def push (s t : W) : W :=
  ⟨digit s.n t.n,digit s.a t.a,digit s.b t.b,digit s.c t.c,digit s.d t.d,digit s.e t.e,
   digit s.z t.z,digit s.h t.h,digit s.j t.j⟩

def pack : List W → W
  | [] => ⟨0,0,0,0,0,0,0,0,0⟩
  | s::xs => push s (pack xs)

def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => digit 1 (ones n)

def cap : ℕ := 4194303

theorem digit0 {a : ℕ} (h : a ≤ cap) (x : ℕ) : atD 0 (digit a x) = a := by
  have h' : a < D := lt_of_le_of_lt h (by decide)
  rw [d0,digit,Nat.add_eq,Nat.mul_eq]
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h']

theorem digitS {a : ℕ} (h : a ≤ cap) (x i : ℕ) : atD (i+1) (digit a x) = atD i x := by
  have h' : a < D := lt_of_le_of_lt h (by decide)
  rw [ds,digit,Nat.add_eq,Nat.mul_eq]
  rw [Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt h',zero_add]

theorem unit_ones (n : ℕ) : UnitV n (ones n) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [ones]
    cases i with
    | zero => exact digit0 (by decide) _
    | succ i => rw [digitS (by decide)]; exact ih i (by omega)

variable {s t : W} {xs : List W} {k : ℕ}

theorem pack0 (h : Bound s cap) (xs : List W) : lane 0 (pack (s::xs)) = s := by
  obtain ⟨hn,ha,hb,hc,hd,he,hz,hh,hj⟩ := h
  simp only [lane,pack,push,digit0 hn,digit0 ha,digit0 hb,digit0 hc,digit0 hd,digit0 he,
    digit0 hz,digit0 hh,digit0 hj]

theorem packS (h : Bound s cap) (xs : List W) (i : ℕ) :
    lane (i+1) (pack (s::xs)) = lane i (pack xs) := by
  obtain ⟨hn,ha,hb,hc,hd,he,hz,hh,hj⟩ := h
  simp only [lane,pack,push,digitS hn,digitS ha,digitS hb,digitS hc,digitS hd,digitS he,
    digitS hz,digitS hh,digitS hj]

def edge (s t : W) : Bool := decide (Bound s cap ∧ Bound t cap ∧ 0 < t.z ∧ Room s t)

def links (s t : W) : List W → Bool
  | [] => edge s t
  | w::ws => edge s w && links w t ws

theorem box_links (h : links s t xs = true) : Box (xs.length+1) (pack (s::xs)) cap := by
  induction xs generalizing s with
  | nil =>
    have h0 := (of_decide_eq_true (show decide (Bound s cap ∧ Bound t cap ∧ 0 < t.z ∧ Room s t) = true from h)).1
    intro i hi
    have e : i = 0 := by simp only [List.length_nil] at hi; omega
    rwa [e,pack0 h0]
  | cons a xs ih =>
    simp only [links,edge,Bool.and_eq_true,decide_eq_true_eq] at h
    have h0 := h.1.1
    intro i hi
    cases i with
    | zero => rwa [pack0 h0]
    | succ i => rw [packS h0]; exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem link_step (h : 0 < t.z) (hr : Room s t) (he : t = run s k) : Path s t := by
  apply part _ h hr
  apply weq_iff.mpr
  rw [he,run_n,Nat.add_sub_cancel_left]

theorem chain (h : links s t xs = true)
    (hr : ∀ i < xs.length+1, 0 < (lane i (pack (xs++[t]))).z →
      lane i (pack (xs++[t])) = run (lane i (pack (s::xs))) k) : Path s t := by
  induction xs generalizing s with
  | nil =>
    simp only [links,edge,decide_eq_true_eq] at h
    obtain ⟨hs,ht,hz,hroom⟩ := h
    specialize hr 0 (by decide)
    simp only [List.nil_append,pack0 ht,pack0 hs] at hr
    exact link_step hz hroom (hr hz)
  | cons a xs ih =>
    simp only [links,edge,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hs,ha,hz,hroom⟩,h'⟩ := h
    have r := hr 0 (by simp)
    simp only [List.cons_append,pack0 hs,pack0 ha] at r
    refine (link_step hz hroom (r hz)).join (ih h' ?_)
    intro i hi
    have g := hr (i+1) (Nat.succ_lt_succ hi)
    simp only [List.cons_append,packS ha,packS hs] at g
    exact g

def check (s t : W) (k : ℕ) (xs : List W) : Bool :=
  decide (cap + 323*k < Q) && links s t xs &&
    weq (vrun (ones (xs.length+1)) (pack (s::xs)) k) (pack (xs++[t]))

theorem certify (k : ℕ) (xs : List W) (h : check s t k xs = true) : Path s t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,weq_iff] at h
  obtain ⟨⟨hk,hl⟩,he⟩ := h
  apply chain (k:=k) hl
  intro i hi
  rw [← he]
  exact vrun_ok (unit_ones _) (box_links hl) k hk hi

end Wheel369.Batch

namespace Wheel369.Batch
open Start

/- The initial segment has three more frontiers, and uses the full
   exclusion test instead of the two smaller groups of divisors. -/

def core (s : E) : W := ⟨s.n,s.a,s.b,s.c,s.d,s.e,s.z,s.h,s.j⟩

def entry (i : ℕ) (s : E) : E :=
  ⟨atD i s.n,atD i s.a,atD i s.b,atD i s.c,atD i s.d,atD i s.e,
   atD i s.f,atD i s.g,atD i s.i,atD i s.z,atD i s.h,atD i s.j⟩

def narrow (s : E) (b : ℕ) : Prop := Bound (core s) b ∧ s.f ≤ b ∧ s.g ≤ b ∧ s.i ≤ b
instance (s : E) (b : ℕ) : Decidable (narrow s b) := by unfold narrow; infer_instance

def region (l : ℕ) (s : E) (b : ℕ) := ∀ i < l, narrow (entry i s) b

variable {i l u b x : ℕ} {s : E}

theorem region.box (h : region l s b) : Box l (core s) b := fun i hi ↦ (h i hi).1

def m17 (u x : ℕ) := miss u x 7401713 7895160
def m19 (u x : ℕ) := miss u x 7064091 7947102

theorem m17_ok (hu : UnitV l u) (hx : Tiny l x) :
    Flags l (m17 u x) (fun i ↦ !(dv (atD i x) 17)) := by
  unfold m17
  exact miss_ok hu hx (by decide) (by decide) (by decide) (by decide)

theorem m19_ok (hu : UnitV l u) (hx : Tiny l x) :
    Flags l (m19 u x) (fun i ↦ !(dv (atD i x) 19)) := by
  unfold m19
  exact miss_ok hu hx (by decide) (by decide) (by decide) (by decide)

def ban (u : ℕ) (s : E) (x : ℕ) : ℕ :=
  let cutV := fun a z ↦ Nat.land (le u x a) (flip u z)
  let b2 := cutV s.a (m2 u x)
  let b3 := cutV s.b (m3 u x)
  let b5 := cutV s.c (m5 u x)
  let b7 := cutV s.d (m7 u x)
  let b11 := cutV s.e (m11 u x)
  let b13 := cutV s.f (m13 u x)
  let b17 := cutV s.g (m17 u x)
  let b19 := cutV s.i (m19 u x)
  Nat.lor (Nat.lor (Nat.lor b2 b3) (Nat.lor b5 b7)) (Nat.lor (Nat.lor b11 b13) (Nat.lor b17 b19))

theorem ban_ok (hu : UnitV l u) (hs : region l s b) (hb : b < Q) (hx : Tiny l x) :
    Flags l (ban u s x) (fun i ↦ mark (entry i s) (atD i x)) := by
  obtain ⟨_,ha,hb',hc,hd,he,_⟩ := smalls hs.box hb
  have hf : Tiny l s.f := fun i hi ↦ lt_of_le_of_lt (hs i hi).2.1 hb
  have hg : Tiny l s.g := fun i hi ↦ lt_of_le_of_lt (hs i hi).2.2.1 hb
  have hj : Tiny l s.i := fun i hi ↦ lt_of_le_of_lt (hs i hi).2.2.2 hb
  have h2 := (le_ok hu hx ha).andV ((m2_ok hu x).inv hu)
  have h3 := (le_ok hu hx hb').andV ((m3_ok hu hx).inv hu)
  have h5 := (le_ok hu hx hc).andV ((m5_ok hu hx).inv hu)
  have h7 := (le_ok hu hx hd).andV ((m7_ok hu hx).inv hu)
  have h11 := (le_ok hu hx he).andV ((m11_ok hu hx).inv hu)
  have h13 := (le_ok hu hx hf).andV ((m13_ok hu hx).inv hu)
  have h17 := (le_ok hu hx hg).andV ((m17_ok hu hx).inv hu)
  have h19 := (le_ok hu hx hj).andV ((m19_ok hu hx).inv hu)
  intro i hi
  have h := ((h2.orV h3).orV (h5.orV h7)).orV ((h11.orV h13).orV (h17.orV h19))
  refine (h i hi).trans ?_
  simp only [mark,entry,core,cut,Bool.not_not,Bool.or_assoc]

structure Extra where
  f13 : ℕ
  f17 : ℕ
  f19 : ℕ
  fail : ℕ

def extras (u : ℕ) (s : E) (m : Masks) : Extra :=
  let a := Nat.land (m13 u s.n) (m13 u s.z)
  let b := Nat.land (m17 u s.n) (m17 u s.z)
  let c := Nat.land (m19 u s.n) (m19 u s.z)
  let r := Nat.land m.big (flip u a)
  let t := Nat.land r (flip u b)
  ⟨Nat.land m.big a,Nat.land r b,Nat.land t c,Nat.land t (flip u c)⟩

def vE (s : E) := Nat.mul s.n s.z
def isBig (s : E) := decide (scan (vE s) = .big)
def e13 (s : E) := isBig s && !dv (vE s) 13
def e17 (s : E) := isBig s && dv (vE s) 13 && !dv (vE s) 17
def e19 (s : E) := isBig s && dv (vE s) 13 && dv (vE s) 17 && !dv (vE s) 19
def failE (s : E) := isBig s && dv (vE s) 13 && dv (vE s) 17 && dv (vE s) 19

structure Good (l : ℕ) (s : E) (q : Extra) : Prop where
  h13 : Flags l q.f13 (fun i ↦ e13 (entry i s))
  h17 : Flags l q.f17 (fun i ↦ e17 (entry i s))
  h19 : Flags l q.f19 (fun i ↦ e19 (entry i s))
  fail : Flags l q.fail (fun i ↦ failE (entry i s))

variable {m : Masks} {q : Extra}

theorem extras_ok (hu : UnitV l u) (hs : region l s b) (hb : b < Q)
    (h : Correct l (core s) m) : Good l s (extras u s m) := by
  obtain ⟨hn,_,_,_,_,_,hz⟩ := smalls hs.box hb
  have ha := product (by decide : Nat.Prime 13) (m13_ok hu hn) (m13_ok hu hz)
  have hd := product (by decide : Nat.Prime 17) (m17_ok hu hn) (m17_ok hu hz)
  have hc := product (by decide : Nat.Prime 19) (m19_ok hu hn) (m19_ok hu hz)
  have a := ha.inv hu
  simp only [Bool.not_not] at a
  have r := h.big.andV a
  have b17 := hd.inv hu
  have b19 := hc.inv hu
  simp only [Bool.not_not] at b17 b19
  have t := r.andV b17
  exact ⟨h.big.andV ha,r.andV hd,t.andV hc,t.andV b19⟩

end Wheel369.Batch

namespace Wheel369.Batch
open Start

def strideE (u : ℕ) (m : Masks) (q : Extra) : ℕ :=
  pickV q.f13 (Nat.mul u 13) (pickV q.f17 (Nat.mul u 17)
    (pickV q.f19 (Nat.mul u 19) (strideV u m)))

def baseE (s : E) (m : Masks) (q : Extra) : ℕ :=
  pickV q.f13 s.f (pickV q.f17 s.g (pickV q.f19 s.i (baseV (core s) m)))

def delta (s : E) : ℕ :=
  cond (e13 s) 13 (cond (e17 s) 17 (cond (e19 s) 19 (stride (scan (vE s)))))

def startAt (s : E) : ℕ :=
  cond (e13 s) s.f (cond (e17 s) s.g (cond (e19 s) s.i (front (core s) (scan (vE s)))))

def resultE (u : ℕ) (s : E) (m : Masks) (q : Extra) : ℕ :=
  let p := strideE u m q
  findV (ban u s) p (Nat.add (baseE s m q) p) 64

def bundle (w : W) (f g i z : ℕ) : E := ⟨w.n,w.a,w.b,w.c,w.d,w.e,f,g,i,z,w.h,w.j⟩

def updateE (u : ℕ) (s : E) (m : Masks) (q : Extra) (y : ℕ) : E :=
  bundle (updateV u (core s) m y) (pickV q.f13 y s.f) (pickV q.f17 y s.g)
    (pickV q.f19 y s.i) (pickV q.fail 0 y)

def written (s : E) (y : ℕ) : E :=
  bundle (updated (core s) (scan (vE s)) y) (cond (e13 s) y s.f) (cond (e17 s) y s.g)
    (cond (e19 s) y s.i) (cond (failE s) 0 y)

def advanceV (u : ℕ) (s : E) : E :=
  let m := masks u (core s)
  let q := extras u s m
  updateE u s m q (resultE u s m q)

def movesV (u : ℕ) (s : E) : ℕ → E
  | 0 => s
  | k+1 => movesV u (advanceV u s) k

variable {i l u b y : ℕ} {s : E} {m : Masks} {q : Extra}

theorem resultE_ok (hu : UnitV l u) (hs : region l s b) (hb : b+1235 < Q)
    (h : Correct l (core s) m) (hq : Good l s q) (hi : i < l) :
    atD i (resultE u s m q) ≤ b+1235 ∧
    (0 < atD i (resultE u s m q) → atD i (resultE u s m q) =
      seek (mark (entry i s)) (delta (entry i s)) (startAt (entry i s) + delta (entry i s)) 64) := by
  have ep : ∀ j < l, atD j (strideE u m q) = delta (entry j s) := by
    intro j hj
    rw [strideE,selectV hq.h13 hj, selectV hq.h17 hj, selectV hq.h19 hj,
        dscale hu hj (by decide),dscale hu hj (by decide),dscale hu hj (by decide),stride_ok hu h hj]
    rfl
  have ef : ∀ j < l, atD j (baseE s m q) = startAt (entry j s) := by
    intro j hj
    rw [baseE,selectV hq.h13 hj, selectV hq.h17 hj, selectV hq.h19 hj,base_ok h hj]
    rfl
  have hp : ∀ j < l, atD j (strideE u m q) ≤ 19 := by
    intro j hj
    rw [ep j hj,delta]
    generalize entry j s = a
    cases e13 a <;> cases e17 a <;> cases e19 a <;> simp only [cond_true,cond_false] <;>
      first | decide | cases scan (vE a) <;> decide
  have ha : ∀ j < l, atD j (baseE s m q) ≤ b := by
    intro j hj
    rw [ef j hj,startAt]
    obtain ⟨hw,hf,hg,hi⟩ := hs j hj
    have he : front (core (entry j s)) (scan (vE (entry j s))) ≤ b := by
      unfold Bound at hw
      cases scan (vE (entry j s)) <;> simp only [front] <;> omega
    cases e13 (entry j s) <;> cases e17 (entry j s) <;> cases e19 (entry j s) <;>
      simp only [cond_true,cond_false] <;> assumption
  have hadd : ∀ j < l, atD j (Nat.add (baseE s m q) (strideE u m q)) =
      atD j (baseE s m q) + atD j (strideE u m q) :=
    fun _ hj ↦ dadd hj (fun r hr ↦ by
      have := ha r hr
      have := hp r hr
      unfold D Q at *
      omega)
  have res := find_ok (bad:=ban u s) (skip:=fun j ↦ mark (entry j s))
    (fun hx ↦ ban_ok hu hs (by omega) hx) hp hb 64 (x:=Nat.add (baseE s m q) (strideE u m q))
    (fun j hj ↦ by
      rw [hadd j hj]
      have := ha j hj
      have := hp j hj
      omega) hi
  rw [hadd i hi,ef i hi,ep i hi] at res
  exact res

theorem updateE_ok (hu : UnitV l u) (hs : region l s b) (hb : b < Q)
    (h : Correct l (core s) m) (hq : Good l s q) (hi : i < l) (y : ℕ) :
    entry i (updateE u s m q y) = written (entry i s) (atD i y) := by
  have packE (w : W) (a b c d : ℕ) : entry i (bundle w a b c d) =
      bundle (lane i w) (atD i a) (atD i b) (atD i c) (atD i d) := rfl
  rw [updateE,packE,update_ok hu hs.box hb h hi,selectV hq.h13 hi,selectV hq.h17 hi,
    selectV hq.h19 hi,selectV hq.fail hi,dz]
  rfl

theorem write_bound (hs : narrow s b) (hy : y ≤ b+1235) : narrow (written s y) (b+1235) := by
  have hcond {a d : ℕ} {g : Bool} (ha : a ≤ b+1235) (hd : d ≤ b) : cond g a d ≤ b+1235 := by
    cases g <;> simp only [cond_true,cond_false] <;> omega
  have bit (z : Bool) : z.toNat ≤ 1 := by cases z <;> decide
  have hn (x : ℕ) (hx : x ≤ b) (z : Bool) : x + z.toNat ≤ b+1235 := by have := bit z; omega
  obtain ⟨⟨hn',ha,hb,hc,hd,he,_,hh,hj⟩,hf,hg,hi⟩ := hs
  dsimp only [core] at *
  unfold narrow
  dsimp only [written,bundle,updated,Bound,core]
  exact ⟨⟨by omega,hcond hy ha,hcond hy hb,hcond hy hc,hcond hy hd,hcond hy he,
    by cases failE s <;> simp [hy],hn _ hh _,hn _ hj _⟩,hcond hy hf,hcond hy hg,hcond hy hi⟩

theorem write_step (hz : 0 < (written s y).z)
    (he : 0 < y → y = seek (mark s) (delta s) (startAt s + delta s) 64) :
    written s y = advance s := by
  have hy : 0 < y := by
    change 0 < cond (failE s) 0 y at hz
    cases e : failE s <;> rw [e] at hz
    · exact hz
    · exact False.elim ((Nat.lt_irrefl 0) hz)
  specialize he hy
  cases h : scan (Nat.mul s.n s.z) <;>
    simp only [delta,startAt,e13,e17,e19,failE,isBig,written,updated,bundle,core,advance,
      vE,which,h] at he hz ⊢
  all_goals try solve | congr 1
  all_goals
    cases ha : dv (Nat.mul s.n s.z) 13 <;> cases hb : dv (Nat.mul s.n s.z) 17 <;>
      cases hc : dv (Nat.mul s.n s.z) 19 <;>
      simp only [ha,hb,hc] at he hz ⊢ <;> first | solve | congr 1 | exact False.elim ((Nat.lt_irrefl 0) hz)

end Wheel369.Batch

namespace Wheel369.Start

theorem alive {s : E} (h : 0 < (advance s).z) : 0 < s.z := by
  by_contra! he
  have hz : s.z = 0 := by omega
  rw [advance, hz, Nat.mul_eq, mul_zero] at h
  exact absurd h (show ¬0 < (0:ℕ) by decide)

theorem moves_live (s : E) (k : ℕ) (hl : 0 < (moves s k).z) : 0 < s.z := by
  induction k generalizing s with
  | zero => exact hl
  | succ k ih => exact alive (ih _ hl)

end Wheel369.Start
namespace Wheel369.Batch
open Start
variable {l u b k i : ℕ} {s t : E} {xs : List E}

theorem advanceV_ok (hu : UnitV l u) (hs : region l s b) (hb : b+1235 < Q) (hi : i < l) :
    narrow (entry i (advanceV u s)) (b+1235) ∧
    (0 < (entry i (advanceV u s)).z → entry i (advanceV u s) = advance (entry i s)) := by
  have hb' : b < Q := by omega
  have h := masks_ok hu hs.box hb'
  have hq := extras_ok hu hs hb' h
  obtain ⟨hy,he⟩ := resultE_ok hu hs hb h hq hi
  unfold advanceV
  rw [updateE_ok hu hs hb' h hq hi]
  exact ⟨write_bound (hs i hi) hy, fun hz ↦ write_step hz he⟩

set_option maxRecDepth 4096 in
theorem movesV_ok (hu : UnitV l u) (hs : region l s b) (k : ℕ) (hb : b+1235*k < Q)
    (hi : i < l) (hz : 0 < (entry i (movesV u s k)).z) :
    entry i (movesV u s k) = moves (entry i s) k := by
  induction k generalizing s b with
  | zero => rfl
  | succ k ih =>
    rw [movesV] at hz ⊢
    have h := fun {j} (hj : j < l) ↦ advanceV_ok hu hs (by omega) hj
    have hs' : region l (advanceV u s) (b+1235) := fun _ hj ↦ (h hj).1
    have e := ih hs' (by omega) hz
    rw [e] at hz ⊢
    rw [(h hi).2 (moves_live _ _ hz)]
    rfl

def pushE (s t : E) : E :=
  ⟨digit s.n t.n,digit s.a t.a,digit s.b t.b,digit s.c t.c,digit s.d t.d,digit s.e t.e,
   digit s.f t.f,digit s.g t.g,digit s.i t.i,digit s.z t.z,digit s.h t.h,digit s.j t.j⟩

def packE : List E → E
  | [] => ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
  | s::xs => pushE s (packE xs)

theorem entry0 (h : narrow s cap) (xs : List E) : entry 0 (packE (s::xs)) = s := by
  obtain ⟨⟨hn,ha,hb,hc,hd,he,hz,hh,hj⟩,hf,hg,hi⟩ := h
  dsimp only [core] at *
  simp only [entry,packE,pushE,digit0 hn,digit0 ha,digit0 hb,digit0 hc,digit0 hd,digit0 he,
    digit0 hf,digit0 hg,digit0 hi,digit0 hz,digit0 hh,digit0 hj]

theorem entryS (h : narrow s cap) (xs : List E) (i : ℕ) :
    entry (i+1) (packE (s::xs)) = entry i (packE xs) := by
  obtain ⟨⟨hn,ha,hb,hc,hd,he,hz,hh,hj⟩,hf,hg,hi⟩ := h
  dsimp only [core] at *
  simp only [entry,packE,pushE,digitS hn,digitS ha,digitS hb,digitS hc,digitS hd,digitS he,
    digitS hf,digitS hg,digitS hi,digitS hz,digitS hh,digitS hj]

def safe (s : E) : Bool := decide (narrow s cap ∧ 0 < s.z)

theorem boxE (h : (s::xs).all safe = true) : region (xs.length+1) (packE (s::xs)) cap := by
  induction xs generalizing s with
  | nil =>
    simp only [List.all_cons,safe,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    have e : i = 0 := by simp only [List.length_nil] at hi; omega
    rw [e,entry0 h.1.1]
    exact h.1.1
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have h0 := (of_decide_eq_true (show decide (narrow s cap ∧ 0 < s.z) = true from h.1)).1
    intro i hi
    cases i with
    | zero => rw [entry0 h0]; exact h0
    | succ i => rw [entryS h0]; exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem chainE (h : (s::xs).all safe = true) (ht : safe t = true)
    (hr : ∀ i < xs.length+1, 0 < (entry i (packE (xs++[t]))).z →
      entry i (packE (xs++[t])) = moves (entry i (packE (s::xs))) k) :
    moves s (k*(xs.length+1)) = t := by
  induction xs generalizing s with
  | nil =>
    simp only [List.all_cons,safe,Bool.and_eq_true,decide_eq_true_eq] at h ht
    specialize hr 0 (by decide)
    simp only [List.nil_append,entry0 ht.1,entry0 h.1.1] at hr
    simpa using (hr ht.2).symm
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have h2 := h.2
    rw [List.all_cons,Bool.and_eq_true] at h2
    have ha := h2.1
    have hs := h.1
    simp only [safe,decide_eq_true_eq] at ha hs
    have r := hr 0 (by simp)
    simp only [List.cons_append,entry0 hs.1,entry0 ha.1] at r
    rw [List.length_cons,Nat.mul_succ,add_comm,moves_add,← r ha.2]
    apply ih h.2
    intro i hi
    have g := hr (i+1) (Nat.succ_lt_succ hi)
    simp only [List.cons_append,entryS ha.1,entryS hs.1] at g
    exact g

def checkE (s t : E) (k : ℕ) (xs : List E) : Bool :=
  decide (cap + 1235*k < Q) && (s::xs).all safe && safe t &&
    eqb (movesV (ones (xs.length+1)) (packE (s::xs)) k) (packE (xs++[t]))

theorem certifyE (k : ℕ) (xs : List E) {n : ℕ} (hn : n = k*(xs.length+1))
    (h : checkE s t k xs = true) : moves s n = t := by
  simp only [checkE,Bool.and_eq_true,decide_eq_true_eq,eqb_iff] at h
  obtain ⟨⟨⟨hk,hl⟩,ht⟩,he⟩ := h
  rw [hn]
  apply chainE hl ht
  intro i hi
  rw [← he]
  exact movesV_ok (unit_ones _) (boxE hl) k hk hi

end Wheel369.Batch

namespace Wheel369.Start

/- Check the first 249 moves directly and the next 199 stretches of
   250 moves in one batch. Each stretch starts at its predecessor's end. -/
def after250 : E := ⟨251,302,312,315,301,308,156,17,0,312,4,1⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem first249 : moves init 249 = after250 :=
  eqb_iff.mp (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem remaining : moves after250 49750 = last :=
  Batch.certifyE 250
    [⟨501,614,633,630,616,627,169,17,0,633,5,1⟩,
     ⟨751,914,948,960,952,902,169,17,0,952,5,1⟩,
     ⟨1001,1208,1278,1280,1267,1177,169,17,0,1278,5,1⟩,
     ⟨1251,1502,1599,1605,1603,1441,247,17,0,1599,7,1⟩,
     ⟨1501,1802,1911,1930,1904,1793,403,17,0,1904,10,1⟩,
     ⟨1751,2104,2232,2235,2212,2057,559,289,0,2232,14,2⟩,
     ⟨2001,2426,2538,2545,2541,2299,689,391,0,2541,18,4⟩,
     ⟨2251,2726,2847,2865,2856,2684,793,391,0,2856,20,4⟩,
     ⟨2501,3002,3177,3195,3192,2959,923,391,0,3177,22,4⟩,
     ⟨2751,3296,3501,3520,3507,3289,923,391,0,3501,22,4⟩,
     ⟨3001,3614,3828,3835,3794,3553,923,391,0,3794,22,4⟩,
     ⟨3251,3926,4143,4145,4137,3883,923,493,0,4143,23,5⟩,
     ⟨3501,4238,4452,4460,4445,4246,923,527,0,4246,24,6⟩,
     ⟨3751,4538,4773,4785,4774,4433,1027,527,0,4774,26,6⟩,
     ⟨4001,4828,5100,5095,5096,4807,1157,527,0,5100,28,6⟩,
     ⟨4251,5156,5406,5405,5383,5093,1313,697,0,5406,32,8⟩,
     ⟨4501,5428,5724,5740,5698,5489,1313,697,0,5489,32,8⟩,
     ⟨4751,5746,6033,6065,6027,5731,1469,731,0,6033,37,9⟩,
     ⟨5001,6046,6351,6390,6342,6061,1469,731,0,6351,37,9⟩,
     ⟨5251,6358,6672,6680,6678,6413,1703,731,0,6413,39,9⟩,
     ⟨5501,6634,6999,7025,7007,6589,1781,799,0,6999,41,10⟩,
     ⟨5751,6928,7323,7350,7301,6919,1937,799,0,7323,43,10⟩,
     ⟨6001,7244,7641,7640,7644,7249,2041,799,0,7644,45,10⟩,
     ⟨6251,7516,7959,7995,7938,7568,2171,799,0,7959,47,10⟩,
     ⟨6501,7828,8277,8315,8281,7711,2249,799,0,8277,49,10⟩,
     ⟨6751,8128,8592,8610,8582,8173,2483,901,0,8582,53,11⟩,
     ⟨7001,8426,8913,8955,8904,8404,2561,901,0,8913,55,11⟩,
     ⟨7251,8726,9222,9280,9226,8723,2743,901,0,9226,57,11⟩,
     ⟨7501,9022,9543,9600,9548,9031,2873,901,0,9548,58,11⟩,
     ⟨7751,9322,9864,9925,9856,9251,2899,1003,0,9864,60,12⟩,
     ⟨8001,9614,10179,10235,10192,9581,3029,1037,0,10192,64,13⟩,
     ⟨8251,9928,10491,10570,10486,9911,3029,1037,0,10486,64,13⟩,
     ⟨8501,10238,10809,10870,10801,10219,3211,1037,0,10809,67,13⟩,
     ⟨8751,10516,11133,11190,11172,10483,3263,1037,0,10483,68,13⟩,
     ⟨9001,10826,11466,11490,11487,10813,3419,1037,0,11487,70,13⟩,
     ⟨9251,11126,11787,11815,11774,11077,3523,1037,19,11787,73,14⟩,
     ⟨9501,11414,12111,12140,12117,11374,3523,1037,19,12111,73,14⟩,
     ⟨9751,11708,12432,12455,12439,11693,3679,1037,19,12439,76,14⟩,
     ⟨10001,12016,12762,12765,12761,11869,3757,1037,19,12762,77,14⟩,
     ⟨10251,12344,13062,13070,13027,12331,3991,1139,19,12331,81,15⟩,
     ⟨10501,12626,13383,13415,13384,12617,3991,1139,19,12617,81,15⟩,
     ⟨10751,12938,13692,13735,13657,12947,4121,1139,19,13692,84,15⟩,
     ⟨11001,13256,14001,14040,14014,13189,4199,1207,19,14001,86,16⟩,
     ⟨11251,13568,14322,14330,14329,13541,4511,1207,19,14329,89,16⟩,
     ⟨11501,13862,14634,14675,14637,13816,4589,1207,19,14634,91,16⟩,
     ⟨11751,14146,14961,14995,14973,14069,4693,1207,19,14973,93,16⟩,
     ⟨12001,14444,15288,15315,15281,14333,4849,1207,19,15281,95,16⟩,
     ⟨12251,14726,15621,15645,15617,14597,4901,1207,19,15621,96,16⟩,
     ⟨12501,15014,15942,15965,15939,14971,5057,1207,19,15942,99,16⟩,
     ⟨12751,15292,16266,16310,16254,15103,5213,1207,19,15103,102,16⟩,
     ⟨13001,15586,16584,16620,16597,15587,5213,1207,19,16584,102,16⟩,
     ⟨13251,15896,16911,16920,16891,15851,5473,1207,19,16911,106,16⟩,
     ⟨13501,16196,17223,17245,17234,16181,5473,1207,19,17234,106,16⟩,
     ⟨13751,16484,17547,17570,17549,16489,5603,1241,19,17547,108,17⟩,
     ⟨14001,16792,17868,17865,17864,16819,5759,1241,19,16819,112,17⟩,
     ⟨14251,17114,18174,18185,18179,17083,5837,1241,19,18179,113,17⟩,
     ⟨14501,17408,18489,18515,18466,17501,5941,1241,19,18489,114,17⟩,
     ⟨14751,17714,18807,18835,18809,17743,5993,1241,19,18809,115,17⟩,
     ⟨15001,18016,19128,19165,19117,18007,6071,1241,19,19117,117,17⟩,
     ⟨15251,18304,19449,19490,19439,18293,6227,1343,19,19449,119,18⟩,
     ⟨15501,18598,19767,19815,19789,18601,6253,1343,19,19767,120,18⟩,
     ⟨15751,18902,20088,20155,20027,18887,6383,1411,19,18887,123,19⟩,
     ⟨16001,19202,20397,20480,20377,19184,6383,1411,19,20397,123,19⟩,
     ⟨16251,19514,20718,20785,20713,19492,6409,1411,19,20718,124,19⟩,
     ⟨16501,19816,21027,21095,21049,19723,6617,1411,361,21049,128,20⟩,
     ⟨16751,20126,21348,21415,21329,20152,6617,1411,361,21348,128,20⟩,
     ⟨17001,20446,21663,21720,21672,20449,6773,1411,361,20449,129,20⟩,
     ⟨17251,20744,21978,22045,21973,20746,6877,1411,361,21973,132,20⟩,
     ⟨17501,21044,22311,22340,22288,21076,7111,1411,361,22311,135,20⟩,
     ⟨17751,21346,22626,22660,22631,21307,7111,1513,361,22631,136,21⟩,
     ⟨18001,21664,22944,22980,22946,21571,7111,1513,361,22946,136,21⟩,
     ⟨18251,21958,23262,23295,23282,21956,7163,1649,361,23262,138,22⟩,
     ⟨18501,22262,23586,23620,23569,22198,7319,1649,361,23569,141,22⟩,
     ⟨18751,22558,23901,23935,23912,22583,7319,1649,437,23912,142,23⟩,
     ⟨19001,22858,24237,24235,24234,22847,7319,1717,437,24237,143,24⟩,
     ⟨19251,23164,24552,24560,24556,23111,7397,1717,437,7397,144,24⟩,
     ⟨19501,23486,24858,24875,24871,23309,7631,1717,437,24871,147,24⟩,
     ⟨19751,23806,25185,25180,25179,23573,7631,1717,437,25185,147,24⟩,
     ⟨20001,24082,25497,25515,25494,24079,7787,1717,437,25497,150,24⟩,
     ⟨20251,24368,25818,25840,25823,24398,7787,1717,437,25823,150,24⟩,
     ⟨20501,24674,26136,26160,26166,24629,7891,1717,437,26166,152,24⟩,
     ⟨20751,24974,26466,26475,26467,24959,7943,1717,437,26466,153,24⟩,
     ⟨21001,25282,26781,26800,26761,25223,8021,1751,437,25223,156,25⟩,
     ⟨21251,25574,27093,27115,27076,25663,8047,1819,437,27093,158,26⟩,
     ⟨21501,25874,27417,27430,27426,25817,8203,1819,551,27417,161,27⟩,
     ⟨21751,26158,27732,27780,27741,26081,8333,1819,551,27741,162,27⟩,
     ⟨22001,26458,28071,28075,28070,26477,8359,1819,551,28071,163,27⟩,
     ⟨22251,26756,28398,28395,28392,26653,8489,1819,551,28398,165,27⟩,
     ⟨22501,27088,28692,28695,28693,27071,8593,1853,551,28693,168,28⟩,
     ⟨22751,27418,28998,28995,28987,27401,8957,1853,551,28998,173,28⟩,
     ⟨23001,27686,29319,29345,29323,27676,8957,1921,551,29319,174,29⟩,
     ⟨23251,27994,29637,29660,29638,27973,8983,1921,551,29638,175,29⟩,
     ⟨23501,28286,29958,29970,29967,28303,9139,1921,551,29967,178,29⟩,
     ⟨23751,28582,30279,30300,30282,28622,9139,2159,551,28622,179,30⟩,
     ⟨24001,28892,30609,30610,30604,28886,9217,2159,551,30604,180,30⟩,
     ⟨24251,29192,30921,30940,30926,29194,9217,2159,551,30921,180,30⟩,
     ⟨24501,29534,31221,31240,31227,29546,9347,2159,551,29546,182,30⟩,
     ⟨24751,29816,31557,31575,31549,29711,9347,2227,551,31549,183,31⟩,
     ⟨25001,30118,31872,31895,31864,30041,9451,2227,551,31872,184,31⟩,
     ⟨25251,30442,32178,32200,32158,30437,9607,2329,551,32178,188,32⟩,
     ⟨25501,30728,32493,32540,32494,30613,9841,2329,551,32494,191,32⟩,
     ⟨25751,31018,32799,32865,32802,31064,9971,2329,551,32799,193,32⟩,
     ⟨26001,31348,33108,33185,33096,31361,10127,2329,551,33108,196,32⟩,
     ⟨26251,31646,33429,33500,33432,31603,10231,2329,551,31603,197,32⟩,
     ⟨26501,31952,33753,33805,33733,31933,10517,2329,551,33753,201,32⟩,
     ⟨26751,32246,34077,34105,34097,32219,10543,2329,551,34077,202,32⟩,
     ⟨27001,32528,34398,34450,34391,32549,10673,2329,551,34391,204,32⟩,
     ⟨27251,32822,34719,34795,34706,32747,10699,2329,551,34719,205,32⟩,
     ⟨27501,33134,35022,35120,35014,33077,10751,2363,551,35014,207,33⟩,
     ⟨27751,33436,35334,35445,35336,33352,10933,2363,551,35336,210,33⟩,
     ⟨28001,33736,35664,35745,35658,33671,11063,2533,551,35664,212,34⟩,
     ⟨28251,34028,35991,36060,35987,33968,11167,2533,551,35991,215,34⟩,
     ⟨28501,34354,36306,36350,36281,34331,11323,2533,551,36281,217,34⟩,
     ⟨28751,34634,36627,36685,36624,34639,11453,2533,551,36627,219,34⟩,
     ⟨29001,34936,36957,36995,36946,34859,11479,2533,551,36957,220,34⟩,
     ⟨29251,35236,37269,37315,37289,35101,11609,2533,551,37289,222,34⟩,
     ⟨29501,35536,37596,37625,37604,35519,11609,2533,551,37596,222,34⟩,
     ⟨29751,35834,37914,37940,37898,35948,11713,2533,551,35948,224,34⟩,
     ⟨30001,36152,38241,38250,38234,36157,11791,2533,551,36157,225,34⟩,
     ⟨30251,36454,38556,38575,38528,36377,11999,2567,551,38556,229,35⟩,
     ⟨30501,36758,38871,38880,38864,36773,11999,2567,551,36773,229,35⟩,
     ⟨30751,37076,39189,39200,39193,37048,12077,2567,551,39193,230,35⟩,
     ⟨31001,37346,39513,39535,39522,37279,12259,2567,551,39513,233,35⟩,
     ⟨31251,37666,39831,39840,39816,37631,12311,2567,551,39831,234,35⟩,
     ⟨31501,37966,40134,40165,40152,37972,12337,2669,551,37972,236,36⟩,
     ⟨31751,38278,40452,40475,40467,38258,12571,2771,551,40452,240,37⟩,
     ⟨32001,38566,40782,40790,40768,38533,12779,2771,551,38533,243,37⟩,
     ⟨32251,38872,41088,41115,41104,38797,13039,2771,551,41104,247,37⟩,
     ⟨32501,39142,41424,41445,41419,39083,13117,2771,551,41424,249,37⟩,
     ⟨32751,39428,41742,41780,41741,39281,13273,2771,551,41741,252,37⟩,
     ⟨33001,39712,42063,42105,42077,39677,13403,2839,551,42077,255,38⟩,
     ⟨33251,40006,42393,42415,42392,40007,13429,2839,551,42393,256,38⟩,
     ⟨33501,40318,42702,42740,42707,40282,13507,2839,551,42707,258,38⟩,
     ⟨33751,40624,43026,43040,43022,40601,13663,2839,551,43022,260,38⟩,
     ⟨34001,40916,43359,43365,43344,40799,13819,2839,551,43359,262,38⟩,
     ⟨34251,41206,43668,43700,43673,41129,13949,2839,551,43673,264,38⟩,
     ⟨34501,41504,43992,44025,43988,41371,14027,2839,551,43988,265,38⟩,
     ⟨34751,41812,44307,44330,44303,41789,14053,2941,551,44307,267,39⟩,
     ⟨35001,42122,44628,44645,44618,42097,14053,2941,551,42097,267,39⟩,
     ⟨35251,42418,44943,44970,44947,42416,14183,2941,551,44947,269,39⟩,
     ⟨35501,42716,45258,45310,45241,42724,14183,3043,551,45258,270,40⟩,
     ⟨35751,43018,45558,45640,45542,43087,14339,3043,551,45558,273,40⟩,
     ⟨36001,43336,45879,45950,45871,43307,14521,3043,551,45871,275,40⟩,
     ⟨36251,43622,46209,46275,46207,43538,14521,3077,551,46209,276,41⟩,
     ⟨36501,43922,46527,46590,46522,43879,14599,3077,589,46527,279,42⟩,
     ⟨36751,44228,46839,46900,46837,44231,14807,3077,589,44231,281,42⟩,
     ⟨37001,44516,47163,47225,47173,44407,14989,3077,589,47163,284,42⟩,
     ⟨37251,44816,47469,47560,47488,44792,15041,3077,589,47488,285,42⟩,
     ⟨37501,45104,47802,47890,47803,45067,15041,3077,589,47803,285,42⟩,
     ⟨37751,45398,48141,48200,48132,45386,15119,3077,589,48141,287,42⟩,
     ⟨38001,45686,48456,48530,48461,45551,15457,3077,589,48461,291,42⟩,
     ⟨38251,45982,48774,48855,48776,45947,15457,3077,589,48776,291,42⟩,
     ⟨38501,46268,49107,49160,49091,46321,15613,3077,589,49107,293,42⟩,
     ⟨38751,46562,49431,49500,49427,46486,15613,3077,589,49431,293,42⟩,
     ⟨39001,46892,49746,49790,49721,46871,15769,3077,589,49721,295,42⟩,
     ⟨39251,47162,50073,50130,50071,47179,15769,3077,589,50073,295,42⟩,
     ⟨39501,47464,50373,50460,50379,47498,15847,3247,589,47498,298,43⟩,
     ⟨39751,47788,50703,50755,50701,47773,15899,3281,589,50701,300,44⟩,
     ⟨40001,48086,51033,51065,51037,48037,15977,3281,589,51033,301,44⟩,
     ⟨40251,48382,51351,51380,51338,48367,16081,3349,589,51351,304,45⟩,
     ⟨40501,48682,51663,51705,51653,48686,16211,3383,589,51653,307,46⟩,
     ⟨40751,48968,51981,52030,51996,48983,16237,3383,589,51981,308,46⟩,
     ⟨41001,49264,52302,52350,52297,49313,16393,3587,589,52302,311,47⟩,
     ⟨41251,49568,52608,52670,52633,49643,16549,3587,589,52633,313,47⟩,
     ⟨41501,49852,52956,53005,52934,49709,16627,3587,589,52956,315,47⟩,
     ⟨41751,50152,53268,53315,53263,50149,16757,3587,703,53268,318,48⟩,
     ⟨42001,50432,53586,53660,53599,50413,16783,3587,703,50413,319,48⟩,
     ⟨42251,50734,53919,53960,53921,50633,16861,3791,703,53919,321,49⟩,
     ⟨42501,51034,54246,54270,54257,50963,16913,3791,703,54246,322,49⟩,
     ⟨42751,51326,54564,54595,54572,51227,17147,3791,703,54572,326,49⟩,
     ⟨43001,51622,54879,54915,54866,51623,17251,3791,703,54879,328,49⟩,
     ⟨43251,51916,55197,55245,55209,51953,17251,3791,703,55209,328,49⟩,
     ⟨43501,52208,55521,55570,55538,52184,17407,3791,703,55538,330,49⟩,
     ⟨43751,52496,55851,55895,55853,52481,17537,3791,703,55851,332,49⟩,
     ⟨44001,52804,56169,56210,56154,52778,17719,3791,703,56169,335,49⟩,
     ⟨44251,53096,56487,56525,56497,53108,17719,3859,703,56497,336,50⟩,
     ⟨44501,53414,56811,56830,56798,53317,17849,3893,703,56811,340,51⟩,
     ⟨44751,53702,57123,57150,57141,53581,18031,3893,779,53581,343,52⟩,
     ⟨45001,53992,57441,57490,57449,53933,18083,3893,779,57449,344,52⟩,
     ⟨45251,54286,57762,57815,57757,54274,18239,3893,779,57762,346,52⟩,
     ⟨45501,54602,58083,58130,58072,54571,18239,3893,779,54571,346,52⟩,
     ⟨45751,54926,58389,58430,58366,54956,18499,3893,779,58366,350,52⟩,
     ⟨46001,55204,58722,58755,58716,55187,18499,3893,779,58722,350,52⟩,
     ⟨46251,55502,59037,59075,59052,55451,18629,3893,779,59052,353,52⟩,
     ⟨46501,55786,59358,59400,59381,55693,18707,4063,779,59381,356,54⟩,
     ⟨46751,56086,59688,59715,59703,56078,18707,4063,779,59688,356,54⟩,
     ⟨47001,56402,60003,60035,60004,56342,18863,4063,779,60003,358,54⟩,
     ⟨47251,56696,60324,60345,60326,56716,18863,4097,779,56716,359,55⟩,
     ⟨47501,56992,60642,60675,60662,56969,18863,4267,779,60642,360,56⟩,
     ⟨47751,57308,60972,60980,60949,57233,18889,4369,779,60949,362,57⟩,
     ⟨48001,57622,61281,61290,61299,57563,18889,4369,779,61299,362,57⟩,
     ⟨48251,57902,61599,61645,61586,57871,18941,4471,779,61599,364,58⟩,
     ⟨48501,58214,61926,61935,61929,58201,18967,4471,779,61926,365,58⟩,
     ⟨48751,58504,62247,62265,62251,58487,19097,4471,779,62251,366,58⟩,
     ⟨49001,58778,62571,62600,62573,58784,19253,4573,779,62571,369,59⟩,
     ⟨49251,59062,62898,62935,62902,58993,19279,4607,779,62902,371,60⟩,
     ⟨49501,59354,63222,63250,63231,59279,19357,4607,779,63231,373,60⟩,
     ⟨49751,59644,63558,63565,63546,59642,19409,4607,779,63558,374,60⟩] (by decide +kernel) (by decide +kernel)

theorem checked : moves init 49999 = last := by
  rw [show 49999 = 249 + 49750 by decide,moves_add,first249,remaining]

end Wheel369.Start

/- Proof that these certificates compute the original sequence. -/
section

open Finset Original369 OMA.S_oeis_a369272

namespace Wheel369.Start

def ps : Finset ℕ := {2,3,5,7,11,13,17,19}

theorem ps_mem {p : ℕ} :
    p ∈ ps ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  simp [ps]

theorem ps_ge {p : ℕ} (hp : p ∈ ps) : 2 ≤ p := by rw [ps_mem] at hp; omega

theorem mark_eq (s : E) (x : ℕ) :
    mark s x = true ↔ ∃ p ∈ ps, x ≤ front s p ∧ p ∣ x := by
  simp [ps, mark, cut_iff, front, or_assoc]

theorem which_ok {n : ℕ} (hn : 2 ≤ n) :
    which (Nat.mul n (a (n-1))) = 0 ∨
    which (Nat.mul n (a (n-1))) ∈ ps ∧ which (Nat.mul n (a (n-1))) = pr n := by
  have hs := scan_spec hn (show Pattern n (a (n-1)) from .inl rfl)
  cases he : scan (Nat.mul n (a (n-1))) <;> rw [he] at hs <;> dsimp only at hs <;>
    simp only [which, he, ps_mem] <;> try solve | rw [hs]; decide
  have hpp := prime_info hn
  have cases' : pr n = 13 ∨ pr n = 17 ∨ pr n = 19 ∨ 20 ≤ pr n := by
    by_cases hb : 20 ≤ pr n
    · tauto
    exact (by decide : ∀ r < 20, Nat.Prime r → 13 ≤ r →
      r = 13 ∨ r = 17 ∨ r = 19 ∨ 20 ≤ r) _ (by omega) hpp.1 hs
  have g (p : ℕ) (hp : p.Prime) :
      (dv (Nat.mul n (a (n-1))) p = false → pr n ≤ p) ∧
      (dv (Nat.mul n (a (n-1))) p = true → pr n ≠ p) := by
    constructor
    · intro h
      apply pr_le hp
      rw [← dv_iff, ← Nat.mul_eq, h]
      simp
    · intro h he
      apply hpp.2
      rw [he]
      exact dv_iff.mp h
  have h13 := g 13 (by decide)
  have h17 := g 17 (by decide)
  have h19 := g 19 (by decide)
  grind

theorem put_facts {p : ℕ} (hp : p ∈ ps) (s : E) (y : ℕ) :
    (put s p y).n = s.n+1 ∧ (put s p y).z = y ∧
    (put s p y).h = s.h + (if 13 ≤ p then 1 else 0) ∧
    (put s p y).j = s.j + (if 17 ≤ p then 1 else 0) ∧
    front (put s p y) p = y := by
  rcases ps_mem.mp hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [put, front, Nat.add_eq]

set_option maxHeartbeats 800000 in
theorem put_other {p r : ℕ} (hp : p ∈ ps) (hr : r ∈ ps) (hne : r ≠ p) (s : E) (y : ℕ) :
    front (put s p y) r = front s r := by
  rcases ps_mem.mp hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases ps_mem.mp hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | contradiction

structure Sound (s : E) : Prop where
  start : 2 ≤ s.n
  prev : s.z = a (s.n-1)
  divisor : ∀ p ∈ ps, p ∣ front s p
  used : ∀ x, 1 < x → (mark s x = true ↔ x ∈ past s.n)
  h13 : s.h = #(fires 13 s.n)
  h17 : s.j = #(fires 17 s.n)

theorem init_ok : Sound init := by
  refine ⟨by decide, rfl, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases ps_mem.mp hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact dvd_zero _
  · intro x hx
    rw [mark_eq]
    have he : past init.n = {1} := by rfl
    rw [he, mem_singleton]
    rw [← mark_eq]
    simp only [mark, cut_iff, Bool.or_eq_true, init]
    omega
  · simp [fires,init]
  · simp [fires,init]

theorem put_ok {s : E} (hs : Sound s) {p : ℕ} (hp : p ∈ ps)
    (he : pr s.n = p) {y : ℕ}
    (hy : y = seek (mark s) p (front s p + p) 64) (hpos : 0 < y) :
    Sound (put s p y) := by
  have hh : a s.n = y := by
    refine pick hs.start he (hs.divisor p hp) hy hpos ?_ ?_
    · intro x hx hd hl
      have hx' := (ps_ge hp).trans (Nat.le_of_dvd hx hd)
      exact (hs.used x hx').1 ((mark_eq _ _).2 ⟨p,hp,hl,hd⟩)
    · intro x hd hf _
      exact hs.used x ((ps_ge hp).trans (Nat.le_of_dvd (by omega) hd))
  obtain ⟨hen,hez,heh,hej,hef⟩ := put_facts hp s y
  have hny : p ∣ y := by rw [← hh,← he]; exact (next_spec hs.start).2
  have hfy : front s p ≤ y := by
    subst y
    exact (Nat.le_add_right _ _).trans
      (seek_ok hpos (dvd_add (hs.divisor p hp) (dvd_refl p))).1
  refine ⟨by rw [hen]; exact Nat.le_succ_of_le hs.start, by simpa [hen,hez] using hh.symm,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : r=p
    · rwa [h,hef]
    · rw [put_other hp hr h]; exact hs.divisor r hr
  · intro x hx
    rw [hen, updated hs.start he hh (by omega : 0 < x), ← hs.used x hx,
      mark_eq, mark_eq]
    constructor
    · rintro ⟨r,hr,hf,hd⟩
      by_cases h : r=p
      · subst r; rw [hef] at hf;exact .inr ⟨hf,hd⟩
      rw [put_other hp hr h] at hf
      exact .inl ⟨r,hr,hf,hd⟩
    · rintro (⟨r,hr,hf,hd⟩|⟨hf,hd⟩)
      · refine ⟨r,hr,?_,hd⟩
        by_cases h : r=p
        · subst r;rw [hef];exact hf.trans hfy
        · rwa [put_other hp hr h]
      · exact ⟨p,hp,by rwa [hef],hd⟩
  · rw [heh,hen,fire_step _ hs.start,hs.h13,he]
  · rw [hej,hen,fire_step _ hs.start,hs.h17,he]

theorem advance_ok {s : E} (h : Sound s) (hl : 0 < (advance s).z) :
    Sound (advance s) := by
  have hw := which_ok h.start
  rw [← h.prev] at hw
  unfold advance at *
  dsimp only at *
  rcases hw with hw|⟨hw,hp⟩
  · rw [hw] at hl
    exact absurd hl (show ¬0 < (0:ℕ) by decide)
  · refine put_ok h hw hp.symm rfl ?_
    rwa [(put_facts hw _ _).2.1] at hl

theorem moves_ok {s : E} (hs : Sound s) (m : ℕ) (h : 0 < (moves s m).z) :
    Sound (moves s m) := by
  have pos (j : ℕ) (hj : j ≤ m) : 0 < (moves s j).z := by
    apply moves_live _ (m-j)
    rwa [← moves_add, Nat.add_sub_of_le hj]
  clear h
  induction m with
  | zero => exact hs
  | succ m ih =>
    have h := advance_ok (ih fun j hj ↦ pos j (by omega))
    have hl := pos (m+1) le_rfl
    rw [moves_add] at hl ⊢
    exact h hl

end Wheel369.Start

end

/- Translation of the two families of frontiers. -/
section

namespace Wheel369

def tick : ℕ := 1018710
def slow : ℕ := 1219680
def fast : ℕ := 1302840

def bias (s : W) : ℕ :=
  if s.z ≤ 1 then 0 else if s.z ≤ s.a ∨ s.z ≤ s.e then slow else fast

def lift (k j : ℕ) (s : W) : W :=
  ⟨s.n+tick*k, s.a+slow*k, s.b+fast*k, s.c+fast*k, s.d+fast*k,
    s.e+slow*k, s.z+bias s*k, s.h+7326*k, j⟩

theorem dv_shift {p w : ℕ} (h : p ∣ w) (x : ℕ) :
    dv (x+w) p = dv x p := by
  apply Bool.eq_iff_iff.mpr
  rw [dv_iff, dv_iff, ← Nat.dvd_add_iff_left h]

theorem cut_shift {p w : ℕ} (h : p ∣ w) (x f : ℕ) :
    cut (x+w) p (f+w) = cut x p f := by
  apply Bool.eq_iff_iff.mpr
  rw [cut_iff, cut_iff, add_le_add_iff_right, ← Nat.dvd_add_iff_left h]

theorem g_shift (b c d k x : ℕ) :
    gtest (b+fast*k) (c+fast*k) (d+fast*k) (x+fast*k) = gtest b c d x := by
  unfold gtest
  rw [cut_shift (dvd_mul_of_dvd_left (by decide : 3 ∣ fast) k),
    cut_shift (dvd_mul_of_dvd_left (by decide : 5 ∣ fast) k),
    cut_shift (dvd_mul_of_dvd_left (by decide : 7 ∣ fast) k)]

theorem h_shift (a e k x : ℕ) :
    htest (a+slow*k) (e+slow*k) (x+slow*k) = htest a e x := by
  unfold htest
  rw [cut_shift (dvd_mul_of_dvd_left (by decide : 2 ∣ slow) k),
    cut_shift (dvd_mul_of_dvd_left (by decide : 11 ∣ slow) k),
    dv_shift (dvd_mul_of_dvd_left (by decide : 3 ∣ slow) k),
    dv_shift (dvd_mul_of_dvd_left (by decide : 5 ∣ slow) k),
    dv_shift (dvd_mul_of_dvd_left (by decide : 7 ∣ slow) k)]

theorem seek_shift {g g' : ℕ → Bool} {w : ℕ} (hg : ∀ x, g' (x+w) = g x)
    {p x r : ℕ} (hh : 0 < seek g p x r) :
    seek g' p (x+w) r = seek g p x r + w := by
  induction r generalizing x with
  | zero => simp [seek] at hh
  | succ r ih =>
    rw [seek] at hh
    rw [seek, seek, hg]
    cases h : g x <;> simp only [h] at hh ⊢
    rw [show Nat.add (x+w) p = Nat.add x p+w by simp only [Nat.add_eq];omega]
    exact ih hh

theorem bias_cases (s : W) : bias s = 0 ∨ bias s = slow ∨ bias s = fast := by
  unfold bias
  split_ifs <;> tauto

theorem scan_shift (s : W) (k j : ℕ) :
    scan (Nat.mul (lift k j s).n (lift k j s).z) = scan (Nat.mul s.n s.z) := by
  have hh (p : ℕ) (hp : p ∣ 2310) :
      dv (Nat.mul (lift k j s).n (lift k j s).z) p = dv (Nat.mul s.n s.z) p := by
    have h1 : 2310 ∣ tick*k := dvd_mul_of_dvd_left (by decide) _
    have h2 : 2310 ∣ bias s*k := by
      apply dvd_mul_of_dvd_left
      rcases bias_cases s with h|h|h <;> rw [h] <;> decide
    simp only [lift, Nat.mul_eq]
    rw [add_mul, mul_add, ← dv_shift
      (dvd_mul_of_dvd_right (hp.trans h2) s.n) (s.n*s.z)]
    exact dv_shift (dvd_mul_of_dvd_left (hp.trans h1) _) _
  unfold scan
  rw [hh 2 (by decide),hh 3 (by decide),hh 5 (by decide),
    hh 7 (by decide),hh 11 (by decide)]

def charge (s : W) (k : ℕ) : ℕ :=
  match scan (Nat.mul s.n s.z) with
  | .big => if 13 ∣ (s.n + tick*k) * (s.z + bias s*k) then 1 else 0
  | _ => 0

theorem one_charge (s : W) (k : ℕ) : charge s k + s.h ≤ (step s).h := by
  cases he : scan (Nat.mul s.n s.z) <;> simp only [charge, he, step, Nat.add_eq] <;>
    first | omega | (split;all_goals omega)

theorem no_three (x y d : ℕ) (hd : ¬13 ∣ d) (k : ℕ) :
    ¬ (13 ∣ (x+tick*k)*(y+d*k) ∧ 13 ∣ (x+tick*(k+1))*(y+d*(k+1)) ∧
       13 ∣ (x+tick*(k+2))*(y+d*(k+2))) := by
  simp only [(by decide : Nat.Prime 13).dvd_mul]
  simp only [mul_add, mul_one]
  unfold tick
  omega

theorem triple (s : W) (k : ℕ) (hh : 0 < (step s).z) :
    charge s k + charge s (k+1) + charge s (k+2) + 2*s.h ≤ 2*(step s).h := by
  cases he : scan (Nat.mul s.n s.z) <;>
    simp only [charge,he,step,Nat.add_eq] at hh ⊢ <;> try omega
  have h1 : ¬ s.z ≤ 1 := by
    intro hs
    rw [← Nat.ble_eq] at hs
    rw [hs] at hh
    contradiction
  have hd : ¬13 ∣ bias s := by
    unfold bias
    rw [if_neg h1]
    split <;> decide
  have := no_three s.n s.z (bias s) hd k
  split_ifs <;> omega

end Wheel369

end

/- Compatibility of translation with a full step. -/
section

namespace Wheel369

set_option maxHeartbeats 750000 in
theorem step_lift (s : W) (k j : ℕ) (hv : Valid (step s)) :
    step (lift k j s) = lift k (j + charge s k) (step s) := by
  have hl := hv.1
  have hr := hv.2
  unfold Room at hr
  cases he : scan (Nat.mul s.n s.z)
  · have hb : bias (step s) = slow := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (h_shift s.a s.e k) hl
    rw [show Nat.add s.a 2 + slow * k =
      Nat.add (s.a+slow*k) 2 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = fast := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (g_shift s.b s.c s.d k) hl
    rw [show Nat.add s.b 3 + fast * k =
      Nat.add (s.b+fast*k) 3 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = fast := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (g_shift s.b s.c s.d k) hl
    rw [show Nat.add s.c 5 + fast * k =
      Nat.add (s.c+fast*k) 5 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = fast := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (g_shift s.b s.c s.d k) hl
    rw [show Nat.add s.d 7 + fast * k =
      Nat.add (s.d+fast*k) 7 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hb : bias (step s) = slow := by
      unfold bias
      simp only [step,he] at hr ⊢
      split_ifs <;> first | rfl | omega
    simp only [step,he] at hl
    have h := seek_shift (h_shift s.a s.e k) hl
    rw [show Nat.add s.e 11 + slow * k =
      Nat.add (s.e+slow*k) 11 by simp only [Nat.add_eq];omega] at h
    conv_lhs => unfold step
    simp only [scan_shift, he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,h,Nat.add_eq,add_zero]
    congr 1; omega
  · have hz : ¬s.z ≤ 1 := by
      intro h
      rw [← Nat.ble_eq] at h
      simp only [step,he,h] at hl
      contradiction
    have hz' : Nat.ble s.z 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq];exact hz
    have hy : Nat.ble (s.z + bias s*k) 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq];omega
    have hb : bias (step s) = 0 := by simp only [step,he,hz',bias];simp
    conv_lhs => unfold step
    simp only [scan_shift,he]
    conv_rhs => unfold lift
    rw [hb]
    simp only [step,he,charge,lift,hz',hy]
    simp only [Nat.mul_eq,Nat.add_eq,zero_mul,add_zero]
    cases hd : dv ((s.n+tick*k)*(s.z+bias s*k)) 13
    · have hdiv : ¬13 ∣ (s.n+tick*k)*(s.z+bias s*k) := by rw [← dv_iff,hd];simp
      rw [if_neg hdiv];congr 1 <;> omega
    · rw [if_pos (dv_iff.mp hd)];congr 1 <;> omega

theorem valid_lift (s : W) (k j : ℕ) (hv : Valid s)
    (hj : 175*(j+64) ≤ s.n+tick*k) : Valid (lift k j s) := by
  obtain ⟨hl,hr⟩ := hv
  unfold Valid Room at *
  simp only [lift, tick, slow, fast] at *
  omega

end Wheel369

end

/- Three-period bound on the count of gates of size at least 17. -/
section

namespace Wheel369

def fees (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => fees k i + charge (run second i) k

def countAt (T : ℕ) : ℕ → ℕ
  | 0 => 2332
  | k+1 => countAt T k + fees k T

theorem run_step (s : W) (i : ℕ) : run s (i+1) = step (run s i) := by
  rw [run_add]
  rfl

variable {T : ℕ}

theorem lap (h : Path second third) (ht : T = tick) : run second T = third := by
  rw [show T = third.n - second.n from ht];exact h.2.1

theorem around (h : Path second third) {i : ℕ} (hi : i ≤ tick) :
    Valid (run second i) := h.2.2 i hi

theorem fee_le (k i : ℕ) : fees k i + second.h ≤ (run second i).h := by
  induction i with
  | zero => simp [fees,run]
  | succ i ih =>
    have := one_charge (run second i) k
    rw [fees, run_step]
    omega

theorem fee_sum (h : Path second third) (k : ℕ) {i : ℕ} (hi : i ≤ tick) :
    fees k i + fees (k+1) i + fees (k+2) i + 2 * second.h ≤ 2 * (run second i).h := by
  induction i with
  | zero => simp [fees,run]
  | succ i ih =>
    have h0 := (around h hi).1
    rw [run_step] at h0
    have := triple (run second i) k h0
    have := ih (by omega)
    rw [fees, fees, fees, run_step]
    omega

theorem fee_bound (h : Path second third) (ht : T = tick) (k : ℕ) : fees k T ≤ 7326 := by
  have e := fee_le k T
  rw [lap h ht] at e
  change _ + 15786 ≤ 23112 at e
  omega

theorem fee_triple (h : Path second third) (ht : T = tick) (k : ℕ) :
    countAt T (k+3) ≤ countAt T k + 14652 := by
  have e := fee_sum h k (le_of_eq ht)
  rw [lap h ht] at e
  change _ + 2 * 15786 ≤ 2 * 23112 at e
  rw [countAt, countAt, countAt]
  omega

theorem count_bound (h : Path second third) (ht : T = tick) (k : ℕ) :
    175*(countAt T (k+1) + 64) ≤ second.n + tick * k := by
  change _ ≤ 2217600 + 1018710 * k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [countAt, countAt]
      have := fee_bound h ht 0
      omega
    | 1 =>
      rw [countAt, countAt, countAt]
      have := fee_bound h ht 0
      have := fee_bound h ht 1
      omega
    | 2 =>
      have e := fee_triple h ht 0
      rw [countAt] at e
      change countAt T (2+1) ≤ 2332 + 14652 at e
      omega
    | k+3 =>
      have := fee_triple h ht (k+1)
      rw [show k + 3 + 1 = k+1+3 by omega]
      have := ih k (by omega)
      omega

theorem fee_mono (k : ℕ) : Monotone (fees k) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [fees]
  omega

theorem period_run (h : Path second third) (_ht : T = tick) (k : ℕ) {i : ℕ} (hi : i ≤ tick) :
    run (lift k (countAt T k) second) i =
      lift k (countAt T k + fees k i) (run second i) := by
  induction i with
  | zero => simp [fees, run]
  | succ i ih =>
    have hw := around h hi
    rw [run_step] at hw
    rw [run_step, ih (by omega), step_lift _ _ _ hw, run_step, fees, add_assoc]

theorem period_valid (h : Path second third) (ht : T = tick) (k : ℕ) {i : ℕ} (hi : i ≤ tick) :
    Valid (run (lift k (countAt T k) second) i) := by
  rw [period_run h ht k hi]
  refine valid_lift _ _ _ (around h hi) ?_
  have hc := count_bound h ht k
  rw [countAt] at hc
  rw [run_n]
  have := fee_mono k (show i ≤ T by omega)
  omega

theorem lift_step_end (k j : ℕ) : lift k j third = lift (k+1) j second := by
  have he : bias second = fast := by decide
  have ht : bias third = fast := by decide
  simp only [lift,he,ht]
  simp only [second,third,tick,slow,fast]
  congr 1 <;> omega

theorem cycle_start (h : Path second third) (ht : T = tick) (k : ℕ) :
    run second (T*k) = lift k (countAt T k) second := by
  induction k with
  | zero => simp [run,lift,second,countAt]
  | succ k ih =>
    rw [mul_add, mul_one, run_add, ih, period_run h ht _ (le_of_eq ht), lap h ht, lift_step_end,
      countAt]

theorem valid_forever (h0 : Path first second) (h : Path second third) (i : ℕ) :
    Valid (run first i) := by
  by_cases hi : i ≤ second.n - first.n
  · exact h0.2.2 _ hi
  let j := i - (second.n - first.n)
  have hj : i = second.n - first.n + (tick*(j/tick) + j%tick) := by
    rw [Nat.div_add_mod]
    dsimp [j]
    omega
  rw [hj, run_add, h0.2.1, run_add, cycle_start h rfl]
  exact period_valid h rfl _ (Nat.mod_lt _ (by decide : 0 < tick)).le

end Wheel369

end

/- Passage from the initial segment to the five-frontier invariant. -/
section

open Finset Original369 OMA.S_oeis_a369272

namespace Wheel369

def mark5 (s : W) (x : ℕ) : Bool :=
  cut x 2 s.a || cut x 3 s.b || cut x 5 s.c || cut x 7 s.d || cut x 11 s.e

structure State (s : W) : Prop where
  hn : 50001 ≤ s.n
  prev : Pattern s.n s.z
  divs : 2 ∣ s.a ∧ 3 ∣ s.b ∧ 5 ∣ s.c ∧ 7 ∣ s.d ∧ 11 ∣ s.e
  used : ∀ x, 1 < x → Small x → (mark5 s x = true ↔ x ∈ past s.n)
  h13 : s.h = #(fires 13 s.n)
  h17 : s.j = #(fires 17 s.n)
  bound : ∀ i, 1 ≤ i → i < s.n → 2*a i ≤ 3*s.n

theorem extend_bound {n : ℕ} (h : ∀ i, 1 ≤ i → i < n → 2*a i ≤ 3*n)
    (ha : 2*a n ≤ 3*(n+1)) : ∀ i, 1 ≤ i → i < n+1 → 2*a i ≤ 3*(n+1) := by
  intro i h1 h2
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with rfl|hi
  · exact ha
  have := h i h1 hi
  omega

theorem first_state : State first := by
  have hl : 0 < (Start.moves Start.init 49999).z := by rw [Start.checked]; decide
  have hs := Start.moves_ok Start.init_ok 49999 hl
  rw [Start.checked] at hs
  refine ⟨by decide,.inl hs.prev,by decide,?_,hs.h13,hs.h17,?_⟩
  · intro x hx sm
    change _ ↔ x ∈ past Start.last.n
    rw [← hs.used x hx]
    simp only [Start.last,Start.mark,first,mark5,Bool.or_eq_true,cut_iff]
    unfold Small at sm
    omega
  · intro i hi hi'
    have ha : a i ∈ past Start.last.n := (past_mem hs.start).2 ⟨i,hi,hi',rfl⟩
    by_cases h : 1 < a i
    · have hm := (hs.used _ h).2 ha
      simp only [Start.last,Start.mark,Bool.or_eq_true,cut_iff] at hm
      change 2*a i ≤ 3*50001
      omega
    change 2*a i ≤ 3*50001
    omega

theorem filled {s : W} (v : Valid s) {x : ℕ} (sm : Small x) (hx : 8*x ≤ 9*s.n) :
    mark5 s x = true := by
  have hr := v.2
  unfold Room at hr
  simp only [mark5,Bool.or_eq_true,cut_iff]
  unfold Small at sm
  omega

end Wheel369

end

/- Preservation at small gates. -/
section

open Finset Original369 OMA.S_oeis_a369272
namespace Wheel369

set_option maxHeartbeats 1000000 in
theorem gate2 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f2) (pg : pr s.n = 2) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (htest s.a s.e) 2 (s.a+2) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.a + 2 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d2 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inl hx)]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inl hx)]
      simp only [mark5,htest,Bool.or_eq_true,cut_iff,dv_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,y,s.b,s.c,s.d,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨hd,d3,d5,d7,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate3 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f3) (pg : pr s.n = 3) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (gtest s.b s.c s.d) 3 (s.b+3) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.b + 3 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d3 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inl hx))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inl hx))]
      simp only [mark5,gtest,Bool.or_eq_true,cut_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,y,s.c,s.d,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,hd,d5,d7,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate5 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f5) (pg : pr s.n = 5) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (gtest s.b s.c s.d) 5 (s.c+5) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.c + 5 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d5 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inl hx)))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inl hx)))]
      simp only [mark5,gtest,Bool.or_eq_true,cut_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,s.b,y,s.d,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,d3,hd,d7,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate7 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f7) (pg : pr s.n = 7) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (gtest s.b s.c s.d) 7 (s.d+7) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.d + 7 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d7 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inl hx))))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inl hx))))]
      simp only [mark5,gtest,Bool.or_eq_true,cut_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,s.b,s.c,y,s.e,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,d3,d5,hd,d11⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

set_option maxHeartbeats 1000000 in
theorem gate11 {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .f11) (pg : pr s.n = 11) : State (step s) := by
  simp only [step,he,Nat.add_eq] at u ⊢
  generalize hy : seek (htest s.a s.e) 11 (s.e+11) 16 = y at u ⊢
  have hr := v.2
  have hu := u.2
  have hy0 : 0 < y := u.1
  simp only [Room] at hr hu
  obtain ⟨d2,d3,d5,d7,d11⟩ := h.divs
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hge : s.e + 11 ≤ y := by
    rw [← hy] at hy0 ⊢
    exact seek_ge hy0
  have ha : a s.n = y := by
    refine pick hn pg d11 hy.symm hy0 ?_ ?_
    · intro x hpos hx hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inr hx))))]
      simp only [mark5,Bool.or_eq_true,cut_iff]
      tauto
    · intro x hx hgt hle
      rw [← h.used x (by omega) (show Small x from .inr (.inr (.inr (.inr hx))))]
      simp only [mark5,htest,Bool.or_eq_true,cut_iff,dv_iff]
      omega
  have hd := (next_spec hn).2
  rw [pg,ha] at hd
  change State ⟨s.n+1,s.a,s.b,s.c,s.d,y,y,s.h,s.j⟩
  refine ⟨Nat.le_succ_of_le h.hn,.inl ha.symm,⟨d2,d3,d5,d7,hd⟩,?_,?_,?_,?_⟩
  · intro x hpos sm
    simp only [mark5,Bool.or_eq_true,cut_iff]
    rw [updated hn pg ha (by omega), ← h.used x hpos sm]
    simp only [mark5,Bool.or_eq_true,cut_iff]
    omega
  · simp only [fire_step 13 hn, pg, ← h.h13]
    norm_num
  · simp only [fire_step 17 hn, pg, ← h.h17]
    norm_num
  · exact extend_bound h.bound (by omega)

end Wheel369

end

/- Preservation at large gates. -/
section

open Finset Original369 OMA.S_oeis_a369272

namespace Wheel369

theorem debit {s : W} (hn : 2 ≤ s.n) (pg : 13 ≤ pr s.n) (hz : s.z = a (s.n-1)) :
    dv (Nat.mul s.n s.z) 13 = true ↔ 17 ≤ pr s.n := by
  rw [dv_iff, Nat.mul_eq, hz]
  constructor
  · intro hd
    by_contra! h
    obtain ⟨hpp, hnd⟩ := prime_info hn
    have he : pr s.n = 13 :=
      (by decide : ∀ r < 17, Nat.Prime r → 13 ≤ r → r = 13) _ h hpp pg
    rw [he] at hnd
    contradiction
  · intro h
    exact smaller (by decide) (by omega)

theorem big_step {s : W} (h : State s) (v : Valid s) (u : Valid (step s))
    (he : scan (Nat.mul s.n s.z) = .big) (pg : 13 ≤ pr s.n) : State (step s) := by
  have hn : 2 ≤ s.n := le_trans (by decide) h.hn
  have hr := v.2
  unfold Room at hr
  have ha := high_small h.hn pg h.bound (by rw [← h.h13]; omega) (by rw [← h.h17]; omega)
  have hbig : ¬ Small (a s.n) := by
    intro sm
    have hpos : 1 < a s.n :=
      (prime_info hn).1.two_le.trans (Nat.le_of_dvd (positive _ (by omega)) (next_spec hn).2)
    exact (next_spec hn).1 ((h.used _ hpos sm).1 (filled v sm ha))
  have hz : Nat.ble s.z 1 = false := by
    cases e : Nat.ble s.z 1
    · rfl
    have := u.1
    simp only [step,he,e] at this
    contradiction
  have hprev : s.z = a (s.n-1) := h.prev.resolve_right fun heq ↦ by
    rw [heq.1] at hz
    contradiction
  have hj := debit hn pg hprev
  simp only [step,he,hz,Nat.add_eq]
  refine ⟨Nat.le_succ_of_le h.hn,.inr ⟨rfl,hbig⟩,h.divs,?_,?_,?_,?_⟩
  · intro x hpos sm
    have hne : x ≠ a s.n := by rintro rfl; contradiction
    change mark5 s x = true ↔ x ∈ past (s.n+1)
    rw [past_step hn,mem_insert, h.used _ hpos sm,or_iff_right hne]
  · simp only [fire_step 13 hn, if_pos pg, ← h.h13]
  · simp only [fire_step 17 hn, ← hj, ← h.h17]
    cases dv (Nat.mul s.n s.z) 13 <;> rfl
  · exact extend_bound h.bound (by omega)

end Wheel369

end

/- The invariant holds forever and identifies the term at each period boundary. -/
section

open Finset Original369 OMA.S_oeis_a369272
namespace Wheel369

theorem real_step {s : W} (h : State s) (v : Valid s) (u : Valid (step s)) :
    State (step s) := by
  have pg := scan_spec (le_trans (by decide) h.hn) h.prev
  cases he : scan (Nat.mul s.n s.z) <;> rw [he] at pg <;> dsimp only at pg
  · exact gate2 h v u he pg
  · exact gate3 h v u he pg
  · exact gate5 h v u he pg
  · exact gate7 h v u he pg
  · exact gate11 h v u he pg
  · exact big_step h v u he pg

theorem states (h0 : Path first second) (h : Path second third) (i : ℕ) :
    State (run first i) := by
  induction i with
  | zero => exact first_state
  | succ i ih =>
    rw [run_step]
    apply real_step ih (valid_forever h0 h i)
    rw [← run_step]
    exact valid_forever h0 h _

theorem advance {s t : W} (h : Path s t) (hs : ∀ i, State (run s i)) (j : ℕ) :
    State (run t j) := by
  have r := hs (t.n - s.n + j)
  rw [run_add,h.2.1] at r
  exact r

theorem aligned (h0 : Path first second) (h : Path second third) (k : ℕ) :
    a (2217600 + tick*k - 1) = 2834655 + fast*k := by
  have ht := advance h0 (states h0 h) (tick*k)
  rw [cycle_start h rfl] at ht
  have hp := ht.prev
  have hb : bias second = fast := by decide
  simp only [lift,hb] at hp
  change Pattern (2217600 + tick*k) (2834655 + fast*k) at hp
  exact (hp.resolve_right (by rintro ⟨e,_⟩;omega)).symm

theorem small_seen (h0 : Path first second) (h : Path second third) {m : ℕ} (hm : 1 < m)
    (sm : Small m) : ∃ i, 1 ≤ i ∧ a i = m := by
  have st := states h0 h m
  have hv := valid_forever h0 h m
  have hn : (run first m).n = 50001 + m := run_n first m
  have mem := (st.used m hm sm).1 (filled hv sm (by omega))
  obtain ⟨i,hi,_,he⟩ := (past_mem (by omega)).1 mem
  exact ⟨i,hi,he⟩

end Wheel369

end

/- Arithmetic progressions furnishing each large gate. -/
section

open Original369 Finset
namespace Wheel369

theorem beyond {p : ℕ} (hp : p.Prime) (hp' : 13 ≤ p) : ¬p ∣ 2310 := by
  rw [show 2310 = 2*3*5*7*11 by decide]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem good_offset {p : ℕ} (hp : p.Prime) (hp' : 13 ≤ p) :
    ∃ i : ℕ, ¬p ∣ (2217600 + tick*i) * (2834655 + fast*i) := by
  by_contra! h
  apply beyond hp hp'
  have hd := Nat.dvd_gcd (h 0) (h 1)
  exact hp.dvd_of_dvd_pow (dvd_trans hd (by decide : _ ∣ 2310^3))

theorem crt_late {R M : ℕ} (hr : 0 < R) (hm : 0 < M) (co : M.Coprime R)
    (c K : ℕ) : ∃ j, K ≤ c + M*j ∧ R ∣ c + M*j := by
  obtain ⟨b,hc,hb⟩ := Nat.chineseRemainder co c 0
  let w := M * R * (K+c)
  have hw : K+c ≤ w := Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hr)
  have hd : M ∣ w := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd' : R ∣ w := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : c ≡ b+w [MOD M] := by
    simpa only [add_zero] using hc.symm.add (Nat.modEq_zero_iff_dvd.mpr hd).symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega)).1 he
  have eq : c + M*j = b+w := by omega
  refine ⟨j,by omega,?_⟩
  rw [eq]
  exact dvd_add (Nat.modEq_zero_iff_dvd.mp hb) hd'

theorem schedule {p : ℕ} (hp : p.Prime) (hp' : 13 ≤ p) (K : ℕ) :
    ∃ k, K ≤ 2217600 + tick*k ∧ ¬p ∣ (2217600 + tick*k) * (2834655 + fast*k) ∧
      ∀ r : ℕ, r.Prime → r < p → r ∣ 2217600 + tick*k := by
  let S := (smalls p).filter (fun r ↦ 13 ≤ r)
  have hS (r) (hr : r ∈ S) : r < p ∧ r.Prime ∧ 13 ≤ r := by
    rw [show S = _ from rfl, mem_filter, mem_smalls] at hr
    exact ⟨hr.1.1,hr.1.2,hr.2⟩
  have hR : 0 < piP S := piP_pos fun r hr ↦ (hS r hr).2.1
  have hc : (tick*p).Coprime (piP S) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hrp,hpr,hr'⟩ := hS r hr
    refine Nat.Coprime.mul_left (Nat.Coprime.symm (hpr.coprime_iff_not_dvd.2 ?_))
      ((Nat.coprime_primes hp hpr).2 (by omega))
    intro hd
    exact beyond hpr hr' (hpr.dvd_of_dvd_pow (dvd_trans hd (by decide : tick ∣ 2310^3)))
  obtain ⟨i,hi⟩ := good_offset hp hp'
  obtain ⟨j,hk,hj⟩ := crt_late hR (Nat.mul_pos (by decide) hp.pos) hc (2217600+tick*i) K
  let k := i+p*j
  have hn : 2217600+tick*k = 2217600+tick*i+tick*p*j := by unfold k; ring
  rw [← hn] at hk hj
  refine ⟨k,hk,?_,?_⟩
  · have hki : k ≡ i [MOD p] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p j)).add_left i
    have eq := ((hki.mul_left tick).add_left 2217600).mul ((hki.mul_left fast).add_left 2834655)
    exact fun hd ↦ hi ((eq.dvd_iff (dvd_refl p)).1 hd)
  · intro r hr hrp
    by_cases ht : 13 ≤ r
    · exact dvd_trans (show r ∣ piP S from dvd_prod_of_mem (fun x ↦ x)
        (mem_filter.mpr ⟨mem_smalls.mpr ⟨hrp,hr⟩,ht⟩)) hj
    have e : r ∣ 2217600 ∧ r ∣ tick :=
      (by decide : ∀ r < 13, Nat.Prime r → r ∣ 2217600 ∧ r ∣ tick) r (by omega) hr
    exact dvd_add e.1 (dvd_mul_of_dvd_left e.2 k)

end Wheel369

end

/- Surjectivity and bijectivity. -/
section

open Original369 OMA.S_oeis_a369272
namespace Wheel369

theorem occurs (h0 : Path first second) (h : Path second third) {p : ℕ}
    (hp : p.Prime) (hp' : 13 ≤ p) (K : ℕ) :
    ∃ n, 2 ≤ n ∧ K ≤ n ∧ pr n = p := by
  obtain ⟨k,hk,hd,hf⟩ := schedule hp hp' K
  let n := 2217600 + tick*k
  have hn : 2 ≤ n := by unfold n;omega
  have hnd : ¬p ∣ n*a (n-1) := by unfold n;rw [aligned h0 h]; exact hd
  refine ⟨n,hn,hk,le_antisymm (pr_le hp hnd) ?_⟩
  by_contra! hlt
  exact (prime_info hn).2 (dvd_mul_of_dvd_left (hf _ (prime_info hn).1 hlt) _)

theorem large_seen (h0 : Path first second) (h : Path second third) {m : ℕ}
    (hm : 1 < m) (hs : ¬ Small m) : ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  have hp' : 13 ≤ p := by
    by_contra! hh
    have e : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 :=
      (by decide : ∀ r < 13, Nat.Prime r → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11) p hh hp
    rcases e with rfl|rfl|rfl|rfl|rfl <;> unfold Small at hs <;> tauto
  let f : ℕ → ℕ := fun i ↦ a (i+1)
  have inj : Function.Injective f := by
    intro i j e
    exact Nat.succ.inj (Original369.injective (i:=i+1) (j:=j+1) (by omega) (by omega) e)
  obtain ⟨K,hK⟩ := ((Set.finite_Iic m).preimage (f:=f) inj.injOn).bddAbove
  obtain ⟨n,hn,hkn,he⟩ := occurs h0 h hp hp' (K+2)
  have hm' : m ∈ past n := by
    by_contra hmem
    have hl := least hn (by omega : 0 < m) hmem (he.symm ▸ hd)
    have hb : n - 1 ≤ K := hK (show f (n-1) ≤ m by
      unfold f
      rwa [Nat.sub_add_cancel (by omega)])
    omega
  obtain ⟨i,hi,_,e⟩ := (past_mem hn).1 hm'
  exact ⟨i,hi,e⟩

theorem complete (h0 : Path first second) (h : Path second third) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun i hi ↦ positive i hi,fun _ hi _ hj he ↦ Original369.injective hi hj he,?_⟩
  intro m hm
  change 1 ≤ m at hm
  change ∃ i, 1 ≤ i ∧ a i = m
  rcases eq_or_lt_of_le hm with rfl|hm
  · exact ⟨1,le_rfl,rfl⟩
  by_cases sm : Small m
  · exact small_seen h0 h hm sm
  · exact large_seen h0 h hm sm

end Wheel369

end

/- Cover the transient and one complete period. -/
namespace Wheel369

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block1 : Path first ⟨484584,581342,619242,619285,619241,581251,619285,3458,529⟩ :=
  Batch.certify 1329
    [⟨51330,61552,65571,65575,65569,61534,61552,386,63⟩,
     ⟨52659,63136,67269,67285,67284,63107,67269,392,63⟩,
     ⟨53988,64766,68958,68965,68964,64768,64766,401,65⟩,
     ⟨55317,66334,70641,70735,70651,66253,70735,408,68⟩,
     ⟨56646,67906,72366,72430,72359,67859,67859,415,70⟩,
     ⟨57975,69472,74088,74135,74074,69476,74135,423,70⟩,
     ⟨59304,71102,75792,75815,75761,71027,75815,428,71⟩,
     ⟨60633,72718,77466,77500,77462,72743,77500,440,73⟩,
     ⟨61962,74308,79167,79195,79163,74338,74308,447,73⟩,
     ⟨63291,75934,80859,80880,80843,75889,80859,458,74⟩,
     ⟨64620,77536,82557,82555,82544,77627,77536,465,75⟩,
     ⟨65949,79144,84237,84265,84252,79178,84237,475,75⟩,
     ⟨67278,80726,85953,85975,85946,80597,80726,486,76⟩,
     ⟨68607,82268,87663,87705,87654,82258,87663,497,78⟩,
     ⟨69936,83864,89373,89380,89369,83831,83864,505,79⟩,
     ⟨71265,85478,91059,91085,91028,85481,91059,513,80⟩,
     ⟨72594,87092,92748,92775,92729,87043,92775,523,81⟩,
     ⟨73923,88684,94449,94460,94423,88726,94449,533,81⟩,
     ⟨75252,90224,96156,96180,96152,90277,90224,548,84⟩,
     ⟨76581,91786,97869,97920,97853,91663,97869,557,85⟩,
     ⟨77910,93376,99573,99595,99589,93346,93376,565,87⟩,
     ⟨79239,94996,101271,101280,101276,94963,101271,572,89⟩,
     ⟨80568,96622,102963,102970,102956,96569,96622,580,90⟩,
     ⟨81897,98204,104652,104685,104657,98186,104685,591,90⟩,
     ⟨83226,99832,106341,106385,106337,99737,99832,597,91⟩,
     ⟨84555,101426,108036,108105,108031,101299,108105,605,92⟩,
     ⟨85884,103034,109722,109740,109732,103037,109740,623,96⟩,
     ⟨87213,104632,111423,111425,111412,104621,111425,635,98⟩,
     ⟨88542,106208,113112,113160,113099,106238,113160,642,99⟩,
     ⟨89871,107776,114813,114880,114814,107767,114814,656,102⟩,
     ⟨91200,109346,116532,116575,116529,109153,116575,668,105⟩,
     ⟨92529,110884,118248,118275,118251,110891,118275,679,105⟩,
     ⟨93858,112472,119928,120015,119931,112442,112472,691,106⟩,
     ⟨95187,114038,121647,121695,121646,114059,121695,701,107⟩,
     ⟨96516,115618,123366,123370,123368,115621,123368,715,107⟩,
     ⟨97845,117214,125058,125065,125062,117161,125065,727,107⟩,
     ⟨99174,118798,126738,126795,126749,118822,118798,735,108⟩,
     ⟨100503,120374,128427,128550,128429,120307,128427,745,111⟩,
     ⟨101832,121948,130152,130230,130144,121924,130230,754,112⟩,
     ⟨103161,123496,131862,131980,131866,123497,131866,760,114⟩,
     ⟨104490,125084,133581,133695,133574,124993,125084,762,114⟩,
     ⟨105819,126668,135291,135390,135296,126599,135291,770,116⟩,
     ⟨107148,128246,137013,137080,137011,128326,128246,774,117⟩,
     ⟨108477,129884,138717,138725,138691,129833,138717,786,118⟩,
     ⟨109806,131512,140388,140415,140378,131494,140388,797,119⟩,
     ⟨111135,133088,142077,142150,142072,133111,142077,805,120⟩,
     ⟨112464,134704,143751,143855,143738,134651,134704,817,121⟩,
     ⟨113793,136252,145473,145550,145467,136279,145473,830,124⟩,
     ⟨115122,137864,147183,147225,147168,137819,137864,839,126⟩,
     ⟨116451,139414,148896,148930,148904,139337,148904,850,128⟩,
     ⟨117780,140986,150609,150645,150598,140998,140986,857,129⟩,
     ⟨119109,142622,152286,152325,152243,142582,152325,872,130⟩,
     ⟨120438,144224,153957,154030,153951,144232,144224,882,132⟩,
     ⟨121767,145792,155679,155725,155687,145783,155679,891,134⟩,
     ⟨123096,147386,157371,157430,157381,147367,147386,901,136⟩,
     ⟨124425,148976,159081,159110,159082,148984,159110,911,136⟩,
     ⟨125754,150632,160752,160755,160741,150623,160755,927,137⟩,
     ⟨127083,152248,162441,162455,162428,152251,162455,934,137⟩,
     ⟨128412,153872,164133,164135,164129,153659,153872,944,140⟩,
     ⟨129741,155474,165819,165855,165823,155441,165819,948,141⟩,
     ⟨131070,157106,167511,167515,167510,157102,157106,959,143⟩,
     ⟨132399,158696,169194,169245,169197,158642,169245,969,144⟩,
     ⟨133728,160316,170868,170930,170877,160303,170930,981,146⟩,
     ⟨135057,161894,172587,172625,172571,161909,172587,989,147⟩,
     ⟨136386,163504,174288,174305,174307,163493,174307,997,148⟩,
     ⟨137715,165128,175974,175980,175973,165143,175974,1008,150⟩,
     ⟨139044,166708,177681,177705,177674,166727,177681,1012,151⟩,
     ⟨140373,168334,179364,179385,179354,168344,179385,1023,152⟩,
     ⟨141702,169982,181044,181050,181027,169994,181050,1033,154⟩,
     ⟨143031,171628,182709,182740,182693,171589,182693,1045,154⟩,
     ⟨144360,173182,184413,184445,184422,173129,173182,1058,157⟩,
     ⟨145689,174782,186108,186150,186109,174691,186108,1070,159⟩,
     ⟨147018,176332,187788,187915,187789,176341,187915,1080,160⟩,
     ⟨148347,177986,189474,189565,189462,177958,189474,1093,163⟩,
     ⟨149676,179558,191154,191290,191156,179531,191156,1104,165⟩,
     ⟨151005,181162,192873,192930,192871,181148,192873,1118,167⟩,
     ⟨152334,182746,194562,194670,194572,182732,194670,1123,167⟩,
     ⟨153663,184348,196251,196375,196231,184327,196251,1135,170⟩,
     ⟨154992,185978,197943,198025,197967,185933,185978,1143,171⟩,
     ⟨156321,187612,199659,199660,199661,187561,199659,1152,172⟩,
     ⟨157650,189194,201354,201390,201341,189211,201390,1159,173⟩,
     ⟨158979,190822,203037,203075,203049,190817,203037,1167,173⟩,
     ⟨160308,192382,204756,204800,204736,192247,204800,1178,174⟩,
     ⟨161637,193946,206481,206500,206486,193787,206500,1185,175⟩,
     ⟨162966,195514,208176,208215,208166,195481,208166,1196,177⟩,
     ⟨164295,197114,209859,209945,209853,197131,209859,1202,177⟩,
     ⟨165624,198682,211569,211670,211568,198649,198682,1210,178⟩,
     ⟨166953,200294,213264,213350,213269,200233,213264,1219,178⟩,
     ⟨168282,201872,214956,215090,214949,201707,215090,1230,179⟩,
     ⟨169611,203404,216681,216800,216692,203401,203401,1240,179⟩,
     ⟨170940,204998,218391,218480,218393,205018,204998,1248,180⟩,
     ⟨172269,206548,220119,220185,220136,206558,220185,1255,182⟩,
     ⟨173598,208172,221844,221850,221837,208076,221850,1262,185⟩,
     ⟨174927,209744,223548,223550,223552,209737,223550,1271,186⟩,
     ⟨176256,211324,225234,225285,225246,211277,211277,1280,187⟩,
     ⟨177585,212906,226929,227005,226926,212861,227005,1290,190⟩,
     ⟨178914,214474,228633,228705,228641,214423,214474,1304,191⟩,
     ⟨180243,216046,230358,230400,230356,215941,230400,1313,192⟩,
     ⟨181572,217598,232068,232130,232057,217558,232130,1322,194⟩,
     ⟨182901,219202,233742,233840,233751,219109,233751,1333,196⟩,
     ⟨184230,220768,235458,235540,235459,220693,235540,1345,197⟩,
     ⟨185559,222346,237186,237195,237181,222277,237186,1356,199⟩,
     ⟨186888,223952,238872,238905,238882,223883,238905,1363,202⟩,
     ⟨188217,225518,240591,240615,240569,225566,240591,1370,203⟩,
     ⟨189546,227116,242289,242315,242298,227128,227116,1376,203⟩,
     ⟨190875,228674,243972,244095,243978,228679,244095,1385,204⟩,
     ⟨192204,230252,245688,245800,245679,230219,245800,1395,205⟩,
     ⟨193533,231844,247374,247515,247373,231836,247374,1403,205⟩,
     ⟨194862,233458,249036,249240,249032,233552,249240,1412,207⟩,
     ⟨196191,235066,250746,250930,250754,234971,250754,1420,207⟩,
     ⟨197520,236576,252477,252685,252469,236588,236576,1428,207⟩,
     ⟨198849,238178,254196,254345,254191,238117,254196,1438,208⟩,
     ⟨200178,239716,255942,256025,255948,239756,239716,1443,209⟩,
     ⟨201507,241334,257667,257675,257663,241307,257667,1452,212⟩,
     ⟨202836,242924,259374,259375,259364,242869,259364,1459,215⟩,
     ⟨204165,244568,261042,261055,261016,244574,261055,1470,218⟩,
     ⟨205494,246214,262719,262720,262717,246136,246214,1480,219⟩,
     ⟨206823,247826,264384,264435,264362,247841,264435,1494,220⟩,
     ⟨208152,249386,266097,266135,266098,249392,249386,1504,222⟩,
     ⟨209481,250954,267789,267900,267757,250921,267789,1513,225⟩,
     ⟨210810,252508,269514,269610,269521,252461,252508,1518,226⟩,
     ⟨212139,254098,271242,271290,271243,254078,271242,1523,227⟩,
     ⟨213468,255698,272952,272960,272944,255673,272960,1533,232⟩,
     ⟨214797,257338,274623,274655,274631,257312,274623,1540,233⟩,
     ⟨216126,258898,276342,276375,276332,258896,1,1548,236⟩,
     ⟨217455,260522,278031,278035,278026,260513,278035,1562,238⟩,
     ⟨218784,262126,279723,279725,279699,262163,262126,1573,240⟩,
     ⟨220113,263726,281394,281445,281372,263681,281445,1586,242⟩,
     ⟨221442,265316,283116,283120,283094,265243,283120,1594,243⟩,
     ⟨222771,266902,284811,284850,284774,266849,284811,1601,244⟩,
     ⟨224100,268504,286494,286555,286468,268532,286555,1609,244⟩,
     ⟨225429,270106,288213,288215,288211,270094,288213,1618,247⟩,
     ⟨226758,271696,289911,289915,289912,271678,271696,1628,247⟩,
     ⟨228087,273278,291609,291635,291599,273251,291609,1636,248⟩,
     ⟨229416,274864,293292,293375,293293,274868,293293,1643,249⟩,
     ⟨230745,276434,295032,295050,295022,276397,295032,1653,251⟩,
     ⟨232074,278102,296706,296705,296702,277981,296705,1662,253⟩,
     ⟨233403,279704,298386,298410,298382,279697,298410,1672,253⟩,
     ⟨234732,281236,300108,300135,300097,281248,300135,1683,257⟩,
     ⟨236061,282802,301821,301860,301833,282689,301821,1689,258⟩,
     ⟨237390,284446,303504,303510,303478,284449,303510,1702,260⟩,
     ⟨238719,286078,305166,305205,305193,285967,305205,1714,261⟩,
     ⟨240048,287642,306861,306930,306866,287639,287642,1725,262⟩,
     ⟨241377,289244,308559,308625,308553,289256,308625,1735,265⟩,
     ⟨242706,290824,310272,310340,310296,290719,310296,1739,266⟩,
     ⟨244035,292388,311994,312045,311997,292391,311994,1747,268⟩,
     ⟨245364,293942,313701,313785,313719,293843,293942,1755,269⟩,
     ⟨246693,295508,315426,315490,315434,295471,315490,1762,270⟩,
     ⟨248022,297118,317121,317185,317107,297011,297118,1772,271⟩,
     ⟨249351,298724,318816,318855,318808,298727,318816,1783,272⟩,
     ⟨250680,300362,320493,320530,320474,300388,300362,1795,275⟩,
     ⟨252009,301958,322191,322205,322196,301939,322191,1807,276⟩,
     ⟨253338,303574,323886,323910,323869,303413,323910,1815,277⟩,
     ⟨254667,305134,325581,325600,325584,305162,325581,1830,280⟩,
     ⟨255996,306694,327288,327310,327306,306746,327306,1840,280⟩,
     ⟨257325,308314,328992,329005,328958,308341,329005,1849,281⟩,
     ⟨258654,309902,330693,330710,330694,309749,309902,1858,284⟩,
     ⟨259983,311506,332391,332410,332381,311443,332391,1864,284⟩,
     ⟨261312,313084,334083,334135,334082,313049,313084,1873,284⟩,
     ⟨262641,314716,335766,335800,335741,314743,314743,1884,285⟩,
     ⟨263970,316292,337482,337500,337477,316283,337500,1893,287⟩,
     ⟨265299,317914,339168,339195,339157,317944,339195,1900,288⟩,
     ⟨266628,319534,340848,340895,340844,319451,340895,1910,290⟩,
     ⟨267957,321128,342543,342600,342538,321134,342543,1918,292⟩,
     ⟨269286,322702,344253,344305,344246,322663,322702,1929,292⟩,
     ⟨270615,324274,345942,346045,345926,324236,346045,1939,293⟩,
     ⟨271944,325922,347616,347740,347627,325897,347740,1943,293⟩,
     ⟨273273,327484,349338,349450,349307,327547,349338,1949,296⟩,
     ⟨274602,329078,351039,351160,351029,328988,329078,1958,296⟩,
     ⟨275931,330668,352761,352820,352779,330583,352779,1966,299⟩,
     ⟨277260,332272,354477,354480,354459,332288,354477,1977,301⟩,
     ⟨278589,333814,356181,356215,356174,333806,356215,1989,302⟩,
     ⟨279918,335372,357894,357945,357917,335324,357945,1994,302⟩,
     ⟨281247,336976,359577,359660,359569,337007,359577,2004,305⟩,
     ⟨282576,338542,361287,361385,361291,338459,338542,2013,309⟩,
     ⟨283905,340136,362994,363075,362978,340021,362994,2023,310⟩,
     ⟨285234,341746,364704,364710,364707,341671,341746,2035,311⟩,
     ⟨286563,343316,366411,366410,366415,343321,366411,2046,311⟩,
     ⟨287892,344938,368082,368105,368088,344861,368105,2059,312⟩,
     ⟨289221,346534,369768,369825,369754,346544,346544,2069,313⟩,
     ⟨290550,348176,371436,371510,371413,348139,371510,2082,316⟩,
     ⟨291879,349736,373149,373215,373142,349756,373215,2090,319⟩,
     ⟨293208,351298,374832,374990,374829,351263,374990,2099,320⟩,
     ⟨294537,352876,376539,376680,376544,352847,376680,2110,322⟩,
     ⟨295866,354436,378258,378375,378273,354442,378273,2119,323⟩,
     ⟨297195,356042,379956,380085,379967,356059,380085,2125,323⟩,
     ⟨298524,357638,381702,381730,381689,357533,381730,2132,326⟩,
     ⟨299853,359174,383427,383435,383432,359183,383435,2143,328⟩,
     ⟨301182,360806,385101,385150,385077,360833,360806,2150,329⟩,
     ⟨302511,362422,386787,386850,386771,362351,386771,2158,331⟩,
     ⟨303840,364066,388452,388530,388451,364078,388530,2167,334⟩,
     ⟨305169,365642,390159,390265,390131,365651,390265,2174,336⟩,
     ⟨306498,367226,391869,391950,391874,367246,367226,2181,338⟩,
     ⟨307827,368806,393597,393635,393589,368797,393597,2190,340⟩,
     ⟨309156,370448,395259,395305,395276,370403,370448,2201,340⟩,
     ⟨310485,372068,396972,396985,396956,371998,396985,2209,341⟩,
     ⟨311814,373708,398616,398700,398594,373571,398700,2224,344⟩,
     ⟨313143,375286,400308,400390,400316,375199,400390,2238,346⟩,
     ⟨314472,376862,402012,402070,402024,376948,402070,2247,347⟩,
     ⟨315801,378464,403746,403745,403739,378323,403746,2257,349⟩,
     ⟨317130,380078,405423,405430,405412,380083,380078,2267,351⟩,
     ⟨318459,381614,407133,407165,407148,381601,407133,2279,351⟩,
     ⟨319788,383198,408834,408885,408828,383119,408885,2289,351⟩,
     ⟨321117,384838,410526,410535,410529,384802,410526,2298,352⟩,
     ⟨322446,386438,412227,412245,412202,386441,386438,2303,352⟩,
     ⟨323775,388082,413907,413910,413903,388069,413907,2312,353⟩,
     ⟨325104,389684,415602,415615,415583,389686,415615,2320,354⟩,
     ⟨326433,391292,417291,417335,417284,391193,417335,2326,355⟩,
     ⟨327762,392852,419007,419045,419013,392843,392852,2332,355⟩,
     ⟨329091,394376,420744,420800,420742,394339,420742,2338,356⟩,
     ⟨330420,396002,422424,422465,422422,395989,422465,2350,359⟩,
     ⟨331749,397612,424128,424135,424123,397529,424128,2362,360⟩,
     ⟨333078,399214,425802,425825,425803,399256,425825,2375,360⟩,
     ⟨334407,400814,427518,427515,427511,400763,427518,2383,361⟩,
     ⟨335736,402386,429234,429225,429240,402358,429240,2388,361⟩,
     ⟨337065,403976,430926,430965,430927,403931,430965,2393,361⟩,
     ⟨338394,405562,432627,432665,432621,405548,405562,2404,363⟩,
     ⟨339723,407144,434334,434355,434329,407132,434334,2415,364⟩,
     ⟨341052,408722,436038,436080,436037,408683,408722,2422,366⟩,
     ⟨342381,410336,437736,437760,437731,410201,437736,2433,368⟩,
     ⟨343710,411904,439443,439445,439453,411917,411904,2441,368⟩,
     ⟨345039,413498,441114,441180,441147,413512,441114,2450,368⟩,
     ⟨346368,415084,442803,442920,442799,415063,415084,2463,369⟩,
     ⟨347697,416662,444504,444645,444493,416636,444504,2471,369⟩,
     ⟨349026,418234,446232,446305,446257,418253,446257,2480,373⟩,
     ⟨350355,419824,447954,448005,447937,419848,447954,2485,373⟩,
     ⟨351684,421436,449643,449690,449666,421454,421436,2492,374⟩,
     ⟨353013,423058,451332,451370,451318,423071,451332,2505,376⟩,
     ⟨354342,424576,453054,453120,453047,424567,453120,2516,378⟩,
     ⟨355671,426152,454761,454830,454748,426107,426107,2527,381⟩,
     ⟨357000,427796,456429,456505,456414,427801,427796,2538,381⟩,
     ⟨358329,429406,458106,458215,458087,429407,458106,2548,383⟩,
     ⟨359658,430996,459801,459910,459809,431002,430996,2557,384⟩,
     ⟨360987,432616,461493,461615,461503,432608,461493,2562,386⟩,
     ⟨362316,434222,463206,463250,463211,434258,463211,2574,387⟩,
     ⟨363645,435818,464922,464935,464926,435809,464935,2583,388⟩,
     ⟨364974,437434,466614,466625,466592,437371,466625,2593,389⟩,
     ⟨366303,439034,468309,468310,468307,439043,468309,2603,392⟩,
     ⟨367632,440612,470004,470040,470001,440627,470040,2612,394⟩,
     ⟨368961,442138,471738,471760,471751,442079,471738,2620,396⟩,
     ⟨370290,443756,473433,473475,473431,443729,443756,2624,396⟩,
     ⟨371619,445352,475131,475140,475111,445357,475131,2640,399⟩,
     ⟨372948,446962,476823,476830,476833,446897,446962,2648,401⟩,
     ⟨374277,448534,478497,478560,478513,448481,478497,2662,401⟩,
     ⟨375606,450118,480216,480260,480214,450098,480214,2671,402⟩,
     ⟨376935,451688,481899,482010,481859,451693,481899,2681,407⟩,
     ⟨378264,453322,483591,483665,483567,453343,453322,2691,407⟩,
     ⟨379593,454934,485271,485380,485261,454883,485271,2700,408⟩,
     ⟨380922,456556,486954,487040,486962,456566,487040,2714,411⟩,
     ⟨382251,458158,488679,488690,488663,458183,488679,2721,411⟩,
     ⟨383580,459808,490353,490365,490343,459866,459808,2731,412⟩,
     ⟨384909,461386,492039,492115,492044,461329,492115,2739,413⟩,
     ⟨386238,462998,493728,493830,493696,462979,493830,2746,415⟩,
     ⟨387567,464566,495459,495490,495467,464563,495459,2755,417⟩,
     ⟨388896,466196,497139,497200,497147,466169,466196,2761,418⟩,
     ⟨390225,467846,498822,498855,498827,467863,498855,2768,419⟩,
     ⟨391554,469456,500523,500560,500521,469436,469456,2774,421⟩,
     ⟨392883,471028,502224,502265,502236,471031,502224,2784,421⟩,
     ⟨394212,472652,503928,503950,503923,472483,503950,2791,421⟩,
     ⟨395541,474248,505623,505625,505631,474221,505631,2803,422⟩,
     ⟨396870,475816,507318,507360,507311,475739,475816,2814,422⟩,
     ⟨398199,477398,509022,509065,509019,477389,509065,2824,424⟩,
     ⟨399528,478966,510717,510805,510706,478984,478966,2830,426⟩,
     ⟨400857,480556,512418,512495,512393,480568,512418,2845,428⟩,
     ⟨402186,482176,514086,514200,514073,482273,482273,2854,429⟩,
     ⟨403515,483752,515799,515915,515809,483736,515799,2860,429⟩,
     ⟨404844,485344,517497,517610,517517,485309,485344,2870,429⟩,
     ⟨406173,486944,519231,519260,519211,486893,519231,2881,430⟩,
     ⟨407502,488462,520956,520990,520968,488422,520990,2890,432⟩,
     ⟨408831,490102,522639,522640,522641,490127,522639,2902,435⟩,
     ⟨410160,491692,524343,524375,524321,491678,491692,2908,436⟩,
     ⟨411489,493298,526029,526045,526022,493273,526029,2921,440⟩,
     ⟨412818,494932,527679,527790,527674,494923,494932,2928,443⟩,
     ⟨414147,496532,529383,529485,529361,496529,529383,2935,444⟩,
     ⟨415476,498166,531093,531125,531062,498157,498166,2946,447⟩,
     ⟨416805,499792,532779,532780,532777,499774,532779,2957,449⟩,
     ⟨418134,501394,534456,534485,534443,501358,534485,2973,450⟩,
     ⟨419463,502954,536157,536200,536158,502909,536200,2984,452⟩,
     ⟨420792,504502,537858,537930,537859,504548,537930,2996,455⟩,
     ⟨422121,506162,539544,539560,539553,506143,539553,3008,456⟩,
     ⟨423450,507742,541242,541305,541247,507727,541305,3013,460⟩,
     ⟨424779,509294,542961,543035,542976,509267,542961,3019,462⟩,
     ⟨426108,510922,544653,544715,544649,510829,510922,3029,463⟩,
     ⟨427437,512474,546369,546420,546364,512479,546369,3040,464⟩,
     ⟨428766,514072,548073,548095,548072,514019,514072,3052,466⟩,
     ⟨430095,515656,549747,549825,549752,515702,549825,3062,467⟩,
     ⟨431424,517226,551469,551530,551453,517253,517226,3071,468⟩,
     ⟨432753,518834,553158,553210,553189,518837,553158,3080,470⟩,
     ⟨434082,520418,554874,554910,554869,520333,520418,3091,474⟩,
     ⟨435411,522016,556569,556610,556577,521917,556577,3099,475⟩,
     ⟨436740,523664,558258,558270,558236,523622,558258,3109,477⟩,
     ⟨438069,525316,559929,559935,559930,525338,559935,3116,478⟩,
     ⟨439398,526912,561633,561630,561631,526867,526912,3127,481⟩,
     ⟨440727,528568,563307,563310,563311,528506,563307,3133,481⟩,
     ⟨442056,530204,564963,565010,564942,530233,530204,3145,482⟩,
     ⟨443385,531806,566658,566705,566657,531751,566658,3155,483⟩,
     ⟨444714,533434,568326,568410,568337,533269,533434,3167,484⟩,
     ⟨446043,535046,570033,570045,570024,535084,570045,3179,485⟩,
     ⟨447372,536612,571728,571795,571718,536558,571795,3189,487⟩,
     ⟨448701,538234,573411,573450,573412,538219,538219,3202,490⟩,
     ⟨450030,539872,575112,575120,575113,539858,575120,3206,490⟩,
     ⟨451359,541454,576819,576815,576814,541376,576819,3218,491⟩,
     ⟨452688,543058,578499,578535,578487,543059,543058,3226,492⟩,
     ⟨454017,544618,580197,580260,580216,544643,580260,3235,492⟩,
     ⟨455346,546244,581892,581945,581896,546293,581896,3242,495⟩,
     ⟨456675,547832,583608,583615,583604,547811,583615,3253,499⟩,
     ⟨458004,549434,585321,585320,585312,549329,549434,3259,499⟩,
     ⟨459333,551066,586977,587015,586978,551056,587015,3270,500⟩,
     ⟨460662,552662,588663,588695,588672,552607,552662,3286,504⟩,
     ⟨461991,554258,590358,590405,590366,554213,590358,3295,505⟩,
     ⟨463320,555848,592062,592105,592067,555841,592105,3303,506⟩,
     ⟨464649,557444,593757,593825,593761,557359,593757,3311,509⟩,
     ⟨465978,559036,595449,595555,595441,559009,559036,3317,509⟩,
     ⟨467307,560612,597189,597190,597184,560659,597190,3326,511⟩,
     ⟨468636,562256,598866,598860,598864,562276,598864,3337,512⟩,
     ⟨469965,563872,600546,600570,600551,563816,600546,3348,512⟩,
     ⟨471294,565468,602238,602250,602224,565466,602250,3363,515⟩,
     ⟨472623,567016,603933,604020,603946,567017,604020,3368,516⟩,
     ⟨473952,568564,605658,605740,605654,568469,605740,3377,518⟩,
     ⟨475281,570146,607389,607410,607397,570163,607397,3382,519⟩,
     ⟨476610,571756,609072,609095,609077,571813,609095,3394,523⟩,
     ⟨477939,573338,610788,610805,610778,573331,610788,3402,526⟩,
     ⟨479268,574978,612459,612495,612437,574981,574978,3412,526⟩,
     ⟨480597,576602,614139,614180,614131,576587,614139,3422,527⟩,
     ⟨481926,578188,615834,615905,615839,578138,615839,3430,527⟩,
     ⟨483255,579746,617544,617605,617533,579601,617605,3446,528⟩] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block2 : Path ⟨484584,581342,619242,619285,619241,581251,619285,3458,529⟩ ⟨917838,1101902,1172547,1172575,1172542,1101848,1101902,6548,982⟩ :=
  Batch.certify 1329
    [⟨485913,582938,620943,620950,620956,582901,620950,3469,530⟩,
     ⟨487242,584522,622653,622655,622629,584573,584522,3479,530⟩,
     ⟨488571,586142,624321,624350,624316,586091,624316,3494,534⟩,
     ⟨489900,587732,626001,626065,626003,587708,587732,3505,535⟩,
     ⟨491229,589346,627693,627765,627697,589336,627765,3512,535⟩,
     ⟨492558,590924,629406,629465,629398,590876,629465,3522,539⟩,
     ⟨493887,592498,631113,631165,631099,592471,631113,3533,540⟩,
     ⟨495216,594088,632808,632865,632821,594077,1,3541,541⟩,
     ⟨496545,595654,634518,634565,634522,595661,634565,3553,546⟩,
     ⟨497874,597308,636192,636235,636188,597311,636235,3563,547⟩,
     ⟨499203,598894,637872,637950,637868,598928,637950,3576,548⟩,
     ⟨500532,600506,639591,639590,639583,600479,600506,3588,550⟩,
     ⟨501861,602092,641298,641295,641291,602107,602107,3595,550⟩,
     ⟨503190,603766,642948,642955,642922,603779,642955,3610,554⟩,
     ⟨504519,605428,644607,644625,644609,605407,644625,3620,557⟩,
     ⟨505848,607106,646266,646295,646261,607079,646295,3630,557⟩,
     ⟨507177,608722,647937,647985,647941,608696,647937,3644,559⟩,
     ⟨508506,610306,649632,649660,649663,610324,649663,3655,559⟩,
     ⟨509835,611906,651342,651365,651322,611831,651342,3666,561⟩,
     ⟨511164,613472,653031,653105,653051,613492,613472,3672,562⟩,
     ⟨512493,615082,654756,654780,654752,615043,654780,3678,562⟩,
     ⟨513822,616612,656487,656515,656481,616561,616612,3685,562⟩,
     ⟨515151,618238,658182,658180,658147,618266,618266,3694,563⟩,
     ⟨516480,619832,659859,659900,659862,619729,619832,3707,564⟩,
     ⟨517809,621398,661557,661585,661556,621412,661585,3722,566⟩,
     ⟨519138,622994,663234,663315,663229,622963,663315,3736,568⟩,
     ⟨520467,624586,664929,665005,664923,624602,665005,3747,568⟩,
     ⟨521796,626218,666618,666690,666638,626131,666638,3754,570⟩,
     ⟨523125,627808,668331,668375,668318,627803,668331,3764,572⟩,
     ⟨524454,629392,670041,670060,670019,629431,629392,3774,572⟩,
     ⟨525783,631046,671709,671730,671713,631048,671709,3782,573⟩,
     ⟨527112,632602,673422,673470,673414,632533,673470,3791,575⟩,
     ⟨528441,634204,675111,675150,675101,634304,675101,3798,576⟩,
     ⟨529770,635818,676824,676825,676830,635822,676825,3805,578⟩,
     ⟨531099,637388,678522,678545,678524,637373,678522,3818,581⟩,
     ⟨532428,638986,680223,680260,680211,638968,638986,3825,583⟩,
     ⟨533757,640568,681921,681965,681919,640519,681921,3836,584⟩,
     ⟨535086,642202,683586,683645,683599,642169,683599,3849,586⟩,
     ⟨536415,643784,685284,685365,685279,643753,685365,3859,588⟩,
     ⟨537744,645322,687009,687095,687022,645271,645322,3866,591⟩,
     ⟨539073,646886,688731,688770,688737,646943,688731,3877,593⟩,
     ⟨540402,648542,690411,690455,690389,648593,648542,3884,594⟩,
     ⟨541731,650138,692082,692190,692069,650177,692082,3892,596⟩,
     ⟨543060,651754,693792,693880,693784,651739,693880,3896,597⟩,
     ⟨544389,653294,695523,695585,695534,653257,695523,3906,598⟩,
     ⟨545718,654862,697239,697315,697228,654841,654862,3911,599⟩,
     ⟨547047,656428,698958,699015,698964,656447,698958,3917,599⟩,
     ⟨548376,658036,700656,700705,700672,657998,700672,3927,602⟩,
     ⟨549705,659608,702378,702400,702387,659483,702378,3936,602⟩,
     ⟨551034,661172,704088,704110,704074,661111,704110,3947,606⟩,
     ⟨552363,662762,705801,705795,705803,662761,705801,3953,607⟩,
     ⟨553692,664354,707496,707500,707490,664411,707500,3962,609⟩,
     ⟨555021,665918,709203,709235,709219,665797,709203,3969,609⟩,
     ⟨556350,667508,710901,710935,710913,667502,667508,3978,611⟩,
     ⟨557679,669122,712599,712620,712607,669152,712599,3987,611⟩,
     ⟨559008,670702,714306,714330,714294,670703,714330,3996,614⟩,
     ⟨560337,672254,716007,716080,716009,672199,716007,4005,615⟩,
     ⟨561666,673828,717729,717760,717731,673739,673828,4015,617⟩,
     ⟨562995,675398,719436,719460,719439,675422,719436,4025,618⟩,
     ⟨564324,676994,721134,721155,721133,677017,721155,4035,621⟩,
     ⟨565653,678578,722823,722865,722827,678568,722823,4050,622⟩,
     ⟨566982,680254,724503,724505,724507,680207,680254,4058,622⟩,
     ⟨568311,681922,726168,726180,726159,681901,726168,4066,623⟩,
     ⟨569640,683498,727857,727910,727811,683507,683498,4077,623⟩,
     ⟨570969,685054,729564,729625,729554,685091,729625,4086,624⟩,
     ⟨572298,686648,731271,731305,731248,686708,686648,4097,624⟩,
     ⟨573627,688264,732972,732985,732956,688193,732972,4105,625⟩,
     ⟨574956,689848,734679,734680,734685,689876,734679,4112,625⟩,
     ⟨576285,691468,736365,736360,736358,691526,691526,4121,626⟩,
     ⟨577614,693086,738054,738065,738031,693088,738065,4133,628⟩,
     ⟨578943,694724,739728,739735,739718,694727,739735,4145,631⟩,
     ⟨580272,696322,741414,741440,741419,696289,741440,4154,633⟩,
     ⟨581601,697936,743103,743120,743078,697939,743078,4168,634⟩,
     ⟨582930,699536,744798,744810,744814,699512,744798,4177,635⟩,
     ⟨584259,701138,746499,746505,746487,701107,746499,4186,637⟩,
     ⟨585588,702734,748194,748210,748188,702581,748210,4197,639⟩,
     ⟨586917,704348,749871,749895,749868,704363,749871,4207,640⟩,
     ⟨588246,705962,751563,751575,751562,705958,705962,4219,641⟩,
     ⟨589575,707566,753252,753300,753249,707564,753252,4224,642⟩,
     ⟨590904,709162,754941,755015,754943,709049,709162,4234,642⟩,
     ⟨592233,710716,756654,756720,756679,710732,756679,4242,643⟩,
     ⟨593562,712352,758367,758370,758366,712349,758367,4249,643⟩,
     ⟨594891,714002,760032,760040,759997,713977,713977,4265,645⟩,
     ⟨596220,715588,761739,761735,761740,715583,715588,4272,646⟩,
     ⟨597549,717184,763434,763435,763427,717233,763434,4281,648⟩,
     ⟨598878,718748,765126,765180,765107,718751,765180,4292,649⟩,
     ⟨600207,720346,766821,766885,766829,720269,766885,4300,651⟩,
     ⟨601536,721918,768513,768595,768523,721897,721918,4312,652⟩,
     ⟨602865,723508,770247,770270,770259,723349,770247,4320,653⟩,
     ⟨604194,725104,771957,771965,771939,724933,725104,4328,654⟩,
     ⟨605523,726694,773637,773685,773626,726704,773685,4335,654⟩,
     ⟨606852,728324,775317,775370,775306,728332,728324,4345,656⟩,
     ⟨608181,729986,777003,777005,776993,730004,777003,4355,658⟩,
     ⟨609510,731602,778689,778690,778673,731588,731602,4368,659⟩,
     ⟨610839,733198,780369,780395,780367,733183,780369,4379,662⟩,
     ⟨612168,734828,782061,782075,782054,734767,734828,4388,663⟩,
     ⟨613497,736402,783747,783820,783727,736406,783820,4397,665⟩,
     ⟨614826,737978,785478,785485,785484,737869,785484,4407,665⟩,
     ⟨616155,739618,787137,787175,787108,739607,787175,4420,666⟩,
     ⟨617484,741214,788826,788890,788823,741224,788890,4427,666⟩,
     ⟨618813,742822,790539,790565,790538,742786,790565,4434,668⟩,
     ⟨620142,744406,792246,792270,792218,744403,792270,4442,669⟩,
     ⟨621471,745958,793938,794015,793961,745954,793938,4451,670⟩,
     ⟨622800,747578,795642,795660,795641,747571,747578,4465,674⟩,
     ⟨624129,749156,797352,797385,797328,749023,797352,4474,675⟩,
     ⟨625458,750758,799044,799075,799043,750739,799075,4481,677⟩,
     ⟨626787,752384,800727,800775,800737,752356,800727,4488,677⟩,
     ⟨628116,753962,802443,802475,802438,753929,753962,4496,678⟩,
     ⟨629445,755528,804156,804195,804118,755546,804195,4504,679⟩,
     ⟨630774,757142,805842,805855,805826,757163,805855,4519,681⟩,
     ⟨632103,758764,807516,807575,807499,758846,807575,4524,682⟩,
     ⟨633432,760406,809208,809230,809214,760397,809230,4534,682⟩,
     ⟨634761,762014,810888,810970,810894,761959,810888,4539,683⟩,
     ⟨636090,763544,812619,812695,812623,763499,763544,4546,683⟩,
     ⟨637419,765164,814332,814335,814331,765127,814335,4556,684⟩,
     ⟨638748,766772,816027,816030,816032,766733,766772,4565,684⟩,
     ⟨640077,768386,817722,817755,817663,768394,817722,4569,684⟩,
     ⟨641406,769984,819411,819430,819406,770033,769984,4580,687⟩,
     ⟨642735,771532,821112,821215,821114,771353,821215,4587,688⟩,
     ⟨644064,773084,822819,822930,822808,773047,822819,4600,691⟩,
     ⟨645393,774686,824529,824600,824502,774653,824529,4610,691⟩,
     ⟨646722,776296,826206,826320,826189,776182,826320,4619,695⟩,
     ⟨648051,777898,827898,828010,827904,777799,827898,4630,697⟩,
     ⟨649380,779512,829587,829695,829584,779504,779512,4640,697⟩,
     ⟨650709,781082,831333,831355,831348,780967,831333,4645,697⟩,
     ⟨652038,782644,833022,833130,833014,782639,833130,4650,697⟩,
     ⟨653367,784204,834747,834805,834778,784201,834805,4660,697⟩,
     ⟨654696,785816,836436,836500,836444,785774,836444,4673,701⟩,
     ⟨656025,787448,838146,838145,838138,787391,838146,4680,703⟩,
     ⟨657354,789104,839796,839835,839811,789074,789104,4691,703⟩,
     ⟨658683,790712,841503,841520,841512,790669,841503,4698,704⟩,
     ⟨660012,792334,843177,843215,843199,792187,792334,4708,705⟩,
     ⟨661341,793976,844869,844890,844858,793903,844858,4715,706⟩,
     ⟨662670,795544,846564,846600,846524,795553,846600,4730,708⟩,
     ⟨663999,797114,848277,848285,848267,797137,848277,4741,709⟩,
     ⟨665328,798754,849969,849985,849954,798611,798754,4746,709⟩,
     ⟨666657,800356,851664,851685,851662,800327,851664,4751,710⟩,
     ⟨667986,801928,853371,853395,853384,801856,853371,4759,712⟩,
     ⟨669315,803492,855072,855150,855071,803429,855072,4766,714⟩,
     ⟨670644,805082,856758,856875,856751,805079,805082,4773,716⟩,
     ⟨671973,806672,858462,858580,858459,806443,858462,4787,721⟩,
     ⟨673302,808286,860148,860250,860132,808291,860250,4798,722⟩,
     ⟨674631,809902,861846,861910,861868,809864,861868,4806,722⟩,
     ⟨675960,811558,863538,863580,863548,811481,863538,4809,722⟩,
     ⟨677289,813074,865272,865315,865277,813109,865272,4816,722⟩,
     ⟨678618,814724,866958,866970,866936,814682,866970,4831,722⟩,
     ⟨679947,816362,868626,868645,868616,816343,868645,4841,723⟩,
     ⟨681276,817954,870318,870330,870331,817927,817927,4855,727⟩,
     ⟨682605,819512,872034,872055,872053,819533,872053,4860,729⟩,
     ⟨683934,821134,873732,873740,873733,821117,873740,4869,731⟩,
     ⟨685263,822704,875424,875460,875413,822712,875424,4881,733⟩,
     ⟨686592,824272,877122,877190,877142,824197,877190,4892,737⟩,
     ⟨687921,825896,878826,878830,878836,825847,878836,4903,739⟩,
     ⟨689250,827522,880506,880530,880481,827431,880530,4915,741⟩,
     ⟨690579,829162,882192,882185,882196,829147,882192,4922,742⟩,
     ⟨691908,830768,883887,883905,883876,830731,830768,4927,744⟩,
     ⟨693237,832364,885579,885605,885591,832403,885579,4933,744⟩,
     ⟨694566,833974,887277,887315,887278,833998,833974,4939,745⟩,
     ⟨695895,835574,888993,889005,888979,835417,889005,4949,746⟩,
     ⟨697224,837146,890676,890715,890666,837133,837146,4962,748⟩,
     ⟨698553,838762,892362,892375,892339,838882,892362,4974,749⟩,
     ⟨699882,840368,894066,894080,894068,840356,894080,4982,749⟩,
     ⟨701211,841924,895773,895790,895776,841951,895776,4994,751⟩,
     ⟨702540,843562,897453,897490,897442,843469,843562,5003,751⟩,
     ⟨703869,845174,899154,899175,899143,845108,899175,5009,752⟩,
     ⟨705198,846766,900858,900890,900837,846758,900890,5014,753⟩,
     ⟨706527,848356,902556,902575,902559,848353,902556,5023,754⟩,
     ⟨707856,849962,904242,904275,904246,849992,904246,5032,755⟩,
     ⟨709185,851602,905907,905985,905912,851587,905985,5043,756⟩,
     ⟨710514,853222,907614,907630,907592,853226,907630,5054,759⟩,
     ⟨711843,854866,909279,909325,909272,854876,909325,5062,760⟩,
     ⟨713172,856444,910989,911020,910987,856427,856444,5073,762⟩,
     ⟨714501,858044,912693,912695,912688,857989,912693,5084,762⟩,
     ⟨715830,859648,914376,914420,914354,859639,914420,5092,764⟩,
     ⟨717159,861202,916083,916170,916069,861179,916083,5099,765⟩,
     ⟨718488,862804,917781,917850,917791,862774,862804,5107,766⟩,
     ⟨719817,864412,919497,919520,919492,864446,919520,5111,768⟩,
     ⟨721146,865996,921198,921230,921193,865997,921193,5122,769⟩,
     ⟨722475,867614,922884,922915,922887,867581,922915,5133,770⟩,
     ⟨723804,869206,924582,924635,924553,869198,924635,5141,772⟩,
     ⟨725133,870778,926277,926355,926261,870727,926277,5152,774⟩,
     ⟨726462,872356,927999,928025,927983,872344,872356,5164,775⟩,
     ⟨727791,873944,929697,929710,929698,873983,873983,5173,775⟩,
     ⟨729120,875552,931386,931430,931378,875534,931430,5182,776⟩,
     ⟨730449,877154,933066,933165,933044,877118,933165,5190,776⟩,
     ⟨731778,878708,934764,934880,934766,878713,934880,5202,780⟩,
     ⟨733107,880328,936444,936575,936453,880352,936444,5210,782⟩,
     ⟨734436,881938,938148,938265,938168,881947,938168,5216,782⟩,
     ⟨735765,883508,939846,940015,939834,883487,940015,5227,786⟩,
     ⟨737094,885134,941538,941660,941563,885071,941660,5236,788⟩,
     ⟨738423,886712,943251,943380,943222,886699,943380,5245,789⟩,
     ⟨739752,888292,944958,945085,944944,888283,945085,5253,790⟩,
     ⟨741081,889858,946704,946730,946708,889801,946708,5262,793⟩,
     ⟨742410,891448,948408,948420,948409,891407,948420,5274,795⟩,
     ⟨743739,893054,950073,950175,950082,893057,950175,5279,796⟩,
     ⟨745068,894668,951774,951825,951797,894553,951825,5292,797⟩,
     ⟨746397,896228,953508,953520,953519,896258,953508,5296,797⟩,
     ⟨747726,897826,955209,955235,955199,897809,897826,5304,799⟩,
     ⟨749055,899414,956889,956970,956907,899371,956889,5312,799⟩,
     ⟨750384,901028,958602,958615,958601,901021,958615,5324,801⟩,
     ⟨751713,902648,960291,960285,960295,902693,960291,5335,802⟩,
     ⟨753042,904238,961986,962000,961989,904244,962000,5343,804⟩,
     ⟨754371,905752,963708,963745,963697,905729,963708,5358,805⟩,
     ⟨755700,907348,965373,965495,965377,907181,907348,5369,807⟩,
     ⟨757029,908902,967101,967185,967113,908897,967185,5377,807⟩,
     ⟨758358,910438,968814,968930,968807,910393,968930,5388,809⟩,
     ⟨759687,912092,970518,970555,970501,912043,970518,5398,813⟩,
     ⟨761016,913712,972204,972215,972209,913726,972209,5407,814⟩,
     ⟨762345,915274,973914,973935,973889,915277,973914,5418,816⟩,
     ⟨763674,916886,975597,975605,975583,916883,916886,5435,819⟩,
     ⟨765003,918436,977274,977410,977249,918478,977274,5441,819⟩,
     ⟨766332,920044,978987,979070,979013,920018,920044,5448,820⟩,
     ⟨767661,921616,980691,980770,980693,921701,980691,5458,821⟩,
     ⟨768990,923194,982431,982450,982394,923219,923194,5468,823⟩,
     ⟨770319,924842,984099,984125,984123,924781,984125,5474,823⟩,
     ⟨771648,926432,985806,985850,985796,926354,985850,5482,824⟩,
     ⟨772977,928036,987498,987520,987504,928103,987498,5492,826⟩,
     ⟨774306,929666,989169,989210,989177,929599,929666,5507,827⟩,
     ⟨775635,931264,990873,990900,990871,931271,990873,5514,828⟩,
     ⟨776964,932878,992562,992580,992572,932888,992580,5525,830⟩,
     ⟨778293,934406,994293,994320,994322,934373,994322,5531,833⟩,
     ⟨779622,936016,995982,996030,995974,936001,996030,5539,833⟩,
     ⟨780951,937592,997701,997730,997682,937541,997701,5547,835⟩,
     ⟨782280,939188,999393,999430,999397,939202,939188,5555,837⟩,
     ⟨783609,940766,1001097,1001125,1001112,940753,1001097,5566,837⟩,
     ⟨784938,942346,1002789,1002855,1002813,942293,942346,5574,837⟩,
     ⟨786267,943948,1004496,1004545,1004479,943954,1004545,5585,837⟩,
     ⟨787596,945592,1006164,1006230,1006166,945604,1006166,5591,837⟩,
     ⟨788925,947206,1007868,1007910,1007881,947188,1007868,5600,837⟩,
     ⟨790254,948806,1009581,1009580,1009589,948739,948806,5610,838⟩,
     ⟨791583,950344,1011288,1011330,1011297,950323,1011288,5617,839⟩,
     ⟨792912,951922,1012992,1013070,1012963,951896,1013070,5626,840⟩,
     ⟨794241,953534,1014678,1014755,1014643,953557,1014678,5636,841⟩,
     ⟨795570,955126,1016391,1016440,1016351,955097,955126,5646,843⟩,
     ⟨796899,956692,1018104,1018135,1018101,956659,1018135,5655,844⟩,
     ⟨798228,958322,1019781,1019825,1019774,958199,958322,5666,845⟩,
     ⟨799557,959902,1021479,1021535,1021468,959926,1021535,5674,846⟩,
     ⟨800886,961498,1023174,1023230,1023176,961532,1023176,5684,846⟩,
     ⟨802215,963038,1024896,1024955,1024877,963061,1024896,5696,846⟩,
     ⟨803544,964616,1026609,1026650,1026599,964568,964616,5706,848⟩,
     ⟨804873,966244,1028304,1028300,1028307,966163,1028304,5717,850⟩,
     ⟨806202,967816,1029999,1030030,1029973,967747,967816,5728,851⟩,
     ⟨807531,969436,1031697,1031700,1031709,969419,1031709,5734,852⟩,
     ⟨808860,971006,1033404,1033405,1033410,971069,1033405,5741,852⟩,
     ⟨810189,972616,1035096,1035105,1035090,972653,1035105,5754,853⟩,
     ⟨811518,974264,1036776,1036805,1036763,974248,1036805,5758,854⟩,
     ⟨812847,975854,1038468,1038510,1038464,975799,1038510,5768,857⟩,
     ⟨814176,977458,1040148,1040185,1040172,977504,977458,5780,857⟩,
     ⟨815505,979046,1041876,1041885,1041838,979033,1041885,5789,858⟩,
     ⟨816834,980684,1043553,1043555,1043546,980716,980684,5796,860⟩,
     ⟨818163,982258,1045248,1045290,1045254,982322,1045290,5803,861⟩,
     ⟨819492,983858,1046943,1047005,1046927,983807,983858,5814,862⟩,
     ⟨820821,985454,1048632,1048690,1048628,985457,1,5827,865⟩,
     ⟨822150,987026,1050351,1050385,1050357,986953,987026,5836,865⟩,
     ⟨823479,988648,1052028,1052055,1052037,988636,1052055,5850,870⟩,
     ⟨824808,990244,1053729,1053765,1053717,990176,990244,5860,871⟩,
     ⟨826137,991876,1055424,1055430,1055425,991727,1055430,5868,874⟩,
     ⟨827466,993458,1057113,1057115,1057112,993476,993458,5883,877⟩,
     ⟨828795,995026,1058802,1058875,1058806,995038,1058875,5889,877⟩,
     ⟨830124,996638,1060503,1060560,1060493,996523,996638,5899,878⟩,
     ⟨831453,998246,1062198,1062255,1062173,998272,1062198,5906,880⟩,
     ⟨832782,999832,1063896,1063955,1063902,999823,1063955,5916,882⟩,
     ⟨834111,1001452,1065609,1065610,1065596,1001363,1065609,5925,883⟩,
     ⟨835440,1003048,1067286,1067320,1067276,1003013,1067320,5937,883⟩,
     ⟨836769,1004642,1068993,1069005,1068998,1004641,1069005,5946,884⟩,
     ⟨838098,1006294,1070664,1070670,1070657,1006291,1070670,5958,887⟩,
     ⟨839427,1007894,1072353,1072375,1072358,1007897,1072375,5967,887⟩,
     ⟨840756,1009504,1074048,1074060,1074031,1009591,1074031,5976,888⟩,
     ⟨842085,1011148,1075722,1075735,1075704,1010999,1075735,5992,890⟩,
     ⟨843414,1012748,1077408,1077420,1077398,1012693,1077420,6003,891⟩,
     ⟨844743,1014386,1079076,1079110,1079078,1014376,1079110,6013,894⟩,
     ⟨846072,1015976,1080774,1080810,1080779,1015927,1080810,6024,899⟩,
     ⟨847401,1017658,1082451,1082450,1082459,1017599,1082459,6029,900⟩,
     ⟨848730,1019282,1084122,1084165,1084111,1019216,1084165,6039,902⟩,
     ⟨850059,1020868,1085823,1085865,1085826,1020811,1085823,6049,903⟩,
     ⟨851388,1022474,1087521,1087520,1087513,1022461,1022474,6064,909⟩,
     ⟨852717,1024112,1089201,1089205,1089207,1024067,1089201,6070,910⟩,
     ⟨854046,1025758,1090869,1090875,1090866,1025783,1025758,6084,914⟩,
     ⟨855375,1027336,1092579,1092590,1092567,1027367,1092579,6091,915⟩,
     ⟨856704,1028908,1094274,1094305,1094289,1028731,1094305,6105,918⟩,
     ⟨858033,1030514,1095972,1095995,1095969,1030447,1095972,6114,919⟩,
     ⟨859362,1032092,1097667,1097680,1097656,1032053,1032092,6130,921⟩,
     ⟨860691,1033622,1099383,1099410,1099399,1033637,1099383,6140,921⟩,
     ⟨862020,1035158,1101102,1101155,1101107,1035133,1101155,6149,923⟩,
     ⟨863349,1036762,1102812,1102825,1102822,1036717,1102812,6159,923⟩,
     ⟨864678,1038332,1104516,1104545,1104502,1038301,1104545,6169,923⟩,
     ⟨866007,1039916,1106208,1106245,1106203,1039951,1106208,6180,926⟩,
     ⟨867336,1041496,1107891,1108000,1107883,1041491,1041496,6188,926⟩,
     ⟨868665,1043102,1109583,1109690,1109591,1043053,1109583,6199,929⟩,
     ⟨869994,1044716,1111266,1111365,1111257,1044703,1111365,6214,930⟩,
     ⟨871323,1046254,1112991,1113095,1112986,1046243,1113095,6222,931⟩,
     ⟨872652,1047868,1114698,1114740,1114701,1047871,1047868,6232,931⟩,
     ⟨873981,1049434,1116396,1116470,1116402,1049389,1116402,6244,932⟩,
     ⟨875310,1051018,1118106,1118140,1118117,1050841,1118140,6260,934⟩,
     ⟨876639,1052594,1119816,1119835,1119825,1052557,1119835,6270,935⟩,
     ⟨877968,1054238,1121496,1121500,1121491,1054097,1121500,6282,936⟩,
     ⟨879297,1055834,1123167,1123225,1123171,1055846,1123167,6291,936⟩,
     ⟨880626,1057466,1124862,1124890,1124879,1057463,1124879,6299,938⟩,
     ⟨881955,1059088,1126554,1126595,1126538,1059091,1126554,6305,939⟩,
     ⟨883284,1060628,1128261,1128310,1128281,1060631,1060628,6316,942⟩,
     ⟨884613,1062224,1129971,1130015,1129968,1062193,1129971,6325,944⟩,
     ⟨885942,1063808,1131666,1131720,1131662,1063733,1131720,6337,947⟩,
     ⟨887271,1065394,1133358,1133445,1133349,1065383,1133358,6345,948⟩,
     ⟨888600,1066966,1135074,1135155,1135057,1066967,1135155,6351,950⟩,
     ⟨889929,1068566,1136784,1136825,1136793,1068584,1136784,6358,951⟩,
     ⟨891258,1070098,1138521,1138550,1138522,1070113,1070098,6364,953⟩,
     ⟨892587,1071698,1140219,1140255,1140216,1071631,1140219,6375,954⟩,
     ⟨893916,1073264,1141932,1141950,1141938,1073314,1141938,6383,956⟩,
     ⟨895245,1074866,1143618,1143680,1143611,1074821,1143618,6392,957⟩,
     ⟨896574,1076458,1145322,1145375,1145312,1076449,1145375,6401,961⟩,
     ⟨897903,1078078,1147026,1147025,1147027,1077901,1147026,6414,963⟩,
     ⟨899232,1079636,1148736,1148760,1148707,1079672,1148760,6419,964⟩,
     ⟨900561,1081226,1150449,1150470,1150457,1081069,1150457,6424,965⟩,
     ⟨901890,1082836,1152132,1152175,1152137,1082873,1152175,6430,968⟩,
     ⟨903219,1084472,1153809,1153855,1153796,1084424,1153855,6444,968⟩,
     ⟨904548,1086058,1155516,1155545,1155511,1086041,1155545,6451,969⟩,
     ⟨905877,1087606,1157187,1157335,1157191,1087537,1157187,6465,971⟩,
     ⟨907206,1089182,1158912,1158990,1158913,1089187,1089182,6476,973⟩,
     ⟨908535,1090732,1160631,1160695,1160621,1090727,1160631,6490,974⟩,
     ⟨909864,1092304,1162326,1162435,1162322,1092289,1162435,6497,975⟩,
     ⟨911193,1093898,1164033,1164110,1164016,1093873,1164033,6509,977⟩,
     ⟨912522,1095518,1165701,1165815,1165696,1095512,1095518,6521,979⟩,
     ⟨913851,1097092,1167426,1167515,1167439,1096997,1167426,6526,979⟩,
     ⟨915180,1098682,1169148,1169185,1169154,1098724,1098682,6532,980⟩,
     ⟨916509,1100272,1170843,1170915,1170848,1100297,1170915,6538,981⟩] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block3 : Path ⟨917838,1101902,1172547,1172575,1172542,1101848,1101902,6548,982⟩ ⟨1351092,1620146,1726863,1726860,1726844,1620113,1620146,9668,1433⟩ :=
  Batch.certify 1329
    [⟨919167,1103462,1174251,1174295,1174257,1103399,1174295,6558,985⟩,
     ⟨920496,1105058,1175949,1175970,1175944,1105082,1105058,6570,985⟩,
     ⟨921825,1106638,1177662,1177675,1177666,1106633,1177675,6577,986⟩,
     ⟨923154,1108244,1179351,1179390,1179353,1108151,1108244,6586,987⟩,
     ⟨924483,1109834,1181061,1181095,1181033,1109812,1181061,6592,987⟩,
     ⟨925812,1111402,1182753,1182825,1182748,1111319,1111402,6603,988⟩,
     ⟨927141,1112978,1184442,1184525,1184428,1112969,1184442,6618,990⟩,
     ⟨928470,1114586,1186152,1186200,1186157,1114564,1114586,6626,991⟩,
     ⟨929799,1116106,1187856,1187965,1187851,1115983,1187856,6640,992⟩,
     ⟨931128,1117706,1189569,1189635,1189566,1117633,1117706,6648,994⟩,
     ⟨932457,1119298,1191243,1191365,1191239,1119283,1191243,6658,996⟩,
     ⟨933786,1120936,1192959,1193005,1192954,1120823,1120936,6664,996⟩,
     ⟨935115,1122452,1194696,1194745,1194683,1122418,1194745,6672,996⟩,
     ⟨936444,1124072,1196379,1196410,1196363,1124068,1124072,6686,999⟩,
     ⟨937773,1125658,1198083,1198115,1198099,1125619,1198083,6693,1000⟩,
     ⟨939102,1127246,1199787,1199825,1199779,1127258,1127246,6700,1000⟩,
     ⟨940431,1128874,1201476,1201500,1201473,1128853,1201476,6710,1002⟩,
     ⟨941760,1130456,1203183,1203190,1203167,1130492,1130456,6721,1003⟩,
     ⟨943089,1132024,1204881,1204915,1204868,1132076,1204915,6731,1005⟩,
     ⟨944418,1133642,1206576,1206600,1206548,1133627,1206600,6742,1005⟩,
     ⟨945747,1135184,1208289,1208295,1208298,1135189,1208289,6755,1007⟩,
     ⟨947076,1136812,1209966,1209990,1209992,1136839,1209992,6763,1008⟩,
     ⟨948405,1138448,1211643,1211670,1211637,1138423,1211643,6778,1013⟩,
     ⟨949734,1140008,1213344,1213375,1213359,1139941,1213375,6792,1016⟩,
     ⟨951063,1141622,1215033,1215065,1215011,1141613,1215033,6803,1019⟩,
     ⟨952392,1143166,1216758,1216795,1216747,1143131,1216795,6809,1020⟩,
     ⟨953721,1144742,1218459,1218510,1218462,1144693,1144693,6818,1022⟩,
     ⟨955050,1146304,1220172,1220220,1220177,1146332,1220220,6826,1024⟩,
     ⟨956379,1147928,1221876,1221900,1221878,1147883,1221876,6832,1025⟩,
     ⟨957708,1149506,1223577,1223595,1223593,1149434,1149506,6844,1029⟩,
     ⟨959037,1151146,1225272,1225275,1225259,1150963,1225272,6851,1031⟩,
     ⟨960366,1152706,1226982,1226985,1226974,1152701,1152701,6860,1033⟩,
     ⟨961695,1154288,1228677,1228685,1228682,1154296,1228685,6872,1035⟩,
     ⟨963024,1155908,1230354,1230405,1230369,1155902,1155908,6878,1036⟩,
     ⟨964353,1157518,1232052,1232075,1232056,1157519,1232075,6890,1037⟩,
     ⟨965682,1159072,1233747,1233835,1233736,1159103,1159072,6900,1040⟩,
     ⟨967011,1160672,1235463,1235480,1235472,1160654,1235472,6912,1042⟩,
     ⟨968340,1162216,1237149,1237240,1237173,1162183,1162216,6922,1044⟩,
     ⟨969669,1163816,1238859,1238935,1238867,1163734,1238859,6933,1047⟩,
     ⟨970998,1165376,1240584,1240610,1240589,1165351,1240610,6944,1048⟩,
     ⟨972327,1166978,1242288,1242295,1242290,1166968,1242295,6952,1050⟩,
     ⟨973656,1168558,1243992,1244000,1243998,1168574,1243998,6960,1050⟩,
     ⟨974985,1170118,1245711,1245715,1245706,1170136,1245715,6969,1053⟩,
     ⟨976314,1171658,1247412,1247455,1247393,1171643,1247455,6984,1055⟩,
     ⟨977643,1173236,1249131,1249170,1249094,1173227,1249170,6989,1055⟩,
     ⟨978972,1174874,1250817,1250825,1250809,1174877,1174874,6999,1057⟩,
     ⟨980301,1176464,1252506,1252540,1252489,1176472,1252489,7009,1059⟩,
     ⟨981630,1178102,1254204,1254210,1254169,1178089,1254210,7016,1061⟩,
     ⟨982959,1179712,1255881,1255915,1255891,1179673,1255915,7024,1063⟩,
     ⟨984288,1181344,1257558,1257570,1257529,1181356,1257570,7041,1063⟩,
     ⟨985617,1182974,1259232,1259265,1259237,1182863,1259265,7053,1064⟩,
     ⟨986946,1184594,1260927,1260935,1260931,1184557,1184594,7061,1064⟩,
     ⟨988275,1186148,1262637,1262645,1262618,1186174,1262645,7073,1067⟩,
     ⟨989604,1187734,1264323,1264360,1264319,1187681,1187734,7086,1069⟩,
     ⟨990933,1189264,1266039,1266120,1265999,1189298,1266039,7094,1069⟩,
     ⟨992262,1190846,1267749,1267810,1267728,1190827,1190846,7105,1071⟩,
     ⟨993591,1192442,1269459,1269500,1269443,1192367,1269459,7113,1071⟩,
     ⟨994920,1194008,1271139,1271240,1271151,1193951,1194008,7123,1075⟩,
     ⟨996249,1195604,1272834,1272955,1272817,1195612,1272955,7132,1077⟩,
     ⟨997578,1197194,1274517,1274685,1274497,1197229,1197194,7140,1077⟩,
     ⟨998907,1198756,1276236,1276385,1276226,1198846,1276236,7148,1079⟩,
     ⟨1000236,1200406,1277943,1278020,1277934,1200331,1200406,7160,1080⟩,
     ⟨1001565,1202006,1279656,1279665,1279642,1202014,1279665,7169,1081⟩,
     ⟨1002894,1203644,1281342,1281345,1281336,1203631,1281345,7178,1083⟩,
     ⟨1004223,1205216,1283049,1283060,1283023,1205237,1283049,7187,1083⟩,
     ⟨1005552,1206812,1284738,1284765,1284724,1206788,1284765,7198,1084⟩,
     ⟨1006881,1208372,1286442,1286510,1286439,1208317,1286442,7206,1084⟩,
     ⟨1008210,1209934,1288164,1288205,1288168,1209923,1288205,7213,1084⟩,
     ⟨1009539,1211486,1289868,1289940,1289869,1211507,1289868,7225,1085⟩,
     ⟨1010868,1213036,1291602,1291635,1291612,1212959,1291635,7233,1086⟩,
     ⟨1012197,1214578,1293321,1293365,1293327,1214477,1293365,7243,1086⟩,
     ⟨1013526,1216186,1295001,1295035,1295007,1216193,1216186,7259,1089⟩,
     ⟨1014855,1217788,1296702,1296725,1296694,1217711,1296702,7270,1091⟩,
     ⟨1016184,1219336,1298394,1298465,1298409,1219328,1298465,7283,1093⟩,
     ⟨1017513,1220908,1300116,1300130,1300124,1220879,1300130,7295,1095⟩,
     ⟨1018842,1222456,1301829,1301890,1301783,1222441,1222456,7304,1097⟩,
     ⟨1020171,1224088,1303509,1303560,1303519,1224091,1303509,7311,1098⟩,
     ⟨1021500,1225684,1305216,1305270,1305199,1225664,1305270,7319,1099⟩,
     ⟨1022829,1227238,1306947,1306975,1306949,1227127,1306947,7324,1100⟩,
     ⟨1024158,1228826,1308621,1308700,1308636,1228711,1308621,7339,1103⟩,
     ⟨1025487,1230368,1310316,1310465,1310309,1230394,1310316,7347,1105⟩,
     ⟨1026816,1231942,1312032,1312175,1312031,1231901,1312031,7354,1105⟩,
     ⟨1028145,1233494,1313742,1313915,1313746,1233496,1313915,7361,1105⟩,
     ⟨1029474,1235114,1315422,1315605,1315433,1235146,1235114,7371,1109⟩,
     ⟨1030803,1236734,1317138,1317245,1317127,1236631,1317138,7385,1110⟩,
     ⟨1032132,1238378,1318809,1318940,1318793,1238303,1238378,7391,1110⟩,
     ⟨1033461,1239964,1320519,1320620,1320508,1239953,1320519,7401,1110⟩,
     ⟨1034790,1241528,1322253,1322315,1322251,1241504,1241528,7407,1111⟩,
     ⟨1036119,1243082,1323951,1324075,1323938,1242967,1323951,7416,1114⟩,
     ⟨1037448,1244696,1325643,1325735,1325632,1244716,1244696,7428,1116⟩,
     ⟨1038777,1246316,1327326,1327445,1327319,1246289,1327326,7433,1116⟩,
     ⟨1040106,1247894,1329036,1329140,1329034,1247851,1329034,7445,1118⟩,
     ⟨1041435,1249496,1330749,1330800,1330742,1249523,1330749,7454,1119⟩,
     ⟨1042764,1251106,1332453,1332470,1332443,1251107,1251106,7464,1120⟩,
     ⟨1044093,1252648,1334181,1334185,1334186,1252603,1334185,7472,1121⟩,
     ⟨1045422,1254268,1335846,1335880,1335859,1254209,1335880,7485,1122⟩,
     ⟨1046751,1255858,1337559,1337600,1337567,1255826,1337559,7491,1122⟩,
     ⟨1048080,1257386,1339269,1339355,1339268,1257377,1257386,7500,1123⟩,
     ⟨1049409,1258952,1340973,1341075,1340962,1258961,1341075,7510,1124⟩,
     ⟨1050738,1260544,1342686,1342770,1342663,1260523,1342770,7517,1124⟩,
     ⟨1052067,1262122,1344402,1344435,1344392,1262129,1344435,7530,1125⟩,
     ⟨1053396,1263728,1346112,1346125,1346086,1263581,1263581,7538,1125⟩,
     ⟨1054725,1265312,1347789,1347855,1347794,1265374,1347855,7545,1126⟩,
     ⟨1056054,1266854,1349529,1349555,1349537,1266793,1266854,7555,1127⟩,
     ⟨1057383,1268446,1351236,1351245,1351238,1268399,1351245,7564,1128⟩,
     ⟨1058712,1270028,1352943,1352945,1352939,1270016,1270028,7574,1129⟩,
     ⟨1060041,1271642,1354617,1354640,1354619,1271611,1354617,7586,1130⟩,
     ⟨1061370,1273246,1356297,1356350,1356299,1273217,1273246,7597,1132⟩,
     ⟨1062699,1274878,1357983,1358025,1357979,1274867,1358025,7606,1132⟩,
     ⟨1064028,1276496,1359678,1359725,1359687,1276517,1276496,7611,1133⟩,
     ⟨1065357,1278034,1361403,1361430,1361402,1278013,1361403,7624,1136⟩,
     ⟨1066686,1279646,1363101,1363120,1363103,1279597,1279646,7632,1136⟩,
     ⟨1068015,1281268,1364781,1364825,1364783,1281236,1364781,7641,1136⟩,
     ⟨1069344,1282852,1366494,1366505,1366456,1282853,1366505,7651,1137⟩,
     ⟨1070673,1284418,1368201,1368240,1368164,1284371,1368240,7659,1137⟩,
     ⟨1072002,1286002,1369908,1369940,1369879,1285988,1369940,7668,1138⟩,
     ⟨1073331,1287602,1371603,1371610,1371608,1287616,1371608,7677,1140⟩,
     ⟨1074660,1289182,1373301,1373340,1373302,1289123,1373301,7688,1140⟩,
     ⟨1075989,1290728,1375008,1375055,1375038,1290707,1375008,7698,1142⟩,
     ⟨1077318,1292344,1376712,1376730,1376704,1292269,1376730,7709,1143⟩,
     ⟨1078647,1293988,1378377,1378395,1378349,1294007,1378377,7723,1143⟩,
     ⟨1079976,1295626,1380054,1380085,1380043,1295569,1380043,7732,1143⟩,
     ⟨1081305,1297216,1381758,1381790,1381751,1297043,1381758,7742,1145⟩,
     ⟨1082634,1298806,1383432,1383515,1383431,1298803,1383515,7750,1145⟩,
     ⟨1083963,1300402,1385121,1385245,1385111,1300343,1385121,7759,1146⟩,
     ⟨1085292,1301992,1386819,1386985,1386798,1302004,1301992,7762,1146⟩,
     ⟨1086621,1303564,1388523,1388710,1388513,1303588,1388513,7766,1148⟩,
     ⟨1087950,1305172,1390233,1390390,1390228,1305161,1305172,7774,1150⟩,
     ⟨1089279,1306748,1391919,1392135,1391908,1306723,1392135,7783,1151⟩,
     ⟨1090608,1308338,1393608,1393830,1393588,1308373,1393830,7796,1152⟩,
     ⟨1091937,1309894,1395357,1395495,1395352,1309957,1395495,7803,1153⟩,
     ⟨1093266,1311536,1397052,1397155,1397053,1311497,1397053,7812,1155⟩,
     ⟨1094595,1313122,1398783,1398835,1398754,1312993,1398835,7821,1156⟩,
     ⟨1095924,1314718,1400484,1400515,1400476,1314643,1400515,7830,1156⟩,
     ⟨1097253,1316366,1402164,1402180,1402156,1316326,1402164,7839,1158⟩,
     ⟨1098582,1317914,1403862,1403945,1403843,1317877,1403945,7846,1160⟩,
     ⟨1099911,1319558,1405563,1405565,1405558,1319582,1405563,7855,1163⟩,
     ⟨1101240,1321136,1407264,1407285,1407266,1321133,1407285,7864,1165⟩,
     ⟨1102569,1322716,1408956,1409025,1408946,1322717,1408956,7872,1165⟩,
     ⟨1103898,1324334,1410669,1410685,1410654,1324301,1324334,7880,1166⟩,
     ⟨1105227,1325984,1412346,1412345,1412341,1325929,1412346,7891,1170⟩,
     ⟨1106556,1327622,1414014,1414020,1413986,1327667,1327667,7903,1172⟩,
     ⟨1107885,1329212,1415712,1415755,1415701,1329119,1415712,7908,1173⟩,
     ⟨1109214,1330768,1417428,1417480,1417423,1330769,1417480,7913,1174⟩,
     ⟨1110543,1332328,1419144,1419180,1419152,1332287,1419180,7925,1174⟩,
     ⟨1111872,1333964,1420833,1420845,1420832,1333937,1333964,7936,1175⟩,
     ⟨1113201,1335548,1422504,1422605,1422491,1335499,1422504,7944,1175⟩,
     ⟨1114530,1337156,1424196,1424300,1424143,1337149,1424300,7956,1180⟩,
     ⟨1115859,1338716,1425897,1426015,1425907,1338733,1426015,7963,1182⟩,
     ⟨1117188,1340288,1427583,1427780,1427587,1340251,1340288,7972,1182⟩,
     ⟨1118517,1341884,1429308,1429425,1429309,1341857,1429308,7983,1184⟩,
     ⟨1119846,1343428,1431039,1431150,1431038,1343441,1343428,7988,1185⟩,
     ⟨1121175,1345052,1432719,1432805,1432753,1344992,1432719,8002,1188⟩,
     ⟨1122504,1346668,1434414,1434480,1434426,1346686,1434480,8011,1189⟩,
     ⟨1123833,1348306,1436118,1436160,1436113,1348259,1436118,8016,1190⟩,
     ⟨1125162,1349876,1437813,1437885,1437807,1349843,1349876,8028,1191⟩,
     ⟨1126491,1351418,1439553,1439580,1439529,1351471,1439553,8037,1191⟩,
     ⟨1127820,1353014,1441224,1441320,1441237,1352956,1353014,8046,1192⟩,
     ⟨1129149,1354558,1442928,1443055,1442952,1354463,1443055,8057,1194⟩,
     ⟨1130478,1356128,1444638,1444765,1444639,1356157,1444765,8066,1195⟩,
     ⟨1131807,1357766,1446336,1446415,1446347,1357697,1446336,8078,1197⟩,
     ⟨1133136,1359368,1448049,1448080,1448041,1359259,1359368,8088,1199⟩,
     ⟨1134465,1360976,1449735,1449730,1449728,1360931,1449735,8105,1202⟩,
     ⟨1135794,1362616,1451397,1451425,1451394,1362647,1362616,8116,1204⟩,
     ⟨1137123,1364194,1453122,1453120,1453109,1364077,1453122,8124,1204⟩,
     ⟨1138452,1365772,1454811,1454830,1454803,1365683,1365772,8137,1206⟩,
     ⟨1139781,1367392,1456488,1456525,1456483,1367333,1456488,8148,1208⟩,
     ⟨1141110,1368952,1458207,1458245,1458184,1368994,1368952,8154,1208⟩,
     ⟨1142439,1370522,1459926,1459950,1459934,1370479,1459926,8161,1209⟩,
     ⟨1143768,1372102,1461618,1461670,1461614,1372019,1461670,8172,1210⟩,
     ⟨1145097,1373656,1463346,1463365,1463336,1373669,1463365,8182,1211⟩,
     ⟨1146426,1375282,1465026,1465035,1465044,1375286,1375286,8193,1213⟩,
     ⟨1147755,1376896,1466718,1466735,1466731,1376936,1466718,8199,1213⟩,
     ⟨1149084,1378478,1468413,1468445,1468397,1378498,1378478,8214,1215⟩,
     ⟨1150413,1380086,1470078,1470160,1470084,1380137,1470078,8225,1219⟩,
     ⟨1151742,1381672,1471803,1471825,1471778,1381633,1381672,8239,1222⟩,
     ⟨1153071,1383286,1473492,1473500,1473493,1383239,1473493,8249,1222⟩,
     ⟨1154400,1384858,1475193,1475240,1475201,1384823,1384858,8255,1223⟩,
     ⟨1155729,1386484,1476888,1476925,1476881,1386407,1476925,8262,1224⟩,
     ⟨1157058,1388116,1478583,1478600,1478589,1387903,1388116,8270,1224⟩,
     ⟨1158387,1389658,1480287,1480330,1480283,1389553,1480287,8281,1225⟩,
     ⟨1159716,1391272,1481976,1482025,1481956,1391203,1481956,8292,1227⟩,
     ⟨1161045,1392844,1483674,1483735,1483671,1392842,1483674,8301,1228⟩,
     ⟨1162374,1394398,1485402,1485435,1485421,1394371,1485435,8309,1230⟩,
     ⟨1163703,1395976,1487106,1487130,1487122,1395988,1487130,8320,1232⟩,
     ⟨1165032,1397626,1488792,1488800,1488788,1397638,1488800,8328,1233⟩,
     ⟨1166361,1399238,1490472,1490510,1490468,1399222,1490468,8337,1234⟩,
     ⟨1167690,1400806,1492188,1492225,1492148,1400729,1492225,8348,1236⟩,
     ⟨1169019,1402364,1493892,1493915,1493898,1402357,1493915,8361,1238⟩,
     ⟨1170348,1403968,1495611,1495615,1495599,1403743,1403968,8369,1241⟩,
     ⟨1171677,1405498,1497327,1497320,1497321,1405459,1497327,8380,1245⟩,
     ⟨1173006,1407104,1499007,1499045,1499008,1407109,1407104,8387,1246⟩,
     ⟨1174335,1408646,1500717,1500795,1500716,1408649,1500795,8395,1246⟩,
     ⟨1175664,1410266,1502403,1502500,1502389,1410233,1410266,8405,1247⟩,
     ⟨1176993,1411846,1504107,1504195,1504118,1411817,1504195,8413,1250⟩,
     ⟨1178322,1413418,1505811,1505920,1505812,1413401,1413418,8422,1251⟩,
     ⟨1179651,1414976,1507536,1507610,1507534,1414963,1507534,8433,1252⟩,
     ⟨1180980,1416596,1509243,1509275,1509221,1416547,1416596,8441,1253⟩,
     ⟨1182309,1418164,1510956,1510965,1510950,1418153,1510965,8453,1257⟩,
     ⟨1183638,1419784,1512624,1512670,1512637,1419781,1512670,8463,1259⟩,
     ⟨1184967,1421362,1514328,1514375,1514317,1421299,1514328,8477,1260⟩,
     ⟨1186296,1422896,1516023,1516120,1516039,1422916,1422896,8488,1261⟩,
     ⟨1187625,1424488,1517721,1517840,1517733,1424489,1517721,8496,1261⟩,
     ⟨1188954,1426036,1519467,1519535,1519469,1425941,1426036,8502,1261⟩,
     ⟨1190283,1427618,1521186,1521230,1521177,1427591,1521186,8510,1261⟩,
     ⟨1191612,1429234,1522881,1522905,1522871,1429219,1429234,8519,1262⟩,
     ⟨1192941,1430818,1524576,1524600,1524572,1430869,1524576,8529,1265⟩,
     ⟨1194270,1432408,1526268,1526335,1526231,1432442,1526335,8539,1266⟩,
     ⟨1195599,1433996,1527984,1528015,1527953,1434004,1527984,8549,1267⟩,
     ⟨1196928,1435612,1529652,1529715,1529633,1435643,1529715,8561,1268⟩,
     ⟨1198257,1437196,1531347,1531425,1531348,1437172,1531425,8570,1269⟩,
     ⟨1199586,1438826,1533054,1533060,1533028,1438811,1533028,8584,1272⟩,
     ⟨1200915,1440406,1534731,1534780,1534743,1440296,1534731,8599,1273⟩,
     ⟨1202244,1441988,1536432,1536495,1536437,1441946,1536495,8606,1274⟩,
     ⟨1203573,1443608,1538127,1538180,1538117,1443607,1538127,8613,1276⟩,
     ⟨1204902,1445242,1539807,1539875,1539804,1445279,1445242,8619,1276⟩,
     ⟨1206231,1446842,1541502,1541570,1541491,1446797,1541491,8630,1278⟩,
     ⟨1207560,1448456,1543191,1543260,1543178,1448491,1543191,8639,1280⟩,
     ⟨1208889,1450058,1544892,1544940,1544893,1450031,1544892,8648,1280⟩,
     ⟨1210218,1451644,1546584,1546655,1546587,1451648,1451644,8658,1282⟩,
     ⟨1211547,1453276,1548288,1548340,1548274,1453199,1548340,8663,1285⟩,
     ⟨1212876,1454848,1549977,1550050,1549989,1454783,1454848,8676,1287⟩,
     ⟨1214205,1456486,1551672,1551705,1551662,1456477,1551672,8685,1289⟩,
     ⟨1215534,1458104,1553364,1553380,1553363,1458083,1553380,8695,1290⟩,
     ⟨1216863,1459678,1555068,1555095,1555064,1459667,1555095,8704,1291⟩,
     ⟨1218192,1461304,1556757,1556775,1556744,1461262,1461304,8714,1293⟩,
     ⟨1219521,1462862,1558458,1558510,1558459,1462868,1558459,8723,1295⟩,
     ⟨1220850,1464424,1560177,1560190,1560174,1464419,1464424,8736,1295⟩,
     ⟨1222179,1465966,1561884,1561955,1561896,1465904,1561955,8743,1297⟩,
     ⟨1223508,1467626,1563561,1563620,1563548,1467653,1467626,8750,1299⟩,
     ⟨1224837,1469156,1565247,1565435,1565221,1469149,1565247,8760,1300⟩,
     ⟨1226166,1470754,1566954,1567105,1566957,1470733,1566957,8768,1302⟩,
     ⟨1227495,1472258,1568694,1568855,1568672,1472284,1568694,8775,1303⟩,
     ⟨1228824,1473824,1570416,1570540,1570401,1473769,1570540,8790,1304⟩,
     ⟨1230153,1475408,1572114,1572215,1572109,1475353,1572114,8805,1309⟩,
     ⟨1231482,1476994,1573821,1573925,1573817,1476992,1476994,8811,1310⟩,
     ⟨1232811,1478572,1575504,1575665,1575497,1478543,1575504,8822,1311⟩,
     ⟨1234140,1480162,1577226,1577330,1577212,1480204,1577330,8830,1311⟩,
     ⟨1235469,1481768,1578918,1578995,1578934,1481821,1578918,8842,1314⟩,
     ⟨1236798,1483292,1580634,1580770,1580642,1483207,1580770,8853,1317⟩,
     ⟨1238127,1484852,1582353,1582465,1582357,1484824,1582353,8863,1319⟩,
     ⟨1239456,1486388,1584078,1584185,1584086,1486397,1486397,8872,1320⟩,
     ⟨1240785,1487986,1585761,1585920,1585752,1488047,1585761,8877,1321⟩,
     ⟨1242114,1489594,1587492,1587555,1587502,1489598,1587492,8886,1323⟩,
     ⟨1243443,1491188,1589199,1589225,1589196,1491226,1589199,8897,1325⟩,
     ⟨1244772,1492846,1590867,1590895,1590862,1492832,1492846,8909,1327⟩,
     ⟨1246101,1494436,1592571,1592590,1592549,1494427,1592571,8919,1329⟩,
     ⟨1247430,1496042,1594266,1594300,1594271,1495912,1594300,8926,1329⟩,
     ⟨1248759,1497592,1595982,1596015,1595972,1497617,1596015,8935,1330⟩,
     ⟨1250088,1499156,1597707,1597715,1597708,1499069,1499156,8942,1330⟩,
     ⟨1251417,1500742,1599411,1599425,1599409,1500719,1599411,8951,1332⟩,
     ⟨1252746,1502338,1601106,1601120,1601124,1502281,1601124,8960,1332⟩,
     ⟨1254075,1503952,1602777,1602810,1602783,1503986,1602777,8974,1335⟩,
     ⟨1255404,1505576,1604478,1604485,1604470,1505603,1604485,8984,1337⟩,
     ⟨1256733,1507162,1606158,1606210,1606164,1507099,1606158,8996,1339⟩,
     ⟨1258062,1508774,1607859,1607865,1607858,1508771,1508774,9007,1342⟩,
     ⟨1259391,1510364,1609566,1609570,1609538,1510366,1,9016,1342⟩,
     ⟨1260720,1511936,1611276,1611280,1611267,1511917,1611280,9024,1343⟩,
     ⟨1262049,1513532,1612962,1612965,1612954,1513556,1612965,9037,1347⟩,
     ⟨1263378,1515124,1614654,1614680,1614662,1515118,1614680,9047,1348⟩,
     ⟨1264707,1516736,1616361,1616365,1616321,1516757,1616361,9056,1350⟩,
     ⟨1266036,1518304,1618059,1618090,1618043,1518341,1518304,9061,1350⟩,
     ⟨1267365,1519912,1619772,1619775,1619737,1519837,1619772,9070,1350⟩,
     ⟨1268694,1521484,1621476,1621480,1621473,1521509,1621480,9079,1352⟩,
     ⟨1270023,1523054,1623189,1623190,1623195,1523027,1623189,9086,1356⟩,
     ⟨1271352,1524662,1624863,1624920,1624847,1524611,1524662,9098,1356⟩,
     ⟨1272681,1526186,1626597,1626625,1626583,1526129,1626597,9111,1358⟩,
     ⟨1274010,1527808,1628286,1628310,1628291,1527581,1527808,9121,1361⟩,
     ⟨1275339,1529422,1629957,1629990,1629929,1529506,1629957,9133,1361⟩,
     ⟨1276668,1530988,1631673,1631695,1631672,1531024,1530988,9143,1362⟩,
     ⟨1277997,1532572,1633374,1633410,1633387,1532509,1633374,9152,1362⟩,
     ⟨1279326,1534142,1635084,1635125,1635088,1534093,1635088,9159,1363⟩,
     ⟨1280655,1535734,1636794,1636815,1636789,1535732,1636815,9168,1365⟩,
     ⟨1281984,1537364,1638468,1638515,1638469,1537393,1638515,9175,1366⟩,
     ⟨1283313,1538954,1640181,1640190,1640191,1538911,1640181,9186,1369⟩,
     ⟨1284642,1540514,1641888,1641925,1641878,1540517,1641925,9195,1370⟩,
     ⟨1285971,1542158,1643568,1643570,1643572,1542178,1542178,9207,1371⟩,
     ⟨1287300,1543778,1645254,1645265,1645259,1543751,1645265,9215,1373⟩,
     ⟨1288629,1545386,1646937,1646975,1646953,1545368,1646937,9224,1375⟩,
     ⟨1289958,1546978,1648626,1648710,1648612,1546919,1648710,9234,1377⟩,
     ⟨1291287,1548548,1650318,1650435,1650327,1548514,1650318,9242,1379⟩,
     ⟨1292616,1550078,1652034,1652170,1652042,1550098,1652042,9255,1381⟩,
     ⟨1293945,1551668,1653744,1653840,1653743,1551671,1653744,9267,1383⟩,
     ⟨1295274,1553264,1655454,1655525,1655437,1553123,1655525,9279,1386⟩,
     ⟨1296603,1554898,1657161,1657170,1657124,1554883,1657170,9286,1387⟩,
     ⟨1297932,1556536,1658838,1658840,1658797,1556522,1658840,9299,1387⟩,
     ⟨1299261,1558142,1660518,1660535,1660526,1558117,1660518,9307,1387⟩,
     ⟨1300590,1559738,1662207,1662245,1662213,1559723,1559738,9316,1388⟩,
     ⟨1301919,1561352,1663908,1663915,1663914,1561384,1663915,9325,1390⟩,
     ⟨1303248,1562966,1665588,1665650,1665566,1562891,1665650,9334,1390⟩,
     ⟨1304577,1564558,1667286,1667335,1667281,1564552,1667335,9345,1392⟩,
     ⟨1305906,1566158,1668996,1669010,1668989,1565971,1565971,9356,1393⟩,
     ⟨1307235,1567712,1670712,1670745,1670711,1567621,1670745,9361,1393⟩,
     ⟨1308564,1569254,1672431,1672460,1672419,1569227,1569254,9373,1395⟩,
     ⟨1309893,1570808,1674126,1674195,1674127,1570822,1674126,9382,1396⟩,
     ⟨1311222,1572412,1675848,1675860,1675842,1572406,1675860,9392,1396⟩,
     ⟨1312551,1573984,1677546,1677565,1677536,1573979,1677546,9404,1398⟩,
     ⟨1313880,1575628,1679229,1679240,1679188,1575607,1575628,9414,1399⟩,
     ⟨1315209,1577206,1680936,1680945,1680924,1577213,1680945,9422,1400⟩,
     ⟨1316538,1578826,1682628,1682640,1682611,1578797,1682640,9429,1402⟩,
     ⟨1317867,1580398,1684332,1684345,1684347,1580359,1684332,9436,1403⟩,
     ⟨1319196,1582018,1686021,1686045,1686034,1581899,1686021,9444,1403⟩,
     ⟨1320525,1583642,1687701,1687745,1687693,1583648,1687745,9452,1404⟩,
     ⟨1321854,1585216,1689414,1689445,1689429,1585166,1689445,9460,1406⟩,
     ⟨1323183,1586806,1691121,1691150,1691116,1586629,1691150,9472,1407⟩,
     ⟨1324512,1588316,1692843,1692885,1692824,1588301,1588316,9484,1410⟩,
     ⟨1325841,1589878,1694547,1694600,1694539,1589951,1694547,9491,1411⟩,
     ⟨1327170,1591514,1696248,1696260,1696226,1591502,1696248,9502,1412⟩,
     ⟨1328499,1593112,1697952,1697965,1697948,1593031,1697965,9508,1413⟩,
     ⟨1329828,1594672,1699659,1699680,1699649,1594681,1594672,9517,1413⟩,
     ⟨1331157,1596244,1701369,1701385,1701371,1596254,1701369,9526,1415⟩,
     ⟨1332486,1597838,1703082,1703095,1703072,1597816,1,9531,1415⟩,
     ⟨1333815,1599424,1704759,1704840,1704731,1599389,1704759,9541,1416⟩,
     ⟨1335144,1600988,1706493,1706520,1706488,1600973,1600988,9548,1416⟩,
     ⟨1336473,1602598,1708179,1708225,1708182,1602491,1708179,9557,1419⟩,
     ⟨1337802,1604216,1709877,1709900,1709876,1604207,1604216,9565,1419⟩,
     ⟨1339131,1605832,1711554,1711590,1711577,1605659,1711554,9578,1422⟩,
     ⟨1340460,1607408,1713273,1713285,1713271,1607353,1607408,9587,1423⟩,
     ⟨1341789,1608974,1714977,1715005,1714972,1608926,1714977,9597,1423⟩,
     ⟨1343118,1610552,1716684,1716720,1716652,1610521,1716720,9606,1424⟩,
     ⟨1344447,1612126,1718373,1718455,1718367,1612127,1718373,9614,1424⟩,
     ⟨1345776,1613728,1720071,1720125,1720054,1613722,1613728,9628,1427⟩,
     ⟨1347105,1615354,1721757,1721800,1721762,1615361,1721800,9636,1428⟩,
     ⟨1348434,1616948,1723464,1723470,1723463,1616879,1723470,9649,1430⟩,
     ⟨1349763,1618556,1725165,1725160,1725157,1618529,1725165,9657,1431⟩] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block4 : Path ⟨1351092,1620146,1726863,1726860,1726844,1620113,1620146,9668,1433⟩ ⟨1784346,2139656,2280783,2280815,2280761,2139533,2139656,12677,1899⟩ :=
  Batch.certify 1329
    [⟨1352421,1621736,1728558,1728580,1728538,1621763,1728558,9676,1435⟩,
     ⟨1353750,1623316,1730244,1730325,1730232,1623281,1730325,9684,1435⟩,
     ⟨1355079,1624894,1731981,1731985,1731982,1624733,1731985,9692,1436⟩,
     ⟨1356408,1626494,1733673,1733670,1733669,1626559,1626494,9701,1439⟩,
     ⟨1357737,1628086,1735362,1735395,1735328,1628077,1735362,9713,1442⟩,
     ⟨1359066,1629722,1737039,1737055,1737057,1629661,1629722,9725,1446⟩,
     ⟨1360395,1631396,1738707,1738715,1738688,1631432,1738715,9733,1448⟩,
     ⟨1361724,1633088,1740369,1740370,1740361,1632983,1633088,9741,1448⟩,
     ⟨1363053,1634686,1742037,1742085,1742069,1634699,1742037,9751,1449⟩,
     ⟨1364382,1636378,1743726,1743725,1743707,1636382,1743725,9756,1449⟩,
     ⟨1365711,1637996,1745403,1745420,1745387,1637999,1745387,9768,1451⟩,
     ⟨1367040,1639588,1747104,1747110,1747109,1639583,1639588,9777,1452⟩,
     ⟨1368369,1641158,1748781,1748865,1748789,1641167,1748781,9787,1452⟩,
     ⟨1369698,1642708,1750506,1750590,1750504,1642696,1750590,9795,1454⟩,
     ⟨1371027,1644316,1752228,1752235,1752233,1644346,1752235,9802,1458⟩,
     ⟨1372356,1645934,1753902,1753965,1753906,1645996,1753906,9806,1460⟩,
     ⟨1373685,1647514,1755624,1755645,1755621,1647503,1755624,9817,1460⟩,
     ⟨1375014,1649156,1757307,1757335,1757301,1649131,1649156,9823,1461⟩,
     ⟨1376343,1650742,1759002,1759045,1758988,1650748,1759045,9832,1464⟩,
     ⟨1377672,1652366,1760676,1760730,1760654,1652431,1652366,9844,1465⟩,
     ⟨1379001,1653976,1762377,1762420,1762383,1653938,1762377,9852,1466⟩,
     ⟨1380330,1655576,1764078,1764115,1764077,1655489,1764115,9862,1466⟩,
     ⟨1381659,1657184,1765764,1765795,1765757,1657238,1765795,9872,1467⟩,
     ⟨1382988,1658746,1767471,1767490,1767486,1658756,1767471,9886,1469⟩,
     ⟨1384317,1660354,1769157,1769195,1769166,1660384,1769157,9894,1470⟩,
     ⟨1385646,1661956,1770876,1770870,1770874,1661902,1770874,9905,1471⟩,
     ⟨1386975,1663544,1772553,1772605,1772554,1663519,1772605,9915,1474⟩,
     ⟨1388304,1665122,1774257,1774300,1774234,1665136,1665122,9928,1475⟩,
     ⟨1389633,1666712,1775967,1775975,1775956,1666709,1775975,9937,1477⟩,
     ⟨1390962,1668302,1777653,1777695,1777664,1668326,1668302,9945,1479⟩,
     ⟨1392291,1669916,1779354,1779380,1779358,1669888,1779358,9955,1481⟩,
     ⟨1393620,1671514,1781049,1781080,1781003,1671373,1671514,9969,1485⟩,
     ⟨1394949,1673102,1782753,1782775,1782697,1673078,1782753,9980,1488⟩,
     ⟨1396278,1674656,1784463,1784475,1784454,1674629,1674656,9991,1489⟩,
     ⟨1397607,1676284,1786149,1786145,1786127,1676312,1786149,10001,1489⟩,
     ⟨1398936,1677902,1787817,1787825,1787828,1677863,1677902,10016,1492⟩,
     ⟨1400265,1679476,1789506,1789590,1789501,1679513,1789506,10022,1496⟩,
     ⟨1401594,1681088,1791207,1791250,1791188,1681009,1681088,10037,1497⟩,
     ⟨1402923,1682668,1792884,1793000,1792882,1682692,1793000,10042,1498⟩,
     ⟨1404252,1684292,1794591,1794635,1794597,1684243,1684292,10055,1501⟩,
     ⟨1405581,1685926,1796286,1796305,1796277,1685893,1796286,10064,1504⟩,
     ⟨1406910,1687502,1797984,1798020,1797978,1687477,1798020,10073,1507⟩,
     ⟨1408239,1689122,1799673,1799695,1799679,1689083,1799695,10083,1508⟩,
     ⟨1409568,1690778,1801347,1801365,1801338,1690777,1690778,10092,1508⟩,
     ⟨1410897,1692346,1803057,1803070,1803067,1692394,1803057,10100,1510⟩,
     ⟨1412226,1693952,1804737,1804790,1804733,1693967,1693952,10110,1513⟩,
     ⟨1413555,1695536,1806453,1806515,1806462,1695353,1806515,10115,1513⟩,
     ⟨1414884,1697128,1808166,1808190,1808163,1697102,1808190,10124,1513⟩,
     ⟨1416213,1698728,1809867,1809865,1809864,1698719,1809867,10134,1516⟩,
     ⟨1417542,1700312,1811529,1811645,1811537,1700303,1700312,10141,1518⟩,
     ⟨1418871,1701914,1813227,1813315,1813196,1702052,1813227,10152,1520⟩,
     ⟨1420200,1703528,1814928,1815000,1814918,1703482,1814928,10163,1522⟩,
     ⟨1421529,1705118,1816638,1816695,1816633,1705121,1816695,10168,1524⟩,
     ⟨1422858,1706746,1818318,1818400,1818306,1706749,1818400,10176,1525⟩,
     ⟨1424187,1708346,1820031,1820070,1820042,1708267,1820070,10185,1526⟩,
     ⟨1425516,1709888,1821738,1821805,1821743,1709906,1709906,10194,1528⟩,
     ⟨1426845,1711474,1823448,1823495,1823444,1711457,1823495,10205,1529⟩,
     ⟨1428174,1713046,1825164,1825205,1825152,1713041,1825205,10213,1531⟩,
     ⟨1429503,1714616,1826862,1826880,1826881,1714658,1826881,10228,1535⟩,
     ⟨1430832,1716202,1828557,1828610,1828547,1716121,1716202,10241,1537⟩,
     ⟨1432161,1717762,1830273,1830310,1830269,1717661,1830269,10252,1539⟩,
     ⟨1433490,1719274,1832004,1832025,1831998,1719278,1832025,10265,1540⟩,
     ⟨1434819,1720904,1833669,1833725,1833699,1720829,1833669,10274,1541⟩,
     ⟨1436148,1722526,1835388,1835400,1835386,1722479,1835400,10279,1541⟩,
     ⟨1437477,1724068,1837098,1837135,1837087,1724063,1837098,10288,1542⟩,
     ⟨1438806,1725664,1838811,1838815,1838809,1725658,1725664,10297,1544⟩,
     ⟨1440135,1727254,1840497,1840525,1840496,1727209,1840525,10309,1545⟩,
     ⟨1441464,1728862,1842156,1842270,1842162,1728749,1842270,10320,1548⟩,
     ⟨1442793,1730492,1843854,1843915,1843814,1730509,1843915,10332,1548⟩,
     ⟨1444122,1732118,1845546,1845580,1845543,1732126,1845580,10341,1549⟩,
     ⟨1445451,1733726,1847256,1847255,1847237,1733743,1847256,10348,1550⟩,
     ⟨1446780,1735318,1848951,1848960,1848938,1735327,1848951,10357,1552⟩,
     ⟨1448109,1736914,1850634,1850695,1850639,1736801,1850634,10365,1553⟩,
     ⟨1449438,1738498,1852332,1852385,1852354,1738451,1852385,10377,1555⟩,
     ⟨1450767,1740128,1854042,1854055,1854041,1740002,1854042,10383,1555⟩,
     ⟨1452096,1741702,1855743,1855770,1855728,1741729,1741702,10391,1557⟩,
     ⟨1453425,1743352,1857432,1857440,1857429,1743313,1857432,10397,1558⟩,
     ⟨1454754,1744924,1859124,1859185,1859123,1744886,1859185,10404,1560⟩,
     ⟨1456083,1746506,1860840,1860835,1860845,1746481,1860845,10419,1563⟩,
     ⟨1457412,1748126,1862532,1862540,1862518,1748087,1862540,10425,1565⟩,
     ⟨1458741,1749752,1864209,1864240,1864212,1749737,1864209,10433,1566⟩,
     ⟨1460070,1751314,1865919,1865950,1865934,1751233,1751314,10443,1569⟩,
     ⟨1461399,1752896,1867599,1867680,1867607,1752916,1867599,10455,1571⟩,
     ⟨1462728,1754492,1869303,1869390,1869301,1754434,1754492,10462,1572⟩,
     ⟨1464057,1756066,1871019,1871070,1871009,1756084,1871019,10471,1572⟩,
     ⟨1465386,1757702,1872714,1872735,1872717,1757701,1757702,10479,1573⟩,
     ⟨1466715,1759244,1874442,1874485,1874411,1759252,1874485,10483,1574⟩,
     ⟨1468044,1760834,1876146,1876165,1876126,1760803,1876165,10496,1578⟩,
     ⟨1469373,1762394,1877841,1877895,1877834,1762343,1877841,10508,1580⟩,
     ⟨1470702,1763996,1879536,1879580,1879556,1763971,1879580,10517,1581⟩,
     ⟨1472031,1765628,1881219,1881270,1881222,1765621,1765621,10524,1586⟩,
     ⟨1473360,1767254,1882911,1882955,1882923,1767194,1767254,10532,1586⟩,
     ⟨1474689,1768852,1884618,1884645,1884617,1768789,1884645,10542,1588⟩,
     ⟨1476018,1770436,1886319,1886335,1886311,1770406,1770436,10553,1591⟩,
     ⟨1477347,1772024,1887996,1888080,1888012,1771946,1887996,10563,1591⟩,
     ⟨1478676,1773586,1889712,1889785,1889692,1773607,1889692,10571,1591⟩,
     ⟨1480005,1775168,1891431,1891490,1891449,1775059,1891431,10576,1591⟩,
     ⟨1481334,1776742,1893153,1893190,1893143,1776643,1776742,10584,1592⟩,
     ⟨1482663,1778278,1894878,1894910,1894872,1778227,1894878,10595,1594⟩,
     ⟨1483992,1779838,1896588,1896620,1896573,1779767,1896620,10607,1596⟩,
     ⟨1485321,1781446,1898277,1898285,1898288,1781516,1898277,10615,1597⟩,
     ⟨1486650,1783106,1899942,1899955,1899954,1783067,1899955,10630,1600⟩,
     ⟨1487979,1784696,1901649,1901675,1901641,1784684,1901649,10636,1600⟩,
     ⟨1489308,1786304,1903344,1903360,1903342,1786312,1903360,10642,1602⟩,
     ⟨1490637,1787908,1905018,1905070,1905036,1787918,1905018,10653,1604⟩,
     ⟨1491966,1789552,1906707,1906730,1906702,1789447,1789552,10667,1605⟩,
     ⟨1493295,1791136,1908399,1908450,1908403,1791119,1908399,10673,1606⟩,
     ⟨1494624,1792754,1910088,1910130,1910083,1792769,1792754,10684,1608⟩,
     ⟨1495953,1794284,1911816,1911855,1911812,1794386,1911855,10692,1609⟩,
     ⟨1497282,1795942,1913484,1913520,1913513,1795882,1913520,10704,1610⟩,
     ⟨1498611,1797484,1915203,1915240,1915193,1797499,1915193,10716,1613⟩,
     ⟨1499940,1799108,1916874,1916955,1916866,1799083,1916955,10726,1615⟩,
     ⟨1501269,1800646,1918569,1918695,1918567,1800667,1918695,10739,1616⟩,
     ⟨1502598,1802258,1920264,1920395,1920254,1802251,1920395,10747,1618⟩,
     ⟨1503927,1803832,1921992,1922070,1922032,1803791,1921992,10752,1619⟩,
     ⟨1505256,1805372,1923723,1923785,1923726,1805386,1805372,10762,1620⟩,
     ⟨1506585,1806974,1925436,1925465,1925399,1806937,1925436,10773,1620⟩,
     ⟨1507914,1808596,1927122,1927135,1927121,1808521,1927135,10784,1622⟩,
     ⟨1509243,1810178,1928808,1928850,1928801,1810237,1928808,10794,1622⟩,
     ⟨1510572,1811794,1930506,1930535,1930509,1811821,1930535,10802,1626⟩,
     ⟨1511901,1813382,1932219,1932240,1932217,1813339,1932219,10810,1627⟩,
     ⟨1513230,1815014,1933893,1933925,1933841,1815011,1815014,10823,1629⟩,
     ⟨1514559,1816576,1935603,1935625,1935584,1816573,1935625,10833,1630⟩,
     ⟨1515888,1818214,1937268,1937320,1937264,1818223,1937320,10843,1632⟩,
     ⟨1517217,1819802,1938984,1938990,1938944,1819807,1938984,10856,1633⟩,
     ⟨1518546,1821416,1940664,1940680,1940666,1821424,1,10865,1634⟩,
     ⟨1519875,1822966,1942368,1942445,1942374,1822909,1942368,10872,1635⟩,
     ⟨1521204,1824556,1944078,1944160,1944061,1824493,1944160,10878,1635⟩,
     ⟨1522533,1826152,1945761,1945885,1945748,1826099,1945885,10886,1636⟩,
     ⟨1523862,1827746,1947486,1947550,1947484,1827683,1947550,10893,1637⟩,
     ⟨1525191,1829344,1949202,1949220,1949192,1829333,1949202,10900,1639⟩,
     ⟨1526520,1830926,1950891,1950960,1950893,1830928,1830926,10906,1640⟩,
     ⟨1527849,1832522,1952616,1952615,1952587,1832479,1952616,10919,1643⟩,
     ⟨1529178,1834114,1954302,1954320,1954288,1834096,1954320,10929,1645⟩,
     ⟨1530507,1835674,1956009,1956035,1955996,1835768,1956035,10937,1646⟩,
     ⟨1531836,1837306,1957692,1957715,1957718,1837231,1957718,10947,1648⟩,
     ⟨1533165,1838854,1959414,1959445,1959412,1838881,1959445,10955,1649⟩,
     ⟨1534494,1840478,1961112,1961115,1961099,1840553,1961115,10962,1650⟩,
     ⟨1535823,1842068,1962804,1962830,1962807,1842104,1962804,10970,1651⟩,
     ⟨1537152,1843666,1964514,1964540,1964522,1843567,1964540,10977,1653⟩,
     ⟨1538481,1845244,1966227,1966235,1966223,1845107,1966227,10987,1654⟩,
     ⟨1539810,1846828,1967916,1967940,1967896,1846856,1967940,10998,1656⟩,
     ⟨1541139,1848416,1969623,1969635,1969604,1848319,1969635,11011,1658⟩,
     ⟨1542468,1850018,1971297,1971335,1971298,1849991,1850018,11022,1661⟩,
     ⟨1543797,1851616,1972992,1973035,1972978,1851608,1972992,11033,1663⟩,
     ⟨1545126,1853188,1974696,1974735,1974707,1853137,1853188,11044,1665⟩,
     ⟨1546455,1854764,1976427,1976440,1976429,1854677,1976427,11048,1665⟩,
     ⟨1547784,1856314,1978146,1978175,1978144,1856294,1978175,11054,1667⟩,
     ⟨1549113,1857892,1979844,1979890,1979831,1857823,1979844,11065,1668⟩,
     ⟨1550442,1859434,1981569,1981585,1981539,1859506,1859434,11076,1669⟩,
     ⟨1551771,1861084,1983231,1983270,1983226,1861057,1983226,11090,1670⟩,
     ⟨1553100,1862678,1984932,1984950,1984913,1862641,1984950,11101,1671⟩,
     ⟨1554429,1864244,1986636,1986685,1986628,1864291,1986685,11107,1672⟩,
     ⟨1555758,1865824,1988352,1988375,1988357,1865809,1988375,11116,1673⟩,
     ⟨1557087,1867396,1990038,1990120,1990044,1867426,1990038,11124,1675⟩,
     ⟨1558416,1868998,1991721,1991840,1991724,1868999,1868998,11134,1677⟩,
     ⟨1559745,1870592,1993419,1993535,1993397,1870616,1993419,11146,1680⟩,
     ⟨1561074,1872182,1995138,1995220,1995119,1872167,1995220,11154,1682⟩,
     ⟨1562403,1873766,1996839,1996910,1996841,1873828,1996910,11160,1684⟩,
     ⟨1563732,1875368,1998546,1998610,1998549,1875346,1998610,11169,1685⟩,
     ⟨1565061,1876922,2000262,2000295,2000292,1876853,1,11181,1685⟩,
     ⟨1566390,1878512,2001981,2002010,2001979,1878437,1878512,11187,1685⟩,
     ⟨1567719,1880092,2003682,2003725,2003687,1880021,2003682,11194,1686⟩,
     ⟨1569048,1881644,2005404,2005440,2005409,1881583,2005440,11202,1686⟩,
     ⟨1570377,1883228,2007129,2007135,2007138,1883233,2007129,11203,1686⟩,
     ⟨1571706,1884812,2008827,2008875,2008832,1884751,1884812,11211,1686⟩,
     ⟨1573035,1886446,2010522,2010535,2010526,1886401,2010535,11219,1687⟩,
     ⟨1574364,1888052,2012193,2012235,2012213,1887941,1888052,11232,1688⟩,
     ⟨1575693,1889662,2013879,2013925,2013872,1889701,2013925,11245,1689⟩,
     ⟨1577022,1891286,2015577,2015590,2015566,1891307,1891286,11255,1690⟩,
     ⟨1578351,1892882,2017278,2017285,2017281,1892869,2017281,11261,1692⟩,
     ⟨1579680,1894538,2018952,2018950,2018933,1894486,2018950,11274,1694⟩,
     ⟨1581009,1896092,2020659,2020675,2020669,1896037,2020659,11283,1696⟩,
     ⟨1582338,1897648,2022366,2022415,2022377,1897577,2022415,11292,1698⟩,
     ⟨1583667,1899196,2024076,2024125,2024092,1899139,2024125,11305,1700⟩,
     ⟨1584996,1900748,2025804,2025830,2025828,1900657,2025828,11313,1701⟩,
     ⟨1586325,1902284,2027514,2027580,2027522,1902296,2027514,11323,1702⟩,
     ⟨1587654,1903856,2029227,2029270,2029251,1903858,1903856,11332,1702⟩,
     ⟨1588983,1905466,2030952,2030960,2030896,1905497,2030960,11337,1703⟩,
     ⟨1590312,1907078,2032617,2032660,2032639,1907092,1907078,11346,1704⟩,
     ⟨1591641,1908674,2034333,2034350,2034319,1908698,1908698,11355,1707⟩,
     ⟨1592970,1910254,2036031,2036090,2036041,1910161,1910254,11359,1707⟩,
     ⟨1594299,1911862,2037741,2037755,2037756,1911866,2037741,11367,1709⟩,
     ⟨1595628,1913468,2039424,2039450,2039408,1913483,2039450,11380,1709⟩,
     ⟨1596957,1915114,2041101,2041125,2041088,1915078,2041125,11392,1709⟩,
     ⟨1598286,1916714,2042787,2042830,2042796,1916629,1916714,11401,1711⟩,
     ⟨1599615,1918298,2044503,2044525,2044483,1918103,2044525,11411,1713⟩,
     ⟨1600944,1919866,2046192,2046245,2046184,1919863,2046245,11422,1713⟩,
     ⟨1602273,1921498,2047881,2047905,2047871,1921447,2047881,11435,1716⟩,
     ⟨1603602,1923056,2049564,2049665,2049572,1923064,2049665,11443,1717⟩,
     ⟨1604931,1924666,2051247,2051360,2051259,1924637,2051259,11455,1721⟩,
     ⟨1606260,1926256,2052969,2053040,2052967,1926254,1926256,11462,1723⟩,
     ⟨1607589,1927798,2054691,2054735,2054724,1927838,2054691,11471,1726⟩,
     ⟨1608918,1929448,2056386,2056390,2056376,1929367,2056390,11483,1728⟩,
     ⟨1610247,1931074,2058072,2058085,2058042,1931039,2058072,11491,1728⟩,
     ⟨1611576,1932682,2059776,2059765,2059778,1932689,1932689,11496,1728⟩,
     ⟨1612905,1934302,2061462,2061475,2061416,1934207,2061475,11507,1729⟩,
     ⟨1614234,1935932,2063139,2063180,2063131,1935901,1935932,11510,1731⟩,
     ⟨1615563,1937494,2064834,2064895,2064846,1937441,2064834,11523,1731⟩,
     ⟨1616892,1939016,2066568,2066640,2066554,1939036,2066568,11530,1731⟩,
     ⟨1618221,1940606,2068293,2068310,2068297,1940587,2068297,11538,1731⟩,
     ⟨1619550,1942186,2069997,2070035,2069991,1942127,1942186,11544,1732⟩,
     ⟨1620879,1943738,2071701,2071745,2071713,1943689,2071745,11557,1734⟩,
     ⟨1622208,1945378,2073393,2073400,2073379,1945361,1945378,11568,1737⟩,
     ⟨1623537,1946954,2075094,2075125,2075087,1946923,2075094,11577,1738⟩,
     ⟨1624866,1948504,2076813,2076830,2076788,1948463,1948504,11590,1739⟩,
     ⟨1626195,1950068,2078514,2078535,2078503,1950047,2078514,11602,1741⟩,
     ⟨1627524,1951664,2080212,2080245,2080211,1951598,2080245,11611,1742⟩,
     ⟨1628853,1953274,2081898,2081955,2081884,1953281,2081955,11618,1742⟩,
     ⟨1630182,1954886,2083599,2083625,2083592,1954843,1954886,11628,1742⟩,
     ⟨1631511,1956466,2085282,2085360,2085286,1956427,2085282,11637,1742⟩,
     ⟨1632840,1958048,2087004,2087035,2087008,1958066,2087035,11645,1743⟩,
     ⟨1634169,1959614,2088708,2088750,2088709,1959617,2088708,11658,1747⟩,
     ⟨1635498,1961228,2090406,2090450,2090396,1961146,2090450,11665,1748⟩,
     ⟨1636827,1962836,2092116,2092125,2092111,1962818,2092125,11671,1750⟩,
     ⟨1638156,1964462,2093802,2093810,2093798,1964413,2093798,11678,1751⟩,
     ⟨1639485,1966036,2095494,2095545,2095471,1966019,2095494,11689,1752⟩,
     ⟨1640814,1967626,2097201,2097235,2097207,1967537,1967626,11697,1754⟩,
     ⟨1642143,1969222,2098899,2098935,2098901,1969187,2098899,11706,1756⟩,
     ⟨1643472,1970812,2100594,2100630,2100588,1970804,2100630,11718,1758⟩,
     ⟨1644801,1972414,2102274,2102345,2102261,1972399,2102274,11728,1760⟩,
     ⟨1646130,1973966,2104011,2104060,2103997,1973917,1973966,11733,1760⟩,
     ⟨1647459,1975594,2105703,2105745,2105691,1975567,2105703,11738,1761⟩,
     ⟨1648788,1977218,2107392,2107420,2107378,1977239,2107420,11746,1764⟩,
     ⟨1650117,1978754,2109123,2109165,2109114,1978559,2109123,11756,1764⟩,
     ⟨1651446,1980352,2110833,2110835,2110836,1980319,1980352,11761,1764⟩,
     ⟨1652775,1981922,2112516,2112565,2112509,1981936,2112565,11774,1767⟩,
     ⟨1654104,1983532,2114193,2114285,2114217,1983487,1983532,11783,1769⟩,
     ⟨1655433,1985104,2115897,2116020,2115883,1985071,2115897,11790,1771⟩,
     ⟨1656762,1986706,2117616,2117700,2117591,1986743,1986706,11795,1771⟩,
     ⟨1658091,1988278,2119353,2119385,2119348,1988261,2119353,11799,1772⟩,
     ⟨1659420,1989874,2121036,2121095,2121028,1989878,2121095,11810,1773⟩,
     ⟨1660749,1991476,2122746,2122770,2122757,1991473,2122746,11818,1774⟩,
     ⟨1662078,1993042,2124438,2124515,2124458,1992947,2124515,11828,1777⟩,
     ⟨1663407,1994596,2126121,2126270,2126138,1994663,2126270,11838,1778⟩,
     ⟨1664736,1996192,2127837,2127965,2127839,1996159,1996192,11845,1778⟩,
     ⟨1666065,1997788,2129544,2129655,2129533,1997743,2129655,11855,1780⟩,
     ⟨1667394,1999376,2131248,2131360,2131234,1999327,2131360,11863,1782⟩,
     ⟨1668723,2000956,2132949,2133055,2132914,2000944,2133055,11876,1784⟩,
     ⟨1670052,2002498,2134659,2134780,2134657,2002451,2002498,11887,1785⟩,
     ⟨1671381,2004098,2136366,2136475,2136351,2004101,2136366,11894,1785⟩,
     ⟨1672710,2005688,2138067,2138175,2138059,2005663,2005688,11902,1786⟩,
     ⟨1674039,2007266,2139792,2139865,2139788,2007247,2139865,11908,1787⟩,
     ⟨1675368,2008826,2141514,2141550,2141489,2008831,2141550,11922,1789⟩,
     ⟨1676697,2010506,2143173,2143200,2143183,2010514,2143173,11928,1793⟩,
     ⟨1678026,2012102,2144886,2144895,2144884,2012098,2144884,11938,1794⟩,
     ⟨1679355,2013682,2146593,2146605,2146592,2013649,2146605,11947,1796⟩,
     ⟨1680684,2015296,2148273,2148295,2148279,2015233,2015296,11957,1797⟩,
     ⟨1682013,2016922,2149971,2149965,2149973,2016883,2149971,11965,1800⟩,
     ⟨1683342,2018566,2151633,2151690,2151611,2018533,2018566,11971,1802⟩,
     ⟨1684671,2020208,2153292,2153360,2153263,2020238,2153263,11984,1804⟩,
     ⟨1686000,2021846,2154966,2155070,2154943,2021833,2155070,11991,1806⟩,
     ⟨1687329,2023478,2156652,2156735,2156658,2023472,2156735,11999,1807⟩,
     ⟨1688658,2025124,2158332,2158425,2158317,2025089,2158425,12007,1807⟩,
     ⟨1689987,2026726,2160048,2160090,2160032,2026739,2160090,12015,1809⟩,
     ⟨1691316,2028314,2161749,2161785,2161754,2028301,2161749,12025,1809⟩,
     ⟨1692645,2029862,2163474,2163505,2163483,2029819,2163505,12032,1810⟩,
     ⟨1693974,2031466,2165172,2165195,2165177,2031458,2165195,12041,1810⟩,
     ⟨1695303,2033068,2166873,2166895,2166871,2033086,2166873,12048,1812⟩,
     ⟨1696632,2034632,2168589,2168615,2168579,2034626,2034632,12055,1813⟩,
     ⟨1697961,2036246,2170269,2170310,2170252,2036309,2170252,12063,1815⟩,
     ⟨1699290,2037842,2171982,2172015,2171981,2037761,2172015,12069,1815⟩,
     ⟨1700619,2039446,2173677,2173705,2173661,2039411,2173705,12079,1819⟩,
     ⟨1701948,2040982,2175408,2175450,2175362,2040973,2175450,12086,1822⟩,
     ⟨1703277,2042578,2177103,2177130,2177098,2042557,2177103,12096,1823⟩,
     ⟨1704606,2044148,2178813,2178845,2178806,2044141,2044148,12104,1824⟩,
     ⟨1705935,2045752,2180514,2180515,2180507,2045747,2180514,12117,1826⟩,
     ⟨1707264,2047312,2182212,2182215,2182201,2047243,2182215,12136,1828⟩,
     ⟨1708593,2048902,2183907,2183920,2183916,2048926,2183907,12141,1829⟩,
     ⟨1709922,2050534,2185584,2185600,2185596,2050477,2185600,12154,1829⟩,
     ⟨1711251,2052184,2187264,2187270,2187269,2052182,2187264,12162,1830⟩,
     ⟨1712580,2053742,2188941,2189055,2188928,2053733,2053742,12172,1831⟩,
     ⟨1713909,2055358,2190639,2190715,2190643,2055317,2190715,12183,1832⟩,
     ⟨1715238,2056966,2192334,2192405,2192337,2057011,2056966,12191,1835⟩,
     ⟨1716567,2058562,2194044,2194095,2194024,2058551,2194044,12200,1835⟩,
     ⟨1717896,2060146,2195757,2195775,2195732,2059937,2060146,12216,1838⟩,
     ⟨1719225,2061716,2197461,2197470,2197454,2061697,2197470,12224,1838⟩,
     ⟨1720554,2063312,2199174,2199180,2199148,2063237,2199180,12229,1839⟩,
     ⟨1721883,2064884,2200857,2200895,2200856,2064887,2200895,12242,1841⟩,
     ⟨1723212,2066486,2202534,2202650,2202529,2066482,2202650,12247,1842⟩,
     ⟨1724541,2068036,2204259,2204360,2204251,2067967,2204259,12256,1843⟩,
     ⟨1725870,2069636,2205957,2206035,2205959,2069639,2069636,12266,1844⟩,
     ⟨1727199,2071226,2207658,2207765,2207653,2071091,2207658,12275,1849⟩,
     ⟨1728528,2072836,2209383,2209410,2209333,2072873,2072836,12280,1849⟩,
     ⟨1729857,2074382,2211108,2211145,2211083,2074369,2211108,12286,1849⟩,
     ⟨1731186,2075966,2212809,2212845,2212798,2075953,2075966,12296,1850⟩,
     ⟨1732515,2077552,2214507,2214545,2214499,2077493,2214507,12307,1851⟩,
     ⟨1733844,2079146,2216208,2216245,2216179,2079143,2216245,12317,1851⟩,
     ⟨1735173,2080702,2217933,2217945,2217943,2080727,2217943,12322,1852⟩,
     ⟨1736502,2082286,2219637,2219675,2219623,2082289,2082286,12327,1854⟩,
     ⟨1737831,2083852,2221347,2221380,2221366,2083829,2221347,12337,1855⟩,
     ⟨1739160,2085472,2223027,2223075,2223004,2085479,2085472,12350,1856⟩,
     ⟨1740489,2087084,2224734,2224735,2224719,2087063,2224734,12361,1856⟩,
     ⟨1741818,2088656,2226438,2226440,2226434,2088559,2226440,12373,1857⟩,
     ⟨1743147,2090252,2228106,2228145,2228128,2090209,2228145,12387,1860⟩,
     ⟨1744476,2091832,2229786,2229870,2229822,2091848,2091848,12398,1863⟩,
     ⟨1745805,2093422,2231499,2231585,2231502,2093377,2231499,12404,1864⟩,
     ⟨1747134,2095024,2233194,2233280,2233196,2094983,2233280,12414,1865⟩,
     ⟨1748463,2096602,2234916,2234975,2234911,2096501,2234916,12423,1867⟩,
     ⟨1749792,2098174,2236602,2236690,2236619,2098151,2236690,12434,1868⟩,
     ⟨1751121,2099732,2238321,2238400,2238327,2099669,2099669,12444,1868⟩,
     ⟨1752450,2101312,2240037,2240085,2240049,2101319,2101312,12454,1870⟩,
     ⟨1753779,2102914,2241744,2241775,2241736,2102881,2241775,12462,1871⟩,
     ⟨1755108,2104528,2243418,2243495,2243416,2104531,2243495,12472,1872⟩,
     ⟨1756437,2106124,2245137,2245145,2245138,2106071,2245145,12482,1872⟩,
     ⟨1757766,2107724,2246811,2246870,2246783,2107699,2107724,12495,1873⟩,
     ⟨1759095,2109334,2248503,2248545,2248512,2109283,2248545,12504,1873⟩,
     ⟨1760424,2110904,2250219,2250250,2250227,2110889,2110904,12513,1874⟩,
     ⟨1761753,2112472,2251917,2251955,2251921,2112473,2251917,12528,1875⟩,
     ⟨1763082,2114066,2253609,2253675,2253608,2114057,2114066,12536,1876⟩,
     ⟨1764411,2115668,2255289,2255375,2255309,2115641,2255309,12547,1878⟩,
     ⟨1765740,2117258,2256996,2257080,2256989,2117203,2117258,12556,1878⟩,
     ⟨1767069,2118848,2258712,2258760,2258704,2118853,2258712,12563,1879⟩,
     ⟨1768398,2120474,2260416,2260420,2260412,2120437,2260420,12572,1881⟩,
     ⟨1769727,2122084,2262096,2262125,2262092,2122087,2262096,12583,1882⟩,
     ⟨1771056,2123678,2263791,2263825,2263786,2123627,2123678,12593,1884⟩,
     ⟨1772385,2125282,2265504,2265505,2265494,2125211,2265504,12599,1886⟩,
     ⟨1773714,2126924,2267166,2267225,2267132,2126839,2267225,12609,1886⟩,
     ⟨1775043,2128498,2268888,2268890,2268889,2128489,2268888,12616,1888⟩,
     ⟨1776372,2130068,2270559,2270655,2270562,2130062,2130068,12628,1891⟩,
     ⟨1777701,2131702,2272239,2272340,2272242,2131712,2272242,12636,1892⟩,
     ⟨1779030,2133224,2273964,2274105,2273957,2133197,2274105,12644,1893⟩,
     ⟨1780359,2134826,2275659,2275800,2275679,2134781,2275659,12649,1894⟩,
     ⟨1781688,2136404,2277372,2277520,2277352,2136398,2277520,12658,1896⟩,
     ⟨1783017,2138068,2279052,2279155,2279067,2138048,2279052,12666,1898⟩] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block5 : Path ⟨1784346,2139656,2280783,2280815,2280761,2139533,2139656,12677,1899⟩ second :=
  Batch.certify 1329
    [⟨1785675,2141234,2282457,2282555,2282462,2141051,2282457,12691,1901⟩,
     ⟨1787004,2142848,2284158,2284210,2284156,2142811,2284210,12701,1902⟩,
     ⟨1788333,2144404,2285898,2285900,2285892,2144351,2285898,12707,1902⟩,
     ⟨1789662,2146006,2287578,2287630,2287593,2145968,2287630,12714,1902⟩,
     ⟨1790991,2147596,2289279,2289330,2289287,2147563,2289287,12723,1904⟩,
     ⟨1792320,2149228,2290983,2290985,2290967,2149213,2149228,12731,1907⟩,
     ⟨1793649,2150818,2292657,2292705,2292654,2150863,2292657,12743,1909⟩,
     ⟨1794978,2152466,2294322,2294380,2294299,2152447,2294380,12759,1913⟩,
     ⟨1796307,2154112,2296002,2296035,2296007,2154086,2296035,12769,1914⟩,
     ⟨1797636,2155682,2297718,2297730,2297729,2155681,2155681,12778,1916⟩,
     ⟨1798965,2157308,2299398,2299415,2299409,2157221,2299398,12789,1916⟩,
     ⟨1800294,2158888,2301093,2301150,2301082,2158871,2158888,12797,1917⟩,
     ⟨1801623,2160434,2302821,2302855,2302832,2160433,2302855,12805,1918⟩,
     ⟨1802952,2161994,2304534,2304560,2304547,2161841,2304560,12820,1921⟩,
     ⟨1804281,2163566,2306232,2306260,2306241,2163568,2306241,12830,1924⟩,
     ⟨1805610,2165138,2307948,2307965,2307949,2165141,2307965,12840,1926⟩,
     ⟨1806939,2166748,2309637,2309655,2309643,2166758,2309655,12848,1927⟩,
     ⟨1808268,2168324,2311356,2311355,2311351,2168342,2311355,12858,1928⟩,
     ⟨1809597,2169992,2313012,2313045,2312989,2169959,2313012,12867,1929⟩,
     ⟨1810926,2171546,2314707,2314770,2314711,2171543,2171546,12880,1929⟩,
     ⟨1812255,2173114,2316441,2316455,2316447,2173061,2316441,12887,1930⟩,
     ⟨1813584,2174714,2318124,2318145,2318127,2174689,2318145,12901,1930⟩,
     ⟨1814913,2176316,2319816,2319865,2319814,2176273,2319865,12908,1932⟩,
     ⟨1816242,2177908,2321499,2321590,2321473,2177923,2177908,12917,1932⟩,
     ⟨1817571,2179532,2323194,2323265,2323181,2179529,2323194,12924,1934⟩,
     ⟨1818900,2181104,2324913,2324965,2324903,2180981,2181104,12936,1934⟩,
     ⟨1820229,2182664,2326623,2326665,2326618,2182631,2326665,12947,1939⟩,
     ⟨1821558,2184286,2328324,2328335,2328319,2184292,2328335,12953,1939⟩,
     ⟨1822887,2185886,2330007,2330035,2330013,2185898,2330035,12965,1942⟩,
     ⟨1824216,2187476,2331702,2331720,2331714,2187526,2331714,12978,1943⟩,
     ⟨1825545,2189056,2333406,2333455,2333394,2189066,2333455,12987,1944⟩,
     ⟨1826874,2190646,2335104,2335150,2335102,2190628,2335150,12996,1945⟩,
     ⟨1828203,2192236,2336802,2336865,2336789,2192234,2336802,13004,1947⟩,
     ⟨1829532,2193778,2338512,2338630,2338504,2193796,2338630,13009,1947⟩,
     ⟨1830861,2195408,2340198,2340290,2340191,2195413,2340198,13021,1949⟩,
     ⟨1832190,2197004,2341923,2341930,2341927,2196986,2197004,13034,1952⟩,
     ⟨1833519,2198614,2343594,2343645,2343593,2198603,2343645,13045,1953⟩,
     ⟨1834848,2200202,2345307,2345325,2345308,2200187,2200202,13055,1955⟩,
     ⟨1836177,2201812,2346996,2347025,2346988,2201749,2346996,13064,1956⟩,
     ⟨1837506,2203402,2348703,2348705,2348689,2203399,2203402,13076,1956⟩,
     ⟨1838835,2204992,2350398,2350415,2350404,2204983,2350398,13083,1957⟩,
     ⟨1840164,2206592,2352087,2352130,2352084,2206567,2206592,13092,1958⟩,
     ⟨1841493,2208152,2353797,2353850,2353778,2208151,2353797,13102,1959⟩,
     ⟨1842822,2209762,2355483,2355545,2355493,2209757,2209762,13110,1959⟩,
     ⟨1844151,2211332,2357211,2357240,2357229,2211308,2357211,13118,1959⟩,
     ⟨1845480,2212948,2358912,2358915,2358909,2212936,2358915,13126,1959⟩,
     ⟨1846809,2214614,2360577,2360605,2360582,2214608,2360577,13131,1959⟩,
     ⟨1848138,2216246,2362254,2362305,2362248,2216203,2362305,13139,1962⟩,
     ⟨1849467,2217892,2363943,2363965,2363921,2217809,2363943,13148,1963⟩,
     ⟨1850796,2219516,2365617,2365650,2365622,2219503,2219516,13158,1965⟩,
     ⟨1852125,2221096,2367327,2367350,2367337,2221087,2367327,13165,1965⟩,
     ⟨1853454,2222714,2369019,2369020,2369003,2222704,2222714,13179,1967⟩,
     ⟨1854783,2224268,2370729,2370745,2370732,2224277,2370729,13187,1967⟩,
     ⟨1856112,2225824,2372439,2372470,2372419,2225861,2225824,13198,1969⟩,
     ⟨1857441,2227402,2374149,2374180,2374169,2227291,2374169,13205,1970⟩,
     ⟨1858770,2229002,2375841,2375890,2375842,2228941,2229002,13215,1970⟩,
     ⟨1860099,2230588,2377536,2377575,2377529,2230591,2377536,13228,1973⟩,
     ⟨1861428,2232214,2379252,2379250,2379251,2232043,2379250,13231,1973⟩,
     ⟨1862757,2233792,2380938,2380990,2380924,2233759,2380990,13241,1976⟩,
     ⟨1864086,2235346,2382651,2382685,2382646,2235376,2235346,13253,1977⟩,
     ⟨1865415,2236954,2384352,2384365,2384333,2236949,2384352,13263,1980⟩,
     ⟨1866744,2238596,2386029,2386030,2386027,2238599,2238596,13274,1982⟩,
     ⟨1868073,2240132,2387766,2387765,2387763,2240029,2387766,13281,1983⟩,
     ⟨1869402,2241716,2389461,2389465,2389464,2241679,2241716,13290,1984⟩,
     ⟨1870731,2243302,2391159,2391170,2391172,2243263,2391172,13300,1985⟩,
     ⟨1872060,2244868,2392851,2392930,2392831,2244803,2244868,13310,1986⟩,
     ⟨1873389,2246464,2394546,2394595,2394539,2246431,2394546,13324,1988⟩,
     ⟨1874718,2248058,2396256,2396285,2396247,2248037,2396285,13332,1989⟩,
     ⟨1876047,2249648,2397972,2397970,2397969,2249621,2397972,13339,1990⟩,
     ⟨1877376,2251244,2399661,2399680,2399663,2251183,2251244,13349,1992⟩,
     ⟨1878705,2252836,2401356,2401375,2401322,2252888,2401375,13361,1994⟩,
     ⟨1880034,2254436,2403054,2403055,2403044,2254439,2403055,13371,1999⟩,
     ⟨1881363,2256046,2404758,2404750,2404759,2256001,2404758,13377,1999⟩,
     ⟨1882692,2257658,2406438,2406450,2406439,2257651,2406450,13387,2000⟩,
     ⟨1884021,2259232,2408133,2408195,2408119,2259191,2408133,13396,2000⟩,
     ⟨1885350,2260816,2409837,2409870,2409841,2260786,2260816,13409,2001⟩,
     ⟨1886679,2262352,2411562,2411610,2411563,2262271,2411562,13416,2002⟩,
     ⟨1888008,2263876,2413293,2413315,2413292,2263921,2263876,13429,2005⟩,
     ⟨1889337,2265512,2414988,2414990,2414986,2265593,2414990,13434,2005⟩,
     ⟨1890666,2267158,2416656,2416655,2416659,2267122,1,13449,2007⟩,
     ⟨1891995,2268778,2418327,2418335,2418332,2268838,2418335,13460,2008⟩,
     ⟨1893324,2270378,2419998,2420085,2419991,2270323,2420085,13473,2008⟩,
     ⟨1894653,2271932,2421714,2421780,2421727,2271929,2421714,13483,2011⟩,
     ⟨1895982,2273566,2423406,2423460,2423372,2273513,2423460,13494,2012⟩,
     ⟨1897311,2275102,2425128,2425180,2425108,2275031,2425128,13505,2013⟩,
     ⟨1898640,2276698,2426799,2426885,2426837,2276692,2276698,13515,2013⟩,
     ⟨1899969,2278258,2428548,2428575,2428559,2278177,2428548,13521,2014⟩,
     ⟨1901298,2279846,2430258,2430280,2430239,2279827,2430280,13529,2015⟩,
     ⟨1902627,2281448,2431962,2431975,2431961,2281411,2431962,13534,2015⟩,
     ⟨1903956,2283056,2433651,2433675,2433669,2283017,2283056,13542,2017⟩,
     ⟨1905285,2284616,2435376,2435400,2435384,2284601,2435376,13546,2018⟩,
     ⟨1906614,2286188,2437077,2437115,2437078,2286119,2286188,13558,2019⟩,
     ⟨1907943,2287748,2438781,2438855,2438779,2287637,2438781,13567,2020⟩,
     ⟨1909272,2289314,2440506,2440560,2440494,2289331,2440560,13574,2021⟩,
     ⟨1910601,2290906,2442192,2442250,2442188,2290948,2442188,13586,2021⟩,
     ⟨1911930,2292478,2443902,2443965,2443903,2292488,2443965,13594,2022⟩,
     ⟨1913259,2294084,2445591,2445660,2445597,2294039,2445591,13606,2023⟩,
     ⟨1914588,2295668,2447307,2447335,2447291,2295623,2295668,13618,2025⟩,
     ⟨1915917,2297254,2448996,2449055,2448999,2297251,2448996,13627,2025⟩,
     ⟨1917246,2298878,2450652,2450760,2450658,2298868,2450658,13640,2027⟩,
     ⟨1918575,2300468,2452371,2452450,2452359,2300474,2452371,13648,2028⟩,
     ⟨1919904,2302042,2454102,2454130,2454067,2302058,2454130,13656,2030⟩,
     ⟨1921233,2303594,2455809,2455835,2455824,2303521,2455809,13670,2030⟩,
     ⟨1922562,2305228,2457489,2457510,2457476,2305171,2457489,13683,2031⟩,
     ⟨1923891,2306798,2459196,2459220,2459191,2306777,2459196,13692,2032⟩,
     ⟨1925220,2308354,2460903,2460935,2460927,2308262,2308354,13703,2033⟩,
     ⟨1926549,2309962,2462619,2462615,2462614,2309912,2462619,13708,2034⟩,
     ⟨1927878,2311556,2464314,2464325,2464329,2311529,2311556,13715,2035⟩,
     ⟨1929207,2313182,2465991,2466030,2465974,2313179,2466030,13725,2035⟩,
     ⟨1930536,2314754,2467692,2467750,2467696,2314807,2467696,13731,2036⟩,
     ⟨1931865,2316382,2469387,2469420,2469397,2316424,2469387,13739,2038⟩,
     ⟨1933194,2318002,2471091,2471085,2471084,2318041,2318002,13749,2039⟩,
     ⟨1934523,2319614,2472783,2472785,2472771,2319559,2472783,13758,2041⟩,
     ⟨1935852,2321224,2474457,2474485,2474444,2321198,2321224,13770,2041⟩,
     ⟨1937181,2322856,2476143,2476160,2476124,2322881,2322881,13779,2041⟩,
     ⟨1938510,2324486,2477838,2477840,2477839,2324443,2477840,13785,2042⟩,
     ⟨1939839,2326084,2479524,2479560,2479519,2326027,2479524,13793,2044⟩,
     ⟨1941168,2327702,2481216,2481250,2481213,2327677,2481250,13802,2046⟩,
     ⟨1942497,2329294,2482899,2482940,2482914,2329316,2482899,13813,2048⟩,
     ⟨1943826,2330914,2484588,2484630,2484608,2330933,2484608,13822,2048⟩,
     ⟨1945155,2332502,2486271,2486380,2486281,2332451,2486271,13831,2049⟩,
     ⟨1946484,2334056,2488008,2488090,2487989,2334013,2488090,13837,2050⟩,
     ⟨1947813,2335616,2489703,2489835,2489683,2335399,2489703,13851,2051⟩,
     ⟨1949142,2337134,2491404,2491595,2491391,2337049,2491595,13863,2053⟩,
     ⟨1950471,2338694,2493093,2493335,2493092,2338688,2493093,13874,2056⟩,
     ⟨1951800,2340298,2494836,2494960,2494849,2340217,2494960,13880,2056⟩,
     ⟨1953129,2341876,2496531,2496665,2496536,2341867,2496531,13892,2057⟩,
     ⟨1954458,2343506,2498247,2498305,2498237,2343407,2343506,13903,2058⟩,
     ⟨1955787,2345096,2499921,2500035,2499896,2345101,2500035,13913,2060⟩,
     ⟨1957116,2346706,2501619,2501720,2501632,2346641,2346706,13919,2060⟩,
     ⟨1958445,2348282,2503356,2503395,2503354,2348203,2503395,13927,2061⟩,
     ⟨1959774,2349866,2505063,2505100,2505069,2349743,2349866,13934,2061⟩,
     ⟨1961103,2351414,2506782,2506800,2506805,2351371,2506782,13944,2062⟩,
     ⟨1962432,2353034,2508477,2508495,2508464,2352988,2353034,13953,2062⟩,
     ⟨1963761,2354602,2510184,2510210,2510179,2354561,2510179,13962,2064⟩,
     ⟨1965090,2356156,2511894,2511935,2511887,2356079,2511935,13972,2064⟩,
     ⟨1966419,2357732,2513601,2513655,2513546,2357762,2513601,13982,2066⟩,
     ⟨1967748,2359324,2515287,2515335,2515268,2359291,2359324,13997,2071⟩,
     ⟨1969077,2360912,2516991,2517025,2516983,2360941,2517025,14007,2073⟩,
     ⟨1970406,2362516,2518692,2518695,2518691,2362459,2518691,14020,2077⟩,
     ⟨1971735,2364136,2520363,2520415,2520343,2364043,2520415,14029,2078⟩,
     ⟨1973064,2365702,2522088,2522115,2522079,2365693,2522115,14036,2079⟩,
     ⟨1974393,2367304,2523801,2523805,2523787,2367167,2523801,14042,2082⟩,
     ⟨1975722,2368906,2525487,2525515,2525474,2368861,2368906,14049,2083⟩,
     ⟨1977051,2370448,2527179,2527270,2527182,2370467,2527182,14059,2084⟩,
     ⟨1978380,2372014,2528904,2529000,2528911,2371853,2372014,14066,2085⟩,
     ⟨1979709,2373584,2530632,2530680,2530633,2373503,2530632,14072,2087⟩,
     ⟨1981038,2375168,2532348,2532350,2532313,2375186,2532350,14084,2089⟩,
     ⟨1982367,2376812,2534031,2534025,2534028,2376781,2534031,14092,2090⟩,
     ⟨1983696,2378458,2535672,2535735,2535687,2378431,2378431,14103,2091⟩,
     ⟨1985025,2380016,2537373,2537485,2537353,2380037,2537373,14112,2091⟩,
     ⟨1986354,2381584,2539104,2539135,2539082,2381489,2539135,14128,2094⟩,
     ⟨1987683,2383226,2540781,2540815,2540776,2383238,2540815,14135,2095⟩,
     ⟨1989012,2384798,2542479,2542550,2542456,2384789,2384798,14144,2096⟩,
     ⟨1990341,2386346,2544186,2544285,2544213,2386274,2544186,14152,2097⟩,
     ⟨1991670,2387932,2545887,2545995,2545893,2387869,2387932,14162,2098⟩,
     ⟨1992999,2389456,2547621,2547695,2547636,2389442,2547621,14174,2101⟩,
     ⟨1994328,2391064,2549334,2549350,2549344,2391059,2549350,14183,2102⟩,
     ⟨1995657,2392706,2551014,2551045,2551031,2392687,2551045,14188,2102⟩,
     ⟨1996986,2394356,2552691,2552725,2552683,2394293,2394356,14198,2103⟩,
     ⟨1998315,2395954,2554407,2554410,2554391,2395811,2554407,14205,2103⟩,
     ⟨1999644,2397634,2556072,2556070,2556071,2397571,2556070,14210,2103⟩,
     ⟨2000973,2399252,2557746,2557780,2557744,2399177,2557780,14221,2106⟩,
     ⟨2002302,2400824,2559453,2559480,2559452,2400871,2400824,14229,2109⟩,
     ⟨2003631,2402404,2561151,2561190,2561153,2402411,2561153,14240,2110⟩,
     ⟨2004960,2404046,2562843,2562845,2562826,2404039,2404046,14252,2111⟩,
     ⟨2006289,2405602,2564544,2564575,2564541,2405579,2564575,14262,2113⟩,
     ⟨2007618,2407252,2566224,2566240,2566207,2407229,2566240,14272,2115⟩,
     ⟨2008947,2408834,2567919,2567945,2567922,2408846,2567945,14282,2116⟩,
     ⟨2010276,2410376,2569629,2569675,2569637,2410397,2410376,14295,2117⟩,
     ⟨2011605,2411998,2571327,2571330,2571331,2411992,2571327,14305,2119⟩,
     ⟨2012934,2413594,2573022,2573045,2573011,2413543,2573045,14315,2122⟩,
     ⟨2014263,2415152,2574729,2574760,2574726,2415127,2574729,14325,2124⟩,
     ⟨2015592,2416738,2576421,2576470,2576448,2416711,2416738,14334,2127⟩,
     ⟨2016921,2418368,2578116,2578130,2578121,2418251,2578121,14347,2129⟩,
     ⟨2018250,2419922,2579817,2579850,2579829,2419934,2579817,14358,2134⟩,
     ⟨2019579,2421478,2581536,2581560,2581516,2421529,2581536,14369,2134⟩,
     ⟨2020908,2423068,2583246,2583275,2583196,2423047,2583275,14377,2135⟩,
     ⟨2022237,2424668,2584917,2584985,2584918,2424686,2584985,14387,2135⟩,
     ⟨2023566,2426272,2586621,2586685,2586612,2426149,2426272,14397,2137⟩,
     ⟨2024895,2427896,2588319,2588345,2588306,2427898,2588345,14404,2137⟩,
     ⟨2026224,2429492,2590023,2590045,2590021,2429383,2429492,14413,2138⟩,
     ⟨2027553,2431066,2591727,2591765,2591736,2430956,2591727,14418,2138⟩,
     ⟨2028882,2432618,2593464,2593460,2593458,2432617,2593460,14426,2139⟩,
     ⟨2030211,2434234,2595141,2595140,2595145,2434157,2595141,14442,2141⟩,
     ⟨2031540,2435872,2596806,2596860,2596797,2435807,2596860,14450,2142⟩,
     ⟨2032869,2437424,2598534,2598575,2598526,2437303,2598534,14456,2144⟩,
     ⟨2034198,2439026,2600229,2600255,2600234,2439008,2439026,14466,2146⟩,
     ⟨2035527,2440594,2601927,2602000,2601928,2440537,2602000,14472,2146⟩,
     ⟨2036856,2442238,2603619,2603655,2603608,2442187,2442238,14480,2149⟩,
     ⟨2038185,2443844,2605323,2605345,2605309,2443771,2605345,14490,2150⟩,
     ⟨2039514,2445466,2607006,2607040,2606968,2445388,2607040,14500,2152⟩,
     ⟨2040843,2447026,2608716,2608745,2608732,2447038,2608745,14505,2152⟩,
     ⟨2042172,2448664,2610402,2610425,2610412,2448644,2610425,14514,2153⟩,
     ⟨2043501,2450218,2612109,2612140,2612113,2450173,2612113,14527,2153⟩,
     ⟨2044830,2451854,2613801,2613805,2613779,2451856,2451854,14536,2155⟩,
     ⟨2046159,2453452,2615496,2615505,2615487,2453396,2615496,14549,2155⟩,
     ⟨2047488,2455036,2617164,2617235,2617167,2455013,2455036,14561,2155⟩,
     ⟨2048817,2456596,2618886,2618925,2618889,2456509,2618886,14574,2157⟩,
     ⟨2050146,2458184,2620587,2620615,2620611,2458093,2458184,14583,2157⟩,
     ⟨2051475,2459792,2622297,2622305,2622284,2459743,2622305,14590,2160⟩,
     ⟨2052804,2461454,2623962,2623985,2623943,2461481,2623985,14597,2162⟩,
     ⟨2054133,2462986,2625669,2625725,2625686,2462977,2625725,14606,2164⟩,
     ⟨2055462,2464564,2627391,2627410,2627394,2464528,2464564,14618,2165⟩,
     ⟨2056791,2466166,2629083,2629100,2629081,2466211,2629081,14628,2166⟩,
     ⟨2058120,2467786,2630763,2630805,2630761,2467784,2467786,14638,2169⟩,
     ⟨2059449,2469358,2632458,2632515,2632483,2469346,2632515,14648,2170⟩,
     ⟨2060778,2470952,2634186,2634190,2634177,2470919,2634190,14657,2173⟩,
     ⟨2062107,2472586,2635842,2635915,2635822,2472569,2635842,14665,2174⟩,
     ⟨2063436,2474174,2637534,2637600,2637544,2474219,2637544,14676,2175⟩,
     ⟨2064765,2475736,2639244,2639365,2639224,2475671,2639365,14683,2176⟩,
     ⟨2066094,2477374,2640942,2640995,2640932,2477387,2640995,14693,2180⟩,
     ⟨2067423,2478992,2642619,2642695,2642612,2478949,2642695,14704,2186⟩,
     ⟨2068752,2480588,2644338,2644350,2644334,2480489,2644350,14716,2187⟩,
     ⟨2070081,2482162,2646027,2646055,2646042,2482238,2646027,14725,2188⟩,
     ⟨2071410,2483714,2647758,2647790,2647757,2483569,2647790,14736,2188⟩,
     ⟨2072739,2485298,2649462,2649475,2649472,2485219,2649462,14745,2190⟩,
     ⟨2074068,2486882,2651163,2651170,2651173,2486858,2486882,14756,2192⟩,
     ⟨2075397,2488508,2652852,2652855,2652839,2488277,2652852,14768,2197⟩,
     ⟨2076726,2490046,2654532,2654640,2654547,2489993,2490046,14775,2197⟩,
     ⟨2078055,2491604,2656251,2656345,2656276,2491577,2656345,14785,2200⟩,
     ⟨2079384,2493158,2657952,2658075,2657998,2493139,2493158,14794,2201⟩,
     ⟨2080713,2494696,2659716,2659755,2659727,2494712,2659716,14801,2203⟩,
     ⟨2082042,2496302,2661426,2661455,2661421,2496241,2661455,14809,2205⟩,
     ⟨2083371,2497816,2663163,2663180,2663164,2497847,2663163,14816,2205⟩,
     ⟨2084700,2499458,2664846,2664860,2664823,2499431,2664860,14825,2206⟩,
     ⟨2086029,2501056,2666517,2666585,2666503,2501059,2666517,14836,2207⟩,
     ⟨2087358,2502616,2668233,2668295,2668232,2502632,2502616,14845,2209⟩,
     ⟨2088687,2504162,2669931,2670055,2669926,2504216,2670055,14855,2210⟩,
     ⟨2090016,2505764,2671659,2671720,2671648,2505767,2505764,14860,2211⟩,
     ⟨2091345,2507338,2673369,2673395,2673356,2507318,2673395,14875,2214⟩,
     ⟨2092674,2508896,2675088,2675115,2675092,2508913,2675088,14880,2214⟩,
     ⟨2094003,2510458,2676819,2676825,2676814,2510387,2676825,14888,2214⟩,
     ⟨2095332,2512084,2678493,2678525,2678487,2512081,2512084,14897,2216⟩,
     ⟨2096661,2513678,2680194,2680225,2680181,2513599,2680194,14905,2217⟩,
     ⟨2097990,2515294,2681892,2681895,2681889,2515249,2681895,14915,2217⟩,
     ⟨2099319,2516876,2683578,2683635,2683576,2516888,2683635,14922,2218⟩,
     ⟨2100648,2518448,2685294,2685335,2685277,2518472,2685335,14930,2218⟩,
     ⟨2101977,2520002,2687001,2687080,2686992,2520001,2687001,14939,2219⟩,
     ⟨2103306,2521604,2688702,2688755,2688721,2521607,2688721,14947,2221⟩,
     ⟨2104635,2523166,2690424,2690455,2690408,2523103,2690455,14960,2221⟩,
     ⟨2105964,2524748,2692131,2692145,2692123,2524786,2524748,14968,2222⟩,
     ⟨2107293,2526334,2693826,2693865,2693852,2526326,2693852,14977,2224⟩,
     ⟨2108622,2527906,2695533,2695565,2695539,2527789,2527906,14991,2226⟩,
     ⟨2109951,2529518,2697228,2697230,2697233,2529461,2697233,15003,2228⟩,
     ⟨2111280,2531084,2698929,2698970,2698913,2531078,2531084,15012,2228⟩,
     ⟨2112609,2532608,2700639,2700690,2700656,2532662,2700639,15023,2228⟩,
     ⟨2113938,2534236,2702343,2702365,2702336,2534191,2534236,15034,2228⟩,
     ⟨2115267,2535826,2704038,2704065,2704016,2535896,2704065,15043,2232⟩,
     ⟨2116596,2537432,2705739,2705735,2705731,2537447,2537432,15056,2232⟩,
     ⟨2117925,2539072,2707401,2707425,2707411,2539097,2707401,15065,2235⟩,
     ⟨2119254,2540644,2709117,2709140,2709126,2540549,2540644,15073,2235⟩,
     ⟨2120583,2542238,2710824,2710825,2710813,2542199,2710824,15082,2237⟩,
     ⟨2121912,2543866,2712498,2712540,2712493,2543783,2712540,15089,2237⟩,
     ⟨2123241,2545492,2714181,2714220,2714187,2545477,2714181,15098,2238⟩,
     ⟨2124570,2547086,2715864,2715930,2715881,2547116,2715930,15108,2240⟩,
     ⟨2125899,2548702,2717577,2717595,2717582,2548667,2717577,15117,2242⟩,
     ⟨2127228,2550298,2719281,2719285,2719276,2550251,2550298,15128,2244⟩,
     ⟨2128557,2551928,2720949,2720980,2720921,2551879,2720949,15140,2247⟩,
     ⟨2129886,2553512,2722641,2722685,2722643,2553496,2553512,15151,2248⟩,
     ⟨2131215,2555114,2724342,2724375,2724344,2555069,2724375,15159,2249⟩,
     ⟨2132544,2556658,2726058,2726115,2726052,2556653,2726115,15169,2251⟩,
     ⟨2133873,2558228,2727768,2727795,2727767,2558237,2727768,15182,2251⟩,
     ⟨2135202,2559838,2729466,2729470,2729461,2559821,2729470,15192,2251⟩,
     ⟨2136531,2561416,2731152,2731205,2731148,2561383,2731152,15203,2252⟩,
     ⟨2137860,2563066,2732847,2732850,2732828,2562989,2732847,15212,2254⟩,
     ⟨2139189,2564662,2734521,2734585,2734529,2564507,2734521,15222,2254⟩,
     ⟨2140518,2566282,2736222,2736250,2736209,2566223,2736250,15230,2257⟩,
     ⟨2141847,2567878,2737914,2737950,2737924,2567884,2737914,15238,2257⟩,
     ⟨2143176,2569414,2739651,2739685,2739646,2569303,2569414,15246,2257⟩,
     ⟨2144505,2571052,2741322,2741365,2741312,2571019,2741365,15257,2259⟩,
     ⟨2145834,2572648,2743023,2743050,2743027,2572658,2572648,15265,2260⟩,
     ⟨2147163,2574274,2744697,2744745,2744707,2574209,2744697,15275,2262⟩,
     ⟨2148492,2575898,2746392,2746430,2746387,2575837,2746430,15284,2263⟩,
     ⟨2149821,2577506,2748078,2748120,2748067,2577586,2748078,15292,2264⟩,
     ⟨2151150,2579116,2749773,2749815,2749761,2579126,2579116,15302,2265⟩,
     ⟨2152479,2580694,2751489,2751505,2751476,2580523,2751505,15314,2267⟩,
     ⟨2153808,2582318,2753148,2753225,2753114,2582261,2753225,15325,2271⟩,
     ⟨2155137,2583928,2754849,2754875,2754857,2583911,2754849,15336,2272⟩,
     ⟨2156466,2585522,2756529,2756585,2756509,2585561,2585522,15349,2276⟩,
     ⟨2157795,2587106,2758236,2758315,2758196,2587079,2758315,15356,2276⟩,
     ⟨2159124,2588722,2759952,2759960,2759953,2588696,2759960,15363,2276⟩,
     ⟨2160453,2590304,2761638,2761670,2761647,2590247,2761638,15376,2280⟩,
     ⟨2161782,2591872,2763342,2763380,2763362,2591809,2763380,15387,2282⟩,
     ⟨2163111,2593474,2765058,2765060,2765056,2593459,2765056,15394,2283⟩,
     ⟨2164440,2595062,2766753,2766780,2766743,2595076,2595062,15400,2283⟩,
     ⟨2165769,2596682,2768424,2768495,2768423,2596627,2768424,15412,2285⟩,
     ⟨2167098,2598332,2770122,2770135,2770117,2598277,2770135,15419,2286⟩,
     ⟨2168427,2599906,2771826,2771835,2771832,2599894,2771826,15429,2287⟩,
     ⟨2169756,2601514,2773518,2773535,2773526,2601401,1,15439,2287⟩,
     ⟨2171085,2603116,2775213,2775235,2775206,2603117,2775213,15446,2287⟩,
     ⟨2172414,2604748,2776902,2776915,2776879,2604767,2776915,15455,2289⟩,
     ⟨2173743,2606332,2778603,2778625,2778601,2606329,2778603,15463,2290⟩,
     ⟨2175072,2607868,2780331,2780330,2780323,2607847,2607868,15474,2291⟩,
     ⟨2176401,2609522,2782002,2782000,2781989,2609552,2781989,15484,2291⟩,
     ⟨2177730,2611078,2783706,2783760,2783697,2611037,2783760,15490,2292⟩,
     ⟨2179059,2612702,2785401,2785405,2785398,2612731,2785405,15503,2294⟩,
     ⟨2180388,2614324,2787072,2787105,2787071,2614271,2787105,15515,2296⟩,
     ⟨2181717,2615902,2788773,2788825,2788751,2615888,2788773,15525,2297⟩,
     ⟨2183046,2617534,2790426,2790540,2790424,2617516,2790424,15535,2297⟩,
     ⟨2184375,2619146,2792121,2792245,2792111,2619133,2792121,15541,2297⟩,
     ⟨2185704,2620708,2793846,2793960,2793826,2620706,2793960,15548,2299⟩,
     ⟨2187033,2622286,2795547,2795665,2795527,2622334,2795665,15555,2300⟩,
     ⟨2188362,2623888,2797269,2797335,2797256,2623819,2623888,15563,2301⟩,
     ⟨2189691,2625464,2798982,2799010,2798978,2625502,2798978,15574,2304⟩,
     ⟨2191020,2627062,2800686,2800700,2800679,2627042,2800700,15584,2305⟩,
     ⟨2192349,2628656,2802381,2802390,2802394,2628637,2802381,15594,2308⟩,
     ⟨2193678,2630218,2804094,2804100,2804095,2630221,2804100,15606,2310⟩,
     ⟨2195007,2631806,2805789,2805820,2805761,2631838,2805820,15614,2312⟩,
     ⟨2196336,2633446,2807481,2807490,2807476,2633389,2633446,15622,2313⟩,
     ⟨2197665,2635054,2809137,2809220,2809121,2635072,2809137,15633,2313⟩,
     ⟨2198994,2636618,2810838,2810950,2810836,2636579,2810950,15645,2313⟩,
     ⟨2200323,2638238,2812542,2812610,2812523,2638163,2812542,15655,2315⟩,
     ⟨2201652,2639846,2814243,2814270,2814224,2639813,2639846,15668,2315⟩,
     ⟨2202981,2641396,2815962,2815980,2815981,2641309,2815981,15676,2317⟩,
     ⟨2204310,2643022,2817651,2817670,2817647,2642981,2643022,15684,2317⟩,
     ⟨2205639,2644624,2819343,2819365,2819341,2644477,2819365,15697,2320⟩,
     ⟨2206968,2646236,2821023,2821055,2821007,2646281,2646236,15707,2321⟩,
     ⟨2208297,2647856,2822724,2822725,2822722,2647898,2822724,15713,2322⟩,
     ⟨2209626,2649434,2824401,2824465,2824437,2649482,2649434,15721,2323⟩,
     ⟨2210955,2651024,2826114,2826165,2826103,2651011,2826165,15733,2326⟩,
     ⟨2212284,2652626,2827827,2827840,2827811,2652617,2652626,15741,2327⟩,
     ⟨2213613,2654206,2829528,2829555,2829491,2654201,2829528,15751,2327⟩,
     ⟨2214942,2655854,2831196,2831200,2831192,2655829,2831200,15767,2327⟩,
     ⟨2216271,2657468,2832861,2832920,2832851,2657413,2832861,15778,2330⟩] (by decide +kernel)

theorem first_path : Path first second :=
  (Path.join (Path.join block1 block2) (Path.join block3 (Path.join block4 block5)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block6 : Path second ⟨2557170,3066038,3268644,3268670,3268636,3066052,3268670,18237,2672⟩ :=
  Batch.certify 1155
    [⟨2218755,2660402,2836053,2836135,2836043,2660339,2836135,15795,2333⟩,
     ⟨2219910,2661788,2837538,2837580,2837534,2661703,2837538,15805,2334⟩,
     ⟨2221065,2663186,2839014,2839030,2839011,2663177,2839014,15814,2334⟩,
     ⟨2222220,2664568,2840457,2840545,2840481,2664541,2664568,15824,2335⟩,
     ⟨2223375,2665948,2841954,2842005,2841951,2665883,2841954,15834,2338⟩,
     ⟨2224530,2667352,2843433,2843435,2843414,2667313,2667352,15846,2340⟩,
     ⟨2225685,2668774,2844882,2844885,2844877,2668721,2844882,15857,2343⟩,
     ⟨2226840,2670116,2846358,2846400,2846389,2670019,2846400,15867,2343⟩,
     ⟨2227995,2671498,2847819,2847895,2847838,2671504,2847895,15875,2344⟩,
     ⟨2229150,2672876,2849319,2849390,2849322,2672681,2672876,15881,2345⟩,
     ⟨2230305,2674232,2850798,2850885,2850813,2674177,2850885,15888,2346⟩,
     ⟨2231460,2675644,2852292,2852315,2852297,2675618,2852315,15894,2346⟩,
     ⟨2232615,2676964,2853789,2853830,2853781,2676949,2853789,15903,2347⟩,
     ⟨2233770,2678356,2855277,2855290,2855279,2678269,2678356,15909,2348⟩,
     ⟨2234925,2679734,2856753,2856775,2856742,2679721,2856775,15919,2349⟩,
     ⟨2236080,2681134,2858229,2858235,2858219,2681041,2681134,15927,2352⟩,
     ⟨2237235,2682514,2859696,2859720,2859689,2682493,2859696,15935,2355⟩,
     ⟨2238390,2683924,2861172,2861180,2861173,2683901,2861180,15940,2357⟩,
     ⟨2239545,2685266,2862666,2862705,2862643,2685254,2862705,15947,2357⟩,
     ⟨2240700,2686666,2864151,2864160,2864162,2686618,2686666,15951,2357⟩,
     ⟨2241855,2688094,2865603,2865615,2865604,2688059,2865615,15960,2359⟩,
     ⟨2243010,2689474,2867064,2867130,2867067,2689357,2867130,15967,2360⟩,
     ⟨2244165,2690824,2868561,2868620,2868579,2690743,2868561,15973,2361⟩,
     ⟨2245320,2692222,2870028,2870115,2870014,2692217,2870115,15981,2362⟩,
     ⟨2246475,2693546,2871531,2871615,2871533,2693548,2871615,15988,2362⟩,
     ⟨2247630,2694974,2873013,2873045,2873003,2694967,2694974,15995,2363⟩,
     ⟨2248785,2696354,2874492,2874525,2874487,2696287,2874492,16001,2363⟩,
     ⟨2249940,2697766,2875947,2875990,2875943,2697673,2697766,16013,2364⟩,
     ⟨2251095,2699128,2877402,2877535,2877371,2699114,2877535,16022,2366⟩,
     ⟨2252250,2700476,2878902,2879010,2878897,2700434,2879010,16030,2367⟩,
     ⟨2253405,2701894,2880378,2880430,2880402,2701919,2880378,16037,2370⟩,
     ⟨2254560,2703292,2881833,2881925,2881837,2703283,2703292,16048,2372⟩,
     ⟨2255715,2704684,2883294,2883405,2883293,2704636,2883405,16060,2376⟩,
     ⟨2256870,2706086,2884779,2884840,2884763,2705923,2706086,16073,2377⟩,
     ⟨2258025,2707486,2886237,2886300,2886233,2707507,2886237,16081,2378⟩,
     ⟨2259180,2708884,2887698,2887770,2887731,2708849,2887770,16091,2380⟩,
     ⟨2260335,2710298,2889177,2889215,2889173,2710301,2889177,16100,2380⟩,
     ⟨2261490,2711728,2890644,2890655,2890650,2711753,2890655,16107,2380⟩,
     ⟨2262645,2713132,2892108,2892130,2892106,2713117,2892130,16117,2381⟩,
     ⟨2263800,2714522,2893578,2893610,2893562,2714569,2893610,16125,2381⟩,
     ⟨2264955,2715896,2895057,2895085,2895074,2715823,2895085,16134,2382⟩,
     ⟨2266110,2717296,2896533,2896555,2896537,2717297,2717296,16140,2383⟩,
     ⟨2267265,2718682,2898009,2898065,2897986,2718661,2898065,16145,2384⟩,
     ⟨2268420,2720044,2899494,2899545,2899477,2720047,2899545,16153,2384⟩,
     ⟨2269575,2721428,2900979,2901005,2900968,2721422,2901005,16162,2387⟩,
     ⟨2270730,2722808,2902458,2902475,2902459,2722709,2902475,16173,2389⟩,
     ⟨2271885,2724196,2903916,2903955,2903922,2724139,2903955,16184,2393⟩,
     ⟨2273040,2725616,2905398,2905400,2905399,2725613,2905400,16188,2393⟩,
     ⟨2274195,2727038,2906844,2906850,2906841,2727098,2906844,16199,2393⟩,
     ⟨2275350,2728444,2908311,2908330,2908297,2728451,2728444,16208,2395⟩,
     ⟨2276505,2729882,2909763,2909765,2909753,2729914,2909763,16219,2396⟩,
     ⟨2277660,2731234,2911242,2911270,2911237,2731201,2911270,16229,2399⟩,
     ⟨2278815,2732612,2912724,2912730,2912721,2732543,2912724,16241,2399⟩,
     ⟨2279970,2733986,2914188,2914230,2914219,2733863,2914230,16250,2400⟩,
     ⟨2281125,2735324,2915697,2915705,2915703,2735359,2915697,16257,2400⟩,
     ⟨2282280,2736704,2917164,2917210,2917187,2736613,2917210,16266,2400⟩,
     ⟨2283435,2738108,2918652,2918665,2918629,2738131,2918665,16271,2401⟩,
     ⟨2284590,2739458,2920137,2920170,2920141,2739407,2739458,16279,2404⟩,
     ⟨2285745,2740798,2921607,2921685,2921604,2740837,2921607,16290,2407⟩,
     ⟨2286900,2742188,2923098,2923125,2923123,2742179,2742188,16298,2407⟩,
     ⟨2288055,2743588,2924553,2924655,2924544,2743532,2924655,16306,2409⟩,
     ⟨2289210,2744956,2926068,2926075,2926077,2744852,2926075,16315,2410⟩,
     ⟨2290365,2746288,2927559,2927595,2927582,2746238,2927595,16321,2410⟩,
     ⟨2291520,2747692,2929026,2929060,2929031,2747723,2929060,16329,2412⟩,
     ⟨2292675,2749088,2930496,2930545,2930487,2749109,2930545,16336,2412⟩,
     ⟨2293830,2750464,2931993,2931990,2932013,2750429,2750464,16343,2412⟩,
     ⟨2294985,2751844,2933451,2933490,2933448,2751881,2933451,16354,2414⟩,
     ⟨2296140,2753222,2934942,2934960,2934953,2753179,2934960,16363,2415⟩,
     ⟨2297295,2754602,2936412,2936440,2936423,2754587,2936412,16374,2417⟩,
     ⟨2298450,2755982,2937888,2937910,2937886,2756006,2937910,16384,2420⟩,
     ⟨2299605,2757382,2939343,2939385,2939349,2757403,2939385,16395,2421⟩,
     ⟨2300760,2758718,2940807,2940935,2940819,2758657,2758718,16405,2422⟩,
     ⟨2301915,2760064,2942304,2942445,2942303,2760043,2942445,16411,2423⟩,
     ⟨2303070,2761384,2943798,2943975,2943794,2761352,2943975,16418,2425⟩,
     ⟨2304225,2762786,2945283,2945400,2945278,2762771,2945283,16430,2425⟩,
     ⟨2305380,2764166,2946774,2946860,2946769,2764091,2946860,16439,2426⟩,
     ⟨2306535,2765558,2948244,2948335,2948218,2765554,2948335,16447,2428⟩,
     ⟨2307690,2766926,2949747,2949810,2949751,2766907,2766926,16450,2430⟩,
     ⟨2308845,2768384,2951202,2951245,2951186,2768348,2951245,16457,2430⟩,
     ⟨2310000,2769776,2952666,2952740,2952656,2769701,2952740,16464,2430⟩,
     ⟨2311155,2771152,2954163,2954190,2954161,2771087,2954163,16474,2431⟩,
     ⟨2312310,2772512,2955633,2955685,2955617,2772473,2772512,16485,2431⟩,
     ⟨2313465,2773832,2957118,2957220,2957108,2773859,2957118,16493,2432⟩,
     ⟨2314620,2775208,2958591,2958710,2958599,2775256,2775208,16499,2432⟩,
     ⟨2315775,2776622,2960082,2960145,2960041,2776664,2960082,16507,2432⟩,
     ⟨2316930,2778008,2961561,2961635,2961553,2777951,2778008,16512,2433⟩,
     ⟨2318085,2779384,2963034,2963115,2963051,2779381,2963034,16519,2435⟩,
     ⟨2319240,2780762,2964534,2964575,2964542,2780591,2964575,16529,2436⟩,
     ⟨2320395,2782106,2966016,2966070,2966026,2781977,2966016,16541,2437⟩,
     ⟨2321550,2783492,2967486,2967550,2967482,2783506,2967550,16548,2437⟩,
     ⟨2322705,2784856,2968977,2969005,2968994,2784793,2969005,16560,2439⟩,
     ⟨2323860,2786234,2970453,2970490,2970443,2786201,2786234,16571,2442⟩,
     ⟨2325015,2787626,2971926,2971950,2971927,2787686,2971926,16579,2442⟩,
     ⟨2326170,2789032,2973381,2973430,2973376,2789072,2789032,16590,2446⟩,
     ⟨2327325,2790428,2974857,2974910,2974867,2790436,2974857,16593,2446⟩,
     ⟨2328480,2791868,2976321,2976355,2976323,2791811,2791868,16601,2446⟩,
     ⟨2329635,2793242,2977797,2977825,2977814,2793241,2977825,16611,2447⟩,
     ⟨2330790,2794658,2979252,2979300,2979221,2794682,2979300,16621,2450⟩,
     ⟨2331945,2796026,2980743,2980775,2980754,2796002,2980743,16628,2451⟩,
     ⟨2333100,2797454,2982201,2982240,2982203,2797432,2797454,16635,2451⟩,
     ⟨2334255,2798798,2983689,2983740,2983687,2798807,2983689,16644,2451⟩,
     ⟨2335410,2800208,2985144,2985220,2985136,2800171,2985220,16654,2452⟩,
     ⟨2336565,2801602,2986629,2986680,2986613,2801579,2986629,16661,2453⟩,
     ⟨2337720,2803016,2988087,2988140,2988062,2803042,2803016,16670,2456⟩,
     ⟨2338875,2804416,2989563,2989615,2989546,2804428,2989615,16676,2457⟩,
     ⟨2340030,2805776,2991054,2991095,2991058,2805748,2991095,16683,2458⟩,
     ⟨2341185,2807198,2992518,2992530,2992521,2807101,2992518,16695,2460⟩,
     ⟨2342340,2808614,2993973,2994010,2993963,2808509,2808614,16705,2461⟩,
     ⟨2343495,2809978,2995449,2995480,2995461,2809939,2995449,16714,2463⟩,
     ⟨2344650,2811398,2996916,2996930,2996896,2811413,2996930,16726,2464⟩,
     ⟨2345805,2812766,2998383,2998435,2998387,2812711,2998435,16736,2465⟩,
     ⟨2346960,2814164,2999841,2999920,2999836,2814152,2814164,16745,2465⟩,
     ⟨2348115,2815532,3001326,3001410,3001334,2815483,3001326,16751,2465⟩,
     ⟨2349270,2816924,3002823,3002845,3002839,2816869,2816924,16757,2465⟩,
     ⟨2350425,2818288,3004311,3004350,3004309,2818211,3004311,16763,2466⟩,
     ⟨2351580,2819732,3005763,3005810,3005779,2819696,2819732,16768,2467⟩,
     ⟨2352735,2821106,3007239,3007295,3007228,2821093,3007295,16776,2468⟩,
     ⟨2353890,2822486,3008718,3008790,3008712,2822446,3008790,16784,2471⟩,
     ⟨2355045,2823874,3010188,3010265,3010189,2823887,3010188,16791,2471⟩,
     ⟨2356200,2825246,3011688,3011730,3011701,2825251,2825246,16797,2471⟩,
     ⟨2357355,2826632,3013152,3013230,3013136,2826637,3013152,16806,2474⟩,
     ⟨2358510,2828018,3014622,3014680,3014627,2827957,3014680,16819,2475⟩,
     ⟨2359665,2829352,3016131,3016195,3016132,2829266,3016195,16825,2475⟩,
     ⟨2360820,2830754,3017589,3017675,3017602,2830663,2830754,16831,2477⟩,
     ⟨2361975,2832106,3019089,3019155,3019107,2832038,3019155,16839,2477⟩,
     ⟨2363130,2833486,3020562,3020620,3020577,2833457,3020620,16850,2479⟩,
     ⟨2364285,2834872,3022059,3022075,3022054,2834854,3022075,16857,2480⟩,
     ⟨2365440,2836292,3023526,3023540,3023503,2836273,3023540,16864,2481⟩,
     ⟨2366595,2837654,3025002,3025015,3024987,2837648,3025015,16878,2484⟩,
     ⟨2367750,2839066,3026454,3026505,3026457,2838979,3026505,16884,2484⟩,
     ⟨2368905,2840428,3027933,3028005,3027913,2840486,3028005,16890,2485⟩,
     ⟨2370060,2841836,3029403,3029475,3029411,2841641,2841836,16901,2488⟩,
     ⟨2371215,2843198,3030891,3030950,3030909,2843137,3030891,16907,2488⟩,
     ⟨2372370,2844592,3032376,3032400,3032393,2844523,3032400,16914,2488⟩,
     ⟨2373525,2845994,3033849,3033865,3033842,2845931,3033865,16925,2490⟩,
     ⟨2374680,2847406,3035322,3035325,3035319,2847361,3035325,16931,2491⟩,
     ⟨2375835,2848778,3036792,3036835,3036761,2848802,3036835,16936,2491⟩,
     ⟨2376990,2850166,3038286,3038300,3038266,2850089,3038300,16943,2491⟩,
     ⟨2378145,2851558,3039759,3039785,3039736,2851453,3039785,16948,2492⟩,
     ⟨2379300,2852966,3041223,3041230,3041227,2852993,2852966,16959,2492⟩,
     ⟨2380455,2854352,3042687,3042725,3042697,2854346,3042687,16968,2493⟩,
     ⟨2381610,2855744,3044157,3044200,3044153,2855677,2855744,16976,2495⟩,
     ⟨2382765,2857144,3045627,3045665,3045637,2857063,3045627,16984,2496⟩,
     ⟨2383920,2858512,3047121,3047140,3047114,2858504,2858512,16993,2497⟩,
     ⟨2385075,2859898,3048588,3048635,3048584,2859923,3048635,16999,2499⟩,
     ⟨2386230,2861288,3050052,3050140,3050047,2861221,3050140,17006,2500⟩,
     ⟨2387385,2862638,3051531,3051630,3051524,2862607,3051630,17017,2500⟩,
     ⟨2388540,2863996,3053028,3053095,3053022,2863993,3053095,17029,2503⟩,
     ⟨2389695,2865386,3054513,3054570,3054499,2865368,3054513,17034,2504⟩,
     ⟨2390850,2866718,3056016,3056045,3056011,2866688,3056045,17046,2504⟩,
     ⟨2392005,2868088,3057489,3057530,3057481,2868041,3057489,17058,2504⟩,
     ⟨2393160,2869436,3058983,3059015,3058986,2869427,2869436,17065,2505⟩,
     ⟨2394315,2870794,3060459,3060495,3060456,2870846,3060495,17077,2505⟩,
     ⟨2395470,2872162,3061929,3062005,3061933,2872111,2872162,17088,2505⟩,
     ⟨2396625,2873504,3063408,3063520,3063403,2873497,3063408,17098,2507⟩,
     ⟨2397780,2874926,3064878,3064965,3064887,2874883,2874926,17105,2508⟩,
     ⟨2398935,2876296,3066402,3066400,3066399,2876269,3066402,17110,2509⟩,
     ⟨2400090,2877664,3067884,3067895,3067890,2877688,3067895,17115,2509⟩,
     ⟨2401245,2879048,3069357,3069385,3069374,2878997,3069385,17121,2510⟩,
     ⟨2402400,2880404,3070848,3070890,3070879,2880229,3070890,17128,2511⟩,
     ⟨2403555,2881768,3072336,3072375,3072342,2881714,3072375,17135,2512⟩,
     ⟨2404710,2883212,3073803,3073810,3073798,2883232,2883212,17139,2513⟩,
     ⟨2405865,2884664,3075252,3075255,3075247,2884673,3075252,17148,2514⟩,
     ⟨2407020,2886014,3076728,3076770,3076759,2885861,3076770,17155,2514⟩,
     ⟨2408175,2887408,3078189,3078265,3078208,2887412,3078265,17160,2515⟩,
     ⟨2409330,2888794,3079701,3079730,3079699,2888633,2888794,17166,2515⟩,
     ⟨2410485,2890144,3081186,3081225,3081169,2890096,3081225,17175,2516⟩,
     ⟨2411640,2891528,3082656,3082710,3082639,2891471,3082710,17184,2516⟩,
     ⟨2412795,2892902,3084138,3084150,3084151,2892791,3084138,17197,2521⟩,
     ⟨2413950,2894258,3085617,3085650,3085621,2894243,2894258,17207,2522⟩,
     ⟨2415105,2895632,3087099,3087130,3087098,2895497,3087130,17218,2523⟩,
     ⟨2416260,2896994,3088593,3088600,3088582,2896927,2896994,17228,2523⟩,
     ⟨2417415,2898362,3090063,3090090,3090052,2898313,3090063,17238,2524⟩,
     ⟨2418570,2899712,3091551,3091580,3091557,2899633,2899712,17248,2526⟩,
     ⟨2419725,2901118,3092997,3093075,3092992,2901107,3093075,17256,2528⟩,
     ⟨2420880,2902528,3094461,3094550,3094469,2902526,2902528,17263,2531⟩,
     ⟨2422035,2903938,3095934,3096025,3095932,2903857,3096025,17269,2531⟩,
     ⟨2423190,2905316,3097401,3097515,3097388,2905309,2905316,17278,2531⟩,
     ⟨2424345,2906732,3098868,3098970,3098858,2906761,3098868,17285,2532⟩,
     ⟨2425500,2908112,3100344,3100455,3100307,2908103,3100455,17296,2534⟩,
     ⟨2426655,2909504,3101799,3101945,3101798,2909467,3101945,17304,2534⟩,
     ⟨2427810,2910902,3103278,3103410,3103268,2910853,3103278,17311,2534⟩,
     ⟨2428965,2912332,3104769,3104820,3104773,2912239,3104769,17317,2534⟩,
     ⟨2430120,2913632,3106284,3106325,3106292,2913581,3106325,17325,2534⟩,
     ⟨2431275,2915054,3107748,3107790,3107734,2915077,3107748,17332,2535⟩,
     ⟨2432430,2916398,3109221,3109325,3109253,2916331,2916398,17337,2535⟩,
     ⟨2433585,2917802,3110721,3110750,3110716,2917816,3110750,17345,2536⟩,
     ⟨2434740,2919136,3112218,3112260,3112249,2918971,3112260,17351,2536⟩,
     ⟨2435895,2920558,3113691,3113700,3113663,2920577,3113691,17360,2538⟩,
     ⟨2437050,2921978,3115137,3115180,3115133,2921941,2921978,17369,2539⟩,
     ⟨2438205,2923288,3116646,3116695,3116638,2923217,3116695,17378,2541⟩,
     ⟨2439360,2924612,3118158,3118170,3118171,2924581,2924612,17387,2542⟩,
     ⟨2440515,2926018,3119622,3119645,3119606,2925989,3119622,17396,2544⟩,
     ⟨2441670,2927444,3121071,3121120,3121076,2927408,2927444,17404,2545⟩,
     ⟨2442825,2928812,3122553,3122605,3122539,2928761,3122553,17413,2547⟩,
     ⟨2443980,2930168,3124053,3124075,3124051,2930147,2930168,17422,2549⟩,
     ⟨2445135,2931554,3125529,3125530,3125528,2931533,3125530,17433,2550⟩,
     ⟨2446290,2932982,3126993,3126995,3126991,2932897,2932982,17440,2550⟩,
     ⟨2447445,2934334,3128469,3128510,3128461,2934173,3128469,17448,2551⟩,
     ⟨2448600,2935684,3129948,3130005,3129973,2935603,2935684,17455,2552⟩,
     ⟨2449755,2937056,3131424,3131515,3131443,2936989,3131424,17461,2552⟩,
     ⟨2450910,2938448,3132909,3132985,3132906,2938199,2938448,17471,2554⟩,
     ⟨2452065,2939848,3134361,3134465,3134348,2939827,3134361,17482,2556⟩,
     ⟨2453220,2941264,3135846,3135890,3135839,2941213,3135890,17487,2556⟩,
     ⟨2454375,2942666,3137322,3137335,3137302,2942654,3137322,17499,2558⟩,
     ⟨2455530,2944114,3138768,3138775,3138751,2944117,3138775,17509,2559⟩,
     ⟨2456685,2945504,3140223,3140280,3140228,2945459,3140223,17517,2561⟩,
     ⟨2457840,2946868,3141714,3141755,3141726,2946779,3141755,17524,2561⟩,
     ⟨2458995,2948282,3143193,3143215,3143168,2948264,3143215,17530,2562⟩,
     ⟨2460150,2949638,3144681,3144710,3144687,2949551,2949638,17536,2563⟩,
     ⟨2461305,2951002,3146166,3146205,3146129,2951014,3146205,17544,2563⟩,
     ⟨2462460,2952406,3147642,3147640,3147648,2952422,3147640,17552,2563⟩,
     ⟨2463615,2953828,3149103,3149125,3149083,2953808,3149125,17559,2565⟩,
     ⟨2464770,2955266,3150549,3150585,3150539,2955161,2955266,17567,2568⟩,
     ⟨2465925,2956616,3152052,3152055,3152023,2956591,3152052,17577,2570⟩,
     ⟨2467080,2957956,3153534,3153570,3153528,2957933,3153570,17585,2571⟩,
     ⟨2468235,2959358,3155022,3155020,3155019,2959319,3155022,17591,2572⟩,
     ⟨2469390,2960702,3156504,3156530,3156496,2960738,3156530,17599,2573⟩,
     ⟨2470545,2962082,3157986,3158015,3157987,2962069,3157986,17606,2575⟩,
     ⟨2471700,2963518,3159438,3159460,3159436,2963521,3159460,17616,2579⟩,
     ⟨2472855,2964938,3160902,3160915,3160906,2964841,3160915,17625,2583⟩,
     ⟨2474010,2966336,3162366,3162390,3162383,2966293,3162390,17631,2583⟩,
     ⟨2475165,2967722,3163854,3163860,3163853,2967767,3163854,17637,2585⟩,
     ⟨2476320,2969074,3165333,3165355,3165337,2969087,2969074,17648,2588⟩,
     ⟨2477475,2970446,3166812,3166860,3166807,2970451,3166812,17655,2588⟩,
     ⟨2478630,2971774,3168294,3168395,3168312,2971771,2971774,17662,2589⟩,
     ⟨2479785,2973098,3169809,3169865,3169789,2973157,3169809,17674,2591⟩,
     ⟨2480940,2974528,3171291,3171290,3171287,2974477,2974528,17682,2592⟩,
     ⟨2482095,2975936,3172749,3172760,3172757,2975863,3172749,17691,2593⟩,
     ⟨2483250,2977304,3174243,3174240,3174241,2977249,2977304,17698,2593⟩,
     ⟨2484405,2978648,3175722,3175740,3175732,2978569,3175722,17708,2595⟩,
     ⟨2485560,2980064,3177189,3177190,3177181,2980043,2980064,17719,2595⟩,
     ⟨2486715,2981428,3178653,3178710,3178658,2981407,3178653,17728,2595⟩,
     ⟨2487870,2982802,3180138,3180180,3180149,2982782,3180180,17735,2595⟩,
     ⟨2489025,2984144,3181641,3181655,3181647,2984146,3181641,17745,2595⟩,
     ⟨2490180,2985532,3183114,3183150,3183117,2985499,3183150,17750,2595⟩,
     ⟨2491335,2986982,3184557,3184595,3184559,2986951,3184557,17760,2597⟩,
     ⟨2492490,2988374,3186018,3186075,3186043,2988359,2988374,17769,2598⟩,
     ⟨2493645,2989744,3187521,3187535,3187527,2989778,3187521,17775,2601⟩,
     ⟨2494800,2991164,3188991,3188995,3188983,2991109,2991164,17784,2602⟩,
     ⟨2495955,2992562,3190452,3190485,3190432,2992594,3190485,17790,2602⟩,
     ⟨2497110,2993938,3191931,3191960,3191937,2993881,2993938,17800,2603⟩,
     ⟨2498265,2995382,3193377,3193390,3193393,2995289,3193377,17811,2605⟩,
     ⟨2499420,2996782,3194841,3194870,3194856,2996719,2996782,17820,2606⟩,
     ⟨2500575,2998162,3196317,3196360,3196333,2998028,3196317,17829,2607⟩,
     ⟨2501730,2999506,3197814,3197860,3197817,2999447,3197860,17835,2608⟩,
     ⟨2502885,3000898,3199296,3199325,3199259,3000877,3199296,17844,2608⟩,
     ⟨2504040,3002296,3200772,3200780,3200764,3002263,3200780,17851,2609⟩,
     ⟨2505195,3003746,3202212,3202225,3202192,3003748,3202212,17862,2611⟩,
     ⟨2506350,3005132,3203679,3203745,3203662,3005101,3005132,17866,2612⟩,
     ⟨2507505,3006452,3205173,3205255,3205153,3006443,3205173,17876,2616⟩,
     ⟨2508660,3007828,3206649,3206775,3206609,3007829,3007828,17879,2616⟩,
     ⟨2509815,3009194,3208152,3208225,3208114,3009149,3208225,17890,2619⟩,
     ⟨2510970,3010592,3209631,3209665,3209633,3010568,3010592,17899,2620⟩,
     ⟨2512125,3011944,3211122,3211155,3211117,3011767,3211122,17910,2622⟩,
     ⟨2513280,3013328,3212601,3212620,3212587,3013351,3013328,17917,2622⟩,
     ⟨2514435,3014698,3214068,3214115,3214064,3014671,3214115,17928,2625⟩,
     ⟨2515590,3016078,3215544,3215595,3215548,3016156,3215595,17933,2626⟩,
     ⟨2516745,3017452,3217029,3217085,3217039,3017432,3217029,17940,2628⟩,
     ⟨2517900,3018812,3218538,3218575,3218509,3018719,3218575,17947,2629⟩,
     ⟨2519055,3020222,3219999,3220025,3219958,3020281,3220025,17956,2630⟩,
     ⟨2520210,3021628,3221454,3221515,3221449,3021656,3221515,17961,2631⟩,
     ⟨2521365,3022996,3222936,3223015,3222926,3022921,3223015,17970,2632⟩,
     ⟨2522520,3024382,3224424,3224460,3224417,3024373,3224460,17978,2634⟩,
     ⟨2523675,3025768,3225909,3225940,3225908,3025627,3225940,17985,2636⟩,
     ⟨2524830,3027182,3227373,3227405,3227371,3027079,3027182,17993,2637⟩,
     ⟨2525985,3028484,3228873,3228900,3228869,3028498,3228873,18007,2641⟩,
     ⟨2527140,3029854,3230328,3230415,3230353,3029851,3029854,18015,2641⟩,
     ⟨2528295,3031214,3231846,3231875,3231809,3031193,3231846,18024,2642⟩,
     ⟨2529450,3032594,3233322,3233330,3233328,3032579,3233330,18034,2643⟩,
     ⟨2530605,3034006,3234783,3234815,3234784,3033943,3234815,18041,2645⟩,
     ⟨2531760,3035422,3236253,3236275,3236261,3035428,3035422,18046,2645⟩,
     ⟨2532915,3036778,3237714,3237795,3237731,3036814,3237714,18054,2647⟩,
     ⟨2534070,3038176,3239214,3239240,3239222,3038101,3239240,18062,2648⟩,
     ⟨2535225,3039562,3240669,3240715,3240706,3039509,3240715,18074,2650⟩,
     ⟨2536380,3040958,3242148,3242215,3242134,3040939,3242215,18078,2651⟩,
     ⟨2537535,3042328,3243627,3243695,3243639,3042314,3243695,18087,2654⟩,
     ⟨2538690,3043708,3245097,3245210,3245053,3043667,3043708,18094,2654⟩,
     ⟨2539845,3045124,3246573,3246625,3246551,3045097,3246573,18105,2654⟩,
     ⟨2541000,3046514,3248046,3248120,3248021,3046483,3248120,18111,2656⟩,
     ⟨2542155,3047896,3249531,3249560,3249526,3047902,3249560,18121,2657⟩,
     ⟨2543310,3049232,3251037,3251075,3251031,3049178,3049232,18127,2657⟩,
     ⟨2544465,3050594,3252513,3252545,3252522,3050597,3252545,18139,2658⟩,
     ⟨2545620,3051974,3253983,3254035,3253978,3051961,3051974,18149,2659⟩,
     ⟨2546775,3053362,3255459,3255515,3255469,3053347,3255459,18154,2659⟩,
     ⟨2547930,3054808,3256923,3256935,3256904,3054799,3054808,18164,2663⟩,
     ⟨2549085,3056252,3258369,3258380,3258367,3056141,3258369,18176,2664⟩,
     ⟨2550240,3057658,3259827,3259850,3259823,3057692,3057658,18184,2665⟩,
     ⟨2551395,3059026,3261303,3261360,3261293,3059012,3261303,18191,2666⟩,
     ⟨2552550,3060392,3262803,3262825,3262819,3060299,3060392,18198,2667⟩,
     ⟨2553705,3061766,3264282,3264305,3264254,3061784,3264282,18207,2668⟩,
     ⟨2554860,3063196,3265749,3265755,3265738,3063071,3063196,18214,2668⟩,
     ⟨2556015,3064612,3267198,3267215,3267187,3064633,3267198,18225,2668⟩] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block7 : Path ⟨2557170,3066038,3268644,3268670,3268636,3066052,3268670,18237,2672⟩ ⟨2896740,3472786,3702834,3702895,3702839,3472711,3702895,20675,3008⟩ :=
  Batch.certify 1155
    [⟨2558325,3067412,3270111,3270190,3270113,3067339,3270111,18244,2673⟩,
     ⟨2559480,3068792,3271563,3271715,3271569,3068791,3068792,18252,2674⟩,
     ⟨2560635,3070174,3273069,3273155,3273067,3070177,3273069,18257,2674⟩,
     ⟨2561790,3071608,3274542,3274580,3274544,3071596,3274580,18264,2675⟩,
     ⟨2562945,3073016,3276021,3276025,3275993,3073037,3276021,18274,2676⟩,
     ⟨2564100,3074416,3277461,3277535,3277456,3074434,3074416,18282,2676⟩,
     ⟨2565255,3075812,3278919,3279030,3278891,3075809,3278919,18291,2678⟩,
     ⟨2566410,3077218,3280386,3280490,3280396,3077261,3280490,18297,2680⟩,
     ⟨2567565,3078568,3281874,3281985,3281873,3078526,3281985,18310,2682⟩,
     ⟨2568720,3079954,3283341,3283480,3283336,3079934,3079954,18317,2683⟩,
     ⟨2569875,3081298,3284817,3284990,3284827,3081287,3284817,18327,2683⟩,
     ⟨2571030,3082658,3286287,3286515,3286276,3082684,3082658,18335,2686⟩,
     ⟨2572185,3084016,3287757,3288020,3287767,3083993,3287757,18346,2688⟩,
     ⟨2573340,3085328,3289248,3289560,3289258,3085357,3289560,18352,2688⟩,
     ⟨2574495,3086714,3290754,3291025,3290742,3086732,3290754,18356,2688⟩,
     ⟨2575650,3088066,3292254,3292500,3292247,3088063,3292500,18365,2688⟩,
     ⟨2576805,3089452,3293742,3293945,3293738,3089449,3293742,18374,2690⟩,
     ⟨2577960,3090784,3295233,3295480,3295229,3090758,3090784,18380,2691⟩,
     ⟨2579115,3092134,3296733,3296945,3296741,3092111,3296733,18389,2691⟩,
     ⟨2580270,3093514,3298233,3298400,3298246,3093343,3093514,18397,2694⟩,
     ⟨2581425,3094948,3299679,3299855,3299674,3094927,3299855,18407,2695⟩,
     ⟨2582580,3096386,3301143,3301285,3301109,3096368,3096386,18418,2699⟩,
     ⟨2583735,3097772,3302613,3302750,3302621,3097699,3302613,18429,2701⟩,
     ⟨2584890,3099134,3304104,3304210,3304098,3099206,3304210,18438,2702⟩,
     ⟨2586045,3100528,3305613,3305635,3305603,3100471,3305613,18446,2707⟩,
     ⟨2587200,3101942,3307068,3307100,3307052,3101857,3307100,18460,2707⟩,
     ⟨2588355,3103354,3308532,3308530,3308529,3103243,3308532,18472,2708⟩,
     ⟨2589510,3104726,3309996,3310020,3310013,3104728,3310020,18481,2709⟩,
     ⟨2590665,3106108,3311466,3311520,3311476,3106081,3311466,18489,2709⟩,
     ⟨2591820,3107498,3312963,3312965,3312953,3107467,3107498,18496,2709⟩,
     ⟨2592975,3108836,3314448,3314495,3314444,3108809,3314495,18503,2713⟩,
     ⟨2594130,3110194,3315924,3315975,3315928,3110239,3315924,18511,2714⟩,
     ⟨2595285,3111616,3317397,3317435,3317384,3111581,3317435,18520,2717⟩,
     ⟨2596440,3113002,3318894,3318900,3318889,3112901,3113002,18525,2717⟩,
     ⟨2597595,3114388,3320322,3320430,3320303,3114386,3320322,18537,2717⟩,
     ⟨2598750,3115774,3321792,3321900,3321794,3115739,3321900,18547,2719⟩,
     ⟨2599905,3117146,3323307,3323335,3323306,3117103,3323335,18555,2719⟩,
     ⟨2601060,3118462,3324807,3324840,3324811,3118357,3118462,18567,2720⟩,
     ⟨2602215,3119864,3326268,3326310,3326281,3119743,3326268,18577,2722⟩,
     ⟨2603370,3121282,3327732,3327755,3327744,3121283,3327755,18585,2723⟩,
     ⟨2604525,3122636,3329229,3329230,3329228,3122603,3329230,18597,2723⟩,
     ⟨2605680,3124078,3330678,3330715,3330649,3123989,3330715,18602,2723⟩,
     ⟨2606835,3125438,3332169,3332185,3332168,3125419,3332185,18608,2724⟩,
     ⟨2607990,3126854,3333627,3333645,3333617,3126827,3126854,18620,2726⟩,
     ⟨2609145,3128276,3335082,3335115,3335087,3128257,3335115,18626,2726⟩,
     ⟨2610300,3129586,3336594,3336635,3336606,3129467,3336635,18632,2727⟩,
     ⟨2611455,3130936,3338082,3338115,3338062,3130952,3338115,18644,2730⟩,
     ⟨2612610,3132356,3339549,3339590,3339539,3132239,3132356,18649,2730⟩,
     ⟨2613765,3133694,3341049,3341065,3341044,3133702,3341065,18659,2731⟩,
     ⟨2614920,3135082,3342522,3342530,3342528,3135088,3342530,18668,2733⟩,
     ⟨2616075,3136502,3343983,3343995,3343984,3136397,3343995,18679,2736⟩,
     ⟨2617230,3137924,3345444,3345450,3345433,3137926,3345450,18685,2736⟩,
     ⟨2618385,3139322,3346923,3346935,3346924,3139147,3346935,18692,2737⟩,
     ⟨2619540,3140756,3348372,3348390,3348373,3140764,3348390,18697,2738⟩,
     ⟨2620695,3142156,3349839,3349875,3349836,3142117,3349875,18703,2739⟩,
     ⟨2621850,3143522,3351324,3351370,3351327,3143459,3351370,18711,2739⟩,
     ⟨2623005,3144934,3352779,3352820,3352783,3144823,3352779,18724,2740⟩,
     ⟨2624160,3146368,3354249,3354260,3354239,3146396,3146368,18728,2740⟩,
     ⟨2625315,3147742,3355731,3355760,3355709,3147727,3355731,18736,2741⟩,
     ⟨2626470,3149126,3357204,3357215,3357221,3149102,3357215,18745,2742⟩,
     ⟨2627625,3150488,3358683,3358725,3358684,3150466,3358725,18755,2744⟩,
     ⟨2628780,3151928,3360141,3360155,3360133,3151951,3151928,18764,2744⟩,
     ⟨2629935,3153266,3361644,3361650,3361652,3153238,3361644,18773,2746⟩,
     ⟨2631090,3154672,3363102,3363110,3363108,3154657,3363110,18783,2749⟩,
     ⟨2632245,3156068,3364566,3364605,3364557,3156043,3364605,18790,2751⟩,
     ⟨2633400,3157478,3366033,3366055,3366041,3157363,3157478,18801,2753⟩,
     ⟨2634555,3158906,3367491,3367505,3367497,3158881,3367491,18809,2753⟩,
     ⟨2635710,3160252,3368979,3369000,3368974,3160256,3368979,18819,2755⟩,
     ⟨2636865,3161636,3370446,3370495,3370437,3161609,3370495,18829,2757⟩,
     ⟨2638020,3163096,3371904,3371910,3371893,3163094,3371910,18835,2758⟩,
     ⟨2639175,3164456,3373389,3373390,3373391,3164447,3373389,18845,2759⟩,
     ⟨2640330,3165832,3374853,3374895,3374847,3165844,3165832,18855,2761⟩,
     ⟨2641485,3167158,3376356,3376410,3376366,3167131,3376356,18860,2761⟩,
     ⟨2642640,3168544,3377844,3377870,3377836,3168484,3377870,18871,2763⟩,
     ⟨2643795,3169954,3379302,3379315,3379306,3169837,3379315,18883,2764⟩,
     ⟨2644950,3171328,3380781,3380800,3380776,3171377,3171328,18890,2766⟩,
     ⟨2646105,3172726,3382257,3382280,3382267,3172697,3382257,18895,2766⟩,
     ⟨2647260,3174112,3383733,3383770,3383723,3174116,3174112,18901,2768⟩,
     ⟨2648415,3175484,3385191,3385315,3385186,3175469,3385315,18906,2768⟩,
     ⟨2649570,3176884,3386658,3386780,3386656,3176888,3386780,18914,2768⟩,
     ⟨2650725,3178268,3388146,3388245,3388133,3178153,3388245,18924,2768⟩,
     ⟨2651880,3179644,3389649,3389690,3389638,3179627,3179644,18930,2769⟩,
     ⟨2653035,3180994,3391107,3391220,3391101,3181013,3391107,18941,2771⟩,
     ⟨2654190,3182338,3392577,3392735,3392592,3182267,3182338,18954,2772⟩,
     ⟨2655345,3183704,3394077,3394205,3394083,3183697,3394205,18958,2773⟩,
     ⟨2656500,3185102,3395604,3395615,3395616,3185039,3395615,18961,2774⟩,
     ⟨2657655,3186532,3397062,3397075,3397058,3186458,3397075,18970,2775⟩,
     ⟨2658810,3187886,3398523,3398615,3398549,3187789,3187886,18976,2775⟩,
     ⟨2659965,3189226,3400029,3400095,3400047,3189164,3400095,18984,2777⟩,
     ⟨2661120,3190552,3401544,3401585,3401552,3190561,3401585,18991,2779⟩,
     ⟨2662275,3191954,3403026,3403050,3403022,3191947,3403026,18997,2780⟩,
     ⟨2663430,3193318,3404508,3404530,3404506,3193322,3404530,19007,2783⟩,
     ⟨2664585,3194746,3405963,3405965,3405962,3194741,3405963,19020,2787⟩,
     ⟨2665740,3196138,3407418,3407485,3407404,3196127,3407485,19026,2787⟩,
     ⟨2666895,3197494,3408903,3408965,3408902,3197513,3408903,19036,2788⟩,
     ⟨2668050,3198914,3410358,3410445,3410344,3198877,3410445,19045,2790⟩,
     ⟨2669205,3200252,3411852,3411955,3411856,3200131,3411955,19052,2790⟩,
     ⟨2670360,3201608,3413313,3413440,3413333,3201616,3201608,19065,2791⟩,
     ⟨2671515,3202988,3414834,3414860,3414831,3203002,3414834,19073,2791⟩,
     ⟨2672670,3204388,3416298,3416340,3416329,3204311,3416340,19079,2791⟩,
     ⟨2673825,3205768,3417789,3417815,3417778,3205796,3417815,19086,2792⟩,
     ⟨2674980,3207214,3419241,3419260,3419227,3207193,3207214,19094,2792⟩,
     ⟨2676135,3208544,3420726,3420805,3420732,3208568,3420805,19097,2792⟩,
     ⟨2677290,3209914,3422217,3422285,3422223,3209888,3209914,19105,2792⟩,
     ⟨2678445,3211288,3423717,3423720,3423721,3211241,3423717,19116,2795⟩,
     ⟨2679600,3212702,3425157,3425215,3425149,3212792,3212702,19123,2795⟩,
     ⟨2680755,3214076,3426642,3426715,3426626,3214024,3426715,19131,2795⟩,
     ⟨2681910,3215504,3428088,3428205,3428082,3215498,3428205,19137,2795⟩,
     ⟨2683065,3216916,3429537,3429655,3429531,3216928,3429655,19150,2796⟩,
     ⟨2684220,3218332,3431004,3431105,3431022,3218281,3218332,19159,2796⟩,
     ⟨2685375,3219694,3432498,3432595,3432492,3219689,3432595,19166,2798⟩,
     ⟨2686530,3221056,3433986,3434070,3433983,3221086,3434070,19174,2799⟩,
     ⟨2687685,3222428,3435477,3435555,3435474,3222406,3435477,19181,2801⟩,
     ⟨2688840,3223762,3436992,3437020,3436986,3223693,3437020,19191,2802⟩,
     ⟨2689995,3225184,3438453,3438475,3438442,3225167,3438475,19199,2805⟩,
     ⟨2691150,3226592,3439914,3439940,3439912,3226619,3439940,19207,2807⟩,
     ⟨2692305,3227932,3441423,3441435,3441403,3227939,3441435,19214,2809⟩,
     ⟨2693460,3229388,3442866,3442880,3442859,3229358,3442880,19222,2810⟩,
     ⟨2694615,3230746,3444339,3444390,3444329,3230744,3444339,19231,2811⟩,
     ⟨2695770,3232048,3445854,3445895,3445862,3232031,3445895,19239,2814⟩,
     ⟨2696925,3233444,3447342,3447355,3447346,3233351,3447355,19247,2815⟩,
     ⟨2698080,3234838,3448806,3448830,3448823,3234803,3448830,19253,2816⟩,
     ⟨2699235,3236264,3450267,3450275,3450272,3236266,3450275,19264,2817⟩,
     ⟨2700390,3237692,3451722,3451720,3451728,3237718,3451720,19274,2817⟩,
     ⟨2701545,3239116,3453168,3453200,3453163,3239093,3453168,19284,2817⟩,
     ⟨2702700,3240476,3454662,3454670,3454668,3240479,3454670,19292,2818⟩,
     ⟨2703855,3241832,3456162,3456160,3456159,3241799,3456162,19300,2821⟩,
     ⟨2705010,3243172,3457644,3457665,3457643,3243229,3457665,19307,2822⟩,
     ⟨2706165,3244492,3459147,3459185,3459148,3244483,3459185,19316,2823⟩,
     ⟨2707320,3245842,3460626,3460700,3460639,3245836,3460700,19324,2824⟩,
     ⟨2708475,3247234,3462132,3462135,3462109,3247211,3462132,19331,2825⟩,
     ⟨2709630,3248576,3463614,3463650,3463607,3248597,3463650,19339,2827⟩,
     ⟨2710785,3249944,3465096,3465155,3465091,3249917,3465096,19345,2828⟩,
     ⟨2711940,3251312,3466584,3466625,3466596,3251237,3466625,19353,2830⟩,
     ⟨2713095,3252712,3468066,3468090,3468052,3252667,3468066,19361,2831⟩,
     ⟨2714250,3254122,3469542,3469550,3469543,3254108,3469550,19364,2831⟩,
     ⟨2715405,3255484,3471033,3471035,3471041,3255439,3471033,19371,2831⟩,
     ⟨2716560,3256892,3472506,3472510,3472497,3256847,3472510,19377,2832⟩,
     ⟨2717715,3258274,3473976,3474015,3473953,3258244,3474015,19382,2834⟩,
     ⟨2718870,3259672,3475434,3475500,3475451,3259663,3475500,19387,2835⟩,
     ⟨2720025,3261028,3476931,3476980,3476921,3261038,3476931,19397,2836⟩,
     ⟨2721180,3262412,3478422,3478460,3478419,3262369,3478460,19402,2836⟩,
     ⟨2722335,3263828,3479892,3479890,3479889,3263777,3479892,19413,2836⟩,
     ⟨2723490,3265222,3481344,3481385,3481324,3265207,3481385,19424,2838⟩,
     ⟨2724645,3266624,3482817,3482845,3482822,3266593,3482845,19431,2838⟩,
     ⟨2725800,3267988,3484308,3484335,3484306,3267847,3484308,19440,2840⟩,
     ⟨2726955,3269324,3485799,3485830,3485811,3269233,3485799,19448,2841⟩,
     ⟨2728110,3270748,3487263,3487300,3487253,3270641,3270748,19455,2844⟩,
     ⟨2729265,3272146,3488724,3488775,3488723,3272137,3488775,19462,2847⟩,
     ⟨2730420,3273524,3490218,3490265,3490221,3273512,3273524,19464,2848⟩,
     ⟨2731575,3274934,3491685,3491680,3491691,3274942,3491685,19478,2851⟩,
     ⟨2732730,3276352,3493143,3493150,3493147,3276317,3276352,19489,2852⟩,
     ⟨2733885,3277754,3494601,3494645,3494596,3277747,3494645,19496,2853⟩,
     ⟨2735040,3279086,3496104,3496155,3496087,3279067,3496155,19502,2853⟩,
     ⟨2736195,3280444,3497601,3497610,3497564,3280409,3497610,19516,2855⟩,
     ⟨2737350,3281774,3499098,3499110,3499111,3281773,3281774,19522,2855⟩,
     ⟨2738505,3283192,3500559,3500570,3500567,3283148,3500559,19533,2857⟩,
     ⟨2739660,3284558,3502038,3502070,3502037,3284534,3502070,19540,2857⟩,
     ⟨2740815,3285952,3503502,3503555,3503486,3285953,3503502,19548,2858⟩,
     ⟨2741970,3287338,3504993,3504995,3504991,3287273,3287338,19560,2859⟩,
     ⟨2743125,3288766,3506439,3506450,3506447,3288703,3506439,19570,2860⟩,
     ⟨2744280,3290156,3507897,3507950,3507896,3290111,3290156,19578,2860⟩,
     ⟨2745435,3291542,3509373,3509425,3509366,3291541,3509425,19587,2863⟩,
     ⟨2746590,3292936,3510861,3510875,3510864,3292949,3292936,19592,2863⟩,
     ⟨2747745,3294292,3512349,3512390,3512341,3294269,3512349,19599,2863⟩,
     ⟨2748900,3295672,3513831,3513860,3513846,3295633,3295672,19605,2864⟩,
     ⟨2750055,3297068,3515316,3515325,3515309,3296953,3515325,19613,2864⟩,
     ⟨2751210,3298504,3516747,3516805,3516751,3298471,3298504,19622,2865⟩,
     ⟨2752365,3299894,3518229,3518260,3518228,3299659,3518260,19635,2865⟩,
     ⟨2753520,3301288,3519699,3519715,3519698,3301243,3301288,19643,2867⟩,
     ⟨2754675,3302654,3521172,3521245,3521147,3302629,3521245,19649,2868⟩,
     ⟨2755830,3304034,3522672,3522700,3522666,3303971,3522700,19653,2868⟩,
     ⟨2756985,3305392,3524148,3524190,3524157,3305357,3524148,19665,2871⟩,
     ⟨2758140,3306718,3525663,3525690,3525676,3306677,3306718,19670,2872⟩,
     ⟨2759295,3308078,3527127,3527195,3527139,3308096,3527195,19680,2874⟩,
     ⟨2760450,3309464,3528621,3528670,3528602,3309427,3309464,19688,2876⟩,
     ⟨2761605,3310816,3530097,3530165,3530107,3310802,3530097,19696,2876⟩,
     ⟨2762760,3312202,3531552,3531690,3531549,3312133,3531690,19705,2876⟩,
     ⟨2763915,3313594,3533046,3533115,3533054,3313552,3533115,19713,2877⟩,
     ⟨2765070,3314936,3534543,3534610,3534538,3314861,3314936,19723,2879⟩,
     ⟨2766225,3316384,3536013,3536040,3536008,3316357,3536013,19727,2880⟩,
     ⟨2767380,3317716,3537516,3537545,3537527,3317633,3537545,19732,2880⟩,
     ⟨2768535,3319084,3539013,3539010,3539011,3318997,3539013,19743,2882⟩,
     ⟨2769690,3320462,3540468,3540510,3540481,3320449,3320462,19750,2882⟩,
     ⟨2770845,3321866,3541938,3541985,3541909,3321901,3541938,19760,2883⟩,
     ⟨2772000,3323252,3543414,3543450,3543421,3323221,3323252,19769,2883⟩,
     ⟨2773155,3324632,3544899,3544930,3544898,3324497,3544930,19777,2884⟩,
     ⟨2774310,3326054,3546369,3546375,3546368,3326048,3326054,19783,2885⟩,
     ⟨2775465,3327374,3547857,3547905,3547852,3327313,3547905,19792,2886⟩,
     ⟨2776620,3328762,3549324,3549395,3549308,3328798,3549395,19800,2886⟩,
     ⟨2777775,3330136,3550824,3550845,3550827,3330107,3550824,19807,2886⟩,
     ⟨2778930,3331562,3552279,3552320,3552269,3331471,3331562,19815,2887⟩,
     ⟨2780085,3332942,3553761,3553775,3553767,3332923,3553761,19825,2889⟩,
     ⟨2781240,3334342,3555228,3555265,3555202,3334309,3555265,19832,2889⟩,
     ⟨2782395,3335714,3556677,3556780,3556672,3335783,3556780,19841,2890⟩,
     ⟨2783550,3337108,3558138,3558290,3558128,3336971,3558290,19851,2890⟩,
     ⟨2784705,3338494,3559611,3559735,3559598,3338434,3559735,19864,2893⟩,
     ⟨2785860,3339842,3561102,3561220,3561117,3339809,3561220,19872,2895⟩,
     ⟨2787015,3341218,3562584,3562695,3562587,3341063,3562584,19884,2898⟩,
     ⟨2788170,3342632,3564048,3564150,3564064,3342581,3564048,19891,2900⟩,
     ⟨2789325,3343988,3565551,3565610,3565569,3343901,3565551,19901,2900⟩,
     ⟨2790480,3345416,3567021,3567055,3567032,3345331,3345416,19909,2900⟩,
     ⟨2791635,3346804,3568494,3568530,3568481,3346739,3568494,19918,2903⟩,
     ⟨2792790,3348224,3569967,3569970,3569972,3347993,3348224,19927,2904⟩,
     ⟨2793945,3349594,3571437,3571445,3571442,3349621,3571445,19937,2906⟩,
     ⟨2795100,3350978,3572916,3572945,3572912,3350974,3572945,19942,2906⟩,
     ⟨2796255,3352348,3574374,3574455,3574382,3352316,3574374,19953,2908⟩,
     ⟨2797410,3353692,3575874,3575945,3575873,3353636,3575945,19963,2909⟩,
     ⟨2798565,3355126,3577332,3577375,3577301,3355132,3577375,19972,2909⟩,
     ⟨2799720,3356522,3578796,3578870,3578771,3356551,3578870,19979,2909⟩,
     ⟨2800875,3357884,3580272,3580350,3580283,3357904,3580272,19989,2911⟩,
     ⟨2802030,3359236,3581778,3581820,3581809,3359081,3581820,19997,2913⟩,
     ⟨2803185,3360598,3583266,3583315,3583258,3360577,3583315,20005,2915⟩,
     ⟨2804340,3361966,3584742,3584820,3584728,3361963,3584820,20011,2919⟩,
     ⟨2805495,3363334,3586233,3586295,3586226,3363338,3586233,20019,2919⟩,
     ⟨2806650,3364706,3587718,3587775,3587731,3364603,3587775,20027,2919⟩,
     ⟨2807805,3366152,3589179,3589190,3589187,3366154,3589179,20036,2919⟩,
     ⟨2808960,3367544,3590634,3590670,3590657,3367562,3367544,20047,2920⟩,
     ⟨2810115,3368954,3592086,3592165,3592078,3368992,3592165,20056,2920⟩,
     ⟨2811270,3370364,3593559,3593630,3593562,3370279,3370364,20064,2921⟩,
     ⟨2812425,3371786,3595041,3595055,3595018,3371764,3595055,20073,2923⟩,
     ⟨2813580,3373142,3596508,3596580,3596502,3373117,3596580,20080,2923⟩,
     ⟨2814735,3374564,3597984,3598015,3597979,3374503,3597984,20088,2924⟩,
     ⟨2815890,3375934,3599439,3599525,3599463,3375889,3375934,20095,2925⟩,
     ⟨2817045,3377326,3600939,3600965,3600898,3377341,3600965,20107,2928⟩,
     ⟨2818200,3378782,3602388,3602405,3602389,3378727,3602405,20113,2930⟩,
     ⟨2819355,3380176,3603846,3603885,3603852,3380113,3603885,20123,2933⟩,
     ⟨2820510,3381608,3605304,3605335,3605322,3381587,3381608,20129,2934⟩,
     ⟨2821665,3382982,3606762,3606840,3606736,3383006,3606762,20142,2935⟩,
     ⟨2822820,3384356,3608238,3608340,3608248,3384337,3608340,20148,2936⟩,
     ⟨2823975,3385724,3609711,3609840,3609704,3385679,3609840,20159,2941⟩,
     ⟨2825130,3387082,3611193,3611330,3611209,3387043,3387082,20167,2942⟩,
     ⟨2826285,3388438,3612687,3612815,3612693,3388352,3612687,20176,2944⟩,
     ⟨2827440,3389822,3614181,3614270,3614184,3389837,3389822,20182,2945⟩,
     ⟨2828595,3391186,3615693,3615720,3615682,3391091,3615693,20191,2946⟩,
     ⟨2829750,3392542,3617178,3617220,3617187,3392521,3392542,20197,2948⟩,
     ⟨2830905,3393896,3618666,3618715,3618657,3393841,3618715,20207,2950⟩,
     ⟨2832060,3395318,3620127,3620150,3620113,3395282,3395318,20219,2952⟩,
     ⟨2833215,3396692,3621606,3621645,3621569,3396712,3621645,20224,2953⟩,
     ⟨2834370,3398144,3623049,3623085,3623039,3398021,3398144,20236,2955⟩,
     ⟨2835525,3399542,3624519,3624555,3624516,3399539,3624555,20243,2957⟩,
     ⟨2836680,3400928,3625989,3626065,3625986,3400793,3400928,20247,2957⟩,
     ⟨2837835,3402278,3627471,3627570,3627477,3402223,3627471,20255,2958⟩,
     ⟨2838990,3403646,3628956,3629025,3628961,3403664,3629025,20267,2960⟩,
     ⟨2840145,3405016,3630444,3630495,3630466,3404951,3630444,20276,2961⟩,
     ⟨2841300,3406454,3631914,3631935,3631901,3406436,3631935,20285,2962⟩,
     ⟨2842455,3407854,3633381,3633395,3633378,3407756,3633381,20295,2964⟩,
     ⟨2843610,3409262,3634842,3634850,3634848,3409241,3634850,20304,2965⟩,
     ⟨2844765,3410678,3636303,3636315,3636304,3410671,3636315,20314,2965⟩,
     ⟨2845920,3412042,3637797,3637800,3637802,3411749,3412042,20323,2966⟩,
     ⟨2847075,3413426,3639267,3639275,3639272,3413443,3639275,20328,2966⟩,
     ⟨2848230,3414826,3640734,3640755,3640721,3414763,3640755,20338,2969⟩,
     ⟨2849385,3416212,3642222,3642220,3642219,3416171,3642222,20344,2969⟩,
     ⟨2850540,3417556,3643716,3643730,3643696,3417469,3643730,20352,2969⟩,
     ⟨2851695,3418964,3645177,3645185,3645173,3418943,3645177,20361,2970⟩,
     ⟨2852850,3420392,3646632,3646645,3646629,3420428,3646645,20368,2971⟩,
     ⟨2854005,3421784,3648096,3648125,3648099,3421814,3648096,20376,2972⟩,
     ⟨2855160,3423148,3649581,3649615,3649583,3423101,3423148,20386,2973⟩,
     ⟨2856315,3424528,3651069,3651095,3651046,3424289,3651095,20398,2975⟩,
     ⟨2857470,3425888,3652539,3652580,3652551,3425873,3425888,20404,2975⟩,
     ⟨2858625,3427304,3653994,3654055,3653986,3427237,3654055,20417,2977⟩,
     ⟨2859780,3428666,3655479,3655520,3655477,3428557,3428666,20429,2977⟩,
     ⟨2860935,3430046,3656973,3656995,3656968,3429998,3656973,20434,2978⟩,
     ⟨2862090,3431444,3658428,3658470,3658459,3431329,3658470,20442,2979⟩,
     ⟨2863245,3432838,3659907,3659950,3659901,3432847,3659907,20447,2980⟩,
     ⟨2864400,3434218,3661401,3661430,3661399,3434101,3434218,20453,2981⟩,
     ⟨2865555,3435578,3662877,3662935,3662876,3435542,3662935,20459,2982⟩,
     ⟨2866710,3436946,3664374,3664410,3664367,3436939,3664410,20466,2983⟩,
     ⟨2867865,3438346,3665838,3665880,3665851,3438347,3665851,20474,2983⟩,
     ⟨2869020,3439724,3667329,3667375,3667321,3439678,3439724,20479,2984⟩,
     ⟨2870175,3441178,3668772,3668795,3668756,3441163,3668772,20491,2985⟩,
     ⟨2871330,3442568,3670248,3670280,3670247,3442538,3670280,20497,2987⟩,
     ⟨2872485,3443956,3671727,3671730,3671731,3443957,3671727,20506,2987⟩,
     ⟨2873640,3445346,3673182,3673225,3673194,3445354,3673225,20515,2987⟩,
     ⟨2874795,3446774,3674649,3674675,3674608,3446773,3674675,20526,2989⟩,
     ⟨2875950,3448126,3676119,3676175,3676169,3448049,3448126,20533,2991⟩,
     ⟨2877105,3449458,3677643,3677670,3677632,3449347,3677643,20541,2993⟩,
     ⟨2878260,3450806,3679146,3679150,3679137,3450722,3679150,20550,2996⟩,
     ⟨2879415,3452188,3680628,3680630,3680621,3452174,3680628,20554,2996⟩,
     ⟨2880570,3453574,3682089,3682130,3682077,3453571,3453574,20563,2996⟩,
     ⟨2881725,3454952,3683562,3683635,3683533,3454946,3683635,20570,2996⟩,
     ⟨2882880,3456338,3685029,3685110,3685024,3456277,3685029,20578,2997⟩,
     ⟨2884035,3457676,3686532,3686610,3686529,3457597,3686532,20587,3000⟩,
     ⟨2885190,3459062,3688008,3688075,3687971,3459082,3688075,20595,3001⟩,
     ⟨2886345,3460432,3689499,3689550,3689483,3460424,3689499,20603,3001⟩,
     ⟨2887500,3461858,3690963,3690990,3690967,3461854,3461858,20611,3002⟩,
     ⟨2888655,3463192,3692463,3692495,3692472,3463174,3692495,20617,3002⟩,
     ⟨2889810,3464564,3693954,3693975,3693942,3464549,3693975,20625,3003⟩,
     ⟨2890965,3465922,3695448,3695460,3695461,3465803,3695448,20631,3003⟩,
     ⟨2892120,3467336,3696921,3696920,3696917,3467299,3467336,20638,3004⟩,
     ⟨2893275,3468676,3698409,3698440,3698408,3468487,3698440,20646,3004⟩,
     ⟨2894430,3470014,3699903,3699925,3699899,3470027,3470014,20654,3006⟩,
     ⟨2895585,3471446,3701364,3701370,3701369,3471424,3701364,20663,3007⟩] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block8 : Path ⟨2896740,3472786,3702834,3702895,3702839,3472711,3702895,20675,3008⟩ third :=
  Batch.certify 1155
    [⟨2897895,3474188,3704316,3704345,3704302,3474196,3704316,20682,3009⟩,
     ⟨2899050,3475604,3705789,3705795,3705779,3475571,3475604,20690,3012⟩,
     ⟨2900205,3477028,3707229,3707270,3707221,3477023,3707229,20701,3015⟩,
     ⟨2901360,3478462,3708699,3708700,3708691,3478442,3478462,20710,3020⟩,
     ⟨2902515,3479842,3710169,3710165,3710175,3479828,3710169,20721,3023⟩,
     ⟨2903670,3481214,3711633,3711685,3711617,3481181,3481214,20731,3025⟩,
     ⟨2904825,3482636,3713112,3713125,3713066,3482611,3713125,20738,3025⟩,
     ⟨2905980,3484042,3714558,3714625,3714557,3483997,3714625,20743,3026⟩,
     ⟨2907135,3485378,3716064,3716115,3716076,3485372,3716064,20748,3028⟩,
     ⟨2908290,3486788,3717549,3717560,3717539,3486736,3486788,20756,3029⟩,
     ⟨2909445,3488174,3719019,3719040,3719009,3488188,3719019,20765,3030⟩,
     ⟨2910600,3489532,3720504,3720540,3720493,3489541,3720540,20772,3032⟩,
     ⟨2911755,3490946,3721962,3721995,3721942,3490982,3721995,20784,3033⟩,
     ⟨2912910,3492362,3723429,3723465,3723419,3492313,3492362,20790,3033⟩,
     ⟨2914065,3493796,3724884,3724915,3724882,3493732,3724915,20799,3035⟩,
     ⟨2915220,3495152,3726381,3726385,3726373,3495151,3495152,20808,3037⟩,
     ⟨2916375,3496538,3727851,3727855,3727857,3496559,3727851,20817,3038⟩,
     ⟨2917530,3497912,3729312,3729390,3729292,3497857,3497912,20823,3038⟩,
     ⟨2918685,3499288,3730773,3730920,3730762,3499243,3730773,20830,3039⟩,
     ⟨2919840,3500666,3732258,3732390,3732274,3500618,3732258,20835,3040⟩,
     ⟨2920995,3502046,3733761,3733835,3733744,3502048,3733761,20844,3043⟩,
     ⟨2922150,3503404,3735258,3735310,3735249,3503434,3735310,20851,3044⟩,
     ⟨2923305,3504818,3736713,3736785,3736719,3504743,3736785,20859,3044⟩,
     ⟨2924460,3506176,3738213,3738235,3738238,3506107,3506176,20870,3046⟩,
     ⟨2925615,3507556,3739695,3739690,3739701,3507548,3739695,20881,3048⟩,
     ⟨2926770,3508966,3741141,3741190,3741122,3509033,3508966,20890,3051⟩,
     ⟨2927925,3510338,3742632,3742675,3742606,3510364,3742632,20896,3051⟩,
     ⟨2929080,3511684,3744117,3744185,3744132,3511673,3511684,20901,3053⟩,
     ⟨2930235,3513052,3745626,3745645,3745616,3513037,3745645,20909,3053⟩,
     ⟨2931390,3514444,3747087,3747120,3747086,3514423,3747087,20918,3055⟩,
     ⟨2932545,3515822,3748578,3748590,3748591,3515798,3748578,20926,3055⟩,
     ⟨2933700,3517216,3750048,3750060,3750061,3517184,3517216,20935,3056⟩,
     ⟨2934855,3518608,3751512,3751555,3751496,3518603,3751555,20943,3057⟩,
     ⟨2936010,3520036,3752991,3752990,3752987,3519967,3520036,20950,3059⟩,
     ⟨2937165,3521452,3754443,3754445,3754436,3521419,3754443,20961,3065⟩,
     ⟨2938320,3522866,3755883,3755955,3755878,3522794,3522866,20970,3066⟩,
     ⟨2939475,3524252,3757362,3757425,3757348,3524246,3757425,20978,3066⟩,
     ⟨2940630,3525652,3758844,3758865,3758846,3525643,3758865,20984,3067⟩,
     ⟨2941785,3527032,3760326,3760345,3760309,3527029,3760345,20994,3071⟩,
     ⟨2942940,3528362,3761826,3761850,3761828,3528338,3761850,21000,3072⟩,
     ⟨2944095,3529712,3763314,3763335,3763333,3529669,3763333,21010,3075⟩,
     ⟨2945250,3531118,3764793,3764800,3764782,3531077,3531118,21017,3076⟩,
     ⟨2946405,3532532,3766239,3766280,3766231,3532463,3766239,21028,3079⟩,
     ⟨2947560,3533888,3767733,3767770,3767722,3533816,3533888,21036,3081⟩,
     ⟨2948715,3535292,3769161,3769260,3769157,3535334,3769260,21048,3085⟩,
     ⟨2949870,3536716,3770628,3770725,3770627,3536731,3770725,21055,3085⟩,
     ⟨2951025,3538118,3772098,3772180,3772111,3538172,3772098,21062,3086⟩,
     ⟨2952180,3539486,3773604,3773645,3773616,3539393,3773645,21068,3087⟩,
     ⟨2953335,3540886,3775086,3775115,3775072,3540878,3775086,21075,3089⟩,
     ⟨2954490,3542276,3776562,3776580,3776563,3542209,3776580,21083,3089⟩,
     ⟨2955645,3543656,3778038,3778080,3778047,3543551,3778038,21089,3090⟩,
     ⟨2956800,3545012,3779532,3779540,3779538,3545014,3779540,21098,3091⟩,
     ⟨2957955,3546394,3781014,3781020,3781022,3546191,3781014,21109,3091⟩,
     ⟨2959110,3547766,3782481,3782515,3782499,3547643,3547766,21119,3094⟩,
     ⟨2960265,3549148,3783954,3783990,3783941,3549073,3783954,21128,3098⟩,
     ⟨2961420,3550504,3785448,3785475,3785446,3550481,3785448,21136,3098⟩,
     ⟨2962575,3551836,3786939,3786970,3786951,3551812,3786939,21146,3100⟩,
     ⟨2963730,3553204,3788418,3788485,3788393,3553187,3788485,21153,3102⟩,
     ⟨2964885,3554584,3789888,3789965,3789884,3554573,3789965,21163,3104⟩,
     ⟨2966040,3555932,3791388,3791455,3791382,3555959,3791455,21169,3106⟩,
     ⟨2967195,3557312,3792849,3792955,3792852,3557356,3792955,21177,3107⟩,
     ⟨2968350,3558724,3794313,3794435,3794322,3558742,3558724,21182,3108⟩,
     ⟨2969505,3560086,3795801,3795925,3795778,3560128,3795925,21190,3110⟩,
     ⟨2970660,3561508,3797274,3797385,3797269,3561514,3797385,21195,3110⟩,
     ⟨2971815,3562922,3798747,3798805,3798788,3562823,3798805,21204,3111⟩,
     ⟨2972970,3564256,3800241,3800330,3800272,3564242,3564256,21209,3111⟩,
     ⟨2974125,3565682,3801708,3801780,3801721,3565661,3801721,21218,3113⟩,
     ⟨2975280,3567082,3803172,3803285,3803177,3567091,3803285,21222,3113⟩,
     ⟨2976435,3568486,3804663,3804735,3804654,3568477,3804735,21228,3113⟩,
     ⟨2977590,3569866,3806148,3806210,3806152,3569764,3806210,21234,3114⟩,
     ⟨2978745,3571258,3807627,3807670,3807636,3571216,3807627,21241,3115⟩,
     ⟨2979900,3572642,3809106,3809150,3809099,3572624,3809150,21250,3116⟩,
     ⟨2981055,3573986,3810588,3810660,3810583,3573977,3810588,21259,3118⟩,
     ⟨2982210,3575378,3812079,3812100,3812074,3575396,3812079,21267,3118⟩,
     ⟨2983365,3576736,3813534,3813615,3813551,3576749,3813534,21278,3118⟩,
     ⟨2984520,3578132,3815013,3815095,3814993,3578047,3578132,21287,3120⟩,
     ⟨2985675,3579488,3816483,3816600,3816477,3579389,3816483,21300,3122⟩,
     ⟨2986830,3580862,3817998,3818025,3817996,3580819,3817998,21306,3123⟩,
     ⟨2987985,3582238,3819477,3819515,3819487,3582139,3819477,21314,3124⟩,
     ⟨2989140,3583588,3820968,3821010,3820999,3583393,3821010,21319,3125⟩,
     ⟨2990295,3585004,3822429,3822455,3822427,3584999,3822429,21330,3127⟩,
     ⟨2991450,3586346,3823902,3824010,3823904,3586319,3824010,21335,3128⟩,
     ⟨2992605,3587728,3825393,3825475,3825388,3587683,3825393,21343,3129⟩,
     ⟨2993760,3589112,3826878,3826945,3826872,3589091,3826945,21351,3129⟩,
     ⟨2994915,3590464,3828366,3828445,3828356,3590411,3828445,21357,3131⟩,
     ⟨2996070,3591856,3829857,3829890,3829861,3591797,3591856,21366,3132⟩,
     ⟨2997225,3593246,3831342,3831345,3831331,3593227,3831342,21374,3133⟩,
     ⟨2998380,3594616,3832833,3832840,3832822,3594547,3594616,21379,3134⟩,
     ⟨2999535,3596002,3834297,3834310,3834313,3595988,3834297,21388,3136⟩,
     ⟨3000690,3597452,3835749,3835750,3835741,3597451,3597452,21397,3138⟩,
     ⟨3001845,3598816,3837219,3837260,3837211,3598771,3837219,21408,3139⟩,
     ⟨3003000,3600178,3838698,3838760,3838702,3600124,3838760,21415,3139⟩,
     ⟨3004155,3601642,3840132,3840205,3840116,3601576,3840205,21426,3141⟩,
     ⟨3005310,3603046,3841596,3841680,3841579,3602929,3841680,21436,3141⟩,
     ⟨3006465,3604438,3843087,3843115,3843098,3604348,3843115,21442,3142⟩,
     ⟨3007620,3605852,3844554,3844565,3844547,3605888,3844565,21449,3144⟩,
     ⟨3008775,3607216,3846039,3846070,3846038,3607109,3846070,21457,3145⟩,
     ⟨3009930,3608606,3847506,3847535,3847501,3608561,3847535,21469,3147⟩,
     ⟨3011085,3609986,3848967,3849035,3848971,3609958,3848967,21479,3148⟩,
     ⟨3012240,3611312,3850476,3850520,3850469,3611278,3850520,21488,3150⟩,
     ⟨3013395,3612694,3851949,3852005,3851932,3612697,3852005,21497,3151⟩,
     ⟨3014550,3614084,3853434,3853470,3853423,3614017,3853470,21504,3153⟩,
     ⟨3015705,3615482,3854889,3854930,3854893,3615491,3854889,21517,3153⟩,
     ⟨3016860,3616832,3856374,3856460,3856377,3616822,3856460,21521,3153⟩,
     ⟨3018015,3618196,3857859,3857920,3857889,3618197,3857859,21531,3153⟩,
     ⟨3019170,3619568,3859332,3859445,3859338,3619363,3859445,21540,3155⟩,
     ⟨3020325,3620972,3860808,3860870,3860801,3620969,3860808,21551,3156⟩,
     ⟨3021480,3622378,3862254,3862350,3862243,3622333,3862350,21565,3158⟩,
     ⟨3022635,3623768,3863739,3863800,3863741,3623741,3863739,21573,3158⟩,
     ⟨3023790,3625108,3865221,3865335,3865232,3625127,3865221,21578,3160⟩,
     ⟨3024945,3626486,3866703,3866825,3866709,3626458,3866825,21586,3160⟩,
     ⟨3026100,3627866,3868224,3868235,3868228,3627811,3868235,21594,3160⟩,
     ⟨3027255,3629254,3869709,3869715,3869698,3629197,3869715,21598,3161⟩,
     ⟨3028410,3630602,3871176,3871230,3871189,3630616,3871230,21607,3162⟩,
     ⟨3029565,3631928,3872667,3872725,3872708,3631837,3872725,21618,3164⟩,
     ⟨3030720,3633334,3874158,3874215,3874171,3633179,3874215,21620,3165⟩,
     ⟨3031875,3634714,3875649,3875690,3875641,3634741,3875649,21624,3166⟩,
     ⟨3033030,3636116,3877119,3877160,3877097,3636083,3636116,21633,3167⟩,
     ⟨3034185,3637448,3878601,3878685,3878609,3637414,3878601,21641,3168⟩,
     ⟨3035340,3638792,3880083,3880195,3880093,3638701,3638792,21650,3168⟩,
     ⟨3036495,3640174,3881562,3881675,3881563,3640208,3881562,21655,3169⟩,
     ⟨3037650,3641576,3883041,3883150,3883019,3641429,3641576,21664,3169⟩,
     ⟨3038805,3642904,3884553,3884615,3884552,3642881,3884553,21674,3170⟩,
     ⟨3039960,3644308,3886029,3886060,3886008,3644311,3644308,21684,3171⟩,
     ⟨3041115,3645658,3887502,3887580,3887499,3645521,3887502,21696,3171⟩,
     ⟨3042270,3647054,3888981,3889020,3888983,3647017,3647054,21705,3173⟩,
     ⟨3043425,3648382,3890469,3890545,3890488,3648392,3890545,21709,3174⟩,
     ⟨3044580,3649774,3891963,3892010,3891979,3649778,3649774,21713,3175⟩,
     ⟨3045735,3651154,3893454,3893460,3893449,3651164,3893454,21724,3176⟩,
     ⟨3046890,3652552,3894924,3894930,3894919,3652561,3894930,21734,3176⟩,
     ⟨3048045,3653908,3896403,3896425,3896368,3653969,3896403,21744,3177⟩,
     ⟨3049200,3655306,3897846,3897930,3897838,3655322,3897930,21754,3177⟩,
     ⟨3050355,3656638,3899343,3899435,3899336,3656587,3899343,21765,3178⟩,
     ⟨3051510,3658048,3900843,3900875,3900841,3657841,3658048,21771,3179⟩,
     ⟨3052665,3659456,3902292,3902335,3902283,3659458,3902335,21780,3180⟩,
     ⟨3053820,3660808,3903783,3903835,3903767,3660767,3660808,21789,3181⟩,
     ⟨3054975,3662156,3905277,3905325,3905272,3662131,3905325,21795,3182⟩,
     ⟨3056130,3663536,3906738,3906795,3906763,3663539,3663536,21807,3184⟩,
     ⟨3057285,3664874,3908232,3908305,3908198,3664859,3908305,21820,3186⟩,
     ⟨3058440,3666224,3909708,3909810,3909724,3666179,3909708,21829,3188⟩,
     ⟨3059595,3667642,3911163,3911265,3911138,3667631,3911163,21844,3190⟩,
     ⟨3060750,3669014,3912663,3912725,3912643,3669017,3669014,21849,3191⟩,
     ⟨3061905,3670418,3914133,3914175,3914134,3670337,3914175,21861,3191⟩,
     ⟨3063060,3671818,3915612,3915610,3915618,3671789,3915610,21868,3192⟩,
     ⟨3064215,3673228,3917076,3917105,3917039,3673241,3917076,21875,3193⟩,
     ⟨3065370,3674642,3918546,3918550,3918537,3674539,3918550,21887,3194⟩,
     ⟨3066525,3676016,3920013,3920015,3920021,3676013,3920013,21897,3195⟩,
     ⟨3067680,3677386,3921507,3921510,3921512,3677179,3677386,21905,3196⟩,
     ⟨3068835,3678776,3922968,3922980,3922961,3678763,3922968,21915,3199⟩,
     ⟨3069990,3680134,3924432,3924495,3924431,3680171,3924495,21923,3202⟩,
     ⟨3071145,3681508,3925929,3925950,3925922,3681491,3925929,21935,3205⟩,
     ⟨3072300,3682892,3927402,3927425,3927392,3682877,3927425,21945,3206⟩,
     ⟨3073455,3684284,3928848,3928960,3928834,3684307,3928848,21950,3206⟩,
     ⟨3074610,3685646,3930354,3930420,3930367,3685583,3930420,21956,3208⟩,
     ⟨3075765,3686974,3931866,3931915,3931858,3686771,3931915,21966,3210⟩,
     ⟨3076920,3688376,3933354,3933360,3933349,3688289,3688376,21971,3210⟩,
     ⟨3078075,3689764,3934809,3934835,3934812,3689774,3934809,21982,3211⟩,
     ⟨3079230,3691196,3936273,3936295,3936289,3691127,3691196,21988,3211⟩,
     ⟨3080385,3692564,3937749,3937805,3937759,3692524,3937749,21993,3212⟩,
     ⟨3081540,3693962,3939234,3939270,3939229,3693899,3939270,22000,3213⟩,
     ⟨3082695,3695354,3940713,3940715,3940706,3695329,3940713,22011,3213⟩,
     ⟨3083850,3696722,3942198,3942210,3942211,3696737,3696722,22013,3213⟩,
     ⟨3085005,3698078,3943692,3943710,3943702,3697969,3943692,22021,3213⟩,
     ⟨3086160,3699452,3945162,3945200,3945158,3699443,3945200,22030,3214⟩,
     ⟨3087315,3700832,3946644,3946675,3946649,3700763,3946675,22039,3215⟩,
     ⟨3088470,3702224,3948114,3948180,3948091,3702149,3948180,22045,3217⟩,
     ⟨3089625,3703592,3949602,3949625,3949582,3703579,3949602,22058,3219⟩,
     ⟨3090780,3704956,3951084,3951120,3951087,3704899,3951120,22064,3219⟩,
     ⟨3091935,3706376,3952539,3952565,3952522,3706384,3952565,22077,3220⟩,
     ⟨3093090,3707728,3954033,3954055,3954041,3707726,3707728,22084,3220⟩,
     ⟨3094245,3709126,3955503,3955535,3955511,3709079,3955503,22091,3222⟩,
     ⟨3095400,3710446,3957018,3957045,3957016,3710311,3957018,22098,3224⟩,
     ⟨3096555,3711776,3958509,3958550,3958507,3711763,3958509,22107,3226⟩,
     ⟨3097710,3713144,3959988,3960030,3960019,3712951,3960030,22117,3226⟩,
     ⟨3098865,3714574,3961446,3961475,3961426,3714568,3961446,22129,3227⟩,
     ⟨3100020,3715918,3962928,3962970,3962959,3715811,3962970,22137,3228⟩,
     ⟨3101175,3717286,3964416,3964465,3964408,3717197,3964465,22146,3229⟩,
     ⟨3102330,3718646,3965898,3965970,3965892,3718627,3965970,22153,3231⟩,
     ⟨3103485,3720022,3967359,3967445,3967362,3720002,3967445,22167,3234⟩,
     ⟨3104640,3721436,3968832,3968880,3968839,3721399,3721436,22178,3235⟩,
     ⟨3105795,3722758,3970338,3970380,3970351,3722708,3970338,22186,3236⟩,
     ⟨3106950,3724162,3971808,3971865,3971821,3724061,3971865,22191,3236⟩,
     ⟨3108105,3725506,3973293,3973375,3973277,3725447,3973293,22202,3237⟩,
     ⟨3109260,3726862,3974763,3974905,3974747,3726866,3726862,22207,3238⟩,
     ⟨3110415,3728272,3976233,3976375,3976217,3728197,3976375,22214,3239⟩,
     ⟨3111570,3729652,3977703,3977845,3977722,3729583,3729652,22224,3241⟩,
     ⟨3112725,3730988,3979218,3979325,3979234,3730969,3979218,22229,3241⟩,
     ⟨3113880,3732362,3980706,3980820,3980697,3732311,3980820,22237,3242⟩,
     ⟨3115035,3733748,3982179,3982295,3982174,3733741,3982295,22243,3243⟩,
     ⟨3116190,3735104,3983667,3983795,3983679,3735083,3735104,22249,3243⟩,
     ⟨3117345,3736478,3985152,3985290,3985149,3736447,3985152,22255,3244⟩,
     ⟨3118500,3737894,3986634,3986700,3986647,3737833,3986700,22266,3245⟩,
     ⟨3119655,3739226,3988146,3988195,3988138,3739109,3988195,22274,3246⟩,
     ⟨3120810,3740602,3989634,3989655,3989636,3740627,3989655,22280,3247⟩,
     ⟨3121965,3742012,3991113,3991115,3991106,3741991,3991113,22287,3247⟩,
     ⟨3123120,3743336,3992613,3992645,3992611,3743267,3743336,22293,3247⟩,
     ⟨3124275,3744718,3994089,3994120,3994088,3744499,3994120,22304,3249⟩,
     ⟨3125430,3746102,3995547,3995605,3995551,3746039,3746102,22314,3250⟩,
     ⟨3126585,3747496,3997029,3997030,3997028,3747491,3997030,22326,3251⟩,
     ⟨3127740,3748844,3998511,3998540,3998519,3748789,3748844,22336,3252⟩,
     ⟨3128895,3750188,3999984,4000065,4000017,3750164,3999984,22342,3253⟩,
     ⟨3130050,3751634,4001469,4001485,4001466,3751583,3751634,22348,3253⟩,
     ⟨3131205,3752968,4002963,4003015,4002929,3752947,4002963,22355,3253⟩,
     ⟨3132360,3754316,4004454,4004495,4004462,3754322,4004495,22361,3256⟩,
     ⟨3133515,3755686,4005939,4005955,4005932,3755653,4005955,22376,3257⟩,
     ⟨3134670,3757046,4007421,4007455,4007423,3757039,3757046,22382,3258⟩,
     ⟨3135825,3758422,4008915,4008910,4008921,3758414,4008915,22390,3261⟩,
     ⟨3136980,3759758,4010409,4010445,4010412,3759734,3759758,22394,3262⟩,
     ⟨3138135,3761158,4011864,4011940,4011861,3761131,4011864,22403,3264⟩,
     ⟨3139290,3762488,4013364,4013425,4013359,3762506,4013425,22414,3266⟩,
     ⟨3140445,3763876,4014849,4014875,4014808,3763903,4014875,22424,3268⟩,
     ⟨3141600,3765332,4016298,4016300,4016299,3765289,4016300,22436,3270⟩,
     ⟨3142755,3766724,4017756,4017785,4017748,3766697,4017756,22446,3271⟩,
     ⟨3143910,3768088,4019232,4019265,4019218,3768061,4019265,22459,3271⟩,
     ⟨3145065,3769478,4020672,4020780,4020653,3769469,4020672,22470,3271⟩,
     ⟨3146220,3770882,4022136,4022240,4022123,3770987,4022240,22477,3272⟩,
     ⟨3147375,3772276,4023612,4023725,4023614,3772219,4023612,22485,3273⟩,
     ⟨3148530,3773648,4025109,4025180,4025112,3773627,3773648,22493,3276⟩,
     ⟨3149685,3775006,4026582,4026715,4026568,3774991,4026715,22498,3276⟩,
     ⟨3150840,3776386,4028076,4028155,4028073,3776399,4028155,22508,3277⟩,
     ⟨3151995,3777824,4029528,4029605,4029529,3777829,4029528,22517,3279⟩,
     ⟨3153150,3779164,4031022,4031120,4031027,3779171,4031120,22521,3279⟩,
     ⟨3154305,3780566,4032489,4032610,4032497,3780557,4032489,22527,3282⟩,
     ⟨3155460,3781948,4033977,4034080,4033974,3781954,3781948,22533,3283⟩,
     ⟨3156615,3783356,4035462,4035525,4035451,3783307,4035462,22542,3284⟩,
     ⟨3157770,3784736,4036938,4036995,4036963,3784748,3784736,22547,3286⟩,
     ⟨3158925,3786094,4038426,4038505,4038419,3786046,4038505,22555,3286⟩,
     ⟨3160080,3787478,4039893,4040015,4039861,3787487,3787478,22562,3286⟩,
     ⟨3161235,3788828,4041384,4041475,4041401,3788851,4041475,22570,3287⟩,
     ⟨3162390,3790238,4042857,4042925,4042843,3790259,3790238,22582,3288⟩,
     ⟨3163545,3791602,4044324,4044415,4044341,3791623,4044415,22592,3290⟩,
     ⟨3164700,3793028,4045803,4045850,4045797,3793009,3793028,22603,3291⟩,
     ⟨3165855,3794426,4047258,4047310,4047267,3794428,4047258,22616,3293⟩,
     ⟨3167010,3795802,4048749,4048790,4048751,3795803,3795802,22621,3294⟩,
     ⟨3168165,3797156,4050231,4050305,4050214,3797134,4050231,22631,3295⟩,
     ⟨3169320,3798556,4051716,4051745,4051712,3798443,4051745,22639,3295⟩,
     ⟨3170475,3799972,4053192,4053190,4053189,3799939,4053192,22646,3299⟩,
     ⟨3171630,3801332,4054668,4054695,4054659,3801347,4054695,22655,3303⟩,
     ⟨3172785,3802726,4056141,4056165,4056157,3802579,4056141,22663,3303⟩,
     ⟨3173940,3804128,4057608,4057640,4057592,3804097,4057640,22671,3303⟩,
     ⟨3175095,3805528,4059093,4059105,4059076,3805516,4059093,22675,3303⟩,
     ⟨3176250,3806918,4060548,4060615,4060511,3806869,4060615,22684,3305⟩,
     ⟨3177405,3808316,4062003,4062065,4062009,3808376,4062065,22695,3308⟩,
     ⟨3178560,3809692,4063503,4063540,4063493,3809663,3809692,22701,3309⟩,
     ⟨3179715,3811096,4064973,4065025,4064956,3811082,4064973,22707,3310⟩,
     ⟨3180870,3812482,4066452,4066470,4066447,3812369,4066470,22719,3312⟩,
     ⟨3182025,3813916,4067913,4067935,4067903,3813854,4067913,22723,3312⟩,
     ⟨3183180,3815324,4069377,4069400,4069401,3815306,3815324,22729,3313⟩,
     ⟨3184335,3816628,4070889,4070915,4070892,3816692,4070889,22735,3314⟩,
     ⟨3185490,3817976,4072374,4072440,4072369,3817957,4072440,22744,3315⟩,
     ⟨3186645,3819338,4073877,4073895,4073881,3819299,4073895,22752,3318⟩,
     ⟨3187800,3820682,4075368,4075395,4075393,3820718,3820682,22755,3319⟩,
     ⟨3188955,3822088,4076844,4076895,4076828,3822071,4076844,22760,3320⟩,
     ⟨3190110,3823432,4078344,4078390,4078347,3823303,4078390,22767,3322⟩,
     ⟨3191265,3824822,4079808,4079880,4079803,3824843,4079808,22774,3323⟩,
     ⟨3192420,3826198,4081278,4081380,4081294,3826163,4081278,22780,3323⟩,
     ⟨3193575,3827576,4082778,4082825,4082764,3827648,4082825,22789,3325⟩,
     ⟨3194730,3829012,4084233,4084285,4084234,3828803,3829012,22801,3329⟩,
     ⟨3195885,3830434,4085673,4085755,4085641,3830431,4085755,22812,3331⟩,
     ⟨3197040,3831832,4087176,4087180,4087167,3831817,4087180,22817,3331⟩,
     ⟨3198195,3833248,4088616,4088695,4088609,3833192,4088695,22822,3331⟩,
     ⟨3199350,3834616,4090113,4090165,4090121,3834589,3834616,22827,3332⟩,
     ⟨3200505,3835948,4091622,4091635,4091626,3835843,4091635,22839,3332⟩,
     ⟨3201660,3837332,4093083,4093135,4093089,3837328,3837332,22847,3334⟩,
     ⟨3202815,3838718,4094574,4094595,4094552,3838703,4094574,22856,3335⟩,
     ⟨3203970,3840098,4096044,4096065,4096057,3840089,4096065,22865,3336⟩,
     ⟨3205125,3841424,4097544,4097570,4097562,3841409,4097544,22873,3337⟩,
     ⟨3206280,3842836,4099008,4099050,4099039,3842707,4099050,22879,3337⟩,
     ⟨3207435,3844238,4100484,4100500,4100481,3844247,4100484,22889,3339⟩,
     ⟨3208590,3845582,4101984,4101990,4101979,3845567,4101990,22899,3341⟩,
     ⟨3209745,3847012,4103418,4103435,4103414,3847052,4103435,22914,3343⟩,
     ⟨3210900,3848426,4104858,4104915,4104898,3848438,4104915,22923,3344⟩,
     ⟨3212055,3849866,4106334,4106355,4106326,3849901,4106355,22929,3346⟩,
     ⟨3213210,3851228,4107822,4107860,4107824,3851188,4107860,22934,3347⟩,
     ⟨3214365,3852584,4109298,4109375,4109294,3852563,4109375,22943,3350⟩,
     ⟨3215520,3854012,4110756,4110830,4110743,3853993,4110830,22950,3351⟩,
     ⟨3216675,3855398,4112253,4112275,4112248,3855379,4112253,22957,3351⟩,
     ⟨3217830,3856784,4113744,4113750,4113739,3856633,3856784,22963,3351⟩,
     ⟨3218985,3858158,4115214,4115220,4115216,3858118,4115214,22975,3353⟩,
     ⟨3220140,3859514,4116684,4116745,4116679,3859526,4116745,22983,3354⟩,
     ⟨3221295,3860912,4118163,4118185,4118156,3860879,4118163,22995,3355⟩,
     ⟨3222450,3862316,4119624,4119650,4119612,3862364,4119650,23004,3355⟩,
     ⟨3223605,3863744,4121076,4121115,4121082,3863684,4121115,23014,3359⟩,
     ⟨3224760,3865144,4122546,4122570,4122559,3865103,4122570,23021,3361⟩,
     ⟨3225915,3866546,4123992,4124100,4123973,3866533,4123992,23029,3362⟩,
     ⟨3227070,3867898,4125474,4125575,4125478,3867809,4125575,23043,3365⟩,
     ⟨3228225,3869216,4126989,4127050,4126976,3869228,4127050,23054,3366⟩,
     ⟨3229380,3870536,4128489,4128575,4128502,3870449,3870536,23061,3368⟩,
     ⟨3230535,3871894,4129989,4130030,4129993,3871879,4129989,23071,3370⟩,
     ⟨3231690,3873284,4131447,4131535,4131484,3873221,3873284,23076,3371⟩,
     ⟨3232845,3874586,4132971,4133055,4132982,3874574,4133055,23083,3372⟩,
     ⟨3234000,3875968,4134453,4134510,4134473,3875861,3875968,23094,3374⟩,
     ⟨3235155,3877358,4135917,4135985,4135929,3877346,4135985,23105,3375⟩] (by decide +kernel)

theorem cycle_path : Path second third :=
  (Path.join block6 (Path.join block7 block8))

end Wheel369

theorem OMA.solution : type_of% @OMA.S_oeis_a369272.main :=
  Wheel369.complete Wheel369.first_path Wheel369.cycle_path
