import OMAReductions.R_oeis_a364246_R1

open OMA.S_oeis_a364246

namespace RadPerm

/- The greedy sequence exhausts first multiples of a required factor.
Unbounded multipliers produce terms with every odd prime factor
up to a cutoff and without the factor two. Removing two successive sets of
missing primes preserves a single gap below that cutoff. This first forces
all even numbers to occur, then all multiples of each odd prime. -/

def Full (x : ℕ) := ∀ p : ℕ, p.Prime → p ≤ gpf x → p ∣ x

theorem gmem {p x : ℕ} (hx : 0 < x) (hp : p.Prime) (h : p ∣ x) : p ≤ gpf x := by
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, h, hx.ne'⟩)

theorem gprime {x : ℕ} (hx : 1 < x) : (gpf x).Prime ∧ gpf x ∣ x := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hx.ne'
  have hn : x.primeFactors.Nonempty :=
    ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  have hm : gpf x ∈ x.primeFactors := by
    simpa [gpf] using Finset.sup_mem_of_nonempty (f := id) hn
  exact ⟨(Nat.mem_primeFactors.mp hm).1, (Nat.mem_primeFactors.mp hm).2.1⟩

private theorem missing_below {x : ℕ} (hx : 0 < x) (h : ¬ Full x) :
    ∃ p : ℕ, p.Prime ∧ p < gpf x ∧ ¬ p ∣ x := by
  unfold Full at h
  push Not at h
  obtain ⟨p, hp, hle, hnd⟩ := h
  refine ⟨p, hp, hle.lt_of_ne ?_, hnd⟩
  intro he
  have hbig : 1 < x := by
    by_contra! hz
    have e : x = 1 := by omega
    simp [e, gpf] at hle
    have := hp.one_lt
    omega
  exact hnd (he.symm ▸ (gprime hbig).2)

theorem kfull {x : ℕ} (hx : 0 < x) (h : Full x) :
    (kOf x).Prime ∧ (∀ p : ℕ, p.Prime → p < kOf x → p ∣ x) ∧ ¬ kOf x ∣ x := by
  have hall : ∀ q ∈ Finset.range (gpf x), Nat.Prime q → q ∣ x :=
    fun q hq hp => h q hp (Finset.mem_range.mp hq).le
  have hn : {p : ℕ | p.Prime ∧ ¬ p ∣ x}.Nonempty := by
    obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (x+1)
    exact ⟨p, hp, fun hd => (Nat.not_succ_le_self x) (hb.trans (Nat.le_of_dvd hx hd))⟩
  rw [kOf, if_pos hall]
  exact ⟨(Nat.sInf_mem hn).1, fun p hp hlt => by
    by_contra hd
    exact (Nat.not_le_of_lt hlt) (Nat.sInf_le (s := {p : ℕ | p.Prime ∧ ¬ p ∣ x}) ⟨hp, hd⟩),
    (Nat.sInf_mem hn).2⟩

theorem kmiss {x : ℕ} (hx : 0 < x) (h : ¬ Full x) :
    kOf x = ((Finset.range (gpf x)).filter fun q => q.Prime ∧ ¬ q ∣ x).prod id := by
  obtain ⟨p, hp, hlt, hnd⟩ := missing_below hx h
  exact if_neg (fun hall => hnd (hall p (Finset.mem_range.mpr hlt) hp))

theorem kdiv {x p : ℕ} (hx : 0 < x) (h : ¬ Full x) (hp : p.Prime) :
    p ∣ kOf x ↔ p < gpf x ∧ ¬ p ∣ x := by
  rw [kmiss hx h, Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hd⟩
    obtain ⟨hr, hq', hnd⟩ := Finset.mem_filter.mp hq
    have e : q = p := (((Nat.dvd_prime hq').mp hd).resolve_left hp.ne_one).symm
    subst q
    exact ⟨Finset.mem_range.mp hr, hnd⟩
  · rintro ⟨hl, hnd⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hp, hnd⟩, dvd_refl p⟩

theorem kp (x : ℕ) (hx : 0 < x) : 1 < kOf x := by
  by_cases h : Full x
  · exact (kfull hx h).1.one_lt
  obtain ⟨p, hp, hlt, hnd⟩ := missing_below hx h
  have hpos : 0 < kOf x := by
    rw [kmiss hx h]
    exact Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.1.pos)
  exact hp.one_lt.trans_le (Nat.le_of_dvd hpos ((kdiv hx h hp).mpr ⟨hlt, hnd⟩))

theorem ksmaller {x : ℕ} (hx : 0 < x) (h : ¬ Full x) : gpf (kOf x) < gpf x := by
  obtain ⟨hp, hd⟩ := gprime (kp x hx)
  exact ((kdiv hx h hp).mp hd).1

def Hit (m : ℕ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ a n = m

private theorem tab_succ (n : ℕ) :
    tab (n + 1) = tab n ++ [OMA.S_oeis_a364246.next (tab n)] := rfl

private theorem tab_len (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab_succ, ih]

private theorem tab_final (n : ℕ) :
    (tab n).getD ((tab n).length - 1) 0 = a (n + 1) := by
  simp only [a, tab_len, Nat.add_succ_sub_one, tab_succ, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [tab_len]; omega)]

theorem aone : a 1 = 1 := by
  exact (tab_final 0).symm

private theorem a_succ (n : ℕ) :
    a (n + 2) = OMA.S_oeis_a364246.next (tab n) := by
  rw [← tab_final (n + 1), tab_len, Nat.add_succ_sub_one, tab_succ,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [tab_len])]
  simp [tab_len]

private theorem tab_mem {n m : ℕ} :
    m ∈ tab n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = m := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨1, le_rfl, le_rfl, aone.trans (List.mem_singleton.mp h).symm⟩
    · rintro ⟨i, hi, hi', rfl⟩
      have : i = 1 := by omega
      rw [this, aone]
      exact List.mem_singleton.mpr rfl
  | succ n ih =>
    rw [tab_succ, List.mem_append, List.mem_singleton, ← a_succ, ih]
    constructor
    · rintro (⟨i, hi, hi', h⟩ | h)
      · exact ⟨i, hi, by omega, h⟩
      · exact ⟨n + 2, by omega, le_rfl, h.symm⟩
    · rintro ⟨i, hi, hi', h⟩
      by_cases hle : i ≤ n + 1
      · exact Or.inl ⟨i, hi, hle, h⟩
      · have : i = n + 2 := by omega
        exact Or.inr (this ▸ h : a (n + 2) = m).symm

private theorem next_eq (n : ℕ) :
    a (n + 2) = sInf {m : ℕ | 0 < m ∧ m ∉ tab n ∧ kOf (a (n + 1)) ∣ m} := by
  rw [a_succ, OMA.S_oeis_a364246.next, tab_final]

section
variable (kp : ∀ x : ℕ, 0 < x → 1 < kOf x)

include kp

private theorem a_spec (n : ℕ) (h : 0 < a (n + 1)) :
    0 < a (n + 2) ∧ a (n + 2) ∉ tab n ∧ kOf (a (n + 1)) ∣ a (n + 2) := by
  let K := kOf (a (n + 1))
  have hK : 1 < K := kp _ h
  have hs : (tab n).sum < K * ((tab n).sum + 1) := by
    calc
      (tab n).sum < 1 * ((tab n).sum + 1) := by simp
      _ ≤ K * ((tab n).sum + 1) := Nat.mul_le_mul_right _ hK.le
  have hex : {m : ℕ | 0 < m ∧ m ∉ tab n ∧ kOf (a (n + 1)) ∣ m}.Nonempty :=
    ⟨K * ((tab n).sum + 1), lt_of_le_of_lt (Nat.zero_le _) hs,
      fun hm => (not_le_of_gt hs) (List.le_sum_of_mem hm), dvd_mul_right _ _⟩
  rw [next_eq]
  exact Nat.sInf_mem hex

theorem apos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero => rw [aone]; exact Nat.zero_lt_one
    | succ n ih => exact (a_spec kp n ih).1

private theorem distinct_aux {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  intro h
  exact (a_spec kp n (apos kp _ (by omega))).2.1 (tab_mem.mpr ⟨i, hi, by omega, h⟩)

theorem ainj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (distinct_aux kp hi hlt h).elim
  · exact heq
  · exact (distinct_aux kp hj hgt h.symm).elim

theorem step {n : ℕ} (hn : 1 ≤ n) : kOf (a n) ∣ a (n + 1) := by
  cases n with
  | zero => omega
  | succ n => exact (a_spec kp n (apos kp _ hn)).2.2

omit kp in
theorem earlier {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    (hd : kOf (a n) ∣ m) (hlt : m < a (n + 1)) : Hit m := by
  cases n with
  | zero => omega
  | succ n =>
    have hmem : m ∈ tab n := by
      by_contra h
      rw [next_eq] at hlt
      exact (not_le_of_gt hlt) (Nat.sInf_le
        (s := {x : ℕ | 0 < x ∧ x ∉ tab n ∧ kOf (a (n + 1)) ∣ x}) ⟨hm, h, hd⟩)
    obtain ⟨i, hi, _, heq⟩ := tab_mem.mp hmem
    exact ⟨i, hi, heq⟩

end

-- A full kernel can introduce only one new prime. A non-full one
-- cannot introduce the upper endpoint q at all.
private theorem barrier {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : 0 < x) (hg : gpf x ≤ q) (hpair : ¬ (p ∣ x ∧ q ∣ x)) :
    kOf x ∣ primorial q ∧ ¬ (p ∣ kOf x ∧ q ∣ kOf x) := by
  by_cases hf : Full x
  · obtain ⟨hk, hm, _⟩ := kfull hx hf
    constructor
    · apply hk.dvd_primorial_iff.mpr
      by_contra! h
      exact hpair ⟨hm p hp (hpq.trans h), hm q hq h⟩
    · rintro ⟨hdp, hdq⟩
      have ep := ((Nat.dvd_prime hk).mp hdp).resolve_left hp.ne_one
      have eq := ((Nat.dvd_prime hk).mp hdq).resolve_left hq.ne_one
      exact hpq.ne (ep.trans eq.symm)
  · constructor
    · rw [kmiss hx hf, primorial]
      apply Finset.prod_dvd_prod_of_subset
      intro r hr
      obtain ⟨hrg, hrp, _⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_trans (Finset.mem_range.mp hrg) (Nat.lt_succ_of_le hg)), hrp⟩
    · exact fun h => (not_lt_of_ge hg) ((kdiv hx hf hq).mp h.2).1

theorem unbounded (B : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ kOf (a n) * B < a (n + 1) := by
  by_contra! hb
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have inv (n : ℕ) : kOf (a (n + 1)) ∣ primorial q ∧
      ¬ (p ∣ kOf (a (n + 1)) ∧ q ∣ kOf (a (n + 1))) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add, aone]
      exact barrier hp hq hpq Nat.zero_lt_one (by simp [gpf])
        (fun h => hp.ne_one (Nat.eq_one_of_dvd_one h.1))
    | succ n ih =>
      have hn : 1 ≤ n + 1 := by omega
      obtain ⟨m, he⟩ := step kp hn
      change a (n + 2) = kOf (a (n + 1)) * m at he
      have ha := apos kp (n + 2) (by omega)
      have hm : 0 < m := Nat.pos_of_ne_zero (by
        intro h
        rw [he, h, mul_zero] at ha
        exact lt_irrefl _ ha)
      have hmB : m ≤ B := by
        have h : a (n + 2) ≤ kOf (a (n + 1)) * B := hb (n + 1) hn
        rw [he] at h
        exact Nat.le_of_mul_le_mul_left h (lt_trans Nat.zero_lt_one
          (kp _ (apos kp _ hn)))
      have large (r : ℕ) (hr : r.Prime) (hBr : B < r) (hd : r ∣ a (n + 2)) :
          r ∣ kOf (a (n + 1)) := by
        rw [he] at hd
        exact (hr.dvd_mul.mp hd).resolve_right
          (fun h => (not_le_of_gt hBr) ((Nat.le_of_dvd hm h).trans hmB))
      apply barrier hp hq hpq ha
      · unfold gpf
        apply Finset.sup_le
        intro r hr
        obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
        change r ≤ q
        by_contra! h
        exact (not_le_of_gt h) (hrp.dvd_primorial_iff.mp
          (dvd_trans (large r hrp (by omega) hrd) ih.1))
      · exact fun h => ih.2 ⟨large p hp hpB h.1, large q hq (by omega) h.2⟩
  have hi : Function.Injective (fun n : ℕ => a (n + 2)) := by
    intro i j h
    exact Nat.add_right_cancel (ainj kp (i := i + 2) (j := j + 2)
      (by omega) (by omega) h)
  apply Set.infinite_range_of_injective hi
  apply (Set.finite_Iic (primorial q * B)).subset
  rintro _ ⟨n, rfl⟩
  exact (hb (n + 1) (by omega)).trans (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (primorial_pos q) (inv n).1))

theorem hitPos {x : ℕ} (h : Hit x) : 0 < x := by
  obtain ⟨n, hn, rfl⟩ := h
  exact apos kp n hn

theorem hitK {x : ℕ} (h : Hit x) : Hit (kOf x) := by
  obtain ⟨n, hn, rfl⟩ := h
  have hle := Nat.le_of_dvd (apos kp (n+1) (by omega)) (step kp hn)
  rcases hle.eq_or_lt with he | hl
  · exact ⟨n+1, by omega, he.symm⟩
  exact earlier hn (by have := kp _ (apos kp n hn); omega) (dvd_refl _) hl

/-- Distinct predecessors with the same required factor exhaust its first multiples. -/
theorem force {C M : ℕ} (hc : 0 < C) (hm : 0 < M) (f : Fin (M+1) → ℕ)
    (inj : Function.Injective f) (hs : ∀ i, Hit (f i)) (he : ∀ i, kOf (f i) = C) :
    Hit (C*M) := by
  by_contra h
  unfold Hit at hs
  choose n hn ha using hs
  have hstep (i) : C ∣ a (n i + 1) := by
    simpa only [ha i, he i] using step kp (hn i)
  choose d hd using hstep
  have sm (i) : d i < M := by
    by_contra! hle
    have hlt := Nat.mul_le_mul_left C hle
    rw [← hd i] at hlt
    apply h
    rcases hlt.eq_or_lt with eq | lt
    · exact ⟨n i+1, by omega, eq.symm⟩
    · apply earlier (hn i) (Nat.mul_pos hc hm) _ lt
      rw [ha i, he i]
      exact dvd_mul_right _ _
  let g : Fin (M+1) → Fin M := fun i => ⟨d i, sm i⟩
  have hi : Function.Injective g := by
    intro i j e
    have de : d i = d j := congrArg Fin.val e
    have eq := ainj kp (i := n i+1) (j := n j+1) (by omega) (by omega)
      (by rw [hd i, hd j, de])
    apply inj
    rw [← ha i, ← ha j, Nat.succ.inj eq]
  have hh := Fintype.card_le_of_injective g hi
  simp at hh

theorem sameSupport {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : ∀ p : ℕ, p.Prime → (p ∣ x ↔ p ∣ y)) : kOf x = kOf y := by
  have hg : gpf x = gpf y := by
    unfold gpf
    have hfac : x.primeFactors = y.primeFactors := by
      ext p
      simp only [Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1, (he p h.1).mp h.2.1, hy.ne'⟩,
        fun h => ⟨h.1, (he p h.1).mpr h.2.1, hx.ne'⟩⟩
    rw [hfac]
  have hf : Full x ↔ Full y := by
    unfold Full
    rw [hg]
    exact ⟨fun h p hp hl => (he p hp).mp (h p hp hl),
      fun h p hp hl => (he p hp).mpr (h p hp hl)⟩
  by_cases hx' : Full x
  · obtain ⟨px, lx, nx⟩ := kfull hx hx'
    obtain ⟨py, ly, ny⟩ := kfull hy (hf.mp hx')
    exact le_antisymm
      (le_of_not_gt fun h => ny ((he _ py).mp (lx _ py h)))
      (le_of_not_gt fun h => nx ((he _ px).mpr (ly _ px h)))
  · rw [kmiss hx hx', kmiss hy (mt hf.mpr hx'), hg]
    have heq : ((Finset.range (gpf y)).filter fun q => q.Prime ∧ ¬ q ∣ x) =
        ((Finset.range (gpf y)).filter fun q => q.Prime ∧ ¬ q ∣ y) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.1, mt (he q h.2.1).mpr h.2.2⟩,
        fun h => ⟨h.1, h.2.1, mt (he q h.2.1).mp h.2.2⟩⟩
    rw [heq]

theorem oddHit (M : ℕ) (hM : 0 < M) : ∃ c : ℕ, 0 < c ∧ ¬ 2 ∣ c ∧ Hit (c * M) := by
  obtain ⟨n, hn, hbig⟩ := unbounded (2 ^ M + M)
  let k := kOf (a n)
  have hk : 0 < k := lt_trans Nat.zero_lt_one (kp _ (apos kp n hn))
  have allHit (i : ℕ) (hi : 0 < i) (hl : i ≤ 2 ^ M + M) : Hit (k * i) :=
    earlier hn (Nat.mul_pos hk hi) (dvd_mul_right k i)
      (lt_of_le_of_lt (Nat.mul_le_mul_left k hl) hbig)
  by_cases he : 2 ∣ k
  · have hc : 0 < kOf k := lt_trans Nat.zero_lt_one (kp _ hk)
    have ho : ¬ 2 ∣ kOf k := by
      intro hd
      by_cases hf : Full k
      · obtain ⟨hp, _, hnd⟩ := kfull hk hf
        have heq : 2 = kOf k := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide)
        exact hnd (heq ▸ he)
      · exact ((kdiv hk hf Nat.prime_two).mp hd).2 he
    refine ⟨kOf k, hc, ho, force hc hM (fun i => k * 2 ^ i.val) ?_ ?_ ?_⟩
    · intro i j h
      apply Fin.ext
      have hpowers : StrictMono (fun r : ℕ => (2 : ℕ) ^ r) := by
        apply strictMono_nat_of_lt_succ
        intro r
        change (2 : ℕ) ^ r < 2 ^ (r + 1)
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ r := by positivity
        omega
      exact hpowers.injective (Nat.eq_of_mul_eq_mul_left hk h)
    · intro i
      apply allHit _ (by positivity)
      exact le_trans (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.le_of_lt_succ i.isLt))
        (Nat.le_add_right _ _)
    · intro i
      apply sameSupport (Nat.mul_pos hk (by positivity)) hk
      intro p hp
      constructor
      · intro hd
        rcases hp.dvd_mul.mp hd with hd | hd
        · exact hd
        · exact dvd_trans (hp.dvd_of_dvd_pow hd) he
      · exact fun hd => dvd_mul_of_dvd_left hd _
  · exact ⟨k, hk, he, allHit M hM (Nat.le_add_left _ _)⟩

/-- Taking the missing-prime product twice preserves the lone gap through B
and shortens the support, until the missing-prime product is p itself. -/
theorem strip {x p B : ℕ} (h : Hit x) (hp : p.Prime) (hb : B.Prime) (hlt : p < B)
    (pat : ∀ q : ℕ, q.Prime → q ≤ B → (q ∣ x ↔ q ≠ p)) :
    ∃ y : ℕ, Hit y ∧ B ≤ gpf y ∧ kOf y = p := by
  suffices strong : ∀ n x : ℕ, Hit x →
      (∀ q : ℕ, q.Prime → q ≤ B → (q ∣ x ↔ q ≠ p)) → gpf x = n →
      ∃ y : ℕ, Hit y ∧ B ≤ gpf y ∧ kOf y = p from strong _ x h pat rfl
  clear h pat x
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x h pat he
    have hx := hitPos h
    have hK := hitK h
    have hk := hitPos hK
    have hB : B ∣ x := (pat B hb le_rfl).mpr hlt.ne'
    have hle := gmem hx hb hB
    have hpx : ¬ p ∣ x := fun hd => (pat p hp hlt.le).mp hd rfl
    have hn : ¬ Full x := fun hf => hpx (hf p hp (hlt.le.trans hle))
    by_cases small : gpf (kOf x) ≤ B
    · refine ⟨x, h, hle, ?_⟩
      have singleton :
          (Finset.range (gpf x)).filter (fun q => q.Prime ∧ ¬ q ∣ x) = {p} := by
        ext q
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hql, hq, hnd⟩
          have hd : q ∣ kOf x := (kdiv hx hn hq).mpr ⟨hql, hnd⟩
          have hu := (gmem hk hq hd).trans small
          by_contra hne
          exact hnd ((pat q hq hu).mpr hne)
        · rintro rfl
          exact ⟨hlt.trans_le hle, hp, hpx⟩
      simp only [kmiss hx hn, singleton, Finset.prod_singleton, id_eq]
    · have high := lt_of_not_ge small
      have hbmiss : ¬ B ∣ kOf x := fun hd => ((kdiv hx hn hb).mp hd).2 hB
      have hn' : ¬ Full (kOf x) := fun hf => hbmiss (hf B hb high.le)
      have hdec : gpf (kOf (kOf x)) < n := by
        rw [← he]
        exact (ksmaller hk hn').trans (ksmaller hx hn)
      refine ih _ hdec _ (hitK hK) ?_ rfl
      · intro q hq hqb
        have hqk := hqb.trans_lt high
        have hqx := hqk.trans (ksmaller hx hn)
        rw [kdiv hk hn' hq, kdiv hx hn hq, pat q hq hqb]
        simp [hqk, hqx]

/-- Large terms with the same required prime force all its multiples. -/
theorem exhaust {p : ℕ} (hp : p.Prime)
    (h : ∀ B : ℕ, B.Prime → p < B →
      ∃ x : ℕ, Hit x ∧ ∀ q : ℕ, q.Prime → q ≤ B → (q ∣ x ↔ q ≠ p)) :
    ∀ m : ℕ, 0 < m → Hit (p*m) := by
  have more (b : ℕ) : ∃ y : ℕ, Hit y ∧ b < y ∧ kOf y = p := by
    obtain ⟨B, hB, prime⟩ := Nat.exists_infinite_primes (b+p+1)
    obtain ⟨x, hx, pat⟩ := h B prime (by omega)
    obtain ⟨y, hy, hge, he⟩ := strip hx hp prime (by omega) pat
    have hpos := hitPos hy
    have hlt : 1 < y := by
      by_contra! hle
      have e : y = 1 := by omega
      simp [e, gpf] at hge
      omega
    have le := Nat.le_of_dvd hpos (gprime hlt).2
    exact ⟨y, hy, by omega, he⟩
  choose g hg using more
  let seq : ℕ → ℕ := fun n => g^[n] (g 0)
  have es (n : ℕ) : seq (n+1) = g (seq n) := Function.iterate_succ_apply' g n _
  have sm : StrictMono seq := strictMono_nat_of_lt_succ fun n => by
    rw [es]
    exact (hg _).2.1
  have good (n : ℕ) : Hit (seq n) ∧ kOf (seq n) = p := by
    cases n with
    | zero => exact ⟨(hg 0).1, (hg 0).2.2⟩
    | succ n =>
      rw [es]
      exact ⟨(hg _).1, (hg _).2.2⟩
  intro m hm
  exact force hp.pos hm (fun i => seq i.val)
    (fun _ _ he => Fin.ext (sm.injective he)) (fun i => (good i.val).1) (fun i => (good i.val).2)

/-- A product containing every prime through B except p. -/
theorem window (p B : ℕ) (hp : p.Prime) :
    ∃ w : ℕ, 0 < w ∧ ¬ p ∣ w ∧ ∀ q : ℕ, q.Prime → q ≤ B → q ≠ p → q ∣ w := by
  let s := (Finset.range (B+1)).filter fun q => Nat.Prime q ∧ q ≠ p
  refine ⟨s.prod id, Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.1.pos), ?_, ?_⟩
  · rw [Prime.dvd_finsetProd_iff hp.prime]
    rintro ⟨q, hq, hd⟩
    obtain ⟨_, hqp, hne⟩ := Finset.mem_filter.mp hq
    exact hne (((Nat.dvd_prime hqp).mp hd).resolve_left hp.ne_one).symm
  · intro q hq hle hne
    exact Finset.dvd_prod_of_mem id (show q ∈ s from
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hne⟩)

theorem evenHits : ∀ m : ℕ, 0 < m → Hit (2*m) := by
  apply exhaust Nat.prime_two
  intro B _ _
  obtain ⟨w, hw, hodd, hall⟩ := window 2 B Nat.prime_two
  obtain ⟨c, _, hc, hit⟩ := oddHit w hw
  refine ⟨c*w, hit, fun q hq hle => ⟨?_, fun hne => dvd_mul_of_dvd_right (hall q hq hle hne) _⟩⟩
  rintro hd rfl
  exact (Nat.prime_two.dvd_mul.mp hd).elim hc hodd

theorem allHits (n : ℕ) (hn : 1 ≤ n) : Hit n := by
  by_cases hn1 : n = 1
  · exact ⟨1, le_rfl, aone.trans hn1.symm⟩
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
  by_cases e : p = 2
  · exact e.symm ▸ evenHits m hm
  refine exhaust hp ?_ m hm
  intro B _ _
  obtain ⟨w, hw, hnd, hall⟩ := window p B hp
  refine ⟨2*w, evenHits w hw, fun q hq hle => ⟨?_, fun hne =>
    dvd_mul_of_dvd_right (hall q hq hle hne) _⟩⟩
  intro hd he
  subst q
  rcases hp.dvd_mul.mp hd with d | d
  · exact e (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hp.ne_one)
  · exact hnd d

end RadPerm

open RadPerm in
theorem OMA.solution : OMA.R_oeis_a364246_R1.H1 := by
  exact ⟨allHits, fun _ _ hi hj h => ainj kp hi hj h⟩
