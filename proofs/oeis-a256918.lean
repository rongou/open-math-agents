import OMAStatements.S_oeis_a256918

/-!
# A256918: repeated adjacent gcds in the greedy walk A257218

We prove the stronger assertion that *every* positive integer occurs exactly
twice as a gcd.  Long blocks following a large prime reproduce an auxiliary
walk with one initial charge to color 1. Comparing two nearby prime blocks
saturates the auxiliary colors. Bounded multiplicative branching then shows
that the auxiliary walk omits no positive integer.

The observation that an edge color is already a vertex also appears in
the reduction by para1lel (#258394). We give a self-contained proof here.
-/

/- Basic -/
section
namespace A256918

def extra (b d : ℕ) := if d = 1 then b else 0

def cnt (b : ℕ) (s : ℕ → ℕ) (n d : ℕ) : ℕ :=
  extra b d + ((Finset.range n).filter fun i => Nat.gcd (s i) (s (i+1)) = d).card

def Good (b : ℕ) (s : ℕ → ℕ) (n y : ℕ) : Prop :=
  0 < y ∧ (∀ i ≤ n, s i ≠ y) ∧ cnt b s n (Nat.gcd (s n) y) < 2

structure Walk (b : ℕ) where
  s : ℕ → ℕ
  small : b ≤ 1
  first : s 0 = 1
  step : ∀ n, IsLeast {y : ℕ | Good b s n y} (s (n+1))

namespace Walk
variable {b : ℕ} (W : Walk b)

def g (i : ℕ) := Nat.gcd (W.s i) (W.s (i+1))
def Occ (d : ℕ) : Prop := ∃ i, W.s i = d
def Full (d : ℕ) : Prop := ∃ n, cnt b W.s n d = 2
def Many (d : ℕ) : Prop := ∀ K : ℕ, ∃ i, K < W.s i ∧ d ∣ W.s i

theorem good (n : ℕ) : Good b W.s n (W.s (n+1)) := (W.step n).1

theorem least {n y : ℕ} (h : Good b W.s n y) : W.s (n+1) ≤ y := (W.step n).2 h

theorem pos (n : ℕ) : 0 < W.s n := by
  cases n with
  | zero => rw [W.first]; exact Nat.one_pos
  | succ n => exact (W.good n).1

theorem inj : Function.Injective W.s := by
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact False.elim ((W.good k).2.1 i (by omega) h)
  · exact h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact False.elim ((W.good k).2.1 j (by omega) h.symm)

theorem gpos (i : ℕ) : 0 < W.g i := Nat.gcd_pos_of_pos_left _ (W.pos i)
theorem dvdL (i : ℕ) : W.g i ∣ W.s i := Nat.gcd_dvd_left _ _
theorem dvdR (i : ℕ) : W.g i ∣ W.s (i+1) := Nat.gcd_dvd_right _ _

end Walk
end A256918
end

/- Facts -/
section
namespace A256918

theorem cnt_succ (b : ℕ) (s : ℕ → ℕ) (n d : ℕ) :
    cnt b s (n+1) d = cnt b s n d + if Nat.gcd (s n) (s (n+1)) = d then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  have hn : n ∉ (Finset.range n).filter (fun i => Nat.gcd (s i) (s (i+1)) = d) := by simp
  split
  · rw [Finset.card_insert_of_notMem hn, add_assoc]
  · simp

namespace Walk

variable {b : ℕ} (W : Walk b)

theorem cnt_mono {i j : ℕ} (h : i ≤ j) (d : ℕ) : cnt b W.s i d ≤ cnt b W.s j d := by
  unfold cnt
  exact Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_mono h))) _

theorem cap (n d : ℕ) : cnt b W.s n d ≤ 2 := by
  induction n with
  | zero =>
    have := W.small
    simp only [cnt, Finset.range_zero, Finset.filter_empty, Finset.card_empty, add_zero, extra]
    split <;> omega
  | succ n ih =>
    rw [cnt_succ]
    split
    · rename_i he
      have ht := (W.good n).2.2
      rw [he] at ht
      omega
    · omega

theorem lt_of_not_full {n d : ℕ} (h : ¬ W.Full d) : cnt b W.s n d < 2 :=
  lt_of_le_of_ne (W.cap n d) (fun e => h ⟨n,e⟩)

theorem lt_of_gcd {n y : ℕ} (h : Nat.gcd (W.s n) y = W.g n) :
    cnt b W.s n (Nat.gcd (W.s n) y) < 2 := by rw [h]; exact (W.good n).2.2

theorem full_edges {d : ℕ} (h : W.Full d) (he : extra b d = 0) :
    ∃ i j, i ≠ j ∧ W.g i = d ∧ W.g j = d := by
  obtain ⟨n,hn⟩ := h
  unfold cnt at hn
  rw [he, zero_add] at hn
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_eq (show 1 < (2:ℕ) by decide) hn.symm)
  exact ⟨i,j,hne,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩

theorem seen (n : ℕ) : ∃ i ≤ n+1, W.s i = W.g n := by
  by_contra h
  have good : Good b W.s n (W.g n) := by
    refine ⟨W.gpos n,fun i hi he => h ⟨i,by omega,he⟩,?_⟩
    rw [Nat.gcd_eq_right (W.dvdL n)]
    exact (W.good n).2.2
  have lo := W.least good
  have hi := Nat.le_of_dvd (W.pos (n+1)) (W.dvdR n)
  exact h ⟨n+1,le_rfl,le_antisymm lo hi⟩

theorem no_earlier {n d : ℕ} (hn : ∀ i ≤ n, W.s i ≠ d) : cnt b W.s n d = extra b d := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    obtain ⟨i,hi,he⟩ := W.seen n
    have hne : Nat.gcd (W.s n) (W.s (n+1)) ≠ d := fun h => hn i hi (he.trans h)
    rw [cnt_succ, if_neg hne, add_zero, ih (fun j hj => hn j (by omega))]

theorem last_color (d : ℕ) : ∃ N, ∀ i, N ≤ i → W.g i ≠ d := by
  by_cases h0 : ∃ i, W.g i = d
  · obtain ⟨i,hi⟩ := h0
    by_cases h1 : ∃ j, i < j ∧ W.g j = d
    · obtain ⟨j,hij,hj⟩ := h1
      refine ⟨j+1,?_⟩
      intro k hk hD
      have hci := cnt_succ b W.s i d
      have hcj := cnt_succ b W.s j d
      have hck := cnt_succ b W.s k d
      unfold g at hi hj hD
      rw [if_pos hi] at hci
      rw [if_pos hj] at hcj
      rw [if_pos hD] at hck
      have := W.cap (k+1) d
      have := W.cnt_mono (show i+1 ≤ j by omega) d
      have := W.cnt_mono hk d
      omega
    · exact ⟨i+1,fun j hj he => h1 ⟨j,hj,he⟩⟩
  · exact ⟨0,fun j _ he => h0 ⟨j,he⟩⟩

theorem eventually_g (K : ℕ) : ∃ N, ∀ i, N ≤ i → K < W.g i := by
  induction K with
  | zero => exact ⟨0,fun i _ => W.gpos i⟩
  | succ K ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := W.last_color (K+1)
    exact ⟨max n m,fun i hi => by
      have := hn i (by omega)
      have := hm i (by omega)
      omega⟩

theorem eventually_s (K : ℕ) : ∃ N, ∀ i, N ≤ i → K < W.s i := by
  obtain ⟨N,hN⟩ := W.eventually_g K
  exact ⟨N, fun i hi => lt_of_lt_of_le (hN i hi) (Nat.le_of_dvd (W.pos i) (W.dvdL i))⟩

theorem many_late {d : ℕ} (h : W.Many d) (N : ℕ) : ∃ i, N ≤ i ∧ d ∣ W.s i := by
  obtain ⟨i,hi,hd⟩ := h ((Finset.range N).sup W.s)
  refine ⟨i,?_,hd⟩
  exact le_of_not_gt fun hlt => hi.not_ge (Finset.le_sup (f := W.s) (Finset.mem_range.mpr hlt))

theorem full_of_many_bound {d y : ℕ} (h : W.Many d) (hy : 0 < y) (hne : ¬ W.Occ y)
    (hg : ∀ i, d ∣ W.s i → Nat.gcd (W.s i) y = d) : W.Full d := by
  by_contra hfull
  obtain ⟨N,hN⟩ := W.eventually_s y
  obtain ⟨i,hi,hdiv⟩ := W.many_late h N
  have hgood : Good b W.s i y := by
    refine ⟨hy, fun j _ h' => hne ⟨j,h'⟩,?_⟩
    rw [hg i hdiv]
    exact W.lt_of_not_full hfull
  exact (hN (i+1) (by omega)).not_ge (W.least hgood)

theorem occ_of_many {d : ℕ} (h : W.Many d) : W.Occ d := by
  by_contra hne
  obtain ⟨i,hi,hd⟩ := h 0
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hi
  obtain ⟨n,hn⟩ := W.full_of_many_bound h hpos hne (fun _ hd => Nat.gcd_eq_right hd)
  rw [W.no_earlier (fun j _ hj => hne ⟨j,hj⟩)] at hn
  have := W.small
  unfold extra at hn
  split at hn <;> omega

end Walk
end A256918
end

/- Separation -/
section
namespace A256918.Walk

structure Clear {b : ℕ} (W : Walk b) (K p u : ℕ) : Prop where
  big : K < p
  prime : p.Prime
  at_u : W.s u = p
  upos : 0 < u
  incoming : W.g (u-1) = p
  earlier : ∀ t : ℕ, t ≤ K → ∀ i < u, W.s i ≠ p*t
  forward : ∀ i t : ℕ, W.s i = p*t → t ≤ K → p ∣ W.s (i+1)

private theorem split_prime {p d t K : ℕ} (hp : p.Prime)
    (ht : 0 < t) (ht' : t ≤ K) (hd : K < d) (h : d ∣ p*t) : p ∣ d := by
  by_contra hn
  have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hn).symm
  have := Nat.le_of_dvd ht (hcop.dvd_of_dvd_mul_left h)
  omega

theorem big_clear {b : ℕ} (W : Walk b) (K : ℕ) :
    ∃ M, ∀ {p u : ℕ}, M < p → p.Prime → W.s u = p → W.Clear K p u := by
  obtain ⟨N,hN⟩ := W.eventually_g (K+1)
  let M := max K ((Finset.range (N+1)).sup W.s)
  have hMK : K ≤ M := le_max_left _ _
  have hM (i : ℕ) (hi : i ≤ N) : W.s i ≤ M :=
    le_trans (Finset.le_sup (f := W.s)
      (Finset.mem_range.mpr (by omega : i < N+1))) (le_max_right _ _)
  refine ⟨M, ?_⟩
  intro p u hMp hp hu
  have late : ∀ {i : ℕ}, p ∣ W.s i → N < i := by
    intro i hd
    by_contra hn
    have := hM i (by omega)
    have := Nat.le_of_dvd (W.pos i) hd
    omega
  have huN : N < u := late (hu.symm ▸ Nat.dvd_refl p)
  refine ⟨by omega, hp, hu, by omega, ?_, ?_, ?_⟩
  · have hdiv := W.dvdR (u-1)
    rw [show u-1+1 = u by omega, hu] at hdiv
    rcases hp.eq_one_or_self_of_dvd _ hdiv with h1|heq
    · have := hN (u-1) (by omega)
      omega
    · exact heq
  · intro t ht i hi he
    have hpdiv : p ∣ W.s i := he.symm ▸ Nat.dvd_mul_right p t
    have hpi := Nat.le_of_dvd (W.pos i) hpdiv
    have hiN := late hpdiv
    have ei : i-1+1 = i := by omega
    have hpos : 0 < t := Nat.pos_of_mul_pos_left (he ▸ W.pos i : 0 < p*t)
    have hd := W.dvdR (i-1)
    rw [ei, he] at hd
    have hprev : p ∣ W.s (i-1) :=
      Nat.dvd_trans (split_prime hp hpos ht
        (lt_trans (Nat.lt_succ_self K) (hN (i-1) (by omega))) hd) (W.dvdL _)
    have hn : ∀ j ≤ i-1, W.s j ≠ p := by
      intro j hj hjp
      have := W.inj (hjp.trans hu.symm)
      omega
    have hc := W.no_earlier hn
    have hgood : Good b W.s (i-1) p := by
      refine ⟨hp.pos, hn, ?_⟩
      rw [Nat.gcd_eq_right hprev, hc]
      simp [extra, hp.ne_one]
    have hle := W.least hgood
    rw [ei] at hle
    have := W.inj ((Nat.le_antisymm hle hpi).trans hu.symm)
    omega
  · intro i t he ht
    have hiN : N < i := late (by rw [he]; exact Nat.dvd_mul_right _ _)
    have hpos : 0 < t := Nat.pos_of_mul_pos_left (he ▸ W.pos i : 0 < p*t)
    have hd := W.dvdL i
    rw [he] at hd
    exact Nat.dvd_trans (split_prime hp hpos ht
      (lt_trans (Nat.lt_succ_self K) (hN i (by omega))) hd) (W.dvdR _)

end A256918.Walk
end

/- Copy -/
section
namespace A256918.Walk

variable {b : ℕ} {W : Walk b} {K p u : ℕ}

/-- At the start, the only already used color of the form p*d, d ≤ K, is p:
    the edge entering p is precisely the extra initial use in the auxiliary walk. -/
theorem Clear.start (C : W.Clear K p u) {d : ℕ} (hd : 0 < d) (hk : d ≤ K) :
    cnt b W.s u (p*d) = extra 1 d := by
  have hp := C.prime.one_lt
  have hpos := C.upos
  have h0 : cnt b W.s (u-1) (p*d) = extra b (p*d) :=
    W.no_earlier fun i hi => C.earlier d hk i (by omega)
  have h1 : Nat.gcd (W.s (u-1)) (W.s (u-1+1)) = p := C.incoming
  have h2 := cnt_succ b W.s (u-1) (p*d)
  rw [h1, h0, show u-1+1 = u by omega] at h2
  have hbig : 1 < p*d := lt_of_lt_of_le hp (Nat.le_mul_of_pos_right p hd)
  have hpd : p = p*d ↔ d = 1 := by
    constructor
    · intro he
      apply Nat.eq_of_mul_eq_mul_left C.prime.pos
      rw [mul_one, he.symm]
    · intro he; rw [he, mul_one]
  rw [h2]
  simp [extra, hbig.ne', hpd]

theorem Clear.count (C : W.Clear K p u) (B : Walk 1) (j : ℕ)
    (hist : ∀ i ≤ j, W.s (u+i) = p * B.s i) {d : ℕ} (hd : 0 < d) (hk : d ≤ K) :
    cnt b W.s (u+j) (p*d) = cnt 1 B.s j d := by
  induction j with
  | zero => simpa [cnt] using C.start hd hk
  | succ j ih =>
    rw [← Nat.add_assoc, cnt_succ, cnt_succ, ih (fun i hi => hist i (by omega))]
    have h : W.s (u+j+1) = p * B.s (j+1) := by
      rw [Nat.add_assoc]
      exact hist (j+1) le_rfl
    rw [h, hist j (by omega), Nat.gcd_mul_left]
    have hcancel (x : ℕ) : p*x = p*d ↔ x = d :=
      ⟨Nat.eq_of_mul_eq_mul_left C.prime.pos, congrArg (p * ·)⟩
    simp only [hcancel]

theorem Clear.good_iff (C : W.Clear K p u) (B : Walk 1) (j : ℕ)
    (hist : ∀ i ≤ j, W.s (u+i) = p * B.s i) {t : ℕ} (ht : 0 < t) (hk : t ≤ K) :
    Good b W.s (u+j) (p*t) ↔ Good 1 B.s j t := by
  have hp := C.prime.pos
  have fresh : (∀ i ≤ u+j, W.s i ≠ p*t) ↔ ∀ i ≤ j, B.s i ≠ t := by
    constructor
    · intro h i hi he
      apply h (u+i) (by omega)
      rw [hist i hi, he]
    · intro h i hi he
      by_cases hl : i < u
      · exact C.earlier t hk i hl he
      have hs := hist (i-u) (by omega)
      rw [show u+(i-u) = i by omega, he] at hs
      exact h (i-u) (by omega) (Nat.eq_of_mul_eq_mul_left hp hs.symm)
  unfold Good
  rw [fresh, hist _ le_rfl, Nat.gcd_mul_left, C.count B j hist
    (Nat.gcd_pos_of_pos_left _ (B.pos j))
    (le_trans (Nat.le_of_dvd ht (Nat.gcd_dvd_right _ _)) hk)]
  simp [ht, Nat.mul_pos hp ht]

/-- Reproduction of the auxiliary walk in a sufficiently large prime block. -/
theorem Clear.copy (C : W.Clear K p u) (B : Walk 1) (L : ℕ)
    (hb : ∀ j ≤ L, B.s j ≤ K) : ∀ j ≤ L, W.s (u+j) = p * B.s j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => simpa [B.first] using C.at_u
    | succ j =>
      have hprev : ∀ i ≤ j, W.s (u+i) = p * B.s i :=
        fun i hi => ih i (by omega) (by omega)
      have hgood := (C.good_iff B j hprev (B.pos _) (hb _ hj)).mpr (B.good j)
      have hle := W.least hgood
      obtain ⟨t, he⟩ := C.forward (u+j) (B.s j) (hprev _ le_rfl) (hb _ (by omega))
      have hpos := W.pos (u+j+1)
      rw [he] at hle hpos
      have ht := Nat.pos_of_mul_pos_left hpos
      have htk := (Nat.le_of_mul_le_mul_left hle C.prime.pos).trans (hb _ hj)
      have hw : Good b W.s (u+j) (p*t) := he ▸ W.good (u+j)
      have hmin := B.least ((C.good_iff B j hprev ht htk).mp hw)
      rw [← Nat.add_assoc, he]
      exact le_antisymm hle (Nat.mul_le_mul_left _ hmin)

theorem prefix_cap (B : Walk 1) (L : ℕ) : ∃ K, ∀ j ≤ L, B.s j ≤ K :=
  ⟨(Finset.range (L+1)).sup B.s,fun _ hi => Finset.le_sup
    (f := B.s) (Finset.mem_range.mpr (by omega))⟩

end A256918.Walk
end

/- Saturation -/
section
namespace A256918.Walk

variable {b : ℕ} (W : Walk b) (B : Walk 1)

/-- Every auxiliary vertex has unbounded multiples in any walk containing all primes. -/
theorem many_of_occ (hprime : ∀ {p : ℕ}, p.Prime → W.Occ p)
    {d : ℕ} (hd : B.Occ d) : W.Many d := by
  obtain ⟨j, rfl⟩ := hd
  obtain ⟨K, hk⟩ := B.prefix_cap j
  obtain ⟨M, hm⟩ := W.big_clear K
  intro N
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (M+N+1)
  obtain ⟨u, hu⟩ := hprime hp'
  have hc := hm (by omega : M < p) hp' hu
  refine ⟨u+j, ?_, ?_⟩
  · rw [hc.copy B j hk j le_rfl]
    exact lt_of_lt_of_le (by omega : N < p) (Nat.le_mul_of_pos_right _ (B.pos j))
  · rw [hc.copy B j hk j le_rfl]
    exact Nat.dvd_mul_left _ _

private theorem distinct_blocks {p q m K : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hK : K < q) (hm : 0 < m) (hm' : m ≤ K) : ¬ q ∣ p*m := by
  intro h
  rcases hq.dvd_or_dvd h with hd | hd
  · rcases hp.eq_one_or_self_of_dvd _ hd with he | he
    · exact hq.ne_one he
    · exact hne he.symm
  · have := Nat.le_of_dvd hm hd
    omega

/-- Compare a fixed edge of the *earlier* block with the unused small multiples
    of the later prime. The ordering of the two prime values is immaterial. -/
private theorem force_edge {K p q u v j d : ℕ}
    (hp : W.Clear K p u) (hq : W.Clear K q v)
    (hne : p ≠ q) (ht : u < v) (hs : q ≤ 2*p)
    (hk : ∀ i ≤ j+1, B.s i ≤ K)
    (hd : 0 < d) (hdiv : d ∣ B.s j) (hnext : 2*d < B.s (j+1)) : W.Full d := by
  have copy := hp.copy B (j+1) hk
  have notdiv (i : ℕ) (hi : i ≤ j+1) : ¬ q ∣ W.s (u+i) := by
    rw [copy i hi]
    exact distinct_blocks hp.prime hq.prime hne hq.big (B.pos i) (hk i hi)
  have before : u+j < v := by
    by_contra! hv
    have h := notdiv (v-u) (by omega)
    rw [show u+(v-u) = v by omega, hq.at_u] at h
    exact h (dvd_refl q)
  have old : d ∣ W.s (u+j) := by
    rw [copy j (by omega)]
    exact Nat.dvd_trans hdiv (Nat.dvd_mul_left _ _)
  have hg : Nat.gcd (W.s (u+j)) (q*d) = d := by
    have hc := (hq.prime.coprime_iff_not_dvd.mpr (notdiv j (by omega))).symm
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one hc.gcd_eq_one, Nat.gcd_eq_right old]
  by_contra hfull
  have hdk := (Nat.le_of_dvd (B.pos j) hdiv).trans (hk j (by omega))
  have good : Good b W.s (u+j) (q*d) := by
    refine ⟨Nat.mul_pos hq.prime.pos hd, fun i hi => hq.earlier d hdk i (by omega), ?_⟩
    rw [hg]
    exact W.lt_of_not_full hfull
  have hle := W.least good
  rw [Nat.add_assoc, copy (j+1) le_rfl] at hle
  have hlt := Nat.mul_lt_mul_of_pos_left hnext hp.prime.pos
  have hb := Nat.mul_le_mul_right d hs
  rw [Nat.mul_comm 2 p, Nat.mul_assoc] at hb
  exact hlt.not_ge (hle.trans hb)

/-- If a multiple of d in B has a sufficiently large successor, then d must
    already be saturated in W by the first of two nearby prime copies. -/
theorem full_of_edge (hprime : ∀ {p : ℕ}, p.Prime → W.Occ p)
    {d j : ℕ} (hd : 0 < d) (hdiv : d ∣ B.s j)
    (hnext : 2*d < B.s (j+1)) : W.Full d := by
  obtain ⟨K,hk⟩ := B.prefix_cap (j+1)
  obtain ⟨M,hm⟩ := W.big_clear K
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (M+1)
  obtain ⟨q,hqr,hpq,hs⟩ := Nat.exists_prime_lt_and_le_two_mul p hpr.ne_zero
  obtain ⟨u,hu⟩ := hprime hpr
  obtain ⟨v,hv⟩ := hprime hqr
  have cp := hm (by omega : M < p) hpr hu
  have cq := hm (by omega : M < q) hqr hv
  rcases lt_trichotomy u v with h|h|h
  · exact W.force_edge B cp cq hpq.ne h hs hk hd hdiv hnext
  · subst v; omega
  · exact W.force_edge B cq cp hpq.ne' h (by omega) hk hd hdiv hnext

theorem full_of_aux (hW : ∀ {p : ℕ}, p.Prime → W.Occ p)
    (hB : ∀ {p : ℕ}, p.Prime → B.Occ p)
    {d : ℕ} (hd : B.Occ d) : W.Full d := by
  have hpos : 0 < d := by obtain ⟨i,rfl⟩ := hd; exact B.pos i
  obtain ⟨N,hN⟩ := B.eventually_s (2*d)
  obtain ⟨i, hi, hdiv⟩ := B.many_late (B.many_of_occ B hB hd) N
  exact W.full_of_edge B hW hpos hdiv (hN (i+1) (by omega))

end A256918.Walk
end

/- Smooth -/
section
namespace A256918

theorem gcd_times_prime {d x p : ℕ} (hp : p.Prime) (hd : d ∣ x)
    (hn : ¬ d*p ∣ x) : Nat.gcd x (d*p) = d := by
  obtain ⟨t, rfl⟩ := hd
  have ht : ¬p ∣ t := fun h => hn (Nat.mul_dvd_mul_left d h)
  have he : Nat.gcd t p = 1 := (hp.coprime_iff_not_dvd.mpr ht).symm.gcd_eq_one
  rw [Nat.gcd_mul_left, he, mul_one]

end A256918
end

/- Capacity -/
section
namespace A256918.Walk

private theorem capacity_gap (k : ℕ) (hk : 0 < k) :
    (4^k + 1)^k < (2 : ℕ)^(4^k) := by
  have aux (r : ℕ) (hr : 0 < r) : (2*r+1)*r < 4^r := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases h : r = 0
      · subst r; decide
      rw [pow_succ]
      have hpos : 0 < r := by omega
      have := ih hpos
      nlinarith [Nat.le_mul_self r]
  have hbase : 4^k + 1 ≤ (2:ℕ)^(2*k+1) := by
    rw [pow_succ, pow_mul]
    change 4^k + 1 ≤ (4:ℕ)^k * 2
    have : 0 < (4:ℕ)^k := Nat.pow_pos (by decide)
    omega
  calc
    _ ≤ ((2:ℕ)^(2*k+1))^k := Nat.pow_le_pow_left hbase k
    _ = (2:ℕ)^((2*k+1)*k) := (pow_mul _ _ _).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (aux k hk)

private def boxLabel (d p h : ℕ) (c : Fin (p+1) → Fin (h+1)) : ℕ :=
  d * ∏ i : Fin (p+1), i.val ^ (c i).val

private theorem boxLabel_step (d p h : ℕ) (c : Fin (p+1) → Fin (h+1))
    (t : ℕ) (ht : t ≤ p) : ∃ c', boxLabel d p (h+1) c' = boxLabel d p h c * t := by
  let j : Fin (p+1) := ⟨t, by omega⟩
  let c' : Fin (p+1) → Fin (h+1+1) := fun i =>
    ⟨(c i).val + (if i = j then 1 else 0), by have := (c i).isLt; split <;> omega⟩
  refine ⟨c', ?_⟩
  have eq : ∀ i : Fin (p+1), i.val ^ (c' i).val = i.val ^ (c i).val * (if i = j then i.val else 1) := by
    intro i
    simp only [c', pow_add]
    split <;> simp
  unfold boxLabel
  simp_rw [eq]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ j), ← mul_assoc]

/-- Each color in P would generate two distinct children at a bounded multiplicative
    distance. Even with a loop at the root, each level doubles, which is impossible:
    the children are encoded by the multiplicities of the bounded factors. -/
theorem no_tree {b : ℕ} (W : Walk b) (P : ℕ → Prop) (p : ℕ)
    (hne : ∃ d, P d) (hfull : ∀ d, P d → W.Full d ∧ 1 < d)
    (hstep : ∀ i, P (W.g i) → P (W.s (i+1)) ∧ ∃ t ≤ p, W.s (i+1) = W.g i * t) : False := by
  classical
  obtain ⟨d,hd⟩ := hne
  have branches (a : ℕ) : ∃ f : Bool → ℕ, P a →
      Function.Injective f ∧ ∀ j, W.g (f j) = a := by
    by_cases ha : P a
    · obtain ⟨hf,h1⟩ := hfull a ha
      obtain ⟨u,v,hu,hv,hw⟩ := W.full_edges hf (by simp [extra, show a ≠ 1 by omega])
      refine ⟨(fun j => if j then u else v), fun _ => ⟨?_,?_⟩⟩
      · intro i j; cases i <;> cases j <;> simp [hu, Ne.symm hu]
      · intro j; cases j <;> simp [hv,hw]
    · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
  let f := fun a => (branches a).choose
  have hf : ∀ a, P a → Function.Injective (f a) ∧ ∀ j, W.g (f a j) = a :=
    fun a => (branches a).choose_spec
  let level := fun h => (Finset.univ.image (boxLabel d p h)).filter P
  let next := fun z : ℕ × Bool => W.s (f z.1 z.2 + 1)
  have grow (h : ℕ) : (level h).card * 2 ≤ (level (h+1)).card := by
    have hi : (level h ×ˢ (Finset.univ : Finset Bool)).card ≤ (level (h+1)).card := by
      apply Finset.card_le_card_of_injOn next
      · rintro ⟨a,j⟩ hz
        obtain ⟨hc,ha⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hz).1
        obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hc
        have he := (hf a ha).2 j
        obtain ⟨hP,t,ht,ht'⟩ := hstep (f a j) (he.symm ▸ ha)
        obtain ⟨c',hc'⟩ := boxLabel_step d p h c t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨c',Finset.mem_univ c', by change _ = W.s (f a j + 1); rw [hc',hc,ht',he]⟩,hP⟩
      · rintro ⟨a,i⟩ ha ⟨a',j⟩ ha' hE
        have hu := hf a (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
        have hv := hf a' (Finset.mem_filter.mp (Finset.mem_product.mp ha').1).2
        have he : f a i = f a' j := Nat.succ.inj (W.inj hE)
        have haa : a = a' := (hu.2 i).symm.trans ((congrArg W.g he).trans (hv.2 j))
        subst a'
        rw [hu.1 he]
    simpa using hi
  have big (h : ℕ) : 2^h ≤ (level h).card := by
    induction h with
    | zero =>
      rw [pow_zero]
      apply Finset.card_pos.mpr
      refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨fun _ => 0, Finset.mem_univ _, ?_⟩, hd⟩⟩
      simp [boxLabel]
    | succ h ih =>
      rw [pow_succ]
      exact le_trans (Nat.mul_le_mul_right 2 ih) (grow h)
  have small (h : ℕ) : 2^h ≤ (h+1)^(p+1) := by
    calc
      _ ≤ (level h).card := big h
      _ ≤ (Finset.univ.image (boxLabel d p h)).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin (p+1) → Fin (h+1))).card := Finset.card_image_le
      _ = _ := by simp
  exact (capacity_gap (p+1) (by omega)).not_ge (small _)

end A256918.Walk
end

/- Primes -/
section
namespace A256918.Walk
variable {b : ℕ} (W : Walk b)

private theorem dickson_large {B : ℕ}
    (hbound : ∀ i q : ℕ, q.Prime → q ∣ W.s i → q ≤ B) :
    ∃ L, ∀ i, L < W.s i → W.Many (W.s i) := by
  by_contra h
  have hh : ∀ K, ∃ i, K < W.s i ∧ ¬ W.Many (W.s i) := by
    intro K
    by_contra hb
    exact h ⟨K, fun i hi => by
      by_contra hw
      exact hb ⟨i,hi,hw⟩⟩
  let f := fun K => (hh K).choose
  have hf (K : ℕ) : K < W.s (f K) ∧ ¬ W.Many (W.s (f K)) := (hh K).choose_spec
  let a : ℕ → Fin (B+1) → ℕ := fun j q => (W.s (f j)).factorization q.val
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq a
  apply (hf (g 0)).2
  intro K
  refine ⟨f (g K), lt_of_le_of_lt (g.strictMono.id_le K) (hf _).1, ?_⟩
  refine (Nat.factorization_le_iff_dvd (W.pos _).ne' (W.pos _).ne').mp ?_
  rw [Finsupp.le_def]
  intro q
  by_cases hq : q ≤ B
  · exact hg 0 K (Nat.zero_le _) ⟨q, Nat.lt_succ_of_le hq⟩
  · by_cases hp : q.Prime
    · have hn : ¬q ∣ W.s (f (g 0)) := fun hd => hq (hbound _ _ hp hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hn]
      exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

private theorem finite_support {p N : ℕ}
    (hN : ∀ i, N ≤ i → W.s (i+1) ≤ W.g i * p) :
    ∃ B, ∀ i q : ℕ, q.Prime → q ∣ W.s i → q ≤ B := by
  let B := max p ((Finset.range (N+1)).sup W.s)
  have hp : p ≤ B := le_max_left _ _
  have hB (i : ℕ) (hi : i ≤ N) : W.s i ≤ B :=
    (Finset.le_sup (f := W.s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_max_right _ _)
  refine ⟨B, ?_⟩
  intro i
  induction i with
  | zero => exact fun q _ hd => (Nat.le_of_dvd (W.pos _) hd).trans (hB 0 (Nat.zero_le _))
  | succ i ih =>
    intro q hq hd
    by_cases hi : i < N
    · exact (Nat.le_of_dvd (W.pos _) hd).trans (hB _ (by omega))
    obtain ⟨t, ht⟩ := W.dvdR i
    have hb := hN i (by omega)
    rw [ht] at hd hb
    rcases hq.dvd_or_dvd hd with hg | hqt
    · exact ih q hq (dvd_trans hg (W.dvdL i))
    · have ht0 : 0 < t := by
        have hpos := W.pos (i+1)
        rw [ht] at hpos
        by_contra h
        rw [show t = 0 by omega, mul_zero] at hpos
        omega
      exact (Nat.le_of_dvd ht0 hqt).trans ((Nat.le_of_mul_le_mul_left hb (W.gpos _)).trans hp)

theorem prime_many {p : ℕ} (hp : p.Prime) : W.Many p := by
  by_contra hn
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, p ∣ W.s i → W.s i ≤ K := by
    by_contra hb
    apply hn
    intro K
    by_contra hx
    exact hb ⟨K, fun i hi => le_of_not_gt fun h => hx ⟨i,h,hi⟩⟩
  have miss {d : ℕ} (hd : K < d) : ∀ i, ¬ d*p ∣ W.s i := by
    intro i h
    have hlo : d ≤ W.s i := Nat.le_of_dvd (W.pos i) (dvd_trans (dvd_mul_right d p) h)
    exact hd.not_ge (hlo.trans (hK i (dvd_trans (dvd_mul_left p d) h)))
  have bound : ∀ i, K < W.g i → W.s (i+1) ≤ W.g i * p := by
    intro i hi
    apply W.least
    refine ⟨Nat.mul_pos (W.gpos i) hp.pos, ?_, W.lt_of_gcd
      (gcd_times_prime hp (W.dvdL i) (miss hi i))⟩
    intro j _ he
    exact miss hi j (dvd_of_eq he.symm)
  obtain ⟨N,hN⟩ := W.eventually_g K
  obtain ⟨B,hB⟩ := W.finite_support (p := p) (N := N) (fun i hi => bound i (hN i hi))
  obtain ⟨L,hL⟩ := W.dickson_large hB
  let P : ℕ → Prop := fun d => W.Occ d ∧ K < d ∧ L < d ∧ 1 < d
  apply W.no_tree P p
  · obtain ⟨M,hM⟩ := W.eventually_s (max K (max L 1))
    have := hM M le_rfl
    exact ⟨W.s M, ⟨M,rfl⟩, by omega, by omega, by omega⟩
  · rintro d ⟨⟨i,rfl⟩,hK',hL',h1⟩
    refine ⟨W.full_of_many_bound (hL i hL') (Nat.mul_pos (W.pos i) hp.pos) ?_ ?_, h1⟩
    · rintro ⟨j,hj⟩
      exact miss hK' j (dvd_of_eq hj.symm)
    · exact fun j hj => gcd_times_prime hp hj (miss hK' j)
  · rintro i ⟨_,hi,hl,h1⟩
    have hc := Nat.le_of_dvd (W.pos _) (W.dvdR i)
    refine ⟨⟨⟨i+1,rfl⟩,hi.trans_le hc,hl.trans_le hc,h1.trans_le hc⟩,?_⟩
    obtain ⟨t,ht⟩ := W.dvdR i
    have hb := bound i hi
    rw [ht] at hb
    exact ⟨t, Nat.le_of_mul_le_mul_left hb (W.gpos i), ht⟩

theorem prime_occ {p : ℕ} (hp : p.Prime) : W.Occ p :=
  W.occ_of_many (W.prime_many hp)

end A256918.Walk
end

/- Complete -/
section
namespace A256918.Walk

/-- If one positive integer had only finitely many multiples among the vertices,
    let s*p be the least such, p prime. At every sufficiently large multiple d of s
    the unused candidate d*p bounds both children, contradicting no_tree. -/
theorem complete (B : Walk 1) (hfull : ∀ {d : ℕ}, B.Occ d → B.Full d) :
    ∀ d : ℕ, 0 < d → B.Occ d := by
  have extend {s p : ℕ} (hs : B.Many s) (hp : p.Prime) : B.Many (s*p) := by
    by_contra h
    obtain ⟨K,hK⟩ := not_forall.mp h
    let P := fun d => B.Occ d ∧ K < d ∧ 1 < d ∧ s ∣ d
    obtain ⟨n,hn,hd⟩ := hs (K + 1)
    have hne : ∃ d, P d := ⟨B.s n, ⟨n,rfl⟩, by omega, by omega, hd⟩
    refine B.no_tree P p hne (fun _ ha => ⟨hfull ha.1, ha.2.2.1⟩) ?_
    intro i hi
    obtain ⟨_,hgt,h1,hdiv⟩ := hi
    have hx : K < B.s i := lt_of_lt_of_le hgt (Nat.le_of_dvd (B.pos i) (B.dvdL i))
    have hy : B.g i ≤ B.s (i+1) := Nat.le_of_dvd (B.pos _) (B.dvdR i)
    have hz : K < B.g i * p := lt_of_lt_of_le hgt (Nat.le_mul_of_pos_right _ hp.pos)
    have hsp : s*p ∣ B.g i * p := Nat.mul_dvd_mul_right hdiv p
    have hc : Nat.gcd (B.s i) (B.g i * p) = B.g i :=
      gcd_times_prime hp (B.dvdL i) (fun he => hK ⟨i,hx,dvd_trans hsp he⟩)
    have hl : B.s (i+1) ≤ B.g i * p := by
      refine B.least ⟨by omega, ?_, B.lt_of_gcd hc⟩
      intro j _ he
      exact hK ⟨j,he.symm ▸ hz,he.symm ▸ hsp⟩
    refine ⟨⟨⟨i+1,rfl⟩, by omega, by omega, dvd_trans hdiv (B.dvdR i)⟩,?_⟩
    obtain ⟨t,ht⟩ := B.dvdR i
    rw [ht] at hl
    exact ⟨t,Nat.le_of_mul_le_mul_left hl (B.gpos i),ht⟩
  have allMany (d : ℕ) (hd : 0 < d) : B.Many d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases h1 : d = 1
      · subst d
        intro K
        obtain ⟨n,hn⟩ := B.eventually_s K
        exact ⟨n,hn n le_rfl,one_dvd _⟩
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
      have hp' : 0 < d/p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
      have hm := extend (ih (d/p) (Nat.div_lt_self hd hp.one_lt) hp') hp
      rwa [Nat.div_mul_cancel hpd] at hm
  exact fun d hd => B.occ_of_many (allMany d hd)

end A256918.Walk
end

/- Exist -/
section
/-! Extension of any legal finite prefix, including the auxiliary walk with
one precharged use of the color 1. -/

namespace A256918
namespace Construct

open Finset

theorem good_congr {b n : ℕ} {s t : ℕ → ℕ} (hst : ∀ i ≤ n, s i = t i) (y : ℕ) :
    Good b s n y ↔ Good b t n y := by
  have fresh : (∀ i ≤ n, s i ≠ y) ↔ (∀ i ≤ n, t i ≠ y) := by
    constructor
    · intro h i hi
      rw [← hst i hi]
      exact h i hi
    · intro h i hi
      rw [hst i hi]
      exact h i hi
  have count (d : ℕ) : cnt b s n d = cnt b t n d := by
    have eq : ((range n).filter fun i => Nat.gcd (s i) (s (i+1)) = d) =
        ((range n).filter fun i => Nat.gcd (t i) (t (i+1)) = d) := by
      apply filter_congr
      intro i hi
      rw [mem_range] at hi
      rw [hst i hi.le, hst (i+1) hi]
    unfold cnt
    rw [eq]
  unfold Good
  rw [fresh, hst n le_rfl, count]

theorem spare {b n : ℕ} {s : ℕ → ℕ} (hb : b ≤ 1) (h0 : s 0 = 1)
    (hs : ∀ i < n, IsLeast {y | Good b s i y} (s (i+1))) :
    0 < s n ∧ cnt b s n (s n) < 2 := by
  cases n with
  | zero => simp [cnt, extra, h0]; omega
  | succ k =>
    have last : Good b s k (s (k+1)) := (hs k (by omega)).1
    refine ⟨last.1, ?_⟩
    have hne : s (k+1) ≠ 1 := by
      intro he
      exact last.2.1 0 (by omega) (h0.trans he.symm)
    have prev (i : ℕ) (hi : i < k+1)
        (hg : Nat.gcd (s i) (s (i+1)) = s (k+1)) : i = k := by
      by_contra ne
      have prior : Good b s i (s (i+1)) := (hs i hi).1
      have hd : s (k+1) ∣ s i := by rw [← hg]; exact Nat.gcd_dvd_left _ _
      have hd' : s (k+1) ∣ s (i+1) := by rw [← hg]; exact Nat.gcd_dvd_right _ _
      have legal : Good b s i (s (k+1)) := by
        refine ⟨last.1, fun j hj => last.2.1 j (by omega), ?_⟩
        rw [Nat.gcd_eq_right hd, ← hg]
        exact prior.2.2
      have he := le_antisymm ((hs i hi).2 legal) (Nat.le_of_dvd prior.1 hd')
      exact last.2.1 (i+1) (by omega) he
    rw [cnt, extra, if_neg hne, Nat.zero_add]
    apply Nat.lt_succ_of_le
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_filter, mem_range] at hi hj
    exact (prev i hi.1 hi.2).trans (prev j hj.1 hj.2).symm

theorem extend {b n : ℕ} {s : ℕ → ℕ} (hb : b ≤ 1) (h0 : s 0 = 1)
    (hs : ∀ i < n, IsLeast {y | Good b s i y} (s (i+1))) :
    {y | Good b s n y}.Nonempty := by
  obtain ⟨pos, room⟩ := spare hb h0 hs
  let m := (range (n+1)).sup s + 1
  refine ⟨s n * m, Nat.mul_pos pos (Nat.succ_pos _), ?_, ?_⟩
  · intro i hi
    have hi' : s i < m := Nat.lt_succ_of_le (Finset.le_sup (f:=s) (mem_range.mpr (by omega)))
    exact (hi'.trans_le (Nat.le_mul_of_pos_left m pos)).ne
  · rw [Nat.gcd_eq_left (dvd_mul_right _ _)]
    exact room

noncomputable def snapshot (b : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | n+1 => fun i => if i ≤ n then snapshot b n i else sInf {y | Good b (snapshot b n) n y}

noncomputable def seq (b n : ℕ) : ℕ := snapshot b n n

theorem agrees (b n i : ℕ) (h : i ≤ n) : snapshot b n i = seq b i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih => simp only [snapshot, if_pos hj, ih]

theorem step (b : ℕ) (hb : b ≤ 1) (n : ℕ) :
    IsLeast {y | Good b (seq b) n y} (seq b (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := extend (b:=b) (n:=n) (s:=seq b) hb rfl ih
    have eq : {y | Good b (snapshot b n) n y} = {y | Good b (seq b) n y} := by
      ext y
      exact good_congr (agrees b n) y
    have value : seq b (n+1) = sInf {y | Good b (seq b) n y} := by
      change snapshot b (n+1) (n+1) = _
      simp only [snapshot, if_neg (by omega : ¬ (n+1 ≤ n)), eq]
    rw [value]
    refine ⟨Nat.sInf_mem hn, ?_⟩
    intro a ha
    exact Nat.sInf_le ha

end Construct

theorem exists_walk (b : ℕ) (hb : b ≤ 1) : Nonempty (Walk b) :=
  ⟨⟨Construct.seq b, hb, rfl, Construct.step b hb⟩⟩

theorem exists_one : Nonempty (Walk 1) := exists_walk 1 le_rfl

end A256918
end

/- Statement -/
section
namespace OMA.S_oeis_a256918

def Goal : Prop := ∀ s : ℕ → ℕ, IsA257218 s →
    ∀ n, 1 ≤ n → ∃ m, 1 ≤ m ∧ m ≠ n ∧ g s m = g s n

end OMA.S_oeis_a256918
end

/- Bridge -/
section
namespace A256918
open OMA.S_oeis_a256918 Finset

theorem count_shift (s : ℕ → ℕ) (n d : ℕ) :
    cnt 0 (fun i => s (i+1)) n d = gcdCount s (n+2) d := by
  rw [cnt, show extra 0 d = 0 by simp [extra], Nat.zero_add, gcdCount]
  refine card_bij' (fun i _ => i+2) (fun j _ => j-2) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show i+2-1 = i+1 by omega]
    exact h
  · intro j hj
    obtain ⟨hj, h⟩ := mem_filter.mp hj
    rw [mem_Icc] at hj
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [show j-2+1+1 = j by omega, show j-2+1 = j-1 by omega]
    exact h
  · intro i _
    omega
  · intro j hj
    have := (mem_Icc.mp (mem_filter.mp hj).1).1
    omega

theorem good_shift (s : ℕ → ℕ) (n y : ℕ) :
    Good 0 (fun i => s (i+1)) n y ↔ Admissible s (n+2) y := by
  have fresh : (∀ i ≤ n, s (i+1) ≠ y) ↔ (∀ j ∈ Icc 1 (n+2-1), s j ≠ y) := by
    constructor
    · intro h j hj
      rw [mem_Icc] at hj
      have ht := h (j-1) (by omega)
      rwa [Nat.sub_add_cancel hj.1] at ht
    · intro h i hi
      exact h _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  unfold Good Admissible
  rw [fresh, count_shift, show n+2-1 = n+1 by omega]

def fromOfficial {s : ℕ → ℕ} (hs : IsA257218 s) : Walk 0 where
  s i := s (i+1)
  first := hs.1
  small := Nat.zero_le _
  step n := by
    have hchoose := hs.2 (n+2) (by omega)
    refine ⟨(good_shift s n _).mpr hchoose.1, ?_⟩
    intro y hy
    exact hchoose.2 ((good_shift s n y).mp hy)

theorem of_all (h : ∀ W : Walk 0, ∀ d : ℕ, 0 < d → W.Full d) : Goal := by
  intro s hs n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let W := fromOfficial hs
  obtain ⟨a,b,ne,ha,hb⟩ := W.full_edges (h W (W.g i) (W.gpos i)) (by simp [extra])
  by_cases e : a = i
  · exact ⟨b+1, by omega, by omega, hb⟩
  · exact ⟨a+1, by omega, by omega, ha⟩

end A256918
end

/- Solution -/
section
namespace A256918

theorem all_full (W : Walk 0) (d : ℕ) (hd : 0 < d) : W.Full d := by
  obtain ⟨B⟩ := exists_one
  have hB : ∀ {x : ℕ}, B.Occ x → B.Full x :=
    fun {_} hx => B.full_of_aux B (fun hp => B.prime_occ hp) (fun hp => B.prime_occ hp) hx
  exact W.full_of_aux B (fun hp => W.prime_occ hp) (fun hp => B.prime_occ hp)
    (B.complete hB d hd)

theorem goal : OMA.S_oeis_a256918.Goal := of_all all_full

end A256918
end

theorem OMA.solution : type_of% @OMA.S_oeis_a256918.main :=
  A256918.goal
