import OMAStatements.S_oeis_a395533

/-!
A counterexample at the transition from exact runs of length 13 to length 14.
There is a 14-run at 5591723860. Every smaller potential start for a 13-run
is excluded by arithmetic certificates. The finite search uses convolutions
of squares and five-bit digits. A digit-sum check rules out lost carries.
All proposed masks are rechecked by the kernel.
-/
namespace SRS
open OMA.S_oeis_a395533

theorem rowLen_criterion {n d : ℕ} :
    d ≤ rowLen n ↔ d * (d + 1) ≤ 2 * n := by
  have h : 1 ≤ Nat.sqrt (8*n+1) := by rw [Nat.le_sqrt]; omega
  have he : d ≤ rowLen n ↔ 2*d+1 ≤ Nat.sqrt (8*n+1) := by
    unfold rowLen
    omega
  rw [he, Nat.le_sqrt]
  constructor <;> intro h1 <;> nlinarith

theorem rowLen_pair {n d r : ℕ} (hd : 0 < d) (he : d*r = 2*n) :
    d ≤ rowLen n ↔ d < r := by
  rw [rowLen_criterion, ← he]
  constructor
  · intro h; exact Nat.le_of_mul_le_mul_left h hd
  · intro h; exact Nat.mul_le_mul_left d h

def oddSmall (n : ℕ) := (Finset.Icc 1 (rowLen n)).filter fun j => j % 2 = 1 ∧ j ∣ n
def evenSmall (n : ℕ) := (Finset.Icc 1 (rowLen n)).filter fun j => j % 2 ≠ 1 ∧ j ∣ n - j/2

theorem eval_term (n j : ℕ) :
    (-1 : ℤ) ^ (j + 1) * A237048 n j =
      (if j % 2 = 1 ∧ j ∣ n then (1 : ℤ) else 0) -
        (if j % 2 ≠ 1 ∧ j ∣ n - j/2 then (1 : ℤ) else 0) := by
  by_cases h : j % 2 = 1
  · have he : Even (j + 1) := Nat.even_iff.mpr (by omega)
    simp [A237048, h, he.neg_one_pow]
  · have ho : Odd (j + 1) := Nat.odd_iff.mpr (by omega)
    simp [A237048, h, ho.neg_one_pow]
    split <;> simp

theorem t_counts (n : ℕ) :
    T n (rowLen n) = ((oddSmall n).card : ℤ) - ((evenSmall n).card : ℤ) := by
  unfold T oddSmall evenSmall
  simp only [eval_term, Finset.sum_sub_distrib, Finset.sum_boole]

theorem odd_dvd_decomp {k m u : ℕ} (hu : Odd u) (h : u ∣ 2^k*m) : u ∣ m := by
  exact (hu.coprime_two_right.pow_right k).dvd_of_dvd_mul_left h

theorem even_hit {n v u k : ℕ} (hu : Odd u) (h : n = 2^k*u*v) :
    2 * 2^k * v ∣ n - 2 * 2^k * v / 2 := by
  obtain ⟨t, rfl⟩ := hu
  have hh : 2 * 2^k * v / 2 = 2^k * v := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hh]
  refine ⟨t, ?_⟩
  have h1 : n = 2 * 2^k * v * t + 2^k * v := by rw [h]; ring
  omega

theorem oddSmall_factors {n k m v : ℕ} (hm : Odd m) (hn : n = 2^k*m)
    (hv : v ∈ oddSmall n) : ∃ u, Odd u ∧ n = 2^k*u*v := by
  obtain ⟨-, hvo, hvd⟩ := Finset.mem_filter.mp hv
  rw [hn] at hvd
  obtain ⟨u, hu⟩ := odd_dvd_decomp (Nat.odd_iff.mpr hvo) hvd
  rw [hu] at hm
  exact ⟨u, (Nat.odd_mul.mp hm).2, by rw [hn, hu]; ring⟩

theorem evenSmall_lift {n k m j : ℕ} (hm : Odd m) (hn : n = 2^k*m)
    (hj : j ∈ evenSmall n) : ∃ v ∈ oddSmall n, 2*2^k*v = j := by
  obtain ⟨hjL, hpar, t, ht⟩ := Finset.mem_filter.mp hj
  obtain ⟨hpos, hrow⟩ := Finset.mem_Icc.mp hjL
  have hshort : j/2 ≤ n := by
    have h1 := rowLen_criterion.mp hrow
    nlinarith [Nat.div_mul_le_self j 2]
  have jj : j/2 + j/2 = j := by omega
  have he : n = (2*t+1)*(j/2) := by
    calc
      n = n - j/2 + j/2 := (Nat.sub_add_cancel hshort).symm
      _ = (j/2+j/2)*t + j/2 := by rw [ht, jj]
      _ = (2*t+1)*(j/2) := by ring
  have hou : Odd (2*t+1) := ⟨t,rfl⟩
  have hd : 2*t+1 ∣ 2^k*m := ⟨j/2, by rw [← hn, he]⟩
  obtain ⟨v, hv⟩ := odd_dvd_decomp hou hd
  have heq : 2^k*v = j/2 := by
    apply Nat.eq_of_mul_eq_mul_left hou.pos
    rw [← he, hn, hv]
    ring
  have heq' : 2*2^k*v = j := by rw [Nat.mul_assoc, heq]; omega
  have hvodd := (Nat.odd_mul.mp (hv ▸ hm : Odd ((2*t+1)*v))).2
  refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hvodd.pos, ?_⟩,
    Nat.odd_iff.mp hvodd, ⟨2^k*(2*t+1), by rw [hn, hv]; ring⟩⟩, heq'⟩
  have hpow : 1 ≤ 2^k := Nat.two_pow_pos k
  nlinarith

theorem even_count {n k m : ℕ} (hm : Odd m) (hn : n = 2^k*m) :
    ((oddSmall n).filter (fun v => 2*2^k*v ≤ rowLen n)).card = (evenSmall n).card := by
  apply Finset.card_bij (fun v _ => 2*2^k*v)
  · intro v hv
    obtain ⟨hvo, hrow⟩ := Finset.mem_filter.mp hv
    obtain ⟨u, hu, h⟩ := oddSmall_factors hm hn hvo
    have vp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hvo).1).1
    have ep : 0 < 2 * 2^k * v := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) vp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ep, hrow⟩, ?_, even_hit hu h⟩
    rw [Nat.mul_assoc]
    omega
  · intro v _ w _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) (Nat.two_pow_pos k)) h
  · intro j hj
    obtain ⟨v, hv, he⟩ := evenSmall_lift hm hn hj
    have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    refine ⟨v, Finset.mem_filter.mpr ⟨hv, by rw [he]; exact hh⟩, he⟩

theorem t_unpaired {n k m : ℕ} (hm : Odd m) (hn : n = 2^k*m) :
    T n (rowLen n) ≠ 0 ↔ ∃ v ∈ oddSmall n, rowLen n < 2*2^k*v := by
  rw [t_counts, ← even_count hm hn]
  constructor
  · intro hne
    by_contra h
    have hEq : ((oddSmall n).filter (fun v => 2*2^k*v ≤ rowLen n)) = oddSmall n := by
      ext v
      exact ⟨fun hv => (Finset.mem_filter.mp hv).1, fun hv =>
        Finset.mem_filter.mpr ⟨hv, le_of_not_gt (fun hgt => h ⟨v, hv, hgt⟩)⟩⟩
    rw [hEq, sub_self] at hne
    exact hne rfl
  · rintro ⟨v, hv, hgt⟩
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.filter_subset (fun v => 2*2^k*v ≤ rowLen n) (oddSmall n))).mpr
        ⟨v,hv,fun h => Nat.not_le_of_gt hgt (Finset.mem_filter.mp h).2⟩)
    omega

theorem t_ne_iff {n : ℕ} (hn : 0 < n) :
    T n (rowLen n) ≠ 0 ↔ ∃ k u v : ℕ, Odd u ∧ Odd v ∧
      n = 2^k * u * v ∧ v ≤ u ∧ u < 2 * 2^k * v := by
  constructor
  · intro h
    obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    obtain ⟨v, hv, hr⟩ := (t_unpaired hm hnm).mp h
    obtain ⟨u, hu, he⟩ := oddSmall_factors hm hnm hv
    obtain ⟨hvv, hvo, -⟩ := Finset.mem_filter.mp hv
    have hov := Nat.odd_iff.mpr hvo
    have ha : v < 2 * 2^k * u :=
      (rowLen_pair hov.pos (r := 2 * 2^k * u) (n := n) (by rw [he]; ring)).mp
        (Finset.mem_Icc.mp hvv).2
    have hp : 0 < 2 * 2^k * v := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) hov.pos
    have hb : ¬ 2 * 2^k * v < u := fun hl => Nat.not_le_of_gt hr
      ((rowLen_pair hp (r := u) (n := n) (by rw [he]; ring)).mpr hl)
    have hc : u < 2 * 2^k * v := by
      have ho := Nat.odd_iff.mp hu
      rw [Nat.mul_assoc] at hb ⊢
      omega
    rcases le_total v u with hle | hle
    · exact ⟨k,u,v,hu,hov,he,hle,hc⟩
    · exact ⟨k,v,u,hov,hu,by rw [he]; ring,hle,ha⟩
  · rintro ⟨k,u,v,hu,hv,he,hvu,huv⟩
    have hnm : n = 2^k * (u*v) := by rw [he, Nat.mul_assoc]
    rw [t_unpaired (Nat.odd_mul.mpr ⟨hu,hv⟩) hnm]
    have hl : v < 2 * 2^k * u := by
      have hi := Nat.mul_le_mul_left (2 * 2^k) hvu
      omega
    have hrow := (rowLen_pair hv.pos (r := 2 * 2^k * u) (n := n) (by rw [he]; ring)).mpr hl
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv.pos, hrow⟩,
      Nat.odd_iff.mp hv, ⟨2^k*u, by rw [he, Nat.mul_comm v]⟩⟩, ?_⟩
    have hp : 0 < 2 * 2^k * v := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) hv.pos
    exact lt_of_not_ge fun h =>
      (Nat.not_lt_of_ge huv.le) ((rowLen_pair hp (r := u) (n := n) (by rw [he]; ring)).mp h)

theorem t_ne_iff_odd {n : ℕ} (hn : Odd n) :
    T n (rowLen n) ≠ 0 ↔ ∃ d k : ℕ, n = d*k ∧ d ≤ k ∧ k < 2*d := by
  rw [t_ne_iff hn.pos]
  constructor
  · rintro ⟨i,u,v,_,_,he,hvu,hh⟩
    cases i with
    | zero => simp only [pow_zero, one_mul, mul_one] at he hh
              exact ⟨v,u,by rw [he,Nat.mul_comm],hvu,hh⟩
    | succ i =>
      rw [he, pow_succ] at hn
      have h2 := (Nat.odd_mul.mp (Nat.odd_mul.mp (Nat.odd_mul.mp hn).1).1).2
      simp [Nat.odd_iff] at h2
  · rintro ⟨d,k,he,hdk,hk⟩
    rw [he] at hn
    obtain ⟨hd,ho⟩ := Nat.odd_mul.mp hn
    exact ⟨0,k,d,ho,hd,by rw [he]; ring,hdk,by simpa using hk⟩
end SRS


namespace SRS
open OMA.S_oeis_a395533

/-- A nonzero diagonal belongs to a run. Its first nonzero predecessor
(or the diagonal itself) certifies that the run count is positive. -/
theorem runs_pos {n : ℕ} (h : T n (rowLen n) ≠ 0) : 0 < runs n := by
  let s := (Finset.Icc 1 (rowLen n)).filter fun k => T n k ≠ 0
  have hr : 1 ≤ rowLen n := by
    by_contra h0
    rw [show rowLen n = 0 by omega] at h
    simp [T] at h
  have hs : s.Nonempty := ⟨rowLen n, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, h⟩⟩
  let j := s.min' hs
  have hj : j ∈ s := Finset.min'_mem s hs
  obtain ⟨hj', hne⟩ := Finset.mem_filter.mp hj
  unfold runs
  apply Finset.card_pos.mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨hj', hne, ?_⟩⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj'
  by_cases h1 : j = 1
  · exact Or.inl h1
  right
  by_contra hprev
  have hmem : j - 1 ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprev⟩
  have hle : j ≤ j - 1 := Finset.min'_le s _ hmem
  omega

theorem odd_parts {n : ℕ} (_hn : 0 < n) :
    Odd (parts n) ↔ T n (rowLen n) ≠ 0 := by
  rw [Nat.odd_iff, parts]
  split_ifs with h
  · have := runs_pos h
    omega
  · omega

theorem even_parts {n : ℕ} (hn : 0 < n) :
    Even (parts n) ↔ T n (rowLen n) = 0 := by
  rw [← Nat.not_odd_iff_even, odd_parts hn, not_ne_iff]

/-- Strict increase forces the length-13 run to exist even under the
empty-set convention for the infimum. It must precede every length-14 start. -/
theorem refute {g : ℕ} (no13 : ∀ k : ℕ, 1 ≤ k → k < g → ¬ IsStart 13 k)
    (yes14 : IsStart 14 g) : ¬ (∀ n : ℕ, 2 ≤ n → a n < a (n + 1)) := by
  intro inc
  have hp : 0 < a 13 := lt_of_le_of_lt (Nat.zero_le _) (inc 12 (by decide))
  have h13 : IsStart 13 (a 13) :=
    Nat.sInf_mem (Nat.nonempty_of_pos_sInf (s := {k : ℕ | IsStart 13 k}) hp)
  have h14 : a 14 ≤ g := Nat.sInf_le (s := {k : ℕ | IsStart 14 k}) yes14
  exact no13 (a 13) hp (lt_of_lt_of_le (inc 13 (by decide)) h14) h13


/-- For odd inputs the two central factors have an integral midpoint
and half-difference. The factor ratio bounds the search for that midpoint. -/
theorem squareDiff {n : ℕ} (hn : Odd n)
    (h : ∃ k u v : ℕ, Odd u ∧ Odd v ∧ n = 2^k * u * v ∧
      v ≤ u ∧ u < 2 * 2^k * v) :
    ∃ x y : ℕ, n + y^2 = x^2 ∧ 3*y < x ∧ x^2 ≤ (9*n)/8 := by
  obtain ⟨k, u, v, hu, hv, e, lo, hi⟩ := h
  cases k with
  | succ k =>
    exfalso
    apply (Nat.not_even_iff_odd.mpr hn)
    rw [e, pow_succ]
    exact ((even_two.mul_left _).mul_right _).mul_right _
  | zero =>
    simp only [pow_zero, one_mul, mul_one] at e hi
    obtain ⟨r, hr⟩ := hu
    obtain ⟨s, hs⟩ := hv
    let x := r + s + 1
    let y := r - s
    have hx : x + y = u := by dsimp [x,y]; omega
    have hy : v + y = x := by dsimp [x,y]; omega
    have lt : 3 * y < x := by omega
    have sq : n + y^2 = x^2 := by
      rw [e, ← hx]
      nlinarith [congrArg (fun m : ℕ => m * (x + y)) hy]
    refine ⟨x, y, sq, lt, ?_⟩
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 8)]
    nlinarith [Nat.pow_le_pow_left lt.le 2]

end SRS


namespace SRS
open OMA.S_oeis_a395533

/-- A central pair has larger odd factor strictly below the square root
of twice the input. Thus a larger odd prime divisor rules it out. -/
theorem even_of_large_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h2 : 2 < p)
    (hd : p ∣ n) (hb : 2*n ≤ p*p) : Even (parts n) := by
  apply Nat.not_odd_iff_even.mp
  intro h
  obtain ⟨k,u,v,hu,hv,e,lo,hi⟩ := (t_ne_iff hn).mp ((odd_parts hn).mp h)
  have pu : p ≤ u := by
    rw [e] at hd
    rcases hp.dvd_mul.mp hd with hdiv | hdiv
    · rcases hp.dvd_mul.mp hdiv with hpow | hup
      · exact False.elim (Nat.not_le_of_lt h2
          (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hpow)))
      · exact Nat.le_of_dvd hu.pos hup
    · exact (Nat.le_of_dvd hv.pos hdiv).trans lo
  have hsmall : u*u < 2*n := by
    rw [e]
    calc
      u*u < (2 * 2^k * v) * u := Nat.mul_lt_mul_of_pos_right hi hu.pos
      _ = 2 * (2^k * u * v) := by ring
  exact (Nat.not_lt_of_ge (hb.trans (Nat.mul_le_mul pu pu))) hsmall

/-- Any factor in this open interval divisible by 15919 must have
quotient 4, 5 or 6. None of the three divides the input. -/
theorem left14_factor {d : ℕ} (hd : d ∣ 5591723859)
    (hlo : 47757 < d) (hhi : d < 111433) : ¬ 15919 ∣ d := by
  rintro ⟨q, rfl⟩
  have hq : q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases hq with rfl | rfl | rfl <;> revert hd <;> decide

theorem left14 : Even (parts 5591723859) := by
  apply Nat.not_odd_iff_even.mp
  intro h
  obtain ⟨d,k,eq,le,lt⟩ := (t_ne_iff_odd (n := 5591723859)
    (Nat.odd_iff.mpr (by decide))).mp ((odd_parts (by decide)).mp h)
  have dp : 0 < d := by omega
  have kp : 0 < k := by omega
  have lower : 47757 < d := by
    by_contra! he
    have h1 := Nat.mul_lt_mul_of_pos_left lt dp
    have h2 := Nat.mul_le_mul he he
    nlinarith
  have upper : k < 111433 := by
    by_contra! he
    have h1 := Nat.mul_lt_mul_of_pos_right lt kp
    have h2 := Nat.mul_le_mul he he
    nlinarith
  have hp : Nat.Prime 15919 := by norm_num
  have hx : 15919 ∣ d*k := by rw [← eq]; decide
  rcases hp.dvd_mul.mp hx with hd | hk
  · exact left14_factor ⟨k,eq⟩ lower (lt_of_le_of_lt le upper) hd
  · exact left14_factor ⟨d, by rw [Nat.mul_comm, ← eq]⟩ (lt_of_lt_of_le lower le) upper hk

theorem odd_at {n : ℕ} (k u v : ℕ) (hn : 0 < n)
    (h : u % 2 = 1 ∧ v % 2 = 1 ∧ n = 2^k * u * v ∧ v ≤ u ∧ u < 2 * 2^k * v) :
    Odd (parts n) :=
  (odd_parts hn).mpr ((t_ne_iff hn).mpr
    ⟨k,u,v,Nat.odd_iff.mpr h.1,Nat.odd_iff.mpr h.2.1,h.2.2⟩)

/-- An exact run of length 14 with both neighbors checked. -/
theorem confirmed14 : IsStart 14 5591723860 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact odd_at 2 50465 27701 (by decide) (by decide)
    · exact odd_at 0 103003 54287 (by decide) (by decide)
    · exact odd_at 1 57853 48327 (by decide) (by decide)
    · exact odd_at 0 92107 60709 (by decide) (by decide)
    · exact odd_at 3 45473 15371 (by decide) (by decide)
    · exact odd_at 0 93813 59605 (by decide) (by decide)
    · exact odd_at 1 71303 39211 (by decide) (by decide)
    · exact odd_at 0 95603 58489 (by decide) (by decide)
    · exact odd_at 2 39313 35559 (by decide) (by decide)
    · exact odd_at 0 78433 71293 (by decide) (by decide)
    · exact odd_at 1 85097 32855 (by decide) (by decide)
    · exact odd_at 0 81043 68997 (by decide) (by decide)
    · exact odd_at 5 55597 3143 (by decide) (by decide)
    · exact odd_at 0 93169 60017 (by decide) (by decide)
  · exact left14
  · exact even_of_large_prime (p := 7702099) (by decide) (by norm_num)
      (by decide) (by decide) (by decide)

/-- An exact run of length 13 with both neighbors checked. -/
theorem confirmed13 : IsStart 13 11890646440 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact odd_at 3 104915 14167 (by decide) (by decide)
    · exact odd_at 0 151649 78409 (by decide) (by decide)
    · exact odd_at 1 100917 58913 (by decide) (by decide)
    · exact odd_at 0 141557 83999 (by decide) (by decide)
    · exact odd_at 2 118249 25139 (by decide) (by decide)
    · exact odd_at 0 147065 80853 (by decide) (by decide)
    · exact odd_at 1 147787 40229 (by decide) (by decide)
    · exact odd_at 0 131897 90151 (by decide) (by decide)
    · exact odd_at 4 96981 7663 (by decide) (by decide)
    · exact odd_at 0 151591 78439 (by decide) (by decide)
    · exact odd_at 1 114941 51725 (by decide) (by decide)
    · exact odd_at 0 129951 91501 (by decide) (by decide)
    · exact odd_at 2 143489 20717 (by decide) (by decide)
  · exact even_of_large_prime (p := 19524871) (by decide) (by norm_num)
      (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 11249429) (by decide) (by norm_num)
      (by decide) (by decide) (by decide)

end SRS


open Finset
namespace SRSPack

def digit (p i : ℕ) : ℕ := (p / 32^i) % 32

theorem digit_rec (p i : ℕ) :
    digit p i + 32 * (p/32^(i+1)) = p/32^i := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, digit]
  exact Nat.mod_add_div _ _

theorem account (p n : ℕ) :
    (∑ i ∈ range n, digit p i) + (p/32^n) +
    31 * (∑ i ∈ range n, p/32^(i+1)) = p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have := digit_rec p n
    omega

theorem digit_pow (i j : ℕ) : digit (32^j) i = if i=j then 1 else 0 := by
  unfold digit
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [if_neg h.ne, hk, show i+1+k=i+(k+1) by omega,
      pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ, Nat.mul_mod_left]
  · subst j
    rw [if_pos rfl, Nat.div_self (by positivity)]
  · rw [if_neg h.ne', Nat.div_eq_of_lt (by gcongr; norm_num), Nat.zero_mod]

variable {α : Type*}

theorem div_sum (s : Finset α) (t : α → ℕ) (d : ℕ) (hd : 0<d) :
    (∑ a ∈ s, t a / d) ≤ (∑ a ∈ s, t a) / d := by
  rw [Nat.le_div_iff_mul_le hd, sum_mul]
  exact sum_le_sum (fun i _ => Nat.div_mul_le_self _ _)

theorem carry_zero (s : Finset α) (f : α → ℕ) (p n : ℕ)
    (hp : p = ∑ a ∈ s, 32^(f a)) (hcard : s.card ≤ ∑ i ∈ range n, digit p i)
    (i : ℕ) (hi : i ≤ n) :
    p/32^i = ∑ a ∈ s, 32^(f a)/32^i := by
  have le : ∀ j : ℕ, (∑ a ∈ s, 32^(f a)/32^j) ≤ p/32^j := by
    intro j
    rw [hp]
    exact div_sum s _ _ (by positivity)
  have digits : (∑ a ∈ s, ∑ j ∈ range n, digit (32^(f a)) j) ≤
      ∑ j ∈ range n, digit p j := by
    refine le_trans ?_ hcard
    simpa using (sum_le_sum (s := s) (f := fun a => ∑ j ∈ range n, digit (32^(f a)) j)
      (g := fun _ => (1:ℕ)) (fun a _ => by simp [digit_pow]; split <;> decide))
  have all := congrArg (fun t : α → ℕ => ∑ a ∈ s, t a)
    (show (fun a => (∑ j ∈ range n, digit (32^f a) j) +
      (32^f a/32^n) + 31 * (∑ j ∈ range n, 32^f a/32^(j+1))) =
      fun a => 32^f a from funext fun a => account _ _)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm (s := s) (t := range n)
      (f := fun a j => 32^f a/32^(j+1)), ← hp] at all
  have total : (∑ j ∈ range n, p/32^(j+1)) ≤
      (∑ j ∈ range n, ∑ a ∈ s, 32^(f a)/32^(j+1)) := by
    have := account p n
    have := le n
    omega
  apply Nat.le_antisymm _ (le i)
  by_contra! h
  cases i with
  | zero => simp [hp] at h
  | succ i =>
    exact Nat.not_lt_of_ge total <|
      sum_lt_sum (fun j _ => le _) ⟨i, mem_range.mpr (by omega), h⟩

theorem hit_raw (s : Finset α) (f : α → ℕ) (p n : ℕ)
    (hp : p = ∑ a ∈ s, 32^(f a)) (hcard : s.card ≤ ∑ i ∈ range n, digit p i)
    (a : α) (ha : a ∈ s) (hi : f a < n) : 0 < digit p (f a) := by
  have h := digit_rec p (f a)
  rw [carry_zero s f p n hp hcard _ hi, carry_zero s f p n hp hcard _ hi.le,
    mul_sum] at h
  have hsum := sum_congr (s₁ := s) (s₂ := s) rfl
    (fun b _ => digit_rec (32^f b) (f a))
  rw [sum_add_distrib] at hsum
  have hpos := single_le_sum (f := fun b => digit (32^f b) (f a)) (fun _ _ => Nat.zero_le _) ha
  rw [digit_pow, if_pos rfl] at hpos
  exact Nat.lt_of_lt_of_eq hpos (Nat.add_right_cancel (hsum.trans h.symm))

def proj (P M i : ℕ) := ((P >>> (5*i)) &&& M) % 33554431

def msk (r : ℕ) : ℕ := (((1 <<< (25*r))-1)/33554431)*31

def tot (P r : ℕ) : ℕ :=
  let M := msk r
  proj P M 0 + proj P M 1 + proj P M 2 + proj P M 3 + proj P M 4

theorem msk_mul (r : ℕ) : msk r * 33554431 = (33554432^r-1)*31 := by
  unfold msk
  rw [Nat.one_shiftLeft, pow_mul, show (2:ℕ)^25 = 33554432 by decide,
    Nat.mul_right_comm, Nat.div_mul_cancel]
  exact Nat.sub_one_dvd_pow_sub_one 33554432 r

theorem msk_succ (r : ℕ) : msk (r+1) = 2^25*msk r + 31 := by
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 33554431)
  rw [msk_mul, Nat.add_mul, Nat.mul_assoc, msk_mul, pow_succ,
    show (2:ℕ)^25 = 33554432 by decide]
  have h : 0 < 33554432^r := Nat.pow_pos (by decide)
  omega

theorem bit_low (r x : ℕ) : (x &&& msk (r+1)) % 2^25 = x % 32 := by
  rw [Nat.and_mod_two_pow, msk_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : 31 < 2^25)]
  rw [show (31:ℕ) = 2^5-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^5 ∣ 2^25)]
  rfl

theorem bit_high (r x : ℕ) :
    (x &&& msk (r+1)) >>> 25 = x >>> 25 &&& msk r := by
  rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow (msk _), msk_succ,
    Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide : 31 < 2^25), Nat.add_zero]

theorem split_mask (r x : ℕ) :
    x &&& msk (r+1) = x % 32 + 33554432 * (x >>> 25 &&& msk r) := by
  have h := Nat.mod_add_div (x &&& msk (r+1)) (2^25)
  rw [bit_low, ← Nat.shiftRight_eq_div_pow, bit_high, show (2:ℕ)^25 = 33554432 by decide] at h
  exact h.symm

theorem shift_digit (P i : ℕ) :
    (P >>> (5*i)) % 32 = digit P i := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem proj_succ (P r i : ℕ) :
    proj P (msk (r+1)) i ≤ digit P i + proj (P >>> 25) (msk r) i := by
  unfold proj
  rw [split_mask, ← Nat.shiftRight_add, add_comm (5*i), Nat.shiftRight_add, shift_digit]
  let z := P >>> 25 >>> (5*i) &&& msk r
  change (digit P i + 33554432*z) % 33554431 ≤ digit P i + z % 33554431
  rw [show 33554432*z = z + 33554431*z by omega, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  rw [← Nat.add_mod_mod]
  exact Nat.mod_le _ _

theorem drop_five (P j : ℕ) : digit (P >>> 25) j = digit P (5+j) := by
  rw [← shift_digit, ← shift_digit, ← Nat.shiftRight_add, Nat.mul_add]

theorem tot_le (P r : ℕ) : tot P r ≤ ∑ j ∈ range (5*r), digit P j := by
  induction r generalizing P with
  | zero => simp [tot,proj,msk]
  | succ r ih =>
    rw [Nat.mul_succ,Nat.add_comm (5*r) 5, sum_range_add]
    have hx := ih (P >>> 25)
    simp only [drop_five] at hx
    apply le_trans _ (Nat.add_le_add_left hx _)
    simp only [tot]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    have h0 := proj_succ P r 0
    have h1 := proj_succ P r 1
    have h2 := proj_succ P r 2
    have h3 := proj_succ P r 3
    have h4 := proj_succ P r 4
    omega

theorem hit (s : Finset α) (f : α → ℕ) (p r : ℕ)
    (hp : p = ∑ a ∈ s, 32^(f a)) (hc : s.card ≤ tot p r)
    (a : α) (ha : a ∈ s) : 0 < digit p (f a) := by
  apply hit_raw s f p (5*r+f a+1) hp _ a ha (by omega)
  exact (hc.trans (tot_le _ _)).trans
    (sum_le_sum_of_subset (range_mono (by omega)))

end SRSPack


namespace SRSPack
open Finset

/-- For `c < 4`, select the value in `[4*a, 4*a+4)` whose square
has residue `c^2` modulo 16. Odd blocks negate the offset modulo 4. -/
def idx (c a : ℕ) := 4*a + if a%2 = 0 then c else (4-c)%4

def sq (c a : ℕ) := (idx c a * idx c a)/16

theorem idx_range (c a : ℕ) (hc : c < 4) : 4*a ≤ idx c a ∧ idx c a < 4*a+4 := by
  unfold idx
  split <;> omega

theorem idx_mono {c : ℕ} (hc : c < 4) : StrictMono (idx c) := by
  intro i j h
  have := idx_range c i hc
  have := idx_range c j hc
  omega

theorem sq_mono {c : ℕ} (hc : c < 4) : Monotone (sq c) := by
  intro i j hij
  exact Nat.div_le_div_right (Nat.mul_self_le_mul_self ((idx_mono hc).monotone hij))

theorem idx_complete (x : ℕ) : ∃ c : ℕ, c < 4 ∧ idx c (x / 4) = x := by
  by_cases h : (x/4)%2 = 0
  · refine ⟨x%4, by omega, ?_⟩
    rw [idx, if_pos h]
    omega
  · refine ⟨(4-x%4)%4, by omega, ?_⟩
    rw [idx, if_neg h]
    omega

theorem mod_sixteen (x : ℕ) : x*x%16 = (x%8)^2%16 := by
  have h : x*x = (x%8)^2 + 16*((x%8)*(x/8)+4*(x/8)^2) :=
    calc
      _ = (x%8 + 8*(x/8)) * (x%8 + 8*(x/8)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [h, Nat.add_mul_mod_self_left]

theorem idx_square {c : ℕ} (hc : c < 4) (i : ℕ) :
    (idx c i)^2 = 16 * sq c i + c^2 := by
  have h : (idx c i * idx c i)%16 = c^2 := by
    rw [mod_sixteen]
    by_cases hp : i%2 = 0
    · have h8 : idx c i % 8 = c := by rw [idx, if_pos hp]; omega
      rw [h8]
      interval_cases c <;> decide
    · have h8 : idx c i % 8 = 4 + (4-c)%4 := by rw [idx, if_neg hp]; omega
      rw [h8]
      interval_cases c <;> decide
  unfold sq
  rw [show (idx c i)^2 = idx c i * idx c i by ring]
  omega

/-- The fuel gives the logarithmic height of a balanced binary summation.
The polynomial is stored as an integer in base 32. -/
def pack (c : ℕ) (rev : Bool) (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a =>
      let t := 1 <<< n
      let x := pack c rev b n a
      if b ≤ a+t then x else
        let y := pack c rev b n (a+t)
        if rev then
          y + (x <<< ((sq c (min b (a+t+t)-1) - sq c (a+t-1))*5))
        else
          x + (y <<< ((sq c (a+t) - sq c a)*5))

def X (c a b l lo : ℕ) : ℕ :=
  if a < b then pack c false b l a <<< ((sq c a-lo)*5) else 0

def Y (c a b l hi : ℕ) : ℕ :=
  if a < b then pack c true b l a <<< ((hi-sq c (b-1))*5) else 0

theorem shift32 (x n : ℕ) : x <<< (n*5) = x * 32^n := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm n 5, pow_mul]
  rfl

theorem shift_X {c a b u v : ℕ} (hc : c < 4) (huv : u ≤ v) (hv : v ≤ sq c a) :
    ((∑ i ∈ Ico a b, 32^(sq c i-v) : ℕ) <<< ((v-u)*5)) =
    ∑ i ∈ Ico a b, 32^(sq c i-u) := by
  rw [shift32, sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have h := sq_mono hc (mem_Ico.mp hi).1
  rw [← pow_add, show sq c i - v + (v-u) = sq c i-u by omega]

theorem shift_Y {c a b u v : ℕ} (hc : c < 4) (huv : u ≤ v) (hu : sq c (b-1) ≤ u) :
    ((∑ i ∈ Ico a b, 32^(u-sq c i) : ℕ) <<< ((v-u)*5)) =
    ∑ i ∈ Ico a b, 32^(v-sq c i) := by
  rw [shift32, sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have h := sq_mono hc (show i ≤ b-1 from Nat.le_sub_one_of_lt (mem_Ico.mp hi).2)
  rw [← pow_add, show u - sq c i + (v-u) = v-sq c i by omega]

theorem pack_forward (c b l a : ℕ) (hc : c < 4) (ha : a < b) :
    pack c false b l a = ∑ i ∈ Ico a (min b (a+2^l)), 32^(sq c i - sq c a) := by
  induction l generalizing a with
  | zero =>
    rw [pack, pow_zero, min_eq_right ha, Nat.Ico_succ_singleton]
    simp
  | succ l ih =>
    rw [pack, Nat.one_shiftLeft, pow_succ, Nat.mul_two, ← Nat.add_assoc]
    by_cases hb : b ≤ a + 2^l
    · have hh : b ≤ a + 2^l + 2^l := by omega
      rw [if_pos hb, ih a ha, min_eq_left hb, min_eq_left hh]
    · have ht : a + 2^l < b := by omega
      have hle : a ≤ a + 2^l := Nat.le_add_right _ _
      have hle' : a + 2^l ≤ min b (a + 2^l + 2^l) := by omega
      rw [if_neg hb, if_neg (by decide : ¬false = true), ih a ha, ih _ ht,
          min_eq_right ht.le, shift_X hc (sq_mono hc hle) le_rfl,
          ← Ico_union_Ico_eq_Ico hle hle', sum_union (Ico_disjoint_Ico_consecutive ..)]

theorem pack_reverse (c b l a : ℕ) (hc : c < 4) (ha : a < b) :
    pack c true b l a =
    ∑ i ∈ Ico a (min b (a+2^l)), 32^(sq c (min b (a+2^l)-1) - sq c i) := by
  induction l generalizing a with
  | zero =>
    rw [pack, pow_zero, min_eq_right ha, Nat.Ico_succ_singleton]
    simp
  | succ l ih =>
    rw [pack, Nat.one_shiftLeft, pow_succ, Nat.mul_two, ← Nat.add_assoc]
    by_cases hb : b ≤ a + 2^l
    · have hh : b ≤ a + 2^l + 2^l := by omega
      rw [if_pos hb, ih a ha, min_eq_left hb, min_eq_left hh]
    · have ht : a + 2^l < b := by omega
      have hle : a ≤ a + 2^l := Nat.le_add_right _ _
      have hle' : a + 2^l ≤ min b (a + 2^l + 2^l) := by omega
      rw [if_neg hb, if_pos rfl, ih a ha, ih _ ht, min_eq_right ht.le,
          shift_Y hc (sq_mono hc (Nat.sub_le_sub_right hle' 1)) le_rfl,
          ← Ico_union_Ico_eq_Ico hle hle', sum_union (Ico_disjoint_Ico_consecutive ..),
          Nat.add_comm]

theorem X_eq (c a b l lo : ℕ) (hc : c < 4) (hlen : b ≤ a + 2^l)
    (hlo : a < b → lo ≤ sq c a) :
    X c a b l lo = ∑ i ∈ Ico a b, 32^(sq c i - lo) := by
  unfold X
  by_cases ha : a < b
  · rw [if_pos ha, pack_forward _ _ _ _ hc ha, min_eq_left hlen, shift_X hc (hlo ha) le_rfl]
  · rw [if_neg ha, Ico_eq_empty_of_le (le_of_not_gt ha), sum_empty]

theorem Y_eq (c a b l hi : ℕ) (hc : c < 4) (hlen : b ≤ a + 2^l)
    (hhi : a < b → sq c (b-1) ≤ hi) :
    Y c a b l hi = ∑ i ∈ Ico a b, 32^(hi - sq c i) := by
  unfold Y
  by_cases ha : a < b
  · rw [if_pos ha, pack_reverse _ _ _ _ hc ha, min_eq_left hlen, shift_Y hc (hhi ha) le_rfl]
  · rw [if_neg ha, Ico_eq_empty_of_le (le_of_not_gt ha), sum_empty]

end SRSPack


namespace SRSPack
open Finset

theorem sq_bounds (c a b i xmin xmax : ℕ) (hc : c < 4)
    (hl : a = 0 ∨ idx c (a-1)^2 < xmin) (hu : xmax < idx c b ^2)
    (hi : xmin ≤ idx c i ^2) (hi' : idx c i ^2 ≤ xmax) :
    a ≤ i ∧ i < b := by
  constructor
  · rcases hl with rfl | hl
    · exact Nat.zero_le _
    by_contra! h
    have hp := Nat.pow_le_pow_left ((idx_mono hc).monotone (show i ≤ a-1 by omega)) 2
    exact (Nat.not_le_of_gt hl) (hi.trans hp)
  · by_contra! h
    have hp := Nat.pow_le_pow_left ((idx_mono hc).monotone h) 2
    exact (Nat.not_le_of_gt hu) (hp.trans hi')

theorem product_hit (c d a b t s w r i j z : ℕ) (hc : c < 4) (hd : d < 4)
    (hb : b ≤ a + 2^16) (ht : t ≤ 2^16) (hs : s ≤ sq c a) (hw : sq d (t-1) ≤ w)
    (hcount : (b-a)*t ≤ tot (X c a b 16 s * Y d 0 t 16 w) r)
    (hi : a ≤ i) (hi' : i < b) (hj : j < t) (hz : sq c i + w = s + sq d j + z) :
    0 < digit (X c a b 16 s * Y d 0 t 16 w) z := by
  let f : ℕ × ℕ → ℕ := fun ij => (sq c ij.1 - s) + (w - sq d ij.2)
  have he : z = f (i,j) := by
    have hx := (sq_mono hc hi)
    have hy := sq_mono hd (show j ≤ t-1 by omega)
    change z = _ + _
    dsimp only [f]
    omega
  rw [he]
  apply hit (Ico a b ×ˢ Ico 0 t) f _ r _ _ (i,j)
  · exact mem_product.mpr ⟨mem_Ico.mpr ⟨hi,hi'⟩,mem_Ico.mpr ⟨Nat.zero_le _,hj⟩⟩
  · rw [X_eq _ _ _ _ _ hc hb (fun _ => hs), Y_eq _ _ _ _ _ hd (by simpa using ht)
        (fun _ => hw), sum_product, sum_mul]
    refine sum_congr rfl ?_
    intro u _
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro v _
    exact (pow_add (32:ℕ) (sq c u - s) (w - sq d v)).symm
  · rwa [card_product, Nat.card_Ico, Nat.card_Ico, Nat.sub_zero]

end SRSPack


namespace SRSPack

/-- The first bit of each five-bit lane is set. -/
def every5 (n : ℕ) : ℕ := ((1 <<< (5*n)) - 1) / 31

theorem every5_mul (n : ℕ) : every5 n * 31 = 32^n-1 := by
  unfold every5
  rw [Nat.one_shiftLeft, Nat.pow_mul]
  exact Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one 32 n)

theorem every5_succ (n : ℕ) : every5 (n+1) = 2^5 * every5 n + 1 := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 31 by decide)
  rw [every5_mul, pow_succ, Nat.add_mul, Nat.mul_assoc, every5_mul]
  have h : 0 < 32^n := Nat.pow_pos (by decide)
  omega

theorem every5_hit {n i : ℕ} (hi : i < n) :
    (every5 n).testBit (5*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [every5_succ, Nat.testBit_two_pow_mul_add _ (by decide)]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ, if_neg (by omega), Nat.add_sub_cancel]
      exact ih (by omega)

theorem digit_bit {p i : ℕ} (h : 0 < digit p i) :
    ∃ d : ℕ, d < 5 ∧ p.testBit (d+5*i) = true := by
  let d := (digit p i).log2
  have hd : d < 5 := (Nat.log2_lt h.ne').mpr (Nat.mod_lt _ (by decide : 0 < 32))
  have hb : (digit p i).testBit d = true := Nat.testBit_log2 h.ne'
  change (p / (2^5)^i % 2^5).testBit d = true at hb
  rw [Nat.testBit_mod_two_pow, decide_eq_true hd, Bool.true_and, ← Nat.pow_mul,
    Nat.testBit_div_two_pow] at hb
  exact ⟨d,hd,hb⟩

/-- Extract W+1 lanes, including a right halo, then move each
nonzero lane to a single mark in its least significant bit. -/
def strip (P offset W : ℕ) : ℕ :=
  let a := (P >>> (5*offset)) &&& ((1 <<< (5*(W+1))) - 1)
  let b := a ||| (a >>> 1)
  let c := b ||| (b >>> 2)
  (c ||| (a >>> 4)) &&& every5 (W+1)

theorem strip_hit {P offset W i : ℕ} (hi : i ≤ W) (hp : 0 < digit P (offset+i)) :
    (strip P offset W).testBit (5*i) = true := by
  obtain ⟨d, hd, hb⟩ := digit_bit hp
  let a := (P >>> (5*offset)) &&& ((1 <<< (5*(W+1))) - 1)
  have ha : a.testBit (d+5*i) = true := by
    unfold a
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
        Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]
    rwa [show 5*offset+(d+5*i) = d+5*(offset+i) by omega]
  change ((((a ||| (a >>> 1)) ||| ((a ||| (a >>> 1)) >>> 2)) ||| (a >>> 4)) &&&
      every5 (W+1)).testBit (5*i) = true
  rw [Nat.testBit_and, every5_hit (show i < W+1 by omega), Bool.and_true]
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  have hc : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (Or.inl (Or.inl (by simpa using ha)))
  · exact Or.inl (Or.inl (Or.inr ha))
  · exact Or.inl (Or.inr (Or.inl ha))
  · exact Or.inl (Or.inr (Or.inr (by rwa [← Nat.add_assoc])))
  · exact Or.inr ha

/-- Passing the eighth odd residue advances the lane by one. -/
def align (M : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < 8 then M t else M (t%8) >>> (5*(t/8))

def six (M : ℕ → ℕ) (W r : ℕ) : ℕ :=
  let p := fun t => align M t &&& align M (t+1)
  p r &&& p (r+2) &&& p (r+4) &&& ((1 <<< (5*W)) - 1)

theorem six_hit {M : ℕ → ℕ} {W r i : ℕ} (_hr : r < 8) (hi : i < W)
    (h : ∀ k, k < 6 → (M ((r+k)%8)).testBit (5*(i+(r+k)/8)) = true) :
    (six M W r).testBit (5*i) = true := by
  have ha (k : ℕ) (hk : k < 6) : (align M (r+k)).testBit (5*i) = true := by
    specialize h k hk
    unfold align
    split
    · rename_i hlt
      simpa only [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.add_zero] using h
    · rw [Nat.testBit_shiftRight, show 5*((r+k)/8)+5*i = 5*(i+(r+k)/8) by omega]
      exact h
  simp only [six, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, Nat.add_assoc]
  exact ⟨⟨⟨⟨ha 0 (by decide),ha 1 (by decide)⟩, ha 2 (by decide),ha 3 (by decide)⟩,
              ha 4 (by decide),ha 5 (by decide)⟩, by omega⟩

/-- The binary search only proposes a record. The range and value of
the returned candidate are checked independently. -/
def findRecord (pos : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | t+1, a, b =>
    let m := (a+b)/2
    if a < b then
      if pos m < j then findRecord pos j t (m+1) b
      else findRecord pos j t a m
    else a

def recordOK (pos : ℕ → ℕ) (first count j : ℕ) : Bool :=
  let a := findRecord pos j (count.log2+1) first (first+count)
  Nat.ble first a && Nat.ble (a+1) (first+count) && Nat.beq (pos a) j

theorem recordOK_sound {pos : ℕ → ℕ} {first count j : ℕ}
    (h : recordOK pos first count j = true) :
    ∃ a, first ≤ a ∧ a < first + count ∧ pos a = j := by
  simp only [recordOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨_,h.1.1,h.1.2,h.2⟩

/-- Subdivide the mask at powers of two and discard empty portions.
Only nonempty leaves require a record lookup. -/
def visit (pos : ℕ → ℕ) (first count r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, base, z =>
    Nat.beq z 0 || recordOK pos first count (16*base + 2*r + 1)
  | t+1, base, z =>
    let n := 1 <<< t
    Nat.beq z 0 ||
      (visit pos first count r t base (z &&& ((1 <<< (5*n)) - 1)) &&
       visit pos first count r t (base+n) (z >>> (5*n)))

theorem visit_sound {pos : ℕ → ℕ} {first count r t base z i : ℕ}
    (h : visit pos first count r t base z = true) (hi : i < 2^t)
    (hb : z.testBit (5*i) = true) :
    ∃ a, first ≤ a ∧ a < first + count ∧ pos a = 16*(base+i)+2*r+1 := by
  induction t generalizing base z i with
  | zero =>
    have hz : z ≠ 0 := by intro e; simp [e] at hb
    rw [visit, Bool.or_eq_true, Nat.beq_eq] at h
    have hi' : i = 0 := by rw [pow_zero] at hi; omega
    rw [hi', Nat.add_zero]
    exact recordOK_sound (h.resolve_left hz)
  | succ t ih =>
    have hz : z ≠ 0 := by intro e; simp [e] at hb
    simp only [visit, Nat.one_shiftLeft, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true] at h
    have hh := h.resolve_left hz
    rw [pow_succ] at hi
    by_cases hle : i < 2^t
    · apply ih hh.1 hle
      rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),Bool.and_true]
      exact hb
    · rw [show base+i = (base+2^t)+(i-2^t) by omega]
      apply ih hh.2 (by omega)
      rw [Nat.testBit_shiftRight, show 5*2^t + 5*(i-2^t) = 5*i by omega]
      exact hb

def partOK (M pos : ℕ → ℕ) (L W first count r : ℕ) : Bool :=
  visit pos first count r (W.log2+1) L (six M W r)

theorem partOK_sound {M pos : ℕ → ℕ} {L W first count r i : ℕ}
    (hok : partOK M pos L W first count r = true)
    (hr : r < 8) (hi : i < W)
    (h : ∀ k, k < 6 → (M ((r+k)%8)).testBit (5*(i+(r+k)/8)) = true) :
    ∃ a, first ≤ a ∧ a < first+count ∧ pos a = 16*(L+i)+2*r+1 :=
  visit_sound hok (Nat.lt_trans hi Nat.lt_log2_self) (six_hit hr hi h)

def coverOK (M pos : ℕ → ℕ) (L W first count : ℕ) : Bool :=
  (List.range 8).all (partOK M pos L W first count)

theorem coverOK_sound {M pos : ℕ → ℕ} {L W first count r i : ℕ}
    (hok : coverOK M pos L W first count = true)
    (hr : r < 8) (hi : i < W)
    (h : ∀ k, k < 6 → (M ((r+k)%8)).testBit (5*(i+(r+k)/8)) = true) :
    ∃ a, first ≤ a ∧ a < first+count ∧ pos a = 16*(L+i)+2*r+1 :=
  partOK_sound (List.all_eq_true.mp hok r (List.mem_range.mpr hr)) hr hi h

end SRSPack


namespace SRSPack

def Hit (n : ℕ) : Prop :=
  ∃ u v : ℕ, Odd u ∧ Odd v ∧ n = u*v ∧ v ≤ u ∧ u < 2*v

/-- Every possible start of six consecutive odd hits in this block
occurs in the table, including starts near the right boundary. -/
def Span (pos : ℕ → ℕ) (N L H : ℕ) : Prop :=
  ∀ j : ℕ, 16*L ≤ j → j < 16*H → Odd j →
    (∀ k : ℕ, k < 6 → Hit (j+2*k)) → ∃ a, a < N ∧ pos a = j

theorem Span.join {pos : ℕ → ℕ} {N L B H : ℕ}
    (left : Span pos N L B) (right : Span pos N B H) : Span pos N L H := by
  intro j hl hh ho hs
  by_cases hb : j < 16*B
  · exact left j hl hb ho hs
  · exact right j (by omega) hh ho hs

theorem span_ok (M pos : ℕ → ℕ) (N L H first count : ℕ)
    (hM : ∀ r i : ℕ, r < 8 → i ≤ H-L →
      Hit (16*(L+i)+2*r+1) → (M r).testBit (5*i) = true)
    (hrec : first+count ≤ N)
    (h : coverOK M pos L (H-L) first count = true) :
    Span pos N L H := by
  intro j hl hh ho hs
  rw [Nat.odd_iff] at ho
  let i := j/16-L
  let r := (j%16)/2
  have hr : r < 8 := by dsimp [r]; omega
  have hi : i < H-L := by dsimp [i]; omega
  have hj : j = 16*(L+i)+2*r+1 := by dsimp [i,r]; omega
  have hv (k : ℕ) (hk : k < 6) :
      (M ((r+k)%8)).testBit (5*(i+(r+k)/8)) = true := by
    apply hM _ _ (by omega) (by omega)
    rw [show 16*(L+(i+(r+k)/8))+2*((r+k)%8)+1 = j+2*k by omega]
    exact hs k hk
  obtain ⟨a, _, ha, he⟩ := coverOK_sound h hr hi hv
  exact ⟨a, Nat.lt_of_lt_of_le ha hrec, he.trans hj.symm⟩

end SRSPack


namespace SRS.Cert
open OMA.S_oeis_a395533

/-- Product of the odd integers with indices j*2^d through (j+1)*2^d−1. -/
def tree : ℕ → ℕ → ℕ
  | 0, j => Nat.succ (Nat.mul j 2)
  | d+1, j => Nat.mul (tree d (Nat.mul j 2)) (tree d (Nat.succ (Nat.mul j 2)))

theorem tree_dvd {m : ℕ} (d j : ℕ) (lo : j * 2^d ≤ m) (hi : m < (j+1) * 2^d) :
    2*m+1 ∣ tree d j := by
  induction d generalizing j with
  | zero =>
    simp at lo hi
    have : m = j := by omega
    rw [this, tree, Nat.mul_comm 2]
    exact Nat.dvd_refl _
  | succ d ih =>
    rw [tree]
    rw [pow_succ] at lo hi
    by_cases h : m < (j*2+1)*2^d
    · exact Nat.dvd_trans (ih (j*2) (by nlinarith) h) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ih (j*2+1) (by omega) (by nlinarith)) (Nat.dvd_mul_left _ _)

set_option maxHeartbeats 20000000 in
noncomputable def factData : { v : ℕ // v = tree 16 0 } := by
  have h : tree 16 0 = tree 16 0 := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
noncomputable def factor : ℕ := factData.val
noncomputable def num : ℕ := factor * factor * 2^33

theorem odd_divides {u : ℕ} (h : Odd u) (hl : u < 131072) : u ∣ factor := by
  obtain ⟨m, h⟩ := h
  rw [h]
  rw [factor, factData.property]
  exact tree_dvd 16 0 (by simp) (by norm_num; omega)

/-- Every hit in the range divides the same integer. -/
theorem common_dvd_aux {n F : ℕ} (hf : ∀ {u : ℕ}, Odd u → u < 131072 → u ∣ F) (hn : 0 < n) (hi : n < 5591723900)
    (ho : Odd (parts n)) : n ∣ F * F * 2^33 := by
  obtain ⟨k, u, v, hu, hv, e, lo, hh⟩ := (t_ne_iff hn).mp ((odd_parts hn).mp ho)
  have ub : u*u < 2*n := by
    rw [e]
    calc
      u*u < (2 * 2^k * v) * u := Nat.mul_lt_mul_of_pos_right hh hu.pos
      _ = 2 * (2^k * u * v) := by ring
  have hu' : u < 131072 := by
    by_contra! h
    have hz := Nat.mul_le_mul h h
    omega
  have hk : k ≤ 33 := by
    by_contra! h
    have hk1 : 2^34 ≤ 2^k := Nat.pow_le_pow_right (by decide) h
    have hk2 : 2^k ≤ n := Nat.le_of_dvd hn ⟨u*v, by rw [e, Nat.mul_assoc]⟩
    omega
  rw [e, Nat.mul_assoc, mul_comm (2^k)]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (hf hu hu') (hf hv (by omega)))
    (Nat.pow_dvd_pow 2 hk)

theorem common_dvd {n : ℕ} (hn : 0 < n) (hi : n < 5591723900)
    (ho : Odd (parts n)) : n ∣ num := common_dvd_aux (F := factor) (fun h hl => odd_divides h hl) hn hi ho

def noQuotient (n p q : ℕ) : ℕ → Bool
  | 0 => true
  | s+1 =>
    let x := p * (s+1)
    (decide (x*x ≥ 2*n) || decide (2*(q*x)^2 ≤ n) || decide (x % 2 ≠ 1) ||
      decide (n % x ≠ 0)) && noQuotient n p q s

theorem noQuotient_sound {n p q L s : ℕ}
    (h : noQuotient n p q L = true) (hs : 0 < s) (hl : s ≤ L)
    (lo : n < 2*(q*(p*s))^2) (hi : p*s*(p*s) < 2*n) (ho : Odd (p*s))
    (hd : p*s ∣ n) : False := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [noQuotient, Bool.and_eq_true] at h
    by_cases hle : s ≤ L
    · exact ih h.2 hle
    have h1 := h.1
    have hs' : L+1 = s := by omega
    rw [hs'] at h1
    simp [not_le_of_gt hi, not_le_of_gt lo, Nat.odd_iff.mp ho,
      Nat.dvd_iff_mod_eq_zero.mp hd] at h1

theorem even_short (n p r L : ℕ) (hn : 0 < n) (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ n) (hr : ¬ (2^(r+1)) ∣ n) (hL : 2*n ≤ (p*(L+1))^2)
    (hs : noQuotient n p (2^r) L = true) : Even (parts n) := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  obtain ⟨k, u, v, hu, hv, e, lo, hi⟩ := (t_ne_iff hn).mp ((odd_parts hn).mp ho)
  have hk : k ≤ r := by
    by_contra! h
    exact hr (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) ⟨u*v, by rw [e, Nat.mul_assoc]⟩)
  have ub : u*u < 2*n := by
    rw [e]
    calc
      u*u < (2 * 2^k * v) * u := Nat.mul_lt_mul_of_pos_right hi hu.pos
      _ = 2 * (2^k * u * v) := by ring
  have lb : n < 2*(2^k * v)^2 := by
    rw [e]
    calc
      _ = u * (2^k*v) := by ring
      _ < (2 * 2^k * v) * (2^k*v) :=
        Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos (Nat.two_pow_pos _) hv.pos)
      _ = _ := by ring
  have rule {x : ℕ} (hx : Odd x) (hxl : v ≤ x) (hxu : x ≤ u)
      (hxdiv : x ∣ n) (hxprime : p ∣ x) : False := by
    have hxl' : n < 2*(2^r * x)^2 := lt_of_lt_of_le lb
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) hxl) 2))
    have hxu' : x*x < 2*n := lt_of_le_of_lt (Nat.mul_le_mul hxu hxu) ub
    obtain ⟨s, rfl⟩ := hxprime
    have hsp : 0 < s := Nat.pos_of_mul_pos_left hx.pos
    have hsL : s ≤ L := by
      by_contra! h
      have hbad := Nat.mul_le_mul_left p h
      rw [sq] at hL
      exact (not_lt_of_ge (hL.trans (Nat.mul_le_mul hbad hbad))) hxu'
    exact noQuotient_sound hs hsp hsL hxl' hxu' hx hxdiv
  rw [e] at hd
  rcases hp.dvd_mul.mp hd with hp1 | hpv
  · rcases hp.dvd_mul.mp hp1 with hk' | hpu
    · exact (not_lt_of_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hk'))) hp2
    · exact rule hu lo le_rfl ⟨2^k * v, by rw [e]; ring⟩ hpu
  · exact rule hv le_rfl lo ⟨2^k * u, by rw [e, mul_comm v]⟩ hpv


/-- Every word starts with the 32-bit half-index of its first position. The
following 30-bit records contain a half-index difference and a four-bit
obstruction offset. Offset 15 selects two boundary obstructions. -/
def total : ℕ := 12164

def pack (i : ℕ) : ℕ :=
  (cond (Nat.ble i 47)
  (cond (Nat.ble i 23)
  (cond (Nat.ble i 11)
  (cond (Nat.ble i 5)
  (cond (Nat.ble i 2)
  (cond (Nat.ble i 0)
  0x46521d8d171cad145581ced1491657422cf46507b9689413373dcfe0ba773f4e3e5cf902a593e1e9f14f08ccc93ab3988ce79e15139b330dce6ccc293910df44e12e44737baa70cdc22185370885dcd7cbe033582c4d4d4b3a1733e29d44ceeb4893313fa44cc4fe833313f9d4ca4de3331a9d0c4be073712eaf54ccba2f0972e76b614b6491a32cdf44dcafc90672bb9bcacae3d6612afbdeecaa89f052a99faa4a9e7d252a79f45ca32fe9b27ccb5e49f1d93327661c4c9d4a98526ef00cc990e4d52563e36c8f499d720ca5564816c2371f5e76dc749c62b1d010e84703197b1b5617446abc7b71a7d3a4464e17931932b9ac5889841161d2bdc57bd46115c367ac569e8371592580454f76291473a15c51ce849144a1e844d70d01135323844a65f05112fcec443f11991048a02c3f834c10f47c5043a1cf110e0e85e437d28f70d69e5cc33768d70cd00f6c31fd0270bc0ad142e3dd590b2f371428a697309f56c5c270c555098b1bcc2568557076d13e41641e13059078141304fa10423cb9c0faeac503debd5c0cb9c5b032d2f840cab6290329ebe40b84137028fc4dc08a1d05019ffa9402349890036812400000c6000002e000000aa000002680000086000001e0000006a00000160000004a000000e8000002800000068000000a00000000
  (cond (Nat.ble i 1)
  0x64553bad90b07596295990586c7b3760b0b0457a2fad35e052545776f9f55ddbe79d75eebb15cb411ad704e4815aed3e856bb4f935943e8cd5f775a1579e1a25558fe375563f8a551eff255449b3d54efa9d3539af9954da4c4352d9672548e76835235bedd47d4fe7508e7edd3fe9fe14f9fb7e53e215274d340ddd325de234c97785530f83b34bdb3f5d2f6cfc94bca10852b2fe874ac6d2c529f3ee149f4656527b0adb4988e3d51b3017b461940851635ebb457a45d5143b0b7450ec2a5143b09b43da43a50f690db439fc74d05e1df9417573ecf9363d13e1294ccf34f3f33be84e84e5d18b137c4e86cda2c037361d19d4d61894134bbfe9cd2eff9134bbfe0cd2eff75339c5114caa3ae5309875a4c138b87304e2dc4bb5b8cb2e85c0d4b38ff6b2c255194b00732b2b16ec14a3baa15285f60849f88d67261c3c148c623eb2307105c8a83389225f469488839052120a45482f1445200f6424803d8fb1e46952c72f05651bca86646c5e4731b179194687483719d21f5c66128731984a19465978751841e0045d9f54516d11b5c58b58311605c4dc4ecd773139188444d483f9131df48c4c77d1512dbcbdc4b1f4d9107d88cc419fb390eecfe143b76b0b0c19af042b8cb9b0568eed41258e6b012d9f1404b67b7001113940000003011a9170
  0x5f7f1f25773f6c95dcfdaed71d6a775c6690cd70fb23b5ac70a8d62df2f757337b155cc27f154c38e85530e39352c009ed47046a350f33acd434bc455032ec953dd71eb4f054fdd32c40eb4bd8131d2b9d221498199e5249d1b147d044c51f40589453eafad142818144a17b051285eb344a17a951285e97444f80450ed069b4371aa950d78749423593d5080aaab417a3f04f7127e93dc49f6cf4c9b393cfa6fccf3e9be53c7f4f84ef5edeb38128aa4df2faa1375e1da4dd7875b36ee20d4d7ccc7b35f3318cd6ac2a734ff8624d171db933c8f114c845b932fe0f2ecbd9ce792db3b594ac1dc232af3cb4ca9be6592a5d4a24a7c7c512954fea4a48cfc928ef1a24a3bc67b28ef19a4a3bc65b28dfb25c9f3129127cc4a0c9b1aa9925cbf90c972fe35257a5754919a56122cdb3948977351225dcd0488f538521048ecc830f82b20c3e06c7fe69411ff2df247b136151d859a4473a40451cac036470dd72b1c2a7c646f91af71be46ba46bfb7e51a4adf2064d05231909cb5c64272c91811cfac5ffd79517bec7845d9715b1703c8e45b6e3cb156ff15432b38b10a902b5c2842f6308db710c22827e30895fee42257fa10846d44c2032983080ca5c41f44df50472c3040ee95b7031e3edc0bfdd630272606c0786a7b0155fe24000000502b42bf2))
  (cond (Nat.ble i 3)
  0x6b26c895ac9b2176ab3a905a6f586769bd6165a19169965aef70d9561419652636e59273a23639f76ed8cf8ce361984c25859d7f7615a0fe582c30755fe3a3c57c582015c3dfe8d640428958f25f1d5d21a0954439dd54b917c950ebf5c53d0de914e1509ad34b94d34c35d7dd2f77ad14bc4da8d2d293a74adba2652282ae347828e5d1aa694946552f55191a0114646800d189afb14620a8ad1704b1743a8575d0b7f7e142a6b06508e8e514185b2ad0433ad740e8bb8cfe850553f585e2cfa87e793dfa9d44ee345633b5fa7ecdf5a0c737a0b31cde1f2e73632e054d394e7734b029d4cc7636332387ec4c80e4fb30ee1544c273f95309cfe04bf706172eed6224bb7a1b92d916654b430ce52b5c7b2cad71eb129ed5b64a7b56cb29ed5adca52eb8728376b1c9a7020326594e24914f59124424cc48ecf07122b71fc48a7a765229e9d5c890ef932203aa548801a2321d6c594868d783213483cc7fa9b911fc0fe0c7d2beeb1d80bd4c6eb7f611ae0348c6990f85189bd59c5edd441160b6c5c56628d714dc8a1c4e6845b136e0d9c476397b11d8e58445de2490f908dd43d19e750e2df24438616190cf5001c24ecd67093b356421e03ab08267fc41ab44490661670c147909b043ffd8c10c89a3038a88dc04f2ca700b96d5c00000010434314d
  (cond (Nat.ble i 4)
  0x5191922d464647551169e9d445a7994d915255321f5194b51f30528b6f214a2c612523897e147661dad1d9875747469ddd1d0b63146502c9d1713c9945c4f22d144f6c14444f34d0d191f94325fba50b841a34145a05d0516809411774cd02ae71b40aa268d010fe294043f845010fe033fc5001cfd2f6553e656e2cf853fe93d0bf2ecf1b57f33c376eccf0ddba53b30964cecc25853a19d09ce8674193a15fc5ce5e4069388b2da4dfe7c5937cbb70cddd04fb376fd45cddbf5093767754cdd60b0336b497ecd92ee6736132a5cd84ca8934ea415cd1c72a933f53d1cc55365b3070fe9cc0c2ae52f8bc0ccbb509192dbf1704b280dd32c5c2b0caf2c7832bcb1dd4af099c328eef2c4a28d34b2888af149cbbdc126577964920fb3b23a9d4448ea750122e324948b8c91722c6e8c48b1ba232189491c8437ea1210dfa4c7e7a2911d9a8b146afa3fb1a911a8c69d13db1a744f0469d13b31a6d07a4646935718d5ef9460f91b3179d3a0c5e25f1715a3de045625da514b964ec4c5364312aab7644a340c1123ad39c433447b0f94a0143b7aa050dfdb09c35e473b0c2344142e8763b0b53daac26386f70868869c20230350808c09c1c01a6304c70c6c131c30b033fae040cfeb730183331c060ccb9005cce8c007bb43001eecd4000000105e3a1e0
  0x6036cbcd806ab85601aaddd7c5a2795e78bcad6a72fe75a766ec5686b2895777fa2d5cff5c5569818a551cad315328312d4b266f152866ed54a19ba752866e6546e44c350a5b4153aae3214e8fefd535401b94b7b8cdd2cacbd54ae8b72d28d7727489c11d51fdfba947f7ee6d105dc3943a193950e864d7434ca12d0d3283b422ce4d508b3927414b0d9503c79e53fd509e4f4f00693c860d8cf2183553c1098e4ef29d793b0b7d0cec2df353ac48e14ea17f893a82b34cea0acc53a82b2dce9c80553a50ccace68c87538b065dce26cd13389b3414e11c66736e90a2cd86b8493596e21cd65b8793596e1acd41d4eb34096e44cea09b133a1a244cc9114b31c2744cc1da2f330768b94bd3f5d12dc99144b4693232c4d861cb0a5b4b2bdab01caa26ff12a677244a8ff0452a029fe4a2d709928b5c22ca1bddc32797e24c9d173e5263aff4498ebfc323a5d5d489d1c5920999bc482666e320999b54774e7831d1144c473cbaf91cdc54dc6ef41331b4f311c63c1d99189dc99c60fd60317d7525c537644514dd90dc5131aa311dc10544539fe710c5ab543f554590fd5512c3f554390e8b786437ea1290d376e842a9167709644124259103b0822a7dc208a9e10795601c164b1d10592c70c131253904be5a841008e5702f4f52c0000009072a264b)))
  (cond (Nat.ble i 8)
  (cond (Nat.ble i 6)
  0x77e8cd4ddea6123775c098dd2388a57472c8ddc962409722cbb25c8b2ebb71f9bf05c6d5ce97106a40dc31ae3b7083b7e5c06dc696f92ba25bcf8eb56ebc75c5b4cdb616ccb66d5a4b1669687a8d9da066ddb67f25fad947ac73651eb1959254e21648c098d9230255632bf0d58886e416221b8cd82073a5607aaf957f654cb5fd952dd7eae5855e5b461d78b06555e2c191d77b1d315d9c67c5704de615c13794d6f518a95b689f5d6ce7c4b5b0a4be5610cd5b57fdd3655e1b23553dc9d8d4393ac54dab496535b1e0b4c7d08cd2f4777b4b19170d27f850549b094851f41503478cbf951d488f344b84a2512e127b42659f5d014b5c13db96d0cf505ad33b067324e183b253667329cd11bedb3446fb04cfe771b33f9dc2cc56064530525494bd43fe72add0c2ca67c451288ea45ca16b1bb27c39404987d1c7260a598498155b125a5f88495466532416160c8c40e6321746e0481b43d71e3a3adc73f75891ab750146307505174202dc4ef01d911d30eac471845911380314435a8a710d6a264415b6cb0fdeb5ec33d94130c73135c2af17d30967009c1990e01066437cc1990de50664375c16b4ff70589ffc41627fe30589ff5413eb2b70416132410584bb040d17cc0eda503035d87d409ee8c300ea616c03a9843009e0ed4000000108af1134
  (cond (Nat.ble i 7)
  0x68eaa185a09a657681e5d5da0797416808b80d9076c1163b58bcd8eae577639f35958e7cd516349981d8788a1b6059f68d7f693015f0cb84577c5f275ba42c5d6bbc69359c9980d66976bb596612555758dc954c7482d4e6c90952c435ed44e0beb507c83cd40ffd834f84cb9d38da0334a5328cd2499fb5490f88251c6b6e9458bbf2d160b7f5455912a50ab79bb42927a25097ef734058de45016378340251724fe381913f1760ccfc504093ee82fa4f9a7e793d2f65c4f4bd9633c3929a4ef1cfe13bb0a894e9a576139f8c56ce2dc885388804ece22012b37638e54dd2325334799fc4c07f2e530183e94bf008232dbc0f4cb36994b2cbb6cecaca61cb2b037bdca9f35d92a0f015ca53f6db28edea84a3b7a9127b4728c9ed1c95274a9c0c9b7a09b25b55edc9692f872558055c93d22d5237e3f848df8fd3233e50848a1733921978524844c277211309847fcdc911e64824478a97251e157d6c76934f71bb19aac6d6c4bb1b1f6ed46bbba651a7bda94623497317464654582272915d0e1445438e29130d93244a3ce3911c683944483e3310302f0c3ff64810e13719c33f9ea70b43dd8c2b32d410a5577a4236ac9b08d1a1cc234686108c74f1422cbc2b08a57d941fefd610799cb4c1915a9305ff786c1202d5903bcd4dc00000070a972e40
  0x69ddd445a77750368ce5b55a2efbe366f73aed9a320b965dde3dd97778e165dde34d97778c565a65edd93e127164e484c58c1bd33624ccae58852f356214bc9d871b77b61c6dd8d84d4a6b607b4ed56df45075b75bfd56d382795b4e09ad6ae2cd758c4ee9d61b7c2354c871c54a413e3508e299d38adf554d3d85c534d8c954972c6e522f3bc5464c3e2d19071d74606766d1819d83456c9de5151306344ff49e51325c63449ec79d124b19b445587650b2b8a5425ef2e50177ca13fb1ef04fcd9df13db4c72cf3985c93ce616c4f2616c93c8e3c5cf067db53b7c6dd4ed811a93b3dd2acebaf9b53a7ebbdce8782233a1e0844e841605392a6dc4da18e1336687bdcd903ff53605e4a4d21b0eb341a336cceb5ff13373ade4be450992d44256cb5109452c113d6ca6231f728b3bdcc99fdca523977b448a26c832192fec47eceaeb1fafc8dc7e9e6591f79f3047926ae31df2dd5477709cb1c4327cc6edb5fb1b9d7c646e75f0b1a66101c69983f11a660f8c66137171984dc2465f27771883eac4618d1c516724a445790e3113b2079c4d1677113459d8c4ba06a51176ae6c4557a6b10cd698c3ee539b0ed0da5437057b90b967ddc28281830856eac4212f253080a9ecc1ace2d1066c8aac10421fb03bb904c0e085b50108da9c00000050c3ad8c7))
  (cond (Nat.ble i 9)
  0x54e0445550d3227533647454c5beb152539e1d42a998750a89e053f84d834f78e125345f4874cfcd60d312a3874c4a8de530597d74bff04ad2d7aad549ae1545206d79145a71ba50e39b81435b43d50d03ab14340ea8d09fdfa541f3bb1d0454b8340c00754fde88f93e5cd7d4f94d2593e2b1d04f5363673c27a98cee16fab3b20f59cea37e7737cae5acd72d82735078744d41e1c334a25154d1e6f5b344e2c94d138b1131c3df1cc28fc0b30a3efecc17f88b3047464cbe2e4d92f8b9304baa27832d54281cae13c892abd2594a860a5529fc9264a7e94d1291928649c22aa72587ac2c921288b2484a1cc902b92b23d766948a6c7ab2278309c844a38320a690d47cd925b1edc1a147b706771de6b72475d27d51d726d2c73c89471c3ef52c70e3cd71c1407cc6cde6d91b0a5fc46ba44831a4909ac692425119d5ee9c62264b116e708ac5976deb1577522c55dd471156a0b0c545e7a514c73fd44fa7f2510f639543dbbd650f6ef5443d628b30f00a86431b80150c6d41642eba1670aea0b542938ca70a4e32642597267094c20941d1302706d6a2cc1adfca90698328c1616ccb0447679c111d9d904325fec10b42c303c9feec0f27fa903c9fe440cf6c33033db0940a046a50262bdc4087b6c7013b554404ed54300356ecc00000050de25019
  (cond (Nat.ble i 10)
  0x7a187945e594c99794f121de4418e178ef86ade3be19977fe3e4dde6a16777485aadd97a429757e59e5d4a013b74793d9dca5e9e97261ec25c987afb7220de65c2530536fac8785be211636e74bf4db86bc256cd7ee55a16e367685b8d659ef68556794c7859d65305662fd39d8ade22560cb632d81abf7760000bd57fc99b35dc9e74577279c35dbd1b0576433215cf932dd71c9c9b5bcc6d955e81a2555b8548551b882953a3964d4dce56952782f9d49e0bd9509f76153ee8ec54c57fbcd29d3a534a6b866d24f8e1b493e381d21d1aa545af296d0e2479743891e250c943e94094da44f7f8f193ba74804de0f6e136e2a96cd8a8ee934b7ae24d07085932f5ae04c5fe11331096c24baa08612ea8214cb9e81c92d64b344b1c44592bdd2f84aeda9292b10a02caa7e5292944fb2ca187da12802a7d49148f9522c0d65c88e2645223898dc88e26292238986c88e260520fd2e6c7d3c4891f3542dc710625319823dec65b9df7177a07145785f691579c1cc50ca1291431595450c56471396320c421b2b91014800c3d347130f4c302434914f10cf2898433040410ca68d1c32962690ca586d431a12270a8ff504297a42109edfe4425bf4e70739065c1aa4fd70612dc0c1469a8901f2d9c40380e6900b4ea24000a7490000005c00000090f3635cc
  0x739dbbd5c7cf68371f3d9c5b88bcd96dfbfb15ab0b88969a2f99da5f3547688b310da1796516728055d9c70365659a72559669c81656616a593f427963e09aa58f715f9637c144d8df050562fc159d8bf05596222a205830635160c18d0d81c11eb5f7cb6ad7c903975b9ad3d566702575989dded5d27557565dbdc5549c5614ef355e5384e3a94d729fad3366e094cb4bead2d3f9a149359c6d241071148e356d519fa5c94510a1850ffc41343ac43cd0dfa7374333bf0509bc5e54052295cfc1205b3d99dfdcf6677e93d328adcf4ca2a93bd4ca4ce32327137c57b84df15ed337c57b14deb9f9537ae7e04d9e53bb3633132cd8cc4b7362a2e5cd765b47358daeccd438a3334a4fc14d05410733cd7994c83ca69308a6d4cc209ac930765e14c10ae412e9c842cb41fc472cdb308c9ff79052793f0449a223a125e9f5cc96ba39125668fc493fab8723d02f94877b67320331ee480a44f71c62fd6c718bf491c60b60c677645918ab272c5c9b795153f5b2453a3adb13e75e044e91b2712d1d66c49a627712120e1445f0deb10827c4c3bea7490ef105243b1709b0eaa7a84395bcd30caee354295b1c10a56c6c4291e6450a36c65c2132717084040ac1ff279b066dc9dc19b72690664961c075f02b01841e8c042dec1005678240000003111e97b2))))
  (cond (Nat.ble i 17)
  (cond (Nat.ble i 14)
  (cond (Nat.ble i 12)
  0x77f4fb05dba4ceb76a7556dd94ab157618f6c5d33cae57490196dcef04377356cd95cb91f5b72e47d15c95d67970b66b1dc2a7fe96d5b734db181eb76b3e0515a7e83e3688ed00da0d5e1b675f3e459d7cf816700c7cd9b9c737667609a590da77763b0d98588cad6162033405866578760f9ed1583e7b375ff7fd6d7e9b9f95e940d856d0fec35b43fad56043dd557d66e0d5f59b75547c9e15511e2e7521bab6d46ef0d1513e0ae5431e2974f6ff9c53755ee54d605c4d3299b4b4c0e241530388f74ba262552e898874ba228e52da58474b417fed2a88b3b4a78826d269e68948d03eed1e26793464679dd16470c9452bd40510e21f342ccaca506bed414084046d0210105408105a4ff7a23b3e3694a4f6485873cadc0dcf1368eb3ade65ece9c5061380da8ccdc24ec734f15304d269247337ec28ccb8857932830f8cc52e3033062c6dcbb39c312e785f14b7a8f7329014d04a157b5525709ddc89bfb071f9573ac7aa65371de886ec6e501811affaf0c648f3f718fa25545b4a7091575b28c551f4c11547d2c45454c3314d096e4529186914440ce44da303311ac28943e2b7670f89e30c3bafd130dff436c37fd0c10d410f5c33f82090b6fa3542d8bc130a250aec14fc3570465a11c05f4ca10052832c014a0b3003b735c000000b12ef338a
  (cond (Nat.ble i 13)
  0x6c9abf45b06d0a76b794c95a7903b369144165a01c925680724459f2fcbb67cbf2859e57aa965841d4d90ba23963f7d02588cb68b5d86e86571dcdd35b2d1b4d65c89f75734edd55a1bb8953f2402d4dbd41352d9eb1d4a18373524f555548755c950fd326d3ea0f474f78540d3de14f54df5041535df9f94d68ab5d35a2ac94d2eba0534b9ea74d2e7a6534b9e8b4d2e79d534059054ce9ddcd306b1714c0917dd2bfa7014a3d630527d3437488513d51f9a47b478679151e19e3747765d151a66bb74456e6ed115b9a943ffc7a50fff1db4348d4cd09adb5741ea7d0d0397e3b40e5f8a501d59c14015f5a4fb39fa73ece7e64fb33f993eccfe2cf2ce6c53caefe14ec963733a5e839ce819f8139fade24e7b0da539d03604e5d0a47397428c4e1eed33387bb484df6a265371b37c4dc4e8ab339154a4cbb89453195abccc14de732d8de2ecaf2b8812a07ae64a63d7a1280ff75c9be9c272595808494e79b72406b6148f96c0523e5afdc7efdd9b1f8d3c5c7e34f091f10404c72a8a411caa28cc71aa8411b31266c6b334891accd1ec64b51a91711eb245c47abb14c3cee4427291b0ead092c36dd4970d2757843428b330c546e4c2414e79089a9c841d7e7330741032c1998ea906663a6c0ebe1c9011c8d24037bc3b004e6f24000000514d50364
  0x6033dd2d80cf7376011f8057f81cb75f401d6d7c4e2f95db0024575005675adc968d6b7259559152f2563ff9d7581d178d5ed775357acca555a899f355b6311d51f12f75408e2454f968e153e5a34d4f6025552f7644544a16b150683e8539e5db34df8da0d37e36754d4d16152ee49c94b5fbf552aba30349bffe1d1b44987444736050b751cb41930504fdf64e73e72aea4f8682433e1a08d4f82be833dc9632cf4de1593cfc1accf383ea53c6b53a4ee11b4b3afbcacceab5c853aac8d04e9ddd1b3a777404e75179538f5c6c4dfe2dd33717fbccd9b7061366dc14cd6f2a6135bca94cd6f2a4135490044d4df14134ee121cce0e0e332495544c72ab8531aff084bef77c52fa7286cac35b692b081a5cac2068929fb256ca539d93294e76149fa751b26b1faa497f2cc5259ad40c930a2a52260724c878de7121d5a994809f7892014068c7fee1d91fdd8fa47d743371e232504732ed211a97024c69308e3188ff31c5d9417713faaf6c4fb19a512ed3a944a2b579128ad5ac49243f912490fac49243d3101d43e43ea7e950fa9fa1c3dff74b0e25660436777910d9dde0c35c42150d170ae432d93290c8fa35c3069e730bb84b64261756b0954cecc2300e89076f7acc0e23031021525240703f09017d5a5405ba9ab00a02bdc000000316876e62))
  (cond (Nat.ble i 15)
  0x6ca3658da8473696a11cd6da7f283166d5f1cd997d04b65d083d597420e764f7e31d8f4e09761d9b2c57de7f855f79fddd7844dbb5db7ff2576dffbb5ac34c9d69f366b5a4c5f556653a0b5823f6855cbe7c556b97b0d597b9c7565ee6e55563d235485c65552171875478644d4e4500b51b845cd417af6750473b55411cec750391e1540a2ac55018760d4061d754f8b06dd3e2c1a94eace3a53ab38d14d3c3055292393949e34be51ddf4d7453a194514e864342bb076d02848213d4957e4f4c7f433b62a8e4ecf1bf73a095924e64e405374d4adcdb1e43b36b59d14d7faab735f604e4d156c35321c2e8cbf7a65b2faf37d4be515f12f945784bd292c72e76920cb6e9cdb2db75064b20ce092bbc3fdcad530712b54c18caaf63732a46826ca8d6d532a35b514a75754b29a7aa5ca272ba12866711ca109745256615849282859249c01d48f82b77236bd7d485dfb23204bed9c7913d071cbec3dc72fb0e91cbec36c6938f051a227c9c664d639189bd00461fff53170849545b9990114f76044518fa9913efd48441cc2e30fed6c0c3cc76950df76e8435be2790d67dc1c339d7670cdf282c337c9f10cb66e8c2df22cb0b26939c233472304e412dc130770904ba0ad41175b630322c32c0c330d102e87d0c0697cab00f85ec4000000b180897ab
  (cond (Nat.ble i 16)
  0x83a3a5e60e68e31839a388e050d93b81162fc6033d21580776915f5267057ba0be95e662c237998b045c3aa5b970ea96adc0fcc596f4c6a8db564c9b6cd46eada99f2b168c80a6d9d1d10766dc7cad9a70019669c002d99c8d99664ce42599338f166451ed59720be96511c59d93e3723647a05558c3764962a0738d81ca6635f6b70ad7dadc175f6b70257d65f115e73192d71c097359e5505d5ed2ad957b4ab2d48ff3fb51f3889545abe2750f86e8d3def5cb4f286b6534cf3f14d028e4d340a3854c53b8952346dd748c03edd17bceb7458a2f5d157b211449c8b2d12722b143e2a69d0f8a99943e2a62d0a788cb429e22c506bc8e53dbdad64f6f6b4b3d688a8ced0a32b3aea3504eba8d3339926a04e3218ab37f02accde141f5346e0314cbc70b332d184ecc1c96c32fc1b79cb8ecf452e18d52cb39eaa72ce7aa64ae9433b2b9de384ae611152a53a1d4a8449e729c45e94a626bbb27ad72e4950463123725d6c883b073214b0b6c6df752718a67cc455c3b1b153c3cec52c5e2912cef904490f53711bc24cc46eb59511bad61c45f08a7117c22643c80d450e4e599c30d29430bd9fdc42ee14f90bb64ca42c0dbe90a05e95c22b07e30804a264141e725037483540a531a30294c6540a5318701f2f66407cbd8b0092c02c000000119bf5a6d
  0x628f3de57f65b395f67d1857a2a0875afca7c56bd54b15aa2b265667bfcb599efeed640f9f358f350a563163515828bc0d60a2ef55828bb9d5fa9f5b55fefd054bb1f375249d7954907f2b51b0140d449629750fa6dad436146b4fc8d5853c219274ee718853931d8b4e106a2d35566e14d559b4d338fdd14b702c5d2ba6b2b4ac25cc5271a4d348b71b950e70f994306a1650a93727427038ed05a887b4129d5550258e073f14b8a4fb4aba33ed2ae54fab9e713e8af7a4f8306f93bd2f354eef34db3aeb0e2ceac65d33a9e848ce460683386707d4ddc0e993709f964d7de4ab35566524d1440a3336ebc4ccc9085333242114ca07aab30f843e4c18f5b32e643a2cb46351b2be2114caec4a252a46b4249dbc2d1272098ec99b44c5266d12dc99b44a924e1f40c929452b24a5146c90d2259233936548c6f2ab2245a9dc860beeb1f656b0c7d95ab51c7463ac6fea3871a4667e469002671770f4c459035111468a3ac51a28d9143b85dc50ee1691396b41446ac9ab116baee445881eb0fc19b1c3dcbe050ecdf98c38cbe750e32f99c3684c030da12fd433b79710c9c245432709070c9c23e4318f8650c55e7c42f6fa0b0bd3f6dc2f4fda90acf3ae4275df93093b781422b2607075b9a84167f31503e9cf4c0aa8f27007ccb8c00000071bd18cab)))
  (cond (Nat.ble i 20)
  (cond (Nat.ble i 18)
  0x6d156545b352c116cd4b00dae6f90b6af634dda9f0e97694ba1a5a4c92ab6853ba9d9f74f3967dd3cad9d704336708ac55980dfd363b869d5862f0576171c1cd8365e1160c2bd057a092815d5b42056b8bd115ae2f4056a1688759c5df65626d4f3574a162d5d28575566feac5587ffc954f250dd53c942954c7d3e54e367c15203045544a2fe751221d454138c454fcecb8d32944c14aebea5d26e525548e0116521ada7147495cdd1b799d7469c29851a70a5345dc889514848e1444e4e5d113938941f3ba8501125c7402ee0e4f9290f73d8e1624f627c333c878454f18cd253b08122ce7da49139da88acdd1184735899e64d4bc5f333255554c46d5eb2ed41684b7c27f12df09f8cb7b56312ba105ecad2db852aba6c2ca821c8129fca914a72dfa929bcbe44a68936929897baca0d0ae72662625c968577b236dfb0483605f7202fa6647de62091f6d656c7bee5131ef200dc7780e971b95e52c6d313571b18ef8c63358c918cd62ec61c4b671714fd645a270f91565c964559724b1554a05453b8efb149040ac4f180b112e26d1c4b89b3911e5cdec4185f1b101719cc3d210410ee8b4dc3735c2b0d179b0c3012f150bce1d2c2e3651b08e309e420be1d506b25714133d2b104174054059c80900afc8e401d0ce700000064000000b1d5e35bd
  (cond (Nat.ble i 19)
  0x75b85fe5d5ef693727bcde5c625cc3710a6f9dc3ba2bb6f9e32adbe409cb6f9026ddb9b2f836e6cbdc5b83ad996ded2b6db7b4ac969b1a31d9e6d4f766c4aa15937eee563833a6d881cc1961a068e57a5f1a95e13592d75c24915cb8f99d6e34843567d810552114755484519d5211459546833154ac82f751a8575d45c44a35103cc0d43ca0514ee9fd4d2df3a0748ad28cd218cc81450b2785124114543af672d099d7c542675edd068664741a198e506155214126fd2d03de40b40565c6501096f13f8f57c4fa861c73e9912ecf3c29753cf0a59cf25c5a33c971654f067bb73bfe7ddcedb20553b35e0aceca73013b29cbcceaddbe337580e4cdc89e9136cada94d90139134cfe68cd2f500b33cd2f14c3a3c672fda8244bcd6e552de3260cb7010332d55bddcb470bcb2bfee0dcaf45b852bb8a59cae918b52ae538e4a6068992981a22c9d9667127175fdc898374b2260dccc89283c321654a1c84fff371ed9c3a476e04451d4bfadc74468db1d11a304653350b18f734e4600a5111802940c5b91749151894e44fab75911abe08445e2b911066a04c3b49a090ea176d439e7a030e6f7edc321ee670c6f20042f66c9109488c042438ea907c7e8d41d33d2b06ab529c17330c102b52dc40ad4b6301ca74c4047098500de1b5c00000071f167a43
  0x880052ee20014a18728bc4e19d6fa58675be5e19d6f8984c5832613160bb82c198a60716d43814fb265eb548c17aa8719de9cc395787eceaddd7f2d577076285c79895371b3454dc3c86c770e1368dbdf33f56f419e25b4c107369c65c559ff95b567fe569d9faa9536648f76d9923dcb658f54058fcae2163f2b84d85fc5b360092d057b1d0bb5de459c5753d5f15c63556d6cbd7695b2f5d6d677e4f5592775c562e5d8b57ef76955fbdd97574f8cdd5bb55b756e316055825989559e9f6d524dc035444f6955113d9753ca37853e7ecbb4e8d4a9d38192c54d0dd18d338933b4ce24c8d2da51734b69458529867a14a619e4525328f147a3f8e51a3214b43c9574d063ae85403125e50079909401e63ed00798e93db47fa4f5b13733bc0385ce9bba97373a8decd5292652e6adda4b058b412c07d504ae6fd9b2adf0854ab465892aadd60ca9a1e112a236c04a7c5ec929f17aec91d27372392585c88e7ba5210625a48122ec71f32a8dc7ad35371d260f6c6c5539b168eb7945a3add115f7c0d451268e912d39c6c4a167131238e6ec439fd670f805d6c38702950b20b9242c3bc430aeca01424aa283092a89d4242f97b076c9adc1db26a9074bf8441d2fe030737bf4c1cdefc506f75cdc10cc63102459884076d0b300f2d24c000000520ee2484))
  (cond (Nat.ble i 21)
  0x7679c8add956ea975fe8765d69c9057597aed5d5a0f93744c286dd0b1e71742c798dcf68b5173d8a5c5ccb7b477164cc65c53a6b370fb841dc3e3bb7705c7f05b93cbb36decc665b2a0f716c3cb29dae0a9a96b71b3edadc6ce16ac26b85a949dd369e0db65a4c3b2768542f459f28e3b674ee895959f0636567c15594f182164dbfa8591132616345871582bff755fcbdf6d7e0bc735ea92b0d771eb695c7d3f456d85a4559e29b5560f69c55731218d5a7c8595675386d565a553552bf59d4af10e352bc435548f6ea3523dba454640f475163a78d44381a750b363653f63ecb4f390ec5340d62b4b98b9a52e4a5754b6208552c763394b197acd29c9f33495ce38d2395db148c6b9dd1b2aa61466d086d1063de9438abc65083035341c89255072248741c891e503beb253d1a879ce97e9d5363ea0acd78bf9b35a854e4d50b6a93410ccd4c9f4f6330d6bb9cc35aed130d6bb04c35aeb32fd086e4bf421ab299912d4a6644a7286b3a048b99c0922b0c3d481149372016fc54805bf072016fbe4805beeb1f28086c6f2a3931ad99ee46ae608b1a21d48c654062b17babae45ece0d916f62c94543275113f87e6442bd6891030d1d4351ea230b03ff9c2c0214b0a5c10d421a459706c220a414abc5103db92c405e23370159ebe4000000323119247
  (cond (Nat.ble i 22)
  0x539fe19d3ea7e374f661b253bfcb474e80349536061514d81850d3519e414a9608cd239167b4840000d1f9ea8146e6244d15dda79456cd61d1503a6344fb29251301e7543b53cc50dc17f343705f9507d86b141b609cd0537615412b25050345c1740d1702500fc4493f1e61c4f8da2033db953acf6cb9f13d005fa4f2b50a53c5ab594f0ee8253c38629cf0263213b7771e4ec98c9738307404d71437135c29544d70a54334e16fe4d2e97872f3c845cbb3ab432d28e54cb3154d72b0d2d9ca372f1b27fbec949fefb17261ab14c95bf7f524053c649014f0b24053bc48e763f9239469cc8dd82e3229f275489d07391fd192a47e500511f21970c76572351d92800c751088b1cbf3a947135dcb1b884c446d95a011b5502146b5fb711a9d19a46a7465b1a9d192c6a0fb9b19d360a463d1ce918f09e645f8ebd317e3af145b55a4716014b1c57d61e115f5874c5565681155959cc54dd441125ee964497ba4b1257516c42e112b10a66f8440033fb0fe9321c3e850eb0f9884d43e621270f3c11dc3c380790b538aac2d23bc7095e9814238d4e5077ddad41a70c8b06654b64186622b050f916c13e45230448e1ac10e61110405c2c40c12a6b029b7f1c0594247013995d40410d950104361c0410d790051e6d4012a5f7004a97a4000000324edd079
  0x7c36db4df0397c37a2c9c45d9c7f79760bbe55d75f7f975d7dfadd75b87b730e435dc5f4487712ed69dc0b2999702ca62db8a21156bd7376daf5cdcb687372c5a1cdca16873724d9c179a766124bd59131b15634678558a6c4d3625f352d87b0de961ec376d842d1db5f1230557c48c075f122fe57574af35d5d2b95731197b5bd8610d67e8ee95636d50558dabc555f378e54fa36bb52aa6d65355e8a74c8437852cc0db548c03bad22b7f974865711d1ed6aa947b5aa451ed6a8345d5ec1d11c710743859c550e1670142d5cdad0a95159428ebe8d05255e73e8bf9d4fa2fe673e206594f4913c73b79ef64ec071d13af48424eae2fab3a4f79ece48f785387e979cdfb2d293620caacd872dd13472b664cf63ff932b1d45cbeb7b272df1828cb4f7aa729fd280ca7f49f528f2f85c9fdf27126e00e6c9b8038126d8d95c9ab53352549a4c49424c3b24e474948cbfee32287d2a483681871e1bf58475dba031d022e246493c27191c16044f1fc7512d2225c4b48889120c101c4442f311016075c366f3a30ce775ac31fea890accfd4c292f2d309f9de0424350a709022784206da09076bacc41d3566706970c941505e67042a8f8c0e3c839032f7e2c0c60091023467ec0515463013104cc047ca4700bd5f1c02cc8270005188c000000b263de5cd)))))
  (cond (Nat.ble i 35)
  (cond (Nat.ble i 29)
  (cond (Nat.ble i 26)
  (cond (Nat.ble i 24)
  0x6360e74d8d839c562cf6e2587c1df361da409d84bcc9b60f0d1c582866515b2401c56bd9289593e71656390b3758954d1560fdd97560f9895565d32355974c5555d178b5541e11d51f9f495451436551450cb545142ed5136697544d9a254c192715236eedd47d8b2950b785053d749994d771a1532ff5294ba7132d2d9f8874b67e1e52b1721b4a146ecd2851ba549b5518d22a348147aad68d17d2587454507cd14f920744de06950fa509943e9422d0a82f9742896cc5090604941a5f66505878b34161e29501d81e5404f6d05000b1993e588444f7e150b3a72dd0ce8304a33828819cdae2ceb35f00fe4d32fbd13417e39ccbaaa8932eaa9ecc4d401930f320e4c23a0952e2473e4b769ea12c4b3264afa2c332be4288cab7def126c7b94c997eea7253aec6490ebf9523deefd48cf11d92246658c88eff591ff55f147f820371e862e44799aad51e42f18c76bbc091da27e146db1a411b0907445f5aa29174c129c597972b142216644e9f15313884424421b9831086e5d441c2b490f8a53ac3e294d30f5fbe0c3d4d5a10d63ec1c3267e590c99f92c2b1d7fb0aa6a4ec2a9a92909be944426efb8709a10a541ea30f307a8c3941e4b7b106b24cac1ac931906b24c2c1a4e255042d255c108991103ec128c0791787007c7fe400000072835f865
  (cond (Nat.ble i 25)
  0x8d92c6ae3498b618bd3da0e203a7d387c5e5461789af384b77d9e0cbb66b832ed9660cbb64b832ed8c60ace223828d048e038950380928b95ecb52437b04d15dead9fd979e61cc5e3d34b777d3ee0dd9fe7c3767f9ec5d634cd174ef84e5cec1475737bf62dca89a71725f3945c97ce41725057c5c8f872b7184222dc4961436fc38cedb8b07eb6df44585b4c9b336d326c95a85b51b683825559f168a76744862d98d8185663605dd96721936551b01d9546bf965046a1d9411a79650469ad7adcf755e4d94157772b235cde2d4d72f61595bde47556b2ed655acbb55d5cf04575722eb455c8bac3564f402551b46c350db9add436e6a94f4781453716f034d19cdc53269bb14c11c1452dc42b74ab813c5167e0874528441d10512d543cd1c8d03f47673dc14da4f70535b3a71ec2ce8f4d3b3a3d3484e88698b3505d164d21ef6b3432afacc94564331ccbb8cc5c1fc73071e9e4b747ea72be0c414adbd9952a96c854aa5b207298612c497e145525464d9c951935923ece30c8fb38b522ae778c86d2d4121b3b6a47ed76851f61378c738d0991b78155c66230a916ef7cd458fd3891612a44c483f665120fd95c4598fd5108bbc0c3f18e950d02fe9c31f37db0c7517c42e478430a891bdc227bd0305215ac40680cb9010e8c9c000000529c71f4f
  0x88e46bce22e288788124846195d66384ee20d613b882784b2384e0f9d8898274a29605c2ae1816706cdfb8f12b7eade0edf6d81897b0000e5e580bc778b000ede1471c97800378de000dd577ad0725d9fbb1b767eec2dd7e39e774a31d05d28c73372c37bedca5a3d571a311e5c107fe770412a25c104a716da608e5b53dfab6b66b9ada708ce36878ed65a1e3b4b68721b85a0b08f3682602cd9c6c2d9671b0b2d95a4da9643b122d87ba779602e0fad788c1f75e1b0d8573cea215c9b58256df7a375afff28566ce00359adad15666ce0958071aa55cf42b156758a4d59d62855666b1055100e435114681d3b244f14e6d081d35fc0294d7b384d32b26b74a0d8b9d258e0e5496383451f9d7a1462e234d18728e7455ee5851533399454cce2d153337b43474a1d0b12fa53ee0b7ccf21ed573b4d1804e79f739382f9a8cdf8158b37e055ccd6ffc7b31f63184b79a9e12c382d04b00d8952c036204ad4ab392b52ac84aa8217b28d9d44ca2968f727f035dc9facae9256ae94c9248b09246e1d1c91204672236b55c7e0d4431f586c9469857c5190166645a718051630640453ce833147531dc51d4c6912d66fdc436dba70f72899437353db0dcd4f2c276fa1508e381ac236e42908740ecc111ee5703ff49840e976e301ab88d400000052bff30a6))
  (cond (Nat.ble i 27)
  0x6c59046dafb83496bee0cc5afb8323695902ad95d2beb656889959471ef16204580d855ca25614db0458433f37610cfca58433f1b610cfc1d7c7970b5edf92457b6ea295e42828d77eb2a95d940ddd71e72375bd9a21d625d7335879bb6560b08e35796ad95538abc7541932ad4daafc7520eb3253fa4ec34dd9e80d34dedb94a7d5b9521c77b5484d114d1b27eb346c1f51d15a9c234406f18d0fb306143cca2dd0ad7aab4159f10d051af354129a4150296ee940a5bb6d01d39e53f0fc51cfad91033eb643d4f61120b3aeb4d0ceaf2a2738f76be4e11243b380bd654dfb9a1536d8b1ecd7d9bc7356c02ecd5b00a334d083acc8cb3e131d73a54c75ce8730c7abecc31eae730b1be9cc0c838b2fefe2a4b33a4652c4d369caf15b112bbd55d4ade07532b781d14a67463b299d18aca2c58e72744bbac9c9c1b7271166e4962cc13255f7ea49214c7723f1296c8b0c2b921994b0484c3f7520838c8c8198511202a88a47efafa31fbebe547ac6e311eaff74479f7d6b1de8a76c770055b1d25a0a4749681b1b1b141c6456c1b1682e2c458f4dab14ba96cc491509b117fb75444dcd150dec31ac30d43450c350cdc2c4b7fb0b12df8428853ab09ea08d427a822709ea0864202d619080b582c1d2138307484dd40ca03510101a3d400000092e24539d
  (cond (Nat.ble i 28)
  0x5b4ec08d6adf5f55a61bf1d679871759aef60d63f03f958ce80255e33125578cc45d5c957a356d064155a39d43548cc02541eaa994f22cdad3bd97014e11512d32e37914bfea6252ffa9714bb12b5d2d5292b4aa8eb452aa3ac3498d91ed24274f548981cad224c68b489319dd203408947af7d9d1e60a63471826ed1c5a03b4716809519ca15144f8f30d11825874161832d05860b140f4e445034d2a33fd8da9cfcdf1d93d1ab544f3acb673cd84104ec0b5c73aa81ed4e9cabe53987c0cce00dbdb38036f04de25ac336e52dc4d8c815b36320514d7f34f3356d9b54d36774734d9dce4c98d33b31bdf014c4f3f27308dba94c236e97305b0554ba0e2d52cddbe2cb376f772c6e602caf3a6592ae94304ab862cb2a624b94a97e4a929c20904998c3d1251c761c924856924191c1c86b4149210854ec80ae5131e595a1c7692b691cf46d8c73d1b551c28e3e46fe45731b98688c6acae511aac14846905dbb1874179c603ae6b17bd022c55bd141148f698c4d341151177d78c43ff791104e9d6c39dc4490e7710ec395ed570dfce42c350ec5b0d07d7ac339244b0c9c8d0c2eb3123078cc34c1d898bb06e514ac19a7c03062c57ac151c5010456414c0ca3beb02c9b01c0ac280b02b09fd4084aac3015b0cd403c50c900275f4400000052fd96d41
  0x686a606da12d03165e0f8959635da3656679959538b17653128058bed0e361f58e057e926215ec3b6957ab79335e25da157849e615c2bbdad6fc24275b74e3cd66c6e395803adc5600eb6356752f2d50536a15412f22d504bc7353f031d54d28fe1534a3f4d4d28fc55288498549ade915153b8cd446adb54f330aad330dbe14b8aea952e0b2334a199fad263d5834864469d202f121464f4755193d1c74550e4e5149ad7744816d550bcc71342e73d0d04da8f33e88c294f8857353a29038ce8a40d13995032ce6540b538d300ace2eeb7737382b9cdb91f6535e23844d4a133b34a96d0cd20cc9333fdb0dccd0fa95317d06ecc50ed3530bd4d24bc1e1912e416564b7610892d4bef4cb1d44992c679fa4b19e7db2bf54194ac340192af7da84a15c3432820e6449b434472630a604987eda924b5190c8f1c751201cba447bdadbb1e877d947916e9b1e3f00ec7790ab51d876ba4721f3931c0f10ec703c4291c0526646f4f1e91826f30c589c7e71215a364467501b0fee82643e2cbb30e71cae438daef70e1a550c3452b530c7ee39c31fb8d90c102f0c301743b0bc6bf142cf4a290a5de41c23e0b93081f8d0c17d09a5056ec3ac141512904ce8704105870503edd1140fb7437039479d4047b0c1005a1e1c01687790000004c000000531494600)))
  (cond (Nat.ble i 32)
  (cond (Nat.ble i 30)
  0x4fca82a53f2a09b4f5b90e53bddba54dc72a15327d9c14c0d09852f5a9814bbe08952edf03b4965582521e1b63478f554d1d5b4f74698b6dd1943aa1460e264d183898543e097650d4f5c74283874508af749417dfc6d030ca833e8ca2ecf21b6e33c5ea48cf17a9153bd7f054ef5fc073afbfe64e4f3c07393cefe4e05bab937692c14dda4af7359ab1dcd4dc273345dd764cb51c5732cc5fdcc619c47308d6bacc186b652e2c5354b7476e92db91914b6e46372d1776ccb45dda52b59481cad1ca0929909c8c9f3f2f1278a59549d569092755a3ec9d40d0725e54b4c90cd89724096adc8c014e3212df8cc811a8411fdfcf547c9b3c91e62e6cc798b9a51e62e644782e7b71d5d2904753bf6b1cf623cc728750b1ca1d3d472874e11c13ed1470347d71b42e924664da09199367ec6528a9318ee50145a942f7155876a452e5441135237cc4cf32a111d1f84c45d0ba311240fa443d0b8910f42dec41422b310508a94409e7250ea37a94389dec10dff3a2c3362ab10c75765c3025f850c097ddc3025f690bf053c4280dbd50878256420d1af107d25ae41cb92db06ad7ecc17ef07305c74f04171d3b30570344c144f5b70513d6a4144f59b0442ac2c0fafc8703e96b440fa5ac30292f5ec0a4bd6101fd014c047d13300033694000000932eaef82
  (cond (Nat.ble i 31)
  0x7a8147ddde6841177038585d354fb173a70265c19b3a37065ba45b9e6bab6d9a89ddb5922cb6bc20045a557e0b6707762d9c1dd7966879c2d98470eb658b34e5937b6c964ab7dad8fc302361d72fcd84adde15e934ccd79cd2e15d5e098d7490b435d242cd56ca7a6759228855622c2b5552f0b6553e33a55415ecc54be126552b0701d494e1855071b6d540e6da55039b65d3f6dae14ddcd08d37734154dbb466d1baf8f742480b4d06bebeb41a9cac4f4529393bc9661cea642b93915dddce273e6b385e3e8cde6c3f736375ea4d824ad533c1e4accec1775330d0a64c9a38253147f58cc164cd3300064a4c00191b2eaee7e4b5f38832c3258acb0877812c21ddccb0877652b741baca8aed152a2bb41ca4f0f29288c030ca1fdc79279485449dfc94b26fed354983ad7125a9554495ae2c12468046488950d92225432c87209112144f2dc82075c71fa850ac7ea14191e71d36479ae9d71d7f4ad475dd66b1d77595c72dab7b1c6ff05c6fab9111beae40c6a4a5db19ae8a0466ba27319ae899464927a71891c4ac6247113179840245c2fb291695ded4551bf0715267adc4f530a91095cd6c41b570b0f77d1d43c7c7f90eff5fac3bb76970e12d96433869c10c3c729c268b00308a070ac21efe27032e459c09c20e301e0ee0c0000007342a198d
  0x6e84d945b8611156d5d598dab278d569d2f995a5ffda968a5ce1da2935196740dc959d037176725a8a595830f56560c39d8d9d3a562c0d5557cb32a75cf7a8d568decf55954beed6552fa157620ca55a235455688d4dd55be01955533e855460989546628a540afbdb4ff7434d393f45b4ccd6a653335a8b4bfe3c452f45c514b517a8526cb42949b2d0451fe3c29475f78951d7de1746da39cd1b68e654695ba5d1a56e814359781d0d65df942d37dd50a253f541dd352500039413e207de4eea89e33ab48594e8fc929383572ccde5f3573797cd04dc6f9d533d39344ccfa4832f96ba84badfe572e15944cadf59932b7d6614a811531297fdf5ca2ec669287bbf94a0b990b282e63e49fd9c1b27e99f2c9fa67b12776c2049ca279327289e149ca277726094e8493b187b24ec618c8c932f521c371c486b04451fd4e9a47db85b91c89839470ba8a91c2ea26c7074f851bf5cdcc6a3b42719a8b29c650eb991943ae2c647ec1118d9ed545d7108317113c0454c5545118bbe0c41acc4b0deb1eec36ced470da901ec34592130bab07ec2e07f670b19176c2983aab0a60ea4c244320b088bb26c22154c5085fc11c1ff71a707c8ec6c1f23b01079ea18c1a1f01b040b6204079bef301e6fb840410fc50089a39401fba9300256e8400000053614e334))
  (cond (Nat.ble i 33)
  0x6c0da805a8e9a4b69291e8d9ca603966c8cf2d9a762676645918d92bf253648b4a958e0daa162e43ed588f86f1620a9a557f531e35e2bf48d7490fab5c44a25d6a094775a415505672113b59a87995638578958bd1385629903b56dd31e557a6ea7547574ad49c03a55188d01d4414005509d929d4201f73507f6e0d3e074994d0afea52c0703b4ae37005248fff94923ff851a28855450e7d4d10b06c7442c1ae510b06ab441765ed0bbd3c742a627ed0a989e74209862d076548741d5695cffe4c453ff930dcf6161573cebe054f1c7dcb3b8d4c4cebdc6a73af3600ceb735f53a167864e6def2539b44614e0e4a19376d8694ddb6197370a2504d7a8421310a7d04bd094312de3a3ecb5354d32d0283cca9d770329a626a4a69899b29a6262ca52963728738c14a1311092709cb1c98c7a1725bae0dc95dac0b23065e9c8c1979922a864dc8aa19292236b49485dc2d71c010f4c6cde9e51a78a00c68a83891a12191466ed3e119775a246196bcb16b9d6a45a177611685dd4c56f77c91570485451839a713549ac44cf8cfb12fb1d5c424d04910718b543f2d0870fcb41e43f2d06b0cdb4804336d1f30a87c4ac2512517083cdbc41d695c1075a56cc173df4902c07e4c0b01f8502a379dc0a1bc730286f184042e6bb0054d65c000000b37d0feea
  (cond (Nat.ble i 34)
  0x773bca0dd7a9de175ea774dd5d5d5b74776bc5d1ddae37063b98dbc821756e12ba45af6e5d56acf1085ab3c4116933baeda26c67b6876e3e5a0d7011680d45259bfef816599b325898f83360fee7e57f214c75e13120d784c4755df011857557cb75c5365256df16d75ad1ca255f610975744ae8d5cce2d357338b055a0ac095682afed56be397556dd5ad552e833554ba095552e81155045105528e1d35240bd2d4902f335203f645404bdf94f902a8528370c148ffb3551bb194946ec64c51a1b1c94686c6ed1748f25450ac20d11d2a17442f741506e3f973fc4401cfed69f73e932cd4f8da7f53c7290eceb839f33a507804da1cbe3366cac5cd9535573559fc04d4e5fe134e22bc4d388ae333c4fd9ccf13f593396b7e4cd74ce7334fc7eccd3f1e132116184c58fc512de421dcafd1f272b532194ad4c8572a7fbb849ef25b9268b2f6c9798565248f6da48981ce31fa7f424768a8431b8bc71c6d78cb31b5567ac6c06f711a7d8684627c833185547545f817c7166d1cc4584b7e71461f70447f36c10f6022843c9ac8b0ec4ebcc3b13ae10decfb242b8dad70a62a76c256df67095b7d44256df43095b7cd41681ba70476c7e411db1eb04153bac1054ed103fb3bdc0d0c7db02e94b8c0b03ed1022df60407a44e701ab1f2c000000339842559
  0x722f4ee5c8bd3ab711aaa5dbf875276fc71aa5bc47d236f11f445b8a70836dcbd315b5ed4d56d569385b5344076ca5520dad8ba776b62e9a5aa22cf56a601eeda846bab6a11ae55a3f42f568dcbf0da1daa5b684d4b2d94416ab63c364857f677275fc7ac5d7f1eb095f9cdc6577c33815dd8ab95766e96b5d9ba545710f0b95a6392c5669eb9958b769454fe74c7514869a542d5e7550a37345428dcc35044a9ad40c54eb4fead61534546374c1af42d2a662b749fecee5275177947a612ed1cf94a94726501d1ae503546b9409d19a8e0545e9d84d173e827458af58d15e2ac744f9c76508571cb417b54ad05ed51341567065002ab43400aacd4fb3c1093eb05f6cf7e7e633dda6ae4f70ec713dc3b18cf1ba71b3c5ed6ccef991033bb4ef8ceaf7fb13a16bbd4e65122b38401494dc9ae57370ac64cdc2b185360c035cd3574c334d41d9cced7f3333b5fc94ced7f17339f5f14caf6c9732af2b84c6ce1532edfb8acbb58ac92ed62aecbb58aa32e69f924b812bd52dae3bc4b32fec92c8a0a6cb2282812b8f92ecae2419126aa318c9411995248379c47f989eb1f7a72a47d0364b1cf226cc6e78f0719fe5c4c4dfd0b7137f42a44d2112b1036798c3c5009b0d7c72dc33399990aa6b9142880c57075a8da415ae1eb0195aa1c00000073b6ce443))))
  (cond (Nat.ble i 41)
  (cond (Nat.ble i 38)
  (cond (Nat.ble i 36)
  0x540e0e0d4b0ceb55285d89d498261b523d006d3db32394f3e7f253cf9fb14f3e7e8d3be5d374e4ede9d379e2cb4d955d8d3621fcb4d458f8d35163d54ac324552adf9a34a6b74d51ee772947765c4d17d30914593b9151512845442b15ed0d9da37433e5b6d0cc28194319628cf8767753bff6b2ce78d4d538479454de4a0b9378d7d24dddaca137582444d6e8e233594cf64cf3c37933cf0daccf0cca5339f98d4c49062331241854c19d6a7303efce4c0c11812f8be7e4ba951d32d9e6fccaffd4552bab59c4a91132b28fdaedca3f6ba9267c979c92b08392451daa48e97aa32394fb6c8e53ec1233a239c8c489c7231226e4847bae320de361c7d94f331ed2a46c7b4a9031ed2a3d479c8a111dacedcc761cd771cdbe1e46e19eb51a0cd11467c703118d8248c62c5987171d33ac5c74cdb15cf97c4573e5e31587dfcc55b69a3139750cc4e12ac9124c700c47c8563104f86c437b1cb90d18d654340d0210d03404c33623630cd88d5430f58b90bbebad42669563093cee0c21dae4b0876b8d421c34f3081f2b841d23a750705932c1c164b106e9fcdc1a62647054d1f8c15347d5054d1f1c14483a304e144ec131ca8304c729c411d2ee503c759e40eff58903bfd5ec0eff5610270a79c092a5d90203470c0264d67000532ac00000033d36ff5b
  (cond (Nat.ble i 37)
  0x56a2a96558b23e1560e53a5568808b549195e54c55c255293496d4a4d24351d1726d468e455508340c5370ddf34c156d653055b4b4c05ae4d2f725e74bdc976523df57748df5fd521e9f4b480f40651ef4b9147664e6518a385b4620bbad15b3047451e660512c6885443c0d251021119429253a504341353fcd078cfd7bd273f5ef444f7543453c8aa904f22aa333b944d9cee2c1753b76e9ace882be339ef662ce5d241938238154dcc70d336639ec4d3a263734c28eaccde32e732e1aac4c9ceef932567314c959cb73122b84cc41e923303f37e4bef61812f38b144bb6be272e03cb8cad6baa12ac2e6eca97c0e92a08822ca7a9e73297b4dcca4fca19293f282c9e2d3a7278b4e449d1e76b267987149603cf723d39be48cc2bf1225483247b56aa91ecde8ec7b37a291cdf8a9c7190b711c62e36c718b8c31bbe14dc6ee11c31b9daec46d9ce3718444f9c59afe5513a790144a16ba3124d75ac43ef1071056d6d4415b5a71056d66441495270fe66dd439cb3230e5dd94c349d9270bfb38542fece070b7732142ddcc770b2866ac2badf3109808d842554ae909240b8424902d308b9a78c20bba5b068177ec18bd46305faa784139db2704a45d0c08bb193021a7dcc07dce2301f7385405a799b00a05f0c0244e47002621c400000093e923763
  0x6719ef6d9bb5ab366b7aa2d9adea77645006658cb9f5161830cad85d2651600de96578928415e23ae2576bc8035c93e0056c28e1158d19f2d62aacfb588a60456074c8155635fc5558d7e35528aa15547a0455513fb1d51de86b5342a02d4c0f39150d0766541eb4475031ef853f077b54e3b5dd5369d2694ca1c4ad32871114ca1c40d308b1194bae856d2e965914ba5960d2768f4349cad7dd258ead148835a0d220d67147c7da551f1f6814790a0ed1c2767346b78c651612307439cbd8d03564a53eaea324f70d3573da64d84ee3f6493b8fd8eced054033a970e6ce81c47339dd952ce6a96953811cfccdd1a80336e263c4d3084e134c21344cf384a532f6d14cc9ce1c330ac2eecbf8c5252fb51824bed45fb2f93808cbe4e0112d6a44dcb2d7b652c142f64ad8a2572b05f58ca8f38672a12dee49ddb315259b782c95f3bd3234a5d9486de4792119df4c84677c52058c52c803dd671f9cfacc7bdb48b1e2fe56478a99f11dd66c64766cd971c6367647137c251adcd9446a8eee718fa77c461d023717ee009c5fa50c3168554d453eda391235c8ec48b44e30f95418c3e550550f8f2b1c34808590c8c4e5c32313890bc200e42eee7710b05c74c29ae705088462a41d87f5903ccd5940e7ead902edff8c0ab5a070132220400000093ff8d785))
  (cond (Nat.ble i 39)
  0x73609bedc0c799b6b2fef4dab67e776981ce95a6073976981ce25a51f9e968757685a09436b68250d659a7d3a965bdf825965c3eb6493f3cd8fb936763c05855857d5e360b348a582cd21b60149f8d7bf18715dcdcc5d73b37db5abbc4556a4b84957bd0f555bc2e81565f2595597c957565f252557b9bb354fd802d50fe01753d4820548bb3175128ec05443b9454c17fc0d2d995194b28239d28ded574a018fad242b033490ac0952403c5747ec855d1490c7b435fc20cfd1f2473ea586e4fa961ab3ccf942cf2edbd33c116524eef85013bbe13cce86e94939c4b284e712c9339a6838ce681f413965dda4e59775b38d6c124e207ca73849855cdda6b0936ee5f6cd7f8ef335d4594cd2e7043345b2614cc2193b3147b06cc51ec0930af9a94bd728132dae158cb36047b2cab34ecaca64c12aaf12ec9fdfa3727565d949cb2c93252a45c4937aec72454228c8cbad7b2294d44c78efa191e3be82c67d434919094fa45d55787168f90845908271164209845696ae1138c2d244a2575b11c6362446772711121d5243f32fa10eea2b1c3b9ff7b0c7a960431ea57309da794c258edb709242e64223258b088c95c41f67fb5060256d415d8049042b94a40ca0ecb02df0c8c0b0abe902ad4484095aaeb01f7c81407df1f7017c71dc000000b41959d56
  (cond (Nat.ble i 40)
  0x823c3bcdfb2ba977e4adbddf39a29b7b780f45edd62fb7834338dd8cc10375989415d41552574566bcdd159ae570cd1345c1be6f96fe114a5bd4f1e56eb6c84dba44a476d7afa259cd338965bff4c58e0877b6280ae05843b5e160be6da582f9b5b60be6d0581483495ffcb8057b87dcb5eb43b05790ff695a86d00d6a1b3f559ede2656023a0557dde8cd5b9a4c756baa51552c85434c4e901d2cbfba5492ddc1d24b76f94711bf5d170415144c79f250f2b5e5423028cd0480e37412038a5047763940a40b24faa51db3cc0f1a4f26fcd53b7fa324edef7413b7531acedd4c51376ba1a4d949b653618115cd5d9adb3552bb04d48cf0133b728c4cebe99932b55dccc450e5731143924c0d75033021c314bc872652e45dd24ae64b952b7bf114ad9d3db2ab89a14a5fd3a1297f4e44a37a13527a3d4049e8f4f127691e249c60d0926b0b04c9ac2c05269d01c49837de324966fec90c840522b7b58c8765963210f3b6c7f852e11f8fd9c4752dac91c7f19546867e4719a7f1ac65418f1178978145cbc28b16a8840c58c7f6115f1301c55c6ae513704e8c4b3b8a711d0265446097f911825f8442266c50ec353cc39a2dd50be861242e5990108e6dc9c202fa69048c119c0e064bb0160fd0404def89011af69c035e4a300d7925400000094364a8c6
  0x833f2fa6075ef6981a7be9600caed17f8cf185fe33c517f8cf105fd784c17ec4a185f6d47197d2c5d6df31a8197c0acd15ecd0cf57986a3ede34f68378af74d5e0f33817816362dde22de57673c06dd995b5976481e5dd7f95d374a60de5cc8ddc7720931ddc824c6971af4a15c51f4cb6f55f11db99a1c16d54d25db442b216cbdcf95aa6cf296a4f8145a73f89969559d658d7ff696211469587c4e03613e64c5816af735ffccc057d5a2d15f568b0d7bb9cab5e9e2ca57a2fc9b5d3e4ba56bb0fa9595338255d4269156505c2553eac6154cd6905531f4c152f2ca6d407e13b501f14953d1a4e14f2ef39d3bd57614d507a6534d8bdb4bb2342d2c750a54957a6951eef37743f9379d0c46ca1427193a506894e141a2534cffd7a0b3e9fa484f4483613a6ba1a4e360941388fc6dcdde209b37788224d725dcb34ddac84c29e975302f9c8cbffd3c32fc3d40cbc1d9772eba5a94b60f1752a29454ca76ed85298c26249e601bb26915c0c97d66a722ba22d489906a52258d90489636331f9eef4c7cec2491f3b08ec7bc3d111ef0f4047881b671e10b0cc7842c251dd2ec4c59ecae91389ccdc4acd02b115d38c43caf2950f0e3f0c3b2da7b0da1361426bb72108c4b56c1a1d5a50530354413df1db02ae782c0a640a9015a25d40000006456da6c0)))
  (cond (Nat.ble i 44)
  (cond (Nat.ble i 42)
  0x7dc5e095f5ed661770f1b8ddbbe6c775d9279dd1b3ad1746ceb0dd197eab7459be9dcea2de773655dedcab6fcb714ba01dc4ac3236f898665bdc09776eb2118db3c62d16b8829adae20a536acd0ed5a7804c56824769d9f100b966db4aad99c61e7666260cd954a791654e1d15953873762b47525835b7956037431d8068ab55cc4d45d6a4e0c35a82b365551586b53d680c54f5a0235340ad8d47677ab510f2c55395707b4da9f3c52fcf6754bf3d99d2e538b1499bdb9523a76a748e9da651be539746e613ad1b984d545bb429d169bba5458c4b8d133a13342f83bc5086ef6b40e17114ef99aab3a5f169ce9737273a333c94e670fa538ed0314e12bf09372ecf5cd72b4e333711e04ca22383304adcacc0a82e32eb0e814ba149d72c152204aecd7ab2a0cc624a6cbc152826edcc9dad507255deb2490e0c092171c59c80ea3a71dca0b1c70b2fd91b769cd46dda7271ad08bd46a3dbf11952ed8c643ce8b185ac64c60996ab180f5554603d541180f54cc5fbd08117ef25545a340fb1629a64458a698313e45ecc4d852ab12c825644b2094b12b6225c44f8e1910993aec42159510fb749e4394c9e109d95c4c211d9eb082a9a5c20aa681077daf2c1c3d7a3070f5e541bb34f705693fdc12ce20104319b9c0b101ab0246a764000000b4783a7b5
  (cond (Nat.ble i 43)
  0x83ff67de0ffd9e982a391d606ff78381be5f8e0685b278190859605009cb801c59adfe302657ef72e05e66173978d099e5dd2d61175510465cfebbcb6f2c129db91dae76e1c9a8db00f0516b8fcd95a8bb6376a2ed8a5a7c4e4966fb409d9bed01965c0481596ecc4b641d32058fe0e1563c10d8d8d66275631cd2258c7347162bb158589dcc755dcae1e5772b86b5a9685556a525e959f5d05563519d95873445d575e94754cb41cd4c8957b523f7ead41916954d8fe78d360b7734a9c8b65299d57549bbfecd26effa545ebcb9d17af2d9451065ed144196143c0f0dd0ee89874322895508d90c9423642ed0316fb9401d29a4fc492873e20f4a4f3a1ff73bffbe54eedbed33ab59654e9f3923391b546ce38cb3534b8fdaccaef86131eb9a8cc31c4033051f6ccc147da52d46b3acab008432ab62ed4a3e38232739804c97a29f1259057ec963652b242a7cd48ddb2992248f06c8923c072248efe483f470120cd891c8294f851ff8402472813c11b6415246a14ad919f2b68c64b593b18cd29846334a53180eabac5daeb6b16c28f045aa4fc11615435c5836279155f042c546d9b3130555ac4c15559130474ac4856d230dc0efec33b9bc90cee6eec293409109b8819c25bf34306788814152406b027a9b4404f8a19005f1a540000001497f9875
  0x892427de22e02f5884e7d9e2139f59878fa1c61e3e8638786d9561bb4c6186c85b961b216d7868c06d6108dda9815e754e04c1e45813078ddfe10e017cfa124dea4bf1378a37e2dd4c9d25750b7d25d02b4a1735a629dcd6989172f4e715c7346e9703f7d85be03c916d57395dadbdd9b6a6c5b0da3895c568e256dda1cb927678feb2d8fff1d362cc4c65752adb35b2191c564958115925600d640463b57c5d4c557b2c3b55446f9d5511bd955446f2d5134975541f8c454c04c515236fc1548dbef7521dff853f9e7c54d03b6a531456d74a3590a51a946f746a51ba5106c413441b101508459b74164cee501c6a293f4f152cfd3c5353dc38854f3d75a73b08cf14e8f573538e949c4e32165b38c85914d25650b33a66aa4ccde4bb3160e79cbe0f8492f83e0ecb92fe252e4bf85cb77b9352dd0d04caf704572948c55ca5231492631102c98c43f925fe366c953b76124890f248b80e5722e039047fb44031faaf45c7e51b891f12f4147b20e191c14f62c63e9f8318fa7dd461c75d31594a214533318914ccc5ec533316114ccc54c4cb02831194a4d444c93c110806e143e5f7990f730e043af32d90e0b589c382d6190de00ed432c893b0c10819c286f9bb091ae0d41ccb72506ca3c841ae3bab033b992c0b4595702d1652400000014b946534))
  (cond (Nat.ble i 45)
  0x4c79cdd53142c514bf163852fb75d14a878dad29dcf8749e8b66d26c83f34940a4d51fbf481477206ad1be7fe746838add195b26b458659d51407beb44b6dba51275cdb43dcb4c50d9b8f3428bd7c508f30354211d49d07d639b3ff9806cfe5fd533f56875cfcf0af73cfb8cdcf1a2f1b3af881a4ea3fe4339539eace54e79539539e1cdf1fbd537c2421cdc93b8b367a07d4d7139e135bb972cd6b0577354a012cd198ab733116f2ccbde9d732f7a724c6869073131a60cc2cfd392f5e845cb934db12e486064b893ce32dc4029cb7100992cba332cb1071432aeb59c4ab861392a6de454a774a1929ab76a4a52081928471c649e3592b25f953dc9456bc324b13114909ed992406cc848d609e7226b1b0c89ac6b5226b1a9c87ad6e5208d840c7f822811f77c984795db271e576c6477c92431d2b494464e152519308294626c495188204245db2683173d8c4c5cf6305173d8bdc58b5a1b149c0cec4c3b579127d57d4489110910b4e21442d3877102006643f7b9510fbc4e243d448230f19b29c33d60c90bc0ba542e517330ae6bda42aa0dd90a93b40c293f0030a13e214258140509604fdc254336907215c041c2169505efd1d4147e1010389fd1c0a894bb025f374c096ed11024cfe44067c015011f14d4046b2a10045edec000000b4db92f33
  (cond (Nat.ble i 46)
  0x5323b80d4b482f951b3c755455eeb55003575d3eefd294f3c656d3c04ae14e9cf31d3907d994dd0cf8d346c7194d13ee2d310ea174bc85c052d1de1948e7cf651c35e8547003ec51ad7f9545a46eed16040c74524e5c50de7dd54379f71d094e895423d7b9507feb0941a5958d01c9a2b406daa64ffb35253f564024fbe6f313e29529ce769669395afeece56bfab36d9099cdb64259368b966cd0a573534295c9ccce396130e90214c28aa0730494424bfe10352f6437a4bc473972ea07becb463ce72d12aa84b1470ab2c51c264afb20692bec816caca0d452aa600c4a40c4fb286b1e8ca1ac795279e01cc9b134232680e854980b6b9249221a4918acc12371e9448dc7a4321dc8894869f8eb2164529c7f144111fc510047e871391eb0d16c7a535eb1e94d75c73a3ba31c8083d472020e71c4c062c71301731a0ada2c62599e7183768ec5ee64b5176ab2dc5daaca916ade56457ed6f915ebfcdc53eb98b14e7fb44524f90b13fef30c4ceafe112543e5c45e69a510eb0bac432dde10f9d7d9c3c6a02b0e8cf05c34314a70c7d67042f92083098fc7c421ec1f9087b07ac20fc2e7077d53ec19188670560fe6c14082150488641c1154d6704080c9c0f283f503adc94c0e4ef670393bd640a7632b013d626404f588b013d61e400000014eeccb05
  0x46a20bdd1a882e946a20b6d19125f14642776d165f7d343bc119d0e723eb42638f45078b21341645bc4ff766733f618e24fd8637b3d8335ccf60cd653add8b94e85c5753964534ce56fb79395b980ce09ce43377a5be4daf9605364bd56cd557ba73525d11cd3877733498ee2ccc45e13325a376cc16c28b305b09ecc105631303f54c4c071f112f23078cad910312b27caaca75ce2129d7384ca73e5a728e259eca389661271a0e9c9c0a7f3268b83dc997938725ff656c97e64312575974495c81db242fe1e490bf861234bc5648d2f14b22613c94887ea452169c19c846801b20f73664817d047205f40e480811592013382c7dbbd811dd643dc75f542319da7aec66cb791193c652c62d9731183f379c5ffeb3916e389645a9ae11160dbdd45567d2914deea1452fe7d514b221cc4f07ad513c1eb1c4d16b571345ad244bce1d9125c381c4707c67118093d4453bca5103fd69c3fe95450fd23b843e7af3b0f9e22a43cc7f650ed97d443aedb950e01d1ac35ae3150cd92b9c2f8cb170be32c242d785c30a5449cc278a29109a572a426389350870c2e41fe45c707a474941e91d1107a4740c1e91cf506cc5b9c12ef41b0475de8c11531c303fef7c40ee71f7032d57c40a4f1f702679adc097c95b0210246406bdf8900f57b6c00000035039a97b))))))
  (cond (Nat.ble i 71)
  (cond (Nat.ble i 59)
  (cond (Nat.ble i 53)
  (cond (Nat.ble i 50)
  (cond (Nat.ble i 48)
  0x64e3a2d5938e8a164c1b0dd92a9f0761fcce1587f337161ab8f0d80cd4795f333b9d7b797535d8abbdd732752759a4b85562124e757e6f6555f9bd87574ce0655be317b5625d66d4eda86152c634154918e6b51f6645543d003b50dc7bd540c733b502faf653f889654fe225453d6eb794d125f9d31554334a2bac6d27e81d949016b6d224fe854832bc451e9307747a4c1a51d2b263474ac9551c56ca747004b8d193f41b456cf60d1542c994452f3e50a785834284094d098a627416c12c4fffb1e53f61602cfc66f0b3ec4418cf7ba1353ceced2ced8b8c73a1de8d4e825f0b37bf730cdefdcb53758fd2cdcb37353654cbdcd8170ab34314aa4ce1385332c76b2cbfebef32c81294caac26832a9ea6a4a97f0b92a3e9a8ca8f322729a37124a4586cb290ef95c9d31d1526cec8849af122126028bdc9714fe72536894494aad4322c8c64c87f77a11edca4e47b729211dc1472c74b58c51cf2fc6c6fa24c31ba9e0a46a63a211638bb0c587677315e9870c564737514f7c204534891914d2242c52469f31486b1a44d904471281c72c493247311a69fc43fc84990f59840436103d50d00b04c3262ca90c98b26c309c2db0a5e1ad4238aa270883ebe418a376b061b6a1c13be6d9042cb4ac0cd37030301609c069252b000fe70c0000005515d576b
  (cond (Nat.ble i 49)
  0x5844018d602d50957a8d55d56ab97b5507ea6d52ba835543d915d50f6449543d90ed4dd45375363504d46eeaa95197d34545345395062d54d40cb7a150324c5d3f104454fc410dd3e637394be0b9ed2ca63b74ad8735526f2bc146aa049517fbe45448fc6650dda2d7433438d509ae7d94200dd2d071378540d86e94fbea3c53edb9d6cf49f2f73bc7c79ce0f75e5383dd75cdecd3eb368dbfccd9ee6e13646b144d7d3cf73517cf14cdc8f6933592bdcc4ade93312b7a14c2390d7308788ecbf40a092fc1c64cbd4ce612f04e9d4bc13a672e619b0cb6901252be77c24af9defb2bcef34cae14b812b4c40949d0b4d1267b9d148bb8aeb22b94dd48a822f121b34d1c86cd339212fd6ec82166f72072a8a480549471f877d5478c0c911da737e4700a6211c02984c697490519bfda5c5e474d31791d3145d826bb174a0c1c5c665b315fd756c57f5d451586c1dc4fb2de5138c07844da06db115b408c41351fb104d478440723e30fa51c0c3e0c10b0f65d4543b1d7a50daa265c33f02570b704d642dc134b0aac73dc273526b095aeea4241de5308ed955423b654708919e6420eb73507d363241b882c10672408c168f7cb048ce624112411b0428d8240f5e67303668d840d9a353034ca22406faed70127f44c03ee61b003c105c000000352f21674
  0x6b7fab55a8024b969aa7c0da4cedf3681f16159bf5697660303559357c4764d5f0e591c3a19620228d586c403560ffebed83783b160de0e8d7f396f15fce5b8d7e743695ecbbd857b2ef535e906f95779674b5ce2b7e571bdf315c6f7c8d71bdf155b4a940d6bbc41559e8802d6746ed359c938cd6156ee5573d17e55cd0eb95468eced45dc6515177190d45513b351544e953508a734c8906dd2cb2fa34aae89652324151484ceb65142ec0544d1bc8d1346f11441869c50cddf0340beae0cf58d0093c039aecf00e6a33b2f64e4eaf88e139decc6cd8c35eb35e85a24d4b7f4b34cff59cd33fd5934279344cda8b71336a2d8cc6b5e192f75735cbaf24632d8a539cab1f2292a80e5a4a58e5b52915138c9ce83f126b0818c97dbc2525081e948ebb65323aa49948d0eda322dbef2489118f121a29644845fe49209502ac8148d791f7f0f147bcae0b1e7cf8dc79f3e291e7cf86c776a2511d6da19472077a319677b9c60b4f35179fa8445c0b717131b1fc44b78a8512c1ff9c46660eb0f877ccc399a2eb0e014d4c357a9810af1471c2b374c30a49a6c423b590308ed63d4214539107ec9e641cd3cd106a127ec188ca790451abc40f835d903e0d72c0e8f4a303962ba40911b3100d7cc2c020469300811a1401f79d70011400c000000b5456c8dd))
  (cond (Nat.ble i 51)
  0x5fde36ad7255d355c63c69d66d5d53598a5dd5632b99558a1a80560238a75808e2655d374c9574d8e855bb52f356d4e6555751a9b550e3add5329eb754874aed50056b553cdd1854e849934ea43fcd347b9bb4d12301d3378a674bdf93152f7e4b74abdce1524f0f0b48e2afdd234712347d5175d1befa8b4395eee50d35be143197cad0ba1547417c07650365beb40d3051d034c13940b3860d027ff9b3f80f30cfc82f573ef45a9cf6e0c593d87d3a4f3306653c18e41cf0638f93bc48cc4edeb7f13a4b191ce55227938a347dce2576773895d9a4e25765b36b1eb6cd7d5cdb3442366ccfd26e133f49b4ccfd26c532fc2b8cc799b1531e66c1cc799af931b7169cc2bee5730a44d14c0d6a3930051decc01476b2fb32ae4ba909272e0b869cac0da5b2a136e6ca19608b278b45cc9cff891268642c498e1a03259bb25494e8dcb24f5dadc92f9439245591248dfc029235d424484566112115980c7cdc7671f131b8c7c1e0931ed01e5c7a0cdf31c37e09c6fdcfa718de346c5bd3c1116a3ff0c58b6b9515d940dc53e40431306016c4424487110911e441b2493104b085440cda770ff8b88c37d8c0b0df62fd435bce210b772d042d3d2210b45b74c2d06b530a1c92542413557071d83a419eccd90306f94c064a82b0140fa1c000000b56052dab
  (cond (Nat.ble i 52)
  0x6c8dcf4daea483167ec7b9d9f102c167086aad9952cc7656f8ddd8fbcd5363c3e48d7ebffab5eb4d5ad76827d35d617545727de275a84d56565911f158c9b965618c9075787314d5b7b2c956cbd2cd5b2f4a156cab29d593aea9564eba6d4f8ea774f8c989538be7c54e2e4b5d35c5ba54c812ed531014934bfda49d2d7aedb4ac3392d295233149f5802527d5ffb49bd0edd1b9ea63446f845511be10743d5498506418454149e16d05278454133c894fe2662b3e4f44dcf826f073dba6fe4f2e0a913c3c8114f0f20313c2eea0cf09a8793c26a1acf041ab73aa2e91cdad91d3317d6b9cafa90f12b7ceb84adc0aa32b702a54a8106c72988b5a49f2705b267d4ce499002a125966b549533c6b252e112c84f685520cd291c830b5f720c2d7a47cfac911ee259847a484e31e8556a479bdad71d6e022c73d29251cf4a4446e959871b82f1646af18e31aa2ac4c69b43171a30442c67da1a1199445ec665116719633d6464a720718aeec4c5aa28db166091e458ff767159768dc4e546e3138b1d844cbfbc312b442dc46c89f3109230043912eeb0e32e20c38cb8750d5428cc34451390d1144ac31e27710bd5f4dc23024e708a0bdd41fc7b9b07ba55541c0e1cb06b32be4173471905bab8e411eeb23043a315c0e2d339014f44ac000000b578a2b27
  0x771a7995db52f4b76b47c1dd91149574122bd5cef780570e03c45be473b16d3a8c5db002f4369d23e05a45d4396738c09d9bb989766ee62259bb987b66b48c5d978d1916430de658c6ae47631ab8e5886e1156130d355819ce71606554ed79138935c28bf9d67b19035982316565ff8a5597f126559f43e3550494c5541252355049455529259153a0ae0d4bda0d9519478a54547d435151f4d534d1a634d34695534353214ab48dcd26bae9947b81b2519dd7b9460d71d516db787438e83cd0d0a04b433eefdd0a91b114257909d07969974152fde4fe19b513e8a51acf8154253e055044f0cafb73b95f0e4ee57c2b3a67d02ce5a52273864dd9cdd66cf132cd8cc4c7c4b77314f62e4c3f85a330e7a454c16d3c12f89cb1cbdb7de12ed3dcd4b9f6ed92d19fe4cb467f85284e57cca1395e127866a849960a37265828849839ca72554d5e494c7e352531f89c9411f2724e43e049363b91233839e48b755c922dd56ec8b755a7229868ac837eceb206c036c80989c31eee0e0c7a432231d7554ac743fa5b1c585e2c6fd80b71a7155a4694c1cb1a5306cc6882935189e07145704fd5154477e4544ab331419ab6c4beccc11274552c4100e570b5880942a2920509f15fdc1d84f15062597d40d390bb032575d409cae150194ec440000005594346b7)))
  (cond (Nat.ble i 56)
  (cond (Nat.ble i 54)
  0x6f965925b915ce76ca9e1edad8745369c01fcd9edb4596785cbd59bf55db66aa038599b72d163ee540589a3c3760fd1f6581e51455e3f5fed77323955d5776dd73770135cddc0057200b5b5c7fd30d6f796f159ce785d6703389598a5b0d5ea7a9556b63ca55670b0352f90d0547bbd655065e98d40c37854faca1cd31b55294c6d546d2ce6e294aebcd0529a98774941596522a46f747e9a51d1bc9de146b1f0251524cc1454932cd1449e1744f692cd0e965b1425f5be5096ce69420e37ed0702107415b9cdd0544881415121ccfda103b3e71985cf8998553d9b05e4f3757ab3cdd5e5cf2097573c400084eb9097335b12b8cd3987833392da5ccc6ec03323f0ea4c8fc39b31cd426cbf780312d75ce94a6e654326fc6614980a285260289dc9569285233c3654886dbe3221b6f54804d1571d4f3d1c74395b11d0e568c735f9a11cd6a1147162df31bc31c6c6e9f20119df5b9460171b51805c69c5f390e51647e15c58691251600eb6452909db1427f504505b8d5122b7f5448adfc10ffe3c243d2b1c50c8b21ac30ae4c90bb9d4e42ee752b0b8eaf042e3abb30b7f3fac2daeeb30ab4c4942ad31170ab4c4041e36f770738f1041bf729306fdca14178c0c10471f7240a65dc7022b57ec08a637702138054084e00700496e6c00000055b22e106
  (cond (Nat.ble i 55)
  0x80c8f955fd9ec697f67b16df5d16397c05609de8622fb7a18696de6671d77999509ddb5544376d550d5cd92f297364bc6dc0ea19b6d3a06edb0d88756b583c2da770bf5691587ad9630461637080558ac58c96109535d83cd2c95eccfa8d78f0b795c76da6d6ea3e435b31f94d6b0abc35ac2aec56ab3db9598c511d640168154019d8d4fff6d951cf0d0d40ddf034e8f1d0d34c189b4d30620d34c18754c94c04d30dcf2748e2089d238821948b140ed180b6174349b0450a726e942012dc507c848b41b7b08d03b88033de8151cf6469a73d6df564f4847a1389970acdf77bf337b9bdacdbbf765355831cccd58fbb32733194beb32932e08c154aa269f729b02d14a17d78b276ebb4c982fb97259985ac95d55e92575576c91baa47236292148d1e229230f8ca48c08ed12121928c824589b209162248054b931eacb3cc77fb2c71b24450c6c776e11ad14ba466f18c7184cbc1460ed0c7183b42e45fa87871742c2945d0b097166cf56454cabe31532af5453747d7138baf0c482709510244d1440913370e7ea8d435c36610d5f07542ee000b0ba83be421ce5c90784a2841bc2d7306193bdc17eff230572ad8c15cab5503b5c5e40e8c623028be1e40a2f86b028be16c0a2f8450260452c084518b01e076a406720a5002cacd400000075ce13a6b
  0x85a55d5610e92578269342df8db1d57bc2cd8deeadebb7ab93645ea6e4e57955a89de400feb78198fe5d0d8dd97408f8edca226757214f24dc7b38eb719e78e5c36b7936fed9625ba3a0ab6e8e8255b6b2e556cdbfac5b14a3a36b9d838dae760d56b16ad1da9140a767e1addd9e8dc1164c05e4d8dd24e7632fc215888573960f1209d71a1ff55bab272d6eac9b15b290fed6ca43e15b108ead6c423955a6eb685694c60559966d1d640b6d557af27a55bd99a7567d57c5512060753de26cd33d131949e09e0d277b61348f1fb451b819674498e18d0fc36db437eff5d0a542a540762e4cfd373753ee155acf83b8cb3e0ee2ccf6be6b93d2bd11cf18e83138c712c4e08a69737daab64deb7e35377e860cda830113652de9cd7032f93494b854ca8549532a1521cc1eda05307b67dcc1c5e2330717844bbf5cb12bed930cadf27032a5c589ca76fb1927528ec496b525525ad491c93a3c9724e3d1dc938f46923de580c8c5424b22db2e448ae862b20445b648014d971ecce1646e18c731b8484846e121131b45722c6a883f31a64055c62708b518303c8c5b533e916551e2c5542497151d5cc4529216b11d3279c35b7ac90bfc5d5c2f7912b0b8991942cf7ce70a53130c24aab57088504ec1fbc5bb06f941d410897a3027db02c00000035ee45e51))
  (cond (Nat.ble i 57)
  0xa9dd1c2e970cab7a562595682259839f629b2e75ba7399c5120266e3f4e9999310565f11931943a2b064bf0f4b925e7c2e429ee4b8e3c466637f6a8188e4e19622e9ea388ba7a461eb01e3870de5ae0d408a782cf88ae0806d6780a2e145fb801077d38468dedc595b77c212d5d3b7da5735d4325c7d6d01704b779db67b0c76d0f47c5af2645769d4ae45a6d42a765a582ad941346164ec2d857455bdb5b70c32d6dc30b3599ab2556510e89594439ed50eecf15271771548ebe9951dd170547745b350428a5d41010e74e30b5dd359ed254c47624530f81574a7e205d290b97549ba7e5d1f2eab3477217651dc85cb477216c51899cd3459db5ed1676d69453cbc25118db334338742d0846231413fe344fff6a653fab0facf2957333bcf3284eaa1373399a19ece5702db388102ccdb36943365da224d11488332fd2d04c517f6530b69b64bd920672e83f954b29bc252c44e564a6271a527f6b1dc91d0f3124743c8c90d1711217b73147b807111c989d04722cd431b9e899462a4b63177b2e5c5b4ce591682369457e6c11136bd7944cba18911fe370c44df915106408243ee5a070f40eb0c34aa9f70cea2dd42fa60190bc0fe242b79455061e6624145c9d504d2aa24134aa7104d2a98c10202c904080aec04a6ec7010f770c000000b60fbe9a1
  (cond (Nat.ble i 58)
  0x6da2c405b5f17696d7c5d6dacea4336af2ac4dab838836abed4ada98d4e1686abdd59c04f3b65f8a2a5953cf8963a573658a0efb3613e71dd8252a895f9e2ecd7c9d1e15f27474d7a072f55e4d3d657934f4b5df4cf4d76eccc95d4e3a5d7538e815cb372956776b9359a7b7dd669ede958774a0d5e8b5b754f4ecc5524db37535b945d47820db51ba67ed46e99e15074cfd53ad59374e8896dd30892694c2001ed3003bc14c00eecd2433d09489a7a651ff6d3747b32bc51aea5eb46ba97450c9b315421692dd04ec35b403cb4cd00f2d254029b024f8d68b33e35a294f8d68973d8ee384f5110513d3339c4f1dea333c71e684f007a5b3b91fca4ee0dc613acbb6e4e73b50939ced3ece476af738fa1c84e0aea373656d304d6e8ab735a62b14d6022b5357d0c9ccb69ba53206da5cc03417b2d378e9cb2f2e252c42e984ae880c52ac77644a7383d72936d10ca484af328df455ca14d06327ca26049ccba752669b76c98808f72603499495518112536be0c896f8a92240dcac845c18b20adb9947ba29671e3239cc78b8a091dc19b0476b7193182a4dc460a9363155c49dc46e76610f88d89435e25e30d7897542e7a6a10a849f84281724905d877ac137518503f7932c0e11f3503847c9c0a390730156ce4c03dc397009b740c000000b63a802a4
  0x56c3305d5a718e5562f1ce5532d8d5549a266d5268985539dac6548180735019dd9539372934d144c1d2f453374afa52cd2a9c2134a087ce526f24d3495daa451c276254645720d17519b344720fd50b9f7354287ffcd082ec674133dd44fb6bfd93eb1c244f3a8f673c082e4cee870a73957c6cce36a8a938cc559cd5ddd43357774d4d5d06b135316654d183ee33450bd0ccdaa7333259721cc965c7931660b9cc3e148b30b4452cc2d1133303368dcbff616b2db9a48cb5cf8912d058b9cb2d35192bf2ca0caf8ad752a589c9ca9627192a589c2ca7bc04329b47b5ca667ae726e10d8c978e219258d4f2c951bd5124f1d7d493a6e372463f91c8f7ab592378566c895a6072246e40488c88b921eafd048042e351fcd038c7d6c5531e1f95c46fda7e31b823d5c6dcdec91afe65446bf994319b8d5dc6646d5118c7eb5c613799b17c2406c5e078eb1605345c55fa789152d702453537f3136eda9c4b7cbfb12d6c9c448a09cb122826c4487d7c9119a04e03e7e7590e9848d43a612270e38252c36c51d50d54deac355379b0b7b5ccc298c9d50902e944233619708cd86041fb48f907b278941ec9e17079e52ac1d73c0106c82c9415b35030477a0c410561e103ab3d2c0e66b8b032c4d540cb13470208064405f8b110084e444000000b655e8db5))))
  (cond (Nat.ble i 65)
  (cond (Nat.ble i 62)
  (cond (Nat.ble i 60)
  0x571b77dd5c6dde95644e31d56fa763548245cd51ba7f753d7b19548b8df951f44c2d4583443506e3fed401abd94fad55053d83e134f3f472d39efb714c95208d32548154c58d8a5305aba34bd868cd2e3bc1b4b4535552c942094b2507ed2994d734a65358529611454a2b7295256a60b487bef0d1e067c946e32edd17bd29b4569545d1582e5343fd0add0da322b40bbb11cfda3ec13e05d514f6fa3eb3c299c6cf03dcf73b20fa24e6698c73909f494e3ea63938139694dfaf37137ebcd8cdabf089345d2754cf15795330901accbf6477329b00e4c940d25324e764cc74fe892e7d5a84b220ac32c5d935cafed8a72bd06d0caf41b352bd06c9cad7ab49298e4c6ca36ad8928dab5ec9fda26127d89d9c9f627592656664c96a94f124cd01dc92489a324922654919a6092438850c90e213522f684a48b2e149221b9f0c87da2c321f63f0483f8af91f26a89c75d7e471d39825c74e60891d3981ec6e422bb19a1d69c65f811b197e041c61a65231827778c60056a1174926cc5270b17148820ec50126751404999c4b61a9b12d86a2c425e6c30fb1dbdc394ab690e52ad6c2d28aa70aa8bc6c2a5c75509413ae42389301088092ac1fb1e0506b613ac1a837bb0623d1240ebc6fb0387c22c092a023023c4ccc07a524100efc8c4000000b66bbd2ee
  (cond (Nat.ble i 61)
  0x5f3af1a57861f715e01712577bbff75d7772457566b175cc85c1d721f4a75b81d62d6de78635a4c640569114a75901b6455f51807574d68155cf383156d5cb2559614e7562e19a556d03cb5567614d50c7b9553cacfdd4d9bf3753366c1d451920350fb8d65424a41b504f9ee53af22714ebc898d3a95adb4d1fe25d29c2b334a3dbb1528c016b4a200cc522aa85b46bbb99518b8f7545f5aa1d17d6a7945f5a9ad1764a9545031ecd140c7a145031e450fb9e1343ee78150b1d331426a29e506d334b41a3ac1505206d93ff9004cfdb6a293a8712cce8eb21939eba02ce7ae7f53952e30ce4e91e1392ea424dc729993701a6d4da01a3936519e54d5449f13516f0d4d3886f734ccdedccc6f08b32a7bdacca9ef5b30e9014cc044f9b2f7423a4babeba92d1c3a64b3cc5e92ca90104b28e1f52c759594a915c6329b77494a45c55328ab9aa49e38e432702ef0c9a1230b258d7bdc9635ee924a81dc48f69f872332b3d48c2eae5224371e488ea0a31e1d056c78520111c186e0c6f8c3471b68911c679daf319e76b94651b0951597b98c51b8329146e0c6c42375550bfcd3ac2fdb1390b7804042d582270a200fac278cc4309e330d4254cd9b082cd1541e8ce6105752e640f8d71302b91bdc0587b950126ec9c042a629010a986c00000036818a7bb
  0x5a606a4d67f9e3159fe788d5fbdc7b57883a255e0cbe15654ab25524aecb545ecccd45a666150de9b5d4350e0150d437cd4350de550d4375d4155da95015982540565fb4f542a8d3cbd3734efb86ad3bee1974eb816c53a52b694deb816d37ae0494b6140952d850114883bc25216cae5477ecc0d1d8643b475a44ed1d69123475a4455113210744020b250be7ab742a3838502e50d9409560a5008a9a33f961314fdce3133f67b92cfa86f9b3e7b3d04f6bdac53daf6adceeed31b3b876464ee1d90139e62a54dcefea537244154dc54f6b36b6ac84dadab13360b6dd4d6df44735b7d0e4d4a5bdb34d66694d1130a333bcbd84cc8faf72fc6b394bf0aa392eac98d4ba6b2472d2a6914b3f65c72c8171ccaee324529394ea4a4e539b28f4681ca3c9d752719eea49c67b9b259467d492093d7242985548b8a84b22ac856c8aa838722881964864f9731f0c8f6c7c323c71e8e33c46dcf4691b73d16c6c703f318df2ea45f31059171ab4245a5c20b156c596c5116951125fb6ec47ab6750f868ba43e1a2db0f868b143a0e5130e1c762c35709110c6853ec317c7e90b4175842af366509f98c0423f0a6507a870dc1c14e4506e996dc185932505bc00e41378a3b04a0871410a6347041036c40de02570378092409f917b010fe91c0000007699c3b62))
  (cond (Nat.ble i 63)
  0x5cfc7be5717bb795c04e41d6e421675a018f456549a4157b252d55b8c3fb569df29554b2d595381a3a54154a1b4ee693453b9a4c34e5eecc53845c454de50e5d358ba374bda88052e0587549d074c526aa36949aa8d452682a0147f1d68d1594de944bbbf851059ff342c1c40d0b070f54237559d08cf47540da0fad03683db400258acfb09a413ea083e4f7542d53da6611cf2b39453cace4dcf19344b3bcc2c54eea78cb39462c94e032ecb3631cbe4d0fd605328161c4c76f5273160aaa4c582a9b3160aa2cc1b5a032ff31854badfb792e93cae4b70b8132ca8bc4cb2a2f052c966224b0fd8512bd75c4caf0774b2a27de14a89f7712993a62ca4cc9c9293326eca3640d328bbee0ca2e1c972806e0549d93d272764f4649d93d0b26dd38149a635992698d62c8d151192338530481b7bd1205fddc476409771d3f7ce46f85e151bae9c546cb88851b1a3a546877a7118694b54599a97b1666a594585d79916175e2c557beb71346fc444c3345312c89c0c449d0c9112742c4449d0a11105fa144019fc70f1b2e243c586e30e6ff4dc37031170db2b80c3691e970bd49d642c87fa909e1881427861f1096e8c441f880b7062e0ad418b82a705b0fd1c13dfaeb01e7d14406bbe5901aef92c04bb0f900640bc401902e100640b4c00000076b09e137
  (cond (Nat.ble i 64)
  0x6ee14e65bab31636accfb4daa4f323656a0ded94bd6876114b0a58452c116058cee57eac0695f278d2d7c020955eb9bfdd7ae6fe95ea750e577e7fa75bb0da156d4ffe75b1ab8a567b0fd959e1e86d662eb135909670564259b3590816656239d9556d67d655b2a79156ca9e0d57f323355c86b1d5275c415485bf5550a435353ff681d4ffd9f9531cf54d4abf5b75170fcd53b84cf74df358ad341a1874c233fad2f55d194b5399552ca2e3949470a2d21f5e63487d79452166b33480fe3a51e5b3d144ec9a650c183c742ba716d046a9393f808d8cfb8834b3c3a94acec20ad33ad83714eaa739b3a994f0ce476da3388b9114e01010b3440b3a4d0c205b3383a6e4cbd4c6b32f53164becf3d72f621d1cbc07b3b2edb3e2cbb61af72e89e5d4b89a1432d77468cb566a032aeb7d049f9ce0527cd94449ee11bb27a708449e81f11265ebed496af525250aea4c92ad1d324a36c1c908d29521a8654486a1943209f6ad47a46ecb1d9b2da472a7f2b1c18536c6d8c3c11ac4114468f60871317efe449690510fd575e4377ebd30cefc1ac33bf05b0cba799c2ef0e0709b77f64258159108b0920c2253ae907efa9541c3dd3906f4b4c41b8ecd906e3b32c19b1481064df4a410442c104110acc0bab8db00ecb02c01883d70059e4a400000036c803a87
  0x735e7315cd0f1db72d78bddcb5e2e97168e415c523d656f892b85bc37db56e2c2405a986213690ae30da3eeab568fbaa85a33d617679152ad9e11dd7669debcd99f5bf1655a04458c87e9163213e6d872465161c9190586fb4495def98957713b515d3b421d732ea095ccba7ed70ab1715bdeb1cd6af4c3359e76e9563a81db5787415d5b51a3156a4e5dd51ccc9952e7578d452795750f2e9d54078531501e148d3cc76894f05c45d3be4aa54e85228532086c14c61fcdd251500b489efc9d1e2a8b944b4174507035113fc5685cfa752f53d734e04f3e2e413c9528acf1b8e893b61445ceba0ef93a094bc4e33c8253830aa04de501c3379406d4dc9342136ded6dcd38a9c134d5a044c9c71253264aaa4c72bf5131a7c014c5e2ad52e962d04b8c84932e321214b2773392a0a8e6ca15dfc1281e934c97995fb248358d4920d6272401b16488c87eb20826d7c7ad50291bbf91246e0ee091b4b31946d2cc571b45ceac6baa9d31abd12c46497bf71729ccdc5a10b571619aacc5866aa515fd74d45719e0115b7a04c5380eb110c0939c40cd965102b3da43e945130dd62e2c326a5a30bf5f7942f5c5690a9991ec2471bc10871722c1eab79707aade241eab77b0759beec1b99027045027a410a2a7b00eaa4a4035d8810030b7dc00000056e4abed8)))
  (cond (Nat.ble i 68)
  (cond (Nat.ble i 66)
  0x55b3e645565cdeb55036ea5540db9b55036e054ea0863538dafe547f2cf351fcb395477cc095117bb2543efe59507f1b0d3caf8414f2be0cd37526f34dbd6a853466eab4cee495d335ff374c38e55530e39474b2448052b467e749da10cd26afd2b4943a9cd2175bc74796ff0d1e1ca07471bddad1a9f241460e5a15120cca54483325d0fcc31b42e53a050ae7e5342969aa5090895341f81284fd210433f4840d4fabde613e2b4adcf8a90913e2a420cf4d13bb3c699184ead3c433a89bf94dfc8f51357b5e94d458ae133c68e1ccd541f931b9f394bedf8012f82b4ccbe0ad252f426984bc3ebdb2ea380ccb4306112d04b9c4b3b53ab2c5b33ccaf2a7d72b30c58cabd49212ac311eca2bc7e927f0af0c9fc2bb5273a124c9021df923f2fb948e16d532385b5148c430c922abfa24870369121a5819c8481e6720857e2481cdee11fe358647f8d60b1f40f4c47afd9011e4e431479390b71de21fec6f08ceb1b93dfa46e4f7db1b93df246e2851718ea958460e8e011776056457fd2f315ff4b9455dabe314d70e5450eb5831284e8a44a13a1b127b7e8c49edf91108feba4416931b0ec6a9943483bb10cf9d75c28a55c70a0866042183db507ace4a4176ea6b05dba944135574503cc2ae40dc42c503710adc0dc0bdb0087802400000057019edf4
  (cond (Nat.ble i 67)
  0x694ae395a07984967eafccd93219b563b9ab258eac2c9631025657548b755cc9226d715c9445bec32a56c810a95ace42956b390975ace38ed66bab8959a9094d5f752eb56bc335d578ad2955e2b46d571dd61557d39ed5110a1b5411fddd5047f695376b16d4ddac41535e81c54abf3f35259872d4947101515415053b0bd9b4b8354552dc1eb74a97cd8d29f28c54a5d4aed27045a749a3456d24850eb4757725d16f1691455bdf9d120b3134374468507059c141c166cd0099ae13f37a0acf9d575b3c771d54ee99d293b7788cce40cc7b3903318ce2b8cab38a6ef8ce1c313b382c90e4d2bff4933872cacc8ac7f93021675cbe95e552f60b4e4bcd989b2f059084bac81d32d84f06cb47569b2c80dbc4af64fe12bd93f4ca96f1332a5bc494a716ba1297e9e4ca4c7915286c3dcca04d9e927d03ce49efc91b27280e9c9c1928926e239549b88e4726452acc91a37d32108708c83183c920a888447c880eb1ec803947b200d71e093a146fc401b1ad28b1467a679318e42e0c5c12bbb166b34ac4d184f312a24b4c46a777711a9dda432c4a410c68911c309c06b0c21ada42dca4830b04f2242b591a50a9cc92c2a732310a59aa1c23e3f3108f8fc8c2083b2306b8b22c0bc14f702f053840b4a9490295d74805a11e5007480cc000000771814b1a
  0x6c0358a5b00d61b69af718da6bdc5568e23315a2a5cd36897a44da1bb43b667bd5e596b55936487ffcd90246296237b8ad88dee1b5f52905d7cd54b75be24c4d6abda33590caead5ac0ec155c04d155059d975300242549d2b975270669d42f13e94f6010653d587c54e132015374ae834d0a4f4d33de9d94c4ba2dd3067b934bb5de1529f826b4a62304d26dc1eb48be0fc5228d55547dc43851f62877473bb0551bc964746a8c74d1aa31c545bec52511cc8b3447322951189183442e576d10047d742d21fed0927ff74249ffa50854b013f9c588cf6dec3b3cc1121cf1e810b3b2ac4ece4aa36538d095d4e2129b7378f70dcde3dc293650765cd67e02b34114514cb184b72fb0ad24ba72d872e3b7dacaf084212b1ca0a4aa749932a9d2614a9d8ef329a290dca21bac9280590cc9987d6b25a6c0ac92c67d723aea1148ead63b22b321ec8acc86322638da47faef871f2f575c78aa2711def10cc76988311d0efea470af7091a529ec45f7d02b15ecf32c57620e1156942d454d48931360b0c44d82c21129ba22444bea93111a38e43f40f1b0f796dac3ccc8cb0cba5f8c31024e30b9f7ce427401d5097f8dcc1721447053179d4107a4f1038d9adc0e366a9028bc0140a2eff7028bbfa4085fb1b019049ec00f4cd90021d81c000000173273b5a))
  (cond (Nat.ble i 69)
  0x7327174dc360e076d125fe5b4087576b604c05ac05e916a5b0855a5973316716620595d698762e6cd158973b1b60e84cc57858a215a38c04d6383c6758962bdd60d18b756f1f66d551fb07553efe15508d8c952678c2d434b975506b344540b3ee3502cfb553cbf31b4d7e6bc5358d4514d4d268d330b8f34a4b31dd2923c6149a12bdd1dd422746eb3a951bace97460fc095164d7d94559c96514e34f54538d39d0a0afdb427ee59d09d75d9417d2cdd011d7c34021d08d00442673fd58964fd8cc0b3f3569c4f28a5953bd4fc54eda11a33b2e112cec7b7c138f0e1a4e2af1d537c14fe4d21ab273384da0cc4f7431313dd08cbd5a8f92f434b44ad0ab8928c11924a1d7c8927334b149ad81b725f653ac97d94d925f6532c95312f924e0ef0c8ebd8a12026f55c809bd491f0041247bbb3671eeecd6477d0cb91d8f73cc75672a11c2cb3e46bdf4f51a9d346c6670f791945c9ac64f61791769fb24582663115e4f594576d5d515870e645088f5113f12c1c4bba00112ebec6c4bafb01119a3f0c458f07511357e8444d5f9310ce090c3f73eb70f42ff9c37dbb950b24216c287d6f50a1ee2ac276ad890968ec6c23eefa307568d1c1c712bb063b319417cffcb05ca278416bc1d505028f4c0fb2f2703a3720406aeba101909144000000574db87d3
  (cond (Nat.ble i 70)
  0x87c21da61e33395872afce60f2c27582ce709e0b39c1982ce702dff50a617f79491df9191177d7085adf16266778defe0de241b21788cd315da8895776a22525d96720b760ccec5d73c12775411ad5cc25eb772e302c5c6855b9712fc6d5c4bf1a76ee7a055bb9e8076ee79fe5ad0f94169efac45a68a687687960a58f17dc36239cc457cf39555f1f98ad75bdd5b5bf7dc656b661475a8404d56a10127595a864d656a1855824421d5971b6b552188c54f830d35391ecd547bfe9351a2884d39671054d39cc0d34e72f54c023b153008eb74a8975451f962db4605a52d18169334605a48513b949b4210458d00488c33b89ebacecc29a13a9e3584e9651e1377ec72cddfb1b936441544d90282933ddace4cc1e2d93299c42cc9368192da6c7cca98811528fcb01ca22eba327371fcc9b055d1264dac04960a28123b9b2848dce961200b6f4c7d3efc71e798fe47547a331cf0b81473c2df71c8d3b1c6a2e0e11997362c6489b71191b2d6c5f8ece917e3b36c58248e515301b0c5193b851464eddc5036055109848443cf3c230f1899e43c576810f15d9cc3427a630c721fc431c87e30c68a3542f547730bd3a39c2b864370768fb5c0eb852903ae14440d5e8b5032d24540c38d9b021af20405aab4b0121f5c40342cb900000064000000176b2e413
  0x894656ae246cbc3891b2ed61f23961879be1961e6f85785d900a6176401b843398960d0524981f1aa6dff447f37d4ebde5f53af6b7ce861ddebb51b17a85e925ea17a3b797d410de414cc178f96555ddaf23776775315c8efd2570f0ed85c378dd3706d286dbfecc536f1235cdb7e53a36df8086db780e3b6d40646db5019016c8866ada8ba3e569aebf05a4265a3680af1d5a02bc61670d5aa59bd80536661429593760f364cd9f8d8dd3b9b625a920d896a47560d4cd65809f8256019b22d7f26ca95e36e0ed6aecb1759ea256d617d16557ee841559815c7561d64a54fbee7753bff28d4804f1551fc4aed3f33b174ea6ba5d394cb614c1e31cd21b2cd1486cb30d212b39546af23251a7729344d6695d0fdc92342bf521d08a23c13dcd6b44ed327e53a01f11ce7c51e5375cd184dd734533285b36cc5bff9b316ffe04c094ce92f5654ccbd595252ec8feccaea954129456a84a2ef1c128ab906c8abc1832217381c7fabcc91e7acd6c79eb3451cd4b0c470bca871bbba64c666cad11842b45c605f287169cf94c4d5d15912d2f5cc4997e9710124e243d6f2d90e50931435a7cfb0cf7aa042e5a7250878512417233cb05c8ced4154b64504f5d3cc13d74e504c8eedc103025903ea41c40db4deb026d5b5c079c319018f67d4000000b78d595c2)))))
  (cond (Nat.ble i 83)
  (cond (Nat.ble i 77)
  (cond (Nat.ble i 74)
  (cond (Nat.ble i 72)
  0x9877329e593d631955126ae54cb783932b4c4649979419222ba8e45457939015c6d63bb8abb8db3765e33463d1897a389625e8e178904230620d3281878210661d127f18726274e1b876d386c51b6e1a9c8758524576dffce4377ff390a5e3b406b7894dbc5e2233b9782ccd1ddfaab91776abaddd5e8fa37346c9e5cd1b26b71db64c5b8cf0f16d47dec5b265f676ba2a515ae8a9376b3d1485a4758a768738105a1ce031674f40ad94d93bb62ccf4dd7e974f15f87181d7ba68395e0a302d678433356c63c0d5a642e3562b740d4a4f2435203cd5547e6133516c8de543a60e34ae8830d2a08b794972152d1f4fc1547d3f01d183a59945ffa50d171b29145386f6d148837743321745064f843404c660cfeacbab3f5964c4f6a2aa33da8aa54e1606b736ce958cdaa12f1364c0a2cd5e1e9b354e1d64d16274532afb0acc2fb6073050f22cb63b7132d64571ca6a8d3929aa34aca42a0f7290a8384a2bc6e927b00bac9d4229924c4d02c8db2491236c920c8cecbe32171c40c79e2f731dbbe55476a5cbb1c0ea29c703a8911c09a48c689ac591a26b12c686ef851926688c629b2551744ff2c4cd280b1221bb5444d04510c29f5142f3a7a70a59101428454630926be441941f29052d69d414975e503a3f8c4095d2f90033da2c00000037b00db27
  (cond (Nat.ble i 73)
  0x9638086e56d134b9529bf4e52804cb94a012de514368992e3eb0644586098fe835c63d02ee58dc8aee63252be58ad707ee2818a3388ad01161b26b81853292ee11376c9842d419e00c84977cf4b7d5f2be6f97be52e4deee399b79c95d5de58b919784e5c15d9eb75375471015d2ca105731390a5cb02e9b72a12ba5c5ffdd9714c14e5c1b82a16fd1a89db91ecfb6c05eb05a8904a568cc924d97163216488ac958d650736359419586dbd175eb80f1d7945ae55dc38b9d6e80669596b8aed63ee7a158fb9e4d63713375845f6855d14661570a655559b544753b6d65d43ffb754e8d95dd3a365694be428152f909f74a5387651fa864b46a3c9151493f6b42b0191507f8eb93c89d224f04f7db3a35584cde69fd5379a7f04d8bc4eb32ee15dcc9ef65b31589684c2f97e92bc7e214ae853112b9b1364ad6fd372b5bf4a4ad25ac12aa239ec98ee8e3259a1f4c96498612592614c949e6c52467e984854c1512153050c854c13520dc375c8370dc9209eb2a47eef6d91fbbdb2c7d7cee31ee5b25c7208c611a83cfa465ffba3181d44a45c695a5155eaa6453ee5c31387202c41f35e90fff33ec399ff210e02622c37b2ee10b70d65c2d7cad708e66da421cd4210682cfcc16119c30462b9a4118ae51043e259c0a1b80b027ba4ec00000017d63ad9c
  0x8a97d616285d3098889599e1ce0b8786df1be61447b9384a9c8de089122b820cb90e0799e4581c6ce4e06c1b6b8071e02e00dfef57ec25665f622ca37c2ea005f00bf817b96c525ea035f77a2150ede8854297790aa6dda92afb76a4abadda92ad17520288dd0ede4372148b95c26fe7170190e8dbee77276df97b95b6dead36db7ab15b3f8bf56b9cbe15ab312b36aa8bcdda9f19d368b758dda1a05a566e06de599706c3665c1ad594d88a764f625958e39447638e50e58d7a86162c567458b159c362434edd854dda760f7786d83dde09606c528581ac6115fa85b457b343775dbb971d6feae355bb331856bbeb9759cba44d672e905584eec0d5c9cbb755ff932d57fe4b355572f6551a22975335b7dd47702b150cef62d3e2b0b54dc3b1852989be947e559151ebe895473caa24fb9afc93e80da5cee18a173af00f6ce5496173802f854d9b6bdb35578094d33563b343f1dc4d06eb5930a273dcb90c8632dd12b2cb0e7c5b2c39f124ad7ad8529cddf14a615f012761dd6c9d775c3262f1024973d01723561ed486ebbd721750394742c2351d0b089c6767e3116567d4c4b847a50fb6254c3d559310f55648c3cb97a10d0ce3d42c4c4e9078534140ea5573037da7d40abaf79022eabac05535db0066c5a400a7a03001ac09400000097fc5cd50))
  (cond (Nat.ble i 75)
  0x5489d05550ce9ab5254e38d494c84351d8da25476367151b0c7954685d214fae22e53d404fb4e78d305396cea74e0b0c4536c79c74c847b4d316ed714bf799cd2da919b4b549bad2c6677749c7ac1d271eaf94866840d1f5ee094774718d1d4d1c1470d28551c34a07462da6ad18b699b453c64051208b134356b88508d59974070fd2cfb545f53ed5179cf79f9513cdba244f1caf053c340accebaf02b38e1ef44e387bc33856a40cdd2f665372fcad4dc0bc3936cdceecdafa17336be8594dafa151361c80acd3586693410df54ca9f4d930f2ab4cb7e590b2df963e4b4230a92d02a04cb3fbd272caed054b08f7672b4f939cab49ad329c950c4a7254232979fecca3406e728631dcc9c43ac72683461c9a0d17925e279e49492389230c531c8684d111f7633a478e3ee91db0550c76c15351cf995cc73e65651cf9955c6ffa8131be53ee46e5661b1b0442946bb80e91ae672dc6abfe8b18f9188c63e461516cd4d8c5810dfb155c35d44d465231344ccd44a8bf71129826c4480854b1169e90445846071132021c3bb45350cfcc7642ddee550b5f7204257565708f559e420cc02b072118841b14feb0692ffa419bd61b0630890c159f7150567dc0411dab350329241c0c8b5b90313828405c14b9010ff12c043fc3500839ac4000000381f02ca9
  (cond (Nat.ble i 76)
  0x57ce53655c98e1356a9d01559874eb561b501556873b9554b56d5539f4db548d439550921d9540d36d54e2a91b538aa42d4bf322352fcc85549a0123523ee4a5464b7454f15410d3880a694bd5fde52eebfa54ba4976d2e925c54a691c9d29a47194a691c2d2646f694964f5551a3e91b468c938d16df2d945b14fed1389493447efb1510b2003440518d51014627440518650e1a725434dc05504fa3a5410a325503a361140e34b55038d2c7406b935d004a5b73fd6c014ff5aff73fd6bf84fd016b53f405a84fcfdd053f28292cf41e09b3b0628a4e9ad3b13a6539ace89437139685254e565263387e9dd4e139a53366d305cd2c9d6b34b27544d12a34533c2c81ccd8824b32b281a4c4e3593307396acbe617132f985c14b40e29b2d038a0cb3a00e12cc0e314b2a29d12c7f6d24ae94d152ac8a45caaf3af72610b31c877fd0b21b8756486de413219889c486622632180ae54856a54120079b9c7e174e51c0749d47003aab1b31c84c6ab10371984f26465f824917174cac554858312bfce2448ee2e9123b8b6c47828b311aa499c453a4b3113b19ac44ec6530e78202c33158d90bcfd74428d552b09e4376c24a3b21066e648419b991305484084147cc170499bea4104761502d90d9c0afb7e102b756440aad8e900746f84000000b8345200f
  0x56df77dd59f77975628b30d55e904152789f5d48087c152021ecd47ec46351e1f28d451e8bb50ed345d439b4814ed0b3053af30974de62eed3624fa94d7ba5c52f9583b4b6c4da52db135b4b6c4d252644a3148e9a31522dda83486bfb2d1f8c54947e314ed1e3ceb34660729d16c624145ad7b9511d66c344759ad510cca8142f3481507477b14156628d03301db403cc994fff727b3f723d0cfad49e33de57c54f3bb1c33cab5224f23bcd73c8ef324eed251b3bb4940ce454c7b38e159d4e28ac7535bfb59cd3420513494885cd2273813438b944ca113612e1c04dcb6481572d920524b5da0bb2d76828cb5da0952d5cc3ccb5730e52d4da9a4b47d2732c2448dcae2a9992ac13f14aac3c8b27f715ec9fdc567273e9b4c9c0f8fb26866024986f1d725e8a09497a2817250596a49224367238c886c8b6c39921ee9eec816430b203874d475ec4871aa102e46714667195a2d246568b3b17d7f104590f92114e1e60c52fa13b1490ad844e1cd91136b1e044672f1710cc61cc4331865104c01043ed97590d58414c35214590d39366c34e4d8b0d3935d42fe0b530b815eac2b302190acc082c287e3c30a1f8ec42514ac507a043ec1c130e50704c35c1bd1271059617d4158954904d3ac4c01b2d49006cb4ec01288c1001309dc000000984a6a158)))
  (cond (Nat.ble i 80)
  (cond (Nat.ble i 78)
  0x674b0165994952565ba960d94117c564e2f9959000cf563f8fd8d893d5e16048d35580128555f3261d5740d5215c07d2056da4af95b4392a56c7c33757dba345586108155d9438553bebd754efaf05518d81b53b7048d4dc60195349a0e54cd2cc3520dfbe54836dc950bfd02d41409d14fb6214d3a27d6b4e34271d38431454c1110452f2d7c34ba0b3dd2e3f74949a7b395269ecd7497d56ad25f55914732ce1d1ae002b45da235d1558617441ace950cf5b5141b4d14502b7e6340a43ec501bc6214004b48cfec9fb53d70f25cf5213b93d420d44ea2f72b38eccc5ce3b330937a18064dd7c5d5373fe5c4d0a2e9532d58bc4c9e827932509724c678fa7319e3e64c5807033040de44bf619052fbcad8cbef2b552fbcad1cbbbd7072d0ee92cb0a82132a5063d4a907e7929781cd4a0126b127cde9149f37a37272c99e49c29d75270a75849aef743216cbc5c83ca3512040d52c7f6d33b1fbc855c7d1a5d91d27945c749e5091c86cedc6edf3751ba8a21c656875919440cac62416991764182c579fe2314f69e4c4c1f297129a351c48a9f6311ff56243d7c5450e0ba68c371d5150c20ed4c29ea2b509fc3bec26aa41509aa901c240c86709032164240a5b905c6152414fc781035b97dc0d6e5e9035b976c062c47b0171ad2400000078603d9b5
  (cond (Nat.ble i 79)
  0x69e0df65a643c8569640b05a19f64368438e4d9b416c366d05ac599dde3b646e359d8f43c4b60bb485d7d481995de0438574f95155d3e541d74981f55c37c99d65b1281590d00655ab213556ac849d5a35af356474f4548bd9d151fdabd53cfd6574be2926d2ed9f214b0909152c242374b0738d527c72094949d20522b003b4893f2c52063027472934ad19f82a9466cd52518bb3a74587ae2d0fd201543a673e50e99ceb43a673450e99cc343a672d50e4544742cf709d0b3dc1942cf700509667ab40c8bddcf9b13bb3e13a244f7c0e273db22f1cf4798eb3d01ba8cf1d09013a5b5fa4e2394cb3846b51cded7aa33714f7dcdc53de93623ad44ceb03773201898cc45442730dbaa5cc34da6b30d36954c2a89f52fa0b724be447212f65308cb3627072ca41a24b2906712ca4198cac144632989b29ca5a630729439e14a3bd87b26a9fe8c9954b61239e8d5c8cdcff9223ead248206cb9206139248184e311edd43cc71cb1f11c22325c70762351c117f8c6956be7194f149462cc31117e6af9c5f9abd917b81e4c5ec8d3511c1998441e0c591014e7143e7ceb50de7f5c428ffd150a2e2f1c252702b0905e3ec1e8211b06ac7f9c1764f65036cd11c0db343903174d8c0c5d35502782ac4085649b02003844073f36901cf5464000000987a10ec1
  0x6925e40da3942d968a1a8459f750db6700bd159ac38db6378f8e5898efc5623e8fe5854fe77606c8ced812dd775fec78dd7b6a9435ebea82573e43135cf90c1573e42f75be8ed956e64b2959e53fcd663212958e30fdd631a0635779386d5de4e0556f1e36d5a08e2753b2621d4ec987953465d0d4d012415100b995432d9d34920901d2235c85476ec4cd1dbb1254674c8a519ac7d5460a5a9d0521c453fe34eacff1bbc93e465d04f70ca393dc328acf3cd7133cb1afccf03f4133be3bb14ef8eeb73b008c54ec023013af045c4ebc11633acc6b0ceac3ed3398b0a6ce290a23378167a4dd395d5371b5d04d61ff41340dd86cce80967324b1994c58054530b4788cc12fb69304bed44c127e013013a7dcbef4f852dc53fecae4a1292a7f4814a9e21852a7885dca9d42d7292921549d3139726c903dc98fab19257506148ad7b7b22b5ed8c8608e33211d465484751872111a6147dcd6291f4fde047c148211b834fcc6d962e91af09f046bc27b118de876c61bb403170fcf2450025a713899554475d49910ade14c38d93c70d1a5c1434696f70c06a11c2f7db630bcdcf042de90d708af330416cd9a5057772a415d624104aa782411a8555042d63540f5ec8302c4e2cc0a71157029bc84c07c80c501c9e32406e1607008091240000009895d8896))
  (cond (Nat.ble i 81)
  0x61e6f4cd86045c5618116dd838826b5dfe6ec573274c95cbf549570bd4615afe36256bf8d7b5a254c15673d3c359aae3ad66ab8db590b8265550069555401a1d54b59a55475cac5508122b5401fc1544a4cc350da0aed34c476b4d27466d31545594b33d41d2ccf4f948ccc34d1f94c33463b08d518ec227462123c515f6e4b4500c18d117a16b4437214d0d53b73430bd86504f6d5b4124968d03373a33f32b76cf9653773d40f1e4f32917b3c1f666cf02717b3c09c59ce63569b395a9604e45fa7138b1b8acdd3d655370e41ccda1fda5361ff164d81bf7735e4f4cccf8bdd533cca3dcce152b333854a94cd17f653257df0cc91523530d06724c33716130cdc54cc1431c72e3c9004b6f58c32db89014b2278012a1f2784a78845528d6c7849ef51132775a0049c0248b26cdc6dc94bb8632522c4a4948b11b2522c424902a5ab231433dc8b50965202785247ca2a8b1eefedec79e788b1df4baac726dea91c78b26c670a1b919b0ee54665474916a6d9e4595614b135b76844d6205711fa1c0444c4a211131284c4370b2910dc2c6c413c00b100916d43e5a8f30f95e65439289a50dd0c5c4356d5d90d5b572c31568290bc4f3dc2ec793909a287e4268007b0740d3141ab8d1503ad0ed40aa2b9702a8ae240aa2b7b00a20b1400000098b02c6c6
  (cond (Nat.ble i 82)
  0x6dbe1355b528de36d37c7c5b4df1e36c21806dac2cc5b6a3929dda64cf7168dab59d9dd0455667955ad98a6df96629b7ad97ecb95658d4055963500762f67d1d8ab97c76292d0e5897ab31625eac8d88a01276158e4ad82739316058b38d7fcc3415ff30ccd7ecef115d36236574023815acdb61d5b3f18356cfc5d5552c2f5554b0b9d552c2d9554b0b2d43e175b50e8a95d3b378914e34390d2e17d934a2441d5232f433487396251f412b94741384d1d04e05472f136d1a515e94694576d10550634316e11507433674174cbed0477f594107559d041d55940ce3dacfee00c53e9ce69cef7a2f13b6e34d4edb8d273b1fe41cec28c173956c814de1c1db37100b44d2f15a933f63b2ccfd8eb532ccef8cca5d1d732974724c5ca3633161a51cc14e9e7304b4ac4b86b0672d13bec4b411ff92c747a6cb1076f72bec55d4af505492bd414ecaf505272b7824acaa201192a28cac49f6b81527d7aa849aa7d23250c34e48332b312069102c79323f11cc3c344701038518ee459c63b915117c842145dd45271775146458f1a0315b1866455a44d714bcad5c52f2b4913e68f2c4d7d5631345336c4cc64a31323344c43e7cbb0ff56e143fd5b770fe2c20c3e329650f2a1f1c3b3bc230b18a88c188fcf703c606440625a13016ee04c00000078c8e42ff
  0x6ba30695ae8c1976b8e5a95ae396976b8e5a25a8be0a7697bbf25a4bc7d168c549e5a1085fb67c6bbc59de31db66578f6d98fd62366118bdd90712d1612b294d84aca45600855ad77e65455b9d0a9d6c742155b0596d5690f74b59d338ad66196a359407385619651155f165ed57c596555f16545572b60755bb52cd4c8dfb953237ead4bf88cb5290c95d491736551bdf6ed4556fc950d615153efb3074f38bf953780af74d22516531790334bdb19dd2af85e34abe175522711074782dd2d19ee7d54503c2d50bbfa0542c74d0d09d3ceb4274f36d07aff6341b5c5a5044f1574113c52500990193f666404fd998f13ef45b64f74c2433aab2d54eaacb473a2eacd4e3c27d536b19aa4d9e2a23356a050cd5a54c734b4556cced9d4732488194c4cd2c931334aecc0c50c330073bccbf9c9a92fca8064bd3e0692e83c72cb58bbd32ba1f2dcae87ca9276b53949d53a372754e8848b7b71b2275538487887d11fa45f147e86f851e9a345c790d1051d456ae46df89131b3edb8c6bef2051a7b332460300d517f5cc5c5df3b7515e5d7d44866f19116dc74445b71c3116dc6d444640bb10b3c98c424d5011018a89c3f45b910da9a22c36a68730ca66cd431efce10bd530442bd7e7b07e1a5ac138ea37041d6064024ffe10093ff44000000b8e466023))))
  (cond (Nat.ble i 89)
  (cond (Nat.ble i 86)
  (cond (Nat.ble i 84)
  0x816acb95f7a79777dcef265f73bc8b7d407995f0796a77bfee2c5efef0557b7277ddedc9de97a3a09ddde7678b76dfa555d17131b70c6efcdc0644076fcf73adbaba9636e4e728db7758516d796e55b42ad0968ff5c8d9e5a1b166a34a558c2ce8762fcea0586e6377616710dd7b0df695b985d1d6d11c31589734e56130de3571f859d541852354cc40e5527d72b5181b89544ad0a7512b42654420e674d59ac6530a8df94b74b76529e399b47b839e519f0e0345f8e3550ca10a7431f1add0bc21d54206591d0819631417d55cd05549ab3f56adccf97a7993d9a4654f376f973bbd0b6ce616a0739752e44e3209d9389fb7d4dd0e05536b1c984dac72533512f394d22a1a333b26f64cb12e85329ed504c85547332155194c674859312197acb9a0d432e6834d4b926fcb2e2a490caf192fb2bb68604adeb69529b58fe49da786324b81c4c8e354c723284e9c8ca1399223fcbe47b7ce031d20f4646087f2714f568dc5355fe9141d5b6449976e311889ed446227a711042f2443b1d4310ec74d4428b84510568a643fbf6290f909c0c3c4fd650ee62f9439b4c270e2895042f788d10b671bdc2bb5ee7091bc1c4228adb10864be141f7510b0765241c183d983047c442c10e13b903f0709409692e5021b73ac058297b013a59a400000018ff55f21
  (cond (Nat.ble i 85)
  0x6607b315975a9e96558dbc58c2f49b61e94a55846c4415fb1028d6de95a95ae839a56b9077959e5de6d642d0db549d5f954e215f75349dc8d4666c695149081d4502b715080579d3c1f8454bb7cea51d8ad01462bf08515b9e5342f8f0250ba8ce54292610d0a2879b428a1e1d09c59e74250474d06d0107409a4d0d02693313feabbccfe661453f3e7ee4fa043a13ca9e76cf1f05053c7c13dcee4c1bb3836159ce037a81380a276cdf9dff33793685cd8010f533623b84cd5f3e7333bfd94cceff57331b105ccc6c4093184c5c4c5859fb308b5e04bea0f7b2f4d26acb353c492cbb730cae165072b70a524ab8a6512a9aabc4a959b492920a32ca3920572847b29c9b947b926af148c97b03b9255b04dc8c8c74921c43c4c822c8611d01a70c7396af51b7e730c6ba42e31ae90b546abb79b1a5ca91c695c8b71a5722a465fd2ab193799cc6167177175b07a45bbca3316ef289459df5971592e6144f0a5d9138de884496989111f3715c42c1c1510b0701c3c0bc410d7dfee4351f7fb0d47df94329c4f10c6970942994ffb0a37108c24d354309217984247741308b0039421cae9507cbdd541b74e85064f708411af009046bbfc411465d3031ccc5c0a71b89029c6dec098cf29025b1adc089a841020c82c4071b0b501800cac000000591fc0cde
  0x62cd30558a6b68562232ead7bb85735ddf27c576cdeab5d2801a5747fc855d1ff1c5710063959f1480d67c51f559e74505668ace9586dcee55ed7611569ef09d53a892b54e728dd3d2e8454f4ba0dd3999ba54dfa5c2d379d9614c67d5252eef2f74b8aef052a866c34a14fb0d2073bcb47dbaa0d1e33d61478a76551ac52c346621c65194ae85464ebce5193af2b461f760d187dd75460aab2d182aab3448398450d2b7a74332e75d0ccb9c9420e356d053c2954119306d037679b40a9b065023531540431b4500d0c273fffcac4ead92f73a7036e4e5c240b392577ccdf0f53737c3d4a4cb2767530ff6ac4b85a4672d3cacccaddb187293f1044a23de35282b7204975c091255d120c954a411238a3ee48d8c8b9236322ac8a0c4e92282fb6489983391f0b4e0c7bcc7ab1ef31e5c7bad9b51e624da478489bb1cb3fb2c7229b611bc297c46a14ed51a558e5c69563891a2ad46c66c84f319107a146144639174594ec54dec251537b05c54dec0914f42da453690f9142d05dc49b3c93121b71a4479a98511c505a4470dbf1112bd5e444925270fa2a84c3b7d7d30bbf981c23c230708f08bc4220f719085d17c421745e3068e0d141917a03058b489c1585683053b34e4147d041049d17840b7c7030272791c0456ac300000044000000393942bab))
  (cond (Nat.ble i 87)
  0x7ba29a15edf9ce37a5a7255e7519db79051195e32dff776cfb85ddb043f57550448dd2fb8c373deac6dc7b603971054295bfe31a36e3ceaedb82bf236bb497ddab2855b6aca1505a8a4e2966d4525d926fbd7649bef2590df889628e580d87c37c761bc7d857da48775f1419057c506335ea115d57417d9b5ac2808d658a2fb56b87a0555f6bcb5512071d536bb4554910d154979eb35208416d482104551caa8553b8d8b74c51bc5d2fe7f3b4b3539252bbd95549e0905d278240947821d2d1e08739444201e50dc04e5427da95507bc185408d9d24fc89f293ef98decfba97373e0aea24f420d2b3cb27b4cf16b02b3af5df84ebd77d33a1ba614e428997384fa7a4e0ab673380d6dc4dc7f64936b5b4dcd6710a9351520dcd0fe789343f9dc4ce493053312472cc68bdf33162d69cc20c2553083091cb777e832d37ce44b15ad032c393d9cac781832b1e05d4ac67e2929a4d94ca5d80a329733b8c9801b472468fc148bf86c122fe1acc8b0fbcb2075be04742db671b761184686e9f919ab765c6425bb71886d56c5fd665b16a60c444e120651384815c44abe9310e6130443984b310bcfda440b819b102e06143c86bf10c3c39542fa5f450b95d36c2e574c10ad8bb1421d5f69086eb39c1ec6e9b01b59e6c0424df1010087dc000000b952bc76a
  (cond (Nat.ble i 88)
  0x8ecab1a633372758a5d759624b1751892c5d0e23787f18873d05e1fc282984277f9e0f16ff38176eaa5fc02c7b7d88a745ec593237a29ecedda6c1f775930f6dcfc0f4b72c3f025ca252637265d145c4c6e51709e059dc1121257044845dbca86156f296aedbca5aa369ab2be59dabf996624598595b32d3655ad5dd828ff0b6028e68d80884815ffd6da57efbc735f9d50cd7e754215ec502ed5b0424955e823ad5459b9953b9a94d4ee6a455370b64d4baf76352e76a25469493351a524953fcbed14f1ab645350c7134c45a4e530b66054b5c421d235d55347ef9c551f9ea4946df129d1b6ce7746836b9d1a0dad9464318ed188ab114504e3150ff6c6143fdb14d0ff6c4543eab05d0caba8141f03fdd0267d734099f5950267d573c26ec04f05a7713b722a84ebc142b3909aeccde635173606ca6cd6d394b324f5814c70299930cf90ecbce5c752e6a3c54b994df72d331bacaea1ae12ba86b4cab77c752a0ae284968bff32404a88c8ecbc25208911646c473231b11cc5467ecc4119fb30cc67ecc2519d3a26c669306919a4c16c6366dc318d9b6d45f0eb01170119e44e489d11378f78c43601e90f7f65043069ae90c1a6b6c1f901b3078f189c1b3995105c2a98413d5f4103e47f6c0e07499026ab49c0745ab50083c6cc0000001971a9f20
  0x75480665d3cae21727b09adc3a80616eee5b95b8a203b6a3709e59ea675562606b8d8965487623c9c6583bac03601c369d7a516315d55586d719d33b5bc7889d6b2c6c95a85470568089335a02249567481215988b28d5f042e557c10b455aa456556a9155d576482155d9204d5546b2b5551ac5555311a3543d8fad4d6ec65524b0aed46fddd551bf771d46fddb951557a9d43a376b4b8a484d2cc0e714acf312d2b2424349d621e5275886b499f588d24ea7074881b2c51e1c6c7462f00ad0dfe79b40d5d644fc9be5b3e4f405cf31b5173b8fc464ec579cb3aa33a0ce8713a339a6912ce2144713842e1ecde0e3c7361e0dccd24f30733a55c2cce5f1a93397c644cdbcfd331ea28ccbdc8c992ebfb6c4bafeda32d3e6264aeb82d52af7b4cca61e7b528ecf3949f78ceb25643a2c950dd9924c0bf44913f2f123cd81448ce3b3122fa08647edd6f31ebfe55c79207d91db0710c761c2cb1d73e44c75b49d11be10d0c638fd9718c2c40c60ca08b1763d91c5c7c40314e0f7c45383de314551144515444312bf3f0c4afcfb5124828443ee5a750f8adbe4380ead30d09cf2c32920190bd6a40c2cd6b0508a7c98c20eedb1072ff08c1cbfc15062de864187349704d70b540a4fa4302745f2c093d89100c26584030995300c2651400000059955f3f5)))
  (cond (Nat.ble i 92)
  (cond (Nat.ble i 90)
  0x6c695d95b1a57516ba51685ab23df16929e8e5a1f30a1682ab48d994c1076606b2659297c05637820858d889db61f69d85871a00361c67fd5867c1875eac76ad79f59975de1565574d361b5cbbf54572efd435bcba1d56d465f55b05e49568984c959ece88d64b784b571ff48d57900d15528b20d520bfa5524465c541b8f03500e42ad3f128034e0a9f6d31fc8414c4a2e452f9bf774acf428d2b34c314acd308d26700eb4841788d19b2beb4365735d0476ed7411dbb24fb64f393d547e84f1a9a113c6a680cee65c493a42bb9cdc58df13594a91cd45a6e535169b5cc192033302ac3ecc0576fb2fa9d8e4ba7dfe52e3c7f24b043f732be48a04af550092bd53fc4a614e652985395ca535e3b2924f404a27e7c9287fc7cc9fdbbd9273b3c949c53ae526ce00949b380172698b21c992366526083f5c9820fc92519f1e48effe9b23ac9a248a200d321b9ee64859c56120e4041c8201ef91fcfc31c7a30f611c7aa3546c45d691aaefc9c6345d671879a95c60880d316ad47245804e85160139dc5804e691520fc2c529d9fb13d05c2c4729e89104aaad43f6a5390faa9c4c3eaa7010de3bb1c30ce82b0c0728642b54f810a7b37c4232dcd1088c73542034f350728e4e4175df4104c8896412ae3590395309c0e54c190000005c00000099b2f6cd9
  (cond (Nat.ble i 91)
  0x8de83dde30d33738c02e8e62ef915b89202d1622891f7875c30ee1b0304185c531861714c5385c5311616b864183a7f54e013cd2b7cd8aa5dedff5a77b7fd665edff58b78f37185dfdeb91755ce19dd4c3ff3742b11d5ca489b570f0be65bdd4eb96ebed59db3d1b6b6c958d8da99ae816824a9959d466a36744fd5596e8a2764ddcfe58e67573636150d58d4244761b414cd858414b60cfbfad7f843095f331ce57a8586b5d07af1d6d425735b1129a568657d75938c025604060b57964a2d5e5927b56b52ced5ad4b2555ede05554dbaa55536ea5d53d3219549d65ed50e46f9524cf995445d3b3504288ed372425b4ab54c4d278965b49e25905237fe9747644b151d912b747644aa5145bd87439182850b8f3594162c50502ee7a940bb9e6cfbeb7fb3c7c7e6ceb532833ad4c9d4eb532613a275f2cdb8cfe13696f6d4d68c2d733f79414c595889314ef904bd49c912e9d2c44b5b81a52a82f14caa0bc45290f122ca0e515b2839452c9f2f2f72554472491c9dc52369945c810d1b5202b9b248029be91f9468846786bfb18beeba45e8739b175b22d457a68a71505c81c4e0409312813dac4310c750e65ecd43997b270dc05e9432820870c3d372c2e4c9c10a95a72428d9e2309de6d54276d123062c00cc1249301028d9194000000b9ce11250
  0x9babed86672703399c4f6266180493977da64e594e18593cfe52e49adaa591fc1f6645ecf43915fefd6402bd498e498a9e34fc41b8a7e66c628fa1d38a091e5e0d198f982a5ff660747009800b3eadffbf1e77ec95495df6ac1977be8305ddb3cf57312c5ddc9d6733726b67e5b709e2b6c16db05aa8893b6942fdeda1155876823b1e59f73ef1671aa1d598d29076634a3c598d28e363a2bf158d2cd295fda44dd7a5a6935e73596d730abc95bec985d6a485cb55515ea551d99cb53ce979d4d6a587535a95e5456dc5350be872541559a54fff6bcd3d3c9e14f035f253acf0b14c6221cd270e83b485fa415217e8f7477a2b1d1bfa96746ef7c2d14e03a1430c7ca4fed22fb3db8c5ecf51d4e13bbc8044e52d6b7394b5aa4e2647c13787544cd0b1957342205acc7a2d7b303fa5e4b54c0972d530224b42a0e929c2874ca70a1c52855a3249f398bb27a9df549ddaa7b2776a9849424795242b97e48fe45592279c484875e18521d785dc870bac3208d18147fe151b1f18360473b53451c4041cc6f292131a30c10c650ad01164a5a4c54b07130fb0be443cc24550ec416dc34442770bc8be142aaa4810a413c042904ef30921d2dc171952105b92f1411dc7e70338eed40bf787702a8daac0aa369102a8da0c0857c210000004c00000059f19b9fc))
  (cond (Nat.ble i 93)
  0xadefbfdeafef537aa0ee796a5f6af9a8ccb796a2d13a1a687bfce98dffa7a637f84e95f219ba523be4e931b8a3a4c6e2569310ca5a47b1f269047141a3eb94de7b365699c56e75e50a57699133776e445cd738d93c7ce363dc3b8cfbfbde3301c218c00438e26deab389a1ad56201d16b87f731561cbe23385f36506037cc31804150e5f7532577d2d3595d8b623774c08c2dcbb64d172ed9305bae0e256eb8385dbae0e096d6f0c5db5bc30969ea4745a5ab54562651b1d874299b609922e57c5a0895a22e19d6607d015981f3cd4ce0447532cd4ed34dbd9b4c29649d2c10219485ed64d1abc16146af054d1abc14546af04dd1796a25447ebd550d79c79435e718509bcc3b41d1331502d6e1340884f94feafde53db52b4cf6d1a373db468a4f1c0d773b3a0d4ce092009376d2804d9b128733df022ccce28b332e414ccca02f0930e51cdcbbd27452ea21944b5190e92d28392cb1c00e92ba669e4a821ae52a086b5ca715c0528a36e4c991344722c6124c82bac931ef7c324749d13b1c2af99470947371c0e21a4703885b1b70430c6738ee5195a14d4646ae8716be9124593cbb713aee4944da2e5b1271629c47ee0d711fb8324412e9030f9c04ec381a01b0d03faa42957c3309a54fac218f1b302b3bd5c08ee1d300c3a55c000000ba1894b06
  (cond (Nat.ble i 94)
  0x974f65ce5a2a2539556c61e539819793c3e20649e448191c4b8ce446eae99103ca664165fe390209e6e394d66b8c99ce5e30a643188c4f4261f68d49860d28561834a07843ee3de0e0cf337d1e7d25ecfdb657ac03315e18bdb578544f25dea43a177129dedd9663a97577d5ddd3a78f974e5725dd1a372771de8f5dba11bb36e846e95ba004356e17b2cdb2376776ada3095a5aeb6365943dc59650f6365943d55927dff764435c0586bb63b5c0ce7255d80ec956e5616d57109e355c4275552f756b53e3e4dd4dfdce152badd5d467f20b5193a00d464e7f14dc67a652b7f1f7489a4ba51f612b347a4842d1b208a546c8225d1795621456c882514da0db41d0482d03cef5b3ffcdf44fdee8753f14eb2cf441cd73ce47ddcf0506fb3bb42d04e82c83139652d04d631c9130c2cb8cc30b2d530543edcad437c92b360f4ca9d064128d303e49a40e55269039049a40e33255980dc90a41c523f60ba48c8d7d322c9c25c89a327521d1d09c7e9a5811fa682847daa5471d1b584459fa42b1586906c561a40112b85eec48e941710ce1adc424e2b310938a94418a2e90ff0da1c3fc36790fa553043be289b0d3cc95c33c0a710c74a16c31d28410c6995d430ac1f10c2b078c27c9a9b092f3a5c23a1a470783a6840cce54102bb96940000005a4410a06
  0x13320c403bbc71002b2c8c0000001a69e5062)))))))
def record (i : ℕ) := Nat.land 1073741823
  (Nat.shiftRight (pack (Nat.div i 128)) (Nat.add 32 (Nat.mul 30 (Nat.mod i 128))))
def pos (i : ℕ) := Nat.succ (Nat.mul 2 (Nat.add
  (Nat.land 4294967295 (pack (Nat.div i 128))) (Nat.shiftRight (record i) 4)))
def offset (i : ℕ) := Nat.land (record i) 15

def small0 (n : ℕ) : Bool :=
  decide (n = 11) ||
  (decide (n = 13) ||
  (decide (n = 17) ||
  (decide (n = 19) ||
  (decide (n = 23) ||
  (decide (n = 29) ||
  (decide (n = 31) ||
  (decide (n = 111634) ||
  (decide (n = 851930) ||
  (decide (n = 1131430) ||
  (decide (n = 2170468) ||
  (decide (n = 11594086) ||
  (decide (n = 24907376) ||
  (decide (n = 46883204))))))))))))))
def small1 (n : ℕ) : Bool :=
  decide (n = 104509157) ||
  (decide (n = 112715632) ||
  (decide (n = 119977786) ||
  (decide (n = 170333882) ||
  (decide (n = 210318842) ||
  (decide (n = 351137890) ||
  (decide (n = 362172508) ||
  (decide (n = 446193106) ||
  (decide (n = 465277198) ||
  (decide (n = 466982674) ||
  (decide (n = 467857456) ||
  (decide (n = 517108642) ||
  (decide (n = 567487248) ||
  (decide (n = 572960376))))))))))))))
def small2 (n : ℕ) : Bool :=
  decide (n = 627704572) ||
  (decide (n = 697249484) ||
  (decide (n = 699169354) ||
  (decide (n = 806386610) ||
  (decide (n = 835116100) ||
  (decide (n = 931475234) ||
  (decide (n = 951005502) ||
  (decide (n = 972987072) ||
  (decide (n = 1263670878) ||
  (decide (n = 1354835448) ||
  (decide (n = 1377941106) ||
  (decide (n = 1597537688) ||
  (decide (n = 1613076532) ||
  (decide (n = 1721924174))))))))))))))
def small3 (n : ℕ) : Bool :=
  decide (n = 1774197294) ||
  (decide (n = 1834035576) ||
  (decide (n = 1937866830) ||
  (decide (n = 2204764840) ||
  (decide (n = 2312226890) ||
  (decide (n = 2329628039) ||
  (decide (n = 3072580346) ||
  (decide (n = 3213332998) ||
  (decide (n = 3410619289) ||
  (decide (n = 3809953009) ||
  (decide (n = 3851237086) ||
  (decide (n = 3857010529) ||
  (decide (n = 4046073540)))))))))))))
def listed (n : ℕ) : Bool :=
  small0 n ||
  (small1 n ||
  (small2 n ||
  (small3 n)))
noncomputable def blocked (n : ℕ) : Bool :=
  Nat.ble 1 n && Nat.ble n 5591723899 && (Nat.ble 1 (Nat.mod num n) || listed n)
noncomputable def acceptable (i : ℕ) : Bool :=
  let j := pos i
  let a := offset i
  Nat.ble 1 j && cond (Nat.beq a 15)
    (blocked (j-1) && blocked (j+12)) (Nat.ble a 11 && blocked (j+a))
noncomputable def check : ℕ → ℕ → Bool
  | 0, i => Nat.ble total i || acceptable i
  | d+1, i => check d (Nat.mul i 2) && check d (Nat.succ (Nat.mul i 2))

set_option maxHeartbeats 20000000 in
theorem checked_0 : check 13 0 = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem checked_1 : check 13 1 = true := by decide +kernel
theorem checked_14_0 : check 14 0 = true := by
  rw [check, Bool.and_eq_true]
  exact ⟨checked_0, checked_1⟩
theorem checked : check 14 0 = true := checked_14_0

set_option maxHeartbeats 1200000 in
theorem short_ok0 {n : ℕ} (h : small0 n = true) : Even (parts n) := by
  simp only [small0, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact even_of_large_prime (p := 11) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 13) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 17) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 19) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 23) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 29) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 31) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 55817) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 85193) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 113143) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 12619) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 16901) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 119747) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 120833) (by decide) (by norm_num) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
theorem short_ok1 {n : ℕ} (h : small1 n = true) : Even (parts n) := by
  simp only [small1, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact even_of_large_prime (p := 14489) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 30763) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 22409) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 102983) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 125339) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 121501) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 97463) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 91097) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 103349) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 56963) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 85751) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 64301) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 121883) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 82039) (by decide) (by norm_num) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
theorem short_ok2 {n : ℕ} (h : small2 n = true) : Even (parts n) := by
  simp only [small2, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact even_of_large_prime (p := 62297) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 64109) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_short 699169354 6691 1 5 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact even_of_large_prime (p := 81371) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 91771) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_short 931475234 4007 1 10 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact even_of_large_prime (p := 128549) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 123601) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 131059) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 82171) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 90523) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 96797) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 81157) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 129293) (by decide) (by norm_num) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1200000 in
theorem short_ok3 {n : ℕ} (h : small3 n = true) : Even (parts n) := by
  simp only [small3, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact even_of_large_prime (p := 64747) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_short 1834035576 1237 3 48 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact even_of_large_prime (p := 107839) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 89917) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_short 2312226890 2281 1 29 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact even_of_large_prime (p := 69151) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_short 3072580346 8573 1 9 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact even_of_large_prime (p := 120503) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_short 3410619289 11981 0 6 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact even_of_large_prime (p := 88069) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_short 3851237086 17707 1 4 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact even_of_large_prime (p := 87833) (by decide) (by norm_num) (by decide) (by decide) (by decide)
  · exact even_of_large_prime (p := 102019) (by decide) (by norm_num) (by decide) (by decide) (by decide)

theorem short_ok {n : ℕ} (h : listed n = true) : Even (parts n) := by
  simp only [listed, Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · exact short_ok0 h
  · exact short_ok1 h
  · exact short_ok2 h
  · exact short_ok3 h

theorem blocked_even {n : ℕ} (h : blocked n = true) : Even (parts n) := by
  simp only [blocked, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hn, hi⟩, he | he⟩ := h
  · apply Nat.not_odd_iff_even.mp
    intro ho
    have hh := Nat.dvd_iff_mod_eq_zero.mp (common_dvd hn (by omega) ho)
    exact (Nat.ne_of_gt he) hh
  · exact short_ok he

theorem check_at {d i a : ℕ} (h : check d a = true) (hi : i < total)
    (hl : a * 2^d ≤ i) (hu : i < (a+1) * 2^d) : acceptable i = true := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hl hu
    have : a = i := by omega
    rw [this, check, Bool.or_eq_true, Nat.ble_eq] at h
    exact h.resolve_left (not_le_of_gt hi)
  | succ d ih =>
    rw [check, Bool.and_eq_true] at h
    rw [pow_succ] at hl hu
    by_cases hs : i < (2*a+1)*2^d
    · exact ih h.1 (by change (a*2)*2^d ≤ i; nlinarith)
        (by change i < (a*2+1)*2^d; rw [Nat.mul_comm a]; exact hs)
    · exact ih h.2 (by change (a*2+1)*2^d ≤ i; rw [Nat.mul_comm a]; omega)
        (by change i < (a*2+1+1)*2^d; nlinarith)

theorem run_not_even {k n : ℕ} (h : IsStart 13 k) (hl : k ≤ n) (hu : n < k + 13)
    (he : Even (parts n)) : False := by
  have h1 := h.2.1 (n-k) (by omega)
  rw [Nat.add_sub_of_le hl] at h1
  exact Nat.not_even_iff_odd.mpr h1 he

theorem excludes_at (i k : ℕ) (hi : i < total)
    (hk : k = pos i - 1 ∨ k = pos i) : ¬ IsStart 13 k := by
  intro hs
  have h := check_at checked hi (by norm_num) (by simpa only [zero_add, one_mul] using lt_of_lt_of_le hi (show total ≤ 2^14 by decide))
  simp only [acceptable, Bool.cond_eq_ite, Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hpos,h⟩ := h
  split at h
  · rw [Bool.and_eq_true] at h
    rcases hk with h1 | h1
    · exact run_not_even hs (by omega) (by omega) (blocked_even h.1)
    · exact run_not_even hs (by omega) (by omega) (blocked_even h.2)
  · rw [Bool.and_eq_true, Nat.ble_eq] at h
    exact run_not_even hs (by omega) (by omega) (blocked_even h.2)

/-- Search records by increasing j. Only soundness of a successful lookup
is needed. The coverage computation is separate. -/
def lookup (j : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d+1, l, r =>
    let i := (l+r)/2
    if i < total ∧ pos i = j then true
    else if j < pos i then lookup j d l i else lookup j d (i+1) r

def contains (j : ℕ) : Bool := lookup j 15 0 total

theorem lookup_sound {j d l r : ℕ} (h : lookup j d l r = true) :
    ∃ i, i < total ∧ pos i = j := by
  induction d generalizing l r with
  | zero => simp [lookup] at h
  | succ d ih =>
    simp only [lookup] at h
    split at h
    · rename_i ht
      exact ⟨_,ht⟩
    · split at h <;> exact ih h

theorem excludes (j k : ℕ) (h : contains j = true)
    (hk : k = j - 1 ∨ k = j) : ¬ IsStart 13 k := by
  obtain ⟨i, hi, he⟩ := lookup_sound h
  exact excludes_at i k hi (by rw [he]; exact hk)

end SRS.Cert


namespace SRSPack

/-- An odd difference modulo 16 determines both square residues. -/
theorem classes_unique :
    ∀ c < 4, ∀ d < 4, ∀ e < 4, ∀ f < 4,
      (c^2+16-d^2)%16%2 = 1 →
      (c^2+16-d^2)%16 = (e^2+16-f^2)%16 → c = e ∧ d = f := by
  have h : ∀ c d e f : Fin 4,
      (c.val^2+16-d.val^2)%16%2 = 1 →
      (c.val^2+16-d.val^2)%16 = (e.val^2+16-f.val^2)%16 →
      c.val = e.val ∧ d.val = f.val := by decide +kernel
  exact fun c hc d hd e he f hf => h ⟨c,hc⟩ ⟨d,hd⟩ ⟨e,he⟩ ⟨f,hf⟩

theorem hit_indices {n r c d : ℕ} (hc : c < 4) (hd : d < 4) (_hr : r < 8)
    (hcd : (c^2+16-d^2)%16 = 2*r+1) (h : Hit (16*n+2*r+1)) :
    ∃ u v : ℕ, 16*n+2*r+1 + idx d v ^ 2 = idx c u ^ 2 ∧
      idx c u ^ 2 ≤ (9*(16*n+2*r+1))/8 := by
  obtain ⟨x,y,hx,hy,e,lo,hi⟩ := h
  have ho : Odd (16*n+2*r+1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨a,b,he,_,hb⟩ := SRS.squareDiff ho
    ⟨0,x,y,hx,hy,by simpa using e,lo,by simpa using hi⟩
  obtain ⟨c',hc',ha⟩ := idx_complete a
  obtain ⟨d',hd',hb'⟩ := idx_complete b
  rw [← ha, ← hb'] at he
  rw [← ha] at hb
  have hcd' : (c'^2+16-d'^2)%16 = 2*r+1 := by
    have : d'^2 ≤ 3^2 := Nat.pow_le_pow_left (by omega) _
    rw [idx_square hc', idx_square hd'] at he
    omega
  obtain ⟨rfl,rfl⟩ := classes_unique c hc d hd c' hc' d' hd'
    (by rw [hcd]; omega) (hcd.trans hcd'.symm)
  exact ⟨a/4,b/4,he,hb⟩

/-- Extract the odd residue class `2*r+1` for the closed block `[L,H]`.
A failed bounds check or carry check conservatively marks all candidates. -/
def lane (L H r c d a b t s w off R : ℕ) : ℕ :=
  let high := 16*H+15
  let P := X c a b 16 s * Y d 0 t 16 w
  if L ≤ H ∧ c < 4 ∧ d < 4 ∧ (c^2+16-d^2)%16 = 2*r+1 ∧
      (a = 0 ∨ idx c (a-1)^2 < 16*L) ∧ high+high/8 < idx c b ^2 ∧
      high/8 < idx d t ^2 ∧ b ≤ a+2^16 ∧ t ≤ 2^16 ∧ s ≤ sq c a ∧
      sq d (t-1) ≤ w ∧ 16*(L+w)+2*r+1+d^2 = 16*(s+off)+c^2 ∧
      (b-a)*t ≤ tot P R
  then strip P off (H-L) else every5 (H-L+1)

theorem lane_ok {L H r c d a b t s w off R m i : ℕ}
    (hm : m = lane L H r c d a b t s w off R) (hr : r < 8) (hi : i ≤ H-L)
    (hp : Hit (16*(L+i)+2*r+1)) : m.testBit (5*i) = true := by
  rw [hm]
  unfold lane
  dsimp only
  split
  · rename_i hg
    obtain ⟨hLH,hc,hd,hcd,hl,hu,hv,hb,ht,hs,hw,ho,hcount⟩ := hg
    obtain ⟨x,y,he,hx⟩ := hit_indices hc hd hr hcd hp
    obtain ⟨hxa,hxb⟩ := sq_bounds c a b x _ _ hc hl hu (by omega) (by omega)
    have hyt := (sq_bounds d 0 t y 0 _ hd (Or.inl rfl) hv (Nat.zero_le _) (by omega)).2
    apply strip_hit hi
    apply product_hit c d a b t s w R x y (off+i) hc hd hb ht hs hw hcount hxa hxb hyt
    rw [idx_square hc, idx_square hd] at he
    omega
  · exact every5_hit (Nat.lt_succ_of_le hi)

end SRSPack


namespace SRSPack
open OMA.S_oeis_a395533

/-- A length-13 run contains six odd inputs, beginning at k or k+1.
The known even predecessor of the length-14 run covers the final
partial block. -/
theorem no13 (span : Span SRS.Cert.pos SRS.Cert.total 0 349482741)
    (k : ℕ) (hk : 1 ≤ k) (hmax : k < 5591723860) : ¬ IsStart 13 k := by
  intro hs
  by_cases hlast : 5591723859 < k + 13
  · exact SRS.Cert.run_not_even hs (by omega) hlast SRS.left14
  let j := k + (k+1)%2
  have hj : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hh (i : ℕ) (hi : i < 6) : Hit (j+2*i) := by
    have hn : Odd (j+2*i) := Nat.odd_iff.mpr (by dsimp [j]; omega)
    have hp : Odd (parts (j+2*i)) := by
      rw [show j+2*i = k+((k+1)%2+2*i) by dsimp [j]; omega]
      exact hs.2.1 _ (by omega)
    obtain ⟨v,u,he,hle,hlt⟩ :=
      (SRS.t_ne_iff_odd hn).mp ((SRS.odd_parts hn.pos).mp hp)
    rw [he] at hn
    obtain ⟨hv,hu⟩ := Nat.odd_mul.mp hn
    exact ⟨u,v,hu,hv,he.trans (Nat.mul_comm v u),hle,hlt⟩
  obtain ⟨i,hi,hpos⟩ := span j (by omega) (by dsimp [j]; omega) hj hh
  exact SRS.Cert.excludes_at i k hi (by rw [hpos]; dsimp [j]; omega) hs

theorem finish (span : Span SRS.Cert.pos SRS.Cert.total 0 349482741) :
    ¬ (∀ n : ℕ, 2 ≤ n → a n < a (n + 1)) :=
  SRS.refute (no13 span) SRS.confirmed14

end SRSPack

namespace SRSPack
open SRS.Cert

set_option maxHeartbeats 100000000 in
noncomputable def v34_0 : {m : ℕ // m = lane 270849125 349482741 0 1 0 16457 19829 6610 270857535 43678881 43670471 33196169} :=
  ⟨eval% strip (X 1 16457 19829 16 270857535 * Y 0 0 6610 16 43678881) 43670471 78633616, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v34_1 : {m : ℕ // m = lane 270849125 349482741 1 2 1 16457 19828 6609 270849306 43668968 43668787 33189884} :=
  ⟨eval% strip (X 2 16457 19828 16 270849306 * Y 1 0 6609 16 43668968) 43668787 78633616, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v34_2 : {m : ℕ // m = lane 270849125 349482741 2 3 2 16458 19828 6609 270890451 43672272 43630946 33180333} :=
  ⟨eval% strip (X 3 16458 19828 16 270890451 * Y 2 0 6609 16 43672272) 43630946 78633616, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v34_3 : {m : ℕ // m = lane 270849125 349482741 3 0 3 16458 19829 6610 270865764 43682185 43665547 33193202} :=
  ⟨eval% strip (X 0 16458 19829 16 270865764 * Y 3 0 6610 16 43682185) 43665547 78633616, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v34_4 : {m : ℕ // m = lane 270849125 349482741 4 3 0 16458 19828 6610 270890451 43678881 43637555 33181655} :=
  ⟨eval% strip (X 3 16458 19828 16 270890451 * Y 0 0 6610 16 43678881) 43637555 78633616, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v34_5 : {m : ℕ // m = lane 270849125 349482741 5 2 3 16457 19828 6610 270849306 43682185 43682005 33192528} :=
  ⟨eval% strip (X 2 16457 19828 16 270849306 * Y 3 0 6610 16 43682185) 43682005 78633616, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v34_6 : {m : ℕ // m = lane 270849125 349482741 6 1 2 16457 19829 6609 270857535 43672272 43663863 33194848} :=
  ⟨eval% strip (X 1 16457 19829 16 270857535 * Y 2 0 6609 16 43672272) 43663863 78633616, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v34_7 : {m : ℕ // m = lane 270849125 349482741 7 0 1 16458 19829 6609 270865764 43668968 43652330 33190558} :=
  ⟨eval% strip (X 0 16458 19829 16 270865764 * Y 1 0 6609 16 43668968) 43652330 78633616, by decide +kernel⟩
noncomputable def mat34 : ℕ → ℕ
  | 0 => v34_0.val
  | 1 => v34_1.val
  | 2 => v34_2.val
  | 3 => v34_3.val
  | 4 => v34_4.val
  | 5 => v34_5.val
  | 6 => v34_6.val
  | 7 => v34_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone34 : Span pos total 270849125 349482741 := by
  apply span_ok mat34 pos total 270849125 349482741 9533 2631
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v34_0.property (by decide) hi hp
    · exact lane_ok v34_1.property (by decide) hi hp
    · exact lane_ok v34_2.property (by decide) hi hp
    · exact lane_ok v34_3.property (by decide) hi hp
    · exact lane_ok v34_4.property (by decide) hi hp
    · exact lane_ok v34_5.property (by decide) hi hp
    · exact lane_ok v34_6.property (by decide) hi hp
    · exact lane_ok v34_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v33_0 : {m : ℕ // m = lane 209908071 270849125 0 1 0 14488 17456 5819 209909388 33849124 33847807 25728589} :=
  ⟨eval% strip (X 1 14488 17456 16 209909388 * Y 0 0 5819 16 33849124) 33847807 60941054, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v33_1 : {m : ℕ // m = lane 209908071 270849125 1 2 1 14488 17456 5819 209916632 33852033 33843472 25725977} :=
  ⟨eval% strip (X 2 14488 17456 16 209916632 * Y 1 0 5819 16 33852033) 33843472 60941054, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v33_2 : {m : ℕ // m = lane 209908071 270849125 2 3 2 14488 17456 5819 209923876 33854942 33839137 25723364} :=
  ⟨eval% strip (X 3 14488 17456 16 209923876 * Y 2 0 5819 16 33854942) 33839137 60941054, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v33_3 : {m : ℕ // m = lane 209908071 270849125 3 0 3 14489 17456 5818 209931121 33840397 33817348 25717261} :=
  ⟨eval% strip (X 0 14489 17456 16 209931121 * Y 3 0 5818 16 33840397) 33817348 60941054, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v33_4 : {m : ℕ // m = lane 209908071 270849125 4 3 0 14488 17456 5819 209923876 33849124 33833319 25722201} :=
  ⟨eval% strip (X 3 14488 17456 16 209923876 * Y 0 0 5819 16 33849124) 33833319 60941054, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v33_5 : {m : ℕ // m = lane 209908071 270849125 5 2 3 14488 17456 5818 209916632 33840397 33831837 25723650} :=
  ⟨eval% strip (X 2 14488 17456 16 209916632 * Y 3 0 5818 16 33840397) 33831837 60941054, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v33_6 : {m : ℕ // m = lane 209908071 270849125 6 1 2 14488 17456 5819 209909388 33854942 33853626 25729753} :=
  ⟨eval% strip (X 1 14488 17456 16 209909388 * Y 2 0 5819 16 33854942) 33853626 60941054, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v33_7 : {m : ℕ // m = lane 209908071 270849125 7 0 1 14489 17456 5819 209931121 33852033 33828984 25719588} :=
  ⟨eval% strip (X 0 14489 17456 16 209931121 * Y 1 0 5819 16 33852033) 33828984 60941054, by decide +kernel⟩
noncomputable def mat33 : ℕ → ℕ
  | 0 => v33_0.val
  | 1 => v33_1.val
  | 2 => v33_2.val
  | 3 => v33_3.val
  | 4 => v33_4.val
  | 5 => v33_5.val
  | 6 => v33_6.val
  | 7 => v33_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone33 : Span pos total 209908071 270849125 := by
  apply span_ok mat33 pos total 209908071 270849125 7444 2089
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v33_0.property (by decide) hi hp
    · exact lane_ok v33_1.property (by decide) hi hp
    · exact lane_ok v33_2.property (by decide) hi hp
    · exact lane_ok v33_3.property (by decide) hi hp
    · exact lane_ok v33_4.property (by decide) hi hp
    · exact lane_ok v33_5.property (by decide) hi hp
    · exact lane_ok v33_6.property (by decide) hi hp
    · exact lane_ok v33_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v32_0 : {m : ℕ // m = lane 162678755 209908071 0 1 0 12755 15367 5123 162709158 26234884 26204481 19929474} :=
  ⟨eval% strip (X 1 12755 15367 16 162709158 * Y 0 0 5123 16 26234884) 26204481 47229316, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v32_1 : {m : ℕ // m = lane 162678755 209908071 1 2 1 12755 15367 5123 162702780 26237445 26213420 19932798} :=
  ⟨eval% strip (X 2 12755 15367 16 162702780 * Y 1 0 5123 16 26237445) 26213420 47229316, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v32_2 : {m : ℕ // m = lane 162678755 209908071 2 3 2 12754 15367 5122 162683647 26229762 26224870 19936625} :=
  ⟨eval% strip (X 3 12754 15367 16 162683647 * Y 2 0 5122 16 26229762) 26224870 47229316, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v32_3 : {m : ℕ // m = lane 162678755 209908071 3 0 3 12755 15368 5122 162690025 26227201 26215932 19936374} :=
  ⟨eval% strip (X 0 12755 15368 16 162690025 * Y 3 0 5122 16 26227201) 26215932 47229316, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v32_4 : {m : ℕ // m = lane 162678755 209908071 4 3 0 12754 15367 5123 162683647 26234884 26229992 19937649} :=
  ⟨eval% strip (X 3 12754 15367 16 162683647 * Y 0 0 5123 16 26234884) 26229992 47229316, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v32_5 : {m : ℕ // m = lane 162678755 209908071 5 2 3 12755 15367 5122 162702780 26227201 26203177 19930749} :=
  ⟨eval% strip (X 2 12755 15367 16 162702780 * Y 3 0 5122 16 26227201) 26203177 47229316, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v32_6 : {m : ℕ // m = lane 162678755 209908071 6 1 2 12755 15367 5122 162709158 26229762 26199360 19928449} :=
  ⟨eval% strip (X 1 12755 15367 16 162709158 * Y 2 0 5122 16 26229762) 26199360 47229316, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v32_7 : {m : ℕ // m = lane 162678755 209908071 7 0 1 12755 15368 5123 162690025 26237445 26226176 19938422} :=
  ⟨eval% strip (X 0 12755 15368 16 162690025 * Y 1 0 5123 16 26237445) 26226176 47229316, by decide +kernel⟩
noncomputable def mat32 : ℕ → ℕ
  | 0 => v32_0.val
  | 1 => v32_1.val
  | 2 => v32_2.val
  | 3 => v32_3.val
  | 4 => v32_4.val
  | 5 => v32_5.val
  | 6 => v32_6.val
  | 7 => v32_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone32 : Span pos total 162678755 209908071 := by
  apply span_ok mat32 pos total 162678755 209908071 5744 1700
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v32_0.property (by decide) hi hp
    · exact lane_ok v32_1.property (by decide) hi hp
    · exact lane_ok v32_2.property (by decide) hi hp
    · exact lane_ok v32_3.property (by decide) hi hp
    · exact lane_ok v32_4.property (by decide) hi hp
    · exact lane_ok v32_5.property (by decide) hi hp
    · exact lane_ok v32_6.property (by decide) hi hp
    · exact lane_ok v32_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v31_0 : {m : ℕ // m = lane 126076035 162678755 0 1 0 11229 13529 4510 126107285 20331081 20299831 15447469} :=
  ⟨eval% strip (X 1 11229 13529 16 126107285 * Y 0 0 4510 16 20331081) 20299831 36602720, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v31_1 : {m : ℕ // m = lane 126076035 162678755 1 2 1 11228 13528 4509 126079212 20324318 20321141 15447673} :=
  ⟨eval% strip (X 2 11228 13528 16 126079212 * Y 1 0 4509 16 20324318) 20321141 36602720, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v31_2 : {m : ℕ // m = lane 126076035 162678755 2 3 2 11228 13528 4509 126084826 20326572 20317781 15445648} :=
  ⟨eval% strip (X 3 11228 13528 16 126084826 * Y 2 0 4509 16 20326572) 20317781 36602720, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v31_3 : {m : ℕ // m = lane 126076035 162678755 3 0 3 11229 13529 4510 126090441 20333335 20318930 15449936} :=
  ⟨eval% strip (X 0 11229 13529 16 126090441 * Y 3 0 4510 16 20333335) 20318930 36602720, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v31_4 : {m : ℕ // m = lane 126076035 162678755 4 3 0 11228 13528 4510 126084826 20331081 20322290 15446550} :=
  ⟨eval% strip (X 3 11228 13528 16 126084826 * Y 0 0 4510 16 20331081) 20322290 36602720, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v31_5 : {m : ℕ // m = lane 126076035 162678755 5 2 3 11228 13528 4510 126079212 20333335 20330159 15449476} :=
  ⟨eval% strip (X 2 11228 13528 16 126079212 * Y 3 0 4510 16 20333335) 20330159 36602720, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v31_6 : {m : ℕ // m = lane 126076035 162678755 6 1 2 11229 13529 4509 126107285 20326572 20295323 15446568} :=
  ⟨eval% strip (X 1 11229 13529 16 126107285 * Y 2 0 4509 16 20326572) 20295323 36602720, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v31_7 : {m : ℕ // m = lane 126076035 162678755 7 0 1 11229 13529 4509 126090441 20324318 20309913 15448133} :=
  ⟨eval% strip (X 0 11229 13529 16 126090441 * Y 1 0 4509 16 20324318) 20309913 36602720, by decide +kernel⟩
noncomputable def mat31 : ℕ → ℕ
  | 0 => v31_0.val
  | 1 => v31_1.val
  | 2 => v31_2.val
  | 3 => v31_3.val
  | 4 => v31_4.val
  | 5 => v31_5.val
  | 6 => v31_6.val
  | 7 => v31_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone31 : Span pos total 126076035 162678755 := by
  apply span_ok mat31 pos total 126076035 162678755 4504 1240
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v31_0.property (by decide) hi hp
    · exact lane_ok v31_1.property (by decide) hi hp
    · exact lane_ok v31_2.property (by decide) hi hp
    · exact lane_ok v31_3.property (by decide) hi hp
    · exact lane_ok v31_4.property (by decide) hi hp
    · exact lane_ok v31_5.property (by decide) hi hp
    · exact lane_ok v31_6.property (by decide) hi hp
    · exact lane_ok v31_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v30_0 : {m : ℕ // m = lane 97708927 126076035 0 1 0 9885 11909 3970 97728053 15752961 15733835 11966266} :=
  ⟨eval% strip (X 1 9885 11909 16 97728053 * Y 0 0 3970 16 15752961) 15733835 28367108, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v30_1 : {m : ℕ // m = lane 97708927 126076035 1 2 1 9885 11909 3970 97723110 15758915 15744732 11969636} :=
  ⟨eval% strip (X 2 9885 11909 16 97723110 * Y 1 0 3970 16 15758915) 15744732 28367108, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v30_2 : {m : ℕ // m = lane 97708927 126076035 2 3 2 9885 11910 3970 97718167 15756930 15747690 11973800} :=
  ⟨eval% strip (X 3 9885 11910 16 97718167 * Y 2 0 3970 16 15756930) 15747690 28367108, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v30_3 : {m : ℕ // m = lane 97708927 126076035 3 0 3 9885 11910 3970 97713225 15754945 15750648 11973201} :=
  ⟨eval% strip (X 0 9885 11910 16 97713225 * Y 3 0 3970 16 15754945) 15750648 28367108, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v30_4 : {m : ℕ // m = lane 97708927 126076035 4 3 0 9885 11910 3970 97718167 15752961 15743721 11973006} :=
  ⟨eval% strip (X 3 9885 11910 16 97718167 * Y 0 0 3970 16 15752961) 15743721 28367108, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v30_5 : {m : ℕ // m = lane 97708927 126076035 5 2 3 9885 11909 3970 97723110 15754945 15740763 11968842} :=
  ⟨eval% strip (X 2 9885 11909 16 97723110 * Y 3 0 3970 16 15754945) 15740763 28367108, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v30_6 : {m : ℕ // m = lane 97708927 126076035 6 1 2 9885 11909 3970 97728053 15756930 15737805 11967060} :=
  ⟨eval% strip (X 1 9885 11909 16 97728053 * Y 2 0 3970 16 15756930) 15737805 28367108, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v30_7 : {m : ℕ // m = lane 97708927 126076035 7 0 1 9885 11910 3970 97713225 15758915 15754618 11973995} :=
  ⟨eval% strip (X 0 9885 11910 16 97713225 * Y 1 0 3970 16 15758915) 15754618 28367108, by decide +kernel⟩
noncomputable def mat30 : ℕ → ℕ
  | 0 => v30_0.val
  | 1 => v30_1.val
  | 2 => v30_2.val
  | 3 => v30_3.val
  | 4 => v30_4.val
  | 5 => v30_5.val
  | 6 => v30_6.val
  | 7 => v30_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone30 : Span pos total 97708927 126076035 := by
  apply span_ok mat30 pos total 97708927 126076035 3480 1024
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v30_0.property (by decide) hi hp
    · exact lane_ok v30_1.property (by decide) hi hp
    · exact lane_ok v30_2.property (by decide) hi hp
    · exact lane_ok v30_3.property (by decide) hi hp
    · exact lane_ok v30_4.property (by decide) hi hp
    · exact lane_ok v30_5.property (by decide) hi hp
    · exact lane_ok v30_6.property (by decide) hi hp
    · exact lane_ok v30_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v29_0 : {m : ℕ // m = lane 75724418 97708927 0 1 0 8702 10485 3495 75729155 12208036 12203299 9279676} :=
  ⟨eval% strip (X 1 8702 10485 16 75729155 * Y 0 0 3495 16 12208036) 12203299 21984509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v29_1 : {m : ℕ // m = lane 75724418 97708927 1 2 1 8702 10484 3495 75733506 12209783 12200695 9276010} :=
  ⟨eval% strip (X 2 8702 10484 16 75733506 * Y 1 0 3495 16 12209783) 12200695 21984509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v29_2 : {m : ℕ // m = lane 75724418 97708927 2 3 2 8702 10484 3495 75737857 12211530 12198091 9274441} :=
  ⟨eval% strip (X 3 8702 10484 16 75737857 * Y 2 0 3495 16 12211530) 12198091 21984509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v29_3 : {m : ℕ // m = lane 75724418 97708927 3 0 3 8702 10485 3495 75724804 12213277 12212892 9280546} :=
  ⟨eval% strip (X 0 8702 10485 16 75724804 * Y 3 0 3495 16 12213277) 12212892 21984509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v29_4 : {m : ℕ // m = lane 75724418 97708927 4 3 0 8702 10484 3495 75737857 12208036 12194597 9273742} :=
  ⟨eval% strip (X 3 8702 10484 16 75737857 * Y 0 0 3495 16 12208036) 12194597 21984509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v29_5 : {m : ℕ // m = lane 75724418 97708927 5 2 3 8702 10484 3495 75733506 12213277 12204190 9276709} :=
  ⟨eval% strip (X 2 8702 10484 16 75733506 * Y 3 0 3495 16 12213277) 12204190 21984509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v29_6 : {m : ℕ // m = lane 75724418 97708927 6 1 2 8702 10485 3495 75729155 12211530 12206794 9280375} :=
  ⟨eval% strip (X 1 8702 10485 16 75729155 * Y 2 0 3495 16 12211530) 12206794 21984509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v29_7 : {m : ℕ // m = lane 75724418 97708927 7 0 1 8702 10485 3495 75724804 12209783 12209398 9279848} :=
  ⟨eval% strip (X 0 8702 10485 16 75724804 * Y 1 0 3495 16 12209783) 12209398 21984509, by decide +kernel⟩
noncomputable def mat29 : ℕ → ℕ
  | 0 => v29_0.val
  | 1 => v29_1.val
  | 2 => v29_2.val
  | 3 => v29_3.val
  | 4 => v29_4.val
  | 5 => v29_5.val
  | 6 => v29_6.val
  | 7 => v29_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone29 : Span pos total 75724418 97708927 := by
  apply span_ok mat29 pos total 75724418 97708927 2741 739
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v29_0.property (by decide) hi hp
    · exact lane_ok v29_1.property (by decide) hi hp
    · exact lane_ok v29_2.property (by decide) hi hp
    · exact lane_ok v29_3.property (by decide) hi hp
    · exact lane_ok v29_4.property (by decide) hi hp
    · exact lane_ok v29_5.property (by decide) hi hp
    · exact lane_ok v29_6.property (by decide) hi hp
    · exact lane_ok v29_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v28_0 : {m : ℕ // m = lane 58686423 75724418 0 1 0 7661 9230 3077 58702413 9461776 9445786 7189530} :=
  ⟨eval% strip (X 1 7661 9230 16 58702413 * Y 0 0 3077 16 9461776) 9445786 17037995, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v28_1 : {m : ℕ // m = lane 58686423 75724418 1 2 1 7661 9230 3077 58698582 9463314 9451155 7189681} :=
  ⟨eval% strip (X 2 7661 9230 16 58698582 * Y 1 0 3077 16 9463314) 9451155 17037995, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v28_2 : {m : ℕ // m = lane 58686423 75724418 2 3 2 7660 9230 3077 58687090 9464852 9464185 7191364} :=
  ⟨eval% strip (X 3 7660 9230 16 58687090 * Y 2 0 3077 16 9464852) 9464185 17037995, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v28_3 : {m : ℕ // m = lane 58686423 75724418 3 0 3 7661 9230 3076 58690921 9457162 9452665 7188137} :=
  ⟨eval% strip (X 0 7661 9230 16 58690921 * Y 3 0 3076 16 9457162) 9452665 17037995, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v28_4 : {m : ℕ // m = lane 58686423 75724418 4 3 0 7660 9230 3077 58687090 9461776 9461109 7190749} :=
  ⟨eval% strip (X 3 7660 9230 16 58687090 * Y 0 0 3077 16 9461776) 9461109 17037995, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v28_5 : {m : ℕ // m = lane 58686423 75724418 5 2 3 7661 9230 3076 58698582 9457162 9445004 7188451} :=
  ⟨eval% strip (X 2 7661 9230 16 58698582 * Y 3 0 3076 16 9457162) 9445004 17037995, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v28_6 : {m : ℕ // m = lane 58686423 75724418 6 1 2 7661 9230 3077 58702413 9464852 9448863 7190145} :=
  ⟨eval% strip (X 1 7661 9230 16 58702413 * Y 2 0 3077 16 9464852) 9448863 17037995, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v28_7 : {m : ℕ // m = lane 58686423 75724418 7 0 1 7661 9230 3077 58690921 9463314 9458817 7189367} :=
  ⟨eval% strip (X 0 7661 9230 16 58690921 * Y 1 0 3077 16 9463314) 9458817 17037995, by decide +kernel⟩
noncomputable def mat28 : ℕ → ℕ
  | 0 => v28_0.val
  | 1 => v28_1.val
  | 2 => v28_2.val
  | 3 => v28_3.val
  | 4 => v28_4.val
  | 5 => v28_5.val
  | 6 => v28_6.val
  | 7 => v28_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone28 : Span pos total 58686423 75724418 := by
  apply span_ok mat28 pos total 58686423 75724418 2185 556
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v28_0.property (by decide) hi hp
    · exact lane_ok v28_1.property (by decide) hi hp
    · exact lane_ok v28_2.property (by decide) hi hp
    · exact lane_ok v28_3.property (by decide) hi hp
    · exact lane_ok v28_4.property (by decide) hi hp
    · exact lane_ok v28_5.property (by decide) hi hp
    · exact lane_ok v28_6.property (by decide) hi hp
    · exact lane_ok v28_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v27_0 : {m : ℕ // m = lane 45481977 58686423 0 1 0 6744 8125 2709 45484908 7333264 7330333 5570359} :=
  ⟨eval% strip (X 1 6744 8125 16 45484908 * Y 0 0 2709 16 7333264) 7330333 13204446, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v27_1 : {m : ℕ // m = lane 45481977 58686423 1 2 1 6744 8125 2709 45488280 7334618 7328315 5570768} :=
  ⟨eval% strip (X 2 6744 8125 16 45488280 * Y 1 0 2709 16 7334618) 7328315 13204446, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v27_2 : {m : ℕ // m = lane 45481977 58686423 2 3 2 6744 8126 2708 45491652 7330556 7320881 5571719} :=
  ⟨eval% strip (X 3 6744 8126 16 45491652 * Y 2 0 2708 16 7330556) 7320881 13204446, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v27_3 : {m : ℕ // m = lane 45481977 58686423 3 0 3 6745 8126 2708 45495025 7329202 7316155 5569961} :=
  ⟨eval% strip (X 0 6745 8126 16 45495025 * Y 3 0 2708 16 7329202) 7316155 13204446, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v27_4 : {m : ℕ // m = lane 45481977 58686423 4 3 0 6744 8126 2709 45491652 7333264 7323589 5572260} :=
  ⟨eval% strip (X 3 6744 8126 16 45491652 * Y 0 0 2709 16 7333264) 7323589 13204446, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v27_5 : {m : ℕ // m = lane 45481977 58686423 5 2 3 6744 8125 2708 45488280 7329202 7322900 5569685} :=
  ⟨eval% strip (X 2 6744 8125 16 45488280 * Y 3 0 2708 16 7329202) 7322900 13204446, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v27_6 : {m : ℕ // m = lane 45481977 58686423 6 1 2 6744 8125 2708 45484908 7330556 7327626 5569818} :=
  ⟨eval% strip (X 1 6744 8125 16 45484908 * Y 2 0 2708 16 7330556) 7327626 13204446, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v27_7 : {m : ℕ // m = lane 45481977 58686423 7 0 1 6745 8126 2709 45495025 7334618 7321571 5571044} :=
  ⟨eval% strip (X 0 6745 8126 16 45495025 * Y 1 0 2709 16 7334618) 7321571 13204446, by decide +kernel⟩
noncomputable def mat27 : ℕ → ℕ
  | 0 => v27_0.val
  | 1 => v27_1.val
  | 2 => v27_2.val
  | 3 => v27_3.val
  | 4 => v27_4.val
  | 5 => v27_5.val
  | 6 => v27_6.val
  | 7 => v27_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone27 : Span pos total 45481977 58686423 := by
  apply span_ok mat27 pos total 45481977 58686423 1710 475
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v27_0.property (by decide) hi hp
    · exact lane_ok v27_1.property (by decide) hi hp
    · exact lane_ok v27_2.property (by decide) hi hp
    · exact lane_ok v27_3.property (by decide) hi hp
    · exact lane_ok v27_4.property (by decide) hi hp
    · exact lane_ok v27_5.property (by decide) hi hp
    · exact lane_ok v27_6.property (by decide) hi hp
    · exact lane_ok v27_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v26_0 : {m : ℕ // m = lane 35248532 45481977 0 1 0 5937 7153 2385 35256875 5683456 5675113 4316253} :=
  ⟨eval% strip (X 1 5937 7153 16 35256875 * Y 0 0 2385 16 5683456) 5675113 10233445, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v26_1 : {m : ℕ // m = lane 35248532 45481977 1 2 1 5937 7153 2385 35253906 5684648 5679274 4317800} :=
  ⟨eval% strip (X 2 5937 7153 16 35253906 * Y 1 0 2385 16 5684648) 5679274 10233445, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v26_2 : {m : ℕ // m = lane 35248532 45481977 2 3 2 5937 7153 2384 35250937 5681072 5678667 4318394} :=
  ⟨eval% strip (X 3 5937 7153 16 35250937 * Y 2 0 2384 16 5681072) 5678667 10233445, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v26_3 : {m : ℕ // m = lane 35248532 45481977 3 0 3 5938 7154 2384 35259844 5679880 5668569 4317090} :=
  ⟨eval% strip (X 0 5938 7154 16 35259844 * Y 3 0 2384 16 5679880) 5668569 10233445, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v26_4 : {m : ℕ // m = lane 35248532 45481977 4 3 0 5937 7153 2385 35250937 5683456 5681051 4318871} :=
  ⟨eval% strip (X 3 5937 7153 16 35250937 * Y 0 0 2385 16 5683456) 5681051 10233445, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v26_5 : {m : ℕ // m = lane 35248532 45481977 5 2 3 5937 7153 2384 35253906 5679880 5674507 4316847} :=
  ⟨eval% strip (X 2 5937 7153 16 35253906 * Y 3 0 2384 16 5679880) 5674507 10233445, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v26_6 : {m : ℕ // m = lane 35248532 45481977 6 1 2 5937 7153 2384 35256875 5681072 5672730 4315776} :=
  ⟨eval% strip (X 1 5937 7153 16 35256875 * Y 2 0 2384 16 5681072) 5672730 10233445, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v26_7 : {m : ℕ // m = lane 35248532 45481977 7 0 1 5938 7154 2385 35259844 5684648 5673337 4318043} :=
  ⟨eval% strip (X 0 5938 7154 16 35259844 * Y 1 0 2385 16 5684648) 5673337 10233445, by decide +kernel⟩
noncomputable def mat26 : ℕ → ℕ
  | 0 => v26_0.val
  | 1 => v26_1.val
  | 2 => v26_2.val
  | 3 => v26_3.val
  | 4 => v26_4.val
  | 5 => v26_5.val
  | 6 => v26_6.val
  | 7 => v26_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone26 : Span pos total 35248532 45481977 := by
  apply span_ok mat26 pos total 35248532 45481977 1379 331
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v26_0.property (by decide) hi hp
    · exact lane_ok v26_1.property (by decide) hi hp
    · exact lane_ok v26_2.property (by decide) hi hp
    · exact lane_ok v26_3.property (by decide) hi hp
    · exact lane_ok v26_4.property (by decide) hi hp
    · exact lane_ok v26_5.property (by decide) hi hp
    · exact lane_ok v26_6.property (by decide) hi hp
    · exact lane_ok v26_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v25_0 : {m : ℕ // m = lane 27317612 35248532 0 1 0 5227 6297 2100 27329370 4405801 4394043 3343840} :=
  ⟨eval% strip (X 1 5227 6297 16 27329370 * Y 0 0 2100 16 4405801) 4394043 7930920, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v25_1 : {m : ℕ // m = lane 27317612 35248532 1 2 1 5227 6297 2099 27326756 4402653 4393509 3344362} :=
  ⟨eval% strip (X 2 5227 6297 16 27326756 * Y 1 0 2099 16 4402653) 4393509 7930920, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v25_2 : {m : ℕ // m = lane 27317612 35248532 2 3 2 5226 6297 2099 27318915 4403702 4402399 3346770} :=
  ⟨eval% strip (X 3 5226 6297 16 27318915 * Y 2 0 2099 16 4403702) 4402399 7930920, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v25_3 : {m : ℕ // m = lane 27317612 35248532 3 0 3 5227 6298 2099 27321529 4404751 4400835 3347087} :=
  ⟨eval% strip (X 0 5227 6298 16 27321529 * Y 3 0 2099 16 4404751) 4400835 7930920, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v25_4 : {m : ℕ // m = lane 27317612 35248532 4 3 0 5226 6297 2100 27318915 4405801 4404498 3347190} :=
  ⟨eval% strip (X 3 5226 6297 16 27318915 * Y 0 0 2100 16 4405801) 4404498 7930920, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v25_5 : {m : ℕ // m = lane 27317612 35248532 5 2 3 5227 6297 2099 27326756 4404751 4395608 3344782} :=
  ⟨eval% strip (X 2 5227 6297 16 27326756 * Y 3 0 2099 16 4404751) 4395608 7930920, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v25_6 : {m : ℕ // m = lane 27317612 35248532 6 1 2 5227 6297 2099 27329370 4403702 4391945 3343420} :=
  ⟨eval% strip (X 1 5227 6297 16 27329370 * Y 2 0 2099 16 4403702) 4391945 7930920, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v25_7 : {m : ℕ // m = lane 27317612 35248532 7 0 1 5227 6298 2099 27321529 4402653 4398737 3346667} :=
  ⟨eval% strip (X 0 5227 6298 16 27321529 * Y 1 0 2099 16 4402653) 4398737 7930920, by decide +kernel⟩
noncomputable def mat25 : ℕ → ℕ
  | 0 => v25_0.val
  | 1 => v25_1.val
  | 2 => v25_2.val
  | 3 => v25_3.val
  | 4 => v25_4.val
  | 5 => v25_5.val
  | 6 => v25_6.val
  | 7 => v25_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone25 : Span pos total 27317612 35248532 := by
  apply span_ok mat25 pos total 27317612 35248532 1077 302
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v25_0.property (by decide) hi hp
    · exact lane_ok v25_1.property (by decide) hi hp
    · exact lane_ok v25_2.property (by decide) hi hp
    · exact lane_ok v25_3.property (by decide) hi hp
    · exact lane_ok v25_4.property (by decide) hi hp
    · exact lane_ok v25_5.property (by decide) hi hp
    · exact lane_ok v25_6.property (by decide) hi hp
    · exact lane_ok v25_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v24_0 : {m : ℕ // m = lane 21171149 27317612 0 1 0 4601 5543 1848 21176103 3411409 3406455 2590369} :=
  ⟨eval% strip (X 1 4601 5543 16 21176103 * Y 0 0 1848 16 3411409) 3406455 6146463, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v24_1 : {m : ℕ // m = lane 21171149 27317612 1 2 1 4601 5544 1848 21173802 3414180 3411527 2594155} :=
  ⟨eval% strip (X 2 4601 5544 16 21173802 * Y 1 0 1848 16 3414180) 3411527 6146463, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v24_2 : {m : ℕ // m = lane 21171149 27317612 2 3 2 4601 5544 1848 21171501 3413256 3412904 2593876} :=
  ⟨eval% strip (X 3 4601 5544 16 21171501 * Y 2 0 1848 16 3413256) 3412904 6146463, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v24_3 : {m : ℕ // m = lane 21171149 27317612 3 0 3 4602 5544 1848 21178404 3412332 3405078 2591756} :=
  ⟨eval% strip (X 0 4602 5544 16 21178404 * Y 3 0 1848 16 3412332) 3405078 6146463, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v24_4 : {m : ℕ // m = lane 21171149 27317612 4 3 0 4601 5544 1848 21171501 3411409 3411057 2593506} :=
  ⟨eval% strip (X 3 4601 5544 16 21171501 * Y 0 0 1848 16 3411409) 3411057 6146463, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v24_5 : {m : ℕ // m = lane 21171149 27317612 5 2 3 4601 5544 1848 21173802 3412332 3409680 2593785} :=
  ⟨eval% strip (X 2 4601 5544 16 21173802 * Y 3 0 1848 16 3412332) 3409680 6146463, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v24_6 : {m : ℕ // m = lane 21171149 27317612 6 1 2 4601 5543 1848 21176103 3413256 3408303 2590738} :=
  ⟨eval% strip (X 1 4601 5543 16 21176103 * Y 2 0 1848 16 3413256) 3408303 6146463, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v24_7 : {m : ℕ // m = lane 21171149 27317612 7 0 1 4602 5544 1848 21178404 3414180 3406926 2592126} :=
  ⟨eval% strip (X 0 4602 5544 16 21178404 * Y 1 0 1848 16 3414180) 3406926 6146463, by decide +kernel⟩
noncomputable def mat24 : ℕ → ℕ
  | 0 => v24_0.val
  | 1 => v24_1.val
  | 2 => v24_2.val
  | 3 => v24_3.val
  | 4 => v24_4.val
  | 5 => v24_5.val
  | 6 => v24_6.val
  | 7 => v24_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone24 : Span pos total 21171149 27317612 := by
  apply span_ok mat24 pos total 21171149 27317612 849 228
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v24_0.property (by decide) hi hp
    · exact lane_ok v24_1.property (by decide) hi hp
    · exact lane_ok v24_2.property (by decide) hi hp
    · exact lane_ok v24_3.property (by decide) hi hp
    · exact lane_ok v24_4.property (by decide) hi hp
    · exact lane_ok v24_5.property (by decide) hi hp
    · exact lane_ok v24_6.property (by decide) hi hp
    · exact lane_ok v24_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v23_0 : {m : ℕ // m = lane 16407640 21171149 0 1 0 4051 4881 1627 16416678 2643876 2634838 2008808} :=
  ⟨eval% strip (X 1 4051 4881 16 16416678 * Y 0 0 1627 16 2643876) 2634838 4763509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v23_1 : {m : ℕ // m = lane 16407640 21171149 1 2 1 4051 4880 1627 16414652 2644689 2637677 2007912} :=
  ⟨eval% strip (X 2 4051 4880 16 16414652 * Y 1 0 1627 16 2644689) 2637677 4763509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v23_2 : {m : ℕ // m = lane 16407640 21171149 2 3 2 4050 4880 1627 16408575 2645502 2644567 2008802} :=
  ⟨eval% strip (X 3 4050 4880 16 16408575 * Y 2 0 1627 16 2645502) 2644567 4763509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v23_3 : {m : ℕ // m = lane 16407640 21171149 3 0 3 4051 4881 1627 16410601 2646315 2643355 2010023} :=
  ⟨eval% strip (X 0 4051 4881 16 16410601 * Y 3 0 1627 16 2646315) 2643355 4763509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v23_4 : {m : ℕ // m = lane 16407640 21171149 4 3 0 4050 4880 1627 16408575 2643876 2642941 2008477} :=
  ⟨eval% strip (X 3 4050 4880 16 16408575 * Y 0 0 1627 16 2643876) 2642941 4763509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v23_5 : {m : ℕ // m = lane 16407640 21171149 5 2 3 4051 4880 1627 16414652 2646315 2639304 2008237} :=
  ⟨eval% strip (X 2 4051 4880 16 16414652 * Y 3 0 1627 16 2646315) 2639304 4763509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v23_6 : {m : ℕ // m = lane 16407640 21171149 6 1 2 4051 4881 1627 16416678 2645502 2636465 2009133} :=
  ⟨eval% strip (X 1 4051 4881 16 16416678 * Y 2 0 1627 16 2645502) 2636465 4763509, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v23_7 : {m : ℕ // m = lane 16407640 21171149 7 0 1 4051 4881 1627 16410601 2644689 2641729 2009698} :=
  ⟨eval% strip (X 0 4051 4881 16 16410601 * Y 1 0 1627 16 2644689) 2641729 4763509, by decide +kernel⟩
noncomputable def mat23 : ℕ → ℕ
  | 0 => v23_0.val
  | 1 => v23_1.val
  | 2 => v23_2.val
  | 3 => v23_3.val
  | 4 => v23_4.val
  | 5 => v23_5.val
  | 6 => v23_6.val
  | 7 => v23_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone23 : Span pos total 16407640 21171149 := by
  apply span_ok mat23 pos total 16407640 21171149 688 161
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v23_0.property (by decide) hi hp
    · exact lane_ok v23_1.property (by decide) hi hp
    · exact lane_ok v23_2.property (by decide) hi hp
    · exact lane_ok v23_3.property (by decide) hi hp
    · exact lane_ok v23_4.property (by decide) hi hp
    · exact lane_ok v23_5.property (by decide) hi hp
    · exact lane_ok v23_6.property (by decide) hi hp
    · exact lane_ok v23_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v22_0 : {m : ℕ // m = lane 12715921 16407640 0 1 0 3566 4297 1433 12718139 2050624 2048406 1558050} :=
  ⟨eval% strip (X 1 3566 4297 16 12718139 * Y 0 0 1433 16 2050624) 2048406 3691719, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v22_1 : {m : ℕ // m = lane 12715921 16407640 1 2 1 3566 4296 1432 12719922 2049908 2045907 1556262} :=
  ⟨eval% strip (X 2 3566 4296 16 12719922 * Y 1 0 1432 16 2049908) 2045907 3691719, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v22_2 : {m : ℕ // m = lane 12715921 16407640 2 3 2 3566 4296 1432 12721705 2049192 2043408 1555332} :=
  ⟨eval% strip (X 3 3566 4296 16 12721705 * Y 2 0 1432 16 2049192) 2043408 3691719, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v22_3 : {m : ℕ // m = lane 12715921 16407640 3 0 3 3566 4297 1432 12716356 2048476 2048042 1557548} :=
  ⟨eval% strip (X 0 3566 4297 16 12716356 * Y 3 0 1432 16 2048476) 2048042 3691719, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v22_4 : {m : ℕ // m = lane 12715921 16407640 4 3 0 3566 4296 1433 12721705 2050624 2044840 1555619} :=
  ⟨eval% strip (X 3 3566 4296 16 12721705 * Y 0 0 1433 16 2050624) 2044840 3691719, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v22_5 : {m : ℕ // m = lane 12715921 16407640 5 2 3 3566 4296 1432 12719922 2048476 2044476 1555975} :=
  ⟨eval% strip (X 2 3566 4296 16 12719922 * Y 3 0 1432 16 2048476) 2044476 3691719, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v22_6 : {m : ℕ // m = lane 12715921 16407640 6 1 2 3566 4297 1432 12718139 2049192 2046975 1557764} :=
  ⟨eval% strip (X 1 3566 4297 16 12718139 * Y 2 0 1432 16 2049192) 2046975 3691719, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v22_7 : {m : ℕ // m = lane 12715921 16407640 7 0 1 3566 4297 1432 12716356 2049908 2049474 1557834} :=
  ⟨eval% strip (X 0 3566 4297 16 12716356 * Y 1 0 1432 16 2049908) 2049474 3691719, by decide +kernel⟩
noncomputable def mat22 : ℕ → ℕ
  | 0 => v22_0.val
  | 1 => v22_1.val
  | 2 => v22_2.val
  | 3 => v22_3.val
  | 4 => v22_4.val
  | 5 => v22_5.val
  | 6 => v22_6.val
  | 7 => v22_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone22 : Span pos total 12715921 16407640 := by
  apply span_ok mat22 pos total 12715921 16407640 527 161
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v22_0.property (by decide) hi hp
    · exact lane_ok v22_1.property (by decide) hi hp
    · exact lane_ok v22_2.property (by decide) hi hp
    · exact lane_ok v22_3.property (by decide) hi hp
    · exact lane_ok v22_4.property (by decide) hi hp
    · exact lane_ok v22_5.property (by decide) hi hp
    · exact lane_ok v22_6.property (by decide) hi hp
    · exact lane_ok v22_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v21_0 : {m : ℕ // m = lane 9854838 12715921 0 1 0 3139 3782 1261 9858030 1587600 1584408 1206241} :=
  ⟨eval% strip (X 1 3139 3782 16 9858030 * Y 0 0 1261 16 1587600) 1584408 2861083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v21_1 : {m : ℕ // m = lane 9854838 12715921 1 2 1 3139 3782 1261 9856460 1588230 1586608 1206303} :=
  ⟨eval% strip (X 2 3139 3782 16 9856460 * Y 1 0 1261 16 1588230) 1586608 2861083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v21_2 : {m : ℕ // m = lane 9854838 12715921 2 3 2 3139 3782 1261 9854890 1588860 1588808 1206365} :=
  ⟨eval% strip (X 3 3139 3782 16 9854890 * Y 2 0 1261 16 1588860) 1588808 2861083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v21_3 : {m : ℕ // m = lane 9854838 12715921 3 0 3 3140 3783 1260 9859600 1585710 1580949 1205927} :=
  ⟨eval% strip (X 0 3140 3783 16 9859600 * Y 3 0 1260 16 1585710) 1580949 2861083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v21_4 : {m : ℕ // m = lane 9854838 12715921 4 3 0 3139 3782 1261 9854890 1587600 1587548 1206113} :=
  ⟨eval% strip (X 3 3139 3782 16 9854890 * Y 0 0 1261 16 1587600) 1587548 2861083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v21_5 : {m : ℕ // m = lane 9854838 12715921 5 2 3 3139 3782 1260 9856460 1585710 1584089 1205799} :=
  ⟨eval% strip (X 2 3139 3782 16 9856460 * Y 3 0 1260 16 1585710) 1584089 2861083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v21_6 : {m : ℕ // m = lane 9854838 12715921 6 1 2 3139 3782 1261 9858030 1588860 1585669 1206493} :=
  ⟨eval% strip (X 1 3139 3782 16 9858030 * Y 2 0 1261 16 1588860) 1585669 2861083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v21_7 : {m : ℕ // m = lane 9854838 12715921 7 0 1 3140 3783 1261 9859600 1588230 1583469 1206431} :=
  ⟨eval% strip (X 0 3140 3783 16 9859600 * Y 1 0 1261 16 1588230) 1583469 2861083, by decide +kernel⟩
noncomputable def mat21 : ℕ → ℕ
  | 0 => v21_0.val
  | 1 => v21_1.val
  | 2 => v21_2.val
  | 3 => v21_3.val
  | 4 => v21_4.val
  | 5 => v21_5.val
  | 6 => v21_6.val
  | 7 => v21_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone21 : Span pos total 9854838 12715921 := by
  apply span_ok mat21 pos total 9854838 12715921 417 110
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v21_0.property (by decide) hi hp
    · exact lane_ok v21_1.property (by decide) hi hp
    · exact lane_ok v21_2.property (by decide) hi hp
    · exact lane_ok v21_3.property (by decide) hi hp
    · exact lane_ok v21_4.property (by decide) hi hp
    · exact lane_ok v21_5.property (by decide) hi hp
    · exact lane_ok v21_6.property (by decide) hi hp
    · exact lane_ok v21_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v20_0 : {m : ℕ // m = lane 7637499 9854838 0 1 0 2763 3329 1110 7638314 1229881 1229066 933764} :=
  ⟨eval% strip (X 1 2763 3329 16 7638314 * Y 0 0 1110 16 1229881) 1229066 2217339, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v20_1 : {m : ℕ // m = lane 7637499 9854838 1 2 1 2764 3330 1110 7642460 1231545 1226584 934932} :=
  ⟨eval% strip (X 2 2764 3330 16 7642460 * Y 1 0 1110 16 1231545) 1226584 2217339, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v20_2 : {m : ℕ // m = lane 7637499 9854838 2 3 2 2764 3330 1110 7643842 1230990 1224647 934211} :=
  ⟨eval% strip (X 3 2764 3330 16 7643842 * Y 2 0 1110 16 1230990) 1224647 2217339, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v20_3 : {m : ℕ // m = lane 7637499 9854838 3 0 3 2764 3330 1110 7639696 1230435 1228239 934597} :=
  ⟨eval% strip (X 0 2764 3330 16 7639696 * Y 3 0 1110 16 1230435) 1228239 2217339, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v20_4 : {m : ℕ // m = lane 7637499 9854838 4 3 0 2764 3330 1110 7643842 1229881 1223538 933989} :=
  ⟨eval% strip (X 3 2764 3330 16 7643842 * Y 0 0 1110 16 1229881) 1223538 2217339, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v20_5 : {m : ℕ // m = lane 7637499 9854838 5 2 3 2764 3330 1110 7642460 1230435 1225475 934710} :=
  ⟨eval% strip (X 2 2764 3330 16 7642460 * Y 3 0 1110 16 1230435) 1225475 2217339, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v20_6 : {m : ℕ // m = lane 7637499 9854838 6 1 2 2763 3329 1110 7638314 1230990 1230176 933985} :=
  ⟨eval% strip (X 1 2763 3329 16 7638314 * Y 2 0 1110 16 1230990) 1230176 2217339, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v20_7 : {m : ℕ // m = lane 7637499 9854838 7 0 1 2764 3330 1110 7639696 1231545 1229349 934819} :=
  ⟨eval% strip (X 0 2764 3330 16 7639696 * Y 1 0 1110 16 1231545) 1229349 2217339, by decide +kernel⟩
noncomputable def mat20 : ℕ → ℕ
  | 0 => v20_0.val
  | 1 => v20_1.val
  | 2 => v20_2.val
  | 3 => v20_3.val
  | 4 => v20_4.val
  | 5 => v20_5.val
  | 6 => v20_6.val
  | 7 => v20_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone20 : Span pos total 7637499 9854838 := by
  apply span_ok mat20 pos total 7637499 9854838 339 78
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v20_0.property (by decide) hi hp
    · exact lane_ok v20_1.property (by decide) hi hp
    · exact lane_ok v20_2.property (by decide) hi hp
    · exact lane_ok v20_3.property (by decide) hi hp
    · exact lane_ok v20_4.property (by decide) hi hp
    · exact lane_ok v20_5.property (by decide) hi hp
    · exact lane_ok v20_6.property (by decide) hi hp
    · exact lane_ok v20_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v19_0 : {m : ℕ // m = lane 5919061 7637499 0 1 0 2433 2931 978 5923139 954529 950451 723552} :=
  ⟨eval% strip (X 1 2433 2931 16 5923139 * Y 0 0 978 16 954529) 950451 1718438, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v19_1 : {m : ℕ // m = lane 5919061 7637499 1 2 1 2433 2931 977 5921922 953064 950203 723795} :=
  ⟨eval% strip (X 2 2433 2931 16 5921922 * Y 1 0 977 16 953064) 950203 1718438, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v19_2 : {m : ℕ // m = lane 5919061 7637499 2 3 2 2433 2931 977 5920705 953552 951908 724429} :=
  ⟨eval% strip (X 3 2433 2931 16 5920705 * Y 2 0 977 16 953552) 951908 1718438, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v19_3 : {m : ℕ // m = lane 5919061 7637499 3 0 3 2433 2932 977 5919489 954040 953613 725063} :=
  ⟨eval% strip (X 0 2433 2932 16 5919489 * Y 3 0 977 16 954040) 953613 1718438, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v19_4 : {m : ℕ // m = lane 5919061 7637499 4 3 0 2433 2931 978 5920705 954529 952885 724624} :=
  ⟨eval% strip (X 3 2433 2931 16 5920705 * Y 0 0 978 16 954529) 952885 1718438, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v19_5 : {m : ℕ // m = lane 5919061 7637499 5 2 3 2433 2931 977 5921922 954040 951180 723990} :=
  ⟨eval% strip (X 2 2433 2931 16 5921922 * Y 3 0 977 16 954040) 951180 1718438, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v19_6 : {m : ℕ // m = lane 5919061 7637499 6 1 2 2433 2931 977 5923139 953552 949475 723356} :=
  ⟨eval% strip (X 1 2433 2931 16 5923139 * Y 2 0 977 16 953552) 949475 1718438, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v19_7 : {m : ℕ // m = lane 5919061 7637499 7 0 1 2433 2932 977 5919489 953064 952637 724868} :=
  ⟨eval% strip (X 0 2433 2932 16 5919489 * Y 1 0 977 16 953064) 952637 1718438, by decide +kernel⟩
noncomputable def mat19 : ℕ → ℕ
  | 0 => v19_0.val
  | 1 => v19_1.val
  | 2 => v19_2.val
  | 3 => v19_3.val
  | 4 => v19_4.val
  | 5 => v19_5.val
  | 6 => v19_6.val
  | 7 => v19_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone19 : Span pos total 5919061 7637499 := by
  apply span_ok mat19 pos total 5919061 7637499 264 75
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v19_0.property (by decide) hi hp
    · exact lane_ok v19_1.property (by decide) hi hp
    · exact lane_ok v19_2.property (by decide) hi hp
    · exact lane_ok v19_3.property (by decide) hi hp
    · exact lane_ok v19_4.property (by decide) hi hp
    · exact lane_ok v19_5.property (by decide) hi hp
    · exact lane_ok v19_6.property (by decide) hi hp
    · exact lane_ok v19_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v18_0 : {m : ℕ // m = lane 4587272 5919061 0 1 0 2142 2581 861 4589235 739600 737637 561612} :=
  ⟨eval% strip (X 1 2142 2581 16 4589235 * Y 0 0 861 16 739600) 737637 1331789, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v18_1 : {m : ℕ // m = lane 4587272 5919061 1 2 1 2142 2580 860 4590306 739170 736136 560537} :=
  ⟨eval% strip (X 2 2142 2580 16 4590306 * Y 1 0 860 16 739170) 736136 1331789, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v18_2 : {m : ℕ // m = lane 4587272 5919061 2 3 2 2142 2580 860 4591377 738740 734635 559979} :=
  ⟨eval% strip (X 3 2142 2580 16 4591377 * Y 2 0 860 16 738740) 734635 1331789, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v18_3 : {m : ℕ // m = lane 4587272 5919061 3 0 3 2142 2581 860 4588164 738310 737419 561310} :=
  ⟨eval% strip (X 0 2142 2581 16 4588164 * Y 3 0 860 16 738310) 737419 1331789, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v18_4 : {m : ℕ // m = lane 4587272 5919061 4 3 0 2142 2580 861 4591377 739600 735495 560151} :=
  ⟨eval% strip (X 3 2142 2580 16 4591377 * Y 0 0 861 16 739600) 735495 1331789, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v18_5 : {m : ℕ // m = lane 4587272 5919061 5 2 3 2142 2580 860 4590306 738310 735277 560365} :=
  ⟨eval% strip (X 2 2142 2580 16 4590306 * Y 3 0 860 16 738310) 735277 1331789, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v18_6 : {m : ℕ // m = lane 4587272 5919061 6 1 2 2142 2581 860 4589235 738740 736778 561440} :=
  ⟨eval% strip (X 1 2142 2581 16 4589235 * Y 2 0 860 16 738740) 736778 1331789, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v18_7 : {m : ℕ // m = lane 4587272 5919061 7 0 1 2142 2581 860 4588164 739170 738279 561482} :=
  ⟨eval% strip (X 0 2142 2581 16 4588164 * Y 1 0 860 16 739170) 738279 1331789, by decide +kernel⟩
noncomputable def mat18 : ℕ → ℕ
  | 0 => v18_0.val
  | 1 => v18_1.val
  | 2 => v18_2.val
  | 3 => v18_3.val
  | 4 => v18_4.val
  | 5 => v18_5.val
  | 6 => v18_6.val
  | 7 => v18_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone18 : Span pos total 4587272 5919061 := by
  apply span_ok mat18 pos total 4587272 5919061 207 57
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v18_0.property (by decide) hi hp
    · exact lane_ok v18_1.property (by decide) hi hp
    · exact lane_ok v18_2.property (by decide) hi hp
    · exact lane_ok v18_3.property (by decide) hi hp
    · exact lane_ok v18_4.property (by decide) hi hp
    · exact lane_ok v18_5.property (by decide) hi hp
    · exact lane_ok v18_6.property (by decide) hi hp
    · exact lane_ok v18_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v17_0 : {m : ℕ // m = lane 3555135 4587272 0 1 0 1885 2271 758 3556053 573049 572131 434207} :=
  ⟨eval% strip (X 1 1885 2271 16 3556053 * Y 0 0 758 16 573049) 572131 1032137, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v17_1 : {m : ℕ // m = lane 3555135 4587272 1 2 1 1886 2272 757 3558882 571914 568167 434549} :=
  ⟨eval% strip (X 2 1886 2272 16 3558882 * Y 1 0 757 16 571914) 568167 1032137, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v17_2 : {m : ℕ // m = lane 3555135 4587272 2 3 2 1886 2272 757 3559825 572292 567602 434209} :=
  ⟨eval% strip (X 3 1886 2272 16 3559825 * Y 2 0 757 16 572292) 567602 1032137, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v17_3 : {m : ℕ // m = lane 3555135 4587272 3 0 3 1886 2272 757 3556996 572670 570810 434624} :=
  ⟨eval% strip (X 0 1886 2272 16 3556996 * Y 3 0 757 16 572670) 570810 1032137, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v17_4 : {m : ℕ // m = lane 3555135 4587272 4 3 0 1886 2272 758 3559825 573049 568359 434361} :=
  ⟨eval% strip (X 3 1886 2272 16 3559825 * Y 0 0 758 16 573049) 568359 1032137, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v17_5 : {m : ℕ // m = lane 3555135 4587272 5 2 3 1886 2272 757 3558882 572670 568924 434701} :=
  ⟨eval% strip (X 2 1886 2272 16 3558882 * Y 3 0 757 16 572670) 568924 1032137, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v17_6 : {m : ℕ // m = lane 3555135 4587272 6 1 2 1885 2271 757 3556053 572292 571375 434055} :=
  ⟨eval% strip (X 1 1885 2271 16 3556053 * Y 2 0 757 16 572292) 571375 1032137, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v17_7 : {m : ℕ // m = lane 3555135 4587272 7 0 1 1886 2272 757 3556996 571914 570054 434472} :=
  ⟨eval% strip (X 0 1886 2272 16 3556996 * Y 1 0 757 16 571914) 570054 1032137, by decide +kernel⟩
noncomputable def mat17 : ℕ → ℕ
  | 0 => v17_0.val
  | 1 => v17_1.val
  | 2 => v17_2.val
  | 3 => v17_3.val
  | 4 => v17_4.val
  | 5 => v17_5.val
  | 6 => v17_6.val
  | 7 => v17_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone17 : Span pos total 3555135 4587272 := by
  apply span_ok mat17 pos total 3555135 4587272 171 36
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v17_0.property (by decide) hi hp
    · exact lane_ok v17_1.property (by decide) hi hp
    · exact lane_ok v17_2.property (by decide) hi hp
    · exact lane_ok v17_3.property (by decide) hi hp
    · exact lane_ok v17_4.property (by decide) hi hp
    · exact lane_ok v17_5.property (by decide) hi hp
    · exact lane_ok v17_6.property (by decide) hi hp
    · exact lane_ok v17_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v16_0 : {m : ℕ // m = lane 2755229 3555135 0 1 0 1660 2000 667 2756430 443556 442355 337226} :=
  ⟨eval% strip (X 1 1660 2000 16 2756430 * Y 0 0 667 16 443556) 442355 799906, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v16_1 : {m : ℕ // m = lane 2755229 3555135 1 2 1 1660 2000 667 2757260 443889 441858 336926} :=
  ⟨eval% strip (X 2 1660 2000 16 2757260 * Y 1 0 667 16 443889) 441858 799906, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v16_2 : {m : ℕ // m = lane 2755229 3555135 2 3 2 1660 2000 667 2758090 444222 441361 336627} :=
  ⟨eval% strip (X 3 1660 2000 16 2758090 * Y 2 0 667 16 444222) 441361 799906, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v16_3 : {m : ℕ // m = lane 2755229 3555135 3 0 3 1660 2000 666 2755600 442557 442187 336592} :=
  ⟨eval% strip (X 0 1660 2000 16 2755600 * Y 3 0 666 16 442557) 442187 799906, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v16_4 : {m : ℕ // m = lane 2755229 3555135 4 3 0 1660 2000 667 2758090 443556 440695 336494} :=
  ⟨eval% strip (X 3 1660 2000 16 2758090 * Y 0 0 667 16 443556) 440695 799906, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v16_5 : {m : ℕ // m = lane 2755229 3555135 5 2 3 1660 2000 666 2757260 442557 440527 336660} :=
  ⟨eval% strip (X 2 1660 2000 16 2757260 * Y 3 0 666 16 442557) 440527 799906, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v16_6 : {m : ℕ // m = lane 2755229 3555135 6 1 2 1660 2000 667 2756430 444222 443022 337359} :=
  ⟨eval% strip (X 1 1660 2000 16 2756430 * Y 2 0 667 16 444222) 443022 799906, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v16_7 : {m : ℕ // m = lane 2755229 3555135 7 0 1 1660 2000 667 2755600 443889 443519 336859} :=
  ⟨eval% strip (X 0 1660 2000 16 2755600 * Y 1 0 667 16 443889) 443519 799906, by decide +kernel⟩
noncomputable def mat16 : ℕ → ℕ
  | 0 => v16_0.val
  | 1 => v16_1.val
  | 2 => v16_2.val
  | 3 => v16_3.val
  | 4 => v16_4.val
  | 5 => v16_5.val
  | 6 => v16_6.val
  | 7 => v16_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone16 : Span pos total 2755229 3555135 := by
  apply span_ok mat16 pos total 2755229 3555135 136 35
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v16_0.property (by decide) hi hp
    · exact lane_ok v16_1.property (by decide) hi hp
    · exact lane_ok v16_2.property (by decide) hi hp
    · exact lane_ok v16_3.property (by decide) hi hp
    · exact lane_ok v16_4.property (by decide) hi hp
    · exact lane_ok v16_5.property (by decide) hi hp
    · exact lane_ok v16_6.property (by decide) hi hp
    · exact lane_ok v16_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v15_0 : {m : ℕ // m = lane 2135302 2755229 0 1 0 1461 1761 587 2136713 343396 341985 261033} :=
  ⟨eval% strip (X 1 1461 1761 16 2136713 * Y 0 0 587 16 343396) 341985 619927, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v15_1 : {m : ℕ // m = lane 2135302 2755229 1 2 1 1461 1761 587 2135982 343689 343009 261414} :=
  ⟨eval% strip (X 2 1461 1761 16 2135982 * Y 1 0 587 16 343689) 343009 619927, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v15_2 : {m : ℕ // m = lane 2135302 2755229 2 3 2 1462 1760 587 2139637 343982 339647 259862} :=
  ⟨eval% strip (X 3 1462 1760 16 2139637 * Y 2 0 587 16 343982) 339647 619927, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v15_3 : {m : ℕ // m = lane 2135302 2755229 3 0 3 1462 1761 587 2137444 344275 342134 260887} :=
  ⟨eval% strip (X 0 1462 1761 16 2137444 * Y 3 0 587 16 344275) 342134 619927, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v15_4 : {m : ℕ // m = lane 2135302 2755229 4 3 0 1462 1760 587 2139637 343396 339061 259744} :=
  ⟨eval% strip (X 3 1462 1760 16 2139637 * Y 0 0 587 16 343396) 339061 619927, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v15_5 : {m : ℕ // m = lane 2135302 2755229 5 2 3 1461 1761 587 2135982 344275 343596 261531} :=
  ⟨eval% strip (X 2 1461 1761 16 2135982 * Y 3 0 587 16 344275) 343596 619927, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v15_6 : {m : ℕ // m = lane 2135302 2755229 6 1 2 1461 1761 587 2136713 343982 342572 261150} :=
  ⟨eval% strip (X 1 1461 1761 16 2136713 * Y 2 0 587 16 343982) 342572 619927, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v15_7 : {m : ℕ // m = lane 2135302 2755229 7 0 1 1462 1761 587 2137444 343689 341548 260770} :=
  ⟨eval% strip (X 0 1462 1761 16 2137444 * Y 1 0 587 16 343689) 341548 619927, by decide +kernel⟩
noncomputable def mat15 : ℕ → ℕ
  | 0 => v15_0.val
  | 1 => v15_1.val
  | 2 => v15_2.val
  | 3 => v15_3.val
  | 4 => v15_4.val
  | 5 => v15_5.val
  | 6 => v15_6.val
  | 7 => v15_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone15 : Span pos total 2135302 2755229 := by
  apply span_ok mat15 pos total 2135302 2755229 121 15
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v15_0.property (by decide) hi hp
    · exact lane_ok v15_1.property (by decide) hi hp
    · exact lane_ok v15_2.property (by decide) hi hp
    · exact lane_ok v15_3.property (by decide) hi hp
    · exact lane_ok v15_4.property (by decide) hi hp
    · exact lane_ok v15_5.property (by decide) hi hp
    · exact lane_ok v15_6.property (by decide) hi hp
    · exact lane_ok v15_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v14_0 : {m : ℕ // m = lane 1654859 2135302 0 1 0 1287 1550 517 1658300 266256 262815 201937} :=
  ⟨eval% strip (X 1 1287 1550 16 1658300 * Y 0 0 517 16 266256) 262815 480443, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v14_1 : {m : ℕ // m = lane 1654859 2135302 1 2 1 1286 1550 517 1655082 266514 266291 202477} :=
  ⟨eval% strip (X 2 1286 1550 16 1655082 * Y 1 0 517 16 266514) 266291 480443, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v14_2 : {m : ℕ // m = lane 1654859 2135302 2 3 2 1286 1550 517 1655725 266772 265906 202245} :=
  ⟨eval% strip (X 3 1286 1550 16 1655725 * Y 2 0 517 16 266772) 265906 480443, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v14_3 : {m : ℕ // m = lane 1654859 2135302 3 0 3 1287 1550 516 1656369 265482 263973 201703} :=
  ⟨eval% strip (X 0 1287 1550 16 1656369 * Y 3 0 516 16 265482) 263973 480443, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v14_4 : {m : ℕ // m = lane 1654859 2135302 4 3 0 1286 1550 517 1655725 266256 265390 202142} :=
  ⟨eval% strip (X 3 1286 1550 16 1655725 * Y 0 0 517 16 266256) 265390 480443, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v14_5 : {m : ℕ // m = lane 1654859 2135302 5 2 3 1286 1550 516 1655082 265482 265260 202271} :=
  ⟨eval% strip (X 2 1286 1550 16 1655082 * Y 3 0 516 16 265482) 265260 480443, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v14_6 : {m : ℕ // m = lane 1654859 2135302 6 1 2 1287 1550 517 1658300 266772 263332 202040} :=
  ⟨eval% strip (X 1 1287 1550 16 1658300 * Y 2 0 517 16 266772) 263332 480443, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v14_7 : {m : ℕ // m = lane 1654859 2135302 7 0 1 1287 1550 517 1656369 266514 265005 201910} :=
  ⟨eval% strip (X 0 1287 1550 16 1656369 * Y 1 0 517 16 266514) 265005 480443, by decide +kernel⟩
noncomputable def mat14 : ℕ → ℕ
  | 0 => v14_0.val
  | 1 => v14_1.val
  | 2 => v14_2.val
  | 3 => v14_3.val
  | 4 => v14_4.val
  | 5 => v14_5.val
  | 6 => v14_6.val
  | 7 => v14_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone14 : Span pos total 1654859 2135302 := by
  apply span_ok mat14 pos total 1654859 2135302 98 23
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v14_0.property (by decide) hi hp
    · exact lane_ok v14_1.property (by decide) hi hp
    · exact lane_ok v14_2.property (by decide) hi hp
    · exact lane_ok v14_3.property (by decide) hi hp
    · exact lane_ok v14_4.property (by decide) hi hp
    · exact lane_ok v14_5.property (by decide) hi hp
    · exact lane_ok v14_6.property (by decide) hi hp
    · exact lane_ok v14_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v13_0 : {m : ℕ // m = lane 1282515 1654859 0 1 0 1133 1365 455 1285389 206116 203242 156382} :=
  ⟨eval% strip (X 1 1133 1365 16 1285389 * Y 0 0 455 16 206116) 203242 372344, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v13_1 : {m : ℕ // m = lane 1282515 1654859 1 2 1 1132 1364 455 1282556 206343 206302 156584} :=
  ⟨eval% strip (X 2 1132 1364 16 1282556 * Y 1 0 455 16 206343) 206302 372344, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v13_2 : {m : ℕ // m = lane 1282515 1654859 2 3 2 1132 1364 455 1283122 206570 205963 156380} :=
  ⟨eval% strip (X 3 1132 1364 16 1283122 * Y 2 0 455 16 206570) 205963 372344, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v13_3 : {m : ℕ // m = lane 1282515 1654859 3 0 3 1133 1365 455 1283689 206797 205624 156721} :=
  ⟨eval% strip (X 0 1133 1365 16 1283689 * Y 3 0 455 16 206797) 205624 372344, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v13_4 : {m : ℕ // m = lane 1282515 1654859 4 3 0 1132 1364 455 1283122 206116 205509 156289} :=
  ⟨eval% strip (X 3 1132 1364 16 1283122 * Y 0 0 455 16 206116) 205509 372344, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v13_5 : {m : ℕ // m = lane 1282515 1654859 5 2 3 1132 1364 455 1282556 206797 206757 156675} :=
  ⟨eval% strip (X 2 1132 1364 16 1282556 * Y 3 0 455 16 206797) 206757 372344, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v13_6 : {m : ℕ // m = lane 1282515 1654859 6 1 2 1133 1365 455 1285389 206570 203697 156472} :=
  ⟨eval% strip (X 1 1133 1365 16 1285389 * Y 2 0 455 16 206570) 203697 372344, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v13_7 : {m : ℕ // m = lane 1282515 1654859 7 0 1 1133 1365 455 1283689 206343 205170 156631} :=
  ⟨eval% strip (X 0 1133 1365 16 1283689 * Y 1 0 455 16 206343) 205170 372344, by decide +kernel⟩
noncomputable def mat13 : ℕ → ℕ
  | 0 => v13_0.val
  | 1 => v13_1.val
  | 2 => v13_2.val
  | 3 => v13_3.val
  | 4 => v13_4.val
  | 5 => v13_5.val
  | 6 => v13_6.val
  | 7 => v13_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone13 : Span pos total 1282515 1654859 := by
  apply span_ok mat13 pos total 1282515 1654859 78 20
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v13_0.property (by decide) hi hp
    · exact lane_ok v13_1.property (by decide) hi hp
    · exact lane_ok v13_2.property (by decide) hi hp
    · exact lane_ok v13_3.property (by decide) hi hp
    · exact lane_ok v13_4.property (by decide) hi hp
    · exact lane_ok v13_5.property (by decide) hi hp
    · exact lane_ok v13_6.property (by decide) hi hp
    · exact lane_ok v13_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v12_0 : {m : ℕ // m = lane 993949 1282515 0 1 0 997 1201 401 995505 160000 158444 121020} :=
  ⟨eval% strip (X 1 997 1201 16 995505 * Y 0 0 401 16 160000) 158444 288566, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v12_1 : {m : ℕ // m = lane 993949 1282515 1 2 1 997 1201 401 995006 160200 159143 121279} :=
  ⟨eval% strip (X 2 997 1201 16 995006 * Y 1 0 401 16 160200) 159143 288566, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v12_2 : {m : ℕ // m = lane 993949 1282515 2 3 2 997 1201 400 994507 159600 159042 121379} :=
  ⟨eval% strip (X 3 997 1201 16 994507 * Y 2 0 400 16 159600) 159042 288566, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v12_3 : {m : ℕ // m = lane 993949 1282515 3 0 3 997 1202 400 994009 159400 159341 121559} :=
  ⟨eval% strip (X 0 997 1202 16 994009 * Y 3 0 400 16 159400) 159341 288566, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v12_4 : {m : ℕ // m = lane 993949 1282515 4 3 0 997 1201 401 994507 160000 159442 121459} :=
  ⟨eval% strip (X 3 997 1201 16 994507 * Y 0 0 401 16 160000) 159442 288566, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v12_5 : {m : ℕ // m = lane 993949 1282515 5 2 3 997 1201 400 995006 159400 158344 121119} :=
  ⟨eval% strip (X 2 997 1201 16 995006 * Y 3 0 400 16 159400) 158344 288566, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v12_6 : {m : ℕ // m = lane 993949 1282515 6 1 2 997 1201 400 995505 159600 158045 120940} :=
  ⟨eval% strip (X 1 997 1201 16 995505 * Y 2 0 400 16 159600) 158045 288566, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v12_7 : {m : ℕ // m = lane 993949 1282515 7 0 1 997 1202 401 994009 160200 160141 121719} :=
  ⟨eval% strip (X 0 997 1202 16 994009 * Y 1 0 401 16 160200) 160141 288566, by decide +kernel⟩
noncomputable def mat12 : ℕ → ℕ
  | 0 => v12_0.val
  | 1 => v12_1.val
  | 2 => v12_2.val
  | 3 => v12_3.val
  | 4 => v12_4.val
  | 5 => v12_5.val
  | 6 => v12_6.val
  | 7 => v12_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone12 : Span pos total 993949 1282515 := by
  apply span_ok mat12 pos total 993949 1282515 71 7
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v12_0.property (by decide) hi hp
    · exact lane_ok v12_1.property (by decide) hi hp
    · exact lane_ok v12_2.property (by decide) hi hp
    · exact lane_ok v12_3.property (by decide) hi hp
    · exact lane_ok v12_4.property (by decide) hi hp
    · exact lane_ok v12_5.property (by decide) hi hp
    · exact lane_ok v12_6.property (by decide) hi hp
    · exact lane_ok v12_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v11_0 : {m : ℕ // m = lane 662632 993949 0 1 0 814 1057 353 663003 123904 123533 115314} :=
  ⟨eval% strip (X 1 814 1057 16 663003 * Y 0 0 353 16 123904) 123533 331317, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v11_1 : {m : ℕ // m = lane 662632 993949 1 2 1 814 1057 353 663410 124080 123302 115373} :=
  ⟨eval% strip (X 2 814 1057 16 663410 * Y 1 0 353 16 124080) 123302 331317, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v11_2 : {m : ℕ // m = lane 662632 993949 2 3 2 814 1058 352 663817 123552 122367 115503} :=
  ⟨eval% strip (X 3 814 1058 16 663817 * Y 2 0 352 16 123552) 122367 331317, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v11_3 : {m : ℕ // m = lane 662632 993949 3 0 3 815 1058 352 664225 123376 121784 115281} :=
  ⟨eval% strip (X 0 815 1058 16 664225 * Y 3 0 352 16 123376) 121784 331317, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v11_4 : {m : ℕ // m = lane 662632 993949 4 3 0 814 1058 353 663817 123904 122719 115573} :=
  ⟨eval% strip (X 3 814 1058 16 663817 * Y 0 0 353 16 123904) 122719 331317, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v11_5 : {m : ℕ // m = lane 662632 993949 5 2 3 814 1057 352 663410 123376 122599 115232} :=
  ⟨eval% strip (X 2 814 1057 16 663410 * Y 3 0 352 16 123376) 122599 331317, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v11_6 : {m : ℕ // m = lane 662632 993949 6 1 2 814 1057 352 663003 123552 123182 115243} :=
  ⟨eval% strip (X 1 814 1057 16 663003 * Y 2 0 352 16 123552) 123182 331317, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v11_7 : {m : ℕ // m = lane 662632 993949 7 0 1 815 1058 353 664225 124080 122488 115421} :=
  ⟨eval% strip (X 0 815 1058 16 664225 * Y 1 0 353 16 124080) 122488 331317, by decide +kernel⟩
noncomputable def mat11 : ℕ → ℕ
  | 0 => v11_0.val
  | 1 => v11_1.val
  | 2 => v11_2.val
  | 3 => v11_3.val
  | 4 => v11_4.val
  | 5 => v11_5.val
  | 6 => v11_6.val
  | 7 => v11_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone11 : Span pos total 662632 993949 := by
  apply span_ok mat11 pos total 662632 993949 53 18
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v11_0.property (by decide) hi hp
    · exact lane_ok v11_1.property (by decide) hi hp
    · exact lane_ok v11_2.property (by decide) hi hp
    · exact lane_ok v11_3.property (by decide) hi hp
    · exact lane_ok v11_4.property (by decide) hi hp
    · exact lane_ok v11_5.property (by decide) hi hp
    · exact lane_ok v11_6.property (by decide) hi hp
    · exact lane_ok v11_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v10_0 : {m : ℕ // m = lane 441754 662632 0 1 0 665 863 288 443223 82369 80900 76525} :=
  ⟨eval% strip (X 1 665 863 16 443223 * Y 0 0 288 16 82369) 80900 220878, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v10_1 : {m : ℕ // m = lane 441754 662632 1 2 1 665 863 288 442890 82800 81664 76764} :=
  ⟨eval% strip (X 2 665 863 16 442890 * Y 1 0 288 16 82800) 81664 220878, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v10_2 : {m : ℕ // m = lane 441754 662632 2 3 2 664 864 288 441892 82656 82518 77193} :=
  ⟨eval% strip (X 3 664 864 16 441892 * Y 2 0 288 16 82656) 82518 220878, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v10_3 : {m : ℕ // m = lane 441754 662632 3 0 3 665 864 288 442225 82512 82042 77012} :=
  ⟨eval% strip (X 0 665 864 16 442225 * Y 3 0 288 16 82512) 82042 220878, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v10_4 : {m : ℕ // m = lane 441754 662632 4 3 0 664 864 288 441892 82369 82231 77136} :=
  ⟨eval% strip (X 3 664 864 16 441892 * Y 0 0 288 16 82369) 82231 220878, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v10_5 : {m : ℕ // m = lane 441754 662632 5 2 3 665 863 288 442890 82512 81377 76706} :=
  ⟨eval% strip (X 2 665 863 16 442890 * Y 3 0 288 16 82512) 81377 220878, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v10_6 : {m : ℕ // m = lane 441754 662632 6 1 2 665 863 288 443223 82656 81188 76582} :=
  ⟨eval% strip (X 1 665 863 16 443223 * Y 2 0 288 16 82656) 81188 220878, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v10_7 : {m : ℕ // m = lane 441754 662632 7 0 1 665 864 288 442225 82800 82330 77069} :=
  ⟨eval% strip (X 0 665 864 16 442225 * Y 1 0 288 16 82800) 82330 220878, by decide +kernel⟩
noncomputable def mat10 : ℕ → ℕ
  | 0 => v10_0.val
  | 1 => v10_1.val
  | 2 => v10_2.val
  | 3 => v10_3.val
  | 4 => v10_4.val
  | 5 => v10_5.val
  | 6 => v10_6.val
  | 7 => v10_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone10 : Span pos total 441754 662632 := by
  apply span_ok mat10 pos total 441754 662632 42 11
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v10_0.property (by decide) hi hp
    · exact lane_ok v10_1.property (by decide) hi hp
    · exact lane_ok v10_2.property (by decide) hi hp
    · exact lane_ok v10_3.property (by decide) hi hp
    · exact lane_ok v10_4.property (by decide) hi hp
    · exact lane_ok v10_5.property (by decide) hi hp
    · exact lane_ok v10_6.property (by decide) hi hp
    · exact lane_ok v10_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v9_0 : {m : ℕ // m = lane 294502 441754 0 1 0 543 705 235 295664 54756 53594 51013} :=
  ⟨eval% strip (X 1 543 705 16 295664 * Y 0 0 235 16 54756) 53594 147252, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v9_1 : {m : ℕ // m = lane 294502 441754 1 2 1 543 705 235 295392 54873 53983 51161} :=
  ⟨eval% strip (X 2 543 705 16 295392 * Y 1 0 235 16 54873) 53983 147252, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v9_2 : {m : ℕ // m = lane 294502 441754 2 3 2 542 705 235 294577 54990 54915 51418} :=
  ⟨eval% strip (X 3 542 705 16 294577 * Y 2 0 235 16 54990) 54915 147252, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v9_3 : {m : ℕ // m = lane 294502 441754 3 0 3 543 705 235 294849 55107 54761 51175} :=
  ⟨eval% strip (X 0 543 705 16 294849 * Y 3 0 235 16 55107) 54761 147252, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v9_4 : {m : ℕ // m = lane 294502 441754 4 3 0 542 705 235 294577 54756 54681 51371} :=
  ⟨eval% strip (X 3 542 705 16 294577 * Y 0 0 235 16 54756) 54681 147252, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v9_5 : {m : ℕ // m = lane 294502 441754 5 2 3 543 705 235 295392 55107 54218 51208} :=
  ⟨eval% strip (X 2 543 705 16 295392 * Y 3 0 235 16 55107) 54218 147252, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v9_6 : {m : ℕ // m = lane 294502 441754 6 1 2 543 705 235 295664 54990 53829 51059} :=
  ⟨eval% strip (X 1 543 705 16 295664 * Y 2 0 235 16 54990) 53829 147252, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v9_7 : {m : ℕ // m = lane 294502 441754 7 0 1 543 705 235 294849 54873 54527 51129} :=
  ⟨eval% strip (X 0 543 705 16 294849 * Y 1 0 235 16 54873) 54527 147252, by decide +kernel⟩
noncomputable def mat9 : ℕ → ℕ
  | 0 => v9_0.val
  | 1 => v9_1.val
  | 2 => v9_2.val
  | 3 => v9_3.val
  | 4 => v9_4.val
  | 5 => v9_5.val
  | 6 => v9_6.val
  | 7 => v9_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone9 : Span pos total 294502 441754 := by
  apply span_ok mat9 pos total 294502 441754 30 12
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v9_0.property (by decide) hi hp
    · exact lane_ok v9_1.property (by decide) hi hp
    · exact lane_ok v9_2.property (by decide) hi hp
    · exact lane_ok v9_3.property (by decide) hi hp
    · exact lane_ok v9_4.property (by decide) hi hp
    · exact lane_ok v9_5.property (by decide) hi hp
    · exact lane_ok v9_6.property (by decide) hi hp
    · exact lane_ok v9_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v8_0 : {m : ℕ // m = lane 196334 294502 0 1 0 443 575 192 196914 36481 35901 33867} :=
  ⟨eval% strip (X 1 443 575 16 196914 * Y 0 0 192 16 36481) 35901 98168, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v8_1 : {m : ℕ // m = lane 196334 294502 1 2 1 443 576 192 196692 36768 36410 34256} :=
  ⟨eval% strip (X 2 443 576 16 196692 * Y 1 0 192 16 36768) 36410 98168, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v8_2 : {m : ℕ // m = lane 196334 294502 2 3 2 443 576 192 196470 36672 36536 34223} :=
  ⟨eval% strip (X 3 443 576 16 196470 * Y 2 0 192 16 36672) 36536 98168, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v8_3 : {m : ℕ // m = lane 196334 294502 3 0 3 444 576 192 197136 36576 35775 34014} :=
  ⟨eval% strip (X 0 444 576 16 197136 * Y 3 0 192 16 36576) 35775 98168, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v8_4 : {m : ℕ // m = lane 196334 294502 4 3 0 443 576 192 196470 36481 36345 34185} :=
  ⟨eval% strip (X 3 443 576 16 196470 * Y 0 0 192 16 36481) 36345 98168, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v8_5 : {m : ℕ // m = lane 196334 294502 5 2 3 443 576 192 196692 36576 36219 34217} :=
  ⟨eval% strip (X 2 443 576 16 196692 * Y 3 0 192 16 36576) 36219 98168, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v8_6 : {m : ℕ // m = lane 196334 294502 6 1 2 443 575 192 196914 36672 36093 33905} :=
  ⟨eval% strip (X 1 443 575 16 196914 * Y 2 0 192 16 36672) 36093 98168, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v8_7 : {m : ℕ // m = lane 196334 294502 7 0 1 444 576 192 197136 36768 35967 34052} :=
  ⟨eval% strip (X 0 444 576 16 197136 * Y 1 0 192 16 36768) 35967 98168, by decide +kernel⟩
noncomputable def mat8 : ℕ → ℕ
  | 0 => v8_0.val
  | 1 => v8_1.val
  | 2 => v8_2.val
  | 3 => v8_3.val
  | 4 => v8_4.val
  | 5 => v8_5.val
  | 6 => v8_6.val
  | 7 => v8_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone8 : Span pos total 196334 294502 := by
  apply span_ok mat8 pos total 196334 294502 29 1
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v8_0.property (by decide) hi hp
    · exact lane_ok v8_1.property (by decide) hi hp
    · exact lane_ok v8_2.property (by decide) hi hp
    · exact lane_ok v8_3.property (by decide) hi hp
    · exact lane_ok v8_4.property (by decide) hi hp
    · exact lane_ok v8_5.property (by decide) hi hp
    · exact lane_ok v8_6.property (by decide) hi hp
    · exact lane_ok v8_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v7_0 : {m : ℕ // m = lane 98167 196334 0 1 0 313 470 157 98439 24336 24064 29313} :=
  ⟨eval% strip (X 1 313 470 16 98439 * Y 0 0 157 16 24336) 24064 98167, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v7_1 : {m : ℕ // m = lane 98167 196334 1 2 1 313 470 157 98282 24414 24299 29313} :=
  ⟨eval% strip (X 2 313 470 16 98282 * Y 1 0 157 16 24414) 24299 98167, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v7_2 : {m : ℕ // m = lane 98167 196334 2 3 2 314 470 157 99067 24492 23592 29125} :=
  ⟨eval% strip (X 3 314 470 16 99067 * Y 2 0 157 16 24492) 23592 98167, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v7_3 : {m : ℕ // m = lane 98167 196334 3 0 3 314 470 156 98596 24102 23674 29094} :=
  ⟨eval% strip (X 0 314 470 16 98596 * Y 3 0 156 16 24102) 23674 98167, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v7_4 : {m : ℕ // m = lane 98167 196334 4 3 0 314 470 157 99067 24336 23436 29093} :=
  ⟨eval% strip (X 3 314 470 16 99067 * Y 0 0 157 16 24336) 23436 98167, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v7_5 : {m : ℕ // m = lane 98167 196334 5 2 3 313 470 156 98282 24102 23988 29251} :=
  ⟨eval% strip (X 2 313 470 16 98282 * Y 3 0 156 16 24102) 23988 98167, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v7_6 : {m : ℕ // m = lane 98167 196334 6 1 2 313 470 157 98439 24492 24221 29344} :=
  ⟨eval% strip (X 1 313 470 16 98439 * Y 2 0 157 16 24492) 24221 98167, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v7_7 : {m : ℕ // m = lane 98167 196334 7 0 1 314 470 157 98596 24414 23986 29156} :=
  ⟨eval% strip (X 0 314 470 16 98596 * Y 1 0 157 16 24414) 23986 98167, by decide +kernel⟩
noncomputable def mat7 : ℕ → ℕ
  | 0 => v7_0.val
  | 1 => v7_1.val
  | 2 => v7_2.val
  | 3 => v7_3.val
  | 4 => v7_4.val
  | 5 => v7_5.val
  | 6 => v7_6.val
  | 7 => v7_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone7 : Span pos total 98167 196334 := by
  apply span_ok mat7 pos total 98167 196334 19 10
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v7_0.property (by decide) hi hp
    · exact lane_ok v7_1.property (by decide) hi hp
    · exact lane_ok v7_2.property (by decide) hi hp
    · exact lane_ok v7_3.property (by decide) hi hp
    · exact lane_ok v7_4.property (by decide) hi hp
    · exact lane_ok v7_5.property (by decide) hi hp
    · exact lane_ok v7_6.property (by decide) hi hp
    · exact lane_ok v7_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v6_0 : {m : ℕ // m = lane 49083 98167 0 1 0 221 333 111 49173 12100 12010 14664} :=
  ⟨eval% strip (X 1 221 333 16 49173 * Y 0 0 111 16 12100) 12010 49084, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v6_1 : {m : ℕ // m = lane 49083 98167 1 2 1 222 332 111 49506 12155 11732 14509} :=
  ⟨eval% strip (X 2 222 332 16 49506 * Y 1 0 111 16 12155) 11732 49084, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v6_2 : {m : ℕ // m = lane 49083 98167 2 3 2 222 332 111 49617 12210 11676 14464} :=
  ⟨eval% strip (X 3 222 332 16 49617 * Y 2 0 111 16 12210) 11676 49084, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v6_3 : {m : ℕ // m = lane 49083 98167 3 0 3 222 333 111 49284 12265 12065 14642} :=
  ⟨eval% strip (X 0 222 333 16 49284 * Y 3 0 111 16 12265) 12065 49084, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v6_4 : {m : ℕ // m = lane 49083 98167 4 3 0 222 332 111 49617 12100 11566 14442} :=
  ⟨eval% strip (X 3 222 332 16 49617 * Y 0 0 111 16 12100) 11566 49084, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v6_5 : {m : ℕ // m = lane 49083 98167 5 2 3 222 332 111 49506 12265 11843 14531} :=
  ⟨eval% strip (X 2 222 332 16 49506 * Y 3 0 111 16 12265) 11843 49084, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v6_6 : {m : ℕ // m = lane 49083 98167 6 1 2 221 333 111 49173 12210 12121 14686} :=
  ⟨eval% strip (X 1 221 333 16 49173 * Y 2 0 111 16 12210) 12121 49084, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v6_7 : {m : ℕ // m = lane 49083 98167 7 0 1 222 333 111 49284 12155 11955 14620} :=
  ⟨eval% strip (X 0 222 333 16 49284 * Y 1 0 111 16 12155) 11955 49084, by decide +kernel⟩
noncomputable def mat6 : ℕ → ℕ
  | 0 => v6_0.val
  | 1 => v6_1.val
  | 2 => v6_2.val
  | 3 => v6_3.val
  | 4 => v6_4.val
  | 5 => v6_5.val
  | 6 => v6_6.val
  | 7 => v6_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone6 : Span pos total 49083 98167 := by
  apply span_ok mat6 pos total 49083 98167 15 4
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v6_0.property (by decide) hi hp
    · exact lane_ok v6_1.property (by decide) hi hp
    · exact lane_ok v6_2.property (by decide) hi hp
    · exact lane_ok v6_3.property (by decide) hi hp
    · exact lane_ok v6_4.property (by decide) hi hp
    · exact lane_ok v6_5.property (by decide) hi hp
    · exact lane_ok v6_6.property (by decide) hi hp
    · exact lane_ok v6_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v5_0 : {m : ℕ // m = lane 25000 49083 0 1 0 158 235 79 25043 6084 6041 7183} :=
  ⟨eval% strip (X 1 158 235 16 25043 * Y 0 0 79 16 6084) 6041 24083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v5_1 : {m : ℕ // m = lane 25000 49083 1 2 1 158 235 79 25122 6123 6001 7199} :=
  ⟨eval% strip (X 2 158 235 16 25122 * Y 1 0 79 16 6123) 6001 24083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v5_2 : {m : ℕ // m = lane 25000 49083 2 3 2 158 235 78 25201 6006 5805 7183} :=
  ⟨eval% strip (X 3 158 235 16 25201 * Y 2 0 78 16 6006) 5805 24083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v5_3 : {m : ℕ // m = lane 25000 49083 3 0 3 159 235 78 25281 5967 5687 7089} :=
  ⟨eval% strip (X 0 159 235 16 25281 * Y 3 0 78 16 5967) 5687 24083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v5_4 : {m : ℕ // m = lane 25000 49083 4 3 0 158 235 79 25201 6084 5883 7199} :=
  ⟨eval% strip (X 3 158 235 16 25201 * Y 0 0 79 16 6084) 5883 24083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v5_5 : {m : ℕ // m = lane 25000 49083 5 2 3 158 235 78 25122 5967 5846 7168} :=
  ⟨eval% strip (X 2 158 235 16 25122 * Y 3 0 78 16 5967) 5846 24083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v5_6 : {m : ℕ // m = lane 25000 49083 6 1 2 158 235 78 25043 6006 5964 7168} :=
  ⟨eval% strip (X 1 158 235 16 25043 * Y 2 0 78 16 6006) 5964 24083, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v5_7 : {m : ℕ // m = lane 25000 49083 7 0 1 159 235 79 25281 6123 5843 7120} :=
  ⟨eval% strip (X 0 159 235 16 25281 * Y 1 0 79 16 6123) 5843 24083, by decide +kernel⟩
noncomputable def mat5 : ℕ → ℕ
  | 0 => v5_0.val
  | 1 => v5_1.val
  | 2 => v5_2.val
  | 3 => v5_3.val
  | 4 => v5_4.val
  | 5 => v5_5.val
  | 6 => v5_6.val
  | 7 => v5_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone5 : Span pos total 25000 49083 := by
  apply span_ok mat5 pos total 25000 49083 15 0
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v5_0.property (by decide) hi hp
    · exact lane_ok v5_1.property (by decide) hi hp
    · exact lane_ok v5_2.property (by decide) hi hp
    · exact lane_ok v5_3.property (by decide) hi hp
    · exact lane_ok v5_4.property (by decide) hi hp
    · exact lane_ok v5_5.property (by decide) hi hp
    · exact lane_ok v5_6.property (by decide) hi hp
    · exact lane_ok v5_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v4_0 : {m : ℕ // m = lane 10000 25000 0 1 0 100 167 56 10050 3025 2975 4123} :=
  ⟨eval% strip (X 1 100 167 16 10050 * Y 0 0 56 16 3025) 2975 15000, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v4_1 : {m : ℕ // m = lane 10000 25000 1 2 1 100 168 56 10100 3108 3008 4213} :=
  ⟨eval% strip (X 2 100 168 16 10100 * Y 1 0 56 16 3108) 3008 15000, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v4_2 : {m : ℕ // m = lane 10000 25000 2 3 2 100 168 56 10150 3080 2930 4181} :=
  ⟨eval% strip (X 3 100 168 16 10150 * Y 2 0 56 16 3080) 2930 15000, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v4_3 : {m : ℕ // m = lane 10000 25000 3 0 3 100 168 56 10000 3052 3053 4189} :=
  ⟨eval% strip (X 0 100 168 16 10000 * Y 3 0 56 16 3052) 3053 15000, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v4_4 : {m : ℕ // m = lane 10000 25000 4 3 0 100 168 56 10150 3025 2875 4170} :=
  ⟨eval% strip (X 3 100 168 16 10150 * Y 0 0 56 16 3025) 2875 15000, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v4_5 : {m : ℕ // m = lane 10000 25000 5 2 3 100 168 56 10100 3052 2953 4202} :=
  ⟨eval% strip (X 2 100 168 16 10100 * Y 3 0 56 16 3052) 2953 15000, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v4_6 : {m : ℕ // m = lane 10000 25000 6 1 2 100 167 56 10050 3080 3031 4134} :=
  ⟨eval% strip (X 1 100 167 16 10050 * Y 2 0 56 16 3080) 3031 15000, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v4_7 : {m : ℕ // m = lane 10000 25000 7 0 1 100 168 56 10000 3108 3109 4200} :=
  ⟨eval% strip (X 0 100 168 16 10000 * Y 1 0 56 16 3108) 3109 15000, by decide +kernel⟩
noncomputable def mat4 : ℕ → ℕ
  | 0 => v4_0.val
  | 1 => v4_1.val
  | 2 => v4_2.val
  | 3 => v4_3.val
  | 4 => v4_4.val
  | 5 => v4_5.val
  | 6 => v4_6.val
  | 7 => v4_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone4 : Span pos total 10000 25000 := by
  apply span_ok mat4 pos total 10000 25000 14 1
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v4_0.property (by decide) hi hp
    · exact lane_ok v4_1.property (by decide) hi hp
    · exact lane_ok v4_2.property (by decide) hi hp
    · exact lane_ok v4_3.property (by decide) hi hp
    · exact lane_ok v4_4.property (by decide) hi hp
    · exact lane_ok v4_5.property (by decide) hi hp
    · exact lane_ok v4_6.property (by decide) hi hp
    · exact lane_ok v4_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v3_0 : {m : ℕ // m = lane 2500 10000 0 1 0 50 106 36 2525 1225 1200 1977} :=
  ⟨eval% strip (X 1 50 106 16 2525 * Y 0 0 36 16 1225) 1200 7500, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v3_1 : {m : ℕ // m = lane 2500 10000 1 2 1 50 106 35 2550 1173 1123 1951} :=
  ⟨eval% strip (X 2 50 106 16 2550 * Y 1 0 35 16 1173) 1123 7500, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v3_2 : {m : ℕ // m = lane 2500 10000 2 3 2 50 106 35 2575 1190 1115 1939} :=
  ⟨eval% strip (X 3 50 106 16 2575 * Y 2 0 35 16 1190) 1115 7500, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v3_3 : {m : ℕ // m = lane 2500 10000 3 0 3 50 107 36 2500 1242 1243 1996} :=
  ⟨eval% strip (X 0 50 107 16 2500 * Y 3 0 36 16 1242) 1243 7500, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v3_4 : {m : ℕ // m = lane 2500 10000 4 3 0 50 106 36 2575 1225 1150 1946} :=
  ⟨eval% strip (X 3 50 106 16 2575 * Y 0 0 36 16 1225) 1150 7500, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v3_5 : {m : ℕ // m = lane 2500 10000 5 2 3 50 106 36 2550 1242 1193 1965} :=
  ⟨eval% strip (X 2 50 106 16 2550 * Y 3 0 36 16 1242) 1193 7500, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v3_6 : {m : ℕ // m = lane 2500 10000 6 1 2 50 106 35 2525 1190 1166 1970} :=
  ⟨eval% strip (X 1 50 106 16 2525 * Y 2 0 35 16 1190) 1166 7500, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v3_7 : {m : ℕ // m = lane 2500 10000 7 0 1 50 107 35 2500 1173 1174 1982} :=
  ⟨eval% strip (X 0 50 107 16 2500 * Y 1 0 35 16 1173) 1174 7500, by decide +kernel⟩
noncomputable def mat3 : ℕ → ℕ
  | 0 => v3_0.val
  | 1 => v3_1.val
  | 2 => v3_2.val
  | 3 => v3_3.val
  | 4 => v3_4.val
  | 5 => v3_5.val
  | 6 => v3_6.val
  | 7 => v3_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone3 : Span pos total 2500 10000 := by
  apply span_ok mat3 pos total 2500 10000 13 1
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v3_0.property (by decide) hi hp
    · exact lane_ok v3_1.property (by decide) hi hp
    · exact lane_ok v3_2.property (by decide) hi hp
    · exact lane_ok v3_3.property (by decide) hi hp
    · exact lane_ok v3_4.property (by decide) hi hp
    · exact lane_ok v3_5.property (by decide) hi hp
    · exact lane_ok v3_6.property (by decide) hi hp
    · exact lane_ok v3_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v2_0 : {m : ℕ // m = lane 600 2500 0 1 0 25 53 18 663 289 226 472} :=
  ⟨eval% strip (X 1 25 53 16 663 * Y 0 0 18 16 289) 226 1900, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v2_1 : {m : ℕ // m = lane 600 2500 1 2 1 24 53 17 600 264 264 485} :=
  ⟨eval% strip (X 2 24 53 16 600 * Y 1 0 17 16 264) 264 1900, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v2_2 : {m : ℕ // m = lane 600 2500 2 3 2 24 53 18 612 306 294 496} :=
  ⟨eval% strip (X 3 24 53 16 612 * Y 2 0 18 16 306) 294 1900, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v2_3 : {m : ℕ // m = lane 600 2500 3 0 3 25 54 18 625 297 273 497} :=
  ⟨eval% strip (X 0 25 54 16 625 * Y 3 0 18 16 297) 273 1900, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v2_4 : {m : ℕ // m = lane 600 2500 4 3 0 24 53 18 612 289 277 492} :=
  ⟨eval% strip (X 3 24 53 16 612 * Y 0 0 18 16 289) 277 1900, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v2_5 : {m : ℕ // m = lane 600 2500 5 2 3 24 53 18 600 297 298 491} :=
  ⟨eval% strip (X 2 24 53 16 600 * Y 3 0 18 16 297) 298 1900, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v2_6 : {m : ℕ // m = lane 600 2500 6 1 2 25 53 18 663 306 244 475} :=
  ⟨eval% strip (X 1 25 53 16 663 * Y 2 0 18 16 306) 244 1900, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v2_7 : {m : ℕ // m = lane 600 2500 7 0 1 25 54 17 625 264 240 490} :=
  ⟨eval% strip (X 0 25 54 16 625 * Y 1 0 17 16 264) 240 1900, by decide +kernel⟩
noncomputable def mat2 : ℕ → ℕ
  | 0 => v2_0.val
  | 1 => v2_1.val
  | 2 => v2_2.val
  | 3 => v2_3.val
  | 4 => v2_4.val
  | 5 => v2_5.val
  | 6 => v2_6.val
  | 7 => v2_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone2 : Span pos total 600 2500 := by
  apply span_ok mat2 pos total 600 2500 13 0
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v2_0.property (by decide) hi hp
    · exact lane_ok v2_1.property (by decide) hi hp
    · exact lane_ok v2_2.property (by decide) hi hp
    · exact lane_ok v2_3.property (by decide) hi hp
    · exact lane_ok v2_4.property (by decide) hi hp
    · exact lane_ok v2_5.property (by decide) hi hp
    · exact lane_ok v2_6.property (by decide) hi hp
    · exact lane_ok v2_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v1_0 : {m : ℕ // m = lane 120 600 0 1 0 11 26 9 138 64 46 118} :=
  ⟨eval% strip (X 1 11 26 16 138 * Y 0 0 9 16 64) 46 480, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v1_1 : {m : ℕ // m = lane 120 600 1 2 1 11 26 9 132 68 56 118} :=
  ⟨eval% strip (X 2 11 26 16 132 * Y 1 0 9 16 68) 56 480, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v1_2 : {m : ℕ // m = lane 120 600 2 3 2 11 26 9 126 72 66 117} :=
  ⟨eval% strip (X 3 11 26 16 126 * Y 2 0 9 16 72) 66 480, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v1_3 : {m : ℕ // m = lane 120 600 3 0 3 11 27 8 121 52 52 122} :=
  ⟨eval% strip (X 0 11 27 16 121 * Y 3 0 8 16 52) 52 480, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v1_4 : {m : ℕ // m = lane 120 600 4 3 0 11 26 9 126 64 58 116} :=
  ⟨eval% strip (X 3 11 26 16 126 * Y 0 0 9 16 64) 58 480, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v1_5 : {m : ℕ // m = lane 120 600 5 2 3 11 26 8 132 52 41 115} :=
  ⟨eval% strip (X 2 11 26 16 132 * Y 3 0 8 16 52) 41 480, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v1_6 : {m : ℕ // m = lane 120 600 6 1 2 11 26 9 138 72 55 120} :=
  ⟨eval% strip (X 1 11 26 16 138 * Y 2 0 9 16 72) 55 480, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v1_7 : {m : ℕ // m = lane 120 600 7 0 1 11 27 9 121 68 68 125} :=
  ⟨eval% strip (X 0 11 27 16 121 * Y 1 0 9 16 68) 68 480, by decide +kernel⟩
noncomputable def mat1 : ℕ → ℕ
  | 0 => v1_0.val
  | 1 => v1_1.val
  | 2 => v1_2.val
  | 3 => v1_3.val
  | 4 => v1_4.val
  | 5 => v1_5.val
  | 6 => v1_6.val
  | 7 => v1_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone1 : Span pos total 120 600 := by
  apply span_ok mat1 pos total 120 600 13 0
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v1_0.property (by decide) hi hp
    · exact lane_ok v1_1.property (by decide) hi hp
    · exact lane_ok v1_2.property (by decide) hi hp
    · exact lane_ok v1_3.property (by decide) hi hp
    · exact lane_ok v1_4.property (by decide) hi hp
    · exact lane_ok v1_5.property (by decide) hi hp
    · exact lane_ok v1_6.property (by decide) hi hp
    · exact lane_ok v1_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

set_option maxHeartbeats 100000000 in
noncomputable def v0_0 : {m : ℕ // m = lane 0 120 0 1 0 0 11 4 0 9 9 23} :=
  ⟨eval% strip (X 1 0 11 16 0 * Y 0 0 4 16 9) 9 120, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v0_1 : {m : ℕ // m = lane 0 120 1 2 1 0 12 4 0 14 14 30} :=
  ⟨eval% strip (X 2 0 12 16 0 * Y 1 0 4 16 14) 14 120, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v0_2 : {m : ℕ // m = lane 0 120 2 3 2 0 12 4 0 12 12 28} :=
  ⟨eval% strip (X 3 0 12 16 0 * Y 2 0 4 16 12) 12 120, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v0_3 : {m : ℕ // m = lane 0 120 3 0 3 0 12 4 0 10 11 27} :=
  ⟨eval% strip (X 0 0 12 16 0 * Y 3 0 4 16 10) 11 120, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v0_4 : {m : ℕ // m = lane 0 120 4 3 0 0 12 4 0 9 9 28} :=
  ⟨eval% strip (X 3 0 12 16 0 * Y 0 0 4 16 9) 9 120, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v0_5 : {m : ℕ // m = lane 0 120 5 2 3 0 12 4 0 10 11 29} :=
  ⟨eval% strip (X 2 0 12 16 0 * Y 3 0 4 16 10) 11 120, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v0_6 : {m : ℕ // m = lane 0 120 6 1 2 0 11 4 0 12 13 24} :=
  ⟨eval% strip (X 1 0 11 16 0 * Y 2 0 4 16 12) 13 120, by decide +kernel⟩
set_option maxHeartbeats 100000000 in
noncomputable def v0_7 : {m : ℕ // m = lane 0 120 7 0 1 0 12 4 0 14 15 28} :=
  ⟨eval% strip (X 0 0 12 16 0 * Y 1 0 4 16 14) 15 120, by decide +kernel⟩
noncomputable def mat0 : ℕ → ℕ
  | 0 => v0_0.val
  | 1 => v0_1.val
  | 2 => v0_2.val
  | 3 => v0_3.val
  | 4 => v0_4.val
  | 5 => v0_5.val
  | 6 => v0_6.val
  | 7 => v0_7.val
  | _ => 0

set_option maxHeartbeats 100000000 in
theorem zone0 : Span pos total 0 120 := by
  apply span_ok mat0 pos total 0 120 0 13
  · intro r i hr hi hp
    interval_cases r
    · exact lane_ok v0_0.property (by decide) hi hp
    · exact lane_ok v0_1.property (by decide) hi hp
    · exact lane_ok v0_2.property (by decide) hi hp
    · exact lane_ok v0_3.property (by decide) hi hp
    · exact lane_ok v0_4.property (by decide) hi hp
    · exact lane_ok v0_5.property (by decide) hi hp
    · exact lane_ok v0_6.property (by decide) hi hp
    · exact lane_ok v0_7.property (by decide) hi hp
  · decide
  · apply List.all_eq_true.mpr
    intro r hr
    have h := List.mem_range.mp hr
    interval_cases r <;> decide +kernel

theorem allZones : Span pos total 0 349482741 :=
  (Span.join (Span.join (Span.join (Span.join (Span.join zone0 zone1) (Span.join zone2 zone3)) (Span.join (Span.join zone4 zone5) (Span.join zone6 zone7))) (Span.join (Span.join (Span.join zone8 zone9) (Span.join zone10 zone11)) (Span.join (Span.join zone12 zone13) (Span.join zone14 (Span.join zone15 zone16))))) (Span.join (Span.join (Span.join (Span.join zone17 zone18) (Span.join zone19 zone20)) (Span.join (Span.join zone21 zone22) (Span.join zone23 (Span.join zone24 zone25)))) (Span.join (Span.join (Span.join zone26 zone27) (Span.join zone28 zone29)) (Span.join (Span.join zone30 zone31) (Span.join zone32 (Span.join zone33 zone34))))))

end SRSPack

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395533.main) :=
  SRSPack.finish SRSPack.allZones
