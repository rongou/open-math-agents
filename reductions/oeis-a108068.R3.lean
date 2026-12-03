import OMAStatements.S_oeis_a108068

/-!
# Bounding multiplicity of a product of two factorials

Credit: @tsalderton-source. The witness at 720 was recorded in the project notes
for A108068 before this reduction; Kane (Integers 5 (2005), A02) gives the related
six-representation construction.

Let p be the largest prime divisor of the input n, and q the next prime.
Every factorial index is below q. Each index in [p,q) contributes exactly
one factor of p by Bertrand's postulate and Legendre's formula.

H1 concerns one large and one small index. H2 is that count only for a
prime gap longer than the square root of 2(p+1). On every shorter gap the
both-large count is at most 2, proved here. The extra unit in H1 accounts for 0! = 1!.
-/
namespace OMA.R_oeis_a108068_R3
open Finset OMA.S_oeis_a108068
open scoped Classical

private lemma window (n : ℕ) (hn : 2 ≤ n) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    p ∣ n ∧ ¬q ∣ n ∧ p < q ∧ q ≤ 2*p ∧ (∀ r : ℕ, p < r → r < q → ¬r.Prime) := by
  obtain ⟨b,hb,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hne : n.primeFactors.Nonempty := ⟨b,hb.mem_primeFactors hd (by omega)⟩
  let p := n.primeFactors.max' hne
  have hm := Nat.mem_primeFactors.mp (n.primeFactors.max'_mem hne)
  have hp : Nat.Prime p := hm.1
  obtain ⟨s,hs3,hs1,hs2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hex : ∃ r : ℕ, p < r ∧ r.Prime := ⟨s,hs1,hs3⟩
  let q := Nat.find hex
  have hq : p < q ∧ q.Prime := Nat.find_spec hex
  refine ⟨p,q,hp,hq.2,hm.2.1,?_,hq.1,(Nat.find_min' hex ⟨hs1,hs3⟩).trans hs2,?_⟩
  · intro h
    exact hq.1.not_ge (n.primeFactors.le_max' q (hq.2.mem_primeFactors h (by omega)))
  · intro r hpr hrq hr
    exact hrq.not_ge (Nat.find_min' hex ⟨hpr,hr⟩)

private lemma small_valuation {p t : ℕ} (hp : p.Prime) (ht : t < 2*p) :
    t.factorial.factorization p ≤ 1 := by
  have hpp := hp.two_le
  have hlog : Nat.log p t < 2 := Nat.log_lt_of_lt_pow' (by decide) (by nlinarith)
  rw [Nat.factorization_factorial hp hlog]
  simp only [show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, pow_one]
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))

private lemma both_large {i j n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqn : ¬q ∣ n)
    (hqp : q ≤ 2*p) (hs : p^2 ∣ n) (he : i.factorial*j.factorial=n) :
    i ∈ Ico p q ∧ j ∈ Ico p q := by
  have hiq : i < q := by
    by_contra! h
    exact hqn (he ▸ dvd_mul_of_dvd_left (hq.dvd_factorial.mpr h) _)
  have hjq : j < q := by
    by_contra! h
    exact hqn (he ▸ dvd_mul_of_dvd_right (hq.dvd_factorial.mpr h) _)
  have hn : n ≠ 0 := he ▸ mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn).mpr hs p
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, ← he,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hv
  simp only [Finsupp.add_apply] at hv
  have hvi := small_valuation hp (hiq.trans_le hqp)
  have hvj := small_valuation hp (hjq.trans_le hqp)
  constructor
  · refine mem_Ico.mpr ⟨?_,hiq⟩
    by_contra! h
    have := Nat.factorization_factorial_eq_zero_of_lt h
    omega
  · refine mem_Ico.mpr ⟨?_,hjq⟩
    by_contra! h
    have := Nat.factorization_factorial_eq_zero_of_lt h
    omega

private lemma positive_factorial_inj {i k : ℕ} (hi : 0 < i) (hk : 0 < k)
    (he : i.factorial=k.factorial) : i=k := by
  by_cases h : 1 < i ∨ 1 < k
  · exact (Nat.factorial_inj' h).mp he
  · omega

private lemma count_large {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqn : ¬q ∣ n)
    (hqp : q ≤ 2*p) (hs : p^2 ∣ n) :
    a n ≤ ((Ico p q).filter fun i => ∃ j ∈ Ico p q, Nat.factorial i*j.factorial=n).card := by
  classical
  unfold a
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    have he := (mem_filter.mp hx).2
    have h := both_large hp hq hqn hqp hs he
    exact mem_filter.mpr ⟨h.1,x.2,h.2,he⟩
  · intro x hx y hy hxy
    have he := (mem_filter.mp hx).2
    have hf := (mem_filter.mp hy).2
    have hb := both_large hp hq hqn hqp hs he
    have hfirst : x.1 = y.1 := hxy
    apply Prod.ext hfirst
    have hmul : y.1.factorial*x.2.factorial = y.1.factorial*y.2.factorial := by
      rw [← hfirst]; exact he.trans (hfirst ▸ hf).symm
    apply (Nat.factorial_inj (lt_of_lt_of_le hp.one_lt (mem_Ico.mp hb.2).1)).mp
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hmul

private lemma count_one {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n)
    (hqn : ¬q ∣ n) (hs : ¬p^2 ∣ n) :
    a n ≤ 2 * (((Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n).card +
      (if ∃ j ∈ Ico p q, Nat.factorial j = n then 1 else 0)) := by
  classical
  let R := (range (n+1) ×ˢ range (n+1)).filter fun x : ℕ × ℕ => x.1.factorial*x.2.factorial=n
  let A := R.filter fun x => x.1 < p
  let J := (Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n
  let E := ∃ j ∈ Ico p q, Nat.factorial j = n
  let U : Finset ℕ := if E then {q} else ∅
  have hp2 := hp.two_le
  have orient (x : ℕ × ℕ) (he : x.1.factorial*x.2.factorial=n) :
      (x.1 < p ∧ x.2 ∈ Ico p q) ∨ (x.2 < p ∧ x.1 ∈ Ico p q) := by
    have he' := hp.dvd_mul.mp (he ▸ hpn : p ∣ x.1.factorial*x.2.factorial)
    have hsmall : x.1 < p ∨ x.2 < p := by
      by_contra! h
      exact hs (by rw [pow_two, ← he]; exact Nat.mul_dvd_mul (hp.dvd_factorial.mpr h.1) (hp.dvd_factorial.mpr h.2))
    have up : x.1 < q ∧ x.2 < q := by
      constructor
      · by_contra! h; exact hqn (he ▸ dvd_mul_of_dvd_left (hq.dvd_factorial.mpr h) _)
      · by_contra! h; exact hqn (he ▸ dvd_mul_of_dvd_right (hq.dvd_factorial.mpr h) _)
    simp only [hp.dvd_factorial] at he'
    simp only [mem_Ico]
    omega
  have dual : R ⊆ A ∪ A.image Prod.swap := by
    intro x hx
    have he := (mem_filter.mp hx).2
    rcases orient x he with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h.1⟩)
    · apply mem_union_right _ (mem_image.mpr ⟨x.swap,?_,Prod.swap_swap x⟩)
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨?_,by simpa [mul_comm] using he⟩,h.1⟩
      have hm := mem_product.mp (mem_filter.mp hx).1
      exact mem_product.mpr ⟨hm.2,hm.1⟩
  have bounds {x : ℕ × ℕ} (hx : x ∈ A) :
      x.1 < p ∧ x.2 ∈ Ico p q ∧ x.1.factorial*x.2.factorial=n := by
    obtain ⟨hR,hp'⟩ := mem_filter.mp hx
    have he := (mem_filter.mp hR).2
    rcases orient x he with h|h
    · exact ⟨hp',h.2,he⟩
    · exact False.elim (hp'.not_ge (mem_Ico.mp h.2).1)
  let code := fun x : ℕ × ℕ => if x.1 = 0 then q else x.2
  have hc : A.card ≤ (J ∪ U).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      obtain ⟨hi,hj,he⟩ := bounds hx
      by_cases hz : x.1 = 0
      · have hE : E := ⟨x.2,hj,by simpa [hz] using he⟩
        exact mem_union_right _ (by simp [U,hE,code,hz])
      · exact mem_union_left _ (by
          simp only [code,if_neg hz]
          exact mem_filter.mpr ⟨hj,x.1,Nat.pos_of_ne_zero hz,hi,he⟩)
    · intro x hx y hy hxy
      obtain ⟨_,hxj,hxe⟩ := bounds hx
      obtain ⟨_,hyj,hye⟩ := bounds hy
      have hxlt := (mem_Ico.mp hxj).2
      have hylt := (mem_Ico.mp hyj).2
      by_cases hxz : x.1=0 <;> by_cases hyz : y.1=0 <;> simp [code,hxz,hyz] at hxy
      · apply Prod.ext (hxz.trans hyz.symm)
        apply (Nat.factorial_inj (by have := (mem_Ico.mp hxj).1; omega)).mp
        simpa [hxz,hyz] using hxe.trans hye.symm
      · omega
      · omega
      · apply Prod.ext _ hxy
        apply positive_factorial_inj (Nat.pos_of_ne_zero hxz) (Nat.pos_of_ne_zero hyz)
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos y.2)
        simpa [hxy] using hxe.trans hye.symm
  have hU : U.card = (if E then 1 else 0) := by by_cases h:E <;> simp [U,h]
  have h0 := card_le_card dual
  have h1 := card_union_le A (A.image Prod.swap)
  have h2 := card_image_le (s:=A) (f:=Prod.swap)
  have h3 := card_union_le J U
  change R.card ≤ 2*(J.card + (if E then 1 else 0))
  omega

/-- The previously recorded witness n=720. Only indices 0 through 6 are needed. -/
private lemma six_at_720 : a 720 = 6 := by
  let T := (range 7 ×ˢ range 7).filter fun x : ℕ × ℕ => x.1.factorial*x.2.factorial=720
  have small (i : ℕ) (h : i.factorial ≤ 720) : i < 7 := by
    by_contra! h7
    have := Nat.factorial_le h7
    have : 5040 ≤ i.factorial := this
    omega
  have he : ((range (720+1) ×ˢ range (720+1)).filter fun x : ℕ × ℕ =>
      x.1.factorial*x.2.factorial=720) = T := by
    ext x
    simp only [T,mem_filter,mem_product,mem_range]
    constructor
    · rintro ⟨_,h⟩
      have h₁ := Nat.le_mul_of_pos_right x.1.factorial (Nat.factorial_pos x.2)
      have h₂ := Nat.le_mul_of_pos_left x.2.factorial (Nat.factorial_pos x.1)
      exact ⟨⟨small _ (by omega),small _ (by omega)⟩,h⟩
    · omega
  unfold a
  rw [he]
  decide +kernel

section GapBlocks
open Nat

lemma diff_mul_sq (a b : ℕ) (h : b ≤ a) : (a + b) * (a - b) = a * a - b * b := by
  calc
    (a + b) * (a - b) = a * (a - b) + b * (a - b) := by rw [add_mul]
    _ = (a * a - a * b) + (b * a - b * b) := by rw [Nat.mul_sub, Nat.mul_sub]
    _ = a * a - b * b := by
      rw [Nat.mul_comm b a, ← Nat.add_sub_assoc (Nat.mul_le_mul_right b h),
        Nat.sub_add_cancel (Nat.mul_le_mul_left a h)]

lemma sub_split (a b m : ℕ) (hle : (m + 1) * b ≤ a) :
    a - m * b = a - (m + 1) * b + b := by
  set u := a - (m + 1) * b
  have hu : a = u + (m + 1) * b := by simpa [u] using (Nat.sub_add_cancel hle).symm
  have hmb : (m + 1) * b = m * b + b := by ring
  rw [hu, hmb]
  have hcomm : u + (m * b + b) = u + b + m * b := by ring
  rw [hcomm, Nat.add_sub_cancel]

lemma step_identity (a b m : ℕ) (hle : (m + 1) * b ≤ a) :
    a * (a - m * b) = (a + b) * (a - (m + 1) * b) + (m + 1) * b * b := by
  have hprev := sub_split a b m hle
  set u := a - (m + 1) * b
  have hu : a = u + (m + 1) * b := by simpa [u] using (Nat.sub_add_cancel hle).symm
  rw [hprev, hu]
  ring

/-- `(a + b) ^ m * (a - m * b) < a ^ (m + 1)` when `b` is positive and `m * b < a`. -/
lemma add_pow_mul_sub_lt (a b m : ℕ) (hm : 1 ≤ m) (hb : 1 ≤ b) (hbound : m * b < a) :
    (a + b) ^ m * (a - m * b) < a ^ (m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have hb_le : b ≤ a := by omega
      simp only [Nat.zero_add, Nat.one_mul, pow_one]
      rw [diff_mul_sq a b hb_le, pow_two]
      exact Nat.sub_lt (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos hb hb)
    · have hsum : m * b + b = (m + 1) * b := by ring
      have hbound' : m * b < a := by omega
      have ih' := ih hm0 hbound'
      have hle : (m + 1) * b ≤ a := by omega
      have hdiff := step_identity a b m hle
      have hpos : 0 < (m + 1) * b * b := Nat.mul_pos (Nat.mul_pos (by omega) hb) hb
      have hstep : (a + b) * (a - (m + 1) * b) < a * (a - m * b) := by
        have hlt : (a + b) * (a - (m + 1) * b) <
            (a + b) * (a - (m + 1) * b) + (m + 1) * b * b :=
          Nat.lt_add_of_pos_right hpos
        rwa [← hdiff] at hlt
      have hpow_pos : 0 < (a + b) ^ m := pow_pos (by omega) m
      calc
        (a + b) ^ (m + 1) * (a - (m + 1) * b)
            = (a + b) * (a - (m + 1) * b) * (a + b) ^ m := by ring
          _ < a * (a - m * b) * (a + b) ^ m :=
              Nat.mul_lt_mul_of_pos_right hstep hpow_pos
          _ = a * ((a + b) ^ m * (a - m * b)) := by ring
          _ < a * a ^ (m + 1) := Nat.mul_lt_mul_of_pos_left ih' (by omega : 0 < a)
          _ = a ^ ((m + 1) + 1) := by ring

/-- In a gap shorter than `√(2(p + 1))`, the block at the right end is smaller
than the block at the left end. -/
lemma endpoint_pow_lt {p q m : ℕ} (hm : 1 ≤ m) (hfit : 2 * m + 2 ≤ q - p)
    (hgap : (q - p - 2) ^ 2 < 2 * (p + 1)) :
    (q - 1) ^ m < (p + 1) ^ m * (p + m + 1) := by
  set b := q - p - 2
  have hb : 1 ≤ b := by omega
  have hmb : m * b < p + 1 := by
    have hmhalf : m ≤ b / 2 := by omega
    have hmul : m * b ≤ b / 2 * b := Nat.mul_le_mul_right b hmhalf
    have hdiv : b / 2 * b ≤ b ^ 2 / 2 := by
      have h2 : b / 2 * 2 ≤ b := Nat.div_mul_le_self b 2
      have hmul2 : b / 2 * b * 2 ≤ b * b := by
        calc
          b / 2 * b * 2 = b / 2 * 2 * b := by ring
          _ ≤ b * b := Nat.mul_le_mul_right b h2
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by
        simpa [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hmul2)
    have : m * b ≤ b ^ 2 / 2 := le_trans hmul hdiv
    have : b ^ 2 / 2 < p + 1 := by omega
    omega
  have hlt := add_pow_mul_sub_lt (p + 1) b m hm hb hmb
  have hpos : 0 < p + 1 - m * b := by omega
  have hle : (p + 1 + b) ^ m ≤ (p + 1 + b) ^ m * (p + 1 - m * b) :=
    Nat.le_mul_of_pos_right ((p + 1 + b) ^ m) hpos
  have hstrict : (p + 1 + b) ^ m < (p + 1) ^ (m + 1) := lt_of_le_of_lt hle hlt
  have hgrow : (p + 1) ^ (m + 1) < (p + 1) ^ m * (p + m + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) m)
  have hbdef : p + 1 + b = q - 1 := by omega
  calc
    (q - 1) ^ m = (p + 1 + b) ^ m := by rw [hbdef]
    _ < (p + 1) ^ m * (p + m + 1) := lt_trans hstrict hgrow

lemma ascFactorial_mul_pow_le {a b c d : ℕ} :
    ∀ m, (∀ j < m, (b + j) * c ≤ d * (a + j)) →
      b.ascFactorial m * c ^ m ≤ d ^ m * a.ascFactorial m := by
  intro m h
  induction m with
  | zero => simp [ascFactorial_zero]
  | succ m ih =>
    have hlast := h m (lt_succ_self m)
    have ih' := ih (fun j hj => h j (lt_succ_of_lt hj))
    rw [ascFactorial_succ, ascFactorial_succ, pow_succ, pow_succ]
    calc
      (b + m) * b.ascFactorial m * (c ^ m * c)
          = ((b + m) * c) * (b.ascFactorial m * c ^ m) := by ring
        _ ≤ (d * (a + m)) * (d ^ m * a.ascFactorial m) := Nat.mul_le_mul hlast ih'
        _ = (d ^ m * d) * ((a + m) * a.ascFactorial m) := by ring

lemma no_equal_gap_blocks {p q a r b m : ℕ}
    (hm : 1 ≤ m) (hr : m < r) (ha : p < a) (hdisj : a + r ≤ b) (hspan : b + m ≤ q)
    (hgap : (q - p - 2) ^ 2 < 2 * (p + 1)) :
    a.ascFactorial r ≠ b.ascFactorial m := by
  have hfit : 2 * m + 2 ≤ q - p := by omega
  have hpow := endpoint_pow_lt hm hfit hgap
  have hstart : (p + 1).ascFactorial (m + 1) ≤ a.ascFactorial (m + 1) :=
    ascFactorial_le (m + 1) (by omega : p + 1 ≤ a)
  have htail : a.ascFactorial (m + 1) ≤ a.ascFactorial r := by
    have hk : m + 1 ≤ r := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hk
    rw [hk]
    rw [← ascFactorial_mul_ascFactorial a (m + 1) k]
    refine Nat.le_mul_of_pos_right _ ?_
    cases k with
    | zero => simp [ascFactorial_zero]
    | succ k => exact ascFactorial_pos (a + m) _
  have hmin : (p + 1) ^ m * (p + m + 1) ≤ (p + 1).ascFactorial (m + 1) := by
    have hrec : ∀ t, (p + 1) ^ t ≤ (p + 1).ascFactorial t := by
      intro t
      induction t with
      | zero => simp [ascFactorial_zero]
      | succ t ih =>
        calc
          (p + 1) ^ (t + 1) = (p + 1) ^ t * (p + 1) := by rw [pow_succ]
          _ ≤ (p + 1).ascFactorial t * (p + 1 + t) := Nat.mul_le_mul ih (by omega)
          _ = (p + 1).ascFactorial (t + 1) := by rw [ascFactorial_succ, mul_comm]
    have hsplit : (p + 1).ascFactorial (m + 1) = (p + 1).ascFactorial m * (p + m + 1) := by
      rw [← ascFactorial_mul_ascFactorial (p + 1) m 1, ascFactorial_succ, ascFactorial_zero]
      ring
    rw [hsplit]
    exact Nat.mul_le_mul_right _ (hrec m)
  have hleft : (q - 1) ^ m < a.ascFactorial r := by
    exact lt_of_lt_of_le (lt_of_lt_of_le hpow hmin) (le_trans hstart htail)
  have hright : b.ascFactorial m ≤ (q - 1) ^ m := by
    suffices ∀ t, t ≤ m → b.ascFactorial t ≤ (q - 1) ^ t by exact this m le_rfl
    intro t ht
    induction t with
    | zero => simp [ascFactorial_zero]
    | succ t ih =>
      have hfac : b + t ≤ q - 1 := by omega
      calc
        b.ascFactorial (t + 1) = (b + t) * b.ascFactorial t := by rw [ascFactorial_succ]
        _ ≤ (q - 1) * (q - 1) ^ t :=
          Nat.mul_le_mul hfac (ih (le_trans (Nat.le_succ t) ht))
        _ = (q - 1) ^ (t + 1) := by rw [pow_succ, mul_comm]
  intro h
  have : b.ascFactorial m < b.ascFactorial m := by
    calc
      b.ascFactorial m ≤ (q - 1) ^ m := hright
      _ < a.ascFactorial r := hleft
      _ = b.ascFactorial m := h
  exact Nat.lt_irrefl _ this

lemma ascFactorial_strictMono_start {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∀ r, 1 ≤ r → a.ascFactorial r < b.ascFactorial r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r.eq_zero_or_pos with rfl | hr0
    · simp only [ascFactorial_succ, ascFactorial_zero, Nat.mul_one, Nat.add_zero]
      exact hab
    · have ihr := ih (by omega)
      have hpos : 0 < a.ascFactorial r := by
        rw [show a = (a - 1) + 1 by omega]
        exact ascFactorial_pos (a - 1) r
      calc
        a.ascFactorial (r + 1) = (a + r) * a.ascFactorial r := by rw [ascFactorial_succ]
        _ < (b + r) * a.ascFactorial r := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ ≤ (b + r) * b.ascFactorial r := Nat.mul_le_mul_left _ (le_of_lt ihr)
        _ = b.ascFactorial (r + 1) := by rw [ascFactorial_succ]

lemma later_block_shorter {a r b m : ℕ} (ha : 0 < a) (_hm : 1 ≤ m) (hr : 1 ≤ r) (hdisj : a + r ≤ b)
    (he : a.ascFactorial r = b.ascFactorial m) : m < r := by
  by_contra hge
  have hlen : r ≤ m := by omega
  have hgt := ascFactorial_strictMono_start ha (by omega : a < b) r hr
  have htail : b.ascFactorial r ≤ b.ascFactorial m := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlen
    rw [hk]
    rw [← ascFactorial_mul_ascFactorial b r k]
    refine Nat.le_mul_of_pos_right _ ?_
    cases k with
    | zero => simp [ascFactorial_zero]
    | succ k =>
      have hbase : b + r - 1 + 1 = b + r := by omega
      rw [← hbase]
      exact ascFactorial_pos (b + r - 1) (k + 1)
  have : a.ascFactorial r < a.ascFactorial r := by
    calc
      a.ascFactorial r < b.ascFactorial r := hgt
      _ ≤ b.ascFactorial m := htail
      _ = a.ascFactorial r := he.symm
  exact Nat.lt_irrefl _ this

lemma factorial_eq_of_pos {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : i.factorial = j.factorial) :
    i = j := by
  have hnotl : ¬ i < j := by
    intro hlt
    exact ((factorial_lt hi).mpr hlt).ne h
  have hnotr : ¬ j < i := by
    intro hlt
    exact ((factorial_lt hj).mpr hlt).ne h.symm
  omega

/-- Two ordered factorial pairs inside a short prime gap are the same pair. -/
lemma ordered_pairs_eq {p q n i j i' j' : ℕ} (hp : 2 ≤ p) (hshort : (q - p - 2) ^ 2 < 2 * (p + 1))
    (hi : p ≤ i) (hiq : i < q) (hj : p ≤ j) (hjq : j < q) (hij : i ≤ j)
    (hi' : p ≤ i') (hiq' : i' < q) (hj' : p ≤ j') (hjq' : j' < q) (hij' : i' ≤ j')
    (hn : i.factorial * j.factorial = n) (hn' : i'.factorial * j'.factorial = n) :
    i = i' ∧ j = j' := by
  have hprod : i.factorial * j.factorial = i'.factorial * j'.factorial := by rw [hn, hn']
  suffices core :
      ∀ {i j i' j' : ℕ}, p ≤ i → i < q → p ≤ j → j < q → i ≤ j →
        p ≤ i' → i' < q → p ≤ j' → j' < q → i' ≤ j' → i ≤ i' →
        i.factorial * j.factorial = i'.factorial * j'.factorial → i = i' ∧ j = j' by
    rcases le_total i i' with hle | hle
    · exact core hi hiq hj hjq hij hi' hiq' hj' hjq' hij' hle hprod
    · have hswap := core hi' hiq' hj' hjq' hij' hi hiq hj hjq hij hle hprod.symm
      exact ⟨hswap.1.symm, hswap.2.symm⟩
  intro i j i' j' hi hiq hj hjq hij hi' hiq' hj' hjq' hij' hii hprod
  rcases eq_or_lt_of_le hii with rfl | hiilt
  · have hjf : j.factorial = j'.factorial :=
      Nat.mul_left_cancel (factorial_pos i) hprod
    exact ⟨rfl, factorial_eq_of_pos (by omega) (by omega) hjf⟩
  · have hjlt : j' < j := by
      by_contra hge
      have hjle : j ≤ j' := by omega
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · have hif : i.factorial = i'.factorial :=
          Nat.mul_right_cancel (factorial_pos j) hprod
        exact hiilt.ne (factorial_eq_of_pos (by omega) (by omega) hif)
      · have hfac : j'.factorial = j.factorial * (j + 1).ascFactorial (j' - j) := by
          have h := factorial_mul_ascFactorial j (j' - j)
          rw [show j + (j' - j) = j' by omega] at h
          exact h.symm
        have hdiv : i.factorial = i'.factorial * (j + 1).ascFactorial (j' - j) := by
          apply Nat.mul_right_cancel (factorial_pos j)
          calc
            i.factorial * j.factorial = i'.factorial * (j.factorial * (j + 1).ascFactorial (j' - j)) := by
              rw [← hfac, hprod]
            _ = i'.factorial * (j + 1).ascFactorial (j' - j) * j.factorial := by ring
        have hgrow : i'.factorial = i.factorial * (i + 1).ascFactorial (i' - i) := by
          have h := factorial_mul_ascFactorial i (i' - i)
          rw [show i + (i' - i) = i' by omega] at h
          exact h.symm
        rw [hgrow] at hdiv
        have hone : (i + 1).ascFactorial (i' - i) * (j + 1).ascFactorial (j' - j) = 1 := by
          apply Nat.mul_left_cancel (factorial_pos i)
          calc
            i.factorial * ((i + 1).ascFactorial (i' - i) * (j + 1).ascFactorial (j' - j))
                = i.factorial * (i + 1).ascFactorial (i' - i) * (j + 1).ascFactorial (j' - j) := by ring
            _ = i.factorial := by rw [← hdiv]
            _ = i.factorial * 1 := by rw [Nat.mul_one]
        have hge2 : 2 ≤ (i + 1).ascFactorial (i' - i) := by
          cases hsub : i' - i with
          | zero => omega
          | succ k =>
            rw [ascFactorial_succ]
            exact le_trans (by omega : 2 ≤ i + 1 + k)
              (Nat.le_mul_of_pos_right (i + 1 + k) (ascFactorial_pos i k))
        have hposR : 0 < (j + 1).ascFactorial (j' - j) := ascFactorial_pos j (j' - j)
        have : 2 ≤ 1 := by
          calc
            2 ≤ (i + 1).ascFactorial (i' - i) := hge2
            _ ≤ (i + 1).ascFactorial (i' - i) * (j + 1).ascFactorial (j' - j) :=
              Nat.le_mul_of_pos_right _ hposR
            _ = 1 := hone
        omega
    have hm : 1 ≤ j - j' := by omega
    have hr : 1 ≤ i' - i := by omega
    have heq : (i + 1).ascFactorial (i' - i) = (j' + 1).ascFactorial (j - j') := by
      have hL : i'.factorial = i.factorial * (i + 1).ascFactorial (i' - i) := by
        have h := factorial_mul_ascFactorial i (i' - i)
        rw [show i + (i' - i) = i' by omega] at h
        exact h.symm
      have hR : j.factorial = j'.factorial * (j' + 1).ascFactorial (j - j') := by
        have h := factorial_mul_ascFactorial j' (j - j')
        rw [show j' + (j - j') = j by omega] at h
        exact h.symm
      apply Nat.mul_left_cancel (mul_pos (factorial_pos i) (factorial_pos j'))
      calc
        i.factorial * j'.factorial * (i + 1).ascFactorial (i' - i)
            = i.factorial * (i + 1).ascFactorial (i' - i) * j'.factorial := by ring
        _ = i'.factorial * j'.factorial := by rw [← hL]
        _ = i.factorial * j.factorial := by rw [hprod]
        _ = i.factorial * (j'.factorial * (j' + 1).ascFactorial (j - j')) := by rw [hR]
        _ = i.factorial * j'.factorial * (j' + 1).ascFactorial (j - j') := by ring
    have hlen := later_block_shorter (by omega : 0 < i + 1) hm hr
      (by omega : (i + 1) + (i' - i) ≤ j' + 1) heq
    exact (no_equal_gap_blocks hm hlen (by omega : p < i + 1)
      (by omega : (i + 1) + (i' - i) ≤ j' + 1)
      (by omega : (j' + 1) + (j - j') ≤ q) hshort heq).elim

open Finset

lemma index_card_le_two {p q n : ℕ} (hp : 2 ≤ p) (hshort : (q - p - 2) ^ 2 < 2 * (p + 1)) :
    ((Ico p q).filter fun i => ∃ j ∈ Ico p q, i.factorial * j.factorial = n).card ≤ 2 := by
  classical
  let S := (Ico p q).filter fun i => ∃ j ∈ Ico p q, i.factorial * j.factorial = n
  let T := (Ico p q ×ˢ Ico p q).filter fun x : ℕ × ℕ =>
    x.1 ≤ x.2 ∧ x.1.factorial * x.2.factorial = n
  have hT : T.card ≤ 1 := by
    rw [card_le_one_iff]
    intro x y hx hy
    rcases mem_filter.mp hx with ⟨hxI, hxle, hxn⟩
    rcases mem_filter.mp hy with ⟨hyI, hyle, hyn⟩
    rcases mem_product.mp hxI with ⟨hxi, hxj⟩
    rcases mem_product.mp hyI with ⟨hyi, hyj⟩
    have h := ordered_pairs_eq hp hshort
      (mem_Ico.mp hxi).1 (mem_Ico.mp hxi).2 (mem_Ico.mp hxj).1 (mem_Ico.mp hxj).2 hxle
      (mem_Ico.mp hyi).1 (mem_Ico.mp hyi).2 (mem_Ico.mp hyj).1 (mem_Ico.mp hyj).2 hyle
      hxn hyn
    exact Prod.ext h.1 h.2
  change S.card ≤ 2
  rcases T.eq_empty_or_nonempty with hE | hne
  · suffices S = ∅ by simp [this]
    ext i
    refine ⟨?_, by simp⟩
    intro hi
    rcases mem_filter.mp hi with ⟨hiI, j, hjI, hprod⟩
    rcases le_total i j with hij | hji
    · have : (i, j) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hiI, hjI⟩, hij, hprod⟩
      simp [hE] at this
    · have hprod' : j.factorial * i.factorial = n := by rw [Nat.mul_comm, hprod]
      have : (j, i) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hjI, hiI⟩, hji, hprod'⟩
      simp [hE] at this
  · obtain ⟨x, hx⟩ := hne
    have honly : ∀ y ∈ T, y = x := fun y hy => (card_le_one_iff.mp hT) hy hx
    have hS : S ⊆ {x.1, x.2} := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hiI, j, hjI, hprod⟩
      rcases le_total i j with hij | hji
      · have heq : (i, j) = x := honly _ (mem_filter.mpr ⟨mem_product.mpr ⟨hiI, hjI⟩, hij, hprod⟩)
        rw [show i = x.1 from congrArg Prod.fst heq]
        simp
      · have hprod' : j.factorial * i.factorial = n := by rw [Nat.mul_comm, hprod]
        have heq : (j, i) = x :=
          honly _ (mem_filter.mpr ⟨mem_product.mpr ⟨hjI, hiI⟩, hji, hprod'⟩)
        rw [show i = x.2 from congrArg Prod.snd heq]
        simp
    calc
      S.card ≤ ({x.1, x.2} : Finset ℕ).card := card_le_card hS
      _ ≤ 2 := by
        rw [insert_eq]
        exact (card_union_le _ _).trans (by simp)


end GapBlocks

/-- Only one index reaches p. Count distinct large indices that have a positive
    factorial complement, correcting for the second representation of 1. -/
def H1 : Prop := ∀ n p q : ℕ, p.Prime → q.Prime → p ∣ n → ¬q ∣ n →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) → p+2 < q → q ≤ 2*p → ¬p^2 ∣ n →
    ((Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n).card +
      (if ∃ j ∈ Ico p q, Nat.factorial j = n then 1 else 0) ≤ 3

/-- Both indices reach p. It suffices to bound the number of indices in the
    prime gap whose factorial complement is another factorial in the gap. -/
def H2 : Prop := ∀ n p q : ℕ, p.Prime → q.Prime → p ∣ n → ¬q ∣ n →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) → p+6 < q → q ≤ 2*p → p^2 ∣ n →
    2*(p+1) ≤ (q-p-2)^2 →
    ((Ico p q).filter fun i => ∃ j ∈ Ico p q, Nat.factorial i*j.factorial=n).card ≤ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108068.main := by
  classical
  intro h₁ h₂
  refine ⟨⟨720,six_at_720⟩,?_⟩
  rintro x ⟨n,rfl⟩
  by_cases hn : n ≤ 1
  · interval_cases n <;> decide +kernel
  obtain ⟨p,q,hp,hq,hpn,hqn,hpq,hqp,hgap⟩ := window n (by omega)
  by_cases hs : p^2 ∣ n
  · apply (count_large hp hq hqn hqp hs).trans
    by_cases h : p+6 < q
    · by_cases hshort : (q - p - 2) ^ 2 < 2 * (p + 1)
      · exact (index_card_le_two hp.two_le hshort).trans (by omega)
      · exact h₂ n p q hp hq hpn hqn hgap h hqp hs (by omega)
    · apply (card_filter_le _ _).trans
      rw [Nat.card_Ico]
      omega
  · apply (count_one hp hq hpn hqn hs).trans
    suffices h : ((Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n).card +
        (if ∃ j ∈ Ico p q, Nat.factorial j = n then 1 else 0) ≤ 3 by omega
    by_cases h : p+2 < q
    · exact h₁ n p q hp hq hpn hqn hgap h hqp hs
    · have hh := card_filter_le (Ico p q) (fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n)
      rw [Nat.card_Ico] at hh
      split <;> omega

end OMA.R_oeis_a108068_R3
