import OMAReductions.R_oeis_a391205_R1_H1_R1

/-!
# A391205. The first four nonzero digits of an odd counterexample

Suppose m is odd, at least 3, and none of its first fourteen powers has a 7.
If the second nonzero digit (counting from the right, starting at zero) is
at p, a third is needed by position max 5 (3p+1), and a fourth is needed by
max 9 (4p+3). Except for two explicit configurations, the stronger bound
max 10 (3p+2) holds. Both bounds are sharp for the first 7 in powers of a
three-digit suffix, as shown by sharp and sharp_regular.

Write the low part of m as c + 10^p (b + 10^g a). For p up to 8, short_table
checks all relevant gaps. Larger p forces c = 1. We then read blocks of
width p or p-1 in the binomial expansion. Only two three-digit suffixes
can require the fourth block, namely 1 + 2B + 4B² and 1 + 2B + 20B³ for
B = 10^p. In these cases carry_needed also constrains the remaining digits.

The proof of fourth_digit uses none of the extra sieve hypotheses in the
parent. They remain available for both outstanding cases.
-/
namespace OMA.R_oeis_a391205_R1_H1_R1_H2_R2

private lemma digit_eq {x y j i : ℕ} (h : x ≡ y [MOD 10^j]) (hi : i < j) :
    x / 10^i % 10 = y / 10^i % 10 := by
  have e := h.of_dvd (pow_dvd_pow 10 (show i + 1 ≤ j from hi))
  rw [pow_succ] at e
  change x % (10^i * 10) = y % (10^i * 10) at e
  rw [← Nat.mod_mul_right_div_self, e, Nat.mod_mul_right_div_self]

private lemma shift {r x j i : ℕ} (hr : r < 10^j) :
    (r + 10^j * x) / 10^(j+i) % 10 = x / 10^i % 10 := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hr, zero_add]

private lemma suffix (x y j : ℕ) : x + 10^j*y ≡ x [MOD 10^j] := by
  show (x + 10^j*y) % 10^j = x % 10^j
  simp

/- Check the shorter suffix first. The longer one is only needed when the
first witness could be disturbed by the digit at p + g. -/
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private lemma short_table : ∀ p : Fin 9, 0 < p.val →
    ∀ c b : Fin 10, c.val % 2 = 1 → 0 < b.val →
    ∀ g : Fin (max 5 (2*p.val+2)+1), 0 < g.val →
    (∃ k : Fin 15, ∃ i : Fin (p.val+g.val),
      (c.val + 10^p.val*b.val)^k.val / 10^i.val % 10 = 7) ∨
    (g.val < max 5 (2*p.val+2) ∧ ∀ a : Fin 10,
      ∃ k : Fin 15, ∃ i : Fin (max 10 (4*p.val+4)),
      (c.val + 10^p.val*(b.val + 10^g.val*a.val))^k.val / 10^i.val % 10 = 7 ∧
      (i.val < max 11 (3*p.val+3) ∨ (c.val = 1 ∧ b.val = 2 ∧
        ((a.val = 4 ∧ g.val = p.val) ∨ (a.val = 2 ∧ g.val = 2*p.val+1))))) := by
  decide +kernel

private lemma short {a b c p g : ℕ} (ha : g < max 5 (2*p+2) → 0 < a ∧ a < 10)
    (hb : 0 < b) (hb' : b < 10)
    (hc : c < 10) (ho : c % 2 = 1) (hp : 0 < p) (hp' : p < 9) (hg : 0 < g)
    (miss : ∀ k, k ≤ 14 → ∀ i, i < max 10 (4*p+4) →
      (c+10^p*(b+10^g*a))^k / 10^i % 10 = 7 →
      ¬ (i < max 11 (3*p+3) ∨ (c = 1 ∧ b = 2 ∧ ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1))))) : False := by
  let t := min g (max 5 (2*p+2))
  have ht : 0 < t := by unfold t; omega
  have ht' : t < max 5 (2*p+2)+1 := by unfold t; omega
  have h := short_table ⟨p,hp'⟩ hp ⟨c,hc⟩ ⟨b,hb'⟩ ho hb ⟨t,ht'⟩ ht
  rcases h with ⟨k,i,hit⟩ | ⟨hsmall,h⟩
  · have hi : i.val < p+t := i.isLt
    have eq : c+10^p*(b+10^g*a) = c+10^p*b+10^(p+g)*a := by rw [pow_add]; ring
    refine miss k.val (by omega) i.val (by omega) ?_ (Or.inl (by omega))
    rw [eq, digit_eq ((suffix _ _ (p+g)).pow k.val)
      (show i.val < p+g by unfold t at hi; omega)]
    exact hit
  · have et : t = g := by
      change t < max 5 (2*p+2) at hsmall
      unfold t at *
      omega
    change t < max 5 (2*p+2) at hsmall
    obtain ⟨k,i,hit,cond⟩ := h ⟨a,(ha (by omega)).2⟩
    refine miss k.val (by omega) i.val i.isLt ?_ ?_ <;> rw [← et]
    · exact hit
    · exact cond

/-- Collect the first four coefficients before doing any carrying.
This extends the binomial block method of SevenBlock.truncated_binomial.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a391205.R1.H1.R1.H1.lean (via LTS Wiki) -/
private lemma expand (B u v w k : ℕ) : ∃ z : ℕ,
    (1+B*(u+B*(v+B*w)))^k =
    1+B*(k*u+B*((k*v+k.choose 2*u^2)+B*((k*w+k.choose 2*(2*u*v)+k.choose 3*u^3)+
      B*((k.choose 2*(2*u*w+v^2)+k.choose 3*(3*u^2*v)+k.choose 4*u^4)+B*z)))) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z*(1+B*(u+B*(v+B*w))) +
      (k.choose 2*(2*u*w+v^2)+k.choose 3*(3*u^2*v)+k.choose 4*u^4)*(u+B*(v+B*w)) +
      (k*w+k.choose 2*(2*u*v)+k.choose 3*u^3)*(v+B*w) +
      (k*v+k.choose 2*u^2)*w, ?_⟩
    rw [pow_succ, hz, Nat.choose_succ_succ k 3, Nat.choose_succ_succ k 2,
      Nat.choose_succ_succ k 1, Nat.choose_one_right]
    ring

private lemma peel {n d r x : ℕ} (hr : r < 10^d)
    (miss : ∀ i, i < d+n → (r+10^d*x) / 10^i % 10 ≠ 7) :
    ∀ i, i < n → x / 10^i % 10 ≠ 7 := by
  intro i hi
  simpa only [shift hr] using miss (d+i) (by omega)

private lemma blocks {d m u v w k n : ℕ} (hp : 0 < d)
    (eq : m = 1+10^d*(u+10^d*(v+10^d*w)))
    (miss : ∀ i, i < 3*d+n → m^k / 10^i % 10 ≠ 7) :
    let A := k*u
    let C := k*v+k.choose 2*u^2
    let E := k*w+k.choose 2*(2*u*v)+k.choose 3*u^3
    let F := k.choose 2*(2*u*w+v^2)+k.choose 3*(3*u^2*v)+k.choose 4*u^4
    (∀ i, i < d → A / 10^i % 10 ≠ 7) ∧
    (A < 10^d → (∀ i, i < d → C / 10^i % 10 ≠ 7) ∧
    (C < 10^d → (∀ i, i < min d n → E / 10^i % 10 ≠ 7) ∧
    (E < 10^d → ∀ i, i < min d (n-d) → F / 10^i % 10 ≠ 7))) := by
  obtain ⟨z,hz⟩ := expand (10^d) u v w k
  rw [eq, hz, show 3*d+n = d+(d+(d+n)) by omega] at miss
  have h1 := peel (by exact one_lt_pow₀ (by decide) (by omega)) miss
  refine ⟨fun i hi => ?_, fun ha => ?_⟩
  · intro hit
    exact h1 i (by omega) ((digit_eq (suffix _ _ d) hi).trans hit)
  have h2 := peel ha h1
  refine ⟨fun i hi => ?_, fun hc => ?_⟩
  · intro hit
    exact h2 i (by omega) ((digit_eq (suffix _ _ d) hi).trans hit)
  have h3 := peel hc h2
  refine ⟨fun i hi => ?_, fun he => ?_⟩
  · intro hit
    exact h3 i (by omega) ((digit_eq (suffix _ _ d) (show i < d by omega)).trans hit)
  intro i hi hit
  rw [show n = d+(n-d) by omega] at h3
  have h4 := peel he h3
  exact h4 i (by omega) ((digit_eq (suffix _ _ d) (show i < d by omega)).trans hit)

/- For g close to p or 2p, change the block width to p-1. Thus the
leading digit can be absorbed in the second or third coefficient. -/
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private lemma near_table : ∀ a : Fin 10, 0 < a.val →
    ∀ b : Fin 5, b.val = 2 ∨ b.val = 4 → ∀ r : Fin 4, ∀ e : Bool,
    let u := 10*b.val
    let v := if e then a.val*10^r.val else 0
    let w := if e then 0 else a.val*10^(r.val+1)
    ∃ k : Fin 15,
    let C := k.val*v+k.val.choose 2*u^2
    let E := k.val*w+k.val.choose 2*(2*u*v)+k.val.choose 3*u^3
    let F := k.val.choose 2*(2*u*w+v^2)+k.val.choose 3*(3*u^2*v)+k.val.choose 4*u^4
    (∃ i : Fin 8, C / 10^i.val % 10 = 7) ∨
    (C < 10^8 ∧ ((∃ i : Fin 6, E / 10^i.val % 10 = 7) ∨
      (E < 10^8 ∧ b.val = 2 ∧
        ((e = true ∧ a.val = 4 ∧ r.val = 2) ∨ (e = false ∧ a.val = 2 ∧ r.val = 3)) ∧ ∃ i : Fin 8, F / 10^i.val % 10 = 7))) := by
  decide +kernel

private lemma near {a b d m r n : ℕ} (e : Bool) (ha : 0 < a) (ha' : a < 10)
    (hb : b = 2 ∨ b = 4) (hd : 8 ≤ d) (hr : r < 4)
    (hn : 6 ≤ n)
    (hx : b = 2 → (if e then a = 4 ∧ r = 2 else a = 2 ∧ r = 3) → d+8 ≤ n)
    (eq : m = 1+10^d*(10*b+10^d*((if e then a*10^r else 0)+
      10^d*(if e then 0 else a*10^(r+1)))))
    (miss : ∀ k, k ≤ 14 → ∀ i, i < 3*d+n → m^k / 10^i % 10 ≠ 7) : False := by
  obtain ⟨k,hk⟩ := near_table ⟨a,ha'⟩ ha ⟨b,by omega⟩ hb ⟨r,hr⟩ e
  have large : 10^8 ≤ (10:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
  have small : k.val*(10*b) < 10^d := by rcases hb with rfl|rfl <;> omega
  have h := (blocks (by omega) eq (miss k.val (by omega))).2 small
  rcases hk with ⟨i,hit⟩|⟨hc,⟨i,hit⟩|⟨he,hb2,hx',i,hit⟩⟩
  · exact h.1 i.val (by omega) hit
  · exact (h.2 (hc.trans_le large)).1 i.val (by omega) hit
  · have := hx hb2 (by cases e <;> simpa using hx')
    exact (h.2 (hc.trans_le large)).2 (he.trans_le large) i.val (by omega) hit

private lemma units_table : ∀ c : Fin 10, c.val % 2 = 1 →
    c.val = 1 ∨ ∃ k : Fin 15, ∃ i : Fin 5, c.val^k.val / 10^i.val % 10 = 7 := by
  decide +kernel

private lemma middle_table : ∀ b : Fin 10, 0 < b.val →
    (b.val = 2 ∨ b.val = 4) ∨ ∃ k : Fin 15, ∃ i : Fin 2, k.val*b.val / 10^i.val % 10 = 7 := by
  decide +kernel

private lemma cross_table : ∀ a : Fin 10, 0 < a.val →
    ∃ k : Fin 15, ∃ i : Fin 3,
      k.val*a.val / 10^i.val % 10 = 7 ∨
      k.val.choose 2*(4*a.val) / 10^i.val % 10 = 7 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma adjacent_table : ∀ a b : Fin 10, 0 < a.val → 0 < b.val →
    ∀ g : Fin 3, 0 < g.val →
    let t := b.val+10^g.val*a.val
    ∃ k : Fin 15, ∃ i : Fin 8,
      k.val*t / 10^i.val % 10 = 7 ∨
      k.val.choose 2*t^2 / 10^i.val % 10 = 7 := by
  decide +kernel

/-- If the high digit starts sufficiently far into a higher block, the
tens place of the quadratic or cubic term in the ninth power survives. -/
private lemma above {b p v w : ℕ} (hp : 9 ≤ p) (hb : b = 2 ∨ b = 4)
    (hv : 100*v ≤ 10^p) (dv : 100 ∣ v) (dw : 100 ∣ w)
    (miss : ∀ i, i < 3*p+3 → (1+10^p*(b+10^p*(v+10^p*w)))^9 / 10^i % 10 ≠ 7) :
    False := by
  have large : 10^9 ≤ (10:ℕ)^p := Nat.pow_le_pow_right (by decide) hp
  have h := blocks (d := p) (n := 3) (u := b) (v := v) (w := w)
    (by omega) rfl miss
  rw [show Nat.choose 9 2 = 36 by decide, show Nat.choose 9 3 = 84 by decide] at h
  obtain ⟨x, rfl⟩ := dv
  obtain ⟨y, rfl⟩ := dw
  rcases hb with rfl|rfl
  · have hh := ((h.2 (by omega)).2 (by omega)).1 1 (by omega)
    norm_num at hh
    omega
  · have hh := (h.2 (by omega)).1 1 (by omega)
    norm_num at hh
    omega

/-- The gap g leaves three free places inside the first block. The linear
coefficient detects most high digits. The cross term detects the others. -/
private lemma below {a b p g : ℕ} (ha : 0 < a) (ha' : a < 10)
    (hb : b = 2 ∨ b = 4) (hp : 9 ≤ p) (hg : 3 ≤ g) (hgp : g+3 ≤ p)
    (miss : ∀ k, k ≤ 14 → ∀ i, i < 3*p+3 →
      (1+10^p*(b+10^g*a))^k / 10^i % 10 ≠ 7) : False := by
  let t := b+10^g*a
  have small : 1000 ≤ (10:ℕ)^g := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hg
  have big : 10^g*1000 ≤ (10:ℕ)^p := by
    rw [show (1000:ℕ) = 10^3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hgp
  have h (k : ℕ) (hk : k ≤ 14) := blocks (d := p) (n := 3) (u := t) (v := 0) (w := 0)
    (by omega) (by simp [t]) (miss k hk)
  simp only [mul_zero, zero_add, add_zero] at h
  have ht (k : ℕ) (hk : k ≤ 14) : k*t < 10^p := by
    have h1 := Nat.mul_le_mul_left ((10:ℕ)^g) ha'.le
    have h2 := Nat.mul_le_mul_right t hk
    unfold t at *
    omega
  rcases hb with rfl | rfl
  · obtain ⟨k,i,hit⟩ := cross_table ⟨a,ha'⟩ ha
    have hk : k.val ≤ 14 := by omega
    have hi : g+i.val < p := by omega
    have hk2 : k.val.choose 2 ≤ 91 := by
      exact (Nat.choose_le_choose 2 hk).trans (by decide)
    rcases hit with hit|hit
    · apply (h _ hk).1 (g+i.val) hi
      rw [show k.val*t = k.val*2+10^g*(k.val*a) by unfold t; ring,
        shift (by omega : k.val*2 < 10^g)]
      exact hit
    · apply ((h _ hk).2 (ht _ hk)).1 (g+i.val) hi
      rw [show k.val.choose 2*t^2 = k.val.choose 2*4+
          10^g*(k.val.choose 2*(4*a)+10^g*(k.val.choose 2*a^2)) by unfold t; ring,
        shift (by omega : k.val.choose 2*4 < 10^g),
        digit_eq (suffix _ _ g) (show i.val < g by omega)]
      exact hit
  · apply ((h 9 (by decide)).2 (ht 9 (by decide))).1 1 (by omega)
    unfold t
    rw [digit_eq (((suffix 4 a g).pow 2).mul_left (Nat.choose 9 2)) (show 1 < g by omega)]
    decide

/-- Separate the two overlap regions around p and 2p from the intervals
where the ninth power or the quadratic cross term already suffices. -/
private lemma wide {a b p g : ℕ} (ha : g < max 5 (2*p+2) → 0 < a ∧ a < 10)
    (hb : 0 < b) (hb' : b < 10) (hp : 9 ≤ p) (hg : 0 < g)
    {L : ℕ} (hL : 3*p+3 ≤ L)
    (hx : b = 2 → ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1)) → 4*p+4 ≤ L)
    (avoid : ∀ k, k ≤ 14 → ∀ i, i < L →
      (1+10^p*(b+10^g*a))^k / 10^i % 10 ≠ 7) : False := by
  have miss : ∀ k, k ≤ 14 → ∀ i, i < 3*p+3 →
      (1+10^p*(b+10^g*a))^k / 10^i % 10 ≠ 7 := fun k hk i hi => avoid k hk i (by omega)
  let t := b+10^g*a
  have large : 10^9 ≤ (10:ℕ)^p := Nat.pow_le_pow_right (by decide) hp
  have h (k : ℕ) (hk : k ≤ 14) := blocks (d := p) (n := 3) (u := t) (v := 0) (w := 0)
    (by omega) (by simp [t]) (miss k hk)
  simp only [mul_zero, zero_add, add_zero] at h
  by_cases hg3 : g < 3
  · obtain ⟨ha0,ha1⟩ := ha (by omega)
    obtain ⟨k,i,hit⟩ := adjacent_table ⟨a,ha1⟩ ⟨b,hb'⟩ ha0 hb ⟨g,hg3⟩ hg
    have hk : k.val ≤ 14 := by omega
    have ht : t < 1000 := by unfold t; interval_cases g <;> norm_num <;> omega
    have hkt := Nat.mul_le_mul_right t hk
    rcases hit with hit|hit
    · exact (h _ hk).1 i.val (by omega) hit
    · exact ((h _ hk).2 (by omega)).1 i.val (by omega) hit
  have hb24 : b = 2 ∨ b = 4 := by
    rcases middle_table ⟨b,hb'⟩ hb with h'|⟨k,i,hit⟩
    · exact h'
    · exfalso
      exact (h k.val (by omega)).1 i.val (by omega)
        ((digit_eq ((suffix b a g).mul_left k.val) (by omega : i.val < g)).trans hit)
  by_cases far : 2*p+2 ≤ g
  · have eq : b+10^g*a = b+10^p*(0+10^p*(10^(g-2*p)*a)) := by
      conv => lhs; rw [show g = p+(p+(g-2*p)) by omega, pow_add, pow_add]
      ring
    rw [eq] at miss
    exact above hp hb24 (by simp) (dvd_zero _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 10 (show 2 ≤ g-2*p by omega)) a) (miss 9 (by decide))
  obtain ⟨ha0,ha1⟩ := ha (by omega)
  by_cases lo : g+3 ≤ p
  · exact below ha0 ha1 hb24 hp (by omega) lo miss
  by_cases mid : p+2 ≤ g ∧ g+3 ≤ 2*p
  · have eq : b+10^g*a = b+10^p*(10^(g-p)*a+10^p*0) := by
      conv => lhs; rw [show g = p+(g-p) by omega, pow_add]
      ring
    rw [eq] at miss
    refine above hp hb24 ?_ (dvd_mul_of_dvd_left
      (pow_dvd_pow 10 (show 2 ≤ g-p by omega)) a) (dvd_zero _) (miss 9 (by decide))
    have hpow : 10^(g-p)*1000 ≤ (10:ℕ)^p := by
      rw [show (1000:ℕ) = 10^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_left ((10:ℕ)^(g-p)) ha1.le
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have miss' : ∀ k, k ≤ 14 → ∀ i, i < 3*d+(L-3*d) →
      (1+10^(d+1)*(b+10^g*a))^k / 10^i % 10 ≠ 7 :=
    fun k hk i hi => avoid k hk i (by omega)
  by_cases le : g ≤ d+2
  · refine near (r := g+1-d) true ha0 ha1 hb24 (by omega) (by omega) (by omega)
      (fun he he' => by simp at he'; have := hx he (by omega); omega) ?_ miss'
    simp only [if_true, mul_zero, add_zero]
    have eq : (10:ℕ)^g*10 = 10^d*10^(g+1-d) := by
      rw [← pow_succ, ← pow_add, show d+(g+1-d) = g+1 by omega]
    rw [pow_succ, show 10^d*(10*b+10^d*(a*10^(g+1-d))) =
        10^d*(10*b+a*(10^d*10^(g+1-d))) by ring, ← eq]
    ring
  · refine near (r := g-2*d) false ha0 ha1 hb24 (by omega) (by omega) (by omega)
      (fun he he' => by simp at he'; have := hx he (by omega); omega) ?_ miss'
    simp only [Bool.false_eq_true, if_false, zero_add]
    conv => lhs; rw [show g = d+(d+(g-2*d)) by omega, pow_succ, pow_add, pow_add]
    rw [pow_succ]
    ring

/-- If the high digit is sufficiently distant it may even be replaced by an
arbitrary natural number. This gives a bound for the third digit as well. -/
theorem sparse_hit {a b c p g : ℕ}
    (ha : g < max 5 (2*p+2) → 0 < a ∧ a < 10)
    (hb : 0 < b) (hb' : b < 10) (hc : c < 10) (ho : c % 2 = 1)
    (hp : 0 < p) (hg : 0 < g) :
    ∃ k, k ≤ 14 ∧ ∃ i, i < max 10 (4*p+4) ∧
      (c+10^p*(b+10^g*a))^k / 10^i % 10 = 7 ∧
      (i < max 11 (3*p+3) ∨ (c = 1 ∧ b = 2 ∧ ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1)))) := by
  by_contra hh
  have miss : ∀ k, k ≤ 14 → ∀ i, i < max 10 (4*p+4) →
      (c+10^p*(b+10^g*a))^k / 10^i % 10 = 7 →
      ¬ (i < max 11 (3*p+3) ∨ (c = 1 ∧ b = 2 ∧ ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1)))) :=
    fun k hk i hi e t => hh ⟨k,hk,i,hi,e,t⟩
  by_cases hp9 : p < 9
  · exact short ha hb hb' hc ho hp hp9 hg miss
  rcases units_table ⟨c,hc⟩ ho with h|⟨k,i,hit⟩
  · change c = 1 at h
    subst c
    by_cases ex : b = 2 ∧ ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1))
    · exact wide (L := 4*p+4) ha hb hb' (by omega) hg (by omega) (by intros; omega)
        (fun k hk i hi e => miss k hk i (by omega) e (Or.inr ⟨rfl,ex⟩))
    · exact wide (L := 3*p+3) ha hb hb' (by omega) hg (by omega)
        (fun h₁ h₂ => (ex ⟨h₁,h₂⟩).elim)
        (fun k hk i hi e => miss k hk i (by omega) e (Or.inl (by omega)))
  · exact miss k.val (by omega) i.val (by omega)
      ((digit_eq ((suffix c _ p).pow k.val) (by omega : i.val < p)).trans hit) (Or.inl (by omega))

/-- Take the first nonzero digit after the units digit. -/
private lemma split_digits {m : ℕ} (hm : 10 ≤ m) :
    ∃ p t : ℕ, 0 < p ∧ t % 10 ≠ 0 ∧ m = m%10+10^p*t := by
  obtain ⟨p,t,ht,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (by omega : m/10 ≠ 0) 10 (by decide)
  refine ⟨p+1,t,by omega, fun e => ht (Nat.dvd_of_mod_eq_zero e), ?_⟩
  conv => lhs; rw [← Nat.mod_add_div m 10, h]
  rw [pow_succ']
  ring

/-- The fourth digit is needed before the first seven of the three-digit
suffix can survive unchanged. Here d comprises all digits from there up. -/
theorem fourth_digit {m : ℕ} (hm : 3 ≤ m) (ho : m%2 = 1)
    (miss : ∀ k, k ≤ 14 → 7 ∉ Nat.digits 10 (m^k)) :
    ∃ c b a d p g r : ℕ, c < 10 ∧ c%2 = 1 ∧ 0 < b ∧ b < 10 ∧
      0 < a ∧ a < 10 ∧ d%10 ≠ 0 ∧ 0 < p ∧ 0 < g ∧ 0 < r ∧
      g < max 5 (2*p+2) ∧ p+g+r < max 10 (4*p+4) ∧
      (p+g+r < max 11 (3*p+3) ∨ (c = 1 ∧ b = 2 ∧ ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1)))) ∧
      m = c+10^p*(b+10^g*(a+10^r*d)) := by
  have nohit (k : ℕ) (hk : k ≤ 14) (i : ℕ) : m^k / 10^i % 10 ≠ 7 :=
    fun e => miss k hk (OMA.R_oeis_a391205_R1.mem7 i _ e)
  have hm10 : 10 ≤ m := by
    by_contra! h
    rcases units_table ⟨m,h⟩ ho with h'|⟨k,i,hit⟩
    · change m = 1 at h'
      omega
    · exact nohit k.val (by omega) i.val hit
  obtain ⟨p,t,hp,ht,em⟩ := split_digits hm10
  have hc : m%10 < 10 := by omega
  have he : m%10%2 = 1 := by omega
  have ht10 : 10 ≤ t := by
    by_contra! h
    obtain ⟨k,hk,i,_,hit,_⟩ := sparse_hit (a := 0) (g := max 5 (2*p+2))
      (by omega) (by omega : 0 < t) h hc he hp (by omega)
    simp only [mul_zero,add_zero,← em] at hit
    exact nohit k hk i hit
  obtain ⟨g,u,hg,hu,et⟩ := split_digits ht10
  have hb : 0 < t%10 := by omega
  have hb' : t%10 < 10 := by omega
  have em' : m = m%10+10^p*(t%10+10^g*u) := em.trans (by rw [← et])
  have pair : g < max 5 (2*p+2) ∧ 10 ≤ u := by
    by_contra h
    obtain ⟨k,hk,i,_,hit,_⟩ := sparse_hit (a := u) (by omega) hb hb' hc he hp hg
    rw [← em'] at hit
    exact nohit k hk i hit
  obtain ⟨r,d,hr,hd,eu⟩ := split_digits pair.2
  have full : m = m%10+10^p*(t%10+10^g*(u%10+10^r*d)) := em'.trans (by rw [← eu])
  refine ⟨m%10,t%10,u%10,d,p,g,r,hc,he,hb,hb',by omega,by omega,hd,hp,hg,hr,
    pair.1,?_⟩
  obtain ⟨k,hk,i,hi,hit,hbound⟩ := sparse_hit (a := u%10) (by omega) hb hb' hc he hp hg
  have eq : m = m%10+10^p*(t%10+10^g*(u%10))+10^(p+g+r)*d := by
    refine full.trans ?_
    rw [pow_add,pow_add]
    ring
  have hh : p+g+r ≤ i := by
    by_contra! h
    apply nohit k hk i
    conv => lhs; rw [eq]
    exact (digit_eq ((suffix _ d (p+g+r)).pow k) h).trans hit
  exact ⟨hh.trans_lt hi,hbound.imp_left (fun h => hh.trans_lt h),full⟩

/- The width 4p+4 cannot in general be shortened, even by one decimal
place. The family with a digit 2 at p and another at 3p+1 attains both
extreme bounds on nonzero digit positions. -/
private lemma clean_block {p r x i n : ℕ} (hr : r < 10^p) (hi : i < p+n)
    (lo : ∀ j, j < 4 → r / 10^j % 10 ≠ 7) (hs : r < 10^4)
    (up : ∀ j, j < n → x / 10^j % 10 ≠ 7) :
    (r+10^p*x) / 10^i % 10 ≠ 7 := by
  by_cases h : i < p
  · rw [digit_eq (suffix r x p) h]
    by_cases h4 : i < 4
    · exact lo i h4
    have le : (10:ℕ)^4 ≤ 10^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (hs.trans_le le)]
    decide
  · rw [show i = p+(i-p) by omega, shift hr]
    exact up _ (by omega)

private lemma tight_table : ∀ k : Fin 15,
    let A := k.val*2
    let C := k.val.choose 2*4
    let E := k.val*20+k.val.choose 3*8
    let F := k.val.choose 2*80+k.val.choose 4*16
    A < 10^4 ∧ C < 10^4 ∧ E < 10^4 ∧
    (∀ i : Fin 4, A / 10^i.val % 10 ≠ 7) ∧
    (∀ i : Fin 4, C / 10^i.val % 10 ≠ 7) ∧
    (∀ i : Fin 4, E / 10^i.val % 10 ≠ 7) ∧
    (∀ i : Fin 3, F / 10^i.val % 10 ≠ 7) := by decide +kernel

/-- A three-digit suffix requiring the full fourth-block bound. -/
theorem sharp {p k i : ℕ} (hp : 4 ≤ p) (hk : k ≤ 14) (hi : i < 4*p+3) :
    (1+10^p*(2+10^(2*p+1)*2))^k / 10^i % 10 ≠ 7 := by
  have large : (10:ℕ)^4 ≤ 10^p := Nat.pow_le_pow_right (by decide) hp
  obtain ⟨z,hz⟩ := expand (10^p) 2 0 20 k
  norm_num at hz
  obtain ⟨sa,sc,se,ha,hc,he,hf⟩ := tight_table ⟨k,by omega⟩
  rw [show 1+10^p*(2+10^(2*p+1)*2) = 1+10^p*(2+10^p*(10^p*20)) by
    rw [pow_succ, two_mul, pow_add]; ring, hz]
  refine clean_block (n := p+(p+(p+3))) (by omega) (by omega) ?_ (by decide) ?_
  · intro j hj
    interval_cases j <;> decide
  intro j hj
  refine clean_block (n := p+(p+3)) (sa.trans_le large) hj
    (fun s hs => ha ⟨s,hs⟩) sa ?_
  intro l hl
  refine clean_block (n := p+3) (sc.trans_le large) hl
    (fun s hs => hc ⟨s,hs⟩) sc ?_
  intro u hu
  refine clean_block (n := 3) (se.trans_le large) hu
    (fun s hs => he ⟨s,hs⟩) se ?_
  intro v hv
  rw [digit_eq (suffix _ _ p) (show v < p by omega)]
  exact hf ⟨v,hv⟩

/-- Changing the high digit from 2 to 8 instead attains the ordinary
bound, outside both exceptional families. -/
theorem sharp_regular {p k i : ℕ} (hp : 4 ≤ p) (hk : k ≤ 14) (hi : i < 3*p+2) :
    (1+10^p*(2+10^(2*p+1)*8))^k / 10^i % 10 ≠ 7 := by
  have large : (10:ℕ)^4 ≤ 10^p := Nat.pow_le_pow_right (by decide) hp
  obtain ⟨z,hz⟩ := expand (10^p) 2 0 80 k
  norm_num at hz
  obtain ⟨sa,sc,_,ha,hc,_,_⟩ := tight_table ⟨k,by omega⟩
  rw [show 1+10^p*(2+10^(2*p+1)*8) = 1+10^p*(2+10^p*(10^p*80)) by
    rw [pow_succ, two_mul, pow_add]; ring, hz]
  refine clean_block (n := p+(p+2)) (by omega) (by omega) ?_ (by decide) ?_
  · intro j hj
    interval_cases j <;> decide
  intro j hj
  refine clean_block (n := p+2) (sa.trans_le large) hj
    (fun s hs => ha ⟨s,hs⟩) sa ?_
  intro l hl
  refine clean_block (n := 2) (sc.trans_le large) hl
    (fun s hs => hc ⟨s,hs⟩) sc ?_
  intro v hv
  rw [digit_eq (suffix _ _ p) (show v < p by omega)]
  have he : ∀ t : Fin 15, ∀ j : Fin 2,
      (t.val*80+t.val.choose 3*8) / 10^j.val % 10 ≠ 7 := by decide +kernel
  exact he ⟨k,by omega⟩ ⟨v,hv⟩

/-- For either exceptional suffix, a sufficiently late fourth digit requires
a carry into the fourth block. Higher digits beyond that block are irrelevant. -/
private lemma carry_needed {p m v w s d : ℕ} (hp : 4 ≤ p) (hs : 3*p+4 ≤ s)
    (pairs : (v = 4 ∧ w = 0) ∨ (v = 0 ∧ w = 20))
    (eq : m = 1+10^p*(2+10^p*(v+10^p*w))+10^s*d)
    (miss : ∀ k, k ≤ 14 → 7 ∉ Nat.digits 10 (m^k)) :
    10^p < 100*((10^(s-3*p)*d) % 10^(p+4)) := by
  let x := 10^(s-3*p)*d
  let z := x % 10^(p+4)
  let y := 1+10^p*(2+10^p*(v+10^p*(w+z)))
  have split : m = y + 10^(4*p+4)*(x/10^(p+4)) := by
    have e : (10:ℕ)^s*d = 10^(3*p)*(z+10^(p+4)*(x/10^(p+4))) := by
      unfold z
      rw [Nat.mod_add_div]
      unfold x
      rw [← mul_assoc, ← pow_add, show 3*p+(s-3*p) = s by omega]
    rw [eq,e,show 4*p+4 = 3*p+(p+4) by omega,pow_add,
      show 3*p = p+(p+p) by omega,pow_add,pow_add]
    unfold y
    ring
  have no (k : ℕ) (hk : k ≤ 14) (i : ℕ) (hi : i < 4*p+4) :
      y^k / 10^i % 10 ≠ 7 := by
    intro hit
    apply miss k hk
    apply OMA.R_oeis_a391205_R1.mem7 i
    rw [split, digit_eq ((suffix _ _ (4*p+4)).pow k) hi]
    exact hit
  have h (k : ℕ) (hk : k ≤ 14) :=
    blocks (d := p) (n := p+4) (u := 2) (v := v) (w := w+z)
      (by omega) rfl (fun i (hi : i < 3*p+(p+4)) => no k hk i (by omega))
  have hz : 10000 ∣ z := by
    apply Nat.dvd_mod_iff (pow_dvd_pow 10 (show 4 ≤ p+4 by omega)) |>.mpr
    exact dvd_mul_of_dvd_left (pow_dvd_pow 10 (show 4 ≤ s-3*p by omega)) d
  change 10^p < 100*z
  by_contra! small
  have large : 10^4 ≤ (10:ℕ)^p := Nat.pow_le_pow_right (by decide) hp
  obtain ⟨u,hu⟩ := hz
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh := h 7 (by decide)
    norm_num [Nat.choose] at hh
    have hit := (((hh.2 (by omega)).2 (by omega)).2 (by omega)) 1 (by omega)
    omega
  · have hh := h 13 (by decide)
    norm_num [Nat.choose] at hh
    have hit := (((hh.2 (by omega)).2 (by omega)).2 (by omega)) 3 (by omega)
    omega

/-- Exactly four nonzero digits. For each p this is a finite problem. -/
def H1 : Prop := ∀ m c b a d p g r : ℕ,
    c < 10 → c%2 = 1 → 0 < b → b < 10 → 0 < a → a < 10 → 0 < d → d < 10 →
    0 < p → 0 < g → 0 < r → g < max 5 (2*p+2) → p+g+r < max 10 (4*p+4) →
    (p+g+r < max 11 (3*p+3) ∨ (c = 1 ∧ b = 2 ∧ ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1)))) →
    (p+g+r ≤ 3*p+3 ∨ 4*p ≤ p+g+r+2) →
    m = c+10^p*(b+10^g*(a+10^r*d)) →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m ^ k / 10 ^ i % 10 ≠ 7) →
    (∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 → m = 1 + 10 ^ j * t →
      (t % 100 ∈ ({2, 4, 28, 32, 65, 66} : Finset ℕ)) ∧ 10 ^ j ≤ 78*t^2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

/-- At least five nonzero digits, with the same bounds on the first gaps. -/
def H2 : Prop := ∀ m c b a d p g r : ℕ,
    c < 10 → c%2 = 1 → 0 < b → b < 10 → 0 < a → a < 10 → 10 ≤ d → d%10 ≠ 0 →
    0 < p → 0 < g → 0 < r → g < max 5 (2*p+2) → p+g+r < max 10 (4*p+4) →
    (p+g+r < max 11 (3*p+3) ∨ (c = 1 ∧ b = 2 ∧ ((a = 4 ∧ g = p) ∨ (a = 2 ∧ g = 2*p+1)))) →
    (4 ≤ p → 3*p+4 ≤ p+g+r → 10^p < 100*((10^(p+g+r-3*p)*d) % 10^(p+4))) →
    m = c+10^p*(b+10^g*(a+10^r*d)) →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m ^ k / 10 ^ i % 10 ≠ 7) →
    (∀ t j : ℕ, 2 ≤ j → t % 10 ≠ 0 → m = 1 + 10 ^ j * t →
      (t % 100 ∈ ({2, 4, 28, 32, 65, 66} : Finset ℕ)) ∧ 10 ^ j ≤ 78*t^2) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H1_R1.H2 := by
  intro four more m hm _ ho low cut
  by_contra miss
  obtain ⟨c,b,a,d,p,g,r,hc,hco,hb,hb',ha,ha',hd,hp,hg,hr,hg',hr',shape,eq⟩ :=
    fourth_digit hm ho (fun k hk e => miss ⟨k,hk,e⟩)
  have carry (hp4 : 4 ≤ p) (late : 3*p+4 ≤ p+g+r) :
      10^p < 100*((10^(p+g+r-3*p)*d) % 10^(p+4)) := by
    have avoid : ∀ k, k ≤ 14 → 7 ∉ Nat.digits 10 (m^k) :=
      fun k hk e => miss ⟨k,hk,e⟩
    rcases shape with h|⟨rfl,rfl,⟨rfl,hg₁⟩|⟨rfl,hg₂⟩⟩
    · omega
    · refine carry_needed (v := 4) (w := 0) hp4 late (Or.inl ⟨rfl,rfl⟩) ?_ avoid
      rw [eq,hg₁,pow_add,pow_add]
      ring
    · refine carry_needed (v := 0) (w := 20) hp4 late (Or.inr ⟨rfl,rfl⟩) ?_ avoid
      rw [eq,hg₂,two_mul]
      simp only [pow_add,pow_one]
      ring
  apply miss
  by_cases small : d < 10
  · have gap : p+g+r ≤ 3*p+3 ∨ 4*p ≤ p+g+r+2 := by
      by_contra! h
      have hh := carry (by omega) (by omega)
      have hh' := Nat.mod_le (10^(p+g+r-3*p)*d) (10^(p+4))
      have mul := Nat.mul_le_mul_left ((10:ℕ)^(p+g+r-3*p)) small.le
      have bound : 10^(p+g+r-3*p)*1000 ≤ (10:ℕ)^p := by
        rw [show (1000:ℕ) = 10^3 by decide, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact four m c b a d p g r hc hco hb hb' ha ha' (by omega) small hp hg hr hg' hr' shape gap eq low cut
  · exact more m c b a d p g r hc hco hb hb' ha ha' (by omega) hd hp hg hr hg' hr' shape carry eq low cut

end OMA.R_oeis_a391205_R1_H1_R1_H2_R2
