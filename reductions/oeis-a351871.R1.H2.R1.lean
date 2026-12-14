import OMAReductions.R_oeis_a351871_R1

/-!
# Integral rigidity for a periodic divisor word

When a positive periodic word `g` has a nonunit letter, every integer
solution of `g n * u (n+2) = u n + u (n+1)` is periodic of period `2*p`.
In particular, on an A351871 tail with this gcd word the displacement over
one lap is periodic: each phase of the orbit is an arithmetic progression
when viewed every `2*p` steps. No size bound on the entries or the word is used.
The final converse verifies that the affine certificate is exact: its finite
gcd tests suffice on every lap. This reduces, but does not prove, the mixed
branch of Gerbicz's conjecture (OEIS A351871).

Credit: @istamenkovic.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1

open OMA.S_oeis_a351871

/-- In the mixed class, the sequence of adjacent gcds is eventually periodic.
Only the gcds, not the entries or pairs themselves, are being compared. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → ¬ (Odd x ∧ Odd y) →
  let g := fun n => (term x y n).gcd (term x y (n+1))
  ∃ N p : ℕ, 0 < p ∧ ∀ n, g (N+(n+p)) = g (N+n)

/-- No finite arithmetic-ray certificate drifts at its first phase. Here
`b i` is the entry at phase `i` and `v i` its increment per lap. Only indices
through `P+1` and finitely many test values of `k` are used. The two overlap
entries implement wraparound without modular indexing. -/
def H2 : Prop := ∀ (P : ℕ) (b v : ℕ → ℕ), 0 < P →
  (∀ i ≤ P+1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
  b P = b 0 + v 0 → b (P+1) = b 1 + v 1 → v P = v 0 → v (P+1) = v 1 →
  (∀ i < P, let g := (b i).gcd (b (i+1))
    g * b (i+2) = g^2 + b i + b (i+1) ∧ g * v (i+2) = v i + v (i+1) ∧
    ∀ k ≤ 1 + ((b i : ℤ)*v (i+1) - (b (i+1) : ℤ)*v i).natAbs,
      (b i + k*v i).gcd (b (i+1) + k*v (i+1)) = g) → v 0 = 0

theorem plateau (f : ℕ → ℕ) (h : Antitone f) : ∃ i, ∀ j ≥ i, f j = f i := by
  classical
  have found : ∃ m, ∃ i, f i = m := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec found
  exact ⟨i, fun j hj => le_antisymm (h hj) (hi ▸ Nat.find_min' found ⟨j,rfl⟩)⟩

/-- Parallel integer vectors of equal content differ by a sign. -/
private theorem parallel_sign {a b c d : ℤ} (h : a*d = b*c)
    (hc : Int.gcd a b = Int.gcd c d) :
    ∃ k : ℤ, k*k = 1 ∧ c = k*a ∧ d = k*b := by
  by_cases hz : Int.gcd a b = 0
  · obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp hz
    obtain ⟨hc',hd⟩ := Int.gcd_eq_zero_iff.mp (hc ▸ hz)
    exact ⟨1, rfl, by simp [ha,hc'], by simp [hb,hd]⟩
  let s := Int.gcdA a b
  let t := Int.gcdB a b
  have bez : (Int.gcd a b : ℤ) = a*s+b*t := Int.gcd_eq_gcd_ab a b
  have hc' : (Int.gcd a b : ℤ) ∣ c := hc ▸ Int.gcd_dvd_left c d
  have hd' : (Int.gcd a b : ℤ) ∣ d := hc ▸ Int.gcd_dvd_right c d
  obtain ⟨k,hk⟩ := dvd_add (dvd_mul_of_dvd_left hc' s) (dvd_mul_of_dvd_left hd' t)
  have hn : (Int.gcd a b : ℤ) ≠ 0 := by exact_mod_cast hz
  have h₁ : c = k*a := by
    apply mul_left_cancel₀ hn
    linear_combination c*bez + a*hk - t*h
  have h₂ : d = k*b := by
    apply mul_left_cancel₀ hn
    linear_combination d*bez + b*hk + s*h
  have hh := hc.symm
  rw [h₁,h₂,Int.gcd_mul_left] at hh
  have habs := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hz)
    (show k.natAbs * Int.gcd a b = 1 * Int.gcd a b by simpa using hh)
  refine ⟨k, ?_, h₁, h₂⟩
  rcases Int.natAbs_eq_iff.mp habs with hk | hk <;> rw [hk] <;> decide

/-- The recurrence determines a solution in both directions from one pair. -/
private theorem propagate {g : ℕ → ℕ} (pos : ∀ n, 0 < g n) {u v : ℕ → ℤ}
    (hu : ∀ n, (g n : ℤ)*u (n+2) = u n + u (n+1))
    (hv : ∀ n, (g n : ℤ)*v (n+2) = v n + v (n+1))
    (k : ℤ) (i : ℕ) (h : v i = k*u i ∧ v (i+1) = k*u (i+1)) : ∀ n, v n = k*u n := by
  have back (n : ℕ) (h₁ : v (n+1) = k*u (n+1)) (h₂ : v (n+2) = k*u (n+2)) : v n = k*u n := by
    linear_combination k*hu n - hv n + (g n : ℤ)*h₂ - h₁
  have zero : v 0 = k*u 0 ∧ v 1 = k*u 1 := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih ⟨back i h.1 h.2, h.1⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact zero.1
  | one => exact zero.2
  | more n ih jh =>
    apply mul_left_cancel₀ (show (g n : ℤ) ≠ 0 by exact_mod_cast (pos n).ne')
    linear_combination hv n - k*hu n + ih + jh

/-- Periodic coefficients with recurrent nonunits force integral homogeneous
solutions to repeat (a priori up to sign after one lap). -/
theorem displacement_periodic {g : ℕ → ℕ} {p : ℕ} (pos : ∀ n, 0 < g n)
    (period : ∀ n, g (n+p) = g n) (nonunit : ∀ i, ∃ j ≥ i, 1 < g j)
    {u : ℕ → ℤ} (hu : ∀ n, (g n : ℤ)*u (n+2) = u n + u (n+1)) :
    ∀ n, u (n+p+p) = u n := by
  let v n := u (n+p)
  have hv (n) : (g n : ℤ)*v (n+2) = v n + v (n+1) := by
    simpa only [v, Nat.add_right_comm n _ p, period] using hu (n+p)
  let W n := u n * v (n+1) - u (n+1) * v n
  have det (n) : (g n : ℤ)*W (n+1) = -W n := by
    dsimp [W]
    linear_combination u (n+1)*hv n - v (n+1)*hu n
  have area (n) : g n * (W (n+1)).natAbs = (W n).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] using congrArg Int.natAbs (det n)
  have down : Antitone (fun n => (W n).natAbs) := antitone_nat_of_succ_le fun n => by
    rw [← area n]
    exact Nat.le_mul_of_pos_left _ (pos n)
  let C n := Int.gcd (u n) (u (n+1))
  have content : Antitone C := antitone_nat_of_succ_le fun n => by
    have ha : (C (n+1) : ℤ) ∣ u (n+1) := Int.gcd_dvd_left ..
    have hb : (C (n+1) : ℤ) ∣ u (n+2) := Int.gcd_dvd_right ..
    have hd : (C (n+1) : ℤ) ∣ u n := by
      have := dvd_sub (dvd_mul_of_dvd_right hb (g n : ℤ)) ha
      simpa only [hu n, add_sub_cancel_right] using this
    have hdvd : C (n+1) ∣ C n := Int.ofNat_dvd.mp (Int.dvd_coe_gcd hd ha)
    by_cases h0 : C n = 0
    · obtain ⟨hx,hy⟩ := Int.gcd_eq_zero_iff.mp h0
      have hgz : (g n : ℤ) ≠ 0 := by exact_mod_cast (pos n).ne'
      have hz := hu n
      rw [hx,hy,add_zero,mul_eq_zero] at hz
      simp [C,hy,hz.resolve_left hgz]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
  obtain ⟨i,hi⟩ := plateau _ down
  obtain ⟨j,hj⟩ := plateau _ content
  obtain ⟨n,hn,hg⟩ := nonunit (max i j)
  have aa := area n
  rw [hi n (by omega), hi (n+1) (by omega)] at aa
  have small : W n = 0 := by
    apply Int.natAbs_eq_zero.mp
    rw [hi n (by omega)]
    nlinarith [Nat.mul_le_mul_right (W i).natAbs (show 2 ≤ g n by omega)]
  obtain ⟨k,hk,ha,hb⟩ := parallel_sign (sub_eq_zero.mp small)
    (by simpa only [v, C, Nat.add_right_comm n 1 p] using
          (show C n = C (n+p) by rw [hj n (by omega),hj (n+p) (by omega)]))
  have ratio : ∀ m, v m = k*u m := propagate pos hu hv k n ⟨ha,hb⟩
  intro m
  calc
    u (m+p+p) = k*u (m+p) := ratio (m+p)
    _ = (k*k)*u m := by rw [show u (m+p) = k*u m from ratio m, mul_assoc]
    _ = u m := by rw [hk,one_mul]

/-- On each phase modulo twice the gcd period the terms themselves have
zero second difference (and hence form an arithmetic progression). -/
theorem phase_affine {a : ℕ → ℤ} {g : ℕ → ℕ} {p : ℕ} (pos : ∀ n, 0 < g n)
    (period : ∀ n, g (n+p) = g n) (nonunit : ∀ i, ∃ j ≥ i, 1 < g j)
    (rec : ∀ n, (g n : ℤ)*a (n+2) = (g n : ℤ)^2 + a n + a (n+1)) :
    ∀ n, a (n+2*p+2*p) + a n = 2*a (n+2*p) := by
  let u n := a (n+p) - a n
  have hu (n) : (g n : ℤ)*u (n+2) = u n + u (n+1) := by
    have he := rec (n+p)
    rw [period n] at he
    dsimp [u]
    simp only [Nat.add_right_comm n _ p]
    linear_combination he - rec n
  have periodic := displacement_periodic pos period nonunit hu
  intro n
  have h₁ := periodic n
  have h₂ := periodic (n+p)
  dsimp [u] at h₁ h₂
  rw [show n+2*p+2*p = n+p+p+p+p by omega, show n+2*p = n+p+p by omega]
  omega

/-- Zero second differences and nonnegative terms give nonnegative integral
increments, even if individual terms of the original orbit can decrease. -/
private theorem arithmetic_rows {a : ℕ → ℕ} {L : ℕ}
    (aff : ∀ n, (a (n+L+L) : ℤ) + a n = 2*a (n+L)) :
    ∃ v : ℕ → ℕ, ∀ i k, a (i+k*L) = a i + k*v i := by
  let d i := (a (i+L) : ℤ) - a i
  have step (i) : d (i+L) = d i := by dsimp [d]; linarith [aff i]
  have same (i k) : d (i+k*L) = d i := by
    induction k with
    | zero => simp
    | succ k ih => rwa [Nat.succ_mul, ← Nat.add_assoc, step]
  have row (i k) : (a (i+k*L) : ℤ) = a i + (k:ℤ)*d i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := same i k
      change (a (i+k*L+L) : ℤ) - a (i+k*L) = d i at h
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
      linarith
  have pos (i) : 0 ≤ d i := by
    by_contra! hn
    have h := row i (a i+1)
    push_cast at h
    have h₁ : d i ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ (a i : ℤ)+1 by positivity),
      Int.natCast_nonneg (a (i+(a i+1)*L))]
  refine ⟨fun i => (d i).toNat, fun i k => ?_⟩
  exact_mod_cast (by simpa only [Int.toNat_of_nonneg (pos i)] using row i k :
    (a (i+k*L) : ℤ) = a i + (k:ℤ)*((d i).toNat : ℤ))

private theorem term_rec (x y n : ℕ) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    g * a (n+2) = g^2 + a n + a (n+1) := by
  let A := (st x y n).1
  let B := (st x y n).2
  let g := A.gcd B
  change g * (g+(A+B)/g) = g^2 + A + B
  rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B))]
  ring

private theorem invariants {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hm : ¬ (Odd x ∧ Odd y)) (n) :
    0 < term x y n ∧ 0 < term x y (n+1) ∧ ¬ (Odd (term x y n) ∧ Odd (term x y (n+1))) := by
  induction n with
  | zero => exact ⟨hx,hy,hm⟩
  | succ n ih =>
    let a := term x y n
    let b := term x y (n+1)
    let c := term x y (n+2)
    let g := a.gcd b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ih.1
    refine ⟨ih.2.1, Nat.add_pos_left hg _, ?_⟩
    rintro ⟨hb,hc⟩
    change Odd b at hb
    change Odd c at hc
    have ho : Odd g := hb.of_dvd_nat (Nat.gcd_dvd_right a b)
    have heq : g*c = g^2 + a + b := term_rec x y n
    have h := Nat.odd_iff.mp (show Odd (g^2 + a + b) from heq ▸ ho.mul hc)
    have h₂ := Nat.odd_iff.mp (ho.pow (n := 2))
    have h₃ := Nat.odd_iff.mp hb
    exact ih.2.2 ⟨Nat.odd_iff.mpr (show a%2=1 by omega),hb⟩

/-- Three successive unit letters are impossible in a positive mixed orbit. -/
private theorem nonunits {a : ℕ → ℕ} (pos : ∀ n, 0 < a n)
    (mix : ∀ n, ¬ (Odd (a n) ∧ Odd (a (n+1))))
    (rec : ∀ n, let g := (a n).gcd (a (n+1)); g*a (n+2) = g^2 + a n + a (n+1))
    (i : ℕ) : ∃ j ≥ i, 1 < (a j).gcd (a (j+1)) := by
  by_contra! h
  have unit (j) (hj : i ≤ j) : (a j).gcd (a (j+1)) = 1 := by
    have := Nat.gcd_pos_of_pos_left (a (j+1)) (pos j); exact le_antisymm (h j hj) this
  have next (j) (hj : i ≤ j) : a (j+2) = 1+a j+a (j+1) := by
    simpa only [unit j hj, one_mul,one_pow] using rec j
  have oddEntry (j) (hj : i ≤ j) : a j % 2 = 1 ∨ a (j+1) % 2 = 1 := by
    by_contra! he
    have dvd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (show a j%2=0 by omega))
      (Nat.dvd_of_mod_eq_zero (show a (j+1)%2=0 by omega))
    rw [unit j hj] at dvd
    omega
  have h₁ := next i le_rfl
  have h₂ := next (i+1) (by omega)
  have h₃ := oddEntry i le_rfl
  have h₄ := oddEntry (i+1) (by omega)
  have h₅ := oddEntry (i+2) (by omega)
  have m := mix i
  simp only [Nat.odd_iff] at m
  change a (i+3) = 1+a (i+1)+a (i+2) at h₂
  change a (i+1)%2=1 ∨ a (i+2)%2=1 at h₄
  change a (i+2)%2=1 ∨ a (i+3)%2=1 at h₅
  omega

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H2 := by
  intro hword hray x y hx hy hm
  obtain ⟨N,p,hp,period⟩ := hword x y hx hy hm
  let a i := term x y (N+i)
  let g i := (a i).gcd (a (i+1))
  have pg : ∀ i, g (i+p) = g i := period
  have ap (i) : 0 < a i := (invariants hx hy hm (N+i)).1
  have mix (i) : ¬ (Odd (a i) ∧ Odd (a (i+1))) := (invariants hx hy hm (N+i)).2.2
  have heq (i) : g i * a (i+2) = (g i)^2 + a i + a (i+1) := term_rec x y (N+i)
  let L := 2*p
  have hL : 0 < L := by dsimp [L]; omega
  have aff := phase_affine (a := fun i => (a i : ℤ)) (fun i => Nat.gcd_pos_of_pos_left _ (ap i))
    pg (nonunits ap mix heq) (fun i => by exact_mod_cast heq i)
  obtain ⟨v,rows⟩ := arithmetic_rows (L := L) aff
  have lap (i) : a (i+L) = a i + v i := by simpa only [one_mul] using rows i 1
  have vlap (i) : v (i+L) = v i := by
    have h := aff i
    change (a (i+L+L) : ℤ) + a i = 2*a (i+L) at h
    rw [lap (i+L),lap i] at h
    omega
  have glap (i) : g (i+L) = g i := by rw [show i+L=i+p+p by dsimp [L]; omega,pg,pg]
  have allg (i k) : g (i+k*L) = g i := by
    induction k with
    | zero => simp
    | succ k ih => rwa [Nat.succ_mul, ← Nat.add_assoc, glap]
  have v0 := hray L a v hL (fun i _ => ap i) (mix 0)
    (by simpa using lap 0) (by simpa [Nat.add_comm] using lap 1)
    (by simpa using vlap 0) (by simpa [Nat.add_comm] using vlap 1) (by
      intro i _
      refine ⟨heq i, ?_, ?_⟩
      · have h := heq (i+L)
        rw [glap, show i+L+2=i+2+L by omega, show i+L+1=i+1+L by omega,
          lap (i+2),lap (i+1),lap i,Nat.mul_add] at h
        have h₀ := heq i
        change g i * v (i+2) = v i + v (i+1)
        omega
      · intro k _
        rw [← rows i k, ← rows (i+1) k, show i+1+k*L=i+k*L+1 by omega]
        exact allg i k)
  refine ⟨a 0, fun M => ⟨N+(0+M*L), ?_, ?_⟩⟩
  · have := Nat.le_mul_of_pos_right M hL; omega
  · change a (0+M*L) ≤ a 0
    rw [rows, v0, Nat.mul_zero,Nat.add_zero]

/-- A gcd on two affine forms always divides their determinant. When this
is nonzero, a residue period suffices. When it is zero, equality at 0 and 1
forces the nonnegative increment to vanish. -/
theorem finite_gcd_probe (a b u v : ℕ) (ha : 0 < a)
    (test : ∀ k ≤ 1 + ((a : ℤ)*v - (b : ℤ)*u).natAbs,
      (a+k*u).gcd (b+k*v) = a.gcd b) : ∀ k, (a+k*u).gcd (b+k*v) = a.gcd b := by
  let D := (a : ℤ)*v - (b : ℤ)*u
  by_cases zero : D = 0
  · have atOne : (a+u).gcd (b+v) = a.gcd b := by simpa using test 1 (by omega)
    have col : (a:ℤ)*((b+v : ℕ):ℤ) = (b:ℤ)*((a+u : ℕ):ℤ) := by
      dsimp [D] at zero
      push_cast
      linear_combination zero
    obtain ⟨k,hk,hu,hv⟩ := parallel_sign col (by exact_mod_cast atOne.symm)
    have roots : (k-1)*(k+1)=0 := by nlinarith
    rcases mul_eq_zero.mp roots with plus | minus
    · have : k = 1 := by omega
      simp [this] at hu hv
      simp [hu,hv]
    · have : k = -1 := by omega
      simp [this] at hu
      omega
  · let M := D.natAbs
    let s k := (a+k*u).gcd (b+k*v)
    have hM : 0 < M := Int.natAbs_pos.mpr zero
    have divisor (k) : s k ∣ M := by
      apply Int.natCast_dvd.mp
      have hu : (s k : ℤ) ∣ (a+k*u : ℕ) := by exact_mod_cast Nat.gcd_dvd_left (a+k*u) (b+k*v)
      have hv : (s k : ℤ) ∣ (b+k*v : ℕ) := by exact_mod_cast Nat.gcd_dvd_right (a+k*u) (b+k*v)
      have e : D = ((a+k*u : ℕ):ℤ)*v - ((b+k*v : ℕ):ℤ)*u := by dsimp [D]; ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)
    intro k
    have congr (a u : ℕ) : Nat.ModEq M (a+k*u) (a+(k%M)*u) :=
      ((Nat.mod_modEq k M).symm.mul_right u).add_left a
    have same {m : ℕ} (hm : m ∣ M) : m ∣ s k ↔ m ∣ s (k%M) := by
      simp only [s, Nat.dvd_gcd_iff, (congr a u).dvd_iff hm, (congr b v).dvd_iff hm]
    exact (Nat.dvd_antisymm ((same (divisor k)).mp dvd_rfl)
      ((same (divisor (k%M))).mpr dvd_rfl)).trans (test _ (by have := Nat.mod_lt k hM; change k%M ≤ 1+M; omega))

/-- Conversely the bounded-returns target implies both proposed hypotheses.
In particular, a violating finite certificate really would disprove the mixed
claim, not just a stronger auxiliary conjecture. -/
theorem exact_split (h : OMA.R_oeis_a351871_R1.H2) : H1 ∧ H2 := by
  have cyc (x y : ℕ) (hx : 0<x) (hy : 0<y) (hm : ¬(Odd x ∧ Odd y)) :=
    let ⟨B,hB⟩ := h x y hx hy hm
    OMA.R_oeis_a351871_R1.cycle_of_bounded_visits x y B hB
  constructor
  · intro x y hx hy hm
    obtain ⟨N,p,hp,per⟩ := cyc x y hx hy hm
    refine ⟨N,p,hp,fun n => ?_⟩
    dsimp only
    rw [show N+(n+p) = (N+n)+p by omega, show N+n+p+1 = (N+n+1)+p by omega,
      per (N+n) (by omega),per (N+n+1) (by omega)]
  · intro P b v hP pos mix b₀ b₁ v₀ v₁ rules
    let A i k := b i + k*v i
    have advance (i k) (hi : i<P) :
        (A i k).gcd (A (i+1) k) + (A i k + A (i+1) k) / (A i k).gcd (A (i+1) k) = A (i+2) k := by
      obtain ⟨hb,hv,test⟩ := rules i hi
      let g := (b i).gcd (b (i+1))
      have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (pos i (by omega))
      have hg : (A i k).gcd (A (i+1) k) = g := finite_gcd_probe _ _ _ _ (pos i (by omega)) test k
      have divides : g ∣ A i k + A (i+1) k := hg ▸ Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
      rw [hg]
      apply Nat.eq_of_mul_eq_mul_left gp
      rw [Nat.mul_add, Nat.mul_div_cancel' divides]
      change g*g + (b i + k*v i + (b (i+1)+k*v (i+1))) = g*(b (i+2) + k*v (i+2))
      calc
        _ = g^2+b i+b (i+1)+k*(v i+v (i+1)) := by ring
        _ = _ := by rw [← hb, ← hv]; ring
    have atLap (k) : st (b 0) (b 1) (k*P) = (A 0 k,A 1 k) := by
      induction k with
      | zero => simp [st,A]
      | succ k ih =>
        have within (i) (hi : i ≤ P) : st (b 0) (b 1) (k*P+i) = (A i k,A (i+1) k) := by
          induction i with
          | zero => simpa using ih
          | succ i prev =>
            rw [← Nat.add_assoc, st, prev (by omega)]
            exact congrArg (Prod.mk _) (advance i k (by omega))
        rw [Nat.succ_mul,within P le_rfl]
        simp only [A,b₀,b₁,v₀,v₁,Nat.succ_mul]
        exact Prod.ext (by omega) (by omega)
    have value (k) : term (b 0) (b 1) (k*P) = b 0+k*v 0 := congrArg Prod.fst (atLap k)
    obtain ⟨N,p,hp,per⟩ := cyc _ _ (pos 0 (by omega)) (pos 1 (by omega)) mix
    have hn := Nat.le_mul_of_pos_right N hP
    have iterPeriod (t) : term (b 0) (b 1) (N*P+t*p) = term (b 0) (b 1) (N*P) := by
      induction t with
      | zero => simp
      | succ t ih => rwa [Nat.succ_mul,← Nat.add_assoc,per _ (by omega)]
    have equal := iterPeriod P
    rw [show N*P+P*p = (N+p)*P by ring, value,value,Nat.add_mul] at equal
    by_contra! hnz
    have := Nat.mul_pos hp (Nat.pos_of_ne_zero hnz)
    omega

end OMA.R_oeis_a351871_R1_H2_R1
