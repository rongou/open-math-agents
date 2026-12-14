import OMAReductions.R_oeis_a268112_R1_H2_R1
import Mathlib

/-!
OEIS A268112. Credit: @Deldor14. Parent by @samuelmichelich.
The base-p prefix method is due to Eswarathasan and Levine (1991)
and Boyd, A p-adic Study of the Partial Sums of the Harmonic Series
(1994), https://emis.de/ft/52006 . Boyd computed 638 positive
11-adic nodes. H1 isolates this finite certificate at every depth.
For all other primes, a quartic discrete antiderivative reduces the
complete unit blocks to one sum of p-1 terms, independent of the
size of the prefix. The tail has strictly fewer than p terms.
Valuation lemmas adapted from the Deldor14 A268112 reduction
https://github.com/lefttosolve2/open-math-agents/pull/277669
-/

namespace OMA.R_oeis_a268112_R1_H2_R1_H4_R1
open Finset OMA.S_oeis_a268112

/-- The full tree for eleven, including indices of arbitrarily many digits. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    (∀ j : ℕ, 1 ≤ j → 1 ≤ k / 11 ^ j → (11:ℤ) ∣ (H (k / 11 ^ j)).num) →
    ¬ (11:ℤ)^4 ∣ (H k).num

/-- For larger primes test the parent and its last digit with a degree-four
polynomial in the parent, retaining only terms through precision four. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → 11 < p → 0 < n → r < p →
    (∀ j : ℕ, 1 ≤ n / p ^ j →
      (p:ℤ) ∣ (H (n / p ^ j)).num ∧ ¬ (p:ℤ)^4 ∣ (H (n / p ^ j)).num) →
    let x := (n:ℚ)
    let B := ∑ i ∈ Icc 1 (p-1),
      (x/i - p*x*(x-1)/(2*(i:ℚ)^2) + (p:ℚ)^2*x*(x-1)*(2*x-1)/(6*(i:ℚ)^3)
       - (p:ℚ)^3*x^2*(x-1)^2/(4*(i:ℚ)^4))
    ¬ (p:ℤ)^5 ∣ (H n + p*(B + ∑ i ∈ Icc 1 r, 1/((p:ℚ)*n+i))).num

theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p : ℤ)^k ∣ x.num ↔
      (p : ℚ)^e * x = 0 ∨ (e:ℤ)+k ≤ padicValRat p ((p : ℚ)^e*x) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : x.num ≠ 0 := by
    intro he
    apply hx
    simpa [he] using (Rat.num_div_den x).symm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p:ℚ)^e*x ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hx
  rw [or_iff_right hz, padicValRat.mul (pow_ne_zero _ hpq) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat_def p x]
  constructor
  · intro hd
    have hnum := ((padicValInt_dvd_iff (p:=p) k x.num).mp hd).resolve_left hn
    have hn1 : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans hd
    have hden : ¬ p ∣ x.den := by
      intro hq
      have ha : p ∣ x.num.natAbs := by
        obtain ⟨z,he⟩ := hn1
        rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right p _
      exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro h
    exact (padicValInt_dvd_iff (p:=p) k x.num).mpr (Or.inr (by omega))


theorem test {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p:ℤ)^k ∣ x.num ↔ x=0 ∨ (k:ℤ) ≤ padicValRat p x := by
  simpa using scale_test (e:=0) hp hk x

theorem add_bound {p : ℕ} [Fact p.Prime] {a : ℤ} {x y : ℚ}
    (h : x=0 ∨ a ≤ padicValRat p x) (g : y=0 ∨ a ≤ padicValRat p y) :
    x+y=0 ∨ a ≤ padicValRat p (x+y) := by
  rcases h with rfl|hx
  · simpa using g
  rcases g with rfl|hy
  · exact Or.inr (by simpa using hx)
  by_cases z : x+y=0
  · exact Or.inl z
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add z))

theorem cancel_nat {p d : ℕ} [Fact p.Prime] (nd : ¬p ∣ d) {x : ℚ} {e : ℤ}
    (h : (d:ℚ)*x=0 ∨ e ≤ padicValRat p ((d:ℚ)*x)) :
    x=0 ∨ e ≤ padicValRat p x := by
  by_cases z : x=0
  · exact Or.inl z
  have dn : (d:ℚ)≠0 := by exact_mod_cast (show d≠0 from fun eq => nd (by rw [eq];simp))
  have v := h.resolve_left (mul_ne_zero dn z)
  rw [padicValRat.mul dn z,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd] at v
  exact Or.inr (by simpa using v)

theorem mul_p {p : ℕ} (hp : p.Prime) {e : ℤ} {x : ℚ}
    (h : x=0 ∨ e ≤ padicValRat p x) :
    (p:ℚ)*x=0 ∨ e+1 ≤ padicValRat p ((p:ℚ)*x) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases z : x=0
  · simp [z]
  right
  rw [padicValRat.mul (by exact_mod_cast hp.ne_zero) z,padicValRat.self hp.one_lt]
  linarith [h.resolve_left z]

theorem partial_block (p n r : ℕ) :
    H (p*n+r) = H (p*n) + ∑ i ∈ Icc 1 r, 1/((p:ℚ)*n+i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [←Nat.add_assoc, H, sum_Icc_succ_top (by omega), ←H, ih, sum_Icc_succ_top (by omega)]
    push_cast;ring

theorem full_blocks {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p:ℚ)*H (p*n) = H n + p*∑ b ∈ range n, ∑ i ∈ Icc 1 (p-1), 1/((p:ℚ)*b+i) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    have pp := hp.pos
    have e : p*(n+1)=p*n+(p-1)+1 := by rw [Nat.mul_add,Nat.mul_one];omega
    have eq (m : ℕ) : H (m+1)=H m+1/((m:ℚ)+1) := by
      unfold H;rw [sum_Icc_succ_top (by omega)];push_cast;rfl
    rw [e,eq,partial_block,eq,sum_range_succ]
    have a : ((p*n+(p-1):ℕ):ℚ)+1=(p:ℚ)*((n:ℚ)+1) := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one];ring
    rw [a,mul_add,mul_add,ih]
    have pn : (p:ℚ)≠0 := by positivity
    have nn : (n:ℚ)+1≠0 := by positivity
    field_simp
    <;> ring

theorem polynomial_row {p i : ℕ} (hp : p.Prime) (hi : i ∈ Icc 1 (p-1)) (n : ℕ) :
    let x := (n:ℚ)
    let B := x/i - p*x*(x-1)/(2*(i:ℚ)^2) + (p:ℚ)^2*x*(x-1)*(2*x-1)/(6*(i:ℚ)^3)
       - (p:ℚ)^3*x^2*(x-1)^2/(4*(i:ℚ)^4)
    let y := (∑ b ∈ range n, 1/((p:ℚ)*b+i)) - B
    y=0 ∨ 4 ≤ padicValRat p y := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ipos,ilt⟩ := mem_Icc.mp hi
  have pp := hp.pos
  have non : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt ipos (by omega)
  let F := fun x : ℚ => x/i - p*x*(x-1)/(2*(i:ℚ)^2) +
    (p:ℚ)^2*x*(x-1)*(2*x-1)/(6*(i:ℚ)^3) - (p:ℚ)^3*x^2*(x-1)^2/(4*(i:ℚ)^4)
  change (∑ b ∈ range n, 1/((p:ℚ)*b+i))-F n=0 ∨
    4 ≤ padicValRat p ((∑ b ∈ range n, 1/((p:ℚ)*b+i))-F n)
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have dn : ¬p ∣ p*n+i := fun h => non ((Nat.dvd_add_right (dvd_mul_right p n)).mp h)
    have nd : ¬p ∣ i^4*(p*n+i) := fun h =>
      (hp.dvd_mul.mp h).elim (fun h => non (hp.dvd_of_dvd_pow h)) dn
    let y := 1/((p:ℚ)*n+i)-(F (n+1)-F n)
    have a : y=0 ∨ 4 ≤ padicValRat p y := by
      apply cancel_nat nd
      have eq : ((i^4*(p*n+i):ℕ):ℚ)*y=(p:ℚ)^4*(n:ℚ)^4 := by
        have iz : (i:ℚ)≠0 := by positivity
        have dz : (p:ℚ)*n+i≠0 := by positivity
        dsimp [y,F];push_cast
        field_simp
        <;> ring
      rw [eq]
      by_cases z : n=0
      · simp [z]
      right
      rw [padicValRat.mul (by positivity) (by positivity),padicValRat.pow,padicValRat.pow,
        padicValRat.self hp.one_lt,padicValRat.of_nat]
      norm_num
    rw [sum_range_succ,Nat.cast_succ]
    have h := add_bound ih a
    dsimp [y] at h
    convert h using 2 <;> ring

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1_H2_R1.H4 := by
  intro eleven other p k hp h11 ge prefixes pass
  by_cases eq : p=11
  · subst p
    exact eleven k ge (fun j hj h => (prefixes j hj h).1) pass
  let : Fact p.Prime := ⟨hp⟩
  let n := k/p
  let r := k%p
  have pos : 0<n := Nat.div_pos ge hp.pos
  have lt : r<p := Nat.mod_lt _ hp.pos
  have split : p*n+r=k := Nat.div_add_mod k p
  have pref (j : ℕ) (hj : 1≤n/p^j) :
      (p:ℤ) ∣ (H (n/p^j)).num ∧ ¬(p:ℤ)^4 ∣ (H (n/p^j)).num := by
    have e : n/p^j=k/p^(j+1) := by dsimp [n];rw [Nat.div_div_eq_div_mul,pow_succ']
    rw [e] at hj ⊢
    exact prefixes (j+1) (by omega) hj
  let I := Icc 1 (p-1)
  let x := (n:ℚ)
  let B := fun i : ℕ => x/i - p*x*(x-1)/(2*(i:ℚ)^2) + (p:ℚ)^2*x*(x-1)*(2*x-1)/(6*(i:ℚ)^3)
       - (p:ℚ)^3*x^2*(x-1)^2/(4*(i:ℚ)^4)
  let S := fun i : ℕ => ∑ b ∈ range n, 1/((p:ℚ)*b+i)
  let R := ∑ i ∈ Icc 1 r, 1/((p:ℚ)*n+i)
  have w := sum_induction (fun i => S i-B i)
    (fun z => z=0 ∨ 4≤padicValRat p z) (fun _ _ => add_bound) (Or.inl rfl)
    (fun i (hi : i∈I) => polynomial_row hp hi n)
  rw [sum_sub_distrib] at w
  have e : (p:ℚ)*H k=H n+p*((∑ i ∈ I,S i)+R) := by
    rw [←split,partial_block,mul_add,full_blocks hp,sum_comm]
    dsimp [S,I,R];ring
  have a := mul_p hp ((test hp (by decide : 0<4) _).mp pass)
  have b := mul_p hp w
  have z := add_bound a (show -((p:ℚ)*((∑ i ∈ I,S i)-(∑ i ∈ I,B i)))=0 ∨
      5 ≤ padicValRat p (-((p:ℚ)*((∑ i ∈ I,S i)-(∑ i ∈ I,B i)))) by
        simpa only [neg_eq_zero,padicValRat.neg,show (4:ℤ)+1=5 by decide] using b)
  have id : (p:ℚ)*H k + -((p:ℚ)*((∑ i ∈ I,S i)-(∑ i ∈ I,B i))) =
      H n+p*((∑ i ∈ I,B i)+R) := by rw [e];ring
  rw [id] at z
  exact other p n r hp (by omega) pos lt pref ((test hp (by decide : 0<5) _).mpr z)

end OMA.R_oeis_a268112_R1_H2_R1_H4_R1
