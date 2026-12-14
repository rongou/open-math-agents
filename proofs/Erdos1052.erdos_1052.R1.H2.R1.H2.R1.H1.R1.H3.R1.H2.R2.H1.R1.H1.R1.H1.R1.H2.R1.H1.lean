import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! The product budget at 4673 allows at most five repeated odd prime factors.
The two coprime divisors in the hypothesis would supply a sixth. -/

namespace UnitarySix

private abbrev W : ℕ :=
  789688536844684328364305871688941510968356033000351798926398711362886984174316007313175568806316100993

private abbrev A : ℕ := 1137948235396559809

-- Lucas certificate from @Pixelstorm44, Cunningham table 2+(4k), exponent 1168.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H4.R1.H1.R1.lean
private lemma prime1137948235396559809 : Nat.Prime 1137948235396559809 := by
  apply lucas_primality _ (19 : ZMod 1137948235396559809)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1137948235396559809 : ℕ)-1=2^6*(3*(13*(73*(349*(86783*(206203)))))) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 3)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 13)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 73)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 349)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 86783)).mp hd
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ((by norm_num) : Nat.Prime 206203)).mp hd
      subst q
      reduce_mod_char
      decide

private lemma block_factors : A ∣ 2^1168+1 ∧ W ∣ 2^1168+1 := by
  rw [show (1168 : ℕ) = 146*8 by decide, pow_mul]
  decide +kernel

private lemma at_most_five {S : Finset ℕ} (h : 4673 ∈ S)
    (sizes : ∀ z ∈ S, S.card + 3 ≤ z)
    (budget : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) :
    S.card ≤ 5 := by
  let f (z : ℕ) : ℚ := (z+1 : ℚ)/((z : ℚ)-2-S.card)
  have one_le (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    have sz : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast sizes z hz
    dsimp [f]
    exact (one_le_div (by linarith)).2 (by linarith [Nat.cast_nonneg (α := ℚ) S.card])
  have sub : ({4673} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h
  have part := Finset.prod_le_prod_of_subset_of_one_le (f := f) sub
    (fun z hz => zero_le_one.trans (one_le z (sub hz))) (fun z hz _ => one_le z hz)
  rw [Finset.prod_singleton] at part
  have b := part.trans budget
  have sz : (S.card : ℚ) + 3 ≤ 4673 := by exact_mod_cast sizes 4673 h
  change ((4673 : ℚ) + 1) / (4673 - 2 - S.card) ≤ 2101/2097 at b
  have mul := (div_le_iff₀ (by linarith : (0 : ℚ) < 4673 - 2 - S.card)).1 b
  have lt : (S.card : ℚ) < 6 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

private lemma disjoint_divisors {p x y : ℕ} (hp : p.Prime) (h : x.Coprime y)
    (dx : p ∣ x) (dy : p ∣ y) : False :=
  hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd dx dy)

-- If p and r both occur once, the two distinct unitary factors contribute c².
private lemma collision {n p r c : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (dp : p ∣ 2*n)
    (hr : r.Prime) (hr2 : r ≠ 2) (dr : r ∣ n) (outside_r : r ∉ S)
    (hc : c.Prime) (hc2 : c ≠ 2) (outside_c : c ∉ S)
    (ne : p ≠ r) (left : c ∣ p+1) (right : c ∣ r+1) : p ∈ S := by
  by_contra outside_p
  have dpn := ((Nat.coprime_primes hp Nat.prime_two).2 hp2).dvd_of_dvd_mul_left dp
  have n0 : n ≠ 0 := hn.2.ne'
  have exponent {z : ℕ} (prime : z.Prime) (odd : z ≠ 2) (d : z ∣ n) (out : z ∉ S) :
      n.factorization z = 1 := by
    have pos := prime.factorization_pos_of_dvd n0 d
    have low : ¬ 2 ≤ n.factorization z := fun ge =>
      out ((hs z).2 ⟨prime, odd, (prime.pow_dvd_iff_le_factorization n0).2 ge⟩)
    clear * - pos low
    omega
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dpn,n0⟩,
      Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hr,dr,n0⟩)⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1 + z ^ n.factorization z) sub
  rw [Finset.prod_pair ne, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    exponent hp hp2 dpn outside_p, exponent hr hr2 dr outside_r, pow_one, pow_one,
    Nat.add_comm 1 p, Nat.add_comm 1 r] at two
  have sq : c^2 ∣ 2*n := by simpa only [pow_two] using (Nat.mul_dvd_mul left right).trans two
  have cop := (Nat.coprime_primes hc Nat.prime_two).2 hc2
  exact outside_c ((hs c).2 ⟨hc, hc2, (cop.pow_left 2).dvd_of_dvd_mul_left sq⟩)

end UnitarySix

open UnitarySix in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n S hn hs sizes budget h5 h19 s4673 s65537 block C D cmod dmod cop sep dc dd
  have small {r : ℕ} (hr : r < 128) : r ∉ S := fun mem => (not_le_of_gt hr) (sizes r mem).1
  have force {p : ℕ} (hp : p.Prime) (m : p%3=2) (p2 : p ≠ 2) (p5 : p ≠ 5)
      (d : p ∣ 2*n) : p ∈ S :=
    collision hn hs hp p2 d (by decide : Nat.Prime 5) (by decide) h5 (small (by decide))
      Nat.prime_three (by decide) (small (by decide)) p5 (by clear * - m; omega) (by decide)
  have seedA : A ∈ S :=
    collision hn hs prime1137948235396559809 (by decide)
      (block_factors.1.trans block)
      (by decide : Nat.Prime 19) (by decide) h19 (small (by decide))
      (by decide : Nat.Prime 5) (by decide) (small (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨w, pw, wW, wm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 W (by decide)
  have avoidW (r : ℕ) (hr : ¬ r ∣ W) : w ≠ r := fun e => hr (e ▸ wW)
  have sw := force pw wm (avoidW 2 (by decide)) (avoidW 5 (by decide))
    (wW.trans (block_factors.2.trans block))
  obtain ⟨p, pp, pc, pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C cmod
  obtain ⟨q, pq, qd, qm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 D dmod
  let K : ℕ := 2*5*4673*65537*W
  have avoid {r t : ℕ} (pr : r.Prime) (d : r ∣ C*D) (tK : t ∣ K) : r ≠ t :=
    fun e => disjoint_divisors pr sep (e ▸ tK) d
  have pCD := dvd_mul_of_dvd_left pc D
  have qCD := dvd_mul_of_dvd_right qd C
  have sp := force pp pm (avoid pp pCD (by decide : 2 ∣ K)) (avoid pp pCD (by decide : 5 ∣ K))
    (pc.trans dc)
  have sq := force pq qm (avoid pq qCD (by decide : 2 ∣ K)) (avoid pq qCD (by decide : 5 ∣ K))
    (qd.trans dd)
  have wK : w ∣ K := wW.trans (dvd_mul_left W _)
  have pqne : p ≠ q := fun e => disjoint_divisors pp cop pc (e.symm ▸ qd)
  have newA {r : ℕ} (rm : r%3=2) : r ≠ A := by
    rintro rfl
    exact (by decide : ¬ A%3=2) rm
  let seeds : Finset ℕ := {p,q,w,A,4673,65537}
  have sub : seeds ⊆ S := by
    simp [seeds, Finset.insert_subset_iff, sp, sq, sw, seedA, s4673, s65537]
  have count : seeds.card = 6 := by
    simp [seeds, Finset.card_insert_of_notMem, pqne, avoid pp pCD wK, avoid pq qCD wK,
      avoid pp pCD (by decide : 4673 ∣ K), avoid pp pCD (by decide : 65537 ∣ K),
      avoid pq qCD (by decide : 4673 ∣ K), avoid pq qCD (by decide : 65537 ∣ K),
      newA pm, newA qm, newA wm, avoidW 4673 (by decide), avoidW 65537 (by decide),
      show A ≠ 4673 by decide, show A ≠ 65537 by decide]
  have lower := Finset.card_le_card sub
  have upper := at_most_five s4673 (fun z hz => (sizes z hz).2) budget
  rw [count] at lower
  exact (by decide : ¬ 6 ≤ 5) (lower.trans upper)
