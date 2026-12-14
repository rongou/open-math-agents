import OMAStatements.S_mo_264513
import Mathlib

namespace OMA_W232c

variable {K : Type*} [Field K] [CharP K 2]

lemma two0 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2

lemma root_ne (x : K) (hx : x ^ 23 = 1) : x ≠ 0 := by
  rintro rfl
  norm_num at hx

lemma pow_red (x : K) (hx : x ^ 23 = 1) (n : ℕ) : x ^ n = x ^ (n % 23) := by
  conv_lhs => rw [← Nat.div_add_mod n 23, pow_add, pow_mul, hx, one_pow, one_mul]

lemma frob3 (x y w : K) (n : ℕ) : (x + y + w) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) + w ^ (2 ^ n) := by
  rw [add_pow_char_pow, add_pow_char_pow]

lemma frob5 (x0 x1 x2 x3 x4 : K) (n : ℕ) : (x0 + x1 + x2 + x3 + x4) ^ (2 ^ n) =
    x0 ^ (2 ^ n) + x1 ^ (2 ^ n) + x2 ^ (2 ^ n) + x3 ^ (2 ^ n) + x4 ^ (2 ^ n) := by
  rw [add_pow_char_pow, add_pow_char_pow, add_pow_char_pow, add_pow_char_pow]

lemma three_roots (x y w : K) (hx : x ^ 23 = 1) (hy : y ^ 23 = 1) (hw : w ^ 23 = 1)
    (h : x + y + w = 0) : False := by
  have h3 : x ^ 3 + y ^ 3 + w ^ 3 = 0 := by
    have e := frob3 x y w 8
    rw [h, pow_red x hx, pow_red y hy, pow_red w hw] at e
    norm_num at e
    exact e.symm
  have hp : x * y * w = 0 := by
    linear_combination h3 - (x ^ 2 + y ^ 2 + w ^ 2 - x * y - y * w - w * x) * h - (x * y * w) * (two0 (K := K))
  rcases mul_eq_zero.1 hp with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact root_ne x hx h2
    · exact root_ne y hy h2
  · exact root_ne w hw h1

def ps (x0 x1 x2 x3 x4 : K) (n : ℕ) : K := x0 ^ n + x1 ^ n + x2 ^ n + x3 ^ n + x4 ^ n

lemma five_distinct (x0 x1 x2 x3 x4 : K) (h0 : x0 ^ 23 = 1) (h1 : x1 ^ 23 = 1) (h2 : x2 ^ 23 = 1)
    (h3 : x3 ^ 23 = 1) (h4 : x4 ^ 23 = 1) (hne : x0 ≠ x1)
    (h : x0 + x1 + x2 + x3 + x4 = 0) : False := by
  have T := two0 (K := K)
  have pw : ∀ n r : ℕ, 2 ^ n % 23 = r → ps x0 x1 x2 x3 x4 r = 0 := by
    intro n r hr
    have e := frob5 x0 x1 x2 x3 x4 n
    rw [h, pow_red x0 h0 (2 ^ n), pow_red x1 h1 (2 ^ n), pow_red x2 h2 (2 ^ n),
      pow_red x3 h3 (2 ^ n), pow_red x4 h4 (2 ^ n), hr, zero_pow (by positivity)] at e
    unfold ps
    exact e.symm
  have P1 := pw 0 1 (by norm_num)
  have P2 := pw 1 2 (by norm_num)
  have P3 := pw 8 3 (by norm_num)
  have P4 := pw 2 4 (by norm_num)
  have P9 := pw 5 9 (by norm_num)
  have P13 := pw 7 13 (by norm_num)
  set e1 := x0 + x1 + x2 + x3 + x4 with he1
  set e2 := x0*x1 + x0*x2 + x0*x3 + x0*x4 + x1*x2 + x1*x3 + x1*x4 + x2*x3 + x2*x4 + x3*x4 with he2
  set e3 := x0*x1*x2 + x0*x1*x3 + x0*x1*x4 + x0*x2*x3 + x0*x2*x4 + x0*x3*x4 + x1*x2*x3 + x1*x2*x4 +
    x1*x3*x4 + x2*x3*x4 with he3
  set e4 := x0*x1*x2*x3 + x0*x1*x2*x4 + x0*x1*x3*x4 + x0*x2*x3*x4 + x1*x2*x3*x4 with he4
  set e5 := x0*x1*x2*x3*x4 with he5
  have hk : ∀ t ∈ ({x0, x1, x2, x3, x4} : Set K),
      t ^ 5 - e1 * t ^ 4 + e2 * t ^ 3 - e3 * t ^ 2 + e4 * t - e5 = 0 := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> ring
  have k0 := hk x0 (by simp)
  have k1 := hk x1 (by simp)
  have k2 := hk x2 (by simp)
  have k3 := hk x3 (by simp)
  have k4 := hk x4 (by simp)
  set p := ps x0 x1 x2 x3 x4 with hp
  have hrc : ∀ n, p (n + 5) - e1 * p (n + 4) + e2 * p (n + 3) - e3 * p (n + 2) + e4 * p (n + 1)
      - e5 * p n = 0 := by
    intro n
    simp only [hp, ps]
    linear_combination x0 ^ n * k0 + x1 ^ n * k1 + x2 ^ n * k2 + x3 ^ n * k3 + x4 ^ n * k4
  have N1 : p 1 = e1 := by simp only [hp, ps, he1]; ring
  have N3 : p 3 = e1 * p 2 - e2 * p 1 + 3 * e3 := by simp only [hp, ps, he1, he2, he3]; ring
  have P0 : p 0 = 1 := by simp only [hp, ps]; linear_combination 2 * T
  have E1 : e1 = 0 := by rw [← N1]; exact P1
  have E3 : e3 = 0 := by linear_combination -N3 + P3 - p 2 * E1 + e2 * P1 - e3 * T
  have hrc2 : ∀ n, p (n + 5) = e2 * p (n + 3) + e4 * p (n + 1) + e5 * p n := by
    intro n
    linear_combination hrc n + p (n + 4) * E1 + p (n + 2) * E3 - (e2 * p (n + 3) + e4 * p (n + 1)) * T
  have Q5 : p 5 = e5 := by linear_combination hrc2 0 + e2 * P3 + e4 * P1 + e5 * P0
  have Q6 : p 6 = 0 := by linear_combination hrc2 1 + e2 * P4 + e4 * P2 + e5 * P1
  have Q7 : p 7 = e2 * e5 := by linear_combination hrc2 2 + e2 * Q5 + e4 * P3 + e5 * P2
  have Q8 : p 8 = 0 := by linear_combination hrc2 3 + e2 * Q6 + e4 * P4 + e5 * P3
  have Q9 : p 9 = e2 ^ 2 * e5 + e4 * e5 := by linear_combination hrc2 4 + e2 * Q7 + e4 * Q5 + e5 * P4
  have Q11 : p 11 = e4 * e2 * e5 := by linear_combination hrc2 6 + e2 * P9 + e4 * Q7 + e5 * Q6
  have Q13 : p 13 = e2 * e4 * e2 * e5 := by linear_combination hrc2 8 + e2 * Q11 + e4 * P9 + e5 * Q8
  have e5ne : e5 ≠ 0 := by
    simp only [he5]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (root_ne _ h0) (root_ne _ h1))
      (root_ne _ h2)) (root_ne _ h3)) (root_ne _ h4)
  have R1 : (e2 ^ 2 + e4) * e5 = 0 := by linear_combination P9 - Q9
  have E4 : e4 = e2 ^ 2 := by
    have := (mul_eq_zero.1 R1).resolve_right e5ne
    linear_combination this - e2 ^ 2 * T
  have R2 : e2 ^ 4 * e5 = 0 := by linear_combination P13 - Q13 - e2 ^ 2 * e5 * E4
  have E2 : e2 = 0 := by
    have h24 := (mul_eq_zero.1 R2).resolve_right e5ne
    exact (pow_eq_zero_iff (four_ne_zero)).1 h24
  have E4' : e4 = 0 := by rw [E4, E2]; ring
  have f0 : x0 ^ 5 = e5 := by linear_combination k0 + x0 ^ 4 * E1 - x0 ^ 3 * E2 + x0 ^ 2 * E3 - x0 * E4'
  have f1 : x1 ^ 5 = e5 := by linear_combination k1 + x1 ^ 4 * E1 - x1 ^ 3 * E2 + x1 ^ 2 * E3 - x1 * E4'
  apply hne
  have g : ∀ t : K, t ^ 23 = 1 → t = (t ^ 5) ^ 14 := by
    intro t ht
    calc t = (t ^ 23) ^ 3 * t := by rw [ht]; ring
      _ = (t ^ 5) ^ 14 := by ring
  rw [g x0 h0, g x1 h1, f0, f1]

lemma five_roots (x0 x1 x2 x3 x4 : K) (h0 : x0 ^ 23 = 1) (h1 : x1 ^ 23 = 1) (h2 : x2 ^ 23 = 1)
    (h3 : x3 ^ 23 = 1) (h4 : x4 ^ 23 = 1) (h : x0 + x1 + x2 + x3 + x4 = 0) : False := by
  have T := two0 (K := K)
  by_cases a01 : x0 = x1
  · exact three_roots x2 x3 x4 h2 h3 h4 (by linear_combination h - a01 - x1 * T)
  by_cases a02 : x0 = x2
  · exact three_roots x1 x3 x4 h1 h3 h4 (by linear_combination h - a02 - x2 * T)
  by_cases a03 : x0 = x3
  · exact three_roots x1 x2 x4 h1 h2 h4 (by linear_combination h - a03 - x3 * T)
  by_cases a04 : x0 = x4
  · exact three_roots x1 x2 x3 h1 h2 h3 (by linear_combination h - a04 - x4 * T)
  exact five_distinct x0 x1 x2 x3 x4 h0 h1 h2 h3 h4 a01 h

lemma relD (w : K) (hw : w ^ 23 = 1) (hg : w ^ 11 + w ^ 9 + w ^ 7 + w ^ 6 + w ^ 5 + w + 1 = 0)
    (d : ℕ) (hd0 : 0 < d) (hd : d < 23) :
    ∃ t3 t4 t5 t6 t7 : ℕ, 1 + w ^ d + w ^ t3 + w ^ t4 + w ^ t5 + w ^ t6 + w ^ t7 = 0 := by
  have T := two0 (K := K)
  interval_cases d
  · exact ⟨5, 6, 7, 9, 11, by linear_combination (1) * hg + (0) * hw + (0) * T⟩
  · exact ⟨3, 4, 5, 11, 14, by linear_combination (w^3 + w + 1) * hg + (0) * hw + (-w^12 - w^10 - w^9 - w^8 - w^7 - w^6 - w) * T⟩
  · exact ⟨5, 7, 10, 12, 13, by linear_combination (w^2 + w + 1) * hg + (0) * hw + (-w^11 - w^9 - w^8 - w^7 - w^6 - w^2 - w) * T⟩
  · exact ⟨2, 3, 5, 11, 14, by linear_combination (w^3 + w + 1) * hg + (0) * hw + (-w^12 - w^10 - w^9 - w^8 - w^7 - w^6 - w) * T⟩
  · exact ⟨1, 6, 7, 9, 11, by linear_combination (1) * hg + (0) * hw + (0) * T⟩
  · exact ⟨1, 5, 7, 9, 11, by linear_combination (1) * hg + (0) * hw + (0) * T⟩
  · exact ⟨1, 5, 6, 9, 11, by linear_combination (1) * hg + (0) * hw + (0) * T⟩
  · exact ⟨2, 4, 12, 13, 15, by linear_combination (w^4 + w + 1) * hg + (0) * hw + (-w^11 - w^10 - w^9 - w^7 - w^6 - w^5 - w) * T⟩
  · exact ⟨1, 5, 6, 7, 11, by linear_combination (1) * hg + (0) * hw + (0) * T⟩
  · exact ⟨3, 5, 7, 12, 13, by linear_combination (w^2 + w + 1) * hg + (0) * hw + (-w^11 - w^9 - w^8 - w^7 - w^6 - w^2 - w) * T⟩
  · exact ⟨1, 5, 6, 7, 9, by linear_combination (1) * hg + (0) * hw + (0) * T⟩
  · exact ⟨3, 5, 7, 10, 13, by linear_combination (w^2 + w + 1) * hg + (0) * hw + (-w^11 - w^9 - w^8 - w^7 - w^6 - w^2 - w) * T⟩
  · exact ⟨3, 5, 7, 10, 12, by linear_combination (w^2 + w + 1) * hg + (0) * hw + (-w^11 - w^9 - w^8 - w^7 - w^6 - w^2 - w) * T⟩
  · exact ⟨2, 3, 4, 5, 11, by linear_combination (w^3 + w + 1) * hg + (0) * hw + (-w^12 - w^10 - w^9 - w^8 - w^7 - w^6 - w) * T⟩
  · exact ⟨2, 4, 8, 12, 13, by linear_combination (w^4 + w + 1) * hg + (0) * hw + (-w^11 - w^10 - w^9 - w^7 - w^6 - w^5 - w) * T⟩
  · exact ⟨1, 3, 4, 7, 8, by linear_combination (w^5 + w^3 + 1) * hg + (0) * hw + (-w^14 - w^12 - w^11 - w^10 - w^9 - w^6 - w^5) * T⟩
  · exact ⟨1, 4, 10, 11, 12, by linear_combination (w^6 + w^4 + 1) * hg + (0) * hw + (-w^15 - w^13 - w^11 - w^9 - w^7 - w^6 - w^5) * T⟩
  · exact ⟨3, 6, 8, 11, 12, by linear_combination (w^7 + w^5 + w^2 + w + 1) * hg + (0) * hw + (-w^16 - w^14 - w^13 - w^12 - w^11 - w^10 - w^9 - w^8 - 2*w^7 - w^6 - w^5 - w^2 - w) * T⟩
  · exact ⟨1, 5, 8, 12, 14, by linear_combination (w^8 + w^6 + 1) * hg + (0) * hw + (-w^17 - w^15 - w^13 - w^11 - w^9 - w^7 - w^6) * T⟩
  · exact ⟨2, 4, 7, 9, 10, by linear_combination (w^9 + w^7 + w^4 + w + 1) * hg + (0) * hw + (-w^18 - w^16 - w^15 - w^14 - w^13 - w^12 - w^11 - w^10 - w^9 - w^8 - w^7 - w^6 - w^5 - w) * T⟩
  · exact ⟨1, 2, 3, 9, 12, by linear_combination (w^10 + w^8 + w^5 + w^2 + 1) * hg + (0) * hw + (-w^19 - w^17 - w^16 - w^15 - w^14 - w^13 - 2*w^11 - w^10 - w^9 - w^8 - w^7 - w^6 - w^5) * T⟩
  · exact ⟨4, 5, 6, 8, 10, by linear_combination (w^11 + w^9 + w^6 + w^3 + w^2 + w + 1) * hg + (0) * hw + (-w^20 - w^18 - w^17 - w^16 - w^15 - w^14 - w^13 - 2*w^12 - 2*w^11 - w^10 - 2*w^9 - w^8 - 2*w^7 - w^6 - w^3 - w^2 - w) * T⟩

lemma pairW (w : K) (hw : w ^ 23 = 1) (hg : w ^ 11 + w ^ 9 + w ^ 7 + w ^ 6 + w ^ 5 + w + 1 = 0)
    (i j : ℕ) (hij : i % 23 ≠ j % 23) :
    ∃ t3 t4 t5 t6 t7 : ℕ, w ^ i + w ^ j + w ^ t3 + w ^ t4 + w ^ t5 + w ^ t6 + w ^ t7 = 0 := by
  obtain ⟨t3, t4, t5, t6, t7, ht⟩ := relD w hw hg ((j % 23 + 23 - i % 23) % 23) (by omega) (by omega)
  refine ⟨i + t3, i + t4, i + t5, i + t6, i + t7, ?_⟩
  have hj : w ^ j = w ^ i * w ^ ((j % 23 + 23 - i % 23) % 23) := by
    rw [← pow_add, pow_red w hw j, pow_red w hw (i + _)]
    congr 1
    omega
  rw [hj, pow_add, pow_add, pow_add, pow_add, pow_add]
  linear_combination w ^ i * ht

lemma pairZ (z : K) (hz : IsPrimitiveRoot z 23) (i j : ℕ) (hij : i % 23 ≠ j % 23) :
    ∃ t3 t4 t5 t6 t7 : ℕ, z ^ i + z ^ j + z ^ t3 + z ^ t4 + z ^ t5 + z ^ t6 + z ^ t7 = 0 := by
  have T := two0 (K := K)
  have hz23 : z ^ 23 = 1 := hz.pow_eq_one
  have hgeo := hz.geom_sum_eq_zero (by norm_num : 1 < 23)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hgeo
  have hprod : (z ^ 11 + z ^ 9 + z ^ 7 + z ^ 6 + z ^ 5 + z + 1) *
      (z ^ 11 + z ^ 10 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 2 + 1) = 0 := by
    linear_combination hgeo + (z^17 + z^16 + z^15 + z^13 + z^12 + 3*z^11 + z^10 + z^9 + z^7 + z^6 + z^5) * T
  rcases mul_eq_zero.1 hprod with hg1 | hg2
  · exact pairW z hz23 hg1 i j hij
  · set w := z ^ 22 with hwdef
    have hwz : w * z = 1 := by rw [hwdef, ← pow_succ, hz23]
    have hw : w ^ 23 = 1 := by rw [hwdef, ← pow_mul, mul_comm, pow_mul, hz23, one_pow]
    have hg : w ^ 11 + w ^ 9 + w ^ 7 + w ^ 6 + w ^ 5 + w + 1 = 0 := by
      linear_combination w ^ 11 * hg2 + (-w^10*z^10 - w^10*z^9 - w^10*z^5 - w^10*z^4 - w^10*z^3 - w^10*z - w^9*z^9 - w^9*z^8 - w^9*z^4 - w^9*z^3 - w^9*z^2 - w^9 - w^8*z^8 - w^8*z^7 - w^8*z^3 - w^8*z^2 - w^8*z - w^7*z^7 - w^7*z^6 - w^7*z^2 - w^7*z - w^7 - w^6*z^6 - w^6*z^5 - w^6*z - w^6 - w^5*z^5 - w^5*z^4 - w^5 - w^4*z^4 - w^4*z^3 - w^3*z^3 - w^3*z^2 - w^2*z^2 - w^2*z - w*z - w - 1) * hwz
    obtain ⟨t3, t4, t5, t6, t7, ht⟩ := pairW w hw hg (22 * i) (22 * j) (by omega)
    refine ⟨22 * t3, 22 * t4, 22 * t5, 22 * t6, 22 * t7, ?_⟩
    have cv : ∀ n : ℕ, w ^ n = z ^ (22 * n) := fun n => by rw [hwdef, ← pow_mul]
    have ci : ∀ n : ℕ, w ^ (22 * n) = z ^ n := fun n => by
      rw [cv, pow_red z hz23, pow_red z hz23 n]
      congr 1
      omega
    rw [ci, ci, cv, cv, cv, cv, cv] at ht
    exact ht

end OMA_W232c

open OMA_W232c in
theorem OMA.solution : type_of% @OMA.S_mo_264513.main := by
  intro K _ _ z hz a
  have T := two0 (K := K)
  have hz23 : z ^ 23 = 1 := hz.pow_eq_one
  have Ladd : ∀ x y : K, OMA.S_mo_264513.linearized a (x + y) =
      OMA.S_mo_264513.linearized a x + OMA.S_mo_264513.linearized a y := by
    intro x y
    unfold OMA.S_mo_264513.linearized
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_pow_char_pow, mul_add]
  have hfix : ∀ t : K, t ^ 23 = 1 → t ^ 2048 = t := by
    intro t ht
    calc t ^ 2048 = (t ^ 23) ^ 89 * t := by ring
      _ = t := by rw [ht]; ring
  constructor
  · intro h
    have root : ∀ n : ℕ, (OMA.S_mo_264513.linearized a (z ^ n)) ^ 23 = 1 := by
      intro n
      rw [pow_red z hz23 n]
      exact h ⟨n % 23, Nat.mod_lt _ (by norm_num)⟩
    refine ⟨?_, ?_⟩
    · have key : ∀ n : ℕ, ∑ i : Fin 11, (a i ^ 2048 - a i) * (z ^ n) ^ (2 ^ i.val) = 0 := by
        intro n
        have e1 := hfix _ (root n)
        have e2 : (OMA.S_mo_264513.linearized a (z ^ n)) ^ 2048 =
            ∑ i : Fin 11, a i ^ 2048 * (z ^ n) ^ (2 ^ i.val) := by
          unfold OMA.S_mo_264513.linearized
          rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, sum_pow_char_pow]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          congr 1
          have hzm : (z ^ n) ^ 23 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz23, one_pow]
          have ht : ((z ^ n) ^ (2 ^ i.val)) ^ 23 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]
          have := hfix _ ht
          rw [show (2 ^ 11 : ℕ) = 2048 by norm_num]
          exact this
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← e2, e1]
        unfold OMA.S_mo_264513.linearized
        ring
      let v : Fin 11 → K := fun i => z ^ (2 ^ i.val % 23)
      have hv : Function.Injective v := by
        intro i k hik
        have := hz.pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hik
        exact (by decide : ∀ i k : Fin 11, 2 ^ i.val % 23 = 2 ^ k.val % 23 → i = k) i k this
      have hb : Matrix.vecMul (fun i => a i ^ 2048 - a i) (Matrix.vandermonde v) = 0 := by
        funext j
        simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply, v]
        rw [← key j.val]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← pow_red z hz23, ← pow_mul, ← pow_mul, mul_comm]
      have := Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.2 hv) hb
      intro i
      have := congrFun this i
      simpa [sub_eq_zero] using this
    · have ex : ∀ j : Fin 23, ∃ k : Fin 23,
          OMA.S_mo_264513.linearized a (z ^ j.val) = z ^ k.val := by
        intro j
        obtain ⟨k, hk, e⟩ := hz.eq_pow_of_pow_eq_one (h j)
        exact ⟨⟨k, hk⟩, e.symm⟩
      choose τ hτ using ex
      have inj : Function.Injective τ := by
        intro i j hij
        by_contra hne
        have hmod : i.val % 23 ≠ j.val % 23 := by
          rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
          exact fun h => hne (Fin.ext h)
        obtain ⟨t3, t4, t5, t6, t7, ht⟩ := pairZ z hz i.val j.val hmod
        have L0 : OMA.S_mo_264513.linearized a 0 = 0 := by
          unfold OMA.S_mo_264513.linearized
          simp
        have hL := congrArg (OMA.S_mo_264513.linearized a) ht
        rw [L0, Ladd, Ladd, Ladd, Ladd, Ladd, Ladd, hτ i, hτ j, hij] at hL
        exact five_roots _ _ _ _ _ (root t3) (root t4) (root t5) (root t6) (root t7)
          (by linear_combination hL - z ^ (τ j).val * T)
      exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp inj), fun j => hτ j⟩
  · rintro ⟨_, σ, hσ⟩ j
    rw [hσ j, ← pow_mul, mul_comm, pow_mul, hz23, one_pow]

