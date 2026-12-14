import OMAStatements.S_mo_444881
import Mathlib

open OMA.S_mo_444881
open scoped BigOperators

namespace OMA.P_mo_444881

lemma sep (r : ℕ) (F : Type) [Field F]
    (T : ℕ → QSeries F → QSeries F)
    (f : Fin r → QSeries F) (lam : Fin r → ℕ → F)
    (ht : ∀ n, 1 ≤ n → IsLinearOp (T n))
    (hf : ∀ i, IsNormalizedEigenform T (f i) (lam i))
    (hd : ∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ lam i n ≠ lam j n) :
    LinIndepQSeries f := by
  classical
  have maprel (s : Finset (Fin r)) (c : Fin r → F) (n : ℕ) (hn : 1 ≤ n)
      (k : ℕ) :
      T n (fun z => ∑ i ∈ s, c i * f i z) k =
        ∑ i ∈ s, c i * (lam i n * f i k) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz := congrFun ((ht n hn).2 0 (fun _ => (0 : F))) k
      simpa using hz
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [(ht n hn).1, (ht n hn).2, (hf a).2 n hn]
      simp only [ih]
  have aux (s : Finset (Fin r)) : ∀ c : Fin r → F,
      (∀ k, ∑ i ∈ s, c i * f i k = 0) → ∀ i ∈ s, c i = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro c hc
      have hs : ∀ i ∈ s, c i = 0 := by
        intro i hi
        have hia : i ≠ a := by rintro rfl; exact ha hi
        obtain ⟨n, hn, hne⟩ := hd i a hia
        have hr (k : ℕ) : ∑ j ∈ insert a s, c j * (lam j n * f j k) = 0 := by
          rw [← maprel _ _ _ hn]
          have he : (fun z => ∑ j ∈ insert a s, c j * f j z) = fun _ => (0 : F) := funext hc
          rw [he]
          have hz := congrFun ((ht n hn).2 0 (fun _ => (0 : F))) k
          simpa using hz
        have hh (k : ℕ) : ∑ j ∈ s, (c j * (lam j n - lam a n)) * f j k = 0 := by
          have h' : ∑ j ∈ insert a s, (c j * (lam j n - lam a n)) * f j k = 0 := by
            calc
              _ = (∑ j ∈ insert a s, c j * (lam j n * f j k)) -
                    lam a n * (∑ j ∈ insert a s, c j * f j k) := by
                      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
              _ = 0 := by rw [hr, hc]; ring
          simpa [Finset.sum_insert ha] using h'
        exact (mul_eq_zero.mp (ih _ hh i hi)).resolve_right (sub_ne_zero.mpr hne)
      have ha0 := hc 1
      rw [Finset.sum_insert ha, (hf a).1, mul_one, Finset.sum_eq_zero (fun i hi => by rw [hs i hi, zero_mul]), add_zero] at ha0
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha0
      · exact hs i hi
  intro c hc i
  exact aux Finset.univ c hc i (Finset.mem_univ i)

lemma equal_dep {r : ℕ} {F : Type} [Field F] (f : Fin r → QSeries F)
    (i j : Fin r) (hij : i ≠ j) (h : f i = f j) : ¬ LinIndepQSeries f := by
  classical
  intro hl
  let c : Fin r → F := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hc : ∀ k, ∑ l, c l * f l k = 0 := by
    intro k
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    simp [ite_mul, h]
  have hz := hl c hc i
  simp [c, hij] at hz

lemma dvd_fold (p : ℕ) (f g : QSeries ℤ) (S : List ℕ)
    (h : ∀ n ∈ S, p ∣ (f n - g n).natAbs) :
    p ∣ pairCongruenceMod f g S := by
  induction S with
  | nil => simp [pairCongruenceMod]
  | cons n S ih =>
    exact Nat.dvd_gcd (h n (by simp)) (ih (fun k hk => h k (by simp [hk])))

end OMA.P_mo_444881

open OMA.P_mo_444881

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_444881.main := by
  classical
  refine ⟨sep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r F _ T f ht hf
    refine ⟨?_, fun hd => sep r F T f f ht (fun i => (hf i).2) hd⟩
    intro hl i j hij
    by_contra hn
    push_neg at hn
    apply equal_dep f i j hij _ hl
    funext n
    by_cases hz : n = 0
    · simp [hz, (hf i).1, (hf j).1]
    · exact hn n (by omega)
  · intro F _ E f h0 h1 hn
    constructor
    · intro hd
      by_contra he
      apply hd
      intro c hc i
      have hzero := hc 0
      simp [Fin.sum_univ_two, h0] at hzero
      have hc0 : c 0 = 0 := hzero.resolve_right he
      have hone := hc 1
      simp [Fin.sum_univ_two, hc0, hn 1 (by decide), h1] at hone
      fin_cases i <;> assumption
    · intro he
      apply equal_dep _ (0 : Fin 2) 1 (by decide)
      simp only [if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0)]
      funext n
      by_cases hz : n = 0
      · simp [hz, h0, he]
      · exact hn n (by omega)
  · intro r f S p hp hS hmod F _ T hpF ht hf
    letI : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hpF
    apply sep r F T _ _ ht hf
    intro i j hij
    by_contra hh
    push_neg at hh
    have hd (a b : Fin r) (hab : a.val < b.val)
        (he : ∀ n, 1 ≤ n → (f a n : F) = (f b n : F)) : False := by
      apply hmod
      have hpair : p ∣ pairCongruenceMod (f a) (f b) S := by
        apply dvd_fold
        intro n hn
        have hz : ((f a n - f b n : ℤ) : F) = 0 := by
          rw [Int.cast_sub, he n (hS n hn), sub_self]
        have hz' := (CharP.intCast_eq_zero_iff F p _).mp hz
        exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hz')
      unfold congruenceModulus
      refine hpair.trans (?_ : pairCongruenceMod (f a) (f b) S ∣ _)
      have hinner := Finset.dvd_prod_of_mem
        (fun j : Fin r => if a.val < j.val then pairCongruenceMod (f a) (f j) S else 1)
        (Finset.mem_univ b)
      rw [if_pos hab] at hinner
      exact hinner.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h hh
    · exact hd j i h (fun n hn => (hh n hn).symm)
  · decide +kernel
  · intro p hp hne F _ hpF h
    letI : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hpF
    have hE : sigma1NoDiv 11 2 = 3 := by decide +kernel
    have hf : f11Coeff 2 = -2 := by decide +kernel
    rw [hE, hf] at h
    have hz : (5 : F) = 0 := by push_cast at h; linear_combination h
    have hd := (CharP.cast_eq_zero_iff F p 5).mp (by exact_mod_cast hz)
    exact hne ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd |>.resolve_left hp.ne_one)
  · constructor
    · decide
    · intro n hn hm
      interval_cases n <;> decide +kernel
  · intro p hp hp5 F _ hpF
    letI : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hpF
    let f : Fin 3 → QSeries F := fun i n => if n = 1 then 1 else if n = 2 then (i.val : F) else 0
    have h2 : (2 : F) ≠ 0 := by
      intro h
      have hd := (CharP.cast_eq_zero_iff F p 2).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    refine ⟨f, by intro i; simp [f], ?_, ?_⟩
    · intro i j hij
      refine ⟨2, by decide, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [f] <;> grind
    · intro hi
      let c : Fin 3 → F := fun i => if i = 1 then -2 else 1
      have hc : ∀ n, ∑ i, c i * f i n = 0 := by
        intro n
        rw [Fin.sum_univ_three]
        by_cases h : n = 1 <;> by_cases h' : n = 2 <;> simp [c, f, h, h'] <;> ring
      have h := hi c hc 0
      simp [c] at h
