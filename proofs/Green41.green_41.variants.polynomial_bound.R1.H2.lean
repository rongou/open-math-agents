import OMAReductions.R_Green41_green_41_variants_polynomial_bound_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
Kravitz and Leng, “Quantitative pyjama,” Lemma 7.2 (arXiv:2510.17744).
Use a symmetric pair of rotations per positive index to represent the quotient
of a least common multiple by a gcd; the quotients have gcd one. Reducing
Bézout coefficients modulo a positive pivot keeps their magnitudes polynomial.
-/

open Finset


private def bet (i a b : ℕ) := Nat.lcm a b / Nat.gcd i (Nat.lcm a b)

private theorem bet_gcd {n : ℕ} (hn : 0 < n) (a b : Fin n → ℕ)
    (ha : ∀ i, 0 < a i ∧ a i ≤ n) (hb : ∀ i, 0 < b i ∧ b i ≤ n) :
    (univ : Finset (Fin n)).gcd (fun i => bet (i.val + 1) (a i) (b i)) = 1 := by
  classical
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  let i := p ^ Nat.log p n
  have hip : 0 < i := pow_pos hp.pos _
  have hin : i ≤ n := Nat.pow_log_le_self p hn.ne'
  let j : Fin n := ⟨i-1, by omega⟩
  have hj : j.val+1 = i := by dsimp [j]; omega
  have hd := (Finset.dvd_gcd_iff.mp hpd) j (mem_univ j)
  rw [hj, bet] at hd
  let l := Nat.lcm (a j) (b j)
  have hp1 : (a j).factorization p ≤ Nat.log p n :=
    Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (ha j).1 (Nat.ordProj_dvd (a j) p)).trans (ha j).2)
  have hp2 : (b j).factorization p ≤ Nat.log p n :=
    Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (hb j).1 (Nat.ordProj_dvd (b j) p)).trans (hb j).2)
  have hl : 0 < l := Nat.lcm_pos (ha j).1 (hb j).1
  have hlf : l.factorization p ≤ Nat.log p n := by
    simp [l, Nat.factorization_lcm (ha j).1.ne' (hb j).1.ne', max_le hp1 hp2]
  have hif : i.factorization p = Nat.log p n := Nat.factorization_pow_self hp
  have hq : (l / i.gcd l).factorization p = 0 := by
    rw [Nat.factorization_div (Nat.gcd_dvd_right i l), Finsupp.tsub_apply,
      Nat.factorization_gcd hip.ne' hl.ne', Finsupp.inf_apply, hif,
      min_eq_right hlf, tsub_self]
  have hqp : 0 < l / i.gcd l := Nat.div_pos
    (Nat.le_of_dvd hl (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hl)
  exact ((Nat.factorization_eq_zero_iff _ _).mp hq).resolve_left (not_not.mpr hp)
    |>.elim (fun nd => nd hd) (fun hz => hqp.ne' hz)

private theorem bezout_finset {α : Type*} (s : Finset α) (β : α → ℕ) :
    ∃ c : α → ℤ, ∑ i ∈ s, c i * (β i : ℤ) = ((s.gcd β : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih
    let d := s.gcd β
    let c : α → ℤ := fun i =>
      if i = a then Nat.gcdA (β a) d else Nat.gcdB (β a) d * v i
    refine ⟨c, ?_⟩
    rw [Finset.sum_insert ha, Finset.gcd_insert]
    have he : (∑ i ∈ s, c i * (β i : ℤ)) =
        (∑ i ∈ s, Nat.gcdB (β a) d * (v i * (β i : ℤ))) := by
      apply sum_congr rfl
      intro i hi
      have hn : i ≠ a := fun e => ha (e ▸ hi)
      simp only [c, if_neg hn]
      ring
    rw [he, ← Finset.mul_sum, hv]
    change c a * (β a : ℤ) + (β a).gcdB d * (d : ℤ) = ((Nat.gcd (β a) d : ℕ) : ℤ)
    rw [Nat.gcd_eq_gcd_ab]
    simp [c, d, mul_comm]

private theorem bounded_bezout {n : ℕ} (hn : 0 < n) (β : Fin n → ℕ)
    (hβ : ∀ i, 0 < β i ∧ β i ≤ n^2)
    (hg : (univ : Finset (Fin n)).gcd β = 1) :
    ∃ γ : Fin n → ℤ, (∑ i, γ i * (β i : ℤ)) = 1 ∧ ∀ i, |γ i| ≤ (n : ℤ)^5 := by
  classical
  obtain ⟨c, hc⟩ := bezout_finset (univ : Finset (Fin n)) β
  rw [hg] at hc
  let j : Fin n := ⟨0, hn⟩
  let d : ℤ := β j
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (hβ j).1
  let e : Fin n → ℤ := fun i => c i / d
  let r : Fin n → ℤ := fun i => c i % d
  have hfun (i : Fin n) : c i = r i + d * e i := by
    exact (Int.emod_add_mul_ediv (c i) d).symm
  let γ : Fin n → ℤ := fun i => r i + if i = j then (∑ k, e k * (β k : ℤ)) else 0
  have hγ : ∑ i, γ i * (β i : ℤ) = 1 := by
    calc
      _ = (∑ i, r i * (β i : ℤ)) + (∑ i, (if i = j then (∑ k, e k * (β k : ℤ)) else 0) * (β i : ℤ)) := by
        simp only [γ, add_mul, sum_add_distrib]
      _ = (∑ i, r i * (β i : ℤ)) + d * (∑ k, e k * (β k : ℤ)) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true, d]
        ring
      _ = ∑ i, c i * (β i : ℤ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [hfun i]
        ring
      _ = 1 := hc
  have hr (i : Fin n) : 0 ≤ r i ∧ r i < d :=
    ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
  have hBn : (d : ℤ) ≤ (n : ℤ)^2 := by dsimp [d]; exact_mod_cast (hβ j).2
  have hN : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hN4 : (1 : ℤ) ≤ (n : ℤ)^4 := one_le_pow₀ hN
  have h24 : (n : ℤ)^2 ≤ (n : ℤ)^5 := pow_le_pow_right₀ hN (by decide)
  refine ⟨γ, hγ, fun i => ?_⟩
  by_cases hij : i = j
  · subst i
    let s := (univ : Finset (Fin n)).erase j
    have hs : (∑ k ∈ s, r k * (β k : ℤ)) + γ j * d = 1 := by
      have h := sum_erase_add (univ : Finset (Fin n))
        (fun k => γ k * (β k : ℤ)) (mem_univ j)
      rw [hγ] at h
      convert h using 2
      apply sum_congr rfl
      intro k hk
      have hn : k ≠ j := (mem_erase.mp hk).1
      simp [γ, hn]
    have hbound : 0 ≤ (∑ k ∈ s, r k * (β k : ℤ)) ∧
        (∑ k ∈ s, r k * (β k : ℤ)) ≤ ((n : ℤ)-1) * (n : ℤ)^4 := by
      constructor
      · exact sum_nonneg (fun k _ => mul_nonneg (hr k).1 (by positivity))
      · calc
          _ ≤ ∑ _k ∈ s, (n : ℤ)^4 := by
            apply sum_le_sum
            intro k _
            have hb : (β k : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast (hβ k).2
            calc
              _ ≤ (n : ℤ)^2 * (n : ℤ)^2 :=
                mul_le_mul ((hr k).2.le.trans hBn) hb (by positivity) (by positivity)
              _ = _ := by ring
          _ = _ := by
            have hcard : s.card + 1 = n := by
              simpa only [Finset.card_univ, Fintype.card_fin] using card_erase_add_one (mem_univ j)
            have hz : (s.card : ℤ) = n - 1 := by omega
            rw [sum_const, nsmul_eq_mul, hz]
    have hmul : |γ j| ≤ |γ j * d| := by
      rw [abs_mul, abs_of_pos hd]
      exact le_mul_of_one_le_right (abs_nonneg _) (by omega)
    apply hmul.trans
    rw [abs_le]
    constructor <;> nlinarith [hbound.1, hbound.2, hN4]
  · simpa [γ, hij, abs_of_nonneg (hr i).1] using ((hr i).2.le.trans (hBn.trans h24))

private theorem bet_pos {i a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < bet i a b := by
  let l := Nat.lcm a b
  have hl : 0 < l := Nat.lcm_pos ha hb
  exact Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ hl)

private theorem bet_le {i a b n : ℕ} (ha : 0 < a ∧ a ≤ n) (hb : 0 < b ∧ b ≤ n) :
    bet i a b ≤ n^2 := by
  calc
    bet i a b ≤ Nat.lcm a b := Nat.div_le_self _ _
    _ ≤ a*b := Nat.lcm_le_mul ha.1 hb.1
    _ ≤ n*n := Nat.mul_le_mul ha.2 hb.2
    _ = _ := (pow_two _).symm

private theorem pair_dvd (i a b : ℕ) :
    a ∣ i * bet i a b ∧ b ∣ i * bet i a b := by
  let l := Nat.lcm a b
  let d := i.gcd l
  have hi : i / d * d = i := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hl : l / d * d = l := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he : i * (l/d) = l * (i/d) := calc
      _ = (i/d*d)*(l/d) := by rw [hi]
      _ = (l/d*d)*(i/d) := by ring
      _ = _ := by rw [hl]
  change a ∣ i*(l/d) ∧ b ∣ i*(l/d)
  rw [he]
  exact ⟨(Nat.dvd_lcm_left a b).trans (dvd_mul_right _ _),
    (Nat.dvd_lcm_right a b).trans (dvd_mul_right _ _)⟩

private noncomputable def alpha {n : ℕ} (i : Fin n) : ℝ :=
  Real.arccos (1/(2*((i.val : ℝ)+1)))

private theorem ahyp {n : ℕ} (i : Fin n) : 0 < 1/(2*((i.val : ℝ)+1)) ∧
    1/(2*((i.val : ℝ)+1)) < 1 := by
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    have hi : 0 ≤ (i.val : ℝ) := by positivity
    linarith

private theorem alpha_pos {n : ℕ} (i : Fin n) : 0 < alpha i :=
  Real.arccos_pos.mpr (ahyp i).2

private theorem alpha_inj {n : ℕ} : Function.Injective (alpha : Fin n → ℝ) := by
  intro i j h
  have h' : 1/(2*((i.val : ℝ)+1)) = 1/(2*((j.val : ℝ)+1)) :=
    Real.strictAntiOn_arccos.injOn ⟨by linarith [(ahyp i).1], (ahyp i).2.le⟩
      ⟨by linarith [(ahyp j).1], (ahyp j).2.le⟩ h
  field_simp at h'
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

private noncomputable def angle {n : ℕ} (p : Fin n × Bool) : ℝ :=
  if p.2 then alpha p.1 else -alpha p.1

private theorem angle_inj {n : ℕ} : Function.Injective (angle : Fin n × Bool → ℝ) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hi := alpha_pos i
  have hj := alpha_pos j
  cases x <;> cases y <;> simp [angle] at h <;>
    first | (exact Prod.ext (alpha_inj h) rfl) | linarith

private theorem exp_pair {n : ℕ} (i : Fin n) :
    Complex.exp ((angle (i, true) : ℂ) * Complex.I) +
      Complex.exp ((angle (i, false) : ℂ) * Complex.I) =
      1 / ((i.val : ℂ)+1) := by
  simp only [angle, if_true, if_false, Bool.false_eq_true,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  rw [show Complex.cos (alpha i) = ((Real.cos (alpha i)) : ℂ) by simp]
  have hcos : Real.cos (alpha i) = 1/(2*((i.val : ℝ)+1)) :=
    Real.cos_arccos (by linarith [(ahyp i).1]) (ahyp i).2.le
  rw [hcos]
  push_cast
  have hv : (i.val : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero i.val)
  field_simp
  all_goals ring

private theorem weighted_pairs {n : ℕ} (hn : 0 < n) (m : Fin n × Bool → ℕ)
    (hm : ∀ p, 0 < m p ∧ m p ≤ n) :
    ∃ c : Fin n × Bool → ℤ,
      (∑ p, ((c p : ℂ) * (m p : ℂ)) * Complex.exp ((angle p : ℂ)*Complex.I)) = 1 ∧
      ∀ p, |(c p : ℝ)| * (m p : ℝ) ≤ (n : ℝ)^8 := by
  classical
  let a : Fin n → ℕ := fun i => m (i, true)
  let b : Fin n → ℕ := fun i => m (i, false)
  let β : Fin n → ℕ := fun i => bet (i.val+1) (a i) (b i)
  have hβ (i : Fin n) : 0 < β i ∧ β i ≤ n^2 :=
    ⟨bet_pos (hm (i,true)).1 (hm (i,false)).1, bet_le (hm (i,true)) (hm (i,false))⟩
  obtain ⟨γ, hγ, hγb⟩ := bounded_bezout hn β hβ (bet_gcd hn a b (fun i => hm _) (fun i => hm _))
  let z : Fin n → ℕ := fun i => (i.val+1)*β i
  have hdiv (p : Fin n × Bool) : m p ∣ z p.1 := by
    rcases p with ⟨i,t⟩
    cases t
    · exact (pair_dvd (i.val+1) (a i) (b i)).2
    · exact (pair_dvd (i.val+1) (a i) (b i)).1
  let c : Fin n × Bool → ℤ := fun p => γ p.1 * ((z p.1 / m p : ℕ) : ℤ)
  have hc (p : Fin n × Bool) : c p * (m p : ℤ) = γ p.1 * (z p.1 : ℤ) := by
    change γ p.1 * ((z p.1 / m p : ℕ) : ℤ) * (m p : ℤ) = _
    rw [mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (hdiv p)]
  have hcC (p : Fin n × Bool) : (c p : ℂ) * (m p : ℂ) = (γ p.1 : ℂ) * (z p.1 : ℂ) := by
    exact_mod_cast hc p
  refine ⟨c, ?_, ?_⟩
  · simp only [hcC]
    rw [Fintype.sum_prod_type]
    have hs (i : Fin n) :
        ∑ t : Bool, (γ i : ℂ) * (z i : ℂ) * Complex.exp ((angle (i,t) : ℂ)*Complex.I)
          = (γ i : ℂ) * (β i : ℂ) := by
      have he : (∑ t : Bool, Complex.exp ((angle (i,t) : ℂ)*Complex.I)) =
          1 / ((i.val : ℂ)+1) := by
        rw [Fintype.sum_bool]
        exact exp_pair i
      rw [← Finset.mul_sum, he]
      have hv : (i.val : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i.val)
      simp only [z, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    simp only [hs]
    exact_mod_cast hγ
  · intro p
    have hterm : |(c p : ℝ)| * (m p : ℝ) = |(γ p.1 : ℝ)| * (z p.1 : ℝ) := by
      have hcr : (c p : ℝ) * (m p : ℝ) = (γ p.1 : ℝ) * (z p.1 : ℝ) := by
        exact_mod_cast hc p
      simpa [abs_mul] using congrArg abs hcr
    rw [hterm]
    have hgb : |(γ p.1 : ℝ)| ≤ (n : ℝ)^5 := by exact_mod_cast hγb p.1
    have hz : (z p.1 : ℝ) ≤ (n : ℝ)^3 := by
      have hi : p.1.val + 1 ≤ n := Nat.succ_le_of_lt p.1.isLt
      have hzn : z p.1 ≤ n^3 := calc
        z p.1 ≤ n*n^2 := Nat.mul_le_mul hi (hβ p.1).2
        _ = _ := by ring
      exact_mod_cast hzn
    calc
      _ ≤ (n : ℝ)^5 * (n : ℝ)^3 := mul_le_mul hgb hz (by positivity) (by positivity)
      _ = _ := by ring

private theorem rotation_certificate_large (n : ℕ) (hn : 2 ≤ n) : ∃ V : Finset ℝ, V.card ≤ 2*n ∧
    ∀ m : V → ℕ, (∀ j, 0 < m j ∧ m j ≤ n) →
      ∃ c : V → ℤ,
        (∑ j, ((c j : ℂ) * (m j : ℂ)) * Complex.exp (((j : ℝ) : ℂ) * Complex.I)) = 1 ∧
        (∑ j, |(c j : ℝ)| * (m j : ℝ)) ≤ (n : ℝ)^10 := by
  classical
  let V : Finset ℝ := (univ : Finset (Fin n × Bool)).map ⟨angle, angle_inj⟩
  let f : Fin n × Bool → V := fun p => ⟨angle p, mem_map.mpr ⟨p, mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact angle_inj (congrArg Subtype.val h)
    · intro v
      obtain ⟨p, _, hp⟩ := mem_map.mp v.property
      exact ⟨p, Subtype.ext hp⟩
  let e := Equiv.ofBijective f hf
  refine ⟨V, ?_, ?_⟩
  · simp [V, mul_comm]
  · intro m hm
    obtain ⟨c, hc, hb⟩ := weighted_pairs (by omega : 0 < n) (m ∘ e) (fun p => hm (e p))
    refine ⟨c ∘ e.symm, ?_, ?_⟩
    · rw [← Fintype.sum_equiv e]
      · exact hc
      · intro p
        simp [e, f]
    · calc
        _ = ∑ p : Fin n × Bool, |(c p : ℝ)| * (m (e p) : ℝ) := by
          symm
          apply Fintype.sum_equiv e
          intro p
          simp
        _ ≤ ∑ _p : Fin n × Bool, (n : ℝ)^8 := sum_le_sum (fun p _ => hb p)
        _ = 2 * (n : ℝ)^9 := by simp; ring
        _ ≤ (n : ℝ)^10 := by
          have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
          calc
            _ ≤ (n : ℝ) * (n : ℝ)^9 := mul_le_mul_of_nonneg_right hn' (by positivity)
            _ = _ := by ring

private theorem rotation_certificate (n : ℕ) (hn : 0 < n) : ∃ V : Finset ℝ, V.card ≤ 2*n ∧
    ∀ m : V → ℕ, (∀ j, 0 < m j ∧ m j ≤ n) →
      ∃ c : V → ℤ,
        (∑ j, ((c j : ℂ) * (m j : ℂ)) * Complex.exp (((j : ℝ) : ℂ) * Complex.I)) = 1 ∧
        (∑ j, |(c j : ℝ)| * (m j : ℝ)) ≤ (n : ℝ)^10 := by
  by_cases he : n = 1
  · subst n
    classical
    let V : Finset ℝ := {0}
    let zero : V := ⟨0, mem_singleton_self _⟩
    let _ : Unique V := ⟨⟨zero⟩, fun a => Subtype.ext (mem_singleton.mp a.property)⟩
    refine ⟨V, by simp [V], fun m hm => ⟨fun _ => 1, ?_, ?_⟩⟩
    have hv : ∀ j, m j = 1 := fun j => by have := hm j; omega
    · simp [hv, show (default : V).val = 0 from rfl]
    · simpa using (hm default).2
  · exact rotation_certificate_large n (by omega)


theorem OMA.solution : OMA.R_Green41_green_41_variants_polynomial_bound_R1.H2 :=
  rotation_certificate

