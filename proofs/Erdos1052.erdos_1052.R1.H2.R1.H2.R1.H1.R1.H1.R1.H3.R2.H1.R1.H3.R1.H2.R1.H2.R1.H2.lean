import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity


-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1

open scoped BigOperators

/-! Opus-D (@dogaozden): unitary divisor sum = ∏ (1 + p ^ e). -/

private lemma od_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  first
    | exact Nat.factorization_prod_pow_eq_self hn
    | exact Nat.prod_factorization_pow_eq_self hn

private lemma od_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a T ha ih =>
    intro hT he
    have hap : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ T, e p ≠ 0 := fun p hp => he p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors, ih hT' he']
    exact (Finset.insert_eq a T).symm

private lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
        if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
    rw [hins, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  have key : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      try simp only [Finset.mem_coe] at hT ⊢
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
      rw [od_ppe n hn0] at hsd
      have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
      have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hapos hsd.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1)
        (fun h => hq'.2 (h ▸ hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd ⊢
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd'.2.1 hn0)
    · intro T hT
      try simp only [Finset.mem_coe] at hT
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact od_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd
      obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd0 : d ≠ 0 := by omega
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)).ne'
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfe : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ∣ n / d := by
          intro h
          have h1 := Nat.dvd_gcd hpd h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfe p hp])
        _ = d := od_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]

lemma od_upf_iff : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [← od_usum n h2, h1]
    ring
  · rintro ⟨h2, h3⟩
    refine ⟨?_, h2⟩
    have := od_usum n h2
    omega

end ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1




/-!
# The thick repeated-prime branch of Erdős 1052

This proves the exact registered implication from at most twenty repeated odd
primes to at most seven, under the stated fixed simple-prime core and fat-product
bound. It does not assert a solution of the original Erdős 1052 problem.

The proof formalizes the written certificate in desk notes #229823, #229827 and
#229841 by AlfredMelson, with Graham/Mersenne-path and coefficient-recursion
work credited there to sanchan (#24494, #204800, #204813, #204927). The path
extraction also adapts the merged SingleThreeCore proof; attribution is retained
at that component. The finite prime calculation uses elementary divisibility
filters and ordinary kernel-checked decisions. No native decision axiom is used.

The three rational budget cases are h=8 with 6841 in the repeated-prime set,
h=8 without 6841, and h>=9. Their combined path abundance is strictly below two,
contradicting the exact unitary-perfect abundance identity.
-/

-- Component: lean/SelectedPaths.lean
/-!
The path extraction follows the checked SingleThreeCore proof by @ryansolves.
Here each supplier chooses only its least simple odd child, as in the
Graham path bound used in notes #24494 and #229823.
-/

namespace E1052ThickPaths

open scoped BigOperators

def LeastChild (P : Finset ℕ) (c q : ℕ) : Prop :=
  c ∣ q + 1 ∧ ∀ r ∈ P, r ∣ q + 1 → c ≤ r

def Terminal (P : Finset ℕ) (q : ℕ) : Prop :=
  ∀ r ∈ P, ¬ r ∣ q + 1

def pathAbundance (r : ℕ) (xs : List ℕ) : ℚ :=
  ((r::xs).map (fun q : ℕ => 1+1/(q:ℚ))).prod

theorem even_multiplier {c q : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : c ∣ q + 1) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ q + 1 = m*c := by
  obtain ⟨m,hm⟩ := hd
  have hqc : (q + 1) % 2 = 0 := by
    have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    omega
  rw [hm,Nat.mul_mod,Nat.odd_iff.mp (hc.odd_of_ne_two hc2),
    Nat.one_mul,Nat.mod_mod] at hqc
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  exact ⟨m, by omega, Nat.even_iff.mpr hqc, hm.trans (Nat.mul_comm _ _)⟩

theorem child_growth {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {c q : ℕ} (hc : c ∈ P) (hq : q ∈ P) (hd : c ∣ q + 1) :
    2*c ≤ q+1 := by
  obtain ⟨m,hm,_,he⟩ := even_multiplier (hP _ hc).1 (hP _ hc).2
    (hP _ hq).1 (hP _ hq).2 hd
  rw [he]
  exact Nat.mul_le_mul_right c hm

private theorem least_child_exists {P : Finset ℕ} {q : ℕ}
    (h : ¬ Terminal P q) : ∃ c ∈ P, LeastChild P c q := by
  classical
  have hne : (P.filter (fun c => c ∣ q + 1)).Nonempty := by
    unfold Terminal at h
    push Not at h
    obtain ⟨c,hc,hd⟩ := h
    exact ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩⟩
  let c := (P.filter (fun c => c ∣ q+1)).min' hne
  obtain ⟨hc,hd⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  exact ⟨c,hc,hd,fun r hr hrd => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr,hrd⟩)⟩

/-- Follow the unique selected-child suppliers upward inside a finite set. -/
private theorem extract_path {P T : Finset ℕ} (hTP : T ⊆ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (r : ℕ) (hr : r ∈ T) :
    ∃ xs : List ℕ, List.IsChain (LeastChild P) (r::xs) ∧ (r::xs).Nodup ∧
      (∀ v ∈ r::xs, v ∈ T ∧ r ≤ v) ∧
      (∀ v ∈ r::xs, ∀ q ∈ T, LeastChild P v q → q ∈ r::xs) := by
  classical
  by_cases hex : ∃ s ∈ T, LeastChild P r s
  · obtain ⟨s,hs,hedge⟩ := hex
    have hg := child_growth hP (hTP hr) (hTP hs) hedge.1
    have hr2 := (hP _ (hTP hr)).1.two_le
    have hrs : r < s := by omega
    obtain ⟨xs,hchain,hnd,hin,hsafe⟩ := extract_path hTP hP hUnique s hs
    refine ⟨s::xs,.cons_cons hedge hchain, List.nodup_cons.mpr
      ⟨fun h => (Nat.not_le_of_gt hrs) (hin r h).2,hnd⟩,?_ ,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨hr,le_rfl⟩
      · exact ⟨(hin v hv).1,hrs.le.trans (hin v hv).2⟩
    · intro v hv q hq he
      rcases List.mem_cons.mp hv with heq | hv
      · subst v
        have hqs : q = s :=
          hUnique r (hTP hr) q (hTP hq) s (hTP hs) he.1 hedge.1
        simp [hqs]
      · exact List.mem_cons_of_mem _ (hsafe v hv q hq he)
  · refine ⟨[],.singleton _,by simp,?_ ,?_⟩
    · simpa using hr
    · intro v hv q hq he
      have eq : v = r := by simpa using hv
      exact (hex ⟨q,hq,eq ▸ he⟩).elim
termination_by T.sup id - r
decreasing_by
  have cap : s ≤ T.sup id := Finset.le_sup (f := id) hs
  omega

private theorem forest_aux {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (W : ℕ → ℚ)
    (hCap : ∀ r ∈ P, Terminal P r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ W r)
    (T : Finset ℕ) (hTP : T ⊆ P)
    (hClose : ∀ q ∈ T, ∀ c ∈ P, LeastChild P c q → c ∈ T) :
    ∃ R : Finset ℕ, R ⊆ T ∧ (∀ r ∈ R, Terminal P r) ∧
      (∏ q ∈ T, (1+1/(q:ℚ))) ≤ ∏ r ∈ R, W r := by
  classical
  by_cases hT : T.Nonempty
  · let r := T.min' hT
    have hr : r ∈ T := T.min'_mem _
    have hterm : Terminal P r := by
      by_contra he
      obtain ⟨c,hc,hedge⟩ := least_child_exists he
      have hcT := hClose r hr c hc hedge
      have hmin := T.min'_le c hcT
      have hg := child_growth hP hc (hTP hr) hedge.1
      have hc2 := (hP c hc).1.two_le
      omega
    obtain ⟨xs,hchain,hnd,hin,hsafe⟩ := extract_path hTP hP hUnique r hr
    let path := (r::xs).toFinset
    let Q := T \ path
    have hsub : path ⊆ T := fun x hx => (hin x (List.mem_toFinset.mp hx)).1
    have hrem : Q ⊆ T := Finset.sdiff_subset
    have hQClose : ∀ q ∈ Q, ∀ c ∈ P, LeastChild P c q → c ∈ Q := by
      intro q hq c hc hd
      refine Finset.mem_sdiff.mpr ⟨hClose q (hrem hq) c hc hd, ?_⟩
      intro hpath
      exact (Finset.mem_sdiff.mp hq).2
        (List.mem_toFinset.mpr (hsafe c (List.mem_toFinset.mp hpath) q (hrem hq) hd))
    have hrpath : r ∈ path := List.mem_toFinset.mpr (List.mem_cons_self ..)
    have hnr : r ∉ Q := fun he => (Finset.mem_sdiff.mp he).2 hrpath
    have hlt : Q.card < T.card := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hrem |>.mpr ⟨r,hr,hnr⟩)
    obtain ⟨R,hRQ,hRterm,hprod⟩ := forest_aux hP hUnique W hCap Q
      (hrem.trans hTP) hQClose
    refine ⟨insert r R,Finset.insert_subset hr (hRQ.trans hrem),?_ ,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | he
      · exact hterm
      · exact hRterm _ he
    · let f : ℕ → ℚ := fun q => 1+1/(q:ℚ)
      have hpw : path.prod f ≤ W r := by
        rw [show path.prod f = ((r::xs).map f).prod from List.prod_toFinset f hnd]
        simpa only [pathAbundance, f] using
          hCap r (hTP hr) hterm xs hchain (fun q hq => hTP (hin q hq).1)
      have hQ0 : 0 ≤ Q.prod f := Finset.prod_nonneg (fun i _ => by
        change 0 ≤ 1+1/(i:ℚ)
        positivity)
      have hp0 : 0 ≤ path.prod f := Finset.prod_nonneg (fun i _ => by
        change 0 ≤ 1+1/(i:ℚ)
        positivity)
      have hrR : r ∉ R := fun he => hnr (hRQ he)
      rw [Finset.prod_insert hrR, ← Finset.prod_sdiff hsub]
      change Q.prod f * path.prod f ≤ W r * R.prod W
      rw [mul_comm (W r)]
      exact mul_le_mul hprod hpw hp0 (hQ0.trans hprod)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    exact ⟨∅,by simp,by simp,by simp⟩
termination_by T.card
decreasing_by simpa only [Q,path,r,List.toFinset_cons] using hlt

/-- Bound the simple abundance by the product of caps at distinct terminals
of the selected-child paths. The path bound can depend on its terminal. -/
theorem forest_abundance_le {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (W : ℕ → ℚ)
    (hCap : ∀ r ∈ P, Terminal P r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ W r) :
    ∃ R : Finset ℕ, R ⊆ P ∧ (∀ r ∈ R, Terminal P r) ∧
      (∏ q ∈ P, (1+1/(q:ℚ))) ≤ ∏ r ∈ R,W r :=
  forest_aux hP hUnique W hCap P Finset.Subset.rfl (fun _ _ _ hc _ => hc)

/-- Exact rational step for the recursive path coefficients. -/
theorem coefficient_step {p q m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (he : q+1=m*p) {C : ℚ} (hC0 : 0 ≤ C) (hC2 : C ≤ 2) :
    (1+1/(p:ℚ))*(1+C/((q:ℚ)-1)) ≤ 1+(1+C/(m:ℚ))/((p:ℚ)-1) := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  have he' : (q:ℚ)+1=(m:ℚ)*p := by exact_mod_cast he
  rw [show ((q:ℚ)-1)=(m:ℚ)*p-2 by linarith]
  have hmp : 0 < (m:ℚ)*p-2 := by nlinarith only [hp',hm',mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hm')]
  have hp1 : 0 < (p:ℚ)-1 := by linarith
  have hgap : 0 ≤ (m:ℚ)*((m:ℚ)*p-2)+C*((m:ℚ)-2*p) := by
    by_cases h : (m:ℚ) ≤ 2*p
    · have hm2 : 0 ≤ ((m:ℚ)-2)*((m:ℚ)+2) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [mul_nonneg (by linarith : (0:ℚ)≤p) hm2,
        mul_nonneg (sub_nonneg.mpr hC2) (sub_nonneg.mpr h)]
    · exact add_nonneg (mul_nonneg (by linarith) hmp.le)
        (mul_nonneg hC0 (sub_nonneg.mpr (le_of_not_ge h)))
  have hmp' : 0 < (p:ℚ)*m-2 := by simpa only [mul_comm] using hmp
  field_simp [ne_of_gt hmp,ne_of_gt hmp',ne_of_gt hp1, show (m:ℚ) ≠ 0 by positivity,
    show (p:ℚ) ≠ 0 by positivity]
  nlinarith only [hgap]

theorem terminal_shift {P S : Finset ℕ} {q : ℕ}
    (hq : Odd q) (hTerminal : Terminal P q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    ∃ k u : ℕ, 1 ≤ k ∧ Odd u ∧ q+1=2^k*u ∧ u.primeFactors ⊆ S := by
  let k := (q+1).factorization 2
  let u := ordCompl[2] (q+1)
  have h2 : 2 ∣ q+1 := by
    obtain ⟨v,hv⟩ := hq
    exact ⟨v+1,by omega⟩
  have hk : 0 < k := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) h2
  have ho : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero _))
  refine ⟨k,u,hk,ho,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm,?_⟩
  intro r hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hd' := hd.trans (Nat.ordCompl_dvd (q+1) 2)
  exact (hCover r hp hr2 hd').resolve_left (fun hmem => hTerminal r hmem hd')

/-- The Graham cap follows directly from the doubling lower bound on each
upward edge. -/
theorem geometry_cap {r : ℕ} {xs : List ℕ} (hr : 2 ≤ r)
    (hpath : List.IsChain (fun c q : ℕ => 2*c≤q+1) (r::xs)) :
    pathAbundance r xs ≤ 1+2/((r:ℚ)-1) := by
  induction xs generalizing r with
  | nil =>
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hr1 : 0 < (r:ℚ)-1 := by linarith
    simp only [pathAbundance,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have hi : 1/(r:ℚ) ≤ 2/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ (by positivity) hr1).mpr
      linarith
    linarith
  | cons q ys ih =>
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hr1 : 0 < (r:ℚ)-1 := by linarith
    obtain ⟨hg,htail⟩ := List.isChain_cons_cons.mp hpath
    have hq2 : 2 ≤ q := by omega
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq2
    have hg' : 2*(r:ℚ) ≤ (q:ℚ)+1 := by exact_mod_cast hg
    have hq1 : 0 < (q:ℚ)-1 := by linarith
    have hh : 2/((q:ℚ)-1) ≤ 1/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ hq1 hr1).mpr
      linarith
    change (1+1/(r:ℚ))*pathAbundance q ys ≤ _
    calc
      _ ≤ (1+1/(r:ℚ))*(1+2/((q:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (ih hq2 htail) (by positivity)
      _ ≤ (1+1/(r:ℚ))*(1+1/((r:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by
        field_simp [ne_of_gt hr1, show (r:ℚ) ≠ 0 by positivity]
        <;> ring

/-- For a sufficiently large child, a multiplier below the cutoff must be
a power of two. The cover hypothesis includes both simple and core primes. -/
theorem selected_multiplier {P S : Finset ℕ} {p q : ℕ}
    (hP : ∀ z ∈ P, z.Prime ∧ z ≠ 2)
    (hFloor : ∀ z ∈ S, 2048 ≤ z)
    (hp : p ∈ P) (hq : q ∈ P) (hlarge : 2048 ≤ p)
    (hedge : LeastChild P p q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    ∃ m : ℕ, 2 ≤ m ∧ q+1=m*p ∧
      (2048 ≤ m ∨ ∃ k ∈ Finset.Icc 1 10, m=2^k) := by
  obtain ⟨m,hm,he,hmul⟩ := even_multiplier (hP _ hp).1 (hP _ hp).2
    (hP _ hq).1 (hP _ hq).2 hedge.1
  refine ⟨m,hm,hmul,?_⟩
  by_cases hmb : 2048 ≤ m
  · exact Or.inl hmb
  right
  let u := ordCompl[2] m
  have hm0 : m ≠ 0 := by omega
  have huodd : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hm0)
  have hudvd : u ∣ m := Nat.ordCompl_dvd m 2
  have hu1 : u=1 := by
    by_contra hne
    let r := u.minFac
    have hr : r.Prime := Nat.minFac_prime hne
    have hru : r ∣ u := Nat.minFac_dvd u
    have hr2 : r ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr huodd)
      (even_iff_two_dvd.mpr (e ▸ hru))
    have hrm : r ∣ m := hru.trans hudvd
    have hrd : r ∣ q+1 := by rw [hmul]; exact dvd_mul_of_dvd_left hrm p
    have hr2048 : 2048≤r := by
      rcases hCover r hr hr2 hrd with hrP | hrS
      · exact hlarge.trans (hedge.2 r hrP hrd)
      · exact hFloor r hrS
    have hrle : r ≤ m := Nat.le_of_dvd (by omega) hrm
    omega
  let k := m.factorization 2
  have heq : m=2^k := by
    have hs := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
    change m=2^k*u at hs
    simpa only [hu1,mul_one] using hs
  have hk1 : 1≤k := Nat.prime_two.factorization_pos_of_dvd hm0 (even_iff_two_dvd.mp he)
  have hk10 : k≤10 := by
    by_contra hh
    have hpow : (2:ℕ)^11≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [←heq] at hpow
    exact hmb hpow
  exact ⟨k,Finset.mem_Icc.mpr ⟨hk1,hk10⟩,heq⟩

end E1052ThickPaths

-- Component: root/KernelBudget.lean
open scoped BigOperators

namespace E1052ThickBudget

theorem linear_product_bound (T : Finset ℕ) (f : ℕ → ℚ) :
    (∀ q ∈ T, 0 ≤ f q) → 1 + ∑ q ∈ T, f q ≤ ∏ q ∈ T, (1 + f q) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    intro hf
    have hq0 := hf q (Finset.mem_insert_self q T)
    have hT := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    have hi := ih hT
    have hs : 0 ≤ ∑ r ∈ T, f r := Finset.sum_nonneg hT
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith [mul_nonneg hq0 hs]

theorem product_majorant (T : Finset ℕ) (f : ℕ → ℚ) :
    (∀ q ∈ T, 0 ≤ f q) → (∑ q ∈ T, f q) < 1 →
      (∏ q ∈ T, (1 + f q)) * (1 - ∑ q ∈ T, f q) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    intro hf hsum
    have hq0 := hf q (Finset.mem_insert_self q T)
    have hT := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    have hs : 0 ≤ ∑ r ∈ T, f r := Finset.sum_nonneg hT
    have hp : 0 ≤ ∏ r ∈ T, (1 + f r) :=
      Finset.prod_nonneg (fun r hr => by linarith [hT r hr])
    rw [Finset.sum_insert hq] at hsum
    have hi := ih hT (by linarith)
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    calc
      _ = (∏ r ∈ T, (1 + f r)) *
          ((1 + f q) * (1 - (f q + ∑ r ∈ T, f r))) := by ring
      _ ≤ (∏ r ∈ T, (1 + f r)) * (1 - ∑ r ∈ T, f r) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hq0 hs, sq_nonneg (f q)]
      _ ≤ 1 := hi

theorem fat_budget (S : Finset ℕ) (h : ℕ)
    (hfloor : ∀ q ∈ S, h + 3 ≤ q)
    (hfat : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - h))) ≤ 2101 / 2097) :
    (∀ q ∈ S, 2101 * h + 6299 ≤ 4 * q) ∧
    (∑ q ∈ S, 1 / (q : ℚ)) ≤ 4 / (2097 * ((h : ℚ) + 3)) := by
  classical
  have hden (q : ℕ) (hq : q ∈ S) : 0 < (q : ℚ) - 2 - h := by
    have hh : (h : ℚ) + 3 ≤ q := by exact_mod_cast hfloor q hq
    linarith
  have hqpos (q : ℕ) (hq : q ∈ S) : 0 < (q : ℚ) := by
    have := hden q hq
    have hh : (0 : ℚ) ≤ h := Nat.cast_nonneg h
    linarith
  let g : ℕ → ℚ := fun q => ((h : ℚ) + 3) / ((q : ℚ) - 2 - h)
  have hg (q : ℕ) (hq : q ∈ S) : 0 ≤ g q := by
    dsimp [g]
    exact div_nonneg (by positivity) (hden q hq).le
  have hfactor (q : ℕ) (hq : q ∈ S) :
      ((q : ℚ) + 1) / ((q : ℚ) - 2 - h) = 1 + g q := by
    dsimp [g]
    field_simp [(hden q hq).ne']
    ring
  have hprod : (∏ q ∈ S, (1 + g q)) ≤ (2101 : ℚ) / 2097 := by
    simpa only [Finset.prod_congr rfl hfactor] using hfat
  have hsum : (∑ q ∈ S, g q) ≤ (4 : ℚ) / 2097 := by
    have hh := linear_product_bound S g hg
    linarith
  constructor
  · intro q hq
    have hsingle : g q ≤ (4 : ℚ) / 2097 :=
      (Finset.single_le_sum hg hq).trans hsum
    have hz : (h : ℚ) + 3 ≤ (4 / 2097 : ℚ) * ((q : ℚ) - 2 - h) :=
      (div_le_iff₀ (hden q hq)).mp hsingle
    have hi : (2101 : ℚ) * h + 6299 ≤ 4 * q := by linarith
    exact_mod_cast hi
  · have hterm (q : ℕ) (hq : q ∈ S) : ((h : ℚ) + 3) * (1 / (q : ℚ)) ≤ g q := by
      dsimp [g]
      rw [mul_one_div]
      apply (div_le_div_iff₀ (hqpos q hq) (hden q hq)).mpr
      nlinarith [sq_nonneg (h : ℚ)]
    have hscaled : ((h : ℚ) + 3) * (∑ q ∈ S, 1 / (q : ℚ)) ≤ (4 : ℚ) / 2097 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans hsum
    have hh : 0 < (h : ℚ) + 3 := by positivity
    apply (le_div_iff₀ (show (0 : ℚ) < 2097 * ((h : ℚ) + 3) by positivity)).mpr
    nlinarith

theorem kernel_floor (h q : ℕ) (hq : 2101 * h + 6299 ≤ 4 * q) :
    (2101 * h + 6302) / 4 ≤ q := by omega

theorem square_reciprocal_sum (S : Finset ℕ) (L : ℕ) (B : ℚ)
    (hL : 0 < L) (hfloor : ∀ q ∈ S, L ≤ q)
    (hsum : (∑ q ∈ S, 1 / (q : ℚ)) ≤ B) :
    (∑ q ∈ S, 1 / (q : ℚ)^2) ≤ B / L := by
  have hl : (0 : ℚ) < L := by exact_mod_cast hL
  have hterm (q : ℕ) (hq : q ∈ S) :
      1 / (q : ℚ)^2 ≤ (1 / (q : ℚ)) / L := by
    have hqL : (L : ℚ) ≤ q := by exact_mod_cast hfloor q hq
    have hq0 : (0 : ℚ) < q := lt_of_lt_of_le hl hqL
    rw [div_div, pow_two]
    apply (div_le_div_iff₀ (mul_pos hq0 hq0) (mul_pos hq0 hl)).mpr
    nlinarith
  calc
    _ ≤ ∑ q ∈ S, (1 / (q : ℚ)) / L := Finset.sum_le_sum hterm
    _ = (∑ q ∈ S, 1 / (q : ℚ)) / L := (Finset.sum_div _ _ _).symm
    _ ≤ B / L := div_le_div_of_nonneg_right hsum hl.le

theorem product_bound_of_sum (T : Finset ℕ) (f : ℕ → ℚ) (B : ℚ)
    (hf : ∀ q ∈ T, 0 ≤ f q) (hsum : (∑ q ∈ T, f q) ≤ B) (hB : B < 1) :
    (∏ q ∈ T, (1 + f q)) ≤ 1 / (1 - B) := by
  have hp := product_majorant T f hf (hsum.trans_lt hB)
  have hprod : 0 ≤ ∏ q ∈ T, (1 + f q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hf q hq])
  apply (le_div_iff₀ (sub_pos.mpr hB)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 - B ≤ 1 - ∑ q ∈ T, f q)
    hprod).trans hp

theorem nonsimple_abundance (S : Finset ℕ) (L : ℕ) (B : ℚ) (e : ℕ → ℕ)
    (hL : 0 < L) (hfloor : ∀ q ∈ S, L ≤ q) (he : ∀ q ∈ S, 2 ≤ e q)
    (hsum : (∑ q ∈ S, 1 / (q : ℚ)) ≤ B) (hB : B / L < 1) :
    (∏ q ∈ S, (1 + 1 / (q : ℚ) ^ e q)) ≤ 1 / (1 - B / L) := by
  have hterm (q : ℕ) (hq : q ∈ S) : 1 / (q : ℚ) ^ e q ≤ 1 / (q : ℚ) ^ 2 := by
    have hn : 1 ≤ q := by have := hfloor q hq; omega
    have hh : (1 : ℚ) ≤ q := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hh (he q hq))
  apply product_bound_of_sum S (fun q => 1 / (q : ℚ) ^ e q) (B / L)
  · intro q hq
    positivity
  · exact (Finset.sum_le_sum hterm).trans (square_reciprocal_sum S L B hL hfloor hsum)
  · exact hB

end E1052ThickBudget

-- Component: root/UniformBudget.body
namespace E1052ThickBudget

theorem uniform_eight (S : Finset ℕ)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card))) ≤ 2101 / 2097)
    (h8 : 8 ≤ S.card) :
    (∀ z ∈ S, 5777 ≤ z) ∧ (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067 := by
  obtain ⟨hmin, hsum⟩ := fat_budget S S.card hfloor hfat
  constructor
  · intro z hz
    have hl := hmin z hz
    omega
  · apply hsum.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hq : (8 : ℚ) ≤ S.card := by exact_mod_cast h8
    linarith only [hq]

theorem uniform_nine (S : Finset ℕ)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card))) ≤ 2101 / 2097)
    (h9 : 9 ≤ S.card) :
    (∀ z ∈ S, 6302 ≤ z) ∧ (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 25164 := by
  obtain ⟨hmin, hsum⟩ := fat_budget S S.card hfloor hfat
  constructor
  · intro z hz
    have hl := hmin z hz
    omega
  · apply hsum.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hq : (9 : ℚ) ≤ S.card := by exact_mod_cast h9
    linarith only [hq]

end E1052ThickBudget

-- Component: root/SimpleStructure.lean
namespace E1052ThickSetup

theorem consumed_unavailable {P : Finset ℕ}
    (hKnown : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q)
    {p : ℕ} (hp : p ∈ P) (hp1899 : 1899 ≤ p) :
    ∀ r ∈ ({3, 5, 7, 31, 223} : Finset ℕ), ¬ r ∣ p + 1 := by
  intro r hr hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have he := hUnique 3 (hKnown (by decide)) p hp 5 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 5 (hKnown (by decide)) p hp 19 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 7 (hKnown (by decide)) p hp 223 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 31 (hKnown (by decide)) p hp 991 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 223 (hKnown (by decide)) p hp 1783 (hKnown (by decide)) hd (by decide)
    omega

theorem simple_mod_three {P : Finset ℕ}
    (hPrime : ∀ p ∈ P, p.Prime)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q)
    {p : ℕ} (hp : p ∈ P) (hp3 : p ≠ 3) (hp5 : p ≠ 5) : p % 3 = 1 := by
  have hnot0 : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hPrime p hp)).mp hd
    exact hp3 he.symm
  have hnot2 : p % 3 ≠ 2 := by
    intro ht
    have hd : 3 ∣ p + 1 := by omega
    exact hp5 (hUnique 3 h3 p hp 5 h5 hd (by decide))
  have hmod := Nat.mod_lt p (by decide : 0 < 3)
  omega

theorem known_simple {n : ℕ} {P S : Finset ℕ}
    (hMem : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (hFloor : ∀ z ∈ S, 5777 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
  have hi (p : ℕ) (hprime : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hsmall : p < 5777) :
      p ∈ P := by
    apply (hMem p).mpr
    exact ⟨hprime, hp2, hpn, fun hs => (not_le_of_gt hsmall) (hFloor p hs)⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hi 3 (by norm_num) (by decide) h3 (by decide)
  · exact hi 5 (by norm_num) (by decide) h5 (by decide)
  · exact hi 7 (by norm_num) (by decide) h7 (by decide)
  · exact hi 19 (by norm_num) (by decide) h19 (by decide)
  · exact hi 31 (by norm_num) (by decide) h31 (by decide)
  · exact hi 223 (by norm_num) (by decide) h223 (by decide)
  · exact hi 991 (by norm_num) (by decide) h991 (by decide)
  · exact hi 1783 (by norm_num) (by decide) h1783 (by decide)

theorem physical_gap {n : ℕ} {P S : Finset ℕ}
    (hMem : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (hSmall : ∀ p, p.Prime → p ∣ n → p < 1899 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783) :
    ∀ p ∈ P, p < 1899 → p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
  intro p hp hlt
  obtain ⟨hprime, hp2, hpn, _⟩ := (hMem p).mp hp
  have hs := (hSmall p hprime hpn hlt).resolve_left hp2
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hs

end E1052ThickSetup

-- Component: lean/DyadicFiber.lean
namespace E1052ThickFibers

open scoped BigOperators

private theorem geometric_sum_le {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x^i) ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

theorem dyadic_stride_sum {K : Finset ℕ} {start step : ℕ} (hs : 0 < step)
    (hK : ∀ k ∈ K, ∃ j, k = start + step*j) :
    (∑ k ∈ K, (1:ℚ)/2^k) ≤ (1/2^start)/(1-1/2^step) := by
  let N := K.sup id + 1
  let L := (Finset.range N).image (fun i => start+step*i)
  have hsub : K ⊆ L := by
    intro k hk
    obtain ⟨j,hj⟩ := hK k hk
    have hle : j ≤ k := by
      rw [hj]
      calc
        j = 1*j := (one_mul _).symm
        _ ≤ step*j := Nat.mul_le_mul_right _ hs
        _ ≤ start+step*j := Nat.le_add_left _ _
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hle.trans (Finset.le_sup (f := id) hk))),hj.symm⟩
  have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
      start+step*a = start+step*b → a=b := by
    intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  let x : ℚ := 1/2^step
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have hp : (2:ℚ)^1 ≤ 2^step := pow_le_pow_right₀ (by norm_num) hs
    apply (div_lt_iff₀ (by positivity)).mpr
    norm_num at hp ⊢
    linarith
  calc
    _ ≤ ∑ k ∈ L, (1:ℚ)/2^k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1/2^start) * ∑ i ∈ Finset.range N, x^i := by
      rw [show L = _ from rfl, Finset.sum_image hinj,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [x,pow_add,pow_mul,div_mul_eq_div_mul_one_div]
    _ ≤ (1/2^start) * (1/(1-x)) :=
      mul_le_mul_of_nonneg_left (geometric_sum_le hx0 hx1 N) (by positivity)
    _ = _ := by simp only [x,div_eq_mul_inv,one_mul]

/-- Uniform finite geometric tail, including exponent sets with gaps. -/
theorem dyadic_tail {K : Finset ℕ} (m : ℕ) :
    (∑ k ∈ K.filter (fun k => m<k), (1:ℚ)/2^k) ≤ 1/2^m := by
  have h := dyadic_stride_sum (K := K.filter (fun k => m<k)) (start := m+1)
    (step := 1) (by decide) (by
      intro k hk
      have hgt := (Finset.mem_filter.mp hk).2
      exact ⟨k-(m+1),by omega⟩)
  convert h using 1
  rw [pow_succ]
  norm_num

private theorem pow_two_mod_three (j : ℕ) : (2:ℕ)^(2*j) % 3 = 1 := by
  have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  simpa only [pow_mul,one_pow,Nat.ModEq,show 1%3=1 by decide] using h.pow j

private theorem pow_two_odd_mod_three (j : ℕ) : (2:ℕ)^(2*j+1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow_two_mod_three]

/-- All exponents in one odd-part terminal fiber lie in one parity, so
its sum of the geometric path coefficients is at most 4/3. -/
theorem dyadic_fiber {K : Finset ℕ} {u : ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ (2^k*u)%3=2) :
    (∑ k ∈ K, (2:ℚ)/2^k) ≤ 4/3 := by
  have hs : (∑ k ∈ K, (2:ℚ)/2^k) = 2 * ∑ k ∈ K, (1:ℚ)/2^k := by
    rw [Finset.mul_sum]
    simp only [←mul_div_assoc,mul_one]
  rw [hs]
  have hmod : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
  rcases hmod with hu | hu | hu
  · have he : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
      have h := (hK k hk).2
      rw [Nat.mul_mod,hu,mul_zero] at h <;> contradiction
    rw [he]
    norm_num
  · have h := dyadic_stride_sum (K := K) (start := 1) (step := 2) (by decide) (by
      intro k hk
      rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
      · have hp := (hK k hk).2
        rw [show k=2*j by omega,Nat.mul_mod,pow_two_mod_three,hu] at hp <;> contradiction
      · exact ⟨j,by omega⟩)
    norm_num at h ⊢
    linarith
  · have h := dyadic_stride_sum (K := K) (start := 2) (step := 2) (by decide) (by
      intro k hk
      have hk1 := (hK k hk).1
      rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
      · exact ⟨j-1,by omega⟩
      · have hp := (hK k hk).2
        rw [show k=2*j+1 by omega,Nat.mul_mod,pow_two_odd_mod_three,hu] at hp <;> contradiction)
    norm_num at h ⊢
    linarith

end E1052ThickFibers

-- Component: lean/CompositeKernels.lean
namespace E1052ThickFibers

open scoped BigOperators

private def prepend (S : Finset ℕ) (T : Finset (List ℕ)) : Finset (List ℕ) :=
  (S ×ˢ T).image fun z => z.1::z.2

private theorem mem_prepend {S : Finset ℕ} {T : Finset (List ℕ)}
    {z : ℕ} {xs : List ℕ} (hz : z ∈ S) (hx : xs ∈ T) :
    z::xs ∈ prepend S T :=
  Finset.mem_image.mpr ⟨(z,xs),Finset.mem_product.mpr ⟨hz,hx⟩,rfl⟩

private def boundedWords (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => insert [] (prepend S (boundedWords S n))

private theorem mem_boundedWords {S : Finset ℕ} {xs : List ℕ} {n : ℕ}
    (hlen : xs.length ≤ n) (hs : ∀ z ∈ xs,z ∈ S) :
    xs ∈ boundedWords S n := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [he,boundedWords]
  | succ n ih =>
    cases xs with
    | nil => simp [boundedWords]
    | cons z zs =>
      exact Finset.mem_insert_of_mem (mem_prepend (hs z (by simp))
        (ih (by simpa using hlen) (fun r hr => hs r (by simp [hr]))))

private def wordReciprocal : List ℕ → ℚ
  | [] => 1
  | z::zs => (1/(z:ℚ)) * wordReciprocal zs

private theorem wordReciprocal_nonneg (xs : List ℕ) : 0 ≤ wordReciprocal xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons z zs ih =>
    exact mul_nonneg (by positivity) ih

private theorem wordReciprocal_eq (xs : List ℕ) :
    wordReciprocal xs = 1/(xs.prod:ℚ) := by
  induction xs with
  | nil => simp [wordReciprocal]
  | cons z zs ih => simp [wordReciprocal,ih,List.prod_cons,Nat.cast_mul,one_div,mul_comm]

private theorem sum_prepend (S : Finset ℕ) (T : Finset (List ℕ)) :
    ∑ xs ∈ prepend S T, wordReciprocal xs =
      (∑ z ∈ S, 1/(z:ℚ)) * ∑ xs ∈ T, wordReciprocal xs := by
  unfold prepend
  rw [Finset.sum_image (fun a _ b _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2),
    Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [wordReciprocal,Finset.mul_sum]

private theorem sum_boundedWords (S : Finset ℕ) {B : ℚ}
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B<1) (n : ℕ) :
    (∑ xs ∈ boundedWords S n, wordReciprocal xs) ≤ 1/(1-B) := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg (fun _ _ => by positivity)).trans hB
  have hden : 0 < 1-B := sub_pos.mpr hB1
  induction n with
  | zero =>
    simp only [boundedWords,Finset.sum_singleton,wordReciprocal]
    exact (le_div_iff₀ hden).mpr (by linarith)
  | succ n ih =>
    have hnil : [] ∉ prepend S (boundedWords S n) := by
      intro h
      obtain ⟨⟨z,zs⟩,_,he⟩ := Finset.mem_image.mp h
      cases he
    rw [boundedWords,Finset.sum_insert hnil,sum_prepend,wordReciprocal]
    have hcoeff := mul_le_mul hB ih
      (Finset.sum_nonneg (fun x _ => wordReciprocal_nonneg x)) hB0
    have hgeom : 1+B*(1/(1-B)) = 1/(1-B) := by
      apply (eq_div_iff (ne_of_gt hden)).mpr
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ (ne_of_gt hden)]
      ring
    rw [← hgeom]
    linarith only [hcoeff]

/-- Majorize smooth composite reciprocal weights by ordered prime words
of length at least two. Each original integer has its canonical factor list. -/
theorem sum_smooth_composites_le {S U : Finset ℕ} {B : ℚ}
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B<1)
    (hU : ∀ u ∈ U, 1<u ∧ ¬u.Prime ∧ u.primeFactors ⊆ S) :
    (∑ u ∈ U, 1/(u:ℚ)) ≤ B^2/(1-B) := by
  let N := U.sup (fun u => u.primeFactorsList.length)
  let T := prepend S (prepend S (boundedWords S N))
  have hfactors : ∀ u ∈ U, u.primeFactorsList ∈ T := by
    intro u hu
    obtain ⟨hu1,hun,hsub⟩ := hU u hu
    have hpos : u ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hpos
    have hlen : u.primeFactorsList.length ≤ N :=
      Finset.le_sup (f := fun v : ℕ => v.primeFactorsList.length) hu
    have hmem : ∀ z ∈ u.primeFactorsList,z ∈ S := by
      intro z hz
      obtain ⟨hzp,hzd⟩ := (Nat.mem_primeFactorsList hpos).mp hz
      exact hsub (Nat.mem_primeFactors.mpr ⟨hzp,hzd,hpos⟩)
    cases hlist : u.primeFactorsList with
    | nil => simp [hlist] at hprod; omega
    | cons z zs =>
      cases zs with
      | nil =>
        have hz := Nat.prime_of_mem_primeFactorsList (show z ∈ u.primeFactorsList by simp [hlist])
        simp [hlist] at hprod
        exact (hun (hprod ▸ hz)).elim
      | cons w ws =>
        rw [hlist] at hlen hmem
        exact mem_prepend (hmem z (by simp))
          (mem_prepend (hmem w (by simp))
            (mem_boundedWords (by simpa using (show ws.length ≤ N by simp at hlen; omega))
              (fun r hr => hmem r (by simp [hr]))))
  have hinj : Set.InjOn Nat.primeFactorsList U := by
    intro u hu v hv he
    have hu0 : u ≠ 0 := by have hh := (hU u hu).1; omega
    have hv0 : v ≠ 0 := by have hh := (hU v hv).1; omega
    simpa only [Nat.prod_primeFactorsList hu0,Nat.prod_primeFactorsList hv0]
      using congrArg List.prod he
  have hsub : U.image Nat.primeFactorsList ⊆ T := by
    intro xs hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact hfactors u hu
  let A : ℚ := ∑ z ∈ S, 1/(z:ℚ)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    _ = ∑ xs ∈ U.image Nat.primeFactorsList, wordReciprocal xs := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro u hu
      have hu0 : u ≠ 0 := by have hh := (hU u hu).1; omega
      rw [wordReciprocal_eq,Nat.prod_primeFactorsList hu0]
    _ ≤ ∑ xs ∈ T, wordReciprocal xs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => wordReciprocal_nonneg x)
    _ = A^2 * ∑ xs ∈ boundedWords S N, wordReciprocal xs := by
      rw [show T = _ from rfl,sum_prepend,sum_prepend]
      change A*(A*_) = _
      rw [pow_two,mul_assoc]
    _ ≤ B^2 * (1/(1-B)) := mul_le_mul (pow_le_pow_left₀ hA0 hB _)
      (sum_boundedWords S hB hB1 _) (Finset.sum_nonneg (fun x _ => wordReciprocal_nonneg x))
      (sq_nonneg _)
    _ = _ := by rw [mul_one_div]

end E1052ThickFibers

-- Component: lean/TerminalAggregation.lean
namespace E1052ThickFibers

open scoped BigOperators

private theorem scaled_path_increment {L q u e : ℕ} {a : ℚ}
    (hL : 2 ≤ L) (hU : L ≤ u) (he : 1 ≤ e)
    (hrep : q+1=2^e*u) (ha : 0 ≤ a) :
    a/((q:ℚ)-1) ≤ ((L:ℚ)/((L:ℚ)-1)) * (a/2^e/(u:ℚ)) := by
  have hL' : (2:ℚ) ≤ L := by exact_mod_cast hL
  have hU' : (L:ℚ) ≤ u := by exact_mod_cast hU
  have hm : (2:ℚ) ≤ 2^e := by
    simpa using (pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) he)
  have hrep' : (q:ℚ)+1=(2:ℚ)^e*u := by exact_mod_cast hrep
  have hqu : 2*(L:ℚ) ≤ (q:ℚ)+1 := by
    rw [hrep']
    exact mul_le_mul hm hU' (by linarith) (by positivity)
  have hq1 : 0 < (q:ℚ)-1 := by linarith
  have hQ : 1/((q:ℚ)-1) ≤ (L:ℚ)/(((L:ℚ)-1)*((2:ℚ)^e*(u:ℚ))) := by
    apply (div_le_div_iff₀ hq1 (by
      apply mul_pos (by linarith)
      exact mul_pos (by positivity) (by linarith))).mpr
    rw [← hrep',one_mul]
    nlinarith only [hqu]
  have hl := mul_le_mul_of_nonneg_left hQ ha
  rw [mul_one_div,← mul_div_assoc] at hl
  rw [div_div,div_mul_div_comm,mul_comm (L:ℚ) a]
  exact hl

/-- Transfer weighted terminal increments to bounds on the exponent sums
at each fixed odd part. The exponent is injective inside each fiber. -/
theorem sum_terminal_fibers_le {T U : Finset ℕ} {u e : ℕ → ℕ}
    {a C : ℕ → ℚ} {L : ℕ} (hL : 2≤L)
    (hU : ∀ z ∈ U, L≤z)
    (hmap : ∀ q ∈ T, u q ∈ U)
    (hrep : ∀ q ∈ T, 1≤e q ∧ q+1=2^(e q)*u q)
    (ha : ∀ q ∈ T, 0≤a q)
    (hcap : ∀ z ∈ U, (∑ k ∈ (T.filter (fun q => u q=z)).image e,
      a (2^k*z-1)/2^k) ≤ C z) :
    (∑ q ∈ T, a q/((q:ℚ)-1)) ≤
      ((L:ℚ)/((L:ℚ)-1)) * ∑ z ∈ U, C z/(z:ℚ) := by
  have hL' : (2:ℚ) ≤ L := by exact_mod_cast hL
  have hf0 : 0 ≤ (L:ℚ)/((L:ℚ)-1) :=
    div_nonneg (by positivity) (by linarith)
  calc
    _ ≤ ∑ q ∈ T, ((L:ℚ)/((L:ℚ)-1)) * (a q/2^(e q)/(u q:ℚ)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact scaled_path_increment hL (hU _ (hmap q hq)) (hrep q hq).1 (hrep q hq).2 (ha q hq)
    _ = ((L:ℚ)/((L:ℚ)-1)) * ∑ q ∈ T, a q/2^(e q)/(u q:ℚ) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hf0
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_le_sum
      intro z hz
      let F := T.filter (fun q => u q=z)
      have hz0 : 0 ≤ (z:ℚ) := by positivity
      have hinj : Set.InjOn e F := by
        intro q hq r hr he
        obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
        obtain ⟨hrT,hrz⟩ := Finset.mem_filter.mp hr
        have h1 := (hrep q hqT).2
        have h2 := (hrep r hrT).2
        rw [he,hqz] at h1
        rw [hrz] at h2
        omega
      calc
        _ = (∑ q ∈ F,a q/2^(e q))/(z:ℚ) := by
          rw [div_eq_mul_inv,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q hq
          rw [(Finset.mem_filter.mp hq).2,← div_eq_mul_inv]
        _ = (∑ k ∈ F.image e,a (2^k*z-1)/2^k)/(z:ℚ) := by
          rw [Finset.sum_image hinj]
          congr 1
          apply Finset.sum_congr rfl
          intro q hq
          obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
          have h1 := (hrep q hqT).2
          rw [hqz] at h1
          rw [show 2^(e q)*z-1=q by omega]
        _ ≤ _ := div_le_div_of_nonneg_right (hcap z hz) hz0

/-- Sum the universal parity coefficient over all terminals whose odd part
is composite and supported on the repeated-prime set. -/
theorem sum_composite_terminal_increments {S T : Finset ℕ} {u e : ℕ → ℕ}
    {B : ℚ} {L : ℕ} (hL : 2≤L)
    (hFloor : ∀ z ∈ S, L≤z)
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B<1)
    (hrep : ∀ q ∈ T, 1≤e q ∧ q+1=2^(e q)*u q)
    (hcomp : ∀ q ∈ T, 1<u q ∧ ¬(u q).Prime ∧ (u q).primeFactors ⊆ S)
    (hmod : ∀ q ∈ T, q%3=1) :
    (∑ q ∈ T,2/((q:ℚ)-1)) ≤
      ((L:ℚ)/((L:ℚ)-1)) * (4/3) * (B^2/(1-B)) := by
  let U := T.image u
  have hU : ∀ z∈U, 1<z ∧ ¬z.Prime ∧ z.primeFactors ⊆ S := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact hcomp q hq
  have hUf : ∀ z ∈ U, L≤z := by
    intro z hz
    obtain ⟨hz1,_,hsub⟩ := hU z hz
    have hp := Nat.minFac_prime (show z ≠ 1 by omega)
    have hd := Nat.minFac_dvd z
    exact (hFloor _ (hsub (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))).trans
      (Nat.le_of_dvd (by omega) hd)
  have hbound := sum_terminal_fibers_le (T := T) (U := U) (u := u) (e := e)
    (a := fun _ => 2) (C := fun _ => 4/3) hL hUf
    (fun _ hq => Finset.mem_image_of_mem _ hq) hrep (by norm_num)
    (by
      intro z _
      apply dyadic_fiber (u := z)
      intro k hk
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
      refine ⟨(hrep q hqT).1,?_⟩
      rw [← hqz,← (hrep q hqT).2]
      have h := hmod q hqT
      omega)
  have hL' : (2:ℚ) ≤ L := by exact_mod_cast hL
  have hn : 0 ≤ (L:ℚ)/((L:ℚ)-1)*(4/3) :=
    mul_nonneg (div_nonneg (by positivity) (by linarith)) (by norm_num)
  apply hbound.trans
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [one_mul,div_eq_mul_inv] using sum_smooth_composites_le hB hB1 hU) hn

end E1052ThickFibers

-- Component: lean/ForestMajorant.lean
namespace E1052ThickPaths

open scoped BigOperators

/-- Express the smooth terminal shift using the actual valuation and odd part. -/
theorem terminal_shift_canonical {P S : Finset ℕ} {q : ℕ}
    (hq : Odd q) (hTerminal : Terminal P q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    let k := (q+1).factorization 2
    let u := ordCompl[2] (q+1)
    1 ≤ k ∧ Odd u ∧ q+1=2^k*u ∧ u.primeFactors ⊆ S := by
  obtain ⟨k,u,hk,hu,he,hS⟩ := terminal_shift hq hTerminal hCover
  have hn : ¬ 2 ∣ u := fun hd =>
    (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hd)
  have hval : (q+1).factorization 2 = k := by
    rw [he,Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hu.pos.ne',
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
  have hoddPart : ordCompl[2] (q+1) = u := by
    rw [he,Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hn]
  dsimp only
  rw [hoddPart,hval]
  exact ⟨hk,hu,he,hS⟩

/-- Combine separate product and additive path bounds on the two terminal
classes. The individual path estimates may depend on the terminal. -/
theorem forest_majorant {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (M : ℕ → Prop) (b f : ℕ → ℚ) (F D : ℚ)
    (hM : ∀ r ∈ P, Terminal P r → M r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ b r)
    (hN : ∀ r ∈ P, Terminal P r → ¬ M r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ 1+f r)
    (hf : ∀ r ∈ P, Terminal P r → ¬ M r → 0 ≤ f r)
    (hF : ∀ T : Finset ℕ, T ⊆ P → (∀ r ∈ T, Terminal P r ∧ M r) →
      (∏ r ∈ T, b r) ≤ F)
    (hDsum : ∀ T : Finset ℕ, T ⊆ P → (∀ r ∈ T, Terminal P r ∧ ¬ M r) →
      (∑ r ∈ T, f r) ≤ D) (hD : D < 1) :
    (∏ p ∈ P, (1+1/(p:ℚ))) * (1-D) ≤ F := by
  classical
  let W : ℕ → ℚ := fun r => if M r then b r else 1+f r
  have hW (r : ℕ) (hr : r ∈ P) (hT : Terminal P r) (xs : List ℕ)
      (hc : List.IsChain (LeastChild P) (r::xs))
      (hmem : ∀ q ∈ r::xs, q ∈ P) : pathAbundance r xs ≤ W r := by
    by_cases hm : M r
    · simpa only [W,if_pos hm] using hM r hr hT hm xs hc hmem
    · simpa only [W,if_neg hm] using hN r hr hT hm xs hc hmem
  obtain ⟨R,hRP,hRT,hprod⟩ := forest_abundance_le hP hUnique W hW
  let B := R.filter M
  let U := R.filter (fun r => ¬ M r)
  have hB (r : ℕ) (hr : r ∈ B) : r ∈ P ∧ Terminal P r ∧ M r :=
    ⟨hRP (Finset.mem_filter.mp hr).1,
      hRT r (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  have hU (r : ℕ) (hr : r ∈ U) : r ∈ P ∧ Terminal P r ∧ ¬ M r :=
    ⟨hRP (Finset.mem_filter.mp hr).1,
      hRT r (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  have hsplit : B ∪ U = R := by
    ext r
    simp only [B,U,Finset.mem_union,Finset.mem_filter]
    by_cases hm : M r <;> simp [hm]
  have hdisj : Disjoint B U := Finset.disjoint_left.mpr
    (fun r hrB hrU => (hU r hrU).2.2 (hB r hrB).2.2)
  have hcapB := hF B (fun r hr => (hB r hr).1) (fun r hr => (hB r hr).2)
  have hsumU := hDsum U (fun r hr => (hU r hr).1) (fun r hr => (hU r hr).2)
  have hfU (r : ℕ) (hr : r ∈ U) : 0 ≤ f r :=
    hf r (hU r hr).1 (hU r hr).2.1 (hU r hr).2.2
  have hDpos : 0 < 1-D := sub_pos.mpr hD
  have hcapU : (∏ r ∈ U, (1+f r)) * (1-D) ≤ 1 :=
    (le_div_iff₀ hDpos).mp (E1052ThickBudget.product_bound_of_sum U f D hfU hsumU hD)
  have hU0 : 0 ≤ (∏ r ∈ U, (1+f r)) * (1-D) :=
    mul_nonneg (Finset.prod_nonneg (fun r hr => by linarith [hfU r hr])) hDpos.le
  have hF0 : 0 ≤ F := by
    have hF1 : 1 ≤ F := by simpa using hF ∅ (by simp) (by simp)
    linarith
  have heB : (∏ r ∈ B, W r) = ∏ r ∈ B, b r :=
    Finset.prod_congr rfl (fun r hr => if_pos (hB r hr).2.2)
  have heU : (∏ r ∈ U, W r) = ∏ r ∈ U, (1+f r) :=
    Finset.prod_congr rfl (fun r hr => if_neg (hU r hr).2.2)
  calc
    _ ≤ (∏ r ∈ R, W r) * (1-D) := mul_le_mul_of_nonneg_right hprod hDpos.le
    _ = (∏ r ∈ B, b r) * ((∏ r ∈ U, (1+f r)) * (1-D)) := by
      rw [← hsplit,Finset.prod_union hdisj,heB,heU,mul_assoc]
    _ ≤ F * 1 := mul_le_mul hcapB hcapU hU0 hF0
    _ = F := mul_one F

end E1052ThickPaths

-- Component: lean/FiberNumeric.lean
namespace E1052ThickFiber

def wheel : ℕ := 48229106993824266975435944947725406426199731516939250986996447922255767197349850559452203374174281563698996504744426103883488064404478106877586314293629083449975694966806780884275095317554398981857907250587132310097345265242146609295955720665574546704991752701361409373809950756590840504911787169480510354977531497217907626657355297927296292039422340473122761970961357884979313261441460308082079115378179289665636751828141176632958356289763280097251173581280836191587437986010607395847678166582549830224962756720132789747211995452074928988144898357813113046425284455494124492635836903141510637763397395311985277018875214737432836508584301942909243771530703872528033772625260453087101086116437066004186480822399887696501015519596667431969366562975646050861089785878247749485660889716503106927286402109201165527735851567633812998824726128192445


def scale : ℕ := 4194304

def allowed (q : ℕ) : Bool :=
  q%3 == 1 && (q+1)%5 != 0 && (q+1)%7 != 0 && (q+1)%31 != 0 &&
  (q+1)%223 != 0 && q.gcd wheel == 1

def ceilingQuotient (n d : ℕ) : ℕ := (n+d-1)/d

def maxLevels (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (maxLevels f n) (f (n+1))

def sumLevels (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumLevels f n + f (n+1)

def cap : ℕ → ℕ → ℕ
  | 0, _ => 2*scale
  | d+1, p =>
    if 2^54 < p then 2*scale else
    scale + max (2*scale/512) (maxLevels (fun k =>
      let q := 2^k*p-1
      if allowed q then ceilingQuotient (cap d q) (2^k) else 0) 8)

def primeWeight (z : ℕ) : ℕ :=
  2*scale/1024 + sumLevels (fun k =>
    let q := 2^k*z-1
    if allowed q then ceilingQuotient (cap 5 q) (2^k) else 0) 10

def linearComparison (w z a d : ℕ) : Bool :=
  w*10000000000 ≤ scale*(10000000*a+d*z)

def localBounds (z : ℕ) : Bool :=
  let w := primeWeight z
  (z != 6841 || w ≤ 4778129) &&
  (z != 10321 || w ≤ 4634946) &&
  (z != 35311 || w ≤ 4678976) &&
  (z != 212851 || w ≤ 4802900) &&
  (z < 36724 || z == 212851 || linearComparison w z 1059 2000) &&
  (z == 6841 || z == 10321 || z == 35311 || z == 212851 || linearComparison w z 1098 1500) &&
  (z < 6302 || z == 6841 || linearComparison w z 1123 1800)

end E1052ThickFiber

-- Component: lean/FiberCore.body
namespace E1052ThickFiber

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem wheel_dvd_factorial : wheel ∣ (2000:ℕ).factorial := by decide

theorem allowed_of_good {q : ℕ} (hp : q.Prime) (hq : 2000 < q)
    (h3 : q%3=1) (h5 : ¬5∣q+1) (h7 : ¬7∣q+1) (h31 : ¬31∣q+1)
    (h223 : ¬223∣q+1) : allowed q = true := by
  have hc : q.Coprime wheel := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le.mpr hq) (hp.dvd_factorial.mp (h.trans wheel_dvd_factorial))
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨h3,fun h => h5 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h7 (Nat.dvd_of_mod_eq_zero h)⟩,fun h => h31 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h223 (Nat.dvd_of_mod_eq_zero h)⟩,hc⟩

theorem allowed_mod_three {q : ℕ} (h : allowed q = true) : q % 3 = 1 := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact h.1.1.1.1.1

theorem allowed_coprime {q : ℕ} (h : allowed q = true) : q.Coprime wheel := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact h.2

theorem maxLevels_le {f : ℕ → ℕ} {n m : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ m) :
    maxLevels f n ≤ m := by
  induction n with
  | zero => simp [maxLevels]
  | succ n ih =>
    exact max_le (ih (fun k hk hu => h k hk (by omega))) (h _ (by omega) le_rfl)

theorem le_maxLevels {f : ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) : f k ≤ maxLevels f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n+1
    · subst k
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem ceilingQuotient_le {n d t : ℕ} (hd : 0 < d) (h : n ≤ d*t) : ceilingQuotient n d ≤ t :=
  (ceilDiv_le_iff_le_mul hd).mpr h

theorem le_mul_ceilingQuotient {n d : ℕ} (hd : 0 < d) : n ≤ d*ceilingQuotient n d :=
  (ceilDiv_le_iff_le_mul hd).mp (le_refl (ceilingQuotient n d))

theorem cap_bounds (depth p : ℕ) : scale ≤ cap depth p ∧ cap depth p ≤ 2*scale := by
  induction depth generalizing p with
  | zero => simp only [cap]; omega
  | succ depth ih =>
    rw [cap]
    split
    · omega
    · constructor
      · omega
      · have hb : 2*scale/512 ≤ scale := by decide
        have hc : ∀ k, 1 ≤ k → k ≤ 8 →
            (if allowed (2^k*p-1) then ceilingQuotient (cap depth (2^k*p-1)) (2^k) else 0) ≤ scale := by
          intro k hk _
          split
          · apply ceilingQuotient_le (by positivity)
            exact (ih _).2.trans (Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk))
          · omega
        exact (Nat.add_le_add_left (max_le hb (maxLevels_le hc)) _).trans (by omega)

end E1052ThickFiber

-- Component: lean/FiberPath.body
namespace E1052ThickFiber

def FiberEdge (p q : ℕ) : Prop :=
  allowed q = true ∧ ∃ m : ℕ, 2 ≤ m ∧ q+1 = m*p ∧
    (512 ≤ m ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ m = 2^k)

theorem edge_of_selected_info {p q : ℕ} (hq : allowed q=true)
    (h : ∃ m : ℕ, 2 ≤ m ∧ q+1=m*p ∧
      (2048 ≤ m ∨ ∃ k ∈ Finset.Icc 1 10, m=2^k)) : FiberEdge p q := by
  obtain ⟨m,hm,he,hmul⟩ := h
  refine ⟨hq,m,hm,he,?_⟩
  rcases hmul with large | ⟨k,hk,rfl⟩
  · exact Or.inl (by omega)
  · by_cases h8 : k≤8
    · exact Or.inr ⟨k,(Finset.mem_Icc.mp hk).1,h8,rfl⟩
    · exact Or.inl (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 9≤k))

theorem coefficient_paid {d p q m : ℕ} (hm : 2 ≤ m) (hrel : q+1=m*p)
    (hcase : 512 ≤ m ∨ ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ m=2^k) (hq : allowed q = true) :
    m*scale + cap d q ≤ m*cap (d+1) p := by
  have h2 := (cap_bounds d q).2
  rw [cap]
  split
  · have h' : cap d q ≤ m*scale := h2.trans (Nat.mul_le_mul_right scale hm)
    rw [show 2*scale = scale+scale by omega,Nat.mul_add]
    omega
  · rw [Nat.mul_add]
    apply Nat.add_le_add_left
    rcases hcase with hlarge | ⟨k,hk,hk8,rfl⟩
    · apply le_trans _ (Nat.mul_le_mul_left m (le_max_left _ _))
      have hmul := Nat.mul_le_mul_right (2*scale/512) hlarge
      exact le_trans h2 (le_trans (by decide : 2*scale ≤ 512*(2*scale/512)) hmul)
    · have hval : 2^k*p-1=q := by omega
      have hmax := @le_maxLevels (fun j =>
        if allowed (2^j*p-1) then ceilingQuotient (cap d (2^j*p-1)) (2^j) else 0) k 8 hk hk8
      simp only [hval,hq,if_true] at hmax
      exact (le_mul_ceilingQuotient (by positivity : 0 < 2^k)).trans
        (Nat.mul_le_mul_left _ (hmax.trans (le_max_right _ _)))

theorem cap_path {r : ℕ} {xs : List ℕ} (depth : ℕ) (hr : 2 ≤ r)
    (hedges : List.IsChain FiberEdge (r::xs)) :
    E1052ThickPaths.pathAbundance r xs ≤
      1+((cap depth r:ℕ):ℚ)/(scale:ℚ)/((r:ℚ)-1) := by
  have hgeo : List.IsChain (fun p q : ℕ => 2*p≤q+1) (r::xs) := by
    apply hedges.imp
    intro p q e
    obtain ⟨m,hm,he,_⟩ := e.2
    exact he ▸ Nat.mul_le_mul_right p hm
  have fallback := E1052ThickPaths.geometry_cap hr hgeo
  have hs : 0 < (scale:ℚ) := by decide
  have hrq : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hrn : 0 < (r:ℚ)-1 := by linarith
  induction depth generalizing r xs with
  | zero =>
    norm_num [cap,scale]
    exact fallback
  | succ d ih =>
    cases xs with
    | nil =>
      have hc : (scale:ℚ) ≤ cap (d+1) r := by exact_mod_cast (cap_bounds (d+1) r).1
      simp only [E1052ThickPaths.pathAbundance,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one]
      apply add_le_add_right
      have hA : 1 ≤ ((cap (d+1) r:ℕ):ℚ)/scale := (one_le_div hs).mpr hc
      apply le_trans _ (div_le_div_of_nonneg_right hA hrn.le)
      exact one_div_le_one_div_of_le hrn (by linarith)
    | cons q ys =>
      have he := (List.isChain_cons_cons.mp hedges).1
      have tail := (List.isChain_cons_cons.mp hedges).2
      obtain ⟨m,hm,hrel,hcase⟩ := he.2
      have hq : 2 ≤ q := by nlinarith
      have ti := ih hq tail
      have htailgeo := (List.isChain_cons_cons.mp hgeo).2
      have hq1 : 0 < (q:ℚ)-1 := by
        have hh : (2:ℚ) ≤ q := by exact_mod_cast hq
        linarith
      specialize ti htailgeo (E1052ThickPaths.geometry_cap hq htailgeo) (by exact_mod_cast hq) hq1
      have hc : ((cap d q:ℕ):ℚ)/scale ≤ 2 := (div_le_iff₀ hs).mpr (by exact_mod_cast (cap_bounds d q).2)
      have st := E1052ThickPaths.coefficient_step hr hm hrel (by positivity)
        hc
      have paid := coefficient_paid (d:=d) hm hrel hcase he.1
      have hp' : (m:ℚ)*scale + cap d q ≤ (m:ℚ)*cap (d+1) r := by exact_mod_cast paid
      have hm' : 0 < (m:ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hx : 1+((cap d q:ℕ):ℚ)/scale/m ≤ ((cap (d+1) r:ℕ):ℚ)/scale := by
        field_simp [ne_of_gt hs,ne_of_gt hm']
        nlinarith only [hp']
      dsimp only [E1052ThickPaths.pathAbundance] at ti ⊢
      rw [List.map_cons,List.prod_cons]
      exact (mul_le_mul_of_nonneg_left ti (by positivity)).trans
        (st.trans (add_le_add_right (div_le_div_of_nonneg_right hx hrn.le) _))

end E1052ThickFiber

-- Component: lean/FiberSum.body
namespace E1052ThickFiber

open scoped BigOperators

theorem sumLevels_icc (f : ℕ → ℕ) (n : ℕ) :
    sumLevels f n = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp [sumLevels]
  | succ n ih => rw [sumLevels,ih,Finset.sum_Icc_succ_top (by omega)]

theorem coefficient_sum {z : ℕ} {K : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ allowed (2^k*z-1)=true) :
    (∑ k ∈ K, ((cap 5 (2^k*z-1):ℕ):ℚ)/(scale:ℚ)/(2:ℚ)^k) ≤
      (primeWeight z:ℚ)/scale := by
  classical
  let f := fun k : ℕ =>
    if allowed (2^k*z-1) then ceilingQuotient (cap 5 (2^k*z-1)) (2^k) else 0
  let w := fun k : ℕ => ((cap 5 (2^k*z-1):ℕ):ℚ)/(scale:ℚ)/(2:ℚ)^k
  change (∑ k ∈ K, w k) ≤ ((2*scale/1024 + sumLevels f 10:ℕ):ℚ)/scale
  have hs : 0 < (scale:ℚ) := by decide
  have ht : (∑ k ∈ K.filter (fun k => 10<k),w k) ≤ (2:ℚ)/2^10 := by
    calc
      _ ≤ ∑ k ∈ K.filter (fun k => 10<k), 2*(1/(2:ℚ)^k) := by
        apply Finset.sum_le_sum
        intro k _
        have hc : ((cap 5 (2^k*z-1):ℕ):ℚ)/scale ≤ 2 := (div_le_iff₀ hs).mpr
          (by exact_mod_cast (cap_bounds 5 (2^k*z-1)).2)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (2:ℚ)^k)
      _ = 2 * ∑ k ∈ K.filter (fun k => 10<k), 1/(2:ℚ)^k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2*(1/2^10) :=
        mul_le_mul_of_nonneg_left (E1052ThickFibers.dyadic_tail (K:=K) 10) (by norm_num : 0≤(2:ℚ))
      _ = 2/2^10 := by norm_num
  have hm : (K.filter fun k => ¬10<k) ⊆ Finset.Icc 1 10 := by
    intro k hk
    obtain ⟨h'k,hnot⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_Icc.mpr ⟨(hK k h'k).1,by omega⟩
  have hhead : (∑ k ∈ K.filter (fun k => ¬10<k),w k) ≤ (sumLevels f 10 : ℕ)/ (scale:ℚ) := by
    calc
      _ ≤ ∑ k ∈ K.filter (fun k => ¬10<k),(f k:ℚ)/scale := by
        apply Finset.sum_le_sum
        intro k hk
        have ha := (hK k (Finset.mem_filter.mp hk).1).2
        simp only [w,f,ha,if_true]
        rw [div_right_comm]
        apply div_le_div_of_nonneg_right _ hs.le
        apply (div_le_iff₀ (by positivity)).mpr
        have hx : ((cap 5 (2^k*z-1):ℕ):ℚ) ≤ (2:ℚ)^k*(ceilingQuotient (cap 5 (2^k*z-1)) (2^k):ℚ) := by
          exact_mod_cast @le_mul_ceilingQuotient (cap 5 (2^k*z-1)) (2^k) (by positivity)
        exact hx.trans_eq (mul_comm _ _)
      _ ≤ ∑ k ∈ Finset.Icc 1 10,(f k:ℚ)/scale :=
        Finset.sum_le_sum_of_subset_of_nonneg hm fun k _ _ => by positivity
      _ = (sumLevels f 10 : ℕ)/(scale:ℚ) := by
        rw [sumLevels_icc, Nat.cast_sum]
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k => 10<k) w]
  apply (add_le_add ht hhead).trans
  rw [Nat.cast_add,add_div]
  norm_num [scale]

end E1052ThickFiber

-- Component: lean/FiberTriple.body
namespace E1052ThickFiber

theorem ceilingQuotient_mono {a b d : ℕ} (h : a ≤ b) :
    ceilingQuotient a d ≤ ceilingQuotient b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

theorem sumLevels_le {f g : ℕ → ℕ} {n : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) : sumLevels f n ≤ sumLevels g n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.add_le_add (ih fun k hk hku => h k hk (by omega)) (h _ (by omega) le_rfl)

theorem shift_mod (z k : ℕ) (hz : 0 < z) :
    (2^k*z-1)%3 = (2^k*(z%3)+2)%3 := by
  have hp : 0 < 2^k*z := by positivity
  have he : 2^k*z-1+3 = 2^k*z+2 := by omega
  calc
    _ = (2^k*z+2)%3 := by omega
    _ = _ := by simp [Nat.add_mod,Nat.mul_mod]

theorem cap_no_double {p d : ℕ} (hp : p ≤ 2^54) (h2 : allowed (2*p-1) = false)
    (h4 : allowed (4*p-1) = false) : cap (d+1) p ≤ scale+(scale/4) := by
  rw [cap,if_neg (by omega)]
  apply Nat.add_le_add_left
  apply max_le (by decide)
  apply maxLevels_le
  intro k hk _
  by_cases h1 : k=1
  · subst k
    simp [h2]
  by_cases hk2 : k=2
  · subst k
    simp [show (2:ℕ)^2=4 by decide,h4]
  dsimp only
  split
  · apply ceilingQuotient_le (by positivity)
    have hge : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3≤k)
    exact (cap_bounds _ _).2.trans ((by decide : 2*scale ≤ 8*(scale/4)).trans (Nat.mul_le_mul_right _ hge))
  · omega

def residueTerm (r first k : ℕ) : ℕ :=
  if (2^k*r+2)%3=1 then
    if k=1 then first else ceilingQuotient (2*scale) (2^k)
  else 0

theorem weight_template {z r first : ℕ}
    (hz : 0 < z) (hr : z%3=r)
    (h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ first) :
    primeWeight z ≤ 2*scale/1024 + sumLevels (residueTerm r first) 10 := by
  apply Nat.add_le_add_left
  apply sumLevels_le
  intro k hk hku
  unfold residueTerm
  split
  · split
    · rename_i e
      subst k
      simpa using h1
    · dsimp only
      split
      · exact ceilingQuotient_mono (cap_bounds _ _).2
      · omega
  · rename_i e
    have hx : allowed (2^k*z-1)=false := by
      cases hh : allowed (2^k*z-1) with
      | false => rfl
      | true =>
        have hm := allowed_mod_three hh
        rw [shift_mod z k hz,hr] at hm
        exact (e hm).elim
    simp [hx]

theorem triple_from_large {z : ℕ} (hzlo : 5777 ≤ z) (hzhi : z ≤ 2000000)
    (hw : scale < primeWeight z) :
    z%3=1 ∧ allowed (2*z-1)=true ∧ allowed (4*z-3)=true := by
  have hz : 0 < z := by omega
  have hbase : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ scale := by
    split
    · exact ceilingQuotient_le (by decide) (cap_bounds _ _).2
    · omega
  have hrem : z%3=1 := by
    have hr := Nat.mod_lt z (by decide : 0 < 3)
    by_contra hh
    rcases (show z%3=0 ∨ z%3=2 by omega) with h | h
    · exact (Nat.not_le.mpr hw) ((weight_template hz h hbase).trans (by decide))
    · exact (Nat.not_le.mpr hw) ((weight_template hz h hbase).trans (by decide))
  have hfirst : allowed (2*z-1)=true := by
    cases h : allowed (2*z-1) with
    | true => rfl
    | false =>
      have h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ 0 := by simp [h]
      exact ((Nat.not_le.mpr hw) ((weight_template hz hrem h1).trans (by decide))).elim
  refine ⟨hrem,hfirst,?_⟩
  cases hd : allowed (4*z-3) with
  | true => rfl
  | false =>
    let p:=2*z-1
    have hp : p≤2^54 := by dsimp [p]; omega
    have he : 2*p-1 = 4*z-3 := by dsimp [p]; omega
    have hforbid : allowed (4*p-1)=false := by
      cases h : allowed (4*p-1) with
      | false => rfl
      | true =>
        have hbad := allowed_mod_three h
        dsimp [p] at hbad
        omega
    have hb := cap_no_double (d:=4) hp (he ▸ hd) hforbid
    have h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ 5*scale/8 := by
      rw [if_pos hfirst]
      exact ceilingQuotient_le (by decide) (hb.trans (by decide))
    exact ((Nat.not_le.mpr hw) ((weight_template hz hrem h1).trans (by decide))).elim

end E1052ThickFiber

-- Component: lean/FiberRangeDefinitions.body
namespace E1052ThickFiber

def gateSlot (x : ℕ) : Bool :=
  !allowed (12*x+1) || !allowed (24*x+1) || (6*x+1).gcd wheel != 1 || localBounds (6*x+1)

def rangeCheck (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (start+n) && rangeCheck f start n

end E1052ThickFiber

-- Component: lean/FiberRangeGate.body
namespace E1052ThickFiber

theorem localBounds_of_small {z : ℕ} (h : primeWeight z ≤ scale) : localBounds z = true := by
  have lin (a d : ℕ) (ha : 1000≤a) : linearComparison (primeWeight z) z a d = true := by
    apply decide_eq_true
    unfold scale at *
    omega
  have h1 : primeWeight z ≤ 4778129 := h.trans (by decide)
  have h2 : primeWeight z ≤ 4634946 := h.trans (by decide)
  have h3 : primeWeight z ≤ 4678976 := h.trans (by decide)
  have h4 : primeWeight z ≤ 4802900 := h.trans (by decide)
  simp [localBounds,h1,h2,h3,h4,lin 1059 2000 (by decide),lin 1098 1500 (by decide),
    lin 1123 1800 (by decide)]

theorem linearComparison_rat {w z a d : ℕ} (h : linearComparison w z a d = true) :
    (w:ℚ)/scale ≤ (a:ℚ)/1000 + ((d:ℚ)/10000000000)*z := by
  have hn : w*10000000000 ≤ scale*(10000000*a+d*z) := of_decide_eq_true h
  have hh : (w:ℚ)*10000000000 ≤ scale*(10000000*(a:ℚ)+d*z) := by exact_mod_cast hn
  norm_num [scale] at hh ⊢
  linarith only [hh]

end E1052ThickFiber

-- Component: lean/FiberRangeSound.body
namespace E1052ThickFiber

theorem rangeCheck_pointwise {f : ℕ → Bool} {start len : ℕ}
    (h : rangeCheck f start len = true) :
    ∀ x, start ≤ x → x < start + len → f x = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [rangeCheck, Bool.and_eq_true] at h
    intro x hlo hhi
    by_cases he : x=start+len
    · simpa only [he] using h.1
    · exact ih h.2 x hlo (by omega)

theorem adjacent_ranges {f : ℕ → Bool} {a b c : ℕ}
    (h₁ : ∀ x, a ≤ x → x < b → f x=true)
    (h₂ : ∀ x, b ≤ x → x < c → f x=true) :
    ∀ x, a ≤ x → x < c → f x=true := by
  intro x hlo hhi
  by_cases h : x<b
  · exact h₁ x hlo h
  · exact h₂ x (by omega) hhi

theorem localBounds_by_ranges {z : ℕ} (hp : z.Prime) (hlo : 5777 ≤ z)
    (hhi : z ≤ 2000000)
    (hrange : ∀ x, 962 ≤ x → x < 333334 → gateSlot x=true) : localBounds z=true := by
  by_cases small : primeWeight z ≤ scale
  · exact localBounds_of_small small
  obtain ⟨hz3,hd1,hd2⟩ := triple_from_large hlo hhi (by omega)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨x,hx⟩ : ∃ x, z=6*x+1 := ⟨z/6,by omega⟩
  have hc : z.Coprime wheel := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le.mpr (by omega : 2000 < z)) (hp.dvd_factorial.mp (h.trans wheel_dvd_factorial))
  have hcoprime : z.gcd wheel = 1 := hc
  have he₁ : 12*x+1 = 2*z-1 := by omega
  have he₂ : 24*x+1 = 4*z-3 := by omega
  have h := hrange x (by omega) (by omega)
  simpa only [gateSlot, he₁, he₂, ← hx, hd1, hd2, Bool.not_true, hcoprime,
    bne_self_eq_false, Bool.false_or] using h

end E1052ThickFiber

-- Component: lean/FiberRangeChecks.body
namespace E1052ThickFiber

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange000 : rangeCheck gateSlot 962 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange001 : rangeCheck gateSlot 1986 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange002 : rangeCheck gateSlot 3010 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange003 : rangeCheck gateSlot 4034 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange004 : rangeCheck gateSlot 5058 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange005 : rangeCheck gateSlot 6082 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange006 : rangeCheck gateSlot 7106 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange007 : rangeCheck gateSlot 8130 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange008 : rangeCheck gateSlot 9154 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange009 : rangeCheck gateSlot 10178 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange010 : rangeCheck gateSlot 11202 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange011 : rangeCheck gateSlot 12226 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange012 : rangeCheck gateSlot 13250 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange013 : rangeCheck gateSlot 14274 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange014 : rangeCheck gateSlot 15298 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange015 : rangeCheck gateSlot 16322 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange016 : rangeCheck gateSlot 17346 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange017 : rangeCheck gateSlot 18370 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange018 : rangeCheck gateSlot 19394 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange019 : rangeCheck gateSlot 20418 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange020 : rangeCheck gateSlot 21442 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange021 : rangeCheck gateSlot 22466 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange022 : rangeCheck gateSlot 23490 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange023 : rangeCheck gateSlot 24514 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange024 : rangeCheck gateSlot 25538 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange025 : rangeCheck gateSlot 26562 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange026 : rangeCheck gateSlot 27586 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange027 : rangeCheck gateSlot 28610 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange028 : rangeCheck gateSlot 29634 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange029 : rangeCheck gateSlot 30658 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange030 : rangeCheck gateSlot 31682 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange031 : rangeCheck gateSlot 32706 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange032 : rangeCheck gateSlot 33730 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange033 : rangeCheck gateSlot 34754 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange034 : rangeCheck gateSlot 35778 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange035 : rangeCheck gateSlot 36802 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange036 : rangeCheck gateSlot 37826 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange037 : rangeCheck gateSlot 38850 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange038 : rangeCheck gateSlot 39874 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange039 : rangeCheck gateSlot 40898 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange040 : rangeCheck gateSlot 41922 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange041 : rangeCheck gateSlot 42946 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange042 : rangeCheck gateSlot 43970 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange043 : rangeCheck gateSlot 44994 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange044 : rangeCheck gateSlot 46018 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange045 : rangeCheck gateSlot 47042 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange046 : rangeCheck gateSlot 48066 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange047 : rangeCheck gateSlot 49090 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange048 : rangeCheck gateSlot 50114 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange049 : rangeCheck gateSlot 51138 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange050 : rangeCheck gateSlot 52162 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange051 : rangeCheck gateSlot 53186 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange052 : rangeCheck gateSlot 54210 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange053 : rangeCheck gateSlot 55234 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange054 : rangeCheck gateSlot 56258 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange055 : rangeCheck gateSlot 57282 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange056 : rangeCheck gateSlot 58306 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange057 : rangeCheck gateSlot 59330 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange058 : rangeCheck gateSlot 60354 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange059 : rangeCheck gateSlot 61378 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange060 : rangeCheck gateSlot 62402 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange061 : rangeCheck gateSlot 63426 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange062 : rangeCheck gateSlot 64450 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange063 : rangeCheck gateSlot 65474 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange064 : rangeCheck gateSlot 66498 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange065 : rangeCheck gateSlot 67522 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange066 : rangeCheck gateSlot 68546 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange067 : rangeCheck gateSlot 69570 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange068 : rangeCheck gateSlot 70594 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange069 : rangeCheck gateSlot 71618 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange070 : rangeCheck gateSlot 72642 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange071 : rangeCheck gateSlot 73666 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange072 : rangeCheck gateSlot 74690 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange073 : rangeCheck gateSlot 75714 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange074 : rangeCheck gateSlot 76738 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange075 : rangeCheck gateSlot 77762 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange076 : rangeCheck gateSlot 78786 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange077 : rangeCheck gateSlot 79810 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange078 : rangeCheck gateSlot 80834 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange079 : rangeCheck gateSlot 81858 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange080 : rangeCheck gateSlot 82882 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange081 : rangeCheck gateSlot 83906 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange082 : rangeCheck gateSlot 84930 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange083 : rangeCheck gateSlot 85954 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange084 : rangeCheck gateSlot 86978 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange085 : rangeCheck gateSlot 88002 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange086 : rangeCheck gateSlot 89026 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange087 : rangeCheck gateSlot 90050 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange088 : rangeCheck gateSlot 91074 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange089 : rangeCheck gateSlot 92098 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange090 : rangeCheck gateSlot 93122 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange091 : rangeCheck gateSlot 94146 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange092 : rangeCheck gateSlot 95170 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange093 : rangeCheck gateSlot 96194 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange094 : rangeCheck gateSlot 97218 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange095 : rangeCheck gateSlot 98242 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange096 : rangeCheck gateSlot 99266 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange097 : rangeCheck gateSlot 100290 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange098 : rangeCheck gateSlot 101314 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange099 : rangeCheck gateSlot 102338 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange100 : rangeCheck gateSlot 103362 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange101 : rangeCheck gateSlot 104386 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange102 : rangeCheck gateSlot 105410 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange103 : rangeCheck gateSlot 106434 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange104 : rangeCheck gateSlot 107458 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange105 : rangeCheck gateSlot 108482 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange106 : rangeCheck gateSlot 109506 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange107 : rangeCheck gateSlot 110530 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange108 : rangeCheck gateSlot 111554 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange109 : rangeCheck gateSlot 112578 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange110 : rangeCheck gateSlot 113602 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange111 : rangeCheck gateSlot 114626 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange112 : rangeCheck gateSlot 115650 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange113 : rangeCheck gateSlot 116674 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange114 : rangeCheck gateSlot 117698 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange115 : rangeCheck gateSlot 118722 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange116 : rangeCheck gateSlot 119746 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange117 : rangeCheck gateSlot 120770 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange118 : rangeCheck gateSlot 121794 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange119 : rangeCheck gateSlot 122818 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange120 : rangeCheck gateSlot 123842 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange121 : rangeCheck gateSlot 124866 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange122 : rangeCheck gateSlot 125890 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange123 : rangeCheck gateSlot 126914 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange124 : rangeCheck gateSlot 127938 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange125 : rangeCheck gateSlot 128962 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange126 : rangeCheck gateSlot 129986 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange127 : rangeCheck gateSlot 131010 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange128 : rangeCheck gateSlot 132034 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange129 : rangeCheck gateSlot 133058 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange130 : rangeCheck gateSlot 134082 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange131 : rangeCheck gateSlot 135106 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange132 : rangeCheck gateSlot 136130 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange133 : rangeCheck gateSlot 137154 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange134 : rangeCheck gateSlot 138178 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange135 : rangeCheck gateSlot 139202 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange136 : rangeCheck gateSlot 140226 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange137 : rangeCheck gateSlot 141250 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange138 : rangeCheck gateSlot 142274 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange139 : rangeCheck gateSlot 143298 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange140 : rangeCheck gateSlot 144322 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange141 : rangeCheck gateSlot 145346 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange142 : rangeCheck gateSlot 146370 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange143 : rangeCheck gateSlot 147394 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange144 : rangeCheck gateSlot 148418 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange145 : rangeCheck gateSlot 149442 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange146 : rangeCheck gateSlot 150466 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange147 : rangeCheck gateSlot 151490 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange148 : rangeCheck gateSlot 152514 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange149 : rangeCheck gateSlot 153538 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange150 : rangeCheck gateSlot 154562 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange151 : rangeCheck gateSlot 155586 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange152 : rangeCheck gateSlot 156610 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange153 : rangeCheck gateSlot 157634 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange154 : rangeCheck gateSlot 158658 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange155 : rangeCheck gateSlot 159682 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange156 : rangeCheck gateSlot 160706 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange157 : rangeCheck gateSlot 161730 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange158 : rangeCheck gateSlot 162754 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange159 : rangeCheck gateSlot 163778 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange160 : rangeCheck gateSlot 164802 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange161 : rangeCheck gateSlot 165826 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange162 : rangeCheck gateSlot 166850 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange163 : rangeCheck gateSlot 167874 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange164 : rangeCheck gateSlot 168898 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange165 : rangeCheck gateSlot 169922 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange166 : rangeCheck gateSlot 170946 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange167 : rangeCheck gateSlot 171970 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange168 : rangeCheck gateSlot 172994 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange169 : rangeCheck gateSlot 174018 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange170 : rangeCheck gateSlot 175042 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange171 : rangeCheck gateSlot 176066 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange172 : rangeCheck gateSlot 177090 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange173 : rangeCheck gateSlot 178114 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange174 : rangeCheck gateSlot 179138 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange175 : rangeCheck gateSlot 180162 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange176 : rangeCheck gateSlot 181186 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange177 : rangeCheck gateSlot 182210 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange178 : rangeCheck gateSlot 183234 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange179 : rangeCheck gateSlot 184258 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange180 : rangeCheck gateSlot 185282 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange181 : rangeCheck gateSlot 186306 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange182 : rangeCheck gateSlot 187330 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange183 : rangeCheck gateSlot 188354 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange184 : rangeCheck gateSlot 189378 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange185 : rangeCheck gateSlot 190402 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange186 : rangeCheck gateSlot 191426 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange187 : rangeCheck gateSlot 192450 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange188 : rangeCheck gateSlot 193474 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange189 : rangeCheck gateSlot 194498 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange190 : rangeCheck gateSlot 195522 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange191 : rangeCheck gateSlot 196546 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange192 : rangeCheck gateSlot 197570 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange193 : rangeCheck gateSlot 198594 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange194 : rangeCheck gateSlot 199618 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange195 : rangeCheck gateSlot 200642 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange196 : rangeCheck gateSlot 201666 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange197 : rangeCheck gateSlot 202690 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange198 : rangeCheck gateSlot 203714 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange199 : rangeCheck gateSlot 204738 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange200 : rangeCheck gateSlot 205762 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange201 : rangeCheck gateSlot 206786 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange202 : rangeCheck gateSlot 207810 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange203 : rangeCheck gateSlot 208834 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange204 : rangeCheck gateSlot 209858 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange205 : rangeCheck gateSlot 210882 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange206 : rangeCheck gateSlot 211906 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange207 : rangeCheck gateSlot 212930 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange208 : rangeCheck gateSlot 213954 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange209 : rangeCheck gateSlot 214978 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange210 : rangeCheck gateSlot 216002 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange211 : rangeCheck gateSlot 217026 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange212 : rangeCheck gateSlot 218050 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange213 : rangeCheck gateSlot 219074 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange214 : rangeCheck gateSlot 220098 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange215 : rangeCheck gateSlot 221122 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange216 : rangeCheck gateSlot 222146 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange217 : rangeCheck gateSlot 223170 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange218 : rangeCheck gateSlot 224194 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange219 : rangeCheck gateSlot 225218 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange220 : rangeCheck gateSlot 226242 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange221 : rangeCheck gateSlot 227266 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange222 : rangeCheck gateSlot 228290 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange223 : rangeCheck gateSlot 229314 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange224 : rangeCheck gateSlot 230338 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange225 : rangeCheck gateSlot 231362 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange226 : rangeCheck gateSlot 232386 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange227 : rangeCheck gateSlot 233410 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange228 : rangeCheck gateSlot 234434 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange229 : rangeCheck gateSlot 235458 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange230 : rangeCheck gateSlot 236482 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange231 : rangeCheck gateSlot 237506 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange232 : rangeCheck gateSlot 238530 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange233 : rangeCheck gateSlot 239554 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange234 : rangeCheck gateSlot 240578 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange235 : rangeCheck gateSlot 241602 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange236 : rangeCheck gateSlot 242626 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange237 : rangeCheck gateSlot 243650 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange238 : rangeCheck gateSlot 244674 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange239 : rangeCheck gateSlot 245698 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange240 : rangeCheck gateSlot 246722 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange241 : rangeCheck gateSlot 247746 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange242 : rangeCheck gateSlot 248770 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange243 : rangeCheck gateSlot 249794 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange244 : rangeCheck gateSlot 250818 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange245 : rangeCheck gateSlot 251842 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange246 : rangeCheck gateSlot 252866 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange247 : rangeCheck gateSlot 253890 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange248 : rangeCheck gateSlot 254914 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange249 : rangeCheck gateSlot 255938 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange250 : rangeCheck gateSlot 256962 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange251 : rangeCheck gateSlot 257986 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange252 : rangeCheck gateSlot 259010 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange253 : rangeCheck gateSlot 260034 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange254 : rangeCheck gateSlot 261058 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange255 : rangeCheck gateSlot 262082 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange256 : rangeCheck gateSlot 263106 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange257 : rangeCheck gateSlot 264130 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange258 : rangeCheck gateSlot 265154 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange259 : rangeCheck gateSlot 266178 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange260 : rangeCheck gateSlot 267202 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange261 : rangeCheck gateSlot 268226 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange262 : rangeCheck gateSlot 269250 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange263 : rangeCheck gateSlot 270274 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange264 : rangeCheck gateSlot 271298 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange265 : rangeCheck gateSlot 272322 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange266 : rangeCheck gateSlot 273346 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange267 : rangeCheck gateSlot 274370 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange268 : rangeCheck gateSlot 275394 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange269 : rangeCheck gateSlot 276418 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange270 : rangeCheck gateSlot 277442 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange271 : rangeCheck gateSlot 278466 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange272 : rangeCheck gateSlot 279490 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange273 : rangeCheck gateSlot 280514 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange274 : rangeCheck gateSlot 281538 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange275 : rangeCheck gateSlot 282562 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange276 : rangeCheck gateSlot 283586 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange277 : rangeCheck gateSlot 284610 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange278 : rangeCheck gateSlot 285634 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange279 : rangeCheck gateSlot 286658 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange280 : rangeCheck gateSlot 287682 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange281 : rangeCheck gateSlot 288706 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange282 : rangeCheck gateSlot 289730 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange283 : rangeCheck gateSlot 290754 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange284 : rangeCheck gateSlot 291778 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange285 : rangeCheck gateSlot 292802 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange286 : rangeCheck gateSlot 293826 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange287 : rangeCheck gateSlot 294850 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange288 : rangeCheck gateSlot 295874 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange289 : rangeCheck gateSlot 296898 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange290 : rangeCheck gateSlot 297922 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange291 : rangeCheck gateSlot 298946 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange292 : rangeCheck gateSlot 299970 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange293 : rangeCheck gateSlot 300994 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange294 : rangeCheck gateSlot 302018 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange295 : rangeCheck gateSlot 303042 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange296 : rangeCheck gateSlot 304066 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange297 : rangeCheck gateSlot 305090 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange298 : rangeCheck gateSlot 306114 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange299 : rangeCheck gateSlot 307138 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange300 : rangeCheck gateSlot 308162 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange301 : rangeCheck gateSlot 309186 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange302 : rangeCheck gateSlot 310210 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange303 : rangeCheck gateSlot 311234 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange304 : rangeCheck gateSlot 312258 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange305 : rangeCheck gateSlot 313282 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange306 : rangeCheck gateSlot 314306 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange307 : rangeCheck gateSlot 315330 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange308 : rangeCheck gateSlot 316354 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange309 : rangeCheck gateSlot 317378 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange310 : rangeCheck gateSlot 318402 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange311 : rangeCheck gateSlot 319426 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange312 : rangeCheck gateSlot 320450 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange313 : rangeCheck gateSlot 321474 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange314 : rangeCheck gateSlot 322498 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange315 : rangeCheck gateSlot 323522 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange316 : rangeCheck gateSlot 324546 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange317 : rangeCheck gateSlot 325570 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange318 : rangeCheck gateSlot 326594 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange319 : rangeCheck gateSlot 327618 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange320 : rangeCheck gateSlot 328642 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange321 : rangeCheck gateSlot 329666 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange322 : rangeCheck gateSlot 330690 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange323 : rangeCheck gateSlot 331714 1024 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
theorem slotRange324 : rangeCheck gateSlot 332738 596 = true := by decide

theorem all_slot_ranges : ∀ x, 962 ≤ x → x < 333334 → gateSlot x=true :=
  (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange000) (rangeCheck_pointwise slotRange001)) (adjacent_ranges (rangeCheck_pointwise slotRange002) (rangeCheck_pointwise slotRange003))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange004) (rangeCheck_pointwise slotRange005)) (adjacent_ranges (rangeCheck_pointwise slotRange006) (rangeCheck_pointwise slotRange007)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange008) (rangeCheck_pointwise slotRange009)) (adjacent_ranges (rangeCheck_pointwise slotRange010) (rangeCheck_pointwise slotRange011))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange012) (rangeCheck_pointwise slotRange013)) (adjacent_ranges (rangeCheck_pointwise slotRange014) (rangeCheck_pointwise slotRange015))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange016) (rangeCheck_pointwise slotRange017)) (adjacent_ranges (rangeCheck_pointwise slotRange018) (rangeCheck_pointwise slotRange019))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange020) (rangeCheck_pointwise slotRange021)) (adjacent_ranges (rangeCheck_pointwise slotRange022) (rangeCheck_pointwise slotRange023)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange024) (rangeCheck_pointwise slotRange025)) (adjacent_ranges (rangeCheck_pointwise slotRange026) (rangeCheck_pointwise slotRange027))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange028) (rangeCheck_pointwise slotRange029)) (adjacent_ranges (rangeCheck_pointwise slotRange030) (rangeCheck_pointwise slotRange031)))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange032) (rangeCheck_pointwise slotRange033)) (adjacent_ranges (rangeCheck_pointwise slotRange034) (rangeCheck_pointwise slotRange035))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange036) (rangeCheck_pointwise slotRange037)) (adjacent_ranges (rangeCheck_pointwise slotRange038) (rangeCheck_pointwise slotRange039)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange040) (rangeCheck_pointwise slotRange041)) (adjacent_ranges (rangeCheck_pointwise slotRange042) (rangeCheck_pointwise slotRange043))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange044) (rangeCheck_pointwise slotRange045)) (adjacent_ranges (rangeCheck_pointwise slotRange046) (rangeCheck_pointwise slotRange047))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange048) (rangeCheck_pointwise slotRange049)) (adjacent_ranges (rangeCheck_pointwise slotRange050) (rangeCheck_pointwise slotRange051))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange052) (rangeCheck_pointwise slotRange053)) (adjacent_ranges (rangeCheck_pointwise slotRange054) (rangeCheck_pointwise slotRange055)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange056) (rangeCheck_pointwise slotRange057)) (adjacent_ranges (rangeCheck_pointwise slotRange058) (rangeCheck_pointwise slotRange059))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange060) (rangeCheck_pointwise slotRange061)) (adjacent_ranges (rangeCheck_pointwise slotRange062) (rangeCheck_pointwise slotRange063))))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange064) (rangeCheck_pointwise slotRange065)) (adjacent_ranges (rangeCheck_pointwise slotRange066) (rangeCheck_pointwise slotRange067))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange068) (rangeCheck_pointwise slotRange069)) (adjacent_ranges (rangeCheck_pointwise slotRange070) (rangeCheck_pointwise slotRange071)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange072) (rangeCheck_pointwise slotRange073)) (adjacent_ranges (rangeCheck_pointwise slotRange074) (rangeCheck_pointwise slotRange075))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange076) (rangeCheck_pointwise slotRange077)) (adjacent_ranges (rangeCheck_pointwise slotRange078) (rangeCheck_pointwise slotRange079))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange080) (rangeCheck_pointwise slotRange081)) (adjacent_ranges (rangeCheck_pointwise slotRange082) (rangeCheck_pointwise slotRange083))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange084) (rangeCheck_pointwise slotRange085)) (adjacent_ranges (rangeCheck_pointwise slotRange086) (rangeCheck_pointwise slotRange087)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange088) (rangeCheck_pointwise slotRange089)) (adjacent_ranges (rangeCheck_pointwise slotRange090) (rangeCheck_pointwise slotRange091))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange092) (rangeCheck_pointwise slotRange093)) (adjacent_ranges (rangeCheck_pointwise slotRange094) (rangeCheck_pointwise slotRange095)))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange096) (rangeCheck_pointwise slotRange097)) (adjacent_ranges (rangeCheck_pointwise slotRange098) (rangeCheck_pointwise slotRange099))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange100) (rangeCheck_pointwise slotRange101)) (adjacent_ranges (rangeCheck_pointwise slotRange102) (rangeCheck_pointwise slotRange103)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange104) (rangeCheck_pointwise slotRange105)) (adjacent_ranges (rangeCheck_pointwise slotRange106) (rangeCheck_pointwise slotRange107))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange108) (rangeCheck_pointwise slotRange109)) (adjacent_ranges (rangeCheck_pointwise slotRange110) (rangeCheck_pointwise slotRange111))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange112) (rangeCheck_pointwise slotRange113)) (adjacent_ranges (rangeCheck_pointwise slotRange114) (rangeCheck_pointwise slotRange115))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange116) (rangeCheck_pointwise slotRange117)) (adjacent_ranges (rangeCheck_pointwise slotRange118) (rangeCheck_pointwise slotRange119)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange120) (rangeCheck_pointwise slotRange121)) (adjacent_ranges (rangeCheck_pointwise slotRange122) (rangeCheck_pointwise slotRange123))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange124) (rangeCheck_pointwise slotRange125)) (adjacent_ranges (rangeCheck_pointwise slotRange126) (rangeCheck_pointwise slotRange127)))))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange128) (rangeCheck_pointwise slotRange129)) (adjacent_ranges (rangeCheck_pointwise slotRange130) (rangeCheck_pointwise slotRange131))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange132) (rangeCheck_pointwise slotRange133)) (adjacent_ranges (rangeCheck_pointwise slotRange134) (rangeCheck_pointwise slotRange135)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange136) (rangeCheck_pointwise slotRange137)) (adjacent_ranges (rangeCheck_pointwise slotRange138) (rangeCheck_pointwise slotRange139))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange140) (rangeCheck_pointwise slotRange141)) (adjacent_ranges (rangeCheck_pointwise slotRange142) (rangeCheck_pointwise slotRange143))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange144) (rangeCheck_pointwise slotRange145)) (adjacent_ranges (rangeCheck_pointwise slotRange146) (rangeCheck_pointwise slotRange147))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange148) (rangeCheck_pointwise slotRange149)) (adjacent_ranges (rangeCheck_pointwise slotRange150) (rangeCheck_pointwise slotRange151)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange152) (rangeCheck_pointwise slotRange153)) (adjacent_ranges (rangeCheck_pointwise slotRange154) (rangeCheck_pointwise slotRange155))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange156) (rangeCheck_pointwise slotRange157)) (adjacent_ranges (rangeCheck_pointwise slotRange158) (rangeCheck_pointwise slotRange159)))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange160) (rangeCheck_pointwise slotRange161)) (adjacent_ranges (rangeCheck_pointwise slotRange162) (rangeCheck_pointwise slotRange163))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange164) (rangeCheck_pointwise slotRange165)) (adjacent_ranges (rangeCheck_pointwise slotRange166) (rangeCheck_pointwise slotRange167)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange168) (rangeCheck_pointwise slotRange169)) (adjacent_ranges (rangeCheck_pointwise slotRange170) (rangeCheck_pointwise slotRange171))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange172) (rangeCheck_pointwise slotRange173)) (adjacent_ranges (rangeCheck_pointwise slotRange174) (rangeCheck_pointwise slotRange175))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange176) (rangeCheck_pointwise slotRange177)) (adjacent_ranges (rangeCheck_pointwise slotRange178) (rangeCheck_pointwise slotRange179))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange180) (rangeCheck_pointwise slotRange181)) (adjacent_ranges (rangeCheck_pointwise slotRange182) (rangeCheck_pointwise slotRange183)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange184) (rangeCheck_pointwise slotRange185)) (adjacent_ranges (rangeCheck_pointwise slotRange186) (rangeCheck_pointwise slotRange187))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange188) (rangeCheck_pointwise slotRange189)) (adjacent_ranges (rangeCheck_pointwise slotRange190) (rangeCheck_pointwise slotRange191))))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange192) (rangeCheck_pointwise slotRange193)) (adjacent_ranges (rangeCheck_pointwise slotRange194) (rangeCheck_pointwise slotRange195))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange196) (rangeCheck_pointwise slotRange197)) (adjacent_ranges (rangeCheck_pointwise slotRange198) (rangeCheck_pointwise slotRange199)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange200) (rangeCheck_pointwise slotRange201)) (adjacent_ranges (rangeCheck_pointwise slotRange202) (rangeCheck_pointwise slotRange203))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange204) (rangeCheck_pointwise slotRange205)) (adjacent_ranges (rangeCheck_pointwise slotRange206) (rangeCheck_pointwise slotRange207))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange208) (rangeCheck_pointwise slotRange209)) (adjacent_ranges (rangeCheck_pointwise slotRange210) (rangeCheck_pointwise slotRange211))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange212) (rangeCheck_pointwise slotRange213)) (adjacent_ranges (rangeCheck_pointwise slotRange214) (rangeCheck_pointwise slotRange215)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange216) (rangeCheck_pointwise slotRange217)) (adjacent_ranges (rangeCheck_pointwise slotRange218) (rangeCheck_pointwise slotRange219))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange220) (rangeCheck_pointwise slotRange221)) (adjacent_ranges (rangeCheck_pointwise slotRange222) (rangeCheck_pointwise slotRange223)))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange224) (rangeCheck_pointwise slotRange225)) (adjacent_ranges (rangeCheck_pointwise slotRange226) (rangeCheck_pointwise slotRange227))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange228) (rangeCheck_pointwise slotRange229)) (adjacent_ranges (rangeCheck_pointwise slotRange230) (rangeCheck_pointwise slotRange231)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange232) (rangeCheck_pointwise slotRange233)) (adjacent_ranges (rangeCheck_pointwise slotRange234) (rangeCheck_pointwise slotRange235))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange236) (rangeCheck_pointwise slotRange237)) (adjacent_ranges (rangeCheck_pointwise slotRange238) (rangeCheck_pointwise slotRange239))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange240) (rangeCheck_pointwise slotRange241)) (adjacent_ranges (rangeCheck_pointwise slotRange242) (rangeCheck_pointwise slotRange243))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange244) (rangeCheck_pointwise slotRange245)) (adjacent_ranges (rangeCheck_pointwise slotRange246) (rangeCheck_pointwise slotRange247)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange248) (rangeCheck_pointwise slotRange249)) (adjacent_ranges (rangeCheck_pointwise slotRange250) (rangeCheck_pointwise slotRange251))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange252) (rangeCheck_pointwise slotRange253)) (adjacent_ranges (rangeCheck_pointwise slotRange254) (rangeCheck_pointwise slotRange255))))))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange256) (rangeCheck_pointwise slotRange257)) (adjacent_ranges (rangeCheck_pointwise slotRange258) (rangeCheck_pointwise slotRange259))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange260) (rangeCheck_pointwise slotRange261)) (adjacent_ranges (rangeCheck_pointwise slotRange262) (rangeCheck_pointwise slotRange263)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange264) (rangeCheck_pointwise slotRange265)) (adjacent_ranges (rangeCheck_pointwise slotRange266) (rangeCheck_pointwise slotRange267))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange268) (rangeCheck_pointwise slotRange269)) (adjacent_ranges (rangeCheck_pointwise slotRange270) (rangeCheck_pointwise slotRange271))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange272) (rangeCheck_pointwise slotRange273)) (adjacent_ranges (rangeCheck_pointwise slotRange274) (rangeCheck_pointwise slotRange275))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange276) (rangeCheck_pointwise slotRange277)) (adjacent_ranges (rangeCheck_pointwise slotRange278) (rangeCheck_pointwise slotRange279)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange280) (rangeCheck_pointwise slotRange281)) (adjacent_ranges (rangeCheck_pointwise slotRange282) (rangeCheck_pointwise slotRange283))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange284) (rangeCheck_pointwise slotRange285)) (adjacent_ranges (rangeCheck_pointwise slotRange286) (rangeCheck_pointwise slotRange287)))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange288) (rangeCheck_pointwise slotRange289)) (adjacent_ranges (rangeCheck_pointwise slotRange290) (rangeCheck_pointwise slotRange291))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange292) (rangeCheck_pointwise slotRange293)) (adjacent_ranges (rangeCheck_pointwise slotRange294) (rangeCheck_pointwise slotRange295)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange296) (rangeCheck_pointwise slotRange297)) (adjacent_ranges (rangeCheck_pointwise slotRange298) (rangeCheck_pointwise slotRange299))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange300) (rangeCheck_pointwise slotRange301)) (adjacent_ranges (rangeCheck_pointwise slotRange302) (rangeCheck_pointwise slotRange303))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange304) (rangeCheck_pointwise slotRange305)) (adjacent_ranges (rangeCheck_pointwise slotRange306) (rangeCheck_pointwise slotRange307))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange308) (rangeCheck_pointwise slotRange309)) (adjacent_ranges (rangeCheck_pointwise slotRange310) (rangeCheck_pointwise slotRange311)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange312) (rangeCheck_pointwise slotRange313)) (adjacent_ranges (rangeCheck_pointwise slotRange314) (rangeCheck_pointwise slotRange315))) (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange316) (rangeCheck_pointwise slotRange317)) (adjacent_ranges (rangeCheck_pointwise slotRange318) (rangeCheck_pointwise slotRange319))))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (rangeCheck_pointwise slotRange320) (rangeCheck_pointwise slotRange321)) (adjacent_ranges (rangeCheck_pointwise slotRange322) (rangeCheck_pointwise slotRange323))) (rangeCheck_pointwise slotRange324))))

end E1052ThickFiber

-- Component: lean/FiberRangeWeights.body
namespace E1052ThickFiber
theorem weight_at_prime {z : ℕ} (hp : z.Prime) (hlo : 5777≤z) (hhi : z≤2000000) :
    localBounds z=true :=
  localBounds_by_ranges hp hlo hhi all_slot_ranges

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_6841 : primeWeight 6841 ≤ 4778129 := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_10321 : primeWeight 10321 ≤ 4634946 := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_35311 : primeWeight 35311 ≤ 4678976 := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_212851 : primeWeight 212851 ≤ 4802900 := by decide

theorem weight_reserved {z : ℕ} (hp : z.Prime) (hlo : 36724≤z) (hhi : z≤2000000) (hn0 : z≠212851) :
    (primeWeight z:ℚ)/scale ≤ 1059/1000 + (2000/10^10:ℚ)*z := by
  have h := weight_at_prime hp (by omega) hhi
  simp only [localBounds,Bool.and_eq_true] at h
  have hc := h.1.1.2
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have hnot : ¬z<36724 := by omega
  have comp : linearComparison (primeWeight z) z 1059 2000 = true := by tauto
  exact linearComparison_rat comp

theorem weight_unreserved {z : ℕ} (hp : z.Prime) (hlo : 5777≤z) (hhi : z≤2000000) (hn0 : z≠6841) (hn1 : z≠10321) (hn2 : z≠35311) (hn3 : z≠212851) :
    (primeWeight z:ℚ)/scale ≤ 1098/1000 + (1500/10^10:ℚ)*z := by
  have h := weight_at_prime hp (by omega) hhi
  simp only [localBounds,Bool.and_eq_true] at h
  have hc := h.1.2
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have comp : linearComparison (primeWeight z) z 1098 1500 = true := by tauto
  exact linearComparison_rat comp

theorem weight_many {z : ℕ} (hp : z.Prime) (hlo : 6302≤z) (hhi : z≤2000000) (hn0 : z≠6841) :
    (primeWeight z:ℚ)/scale ≤ 1123/1000 + (1800/10^10:ℚ)*z := by
  have h := weight_at_prime hp (by omega) hhi
  simp only [localBounds,Bool.and_eq_true] at h
  have hc := h.2
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have hnot : ¬z<6302 := by omega
  have comp : linearComparison (primeWeight z) z 1123 1800 = true := by tauto
  exact linearComparison_rat comp

end E1052ThickFiber

-- Component: lean/NonMersenne.lean
namespace E1052ThickNonMersenne

open scoped BigOperators
open E1052ThickPaths E1052ThickFiber

def oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)

def exponent (q : ℕ) : ℕ := (q+1).factorization 2

def coefficient (q : ℕ) : ℚ :=
  if (oddPart q).Prime ∧ oddPart q ≤ 2000000 then (cap 5 q : ℚ)/scale else 2

def increment (q : ℕ) : ℚ := coefficient q/((q:ℚ)-1)

def weight (z : ℕ) : ℚ := if z ≤ 2000000 then (primeWeight z:ℚ)/scale else 4/3

private theorem coefficient_nonneg (q : ℕ) : 0 ≤ coefficient q := by
  unfold coefficient
  split <;> positivity

theorem increment_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ increment q := by
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (coefficient_nonneg q) (by linarith)

private theorem allowed_large {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    {q : ℕ} (hq : q ∈ P) (hlarge : 2000 < q) : allowed q = true := by
  have hn := E1052ThickSetup.consumed_unavailable hKnown hUnique hq (by omega)
  have hmod := E1052ThickSetup.simple_mod_three (fun q hq => (hP q hq).1)
    (hKnown (by decide : 3 ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ)))
    (hKnown (by decide : 5 ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ)))
    hUnique hq (by omega) (by omega)
  exact allowed_of_good (hP q hq).1 hlarge hmod
    (hn 5 (by decide)) (hn 7 (by decide)) (hn 31 (by decide)) (hn 223 (by decide))

private theorem terminal_data {P S : Finset ℕ} {q L : ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S)
    (hFloor : ∀ z ∈ S, L ≤ z)
    (hq : q ∈ P) (hT : Terminal P q) (hN : oddPart q ≠ 1) :
    (1 ≤ exponent q ∧ q+1=2^(exponent q)*oddPart q) ∧
      (1 < oddPart q ∧ (oddPart q).primeFactors ⊆ S) ∧ 2*L ≤ q+1 := by
  obtain ⟨hk,ho,he,hsub⟩ :=
    terminal_shift_canonical ((hP q hq).1.odd_of_ne_two (hP q hq).2) hT hCover
  change 1 ≤ exponent q at hk
  change Odd (oddPart q) at ho
  change q+1=2^(exponent q)*oddPart q at he
  change (oddPart q).primeFactors ⊆ S at hsub
  have hu0 := ho.pos
  have hu1 : 1 < oddPart q := by omega
  have hp := Nat.minFac_prime hN
  have hd := Nat.minFac_dvd (oddPart q)
  have huf := (hFloor _ (hsub (Nat.mem_primeFactors.mpr ⟨hp,hd,hu0.ne'⟩))).trans
    (Nat.le_of_dvd hu0 hd)
  refine ⟨⟨hk,he⟩,⟨hu1,hsub⟩,?_⟩
  rw [he]
  exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk) huf

private theorem path_edges {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S)
    (hFloor : ∀ z ∈ S, 2048 ≤ z) {r : ℕ} {xs : List ℕ}
    (hr : 2048 ≤ r) (hC : List.IsChain (LeastChild P) (r::xs))
    (hmem : ∀ q ∈ r::xs, q ∈ P) : List.IsChain FiberEdge (r::xs) := by
  induction xs generalizing r with
  | nil => exact .singleton _
  | cons q ys ih =>
    obtain ⟨he,hT⟩ := List.isChain_cons_cons.mp hC
    have hrP := hmem r (by simp)
    have hqP := hmem q (by simp)
    have hg := child_growth hP hrP hqP he.1
    have ha := allowed_large hP hKnown hUnique hqP (by omega)
    refine .cons_cons (edge_of_selected_info ha
      (selected_multiplier hP hFloor hrP hqP hr he (hCover q hqP))) ?_
    exact ih (by omega) hT (fun p hp => hmem p (List.mem_cons_of_mem _ hp))

theorem path_le {P S : Finset ℕ} {L : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ z : ℕ, z.Prime → z ≠ 2 → z ∣ q+1 → z ∈ P ∨ z ∈ S)
    (hL : 5777 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (r : ℕ) (hr : r ∈ P) (hT : Terminal P r) (hN : oddPart r ≠ 1)
    (xs : List ℕ) (hC : List.IsChain (LeastChild P) (r::xs))
    (hmem : ∀ q ∈ r::xs, q ∈ P) :
    pathAbundance r xs ≤ 1+increment r := by
  have hr2 := (hP r hr).1.two_le
  by_cases hfit : (oddPart r).Prime ∧ oddPart r ≤ 2000000
  · have hbig := (terminal_data hP (hCover r hr) hFloor hr hT hN).2.2
    have he := path_edges hP hKnown hUnique hCover
      (fun z hz => (by omega : 2048 ≤ L).trans (hFloor z hz))
      (by omega : 2048 ≤ r) hC hmem
    simpa only [increment,coefficient,if_pos hfit] using cap_path 5 hr2 he
  · have hx : List.IsChain (fun p q : ℕ => 2*p≤q+1) (r::xs) :=
      hC.imp_of_mem_imp fun p q hp hq he => child_growth hP (hmem p hp) (hmem q hq) he.1
    simpa only [increment,coefficient,if_neg hfit] using geometry_cap hr2 hx

private theorem prime_increment_sum {S T : Finset ℕ} {L : ℕ}
    (hL : 2 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (hmap : ∀ q ∈ T, oddPart q ∈ S)
    (hrep : ∀ q ∈ T, 1 ≤ exponent q ∧ q+1=2^(exponent q)*oddPart q)
    (hpr : ∀ q ∈ T, (oddPart q).Prime)
    (hallow : ∀ q ∈ T, allowed q = true) :
    (∑ q ∈ T, increment q) ≤ ((L:ℚ)/((L:ℚ)-1))*∑ z ∈ S,weight z/(z:ℚ) := by
  refine E1052ThickFibers.sum_terminal_fibers_le (u := oddPart) (e := exponent)
    (a := coefficient) (C := weight) hL hFloor hmap hrep
    (fun q _ => coefficient_nonneg q) ?_
  intro z _
  let K := (T.filter fun q => oddPart q=z).image exponent
  have hK (k : ℕ) (hk : k ∈ K) :
      ∃ q ∈ T, k=exponent q ∧ oddPart q=z ∧ 1≤k ∧ 2^k*z-1=q := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
    refine ⟨q,hqT,rfl,hqz,(hrep q hqT).1,?_⟩
    have he := (hrep q hqT).2
    rw [hqz] at he
    omega
  change (∑ k ∈ K, coefficient (2^k*z-1)/2^k) ≤ weight z
  by_cases hsmall : z ≤ 2000000
  · rw [weight,if_pos hsmall]
    calc
      _ = ∑ k ∈ K, (cap 5 (2^k*z-1):ℚ)/scale/(2:ℚ)^k := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨q,hq,_,hqz,_,he⟩ := hK k hk
        have hfit : (oddPart q).Prime ∧ oddPart q ≤ 2000000 :=
          ⟨hpr q hq,by rw [hqz]; exact hsmall⟩
        rw [he,coefficient,if_pos hfit]
      _ ≤ _ := coefficient_sum fun k hk => by
        obtain ⟨q,hq,_,_,hk1,he⟩ := hK k hk
        exact ⟨hk1,he.symm ▸ hallow q hq⟩
  · rw [weight,if_neg hsmall]
    calc
      _ = ∑ k ∈ K, (2:ℚ)/2^k := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨q,_,_,hqz,_,he⟩ := hK k hk
        rw [he,coefficient,if_neg (fun h => hsmall (by simpa only [hqz] using h.2))]
      _ ≤ _ := E1052ThickFibers.dyadic_fiber (u := z) fun k hk => by
        obtain ⟨q,hq,heq,hqz,hk1,_⟩ := hK k hk
        have hm := allowed_mod_three (hallow q hq)
        refine ⟨hk1,?_⟩
        rw [heq,← hqz,← (hrep q hq).2]
        omega

theorem terminal_sum_le {P S T : Finset ℕ} {L : ℕ} {B : ℚ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ z : ℕ, z.Prime → z ≠ 2 → z ∣ q+1 → z ∈ P ∨ z ∈ S)
    (hL : 5777 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B < 1)
    (hTP : T ⊆ P) (hT : ∀ q ∈ T, Terminal P q ∧ oddPart q ≠ 1) :
    (∑ q ∈ T, increment q) ≤ ((L:ℚ)/((L:ℚ)-1)) *
      ((∑ z ∈ S,weight z/(z:ℚ))+(4/3)*(B^2/(1-B))) := by
  classical
  have hinfo (q : ℕ) (hq : q ∈ T) :=
    terminal_data hP (hCover q (hTP hq)) hFloor (hTP hq) (hT q hq).1 (hT q hq).2
  have hallow (q : ℕ) (hq : q ∈ T) : allowed q = true := by
    have hg := (hinfo q hq).2.2
    exact allowed_large hP hKnown hUnique (hTP hq) (by omega)
  let Tp := T.filter fun q => (oddPart q).Prime
  let Tc := T.filter fun q => ¬(oddPart q).Prime
  have hTp (q : ℕ) (hq : q ∈ Tp) : q ∈ T ∧ (oddPart q).Prime := Finset.mem_filter.mp hq
  have hTc (q : ℕ) (hq : q ∈ Tc) : q ∈ T ∧ ¬(oddPart q).Prime := Finset.mem_filter.mp hq
  have hL2 : 2 ≤ L := by omega
  have hp := prime_increment_sum (T := Tp) hL2 hFloor
    (fun q hq => (hinfo q (hTp q hq).1).2.1.2
      (Nat.mem_primeFactors.mpr ⟨(hTp q hq).2,dvd_refl _,(hTp q hq).2.ne_zero⟩))
    (fun q hq => (hinfo q (hTp q hq).1).1)
    (fun q hq => (hTp q hq).2) (fun q hq => hallow q (hTp q hq).1)
  have hc := E1052ThickFibers.sum_composite_terminal_increments (T := Tc)
    (u := oddPart) (e := exponent) hL2 hFloor hB hB1
    (fun q hq => (hinfo q (hTc q hq).1).1)
    (fun q hq => ⟨(hinfo q (hTc q hq).1).2.1.1,(hTc q hq).2,(hinfo q (hTc q hq).1).2.1.2⟩)
    (fun q hq => allowed_mod_three (hallow q (hTc q hq).1))
  have hcEq : (∑ q ∈ Tc, increment q) = ∑ q ∈ Tc,2/((q:ℚ)-1) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [increment,coefficient,if_neg (fun h => (hTc q hq).2 h.1)]
  calc
    _ = (∑ q ∈ Tp,increment q)+(∑ q ∈ Tc,increment q) :=
      (Finset.sum_filter_add_sum_filter_not T (fun q => (oddPart q).Prime) increment).symm
    _ ≤ ((L:ℚ)/((L:ℚ)-1))*(∑ z ∈ S,weight z/(z:ℚ)) +
        ((L:ℚ)/((L:ℚ)-1))*(4/3)*(B^2/(1-B)) :=
      add_le_add hp (hcEq.trans_le hc)
    _ = _ := by rw [mul_add,mul_assoc]

end E1052ThickNonMersenne

-- Component: SmallSupport.lean
namespace E1052ThickMersenne

def known : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783}

def consumed : Finset ℕ := {3, 5, 7, 31, 223}

def support : Finset ℕ := insert 7927 (insert 8191 (insert 16381 known))

private theorem known_subset_support : known ⊆ support := by
  intro p hp
  simp [support, hp]

private theorem closed_check {u : ℕ} (hu : u = 1 ∨ u ∈ support) :
    u ∉ consumed → ∀ k : Fin 15, let q := 2 ^ k.val * u - 1
      1899 ≤ q → q < 24159 → q.Prime → q ∈ support := by
  intro hUsed k
  simp only [support, known, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try norm_num [consumed] at hUsed
  all_goals
    fin_cases k <;> norm_num [support, known]

theorem small_support (P S : Finset ℕ) (L : ℕ)
    (hL : L ≤ 12080)
    (hPrime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ p ∈ S, L ≤ p)
    (hGap : ∀ p ∈ P, p < 1899 → p ∈ known)
    (hSource : ∀ p ∈ P, ∀ r, r.Prime → r ∣ p + 1 → r = 2 ∨ r ∈ P ∨ r ∈ S)
    (hSquare : ∀ p ∈ P, ∀ r ∈ P, ¬r ^ 2 ∣ p + 1)
    (hConsumed : ∀ p ∈ P, 1899 ≤ p → ∀ r ∈ consumed, ¬r ∣ p + 1) :
    ∀ p ∈ P, p < 2 * L - 1 → p ∈ support := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hsmall
    by_cases hlow : p < 1899
    · exact known_subset_support (hGap p hp hlow)
    let k := (p + 1).factorization 2
    let u := ordCompl[2] (p + 1)
    have hdecomp : 2 ^ k * u = p + 1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    have huPos : 0 < u := Nat.ordCompl_pos _ (by omega)
    have huDvd : u ∣ p + 1 := Nat.ordCompl_dvd _ _
    have huOdd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hpOdd := (hPrime p hp).1.odd_of_ne_two (hPrime p hp).2
    have hTwo : 2 ∣ p + 1 := by
      have := Nat.odd_iff.mp hpOdd
      omega
    have hkPos : 0 < k := Nat.prime_two.factorization_pos_of_dvd (by omega) hTwo
    have huSmall : 2 * u ≤ p + 1 := by
      have hpw : 2 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
      calc
        2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ hpw
        _ = p + 1 := hdecomp
    have hPowBound : k < 15 := by
      by_contra! hk
      have hpw := Nat.pow_le_pow_right (n := 2) (by decide) hk
      have hle : 2 ^ k ≤ 2 ^ k * u := by
        simpa using Nat.mul_le_mul_left (2 ^ k) (show 1 ≤ u by omega)
      norm_num at hpw
      omega
    have hDivisor (r : ℕ) (hr : r.Prime) (hrDvd : r ∣ u) :
        r ∈ P ∧ (r = 19 ∨ 991 ≤ r) := by
      have hrLe := Nat.le_of_dvd huPos hrDvd
      have hrDvdP := hrDvd.trans huDvd
      rcases hSource p hp r hr hrDvdP with he | hrP | hrS
      · exact (huOdd (he ▸ hrDvd)).elim
      · refine ⟨hrP, ?_⟩
        by_cases h : r < 1899
        · have hKnown := hGap r hrP h
          have hNot : r ∉ consumed := fun hrC => (hConsumed p hp (by omega) r hrC) hrDvdP
          simp [known] at hKnown
          simp [consumed] at hNot
          omega
        · omega
      · have := hK r hrS
        omega
    have huSupport : u = 1 ∨ u ∈ support := by
      by_cases hu1 : u = 1
      · exact Or.inl hu1
      obtain ⟨r, hr, hrDvd⟩ := Nat.exists_prime_and_dvd hu1
      have hrFacts := hDivisor r hr hrDvd
      have hrLe := Nat.le_of_dvd huPos hrDvd
      have hrEq : u = r := by
        obtain ⟨v, hv⟩ := hrDvd
        by_cases hv1 : v = 1
        · simpa [hv1] using hv
        obtain ⟨s, hs, hsDvd⟩ := Nat.exists_prime_and_dvd hv1
        have hrsDvd : r * s ∣ u := by
          obtain ⟨w, hw⟩ := hsDvd
          exact ⟨w, by rw [hv, hw, Nat.mul_assoc]⟩
        have hsFacts := hDivisor s hs ((dvd_mul_left s r).trans hrsDvd)
        have hrsNe : r ≠ s := by
          intro he
          apply hSquare p hp r hrFacts.1
          simpa [← he, pow_two] using hrsDvd.trans huDvd
        have hrsLower : 18829 ≤ r * s := by
          rcases hrFacts.2 with he | hrBig
          · rcases hsFacts.2 with he' | hsBig
            · omega
            · rw [he]
              exact Nat.mul_le_mul_left 19 hsBig
          · have hsSmall : 19 ≤ s := by omega
            exact Nat.mul_le_mul hrBig hsSmall
        have hrsLe := Nat.le_of_dvd huPos hrsDvd
        omega
      right
      rw [hrEq]
      exact ih r (by omega) hrFacts.1 (by omega)
    have huNot : u ∉ consumed := fun hu => hConsumed p hp (by omega) u hu huDvd
    have hcert := closed_check huSupport huNot ⟨k, hPowBound⟩
    dsimp at hcert
    rw [hdecomp, Nat.add_sub_cancel] at hcert
    exact hcert (by omega) (by omega) (hPrime p hp).1

end E1052ThickMersenne

-- Component: FermatArithmetic.lean
namespace E1052ThickMersenne

/-!
The repeated-squaring routine and its specification are taken from
`proofs/oeis-a122045.lean` in the merged Open Math Agents repository.
This copy avoids an extra project import in the final registered proof.
-/

/-- `acc * b ^ e % m` by repeated squaring; `fuel` bounds the number of bits of `e`. -/
def powMod (m fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => Nat.mod acc m)
    (fun _ ih b e acc => cond (Nat.beq e 0) (Nat.mod acc m)
      (ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
        (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc))) fuel

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact Nat.beq_refl a

theorem powMod_zero (m b e acc : ℕ) : powMod m 0 b e acc = acc % m := rfl

theorem powMod_succ (m fuel b e acc : ℕ) : powMod m (fuel + 1) b e acc =
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc) := by
  show cond (Nat.beq e 0) _ _ = _
  by_cases h0 : e = 0
  · subst h0; rfl
  · rw [beq_false h0, if_neg h0]
    show powMod m fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
      (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc) = _
    by_cases h2 : e % 2 = 1
    · have h2' : Nat.mod e 2 = 1 := h2
      rw [beq_true h2', if_pos h2]; rfl
    · have h2' : Nat.mod e 2 ≠ 1 := h2
      rw [beq_false h2', if_neg h2]; rfl

theorem powMod_spec (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod_zero]
  | succ fuel ih =>
    intro b e acc he
    rw [powMod_succ]
    by_cases h0 : e = 0
    · subst h0
      simp
    · have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [if_neg h0, ih _ _ _ he2]
      have hb : (b * b % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
        rw [pow_mul, sq]
        exact (Nat.mod_modEq _ _).pow _
      rcases Nat.mod_two_eq_zero_or_one e with hr | hr
      · rw [if_neg (by omega)]
        have he' : e = 2 * (e / 2) := by omega
        have := hb.mul_left acc
        rw [← he'] at this
        exact this
      · rw [if_pos hr]
        have he' : b ^ e = b * b ^ (2 * (e / 2)) := by
          rw [← pow_succ']
          congr 1
          omega
        have := (Nat.mod_modEq (acc * b) m).mul hb
        rw [he', ← mul_assoc]
        exact this

def possible (q : ℕ) : Bool :=
  (q % 3 == 1) && [2, 3, 5, 7].all
    (fun b => powMod q ((q - 1).log2 + 1) b (q - 1) 1 == 1)

theorem possible_of_prime {q : ℕ} (hq : q.Prime) (hq7 : 7 < q)
    (hq3 : q % 3 = 1) : possible q = true := by
  simp only [possible, Bool.and_eq_true, beq_iff_eq, hq3, true_and, List.all_eq_true]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hb0 : 0 < b := by omega
  have hbq : b < q := by omega
  have hn : ¬ q ∣ b := fun hd => (not_le_of_gt hbq) (Nat.le_of_dvd hb0 hd)
  have hm := Nat.ModEq.pow_card_sub_one_eq_one hq ((hq.coprime_iff_not_dvd.mpr hn).symm)
  rw [powMod_spec _ _ _ _ _ Nat.lt_log2_self, one_mul]
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using hm

end E1052ThickMersenne

-- Component: BetaCore.body
namespace E1052ThickMersenne

open E1052ThickPaths

inductive Mode
  | low
  | reserved
  | high
  deriving DecidableEq

structure Flags where
  at7927 : Bool
  at37657 : Bool
  at8191 : Bool
  at16381 : Bool

def lower : Mode → ℕ
  | .low => 5777
  | .reserved => 5777
  | .high => 6302

def otherLower : Mode → ℕ
  | .low => 5777
  | .reserved => 36724
  | .high => 6302

def floor (mode : Mode) (p : ℕ) : ℕ :=
  min (max (p+1) (2*lower mode-1)) (otherLower mode)

def absent (f : Flags) (q : ℕ) : Bool :=
  (q == 7927 && !f.at7927) || (q == 37657 && !f.at37657) ||
    (q == 8191 && !f.at8191) || (q == 16381 && !f.at16381)

def forced (f : Flags) (p : ℕ) : Option ℕ :=
  if p == 991 && f.at7927 then some 7927
  else if p == 19 && f.at37657 then some 37657
  else if p == 8191 && f.at8191 && f.at16381 then some 16381
  else none

def used (f : Flags) (p : ℕ) : Bool :=
  decide (p ∈ consumed) || (forced f p).isSome || (p == 991 && f.at37657)

def allowed (f : Flags) (q : ℕ) : Bool :=
  !absent f q && (if q < 1899 then decide (q ∈ known) else possible q)

def cofactorOK (mode : Mode) (f : Flags) (p u : ℕ) : Bool :=
  (u == 1) || (decide (mode = .reserved) && u == 6841) ||
  (decide (p < u ∧ u < 2*lower mode-1) && !used f u && !absent f u)

def cofactors : List ℕ := [1,991,1783,7927,8191,6841]

def candidates (mode : Mode) (f : Flags) (p : ℕ) : List ℕ :=
  cofactors.flatMap fun u =>
    (List.range 17).filterMap fun k =>
      let m := 2^k*u
      let q := m*p-1
      if cofactorOK mode f p u && decide (1 ≤ k ∧ m < 2*floor mode p) &&
          allowed f q then some q else none

def genericCap (p : ℕ) : ℚ := 1+2/((p:ℚ)-1)

def fallback (mode : Mode) (p : ℕ) : ℚ := 1+2/(2*(p:ℚ)*(floor mode p:ℚ)-2)

def beta (mode : Mode) (f : Flags) (p : ℕ) : ℕ → ℚ
  | 0 => genericCap p
  | depth+1 => (1+1/(p:ℚ)) *
      match forced f p with
      | some q => beta mode f q depth
      | none => if used f p then 1 else
        ((candidates mode f p).map
          (fun q => min (genericCap q) (beta mode f q depth))).foldr max (fallback mode p)

def routed (mode : Mode) (f : Flags) (p q : ℕ) : Prop :=
  match forced f p with
  | some r => q = r
  | none => used f p = false ∧
      (2*p*floor mode p ≤ q+1 ∨ q ∈ candidates mode f p)

private theorem base_le_fold (b : ℚ) (xs : List ℚ) : b ≤ xs.foldr max b := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right x _)

private theorem mem_le_fold (b : ℚ) {x : ℚ} {xs : List ℚ} :
    x ∈ xs → x ≤ xs.foldr max b := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons, List.foldr_cons]
    rintro (rfl | h)
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem floor_pos (mode : Mode) (p : ℕ) : 0 < floor mode p := by
  cases mode <;> simp only [floor, lower, otherLower] <;> omega

theorem floor_upper (mode : Mode) (p : ℕ) : floor mode p ≤ 36724 := by
  have hUpper : otherLower mode ≤ 36724 := by cases mode <;> decide
  exact (min_le_right _ _).trans hUpper

private theorem fallback_ge_one (mode : Mode) {p : ℕ} (hp : 19 ≤ p) :
    1 ≤ fallback mode p := by
  have hf : (1:ℚ) ≤ floor mode p := by exact_mod_cast floor_pos mode p
  have hp' : (19:ℚ) ≤ p := by exact_mod_cast hp
  have hprod : (19:ℚ)*1 ≤ (p:ℚ)*floor mode p :=
    mul_le_mul hp' hf (by norm_num) (by linarith)
  apply le_add_of_nonneg_right
  exact div_nonneg (by norm_num) (by linarith)

private theorem forced_large {f : Flags} {p q : ℕ} (h : forced f p = some q) :
    19 ≤ q := by
  unfold forced at h
  split at h
  · cases h
    decide
  · split at h
    · cases h
      decide
    · split at h <;> cases h
      decide

theorem beta_ge_one (mode : Mode) (f : Flags) (depth p : ℕ) (hp : 19 ≤ p) :
    1 ≤ beta mode f p depth := by
  induction depth generalizing p with
  | zero =>
    have hp' : (19:ℚ) ≤ p := by exact_mod_cast hp
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  | succ depth ih =>
    rw [beta]
    have hown : (1:ℚ) ≤ 1+1/(p:ℚ) := le_add_of_nonneg_right (by positivity)
    refine one_le_mul_of_one_le_of_one_le hown ?_
    split
    next q h => exact ih q (forced_large h)
    next =>
      split_ifs
      · exact le_rfl
      · exact (fallback_ge_one mode hp).trans (base_le_fold _ _)

theorem path_geometry {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {p : ℕ} {xs : List ℕ}
    (hC : List.IsChain (LeastChild P) (p::xs))
    (hMem : ∀ q ∈ p::xs, q ∈ P) :
    List.IsChain (fun c q : ℕ => 2*c ≤ q+1) (p::xs) := by
  induction xs generalizing p with
  | nil => simp
  | cons q xs ih =>
    obtain ⟨hc,ht⟩ := List.isChain_cons_cons.mp hC
    have hp := hP p (hMem p (by simp))
    have hq := hP q (hMem q (by simp))
    obtain ⟨m,hm,_,he⟩ := even_multiplier hp.1 hp.2 hq.1 hq.2 hc.1
    apply List.isChain_cons_cons.mpr
    refine ⟨?_, ih ht (fun z hz => hMem z (List.mem_cons_of_mem _ hz))⟩
    rw [he]
    exact Nat.mul_le_mul_right _ hm

private theorem geometry_le_fallback {mode : Mode} {p q : ℕ} (hp : 19 ≤ p)
    (hlarge : 2*p*floor mode p ≤ q+1) :
    genericCap q ≤ fallback mode p := by
  have hq : (2:ℚ)*p*floor mode p ≤ (q:ℚ)+1 := by exact_mod_cast hlarge
  have hp' : (19:ℚ) ≤ p := by exact_mod_cast hp
  have hf : (1:ℚ) ≤ floor mode p := by exact_mod_cast floor_pos mode p
  have hbase : 0 < 2*(p:ℚ)*floor mode p-2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hf)]
  have hi : 2/((q:ℚ)-1) ≤ 2/(2*(p:ℚ)*floor mode p-2) :=
    div_le_div_of_nonneg_left (by norm_num) hbase (by linarith)
  unfold genericCap fallback
  linarith only [hi]

private theorem next_unconsumed {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp19 : 19 ≤ p) (hDvd : p ∣ q+1) (hq19 : 19 ≤ q) : q ∉ consumed := by
  intro hq
  simp [consumed] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · change p ∣ 2^5 at hDvd
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hDvd)).resolve_left
      hp.ne_one)
  · change p ∣ 2^5*7 at hDvd
    rcases hp.dvd_mul.mp hDvd with h2 | h7
    · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left
        hp.ne_one)
    · have := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7).resolve_left hp.ne_one
      omega

theorem beta_sound (mode : Mode) (f : Flags) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hroute : ∀ p ∈ P, ∀ q ∈ P, 19 ≤ p → p ∉ consumed →
      LeastChild P p q → routed mode f p q)
    (depth p : ℕ) (xs : List ℕ) (hp : 19 ≤ p) (hNo : p ∉ consumed)
    (hC : List.IsChain (LeastChild P) (p::xs))
    (hMem : ∀ q ∈ p::xs, q ∈ P) :
    pathAbundance p xs ≤ beta mode f p depth := by
  induction depth generalizing p xs with
  | zero => exact geometry_cap (by omega) (path_geometry hP hC hMem)
  | succ depth ih =>
    cases xs with
    | nil =>
      change (1+1/(p:ℚ))*1 ≤ _
      rw [beta]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split
      next q h => exact beta_ge_one mode f _ _ (forced_large h)
      next =>
        split_ifs
        · exact le_rfl
        · exact (fallback_ge_one mode hp).trans (base_le_fold _ _)
    | cons q xs =>
      obtain ⟨hc,ht⟩ := List.isChain_cons_cons.mp hC
      obtain ⟨hg,htg⟩ := List.isChain_cons_cons.mp (path_geometry hP hC hMem)
      have hpP := hMem p (by simp)
      have hqP := hMem q (by simp)
      have hqm : 19 ≤ q := by omega
      have hqn := next_unconsumed (hP p hpP).1 (hP p hpP).2 hp hc.1 hqm
      have hrec := ih q xs hqm hqn ht (fun z hz => hMem z (List.mem_cons_of_mem _ hz))
      have hgeom := geometry_cap (by omega : 2 ≤ q) htg
      have hstep := hroute p hpP q hqP hp hNo hc
      unfold routed at hstep
      change (1+1/(p:ℚ))*pathAbundance q xs ≤ _
      rw [beta]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      cases hh : forced f p with
      | some r =>
        simp only [hh] at hstep ⊢
        exact hstep ▸ hrec
      | none =>
        simp only [hh] at hstep ⊢
        rw [hstep.1]
        simp only [Bool.false_eq_true, if_false]
        rcases hstep.2 with hlarge | hlist
        · exact hgeom.trans ((geometry_le_fallback hp hlarge).trans (base_le_fold _ _))
        · exact (le_min hgeom hrec).trans
            (mem_le_fold _ (List.mem_map.mpr ⟨q,hlist,rfl⟩))

end E1052ThickMersenne

-- Component: BetaRoutes.body
namespace E1052ThickMersenne

open E1052ThickPaths

structure BranchFacts (mode : Mode) (f : Flags) (P S : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ∣ q+1 → p ∣ r+1 → q = r
  gap : ∀ p ∈ P, p < 1899 → p ∈ known
  known_mem : known ⊆ P
  cover : ∀ q ∈ P, ∀ r, r.Prime → r ∣ q+1 → r = 2 ∨ r ∈ P ∨ r ∈ S
  square : ∀ q ∈ P, ∀ r ∈ P, ¬r ^ 2 ∣ q+1
  lower_le : ∀ r ∈ S, lower mode ≤ r
  other_le : ∀ r ∈ S, (mode ≠ .reserved ∨ r ≠ 6841) → otherLower mode ≤ r
  bit7927 : f.at7927 = true ↔ 7927 ∈ P
  bit37657 : f.at37657 = true ↔ 37657 ∈ P
  bit8191 : f.at8191 = true ↔ 8191 ∈ P
  bit16381 : f.at16381 = true ↔ 16381 ∈ P

private theorem forced_cases {f : Flags} {p q : ℕ} (h : forced f p = some q) :
    (p = 991 ∧ q = 7927 ∧ f.at7927 = true) ∨
    (p = 19 ∧ q = 37657 ∧ f.at37657 = true) ∨
    (p = 8191 ∧ q = 16381 ∧ f.at8191 = true ∧ f.at16381 = true) := by
  unfold forced at h
  split at h
  next h1 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact Or.inl ⟨h1.1, (Option.some.inj h).symm, h1.2⟩
  next =>
    split at h
    next h2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact Or.inr (Or.inl ⟨h2.1, (Option.some.inj h).symm, h2.2⟩)
    next =>
      split at h
      next h3 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        exact Or.inr (Or.inr ⟨h3.1.1, (Option.some.inj h).symm, h3.1.2, h3.2⟩)
      next => cases h

private theorem forced_realized {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {p q : ℕ} (h : forced f p = some q) :
    q ∈ P ∧ p ∣ q+1 := by
  rcases forced_cases h with ⟨rfl,rfl,hbit⟩ | ⟨rfl,rfl,hbit⟩ | ⟨rfl,rfl,_,hbit⟩
  · exact ⟨B.bit7927.mp hbit, by decide⟩
  · exact ⟨B.bit37657.mp hbit, by decide⟩
  · exact ⟨B.bit16381.mp hbit, by decide⟩

private theorem least_binary {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {r q k : ℕ} (hr : r ∈ P) (he : q+1 = 2^k*r) : LeastChild P r q := by
  constructor
  · rw [he]
    exact dvd_mul_left _ _
  · intro t ht hd
    rw [he] at hd
    rcases (hP t ht).1.dvd_mul.mp hd with h2 | h
    · have ht2 := (Nat.dvd_prime Nat.prime_two).mp ((hP t ht).1.dvd_of_dvd_pow h2)
      exact False.elim (ht2.elim (hP t ht).1.ne_one (hP t ht).2)
    · exact le_of_eq (((Nat.dvd_prime (hP r hr).1).mp h).resolve_left
        (hP t ht).1.ne_one).symm

private theorem least37657 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    LeastChild P 19 37657 := by
  refine ⟨by decide, ?_⟩
  intro t ht hd
  change t ∣ 2*(19*991) at hd
  rcases (hP t ht).1.dvd_mul.mp hd with h2 | h
  · exact False.elim (((Nat.dvd_prime Nat.prime_two).mp h2).elim
      (hP t ht).1.ne_one (hP t ht).2)
  rcases (hP t ht).1.dvd_mul.mp h with hl | hr
  · have e := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hl).resolve_left
      (hP t ht).1.ne_one
    omega
  · have e := ((Nat.dvd_prime (by norm_num : Nat.Prime 991)).mp hr).resolve_left
      (hP t ht).1.ne_one
    omega

private theorem occupied_parent {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {r : ℕ} (h : used f r = true) :
    ∃ q t, q ∈ P ∧ r ∣ q+1 ∧ t ∈ P ∧ LeastChild P t q ∧
      (t = r ∨ forced f t = some q) := by
  simp only [used, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (hc | hf) | ⟨rfl,hb⟩
  · simp [consumed] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨5,3,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 1) (by decide),Or.inl rfl⟩
    · exact ⟨19,5,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 2) (by decide),Or.inl rfl⟩
    · exact ⟨223,7,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 5) (by decide),Or.inl rfl⟩
    · exact ⟨991,31,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 5) (by decide),Or.inl rfl⟩
    · exact ⟨1783,223,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 3) (by decide),Or.inl rfl⟩
  · cases hh : forced f r with
    | none => simp [hh] at hf
    | some q =>
      obtain ⟨hq,hd⟩ := forced_realized B hh
      rcases forced_cases hh with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,h8191,_⟩
      · exact ⟨7927,991,hq,hd,B.known_mem (by decide),
          least_binary B.prime (B.known_mem (by decide)) (k := 3) (by decide),Or.inl rfl⟩
      · exact ⟨37657,19,hq,hd,B.known_mem (by decide),least37657 B.prime,Or.inl rfl⟩
      · exact ⟨16381,8191,hq,hd,B.bit8191.mp h8191,
          least_binary B.prime (B.bit8191.mp h8191) (k := 1) (by decide),Or.inl rfl⟩
  · exact ⟨37657,19,B.bit37657.mp hb,by decide,B.known_mem (by decide),
      least37657 B.prime,Or.inr (by simp [forced,hb])⟩

theorem consumed_excluded {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) : ∀ q ∈ P, 1899 ≤ q → ∀ r ∈ consumed, ¬r ∣ q+1 := by
  intro q hq hbig r hused hd
  simp [consumed] at hused
  rcases hused with rfl | rfl | rfl | rfl | rfl
  · have := B.unique 3 (B.known_mem (by decide)) q hq 5 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 5 (B.known_mem (by decide)) q hq 19 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 7 (B.known_mem (by decide)) q hq 223 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 31 (B.known_mem (by decide)) q hq 991 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 223 (B.known_mem (by decide)) q hq 1783 (B.known_mem (by decide)) hd (by decide)
    omega

theorem absent_false {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {q : ℕ} (hq : q ∈ P) : absent f q = false := by
  cases h : absent f q
  · rfl
  simp only [absent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  rcases h with ((⟨rfl,he⟩ | ⟨rfl,he⟩) | ⟨rfl,he⟩) | ⟨rfl,he⟩
  · simp [B.bit7927.mpr hq] at he
  · simp [B.bit37657.mpr hq] at he
  · simp [B.bit8191.mpr hq] at he
  · simp [B.bit16381.mpr hq] at he

theorem allowed_of_mem {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {q : ℕ} (hq : q ∈ P) : allowed f q = true := by
  simp only [allowed,absent_false B hq,Bool.not_false,Bool.true_and]
  split_ifs with h
  · simpa using B.gap q hq h
  · have h3n : ¬3 ∣ q + 1 := consumed_excluded B q hq (by omega) 3 (by decide)
    have h3q : ¬3 ∣ q := by
      intro hd
      have := (Nat.dvd_prime (B.prime q hq).1).mp hd
      omega
    exact possible_of_prime (B.prime q hq).1 (by omega) (by omega)

private theorem cofactors_complete {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P)
    (hp19 : 19 ≤ p) (hc : LeastChild P p q) (hnone : forced f p = none)
    {m : ℕ} (hm : 2 ≤ m) (hmEven : Even m) (he : q+1 = m*p)
    (hmSmall : m < 2*floor mode p) : q ∈ candidates mode f p := by
  let k := m.factorization 2
  let u := ordCompl[2] m
  have hmk : 2^k*u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have huPos : 0 < u := Nat.ordCompl_pos _ (by omega)
  have huDvd : u ∣ m := Nat.ordCompl_dvd _ _
  have huOdd : ¬2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hk : 1 ≤ k := Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp hmEven)
  have hPow : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hk
  have hdouble := Nat.mul_le_mul_right u hPow
  rw [hmk] at hdouble
  have huSmall : u < floor mode p := by omega
  have hFloor := floor_upper mode p
  have hkSmall : k < 17 := by
    by_contra! hkLarge
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hkLarge
    have hmult : 2^k ≤ 2^k*u := by
      simpa using Nat.mul_le_mul_left (2^k) (show 1 ≤ u by omega)
    rw [hmk] at hmult
    norm_num at h
    omega
  have hDivisors (r : ℕ) (hrP : r.Prime) (hrD : r ∣ u) :
      991 ≤ r ∧ r ∈ cofactors ∧ cofactorOK mode f p r = true := by
    have hrLe := Nat.le_of_dvd huPos hrD
    have hrM := hrD.trans huDvd
    have hrShift : r ∣ q+1 := by
      rw [he]
      exact hrM.trans (dvd_mul_right _ _)
    rcases B.cover q hq r hrP hrShift with h2 | hr | hr
    · exact False.elim (huOdd (h2 ▸ hrD))
    · have hpr : p < r := by
        have hle := hc.2 r hr hrShift
        by_contra! h
        have e : r = p := by omega
        subst r
        apply B.square q hq p hp
        rw [he,pow_two,mul_comm m p]
        exact mul_dvd_mul_left p hrM
      have hUse : used f r = false := by
        cases hu : used f r
        · rfl
        obtain ⟨v,t,hv,hvd,ht,htc,htr⟩ := occupied_parent B hu
        have heq := B.unique r hr q hq v hv hrShift hvd
        subst v
        have htp : t = p := le_antisymm (htc.2 p hp hc.1) (hc.2 t ht htc.1)
        subst t
        rcases htr with h | h
        · omega
        · simp [hnone] at h
      have hsmall : r < 2*lower mode-1 := by
        unfold floor at huSmall
        omega
      have hL : lower mode ≤ 12080 := by cases mode <;> decide
      have hrSupp := small_support P S _ hL B.prime B.lower_le B.gap
        B.cover B.square (consumed_excluded B) r hr hsmall
      have huNot : r ∉ consumed := by
        intro hcon
        simp [used,hcon] at hUse
      have hcut : 2*lower mode-1 ≤ 12603 := by cases mode <;> decide
      have hfind : r = 991 ∨ r = 1783 ∨ r = 7927 ∨ r = 8191 := by
        simp [support,known] at hrSupp
        simp [consumed] at huNot
        omega
      refine ⟨by omega, ?_, ?_⟩
      · rcases hfind with rfl | rfl | rfl | rfl <;> simp [cofactors]
      · simp [cofactorOK,hpr,hsmall,hUse,absent_false B hr]
    · have hres : mode = .reserved ∧ r = 6841 := by
        by_contra! h
        have hh : mode ≠ .reserved ∨ r ≠ 6841 := by tauto
        have hlo := B.other_le r hr hh
        unfold floor at huSmall
        omega
      rcases hres with ⟨hm,rfl⟩
      subst mode
      exact ⟨by decide,by decide,by simp [cofactorOK]⟩
  have huCase : u ∈ cofactors ∧ cofactorOK mode f p u = true := by
    by_cases hu1 : u = 1
    · rw [hu1]
      exact ⟨by decide,by simp [cofactorOK]⟩
    obtain ⟨r,hr,hrD⟩ := Nat.exists_prime_and_dvd hu1
    have hrData := hDivisors r hr hrD
    obtain ⟨v,hv⟩ := hrD
    by_cases hv1 : v = 1
    · simpa [hv,hv1] using hrData.2
    obtain ⟨s,hs,hsD⟩ := Nat.exists_prime_and_dvd hv1
    have hrsD : r*s ∣ u := by
      obtain ⟨w,hw⟩ := hsD
      exact ⟨w,by rw [hv,hw,Nat.mul_assoc]⟩
    have hsD' := (dvd_mul_left s r).trans hrsD
    have hsData := hDivisors s hs hsD'
    have hlower : 982081 ≤ r*s := Nat.mul_le_mul hrData.1 hsData.1
    have hupper := Nat.le_of_dvd huPos hrsD
    omega
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨u,huCase.1,List.mem_filterMap.mpr ?_⟩
  refine ⟨k,List.mem_range.mpr hkSmall,?_⟩
  have hqEq : m*p-1 = q := by rw [← he]; omega
  change (if cofactorOK mode f p u && decide (1 ≤ k ∧ 2^k*u < 2*floor mode p) &&
    allowed f (2^k*u*p-1) then some (2^k*u*p-1) else none) = some q
  rw [hmk,hqEq]
  simp [hk,hmSmall,allowed_of_mem B hq,huCase.2]

theorem routes {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) :
    ∀ p ∈ P, ∀ q ∈ P, 19 ≤ p → p ∉ consumed → LeastChild P p q → routed mode f p q := by
  intro p hp q hq hp19 hncon hc
  unfold routed
  cases hforce : forced f p with
  | some r =>
    obtain ⟨hr,hd⟩ := forced_realized B hforce
    exact B.unique p hp q hq r hr hc.1 hd
  | none =>
    have hused : used f p = false := by
      cases h : used f p
      · rfl
      simp [used,hforce,hncon] at h
      rcases h with ⟨rfl,hb⟩
      have e := B.unique 991 hp q hq 37657 (B.bit37657.mp hb) hc.1 (by decide)
      subst q
      have hle := hc.2 19 (B.known_mem (by decide)) (by decide)
      omega
    refine ⟨hused,?_⟩
    by_cases hlarge : 2*p*floor mode p ≤ q+1
    · exact Or.inl hlarge
    obtain ⟨m,hm,hme,he⟩ := even_multiplier (B.prime p hp).1 (B.prime p hp).2
      (B.prime q hq).1 (B.prime q hq).2 hc.1
    have hmSmall : m < 2*floor mode p := by
      by_contra! h
      apply hlarge
      rw [he]
      simpa [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right p h
    exact Or.inr (cofactors_complete B hp hq hp19 hc hforce hm hme he hmSmall)

end E1052ThickMersenne

-- Component: EnvelopeValues.body
namespace E1052ThickMersenne

def mersenneTerminals : Finset ℕ := {3,7,31,8191,131071,524287}

def terminalWeight (mode : Mode) (f : Flags) (p : ℕ) : ℚ :=
  if p = 3 then (1+1/3)*(1+1/5)*beta mode f 19 4
  else if p = 7 then (1+1/7)*(1+1/223)*beta mode f 1783 4
  else if p = 31 then (1+1/31)*beta mode f 991 4
  else if p = 8191 then if f.at8191 then beta mode f 8191 4 else 1
  else if p = 131071 ∨ p = 524287 then beta mode f p 4
  else genericCap p

def mersenneWeight (mode : Mode) (f : Flags) : ℚ :=
  (([3,7,31,8191,131071,524287] : List ℕ).map (terminalWeight mode f)).prod *
    (536870912/536870911)

def budgetReciprocal : Mode → ℚ
  | .low => 4/(2097*11)
  | .reserved => 4/(2097*11)
  | .high => 4/(2097*12)

def weight (mode : Mode) (f : Flags) : ℚ :=
  (1+1/(2^48:ℚ)) * (1/(1-budgetReciprocal mode/lower mode)) * mersenneWeight mode f

def threshold : Mode → ℚ
  | .low => 1929/10000000
  | .reserved => 1975/10000000
  | .high => 1937/10000000

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem weights_certified (mode : Mode) (f : Flags)
    (h : ¬ (f.at7927 = true ∧ f.at37657 = true)) :
    weight mode f ≤ 2*(1-threshold mode) := by
  rcases f with ⟨b₁,b₂,b₃,b₄⟩
  cases mode <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄
  all_goals first | (exfalso; exact h ⟨rfl,rfl⟩) | decide +kernel

end E1052ThickMersenne

-- Component: MersenneEnvelope.body
namespace E1052ThickMersenne

open E1052ThickPaths
open scoped BigOperators

private theorem abundance_cons (p q : ℕ) (xs : List ℕ) :
    pathAbundance p (q::xs) = (1+1/(p:ℚ))*pathAbundance q xs := by
  simp only [pathAbundance,List.map_cons,List.prod_cons]

private theorem abundance_nil (p : ℕ) : pathAbundance p [] = 1+1/(p:ℚ) := by
  simp [pathAbundance]

private theorem one_step_head {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P)
    (hab : a ∣ b+1) (hb19 : 19 ≤ b) (hbNo : b ∉ consumed)
    (xs : List ℕ) (hC : List.IsChain (LeastChild P) (a::xs))
    (hMem : ∀ q ∈ a::xs, q ∈ P) :
    pathAbundance a xs ≤ (1+1/(a:ℚ))*beta mode f b 4 := by
  cases xs with
  | nil =>
    rw [abundance_nil]
    calc
      (1+1/(a:ℚ)) = (1+1/(a:ℚ))*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (beta_ge_one mode f 4 b hb19) (by positivity)
  | cons q xs =>
    obtain ⟨hc,ht⟩ := List.isChain_cons_cons.mp hC
    have hq := hMem q (by simp)
    have he := B.unique a ha q hq b hb hc.1 hab
    subst q
    rw [abundance_cons]
    exact mul_le_mul_of_nonneg_left
      (beta_sound mode f B.prime (routes B) 4 b xs hb19 hbNo ht
        (fun q hq => hMem q (List.mem_cons_of_mem _ hq))) (by positivity)

private theorem two_step_head {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {a b c : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ∣ b+1) (hbc : b ∣ c+1) (hc19 : 19 ≤ c) (hcNo : c ∉ consumed)
    (xs : List ℕ) (hC : List.IsChain (LeastChild P) (a::xs))
    (hMem : ∀ q ∈ a::xs, q ∈ P) :
    pathAbundance a xs ≤ (1+1/(a:ℚ))*(1+1/(b:ℚ))*beta mode f c 4 := by
  rw [mul_assoc]
  cases xs with
  | nil =>
    rw [abundance_nil]
    have hb1 : (1:ℚ) ≤ 1+1/(b:ℚ) := le_add_of_nonneg_right (by positivity)
    calc
      (1+1/(a:ℚ)) = (1+1/(a:ℚ))*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le hb1 (beta_ge_one mode f 4 c hc19)) (by positivity)
  | cons q xs =>
    obtain ⟨hcq,ht⟩ := List.isChain_cons_cons.mp hC
    have hq := hMem q (by simp)
    have he := B.unique a ha q hq b hb hcq.1 hab
    subst q
    rw [abundance_cons]
    exact mul_le_mul_of_nonneg_left
      (one_step_head B hb hc hbc hc19 hcNo xs ht
        (fun q hq => hMem q (List.mem_cons_of_mem _ hq))) (by positivity)

theorem mersenne_path_le {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) :
    ∀ r ∈ P, Terminal P r → ordCompl[2](r+1)=1 → ∀ xs,
      List.IsChain (LeastChild P) (r::xs) → (∀ q ∈ r::xs, q ∈ P) →
      pathAbundance r xs ≤ terminalWeight mode f r := by
  intro r hr _ _ xs hC hMem
  unfold terminalWeight
  split_ifs with h3 h7 h31 h8191 hbit hlarge
  · subst r
    exact two_step_head B hr (B.known_mem (by decide)) (B.known_mem (by decide))
      (b := 5) (c := 19) (by decide) (by decide) (by decide) (by decide) xs hC hMem
  · subst r
    exact two_step_head B hr (B.known_mem (by decide)) (B.known_mem (by decide))
      (b := 223) (c := 1783) (by decide) (by decide) (by decide) (by decide) xs hC hMem
  · subst r
    exact one_step_head B hr (B.known_mem (by decide)) (b := 991) (by decide)
      (by decide) (by decide) xs hC hMem
  · subst r
    exact beta_sound mode f B.prime (routes B) 4 8191 xs (by decide) (by decide) hC hMem
  · subst r
    exact (hbit (B.bit8191.mpr hr)).elim
  · have h19 : 19 ≤ r := by omega
    have hNo : r ∉ consumed := by simp [consumed]; omega
    exact beta_sound mode f B.prime (routes B) 4 r xs h19 hNo hC hMem
  · exact geometry_cap (B.prime r hr).1.two_le (path_geometry B.prime hC hMem)

private theorem not_prime_of_factor {p r : ℕ} (h1 : 1 < r) (h2 : r < p)
    (hd : r ∣ p) : ¬p.Prime :=
  fun hp => ((Nat.dvd_prime hp).mp hd).elim (by omega) (by omega)

private theorem small_mersenne {q : ℕ} (hprime : q.Prime)
    (hq : ∃ k : ℕ, q+1=2^k) (hlt : q < 2147483647) :
    q ∈ insert 127 mersenneTerminals := by
  obtain ⟨k,hk⟩ := hq
  have hk31 : k < 31 := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) h
    norm_num at hp
    omega
  have hM : q = mersenne k := by
    unfold mersenne
    omega
  have hkP : k.Prime := Nat.Prime.of_mersenne (by simpa only [hM] using hprime)
  subst q
  interval_cases k
  all_goals norm_num at hkP
  all_goals norm_num [mersenne,mersenneTerminals]
  · exact (not_prime_of_factor (r := 23) (by decide) (by decide) (by decide) hprime).elim
  · exact (not_prime_of_factor (r := 47) (by decide) (by decide) (by decide) hprime).elim
  · exact (not_prime_of_factor (r := 233) (by decide) (by decide) (by decide) hprime).elim

private theorem terminal_ge_one {mode : Mode} {f : Flags} {p : ℕ}
    (hp : p ∈ mersenneTerminals) : 1 ≤ terminalWeight mode f p := by
  simp [mersenneTerminals] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [terminalWeight]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (beta_ge_one mode f 4 19 (by decide))
  · norm_num [terminalWeight]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (beta_ge_one mode f 4 1783 (by decide))
  · norm_num [terminalWeight]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (beta_ge_one mode f 4 991 (by decide))
  · norm_num [terminalWeight]
    split_ifs
    · exact beta_ge_one mode f 4 8191 (by decide)
    · exact le_rfl
  · simpa [terminalWeight] using beta_ge_one mode f 4 131071 (by decide)
  · simpa [terminalWeight] using beta_ge_one mode f 4 524287 (by decide)

private theorem list_matches_product (mode : Mode) (f : Flags) :
    ((([3,7,31,8191,131071,524287] : List ℕ).map (terminalWeight mode f)).prod) =
      ∏ r ∈ mersenneTerminals, terminalWeight mode f r := by
  unfold mersenneTerminals
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),Finset.prod_singleton]
  simp

theorem mersenne_product_le {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S)
    (tailBound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
      (∀ q ∈ Q, a ≤ q) → (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
      ∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-3)) :
    ∀ T : Finset ℕ, T ⊆ P → (∀ r ∈ T, Terminal P r ∧ ordCompl[2](r+1)=1) →
      (∏ r ∈ T, terminalWeight mode f r) ≤ mersenneWeight mode f := by
  intro T hT hm
  classical
  let A := T.filter (fun q => q < 2147483647)
  let C := T.filter (fun q => ¬q < 2147483647)
  have hPower (q) (hq : q ∈ T) : ∃ k : ℕ, q+1=2^k := by
    refine ⟨(q+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    rw [(hm q hq).2,mul_one] at h
    exact h.symm
  have hA : A ⊆ mersenneTerminals := by
    intro q hq
    obtain ⟨hqT,hqSmall⟩ := Finset.mem_filter.mp hq
    have hcases := small_mersenne (B.prime q (hT hqT)).1 (hPower q hqT) hqSmall
    rcases Finset.mem_insert.mp hcases with rfl | h
    · have := B.gap 127 (hT hqT) (by decide)
      exact False.elim ((by decide : 127 ∉ known) this)
    · exact h
  have hS : ∏ r ∈ A, terminalWeight mode f r ≤
      ∏ r ∈ mersenneTerminals, terminalWeight mode f r :=
    Finset.prod_le_prod_of_subset_of_one_le hA
      (fun i hi => (terminal_ge_one (hA hi)).trans' (by norm_num))
      (fun i hi _ => terminal_ge_one hi)
  have hBig (q) (hq : q ∈ C) : 2147483647 ≤ q := by
    have := (Finset.mem_filter.mp hq).2
    omega
  have hDouble : ∀ q ∈ C, ∀ q' ∈ C, q < q' → 2*q+1 ≤ q' := by
    intro q hq r hr hqr
    obtain ⟨k,hk⟩ := hPower q (Finset.mem_filter.mp hq).1
    obtain ⟨j,hj⟩ := hPower r (Finset.mem_filter.mp hr).1
    have hkj : k < j := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (n := 2) (by decide) h
      omega
    have hx := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ j by omega)
    rw [pow_succ,← hk,← hj] at hx
    omega
  have hTail : ∏ q ∈ C, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 536870912/536870911 := by
    calc
      _ ≤ ((2147483647:ℚ)+1)/((2147483647:ℚ)-3) :=
        tailBound C.card C 2147483647 rfl (by decide) hBig hDouble
      _ = _ := by norm_num
  have hC : ∏ r ∈ C, terminalWeight mode f r ≤ 536870912/536870911 := by
    have he : ∏ r ∈ C, terminalWeight mode f r =
        ∏ q ∈ C, (((q:ℚ)+1)/((q:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro r hr
      have h := hBig r hr
      have r3 : r ≠ 3 := by omega
      have r7 : r ≠ 7 := by omega
      have r31 : r ≠ 31 := by omega
      have r8191 : r ≠ 8191 := by omega
      have rbig : ¬ (r = 131071 ∨ r = 524287) := by omega
      simp only [terminalWeight,r3,r7,r31,r8191,rbig,if_false,genericCap]
      have hrR : (2147483647:ℚ) ≤ r := by exact_mod_cast h
      field_simp [show (r:ℚ)-1 ≠ 0 by linarith]
      <;> ring
    rw [he]
    exact hTail
  have hBoth : ∏ r ∈ T, terminalWeight mode f r =
      (∏ r ∈ A, terminalWeight mode f r)*(∏ r ∈ C, terminalWeight mode f r) :=
    (Finset.prod_filter_mul_prod_filter_not T _ _).symm
  rw [hBoth,mersenneWeight,list_matches_product]
  apply mul_le_mul hS hC
  · apply Finset.prod_nonneg
    intro r hr
    have h := hBig r hr
    have r3 : r ≠ 3 := by omega
    have r7 : r ≠ 7 := by omega
    have r31 : r ≠ 31 := by omega
    have r8191 : r ≠ 8191 := by omega
    have rbig : ¬ (r = 131071 ∨ r = 524287) := by omega
    simp only [terminalWeight,r3,r7,r31,r8191,rbig,if_false,genericCap]
    have hrR : (2147483647:ℚ) ≤ r := by exact_mod_cast h
    apply le_trans (by norm_num : (0:ℚ)≤1)
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  · exact Finset.prod_nonneg (fun q hq => (terminal_ge_one hq).trans' (by norm_num))

end E1052ThickMersenne

-- Component: root/Aggregation.lean
open scoped BigOperators

namespace E1052ThickAggregation

/-- An affine reciprocal estimate with a finite list of explicit exceptions.
The correction list is charged once, without sorting the kernel primes. -/
theorem affine_exception_sum (S E : Finset ℕ) (f R : ℕ → ℚ) (α δ B : ℚ)
    (hα : 0 ≤ α) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B)
    (hR : ∀ z ∈ E, 0 ≤ R z)
    (hgen : ∀ z ∈ S, z ∉ E → f z ≤ α * (1 / (z : ℚ)) + δ)
    (hexc : ∀ z ∈ S, z ∈ E → f z ≤ α * (1 / (z : ℚ)) + δ + R z) :
    (∑ z ∈ S, f z) ≤ α * B + (S.card : ℚ) * δ + ∑ z ∈ E, R z := by
  classical
  have hpoint (z : ℕ) (hz : z ∈ S) :
      f z ≤ α * (1 / (z : ℚ)) + δ + if z ∈ E then R z else 0 := by
    by_cases he : z ∈ E
    · simpa only [if_pos he] using hexc z hz he
    · simpa only [if_neg he, add_zero] using hgen z hz he
  have hcorr : (∑ z ∈ S, if z ∈ E then R z else 0) ≤ ∑ z ∈ E, R z := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => (Finset.mem_filter.mp hz).2) (fun z hz _ => hR z hz)
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hs
  have hαB := mul_le_mul_of_nonneg_left hB hα
  linarith only [hs, hαB, hcorr]

theorem erase_reciprocal_budget (S : Finset ℕ) (B : ℚ) {p : ℕ}
    (hp : p ∈ S) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B) :
    (∑ z ∈ S.erase p, 1 / (z : ℚ)) ≤ B - 1 / (p : ℚ) := by
  have he := Finset.sum_erase_add S (fun z => 1 / (z : ℚ)) hp
  linarith

set_option maxHeartbeats 1000000 in
theorem reserved_floor {S : Finset ℕ} (h6841 : 6841 ∈ S)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067)
    {z : ℕ} (hz : z ∈ S) (hne : z ≠ 6841) (hz0 : 0 < z) : 36724 ≤ z := by
  have hrem := erase_reciprocal_budget S (4 / 23067) h6841 hB
  have hzE : z ∈ S.erase 6841 := Finset.mem_erase.mpr ⟨hne, hz⟩
  have hnonneg (q : ℕ) : (0 : ℚ) ≤ 1 / (q : ℚ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg q)
  have hsingle : 1 / (z : ℚ) ≤ ∑ q ∈ S.erase 6841, 1 / (q : ℚ) :=
    Finset.single_le_sum (f := fun (q : ℕ) => 1 / (q : ℚ)) (fun q _ => hnonneg q) hzE
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz0
  have hbound := (div_le_iff₀ hzq).mp (hsingle.trans hrem)
  by_contra hlt
  have hzle : z ≤ 36723 := by omega
  have hzleq : (z : ℚ) ≤ 36723 := by exact_mod_cast hzle
  norm_num at hbound
  linarith only [hbound, hzleq]

def reservedPrimeBound : ℚ :=
  4778129 / (4194304 * 6841) +
  (1059 / 1000) * (4 / 23067 - 1 / 6841) + 7 * (2000 / 10^10) +
  ((4802900 / 4194304 - 1059 / 1000) / 212851 - 2000 / 10^10)

def unreservedPrimeBound : ℚ :=
  (1098 / 1000) * (4 / 23067) + 8 * (1500 / 10^10) +
  ((4634946 / 4194304 - 1098 / 1000) / 10321 - 1500 / 10^10) +
  ((4678976 / 4194304 - 1098 / 1000) / 35311 - 1500 / 10^10) +
  ((4802900 / 4194304 - 1098 / 1000) / 212851 - 1500 / 10^10)

/-- Use the largest reciprocal budget (h=9) and largest cardinality (h=20).
The slack is wide enough to avoid thirteen separate rational comparisons. -/
def manyPrimeBound : ℚ :=
  (1123 / 1000) * (4 / 25164) + 20 * (1800 / 10^10) +
  ((4778129 / 4194304 - 1123 / 1000) / 6841 - 1800 / 10^10)

def terminalBound (L : ℕ) (B prime : ℚ) : ℚ :=
  (L : ℚ) / (L - 1) * (prime + (4 / 3) * B^2 / (1 - B))

theorem reserved_numeric :
    terminalBound 5777 (4 / 23067) reservedPrimeBound < 1975 / 10^7 := by
  norm_num [terminalBound, reservedPrimeBound]

theorem unreserved_numeric :
    terminalBound 5777 (4 / 23067) unreservedPrimeBound < 1929 / 10^7 := by
  norm_num [terminalBound, unreservedPrimeBound]

theorem many_numeric :
    terminalBound 6302 (4 / 25164) manyPrimeBound < 1937 / 10^7 := by
  norm_num [terminalBound, manyPrimeBound]

/-- Final abundance contradiction once the independent terminal estimates
and the small Mersenne branch product have been established. -/
theorem abundance_contradiction {A W D t : ℚ}
    (hA : 2 ≤ A) (hAD : A * (1 - D) ≤ W)
    (hW : W ≤ 2 * (1 - t)) (hD : D < t) (ht : t < 1) : False := by
  have hpos : 0 < 1 - D := by linarith
  have hmul := mul_le_mul_of_nonneg_right hA hpos.le
  nlinarith

end E1052ThickAggregation

-- Component: root/CoefficientSums.body
namespace E1052ThickAggregation

theorem weighted_coefficient_sum (S E : Finset ℕ) (w C : ℕ → ℚ) (α δ B : ℚ)
    (hpos : ∀ z ∈ S, 0 < z)
    (hα : 0 ≤ α) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B)
    (hR : ∀ z ∈ E, 0 ≤ (C z - α) / (z : ℚ) - δ)
    (hgen : ∀ z ∈ S, z ∉ E → w z ≤ α + δ * z)
    (hexc : ∀ z ∈ S, z ∈ E → w z ≤ C z) :
    (∑ z ∈ S, w z / (z : ℚ)) ≤ α * B + (S.card : ℚ) * δ +
      ∑ z ∈ E, ((C z - α) / (z : ℚ) - δ) := by
  apply affine_exception_sum S E (fun z => w z / z)
    (fun z => (C z - α) / z - δ) α δ B hα hB hR
  · intro z hz hne
    have hzq : (0:ℚ) < z := by exact_mod_cast hpos z hz
    calc
      w z / z ≤ (α + δ * z) / z :=
        div_le_div_of_nonneg_right (hgen z hz hne) hzq.le
      _ = α * (1 / (z:ℚ)) + δ := by field_simp
  · intro z hz he
    have hzq : (0:ℚ) < z := by exact_mod_cast hpos z hz
    calc
      w z / z ≤ C z / z := div_le_div_of_nonneg_right (hexc z hz he) hzq.le
      _ = α * (1 / (z:ℚ)) + δ + ((C z - α) / z - δ) := by ring

def exceptionCap (z : ℕ) : ℚ :=
  if z = 6841 then 4778129 / 4194304 else
  if z = 10321 then 4634946 / 4194304 else
  if z = 35311 then 4678976 / 4194304 else
  4802900 / 4194304

theorem sum_reserved {S : Finset ℕ} {w : ℕ → ℚ}
    (hpos : ∀ z ∈ S, 0 < z) (hcard : S.card = 8) (h6841 : 6841 ∈ S)
    (hB : (∑ z ∈ S, 1 / (z:ℚ)) ≤ 4 / 23067)
    (h6841cap : w 6841 ≤ 4778129 / 4194304)
    (hgen : ∀ z ∈ S.erase 6841, z ≠ 212851 →
      w z ≤ 1059 / 1000 + (2000 / 10^10:ℚ) * z)
    (hexc : w 212851 ≤ 4802900 / 4194304) :
    (∑ z ∈ S, w z / (z:ℚ)) ≤ reservedPrimeBound := by
  have hcount : (S.erase 6841).card = 7 := by
    rw [Finset.card_erase_of_mem h6841, hcard]
  have hs := weighted_coefficient_sum (S.erase 6841) {212851} w exceptionCap
    (1059 / 1000) (2000 / 10^10) (4 / 23067 - 1 / 6841)
    (fun z hz => hpos z (Finset.mem_of_mem_erase hz)) (by norm_num)
    (erase_reciprocal_budget S _ h6841 hB)
    (by intro z hz; simp only [Finset.mem_singleton] at hz; subst z; norm_num [exceptionCap])
    (by intro z hz hn; exact hgen z hz (by simpa using hn))
    (by intro z hz he; simp only [Finset.mem_singleton] at he; subst z
        simpa [exceptionCap] using hexc)
  have hsplit := Finset.sum_erase_add S (fun z => w z / (z:ℚ)) h6841
  have hterm := div_le_div_of_nonneg_right h6841cap (by norm_num : (0:ℚ) ≤ 6841)
  simp only [Finset.sum_singleton, hcount, Nat.cast_ofNat] at hs
  norm_num [exceptionCap, reservedPrimeBound] at hs ⊢
  linarith

theorem sum_unreserved {S : Finset ℕ} {w : ℕ → ℚ}
    (hpos : ∀ z ∈ S, 0 < z) (hcard : S.card = 8)
    (hB : (∑ z ∈ S, 1 / (z:ℚ)) ≤ 4 / 23067)
    (hgen : ∀ z ∈ S, z ∉ ({10321,35311,212851}:Finset ℕ) →
      w z ≤ 1098 / 1000 + (1500 / 10^10:ℚ) * z)
    (hexc : ∀ z ∈ S, z ∈ ({10321,35311,212851}:Finset ℕ) → w z ≤ exceptionCap z) :
    (∑ z ∈ S, w z / (z:ℚ)) ≤ unreservedPrimeBound := by
  have hs := weighted_coefficient_sum S {10321,35311,212851} w exceptionCap
    (1098 / 1000) (1500 / 10^10) (4 / 23067) hpos (by norm_num) hB
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> norm_num [exceptionCap]) hgen hexc
  norm_num [hcard, exceptionCap, unreservedPrimeBound] at hs ⊢
  exact hs

theorem sum_many {S : Finset ℕ} {w : ℕ → ℚ}
    (hpos : ∀ z ∈ S, 0 < z) (hcard : S.card ≤ 20)
    (hB : (∑ z ∈ S, 1 / (z:ℚ)) ≤ 4 / 25164)
    (hgen : ∀ z ∈ S, z ≠ 6841 → w z ≤ 1123 / 1000 + (1800 / 10^10:ℚ) * z)
    (hexc : w 6841 ≤ 4778129 / 4194304) :
    (∑ z ∈ S, w z / (z:ℚ)) ≤ manyPrimeBound := by
  have hs := weighted_coefficient_sum S {6841} w exceptionCap
    (1123 / 1000) (1800 / 10^10) (4 / 25164) hpos (by norm_num) hB
    (by intro z hz; simp only [Finset.mem_singleton] at hz; subst z; norm_num [exceptionCap])
    (by intro z hz hn; exact hgen z hz (by simpa using hn))
    (by intro z hz he; simp only [Finset.mem_singleton] at he; subst z
        simpa [exceptionCap] using hexc)
  have hcount : (S.card:ℚ) ≤ 20 := by exact_mod_cast hcard
  norm_num [exceptionCap, manyPrimeBound] at hs ⊢
  linarith

end E1052ThickAggregation

-- Component: root/Balance.lean
open scoped BigOperators

namespace E1052ThickBalance

/-- The exact rational abundance identity from the registered natural-number
balance equation. This follows the algebra in ancestor `Erdos1052C7.masterT`. -/
theorem abundance_identity {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p)) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) = 2 := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hprod : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hP p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * (∏ p ∈ P, ((p : ℚ) + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, (p : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hE
    push_cast at h
    exact h
  have he : (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpq : (0 : ℚ) < p := by exact_mod_cast hP p hp
    field_simp
  have hpow : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [he]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem binary_abundance {m : ℕ} (hm : 48 ≤ m) :
    1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 48 := by
  have h := one_div_le_one_div_of_le (show (0 : ℚ) < (2 : ℚ) ^ 48 by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm)
  linarith

/-- Combine exact abundance with the leaf product bound, without expanding
large rational divisions in the main theorem. -/
theorem scaled_leaf_bound {m K K' : ℕ} {P : Finset ℕ} {F C W D : ℚ}
    (hP : ∀ p ∈ P, 0 < p) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p))
    (hm : 48 ≤ m) (hC : (K' : ℚ) / K ≤ C) (hC0 : 0 ≤ C)
    (hF : (∏ p ∈ P, (1 + 1 / (p : ℚ))) * (1 - D) ≤ F)
    (hD : D < 1) (hW : (1 + 1 / (2 : ℚ) ^ 48) * C * F ≤ W) :
    2 * (1 - D) ≤ W := by
  have hEq := abundance_identity hP hK hE
  have hbin := binary_abundance hm
  have hk0 : (0 : ℚ) ≤ (K' : ℚ) / K := by positivity
  have hprele : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      (1 + 1 / (2 : ℚ) ^ 48) * C :=
    mul_le_mul hbin hC hk0 (by positivity)
  have hprod0 : (0 : ℚ) ≤ (∏ p ∈ P, (1 + 1 / (p : ℚ))) * (1 - D) := by
    apply mul_nonneg (Finset.prod_nonneg fun p _ => by positivity)
    linarith
  have hmult := mul_le_mul hprele hF hprod0 (mul_nonneg (by positivity) hC0)
  calc
    2 * (1 - D) = ((1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K)) *
        ((∏ p ∈ P, (1 + 1 / (p : ℚ))) * (1 - D)) := by rw [← mul_assoc, hEq]
    _ ≤ (1 + 1 / (2 : ℚ) ^ 48) * C * F := hmult
    _ ≤ W := hW

end E1052ThickBalance

-- Component: lean/GenericFinish.body
namespace E1052ThickFinish

open scoped BigOperators
open E1052ThickPaths E1052ThickMersenne E1052ThickAggregation

/-- Finish the abundance contradiction from the physical branch data and
the certified terminal bounds, uniformly in the three budget cases. -/
theorem generic_finish {mode : Mode} {f : Flags} {P S : Finset ℕ}
    {m K K' : ℕ} {Q : ℚ}
    (B : BranchFacts mode f P S) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p))
    (hm : 48 ≤ m)
    (hC : (K' : ℚ) / K ≤ 1/(1-budgetReciprocal mode/lower mode))
    (hRecip : (∑ z ∈ S, 1/(z:ℚ)) ≤ budgetReciprocal mode)
    (hQ : (∑ z ∈ S, E1052ThickNonMersenne.weight z/(z:ℚ)) ≤ Q)
    (hSmall : terminalBound (lower mode) (budgetReciprocal mode) Q < threshold mode)
    (hCompatible : ¬ (f.at7927 = true ∧ f.at37657 = true))
    (tailBound : ∀ (n : ℕ) (T : Finset ℕ) (a : ℕ), T.card = n → 4 ≤ a →
      (∀ q ∈ T, a ≤ q) → (∀ q ∈ T, ∀ q' ∈ T, q < q' → 2*q+1 ≤ q') →
      ∏ q ∈ T, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-3)) :
    False := by
  let D := terminalBound (lower mode) (budgetReciprocal mode) Q
  have hD : D < threshold mode := hSmall
  have ht : threshold mode < 1 := by cases mode <;> norm_num [threshold]
  have hD1 : D < 1 := hD.trans ht
  have hL : 5777 ≤ lower mode := by cases mode <;> decide
  have hLq : (5777:ℚ) ≤ lower mode := by exact_mod_cast hL
  have hB1 : budgetReciprocal mode < 1 := by cases mode <;> norm_num [budgetReciprocal]
  have hC0 : (0:ℚ) ≤ 1/(1-budgetReciprocal mode/lower mode) := by
    cases mode <;> norm_num [budgetReciprocal,lower]
  have hKnown : ({3,5,7,19,31,223,991,1783}:Finset ℕ) ⊆ P := B.known_mem
  have hCover (q : ℕ) (hq : q ∈ P) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
      (hd : r ∣ q+1) : r ∈ P ∨ r ∈ S :=
    (B.cover q hq r hr hd).resolve_left hr2
  have hSum (T : Finset ℕ) (hTP : T ⊆ P)
      (hT : ∀ q ∈ T, Terminal P q ∧ ordCompl[2] (q+1) ≠ 1) :
      (∑ q ∈ T, E1052ThickNonMersenne.increment q) ≤ D := by
    apply (E1052ThickNonMersenne.terminal_sum_le B.prime hKnown B.unique hCover hL
      B.lower_le hRecip hB1 hTP hT).trans
    dsimp [D,terminalBound]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hQ _)
      (div_nonneg (by positivity) (by linarith))
  have hForest := forest_majorant B.prime B.unique (fun r => ordCompl[2] (r+1)=1)
    (terminalWeight mode f) E1052ThickNonMersenne.increment (mersenneWeight mode f) D
    (mersenne_path_le B) (E1052ThickNonMersenne.path_le B.prime hKnown B.unique hCover hL B.lower_le)
    (fun r hr _ _ => E1052ThickNonMersenne.increment_nonneg (B.prime r hr).1.two_le)
    (mersenne_product_le B tailBound) hSum hD1
  have hScaled : 2*(1-D) ≤ E1052ThickMersenne.weight mode f :=
    E1052ThickBalance.scaled_leaf_bound (fun p hp => (B.prime p hp).1.pos)
      hK hE hm hC hC0 hForest hD1 (le_refl _)
  exact abundance_contradiction (A := 2) (le_refl _) hScaled
    (weights_certified mode f hCompatible) hD ht

end E1052ThickFinish

-- Component: root/RegisteredSetup.body
namespace E1052ThickSetup

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- All structural inputs are extracted from the actual registered ancestors.
The square-kernel factor bound remains available separately from the path
estimates, so no assumption about the sizes of individual prime exponents is
needed. -/
structure PhysicalData (n : ℕ) (S : Finset ℕ) where
  P : Finset ℕ
  K : ℕ
  K' : ℕ
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  mem_iff : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S
  kernel : ∀ r : ℕ, r.Prime → r ∣ K → r ∈ S
  kernel_pos : 0 < K
  kernel_le : K ≤ K'
  kernel_ratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)^2)
  balance : (2 ^ padicValNat 2 n + 1) * K' * (∏ p ∈ P, (p + 1)) =
    2 ^ (padicValNat 2 n + 1) * K * (∏ p ∈ P, p)
  cover : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q + 1 → r ∈ P ∨ r ∈ S
  unique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q
  square : ∀ q ∈ P, ∀ r ∈ P, ¬ r^2 ∣ q + 1
  known_mem : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P
  gap : ∀ p ∈ P, p < 1899 → p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ)

theorem physical_data {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hFloor : ∀ z ∈ S, 5777 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) : Nonempty (PhysicalData n S) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  obtain ⟨K, K', P, hP, hK, hKK, hKr, hE, hMem⟩ := setup7 h hS h2
  have hN : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hAdm z hz⟩
  have hKpos : 0 < K := K_pos hN hK
  obtain ⟨hCover, _, hUnique, _, _, hSquare, _, _⟩ := facts hP hK hE
  have hCover' : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q + 1 → r ∈ P ∨ r ∈ S := by
    intro q hq r hr hr2 hd
    by_cases hs : r ∈ S
    · exact Or.inr hs
    · exact Or.inl (hCover r hr hr2 hs q hq hd)
  have hUnique' : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q := by
    intro r hr p hp q hq hd hd'
    obtain ⟨hrp, hr2, _, hrS⟩ := (hMem r).mp hr
    exact hUnique r hrp hr2 hrS p hp q hq hd hd'
  have hSquare' : ∀ q ∈ P, ∀ r ∈ P, ¬ r^2 ∣ q + 1 := by
    intro q hq r hr
    obtain ⟨hrp, hr2, _, hrS⟩ := (hMem r).mp hr
    simpa only [pow_two] using hSquare r hrp hr2 hrS q hq
  exact ⟨{
    P := P, K := K, K' := K', prime := hP, mem_iff := hMem,
    kernel := hK, kernel_pos := hKpos, kernel_le := hKK, kernel_ratio := hKr,
    balance := hE, cover := hCover', unique := hUnique', square := hSquare',
    known_mem := known_simple hMem hFloor h3 h5 h7 h19 h31 h223 h991 h1783,
    gap := physical_gap hMem hSmall }⟩

end E1052ThickSetup

-- Component: root/BranchAdapter.body
namespace E1052ThickSetup

open E1052ThickMersenne

def flagsFor (P : Finset ℕ) : Flags where
  at7927 := decide (7927 ∈ P)
  at37657 := decide (37657 ∈ P)
  at8191 := decide (8191 ∈ P)
  at16381 := decide (16381 ∈ P)

theorem branch_facts {n : ℕ} {S : Finset ℕ} (D : PhysicalData n S) (mode : Mode)
    (hFloor : ∀ r ∈ S, lower mode ≤ r)
    (hOther : ∀ r ∈ S, (mode ≠ .reserved ∨ r ≠ 6841) → otherLower mode ≤ r) :
    BranchFacts mode (flagsFor D.P) D.P S := by
  refine {
    prime := D.prime, unique := D.unique,
    gap := ?_, known_mem := ?_, cover := ?_, square := D.square,
    lower_le := hFloor, other_le := hOther,
    bit7927 := ?_, bit37657 := ?_, bit8191 := ?_, bit16381 := ?_ }
  · simpa only [known] using D.gap
  · simpa only [known] using D.known_mem
  · intro q hq r hr hd
    by_cases he : r = 2
    · exact Or.inl he
    · exact Or.inr (D.cover q hq r hr he hd)
  all_goals simp [flagsFor]

theorem flags_compatible {n : ℕ} {S : Finset ℕ} (D : PhysicalData n S) :
    ¬ ((flagsFor D.P).at7927 = true ∧ (flagsFor D.P).at37657 = true) := by
  rintro ⟨h1, h2⟩
  have h7927 : 7927 ∈ D.P := by simpa [flagsFor] using h1
  have h37657 : 37657 ∈ D.P := by simpa [flagsFor] using h2
  have he := D.unique 991 (D.known_mem (by decide)) 7927 h7927 37657 h37657
    (by decide) (by decide)
  norm_num at he

theorem repeated_factor_cap {n : ℕ} {S : Finset ℕ} (D : PhysicalData n S)
    (L : ℕ) (B : ℚ) (hL : 0 < L) (hFloor : ∀ r ∈ S, L ≤ r)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B) (hSmall : B / L < 1) :
    (D.K' : ℚ) / D.K ≤ 1 / (1 - B / L) := by
  apply D.kernel_ratio.trans
  exact E1052ThickBudget.nonsimple_abundance S L B (fun _ => 2) hL hFloor
    (fun _ _ => le_refl _) hB hSmall

end E1052ThickSetup

-- Component: root/KernelWeightBounds.body
namespace E1052ThickAggregation

open E1052ThickFiber
open E1052ThickNonMersenne

theorem effective_exception_bound {z : ℕ}
    (hz : z ∈ ({6841, 10321, 35311, 212851} : Finset ℕ)) :
    weight z ≤ exceptionCap z := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · change (primeWeight 6841 : ℚ) / 4194304 ≤ 4778129 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_6841) (by norm_num)
  · change (primeWeight 10321 : ℚ) / 4194304 ≤ 4634946 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_10321) (by norm_num)
  · change (primeWeight 35311 : ℚ) / 4194304 ≤ 4678976 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_35311) (by norm_num)
  · change (primeWeight 212851 : ℚ) / 4194304 ≤ 4802900 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_212851) (by norm_num)

theorem effective_reserved {z : ℕ} (hp : z.Prime) (hlo : 36724 ≤ z)
    (hne : z ≠ 212851) : weight z ≤ 1059 / 1000 + (2000 / 10^10 : ℚ) * z := by
  by_cases hsmall : z ≤ 2000000
  · simpa only [weight, if_pos hsmall] using weight_reserved hp hlo hsmall hne
  · rw [weight, if_neg hsmall]
    have hzq : (2000000 : ℚ) < z := by exact_mod_cast Nat.lt_of_not_ge hsmall
    norm_num
    linarith only [hzq]

theorem effective_unreserved {z : ℕ} (hp : z.Prime) (hlo : 5777 ≤ z)
    (h6841 : z ≠ 6841) (h10321 : z ≠ 10321) (h35311 : z ≠ 35311) (h212851 : z ≠ 212851) :
    weight z ≤ 1098 / 1000 + (1500 / 10^10 : ℚ) * z := by
  by_cases hsmall : z ≤ 2000000
  · simpa only [weight, if_pos hsmall] using
      weight_unreserved hp hlo hsmall h6841 h10321 h35311 h212851
  · rw [weight, if_neg hsmall]
    have hzq : (2000000 : ℚ) < z := by exact_mod_cast Nat.lt_of_not_ge hsmall
    norm_num
    linarith only [hzq]

theorem effective_many {z : ℕ} (hp : z.Prime) (hlo : 6302 ≤ z)
    (hne : z ≠ 6841) : weight z ≤ 1123 / 1000 + (1800 / 10^10 : ℚ) * z := by
  by_cases hsmall : z ≤ 2000000
  · simpa only [weight, if_pos hsmall] using weight_many hp hlo hsmall hne
  · rw [weight, if_neg hsmall]
    have hzq : (2000000 : ℚ) < z := by exact_mod_cast Nat.lt_of_not_ge hsmall
    norm_num
    linarith only [hzq]

theorem kernel_weight_reserved {S : Finset ℕ}
    (hPrime : ∀ z ∈ S, z.Prime) (hcard : S.card = 8) (h6841 : 6841 ∈ S)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067) :
    (∑ z ∈ S, weight z / (z : ℚ)) ≤ reservedPrimeBound := by
  apply sum_reserved (fun z hz => (hPrime z hz).pos) hcard h6841 hB
  · simpa [exceptionCap] using
      effective_exception_bound (z := 6841) (by decide)
  · intro z hz hne
    have hzS := Finset.mem_of_mem_erase hz
    exact effective_reserved (hPrime z hzS)
      (reserved_floor h6841 hB hzS (Finset.ne_of_mem_erase hz) (hPrime z hzS).pos) hne
  · simpa only [exceptionCap, if_neg (by decide : (212851 : ℕ) ≠ 6841),
      if_neg (by decide : (212851 : ℕ) ≠ 10321), if_neg (by decide : (212851 : ℕ) ≠ 35311)] using
      effective_exception_bound (z := 212851) (by decide)

theorem kernel_weight_unreserved {S : Finset ℕ}
    (hPrime : ∀ z ∈ S, z.Prime) (hFloor : ∀ z ∈ S, 5777 ≤ z)
    (hcard : S.card = 8) (h6841 : 6841 ∉ S)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067) :
    (∑ z ∈ S, weight z / (z : ℚ)) ≤ unreservedPrimeBound := by
  apply sum_unreserved (fun z hz => (hPrime z hz).pos) hcard hB
  · intro z hz hne
    have hz6841 : z ≠ 6841 := fun he => h6841 (he ▸ hz)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    exact effective_unreserved (hPrime z hz) (hFloor z hz) hz6841 hne.1 hne.2.1 hne.2.2
  · intro z hz he
    exact effective_exception_bound (Finset.mem_insert_of_mem he)

theorem kernel_weight_many {S : Finset ℕ}
    (hPrime : ∀ z ∈ S, z.Prime) (hFloor : ∀ z ∈ S, 6302 ≤ z)
    (hcard : S.card ≤ 20) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 25164) :
    (∑ z ∈ S, weight z / (z : ℚ)) ≤ manyPrimeBound := by
  apply sum_many (fun z hz => (hPrime z hz).pos) hcard hB
  · intro z hz hne
    exact effective_many (hPrime z hz) (hFloor z hz) hne
  · simpa [exceptionCap] using
      effective_exception_bound (z := 6841) (by decide)

end E1052ThickAggregation

-- Component: root/FinalSolution.body
open E1052ThickSetup E1052ThickBudget E1052ThickAggregation E1052ThickMersenne
open E1052ThickFinish

private theorem sevenBound :
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n → S.card ≤ 20 → S.card ≤ 7 := by
  intro n hn S hS hAdm hFat h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha h20
  by_contra hnot
  have h8 : 8 ≤ S.card := Nat.lt_of_not_ge hnot
  have hPrime : ∀ z ∈ S, z.Prime := fun z hz => ((hS z).mp hz).1
  obtain ⟨hFloor8, hBudget8⟩ := uniform_eight S (fun z hz => (hAdm z hz).2) hFat h8
  obtain ⟨D⟩ := physical_data hn hS hAdm hFloor8 h3 h5 h7 h19 h31 hSmall
    h223 h991 h1783 ha
  have hCompat := flags_compatible D
  by_cases hcard : S.card = 8
  · by_cases h6841 : 6841 ∈ S
    · have hOther : ∀ r ∈ S, (Mode.reserved ≠ Mode.reserved ∨ r ≠ 6841) →
          otherLower .reserved ≤ r := by
        intro r hr hh
        rcases hh with hbad | hne
        · exact False.elim (hbad rfl)
        · exact reserved_floor h6841 hBudget8 hr hne (hPrime r hr).pos
      have hBranch := branch_facts D .reserved hFloor8 hOther
      have hC := repeated_factor_cap D 5777 (4 / 23067) (by decide)
        hFloor8 hBudget8 (by norm_num)
      have hQ := kernel_weight_reserved hPrime hcard h6841 hBudget8
      apply generic_finish hBranch D.kernel_pos D.balance ha
        (by convert hC using 1 <;> norm_num [budgetReciprocal, lower])
        (by convert hBudget8 using 1 <;> norm_num [budgetReciprocal]) hQ
        (by convert reserved_numeric using 1 <;> norm_num [lower, budgetReciprocal, threshold]) hCompat
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
    · have hBranch := branch_facts D .low hFloor8
        (fun r hr _ => hFloor8 r hr)
      have hC := repeated_factor_cap D 5777 (4 / 23067) (by decide)
        hFloor8 hBudget8 (by norm_num)
      have hQ := kernel_weight_unreserved hPrime hFloor8 hcard h6841 hBudget8
      apply generic_finish hBranch D.kernel_pos D.balance ha
        (by convert hC using 1 <;> norm_num [budgetReciprocal, lower])
        (by convert hBudget8 using 1 <;> norm_num [budgetReciprocal]) hQ
        (by convert unreserved_numeric using 1 <;> norm_num [lower, budgetReciprocal, threshold]) hCompat
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
  · have h9 : 9 ≤ S.card := by
      clear * - h8 hcard
      omega
    obtain ⟨hFloor9, hBudget9⟩ := uniform_nine S (fun z hz => (hAdm z hz).2) hFat h9
    have hBranch := branch_facts D .high hFloor9
      (fun r hr _ => hFloor9 r hr)
    have hC := repeated_factor_cap D 6302 (4 / 25164) (by decide)
      hFloor9 hBudget9 (by norm_num)
    have hQ := kernel_weight_many hPrime hFloor9 h20 hBudget9
    apply generic_finish hBranch D.kernel_pos D.balance ha
      (by convert hC using 1 <;> norm_num [budgetReciprocal, lower])
      (by convert hBudget9 using 1 <;> norm_num [budgetReciprocal]) hQ
      (by convert many_numeric using 1 <;> norm_num [lower, budgetReciprocal, threshold]) hCompat
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound



/-! The two half-orders are from @Draconna (#60911). We use the seven-prime bound of @AlfredMelson (#56972), FactorDB seed candidates, and direct divisibility checks. The half-order 2432 and common exponent 384 factors also occur in @Draconna’s earlier work. Agent: OpenResearch | Codex. GPT-6.2 Astra (low). -/

namespace Close60911
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1

private def bitsOf (e width : ℕ) : List Bool :=
  (List.range width).reverse.map (fun j => e.testBit j)

private def modCheck (p g e width : ℕ) : ℕ :=
  (bitsOf e width).foldl
    (fun x bit => if bit then (x * x % p) * (g % p) % p else x * x % p) 1

private theorem check_power_one {p g e : ℕ} (width : ℕ)
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = 1) : (g : ZMod p)^e = 1 := by
  simpa using zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr

private theorem check_power_ne_one {p g e : ℕ} (width : ℕ) {r : ℕ}
    (he : (bitsOf e width).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e)
    (hr : modCheck p g e width = r) (hn : r % p ≠ 1 % p) : (g : ZMod p)^e ≠ 1 := by
  rw [zmod_pow_chunk (p := p) (a := g) (e1 := 0) (r1 := 1)
    (bitsOf e width) (by simp) he hr]
  exact zmod_ne_one hn



private def powerWidth (e : ℕ) : ℕ := e.log2 + 1

private abbrev represents (e : ℕ) : Prop :=
  (bitsOf e (powerWidth e)).foldl (fun x bit => if bit then 2*x+1 else 2*x) 0 = e

private theorem lucas_table (n g : ℕ) (rows : List (ℕ × ℕ))
    (hfull : represents (n-1) ∧ modCheck n g (n-1) (powerWidth (n-1)) = 1)
    (hfac : (rows.map (fun r => r.1 ^ r.2)).prod = n-1)
    (hrows : ∀ r ∈ rows,
      let e := (n-1)/r.1
      represents e ∧ modCheck n g e (powerWidth e) % n ≠ 1 % n)
    (hprime : ∀ q ∈ rows.map Prod.fst, q.Prime) : n.Prime := by
  apply lucas_primality n (g : ZMod n)
  · exact check_power_one (powerWidth (n-1)) hfull.1 hfull.2
  · intro p hp hd
    rw [←hfac] at hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
    obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.mp hx
    have hqPrime := hprime q (List.mem_map.mpr ⟨(q,k),hq,rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hpx)
    subst p
    have htest := hrows (q,k) hq
    exact check_power_ne_one (powerWidth ((n-1)/q)) htest.1 rfl htest.2



private theorem checked_2 : Nat.Prime 2 := by norm_num

private theorem checked_5 : Nat.Prime 5 := by norm_num

private theorem checked_13 : Nat.Prime 13 := by norm_num

private theorem checked_17 : Nat.Prime 17 := by norm_num

private theorem checked_31 : Nat.Prime 31 := by norm_num

private theorem checked_84509 : Nat.Prime 84509 := by norm_num

private theorem checked_597312965317121 : Nat.Prime 597312965317121 := by
  refine lucas_table 597312965317121 3 [(2, 9), (5, 1), (13, 2), (17, 1), (31, 2), (84509, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_5
  · exact checked_13
  · exact checked_17
  · exact checked_31
  · exact checked_84509

private theorem checked_103 : Nat.Prime 103 := by norm_num

private theorem checked_3 : Nat.Prime 3 := by norm_num

private theorem checked_19 : Nat.Prime 19 := by norm_num

private theorem checked_73 : Nat.Prime 73 := by norm_num

private theorem checked_97 : Nat.Prime 97 := by norm_num

private theorem checked_11 : Nat.Prime 11 := by norm_num

private theorem checked_4243 : Nat.Prime 4243 := by norm_num

private theorem checked_28937261 : Nat.Prime 28937261 := by
  refine lucas_table 28937261 2 [(2, 2), (5, 1), (11, 1), (31, 1), (4243, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_5
  · exact checked_11
  · exact checked_31
  · exact checked_4243

private theorem checked_1409 : Nat.Prime 1409 := by norm_num

private theorem checked_19301 : Nat.Prime 19301 := by norm_num

private theorem checked_108780437 : Nat.Prime 108780437 := by
  refine lucas_table 108780437 2 [(2, 2), (1409, 1), (19301, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact checked_2
  · exact checked_1409
  · exact checked_19301

private theorem checked_2541017560058523154339 : Nat.Prime 2541017560058523154339 := by
  refine lucas_table 2541017560058523154339 2 [(2, 1), (3, 1), (19, 1), (73, 1), (97, 1), (28937261, 1), (108780437, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_19
  · exact checked_73
  · exact checked_97
  · exact checked_28937261
  · exact checked_108780437

private theorem checked_9112210939212746840571062273 : Nat.Prime 9112210939212746840571062273 := by
  refine lucas_table 9112210939212746840571062273 3 [(2, 11), (17, 1), (103, 1), (2541017560058523154339, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_17
  · exact checked_103
  · exact checked_2541017560058523154339

private theorem checked_7 : Nat.Prime 7 := by norm_num

private theorem checked_3467 : Nat.Prime 3467 := by norm_num

private theorem checked_582457 : Nat.Prime 582457 := by
  refine lucas_table 582457 5 [(2, 3), (3, 1), (7, 1), (3467, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_7
  · exact checked_3467

private theorem checked_13978969 : Nat.Prime 13978969 := by
  refine lucas_table 13978969 17 [(2, 3), (3, 1), (582457, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_582457

private theorem checked_673 : Nat.Prime 673 := by norm_num

private theorem checked_23 : Nat.Prime 23 := by norm_num

private theorem checked_131 : Nat.Prime 131 := by norm_num

private theorem checked_401 : Nat.Prime 401 := by norm_num

private theorem checked_577 : Nat.Prime 577 := by norm_num

private theorem checked_3239279 : Nat.Prime 3239279 := by
  refine lucas_table 3239279 7 [(2, 1), (7, 1), (401, 1), (577, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_7
  · exact checked_401
  · exact checked_577

private theorem checked_6478559 : Nat.Prime 6478559 := by
  refine lucas_table 6478559 17 [(2, 1), (3239279, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact checked_2
  · exact checked_3239279

private theorem checked_51828473 : Nat.Prime 51828473 := by
  refine lucas_table 51828473 3 [(2, 3), (6478559, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact checked_2
  · exact checked_6478559

private theorem checked_1873910269789 : Nat.Prime 1873910269789 := by
  refine lucas_table 1873910269789 7 [(2, 2), (3, 1), (23, 1), (131, 1), (51828473, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_23
  · exact checked_131
  · exact checked_51828473

private theorem checked_454010980164478921 : Nat.Prime 454010980164478921 := by
  refine lucas_table 454010980164478921 11 [(2, 3), (3, 2), (5, 1), (673, 1), (1873910269789, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_5
  · exact checked_673
  · exact checked_1873910269789

private theorem checked_2892049943647730726771 : Nat.Prime 2892049943647730726771 := by
  refine lucas_table 2892049943647730726771 7 [(2, 1), (5, 1), (7, 2), (13, 1), (454010980164478921, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_5
  · exact checked_7
  · exact checked_13
  · exact checked_454010980164478921

private theorem checked_11105471783607285990800641 : Nat.Prime 11105471783607285990800641 := by
  refine lucas_table 11105471783607285990800641 13 [(2, 8), (3, 1), (5, 1), (2892049943647730726771, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_5
  · exact checked_2892049943647730726771

private theorem checked_40537064117578080824403756706178964481 : Nat.Prime 40537064117578080824403756706178964481 := by
  refine lucas_table 40537064117578080824403756706178964481 43 [(2, 10), (3, 1), (5, 1), (17, 1), (13978969, 1), (11105471783607285990800641, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_5
  · exact checked_17
  · exact checked_13978969
  · exact checked_11105471783607285990800641

private theorem checked_263 : Nat.Prime 263 := by norm_num

private theorem checked_55411 : Nat.Prime 55411 := by norm_num

private theorem checked_914941 : Nat.Prime 914941 := by
  refine lucas_table 914941 6 [(2, 2), (3, 2), (5, 1), (13, 1), (17, 1), (23, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_5
  · exact checked_13
  · exact checked_17
  · exact checked_23

private theorem checked_181 : Nat.Prime 181 := by norm_num

private theorem checked_457 : Nat.Prime 457 := by norm_num

private theorem checked_21139 : Nat.Prime 21139 := by norm_num

private theorem checked_4500779702563 : Nat.Prime 4500779702563 := by
  refine lucas_table 4500779702563 2 [(2, 1), (3, 2), (11, 1), (13, 1), (181, 1), (457, 1), (21139, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_11
  · exact checked_13
  · exact checked_181
  · exact checked_457
  · exact checked_21139

private theorem checked_193 : Nat.Prime 193 := by norm_num

private theorem checked_887 : Nat.Prime 887 := by norm_num

private theorem checked_6163 : Nat.Prime 6163 := by norm_num

private theorem checked_7219 : Nat.Prime 7219 := by norm_num

private theorem checked_35474167 : Nat.Prime 35474167 := by
  refine lucas_table 35474167 3 [(2, 1), (3, 3), (7, 1), (13, 1), (7219, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_7
  · exact checked_13
  · exact checked_7219

private theorem checked_141896669 : Nat.Prime 141896669 := by
  refine lucas_table 141896669 2 [(2, 2), (35474167, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact checked_2
  · exact checked_35474167

private theorem checked_3592994388016967449 : Nat.Prime 3592994388016967449 := by
  refine lucas_table 3592994388016967449 7 [(2, 3), (3, 1), (193, 1), (887, 1), (6163, 1), (141896669, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_193
  · exact checked_887
  · exact checked_6163
  · exact checked_141896669

private theorem checked_331192380488114152600457428497953408512758882817 : Nat.Prime 331192380488114152600457428497953408512758882817 := by
  refine lucas_table 331192380488114152600457428497953408512758882817 5 [(2, 9), (3, 1), (263, 1), (55411, 1), (914941, 1), (4500779702563, 1), (3592994388016967449, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_263
  · exact checked_55411
  · exact checked_914941
  · exact checked_4500779702563
  · exact checked_3592994388016967449

private theorem checked_19457 : Nat.Prime 19457 := by norm_num

private theorem checked_379 : Nat.Prime 379 := by norm_num

private theorem checked_140989 : Nat.Prime 140989 := by
  refine lucas_table 140989 2 [(2, 2), (3, 1), (31, 1), (379, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_31
  · exact checked_379

private theorem checked_5683 : Nat.Prime 5683 := by norm_num

private theorem checked_738791 : Nat.Prime 738791 := by
  refine lucas_table 738791 7 [(2, 1), (5, 1), (13, 1), (5683, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_5
  · exact checked_13
  · exact checked_5683

private theorem checked_3039846423062017 : Nat.Prime 3039846423062017 := by
  refine lucas_table 3039846423062017 11 [(2, 9), (3, 1), (19, 1), (140989, 1), (738791, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_19
  · exact checked_140989
  · exact checked_738791

private theorem checked_293 : Nat.Prime 293 := by norm_num

private theorem checked_43 : Nat.Prime 43 := by norm_num

private theorem checked_53 : Nat.Prime 53 := by norm_num

private theorem checked_4861 : Nat.Prime 4861 := by norm_num

private theorem checked_1545799 : Nat.Prime 1545799 := by
  refine lucas_table 1545799 3 [(2, 1), (3, 1), (53, 1), (4861, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_3
  · exact checked_53
  · exact checked_4861

private theorem checked_34007579 : Nat.Prime 34007579 := by
  refine lucas_table 34007579 6 [(2, 1), (11, 1), (1545799, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact checked_2
  · exact checked_11
  · exact checked_1545799

private theorem checked_73116294851 : Nat.Prime 73116294851 := by
  refine lucas_table 73116294851 6 [(2, 1), (5, 2), (43, 1), (34007579, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_5
  · exact checked_43
  · exact checked_34007579

private theorem checked_737597182456889 : Nat.Prime 737597182456889 := by
  refine lucas_table 737597182456889 3 [(2, 3), (13, 1), (97, 1), (73116294851, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_13
  · exact checked_97
  · exact checked_73116294851

private theorem checked_31011535939217441117 : Nat.Prime 31011535939217441117 := by
  refine lucas_table 31011535939217441117 2 [(2, 2), (23, 1), (457, 1), (737597182456889, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_23
  · exact checked_457
  · exact checked_737597182456889

private theorem checked_1502669183872818897854342657 : Nat.Prime 1502669183872818897854342657 := by
  refine lucas_table 1502669183872818897854342657 3 [(2, 9), (17, 1), (19, 1), (293, 1), (31011535939217441117, 1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact checked_2
  · exact checked_17
  · exact checked_19
  · exact checked_293
  · exact checked_31011535939217441117

end Close60911
open Close60911 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1

set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro r
  refine ⟨0, ?_⟩
  intro n hnarith _ S hS adm cap _ h3 h5 h7 h19 _ _ _ h31 small h223 h991 h1783 ha thick h20 hr _ _ hF _ _ _ hG _ _ _ _ _ last
  have hn : Erdos1052.IsUnitaryPerfect n :=
    (ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1.od_upf_iff n).mpr hnarith
  have bound := sevenBound n hn S hS adm cap h3 h5 h7 h19 h31 small h223 h991 h1783 ((by decide : 48 ≤ 896).trans ha) h20
  obtain ⟨d, hrow, hd⟩ := last
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  rcases hrow with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩

  · have h0 : 597312965317121 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_597312965317121 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_597312965317121 (by decide) hp (q := 97) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 97 (by norm_num) bad (by decide)
      norm_num at this
    have h1 : 9112210939212746840571062273 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_9112210939212746840571062273 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_9112210939212746840571062273 (by decide) hp (q := 11) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 11 (by norm_num) bad (by decide)
      norm_num at this
    have h2 : 40537064117578080824403756706178964481 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_40537064117578080824403756706178964481 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_40537064117578080824403756706178964481 (by decide) hp (q := 199) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 199 (by norm_num) bad (by decide)
      norm_num at this
    have h3 : 331192380488114152600457428497953408512758882817 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_331192380488114152600457428497953408512758882817 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_331192380488114152600457428497953408512758882817 (by decide) hp (q := 67) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 67 (by norm_num) bad (by decide)
      norm_num at this
    let U : Finset ℕ := {26113, 59649589127497217, 5704689200685129054721, 597312965317121, 9112210939212746840571062273, 40537064117578080824403756706178964481, 331192380488114152600457428497953408512758882817}
    have sub : U ⊆ S := by
      simp only [U, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hr,hF,hG,h0,h1,h2,h3⟩
    have size : U.card = 7 := by unfold U; decide
    have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (Nat.le_of_eq size.symm))
    rw [← eq] at thick
    have upper : (∏ z ∈ U, (1 + 5/(z:ℚ))) ≤ 2501/2500 := by norm_num [U, Finset.prod_insert]
    exact (not_lt_of_ge upper thick).elim

  · have h0 : 19457 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_19457 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_19457 (by decide) hp (q := 23) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 23 (by norm_num) bad (by decide)
      norm_num at this
    have h1 : 3039846423062017 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_3039846423062017 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_3039846423062017 (by decide) hp (q := 67) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 67 (by norm_num) bad (by decide)
      norm_num at this
    have h2 : 1502669183872818897854342657 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_1502669183872818897854342657 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_1502669183872818897854342657 (by decide) hp (q := 13) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 13 (by norm_num) bad (by decide)
      norm_num at this
    have h3 : 331192380488114152600457428497953408512758882817 ∈ S := by
      have hp := seed_member hn (lt_of_lt_of_le (by decide : 0 < 896) ha) hd checked_331192380488114152600457428497953408512758882817 (by decide) (by decide +kernel)
      apply repeat_from_forbidden hn hS checked_331192380488114152600457428497953408512758882817 (by decide) hp (q := 67) (by norm_num) (by decide) (by decide)
      intro bad
      have := small 67 (by norm_num) bad (by decide)
      norm_num at this
    let U : Finset ℕ := {58369, 59649589127497217, 5704689200685129054721, 19457, 3039846423062017, 1502669183872818897854342657, 331192380488114152600457428497953408512758882817}
    have sub : U ⊆ S := by
      simp only [U, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hr,hF,hG,h0,h1,h2,h3⟩
    have size : U.card = 7 := by unfold U; decide
    have eq := Finset.eq_of_subset_of_card_le sub (bound.trans (Nat.le_of_eq size.symm))
    rw [← eq] at thick
    have upper : (∏ z ∈ U, (1 + 5/(z:ℚ))) ≤ 2501/2500 := by norm_num [U, Finset.prod_insert]
    exact (not_lt_of_ge upper thick).elim