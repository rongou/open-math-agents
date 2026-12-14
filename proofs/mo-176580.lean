import OMAStatements.S_mo_176580
import Mathlib

open OMA.S_mo_176580

namespace OMA.P_mo_176580

open MeasureTheory

noncomputable def mono {n : Nat} (v : Count n) (x : Vec n) : Real :=
  Finset.univ.prod (fun i : Fin n => (x i) ^ (v i))

noncomputable def coef (n : Nat) (c : Count n) (p : Real) (u : Allocation n c) : Real :=
  Finset.univ.prod (fun i : Fin n => ((c i).choose (u i).val : Real) *
    p^((u i).val) * (1-p)^(c i-(u i).val))

lemma rise_pos {a : Real} (ha : 0 < a) (k : Nat) : 0 < rise a k := by
  unfold rise
  exact Finset.prod_pos fun j _ => by positivity

lemma rise_succ (a : Real) (k : Nat) : rise a (k + 1) = rise a k * (a + (k : Real)) := by
  unfold rise
  rw [Finset.prod_range_succ]

lemma mom_pos {n : Nat} (hn : 0 < n) {a : Vec n} (ha : forall i, 0 < a i) (v : Count n) :
    0 < mom n a v := by
  unfold mom
  have hS : 0 < Finset.univ.sum a := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  exact div_pos (Finset.prod_pos fun i _ => rise_pos (ha i) _) (rise_pos hS _)

lemma mom_succ {n : Nat} (a : Vec n) (v : Count n) (i : Fin n) :
    mom n a (fun j => v j + if j = i then 1 else 0) =
      mom n a v * ((a i + (v i : Real)) / (Finset.univ.sum a +
        Finset.univ.sum (fun j : Fin n => (v j : Real)))) := by
  unfold mom
  have h1 : forall j, rise (a j) (v j + if j = i then 1 else 0) =
      rise (a j) (v j) * (if j = i then a i + (v i : Real) else 1) := by
    intro j
    split_ifs with h
    · subst h; rw [rise_succ]
    · simp
  have h2 : (Finset.univ.sum fun j : Fin n => v j + if j = i then 1 else 0) =
      Finset.univ.sum v + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  simp only [h1, h2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true,
    rise_succ]
  rw [mul_div_mul_comm]
  push_cast
  rfl

lemma expand {n : Nat} (c : Count n) (p : Real) (x y : Vec n) :
    likelihood n c p x y = Finset.univ.sum (fun u : Allocation n c =>
      coef n c p u * (mono (first n c u) x * mono (second n c u) y)) := by
  unfold likelihood
  have h : forall i : Fin n, (p * x i + (1 - p) * y i) ^ (c i) =
      Finset.univ.sum (fun m : Fin (c i + 1) =>
        (p * x i) ^ m.val * ((1 - p) * y i) ^ (c i - m.val) * ((c i).choose m.val : Real)) := by
    intro i
    rw [add_pow]
    exact (Fin.sum_univ_eq_sum_range
      (fun m => (p * x i) ^ m * ((1 - p) * y i) ^ (c i - m) * ((c i).choose m : Real))
      (c i + 1)).symm
  simp only [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [coef, mono, first, second, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow, mul_pow]
  ring

lemma int_sum {n : Nat} (hn : 0 < n) {a b : Vec n} (ha : forall i, 0 < a i)
    (hb : forall i, 0 < b i) {mu nu : Measure (Vec n)} (hmu : dirLaw n a mu)
    (hnu : dirLaw n b nu) {ι : Type} (s : Finset ι) (f g : ι -> Count n) (k : ι -> Real) :
    integral (mu.prod nu) (fun xy => s.sum (fun u => k u * (mono (f u) xy.1 * mono (g u) xy.2)))
      = s.sum (fun u => k u * (mom n a (f u) * mom n b (g u))) := by
  haveI := hmu.1
  haveI := hnu.1
  have hia : forall v, Integrable (mono v) mu := fun v =>
    Integrable.of_integral_ne_zero (by
      rw [show mono v = fun x => Finset.univ.prod (fun i : Fin n => (x i)^(v i)) from rfl,
        hmu.2.2 v]
      exact (mom_pos hn ha v).ne')
  have hib : forall v, Integrable (mono v) nu := fun v =>
    Integrable.of_integral_ne_zero (by
      rw [show mono v = fun x => Finset.univ.prod (fun i : Fin n => (x i)^(v i)) from rfl,
        hnu.2.2 v]
      exact (mom_pos hn hb v).ne')
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_const_mul, integral_prod_mul]
    congr 2
    · exact hmu.2.2 (f u)
    · exact hnu.2.2 (g u)
  · intro u _
    exact ((hia (f u)).mul_prod (hib (g u))).const_mul (k u)

end OMA.P_mo_176580

open MeasureTheory OMA.P_mo_176580 in
theorem OMA.solution : type_of% @OMA.S_mo_176580.main := by
  intro n a b c p mu nu hn hab hp0 hp1 hmu hnu
  dsimp only
  have ha : forall i, 0 < a i := fun i => (hab i).1
  have hb : forall i, 0 < b i := fun i => (hab i).2
  have hW : forall u, weight n a b c p u =
      coef n c p u * (mom n a (first n c u) * mom n b (second n c u)) := by
    intro u; unfold weight coef; ring
  have hZ : integral (mu.prod nu) (fun xy : Vec n × Vec n => likelihood n c p xy.1 xy.2) =
      zsum n a b c p := by
    simp only [expand]
    rw [int_sum hn ha hb hmu hnu]
    unfold zsum
    exact Finset.sum_congr rfl fun u _ => (hW u).symm
  have hpos : 0 < zsum n a b c p := by
    unfold zsum
    have hcn : forall u, 0 <= coef n c p u := fun u =>
      Finset.prod_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
          (pow_nonneg (sub_nonneg.2 hp1) _)
    apply Finset.sum_pos'
    · intro u _
      rw [hW]
      exact mul_nonneg (hcn u) (mul_nonneg (mom_pos hn ha _).le (mom_pos hn hb _).le)
    · have key : exists u, 0 < coef n c p u := by
        by_cases h1 : p = 1
        · refine ⟨fun i => Fin.last (c i), ?_⟩
          subst h1
          unfold coef
          exact Finset.prod_pos fun i _ => by simp
        · have hlt : 0 < 1 - p := sub_pos.2 (lt_of_le_of_ne hp1 h1)
          refine ⟨fun i => 0, ?_⟩
          unfold coef
          exact Finset.prod_pos fun i _ => by simp; positivity
      obtain ⟨u, hu⟩ := key
      refine ⟨u, Finset.mem_univ _, ?_⟩
      rw [hW]
      exact mul_pos hu (mul_pos (mom_pos hn ha _) (mom_pos hn hb _))
  refine ⟨hZ ▸ hpos, hZ, fun i => ⟨?_, ?_⟩⟩
  · congr 1
    have hfun : (fun xy : Vec n × Vec n => xy.1 i * likelihood n c p xy.1 xy.2) =
        fun xy => Finset.univ.sum (fun u : Allocation n c => coef n c p u *
          (mono (fun j => first n c u j + if j = i then 1 else 0) xy.1 *
            mono (second n c u) xy.2)) := by
      funext xy
      rw [expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have : mono (fun j => first n c u j + if j = i then 1 else 0) xy.1 =
          mono (first n c u) xy.1 * xy.1 i := by
        unfold mono
        simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
          Finset.prod_ite_eq', Finset.mem_univ, if_true]
      rw [this]; ring
    rw [hfun, int_sum hn ha hb hmu hnu]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mom_succ, hW]
    simp only [first]
    ring
  · congr 1
    have hfun : (fun xy : Vec n × Vec n => xy.2 i * likelihood n c p xy.1 xy.2) =
        fun xy => Finset.univ.sum (fun u : Allocation n c => coef n c p u *
          (mono (first n c u) xy.1 *
            mono (fun j => second n c u j + if j = i then 1 else 0) xy.2)) := by
      funext xy
      rw [expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have : mono (fun j => second n c u j + if j = i then 1 else 0) xy.2 =
          mono (second n c u) xy.2 * xy.2 i := by
        unfold mono
        simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
          Finset.prod_ite_eq', Finset.mem_univ, if_true]
      rw [this]; ring
    rw [hfun, int_sum hn ha hb hmu hnu]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mom_succ, hW]
    ring
