import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OddComponentEstimate

open Finset

def generic (p : ℕ) : ℚ := (p + 1 : ℚ) / (p - 1 : ℚ)

def weight (p : ℕ) : ℚ :=
  if p = 3 then 1 else
  if p = 7 then 1245743/1000000 else
  if p = 13 then 43601/40000 else
  if p = 19 then 27451/25000 else
  if p = 31 then 1053499/1000000 else
  if p = 37 then 521569/500000 else
  if p = 43 then 1026667/1000000 else
  if p = 61 then 1020577/1000000 else
  if p = 67 then 203419/200000 else
  if p = 73 then 1015687/1000000 else
  if p = 97 then 1016863/1000000 else
  if p = 103 then 506083/500000 else
  if p = 109 then 505051/500000 else
  if p = 127 then 100901/100000 else
  if p = 151 then 125947/125000 else
  if p = 163 then 1007681/1000000 else
  if p = 181 then 251729/250000 else
  if p = 193 then 503243/500000 else
  if p = 223 then 251403/250000 else
  if p = 241 then 200949/200000 else
  generic p

lemma large_weight {p : ℕ} (h : 257 ≤ p) : weight p = generic p := by
  simp only [weight, if_neg (show p ≠ 3 by omega),
    if_neg (show p ≠ 7 by omega),
    if_neg (show p ≠ 13 by omega),
    if_neg (show p ≠ 19 by omega),
    if_neg (show p ≠ 31 by omega),
    if_neg (show p ≠ 37 by omega),
    if_neg (show p ≠ 43 by omega),
    if_neg (show p ≠ 61 by omega),
    if_neg (show p ≠ 67 by omega),
    if_neg (show p ≠ 73 by omega),
    if_neg (show p ≠ 97 by omega),
    if_neg (show p ≠ 103 by omega),
    if_neg (show p ≠ 109 by omega),
    if_neg (show p ≠ 127 by omega),
    if_neg (show p ≠ 151 by omega),
    if_neg (show p ≠ 163 by omega),
    if_neg (show p ≠ 181 by omega),
    if_neg (show p ≠ 193 by omega),
    if_neg (show p ≠ 223 by omega),
    if_neg (show p ≠ 241 by omega)]

def candidates (n : ℕ) : Bool :=
  n % 3 == 1 && [5,7,11,13,17,19,23,29,31].all (fun d => n == d || n % d != 0)

lemma pass {n : ℕ} (hn : n.Prime) (h : n % 3 = 1) : candidates n = true := by
  simp only [candidates, h, beq_self_eq_true, Bool.true_and, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  intro d hd
  by_cases he : n = d
  · exact Or.inl he
  right
  intro hm
  have dd := Nat.dvd_of_mod_eq_zero hm
  have hd1 := (Nat.dvd_prime hn).mp dd
  rcases hd1 with hd1 | hd1
  · subst d
    simp at hd
  · exact he hd1.symm

lemma uniform_weight {p : ℕ} (hp : p.Prime) (hr : p % 3 = 1) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ generic p := by
  by_cases hs : p < 257
  · have cert : ∀ t : Fin 257, t.val % 3 = 1 → t.val.Prime →
        1 + 1 / (t.val : ℚ) ≤ weight t.val ∧ weight t.val ≤ generic t.val := by decide +kernel
    exact cert ⟨p, hs⟩ hr hp
  · have he : weight p = generic p := by
      exact large_weight (by omega)
    refine ⟨?_, he.le⟩
    rw [he]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hp.two_le

def special : List ℕ := [7,13,19,31,37,43,61,67,73,97,103,109,127,151,163,181,193,223,241]

def crossing (c : ℕ) : ℕ :=
  if c = 7 then 24 else
  if c = 13 then 166 else
  if c = 19 then 48 else
  if c = 31 then 99 else
  if c = 37 then 129 else
  if c = 43 then 601 else
  if c = 61 then 487 else
  if c = 67 then 937 else
  if c = 73 then 1021 else
  if c = 97 then 310 else
  if c = 103 then 823 else
  if c = 109 then 2177 else
  if c = 127 then 1776 else
  if c = 151 then 2113 else
  if c = 163 then 1303 else
  if c = 181 then 1447 else
  if c = 193 then 1542 else
  if c = 223 then 1783 else
  if c = 241 then 3373 else
  2

def edgeOK (c m : ℕ) : Bool :=
  let p := c*m-1
  decide (p < crossing c → p % 3 = 1 → p.Prime → (1+1/(c:ℚ))*weight p ≤ weight c)

private lemma checked_edges : special.all (fun c => (List.range 21).all (edgeOK c)) = true := by
  decide +kernel

private lemma checked_tail : special.all (fun c => decide (2 ≤ crossing c ∧ crossing c ≤ 20*c ∧
    (1+1/(c:ℚ))*generic (crossing c) ≤ weight c)) = true := by decide +kernel

lemma clean_step {c p : ℕ} (hc : c.Prime) (hcr : c % 3 = 1) (hp : p.Prime)
    (hpr : p % 3 = 1) (hd : c ∣ p+1) (hne : weight c ≠ generic c) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have small : c < 257 := by
    by_contra! h
    exact hne (large_weight h)
  have cert : ∀ t : Fin 257, t.val % 3 = 1 → weight t.val ≠ generic t.val → t.val ∈ special := by decide +kernel
  have hit := cert ⟨c,small⟩ hcr hne
  have hcut := of_decide_eq_true (List.all_eq_true.mp checked_tail c hit)
  by_cases h : p < crossing c
  · obtain ⟨m,hm⟩ := hd
    have pos := hc.one_lt
    have hm20 : m < 21 := by
      by_contra! hge
      have high := Nat.mul_le_mul_left c hge
      have low := hcut.2.1
      nlinarith
    have edge := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked_edges c hit) m
      (List.mem_range.mpr hm20))
    change c*m-1 < crossing c → (c*m-1)%3 = 1 → (c*m-1).Prime → _ at edge
    rw [show c*m-1 = p by omega] at edge
    exact edge h hpr hp
  · refine le_trans (mul_le_mul_of_nonneg_left ((uniform_weight hp hpr).2.trans ?_) (by positivity)) hcut.2.2
    have one : (2:ℚ) ≤ crossing c := by exact_mod_cast hcut.1
    have order : (crossing c : ℚ) ≤ p := by exact_mod_cast (show crossing c ≤ p by omega)
    unfold generic
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

end OddComponentEstimate


namespace OddComponentEstimate
open Finset

lemma partial_euler {S A : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (inside : ∀ v ∈ A, ∀ p, p.Prime → p ∣ v → p ∈ S) :
    ∑ v ∈ A, (1 / (v : ℝ)) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  let mu : ℕ →* ℝ := (invMonoidHom : ℝ →* ℝ).comp (Nat.castRingHom ℝ).toMonoidHom
  have small {p : ℕ} (hp : p.Prime) : ‖mu p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := mu) small S).2
  let emb : {v // v ∈ A} ↪ Nat.factoredNumbers S :=
    ⟨fun v => ⟨v.val, Nat.mem_factoredNumbers'.mpr (inside v.val v.property)⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers S => x.val) h)⟩
  have h := (H.summable.sum_le_tsum (A.attach.map emb) (fun i _ => show 0 ≤ (i.val : ℝ)⁻¹ by positivity)).trans_eq H.tsum_eq
  rw [Finset.sum_map] at h
  have hs : S.filter Nat.Prime = S := Finset.filter_true_of_mem pr
  rw [hs] at h
  change (∑ v ∈ A.attach, (v.val : ℝ)⁻¹) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ at h
  rw [Finset.sum_attach A (fun v : ℕ => (v:ℝ)⁻¹)] at h
  simpa only [one_div] using h

lemma chord {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 17 / 40) :
    Real.exp x ≤ 1 + 5 / 4 * x := by
  have t := Real.exp_bound' hx (show x ≤ 1 by linarith) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at t
  have x2 := mul_le_mul_of_nonneg_left hb hx
  have x3 := mul_le_mul_of_nonneg_left hb (sq_nonneg x)
  have x4 := mul_le_mul_of_nonneg_left hb (pow_nonneg hx 3)
  have x5 := mul_le_mul_of_nonneg_left hb (pow_nonneg hx 4)
  nlinarith

lemma composite_reciprocals {S V : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime) (cap : (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ 17/40)
    (composite : ∀ v ∈ V, v ≠ 1 ∧ ¬ v.Prime ∧ ∀ p, p.Prime → p ∣ v → p ∈ S) :
    ∑ v ∈ V, 1 / (v : ℝ) ≤ ∑ p ∈ S, (5 / 4 / ((p : ℝ)-1) - 1/(p : ℝ)) := by
  classical
  have hdis : Disjoint S V := Finset.disjoint_left.mpr (fun {p} hS hV => (composite p hV).2.1 (pr p hS))
  have h1 : 1 ∉ S ∪ V := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.not_prime_one (pr _ h)
    · exact (composite _ h).1 rfl
  have all := partial_euler (S := S) (A := insert 1 (S ∪ V)) pr (by
    intro v hv p hp hd
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact (hp.not_dvd_one hd).elim
    rcases Finset.mem_union.mp h with h | h
    · rwa [((Nat.prime_dvd_prime_iff_eq hp (pr _ h)).mp hd)]
    · exact (composite _ h).2.2 p hp hd)
  rw [Finset.sum_insert h1, Finset.sum_union hdis] at all
  simp only [Nat.cast_one, div_one] at all
  have hf {p : ℕ} (hp : p ∈ S) : (1 - 1/(p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ)-1) := by
    have h : (1 : ℝ) < p := by exact_mod_cast (pr _ hp).one_lt
    have h0 : (p:ℝ) ≠ 0 := by linarith
    have h1p : (p:ℝ)-1 ≠ 0 := by linarith
    rw [show (1 - 1/(p:ℝ)) = ((p:ℝ)-1)/p by field_simp]
    rw [inv_div]
    field_simp <;> ring
  rw [Finset.prod_congr rfl fun p hp => hf hp] at all
  have e : ∏ p ∈ S, (1 + 1 / ((p : ℝ)-1)) ≤ Real.exp (∑ p ∈ S, 1 / ((p : ℝ)-1)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hh : (1 : ℝ) < p := by exact_mod_cast (pr p hp).one_lt
      positivity
    · intro p hp
      linarith [Real.add_one_le_exp (1 / ((p : ℝ)-1))]
  have ch := chord (x := ∑ p ∈ S, 1 / ((p : ℝ)-1)) (by
    apply Finset.sum_nonneg
    intro p hp
    have hh : (1 : ℝ) < p := by exact_mod_cast (pr p hp).one_lt
    positivity) cap
  rw [Finset.sum_sub_distrib]
  simp_rw [show ∀ p : ℕ, 5 / 4 / ((p : ℝ) - 1) = (5/4) * (1 / ((p : ℝ) - 1)) by intro p; ring]
  rw [← Finset.mul_sum]
  linarith

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def termCost (u j : ℕ) : ℚ :=
  let q := 2 ^ (j+1) * u - 1
  if candidates q then max 0 (weight q - 1) else 0

def primeMass (u : ℕ) : ℚ :=
  (∑ j ∈ Finset.range 7, termCost u j) + 2 / (128 * (u : ℚ) - 2)

lemma cost_nonnegative (u j : ℕ) : 0 ≤ termCost u j := by
  simp only [termCost]
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma mass_nonnegative {u : ℕ} (hu : 1 ≤ u) : 0 ≤ primeMass u := by
  have h : (1 : ℚ) ≤ u := by exact_mod_cast hu
  exact add_nonneg (Finset.sum_nonneg fun j _ => cost_nonnegative u j) (div_nonneg (by norm_num) (by linarith))

lemma weight_upper {p : ℕ} (hp : 5 ≤ p) : weight p ≤ generic p := by
  by_cases h : p < 257
  · have t : ∀ i : Fin 257, 5 ≤ i.val → weight i.val ≤ generic i.val := by decide +kernel
    exact t ⟨p,h⟩ hp
  · exact (large_weight (by omega)).le

lemma fiber_mass {u : ℕ} (hu : 5 ≤ u) (Q : Finset ℕ)
    (prime : ∀ p ∈ Q, p.Prime ∧ p % 3 = 1)
    (shape : ∀ p ∈ Q, ∃ j, p+1 = 2^(j+1)*u) :
    (∏ p ∈ Q, (weight p : ℝ)) ≤ Real.exp (primeMass u : ℚ) := by
  classical
  choose! J hJ using shape
  let A := Q.filter (fun p => J p < 7)
  let B := Q.filter (fun p => ¬ J p < 7)
  have hQ {p : ℕ} (hp : p ∈ Q) : 1 ≤ weight p := by
    have low := (uniform_weight (prime p hp).1 (prime p hp).2).1
    linarith [show (0 : ℚ) ≤ 1 / p by positivity]
  have htail : ∏ p ∈ B, weight p ≤ (128*(u : ℚ))/(128*(u : ℚ)-2) := by
    refine (Finset.prod_le_prod (fun p hp => (hQ (Finset.mem_filter.mp hp).1).trans' (by norm_num))
      (fun p hp => (uniform_weight (prime p (Finset.mem_filter.mp hp).1).1
        (prime p (Finset.mem_filter.mp hp).1).2).2)).trans ?_
    have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.fiber_bound
      (u := 128*u) (by omega) B (by
        intro p hp
        have h := Finset.mem_filter.mp hp
        have j : J p = (J p - 7) + 7 := by omega
        refine ⟨J p - 7 + 1, by omega, ?_⟩
        calc p + 1 = 2 ^ (J p + 1) * u := hJ p h.1
             _ = 2 ^ (J p - 7 + 1) * (128*u) := by
               rw [show J p + 1 = (J p - 7 + 1) + 7 by omega, pow_add]
               ring)
    simpa only [generic, Nat.cast_mul, Nat.cast_ofNat] using bound
  have head : ∑ p ∈ A, (weight p - 1) ≤ ∑ j ∈ Finset.range 7, termCost u j := by
    calc
      _ ≤ ∑ p ∈ A, termCost u (J p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hm := (Finset.mem_filter.mp hp).1
        have eq : 2 ^ (J p + 1) * u - 1 = p := by have := hJ p hm; omega
        simp only [termCost, eq, pass (prime p hm).1 (prime p hm).2, if_true]
        exact le_max_right _ _
      _ = ∑ j ∈ A.image J, termCost u j := by
        apply (Finset.sum_image ?_).symm
        intro p hp q hq eq
        have hp' := hJ p (Finset.mem_filter.mp hp).1
        have hq' := hJ q (Finset.mem_filter.mp hq).1
        rw [eq] at hp'
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) (fun i _ _ => cost_nonnegative _ _)
  have headR : (∏ p ∈ A, (weight p : ℝ)) ≤ Real.exp ((∑ j ∈ Finset.range 7, termCost u j : ℚ) : ℝ) := by
    apply le_trans _ (Real.exp_le_exp.mpr (show (∑ p ∈ A, ((weight p : ℝ) - 1)) ≤ _ by exact_mod_cast head))
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun p hp => by exact_mod_cast ((hQ (Finset.mem_filter.mp hp).1).trans' zero_le_one))
      (fun p _ => by linarith [Real.add_one_le_exp ((weight p : ℝ) - 1)])
  have ur : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have tailR : (∏ p ∈ B, (weight p : ℝ)) ≤ Real.exp (2 / (128*(u:ℝ)-2)) := by
    have h : (∏ p ∈ B, (weight p : ℝ)) ≤ (128*(u:ℝ))/(128*(u:ℝ)-2) := by exact_mod_cast htail
    refine h.trans ?_
    rw [show (128*(u:ℝ))/(128*(u:ℝ)-2) = 2/(128*(u:ℝ)-2) + 1 by field_simp [show 128*(u:ℝ)-2 ≠ 0 by linarith]; ring]
    exact Real.add_one_le_exp _
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun p => J p < 7), primeMass]
  push_cast
  rw [Real.exp_add]
  push_cast at headR
  exact mul_le_mul headR tailR (Finset.prod_nonneg fun p hp => by
    exact_mod_cast ((hQ (Finset.mem_filter.mp hp).1).trans' zero_le_one)) (Real.exp_pos _).le

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def envelope (r j : ℕ) : ℚ :=
  if (2^(j+1)*r+2) % 3 = 1 then (25/24) * 2 / (2:ℚ)^(j+1) else 0

lemma term_envelope {u : ℕ} (hu : 25 ≤ u) (j : ℕ) :
    termCost u j * (u : ℚ) ≤ envelope (u % 3) j := by
  let t := 2^(j+1)
  have ht : 2 ≤ t := by
    dsimp [t]
    exact (show 2^1 ≤ 2^(j+1) from Nat.pow_le_pow_right (by decide) (by omega))
  let q := t*u-1
  have hqu : q+1 = t*u := Nat.sub_add_cancel (by nlinarith)
  have hq : 5 ≤ q := by nlinarith
  have hr : q % 3 = (t*(u%3)+2)%3 := by
    have h : (q+3)%3 = (t*u+2)%3 := by rw [show q+3=t*u+2 by omega]
    simpa only [Nat.add_mod_right, Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h
  have can : candidates q = true → q % 3 = 1 := by
    intro hh
    simp only [candidates, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1
  change (if candidates q then max 0 (weight q-1) else 0) * _ ≤ _
  unfold envelope
  by_cases yes : candidates q = true
  · simp only [yes, if_true]
    have br := (hr.symm.trans (can yes))
    change (2 ^ (j+1) * (u % 3) + 2) % 3 = 1 at br
    rw [if_pos br]
    have qr : (q : ℚ)+1 = (t:ℚ)*u := by exact_mod_cast hqu
    have hqr : (5:ℚ) ≤ q := by exact_mod_cast hq
    have tr : (2:ℚ) ≤ t := by exact_mod_cast ht
    have ur : (25:ℚ) ≤ u := by exact_mod_cast hu
    have htcast : (2:ℚ)^(j+1) = t := by norm_cast
    rw [htcast]
    have hw : max 0 (weight q-1) ≤ 2/((q:ℚ)-1) := by
      apply max_le (div_nonneg (by norm_num) (by linarith))
      have h := weight_upper hq
      unfold generic at h
      apply le_trans (sub_le_sub_right h 1)
      rw [div_sub_one (by linarith : (q:ℚ)-1 ≠ 0)]
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right tr (show 0 ≤ (u:ℚ)-25 by linarith),
      mul_nonneg (show 0 ≤ (t:ℚ)-2 by linarith) (show 0 ≤ (u:ℚ) by positivity)]
  · simp only [if_neg yes, zero_mul]
    split <;> positivity

lemma mass_scaled {u : ℕ} (hu : 25 ≤ u) : primeMass u ≤ (29/20) / (u : ℚ) := by
  have ur : (25 : ℚ) ≤ u := by exact_mod_cast hu
  apply (le_div_iff₀ (by positivity)).mpr
  unfold primeMass
  rw [add_mul, Finset.sum_mul]
  have digits := Finset.sum_le_sum (s := range 7) (fun i _ => term_envelope hu i)
  have cert : ∀ i : Fin 3, (∑ j ∈ range 7, envelope i.val j) ≤ 3321/2400 := by decide +kernel
  have hd := cert ⟨u%3, Nat.mod_lt _ (by decide)⟩
  have ht : 2 / (128*(u:ℚ)-2) * u ≤ 1/60 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  linarith

def charge (p : ℕ) : ℚ :=
  1 / (p:ℚ)^2 + primeMass p + 29/20 * (5/4 / ((p:ℚ)-1) - 1/(p:ℚ))

lemma charge_big {p : ℕ} (hp : 25 ≤ p) : charge p ≤ 2/(p:ℚ) := by
  have pr : (25:ℚ) ≤ p := by exact_mod_cast hp
  unfold charge
  have h0 : 0 < (p:ℚ) := by linarith
  have h1 : (0:ℚ) < p-1 := by linarith
  calc
    _ ≤ 1/(p:ℚ)^2 + (29/20)/p + 29/20*(5/4/((p:ℚ)-1)-1/p) := by linarith [mass_scaled hp]
    _ ≤ _ := by
      field_simp [h0,h1]
      nlinarith [mul_nonneg (show 0 ≤ (p:ℚ)-25 by linarith) (show 0 ≤ (p:ℚ) by positivity)]

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def inverseGap (p : ℕ) : ℚ := 1 / ((p:ℚ) - 1)

def surplus (f : ℕ → ℚ) (lo cut : ℕ) (t : ℚ) : ℚ :=
  ∑ p ∈ (Ico (lo+3) cut).filter Nat.Prime, max 0 (f p - t)

lemma budget_sum (f : ℕ → ℚ) {T : Finset ℕ} {lo cut hi : ℕ} {t : ℚ}
    (pr : ∀ p ∈ T, p.Prime ∧ lo+3 ≤ p) (ct : T.card ≤ hi)
    (nonneg : 0 ≤ t) (tail : ∀ p, cut ≤ p → f p ≤ t) :
    ∑ p ∈ T, f p ≤ (hi:ℚ)*t + surplus f lo cut t := by
  let W := (Ico (lo+3) cut).filter Nat.Prime
  let h (p : ℕ) := max 0 (f p-t)
  have restricted : ∑ p ∈ T, h p = ∑ p ∈ T.filter (· < cut), h p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have large : cut ≤ p := by
      by_contra! hlt
      exact hn (Finset.mem_filter.mpr ⟨hp,hlt⟩)
    exact max_eq_left (sub_nonpos.mpr (tail p large))
  have within : T.filter (· < cut) ⊆ W := by
    intro p hp
    obtain ⟨mem,lt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(pr p mem).2,lt⟩,(pr p mem).1⟩
  calc
    _ ≤ ∑ p ∈ T, (t+h p) := sum_le_sum fun p _ => by
      have z := le_max_right (0:ℚ) (f p-t)
      dsimp [h]
      linarith
    _ = (T.card:ℚ)*t + ∑ p ∈ T.filter (· < cut), h p := by simp [sum_add_distrib, restricted, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ct) nonneg)
      (sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => le_max_left _ _))

lemma pair_budget {S : Finset ℕ} {lo hi cut r : ℕ} {a b : ℚ}
    (member : r ∈ S) (far : 257 ≤ r) (pr : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p)
    (low : lo ≤ S.card) (high : S.card ≤ hi)
    (band : 25 ≤ cut ∧ 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ (cut:ℚ)*a ∧ 1 ≤ ((cut:ℚ)-1)*b)
    (limits : ((hi-1 : ℕ):ℚ)*a + surplus charge lo cut a + 2/257 ≤ 409/1000 ∧
      ((hi-1 : ℕ):ℚ)*b + surplus inverseGap lo cut b + 1/256 ≤ 17/40) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  obtain ⟨hcut,ha,hb,ta,tb⟩ := band
  have good : ∀ p ∈ S.erase r, p.Prime ∧ lo+3 ≤ p := fun p hp => by
    obtain ⟨h,l⟩ := pr p (mem_of_mem_erase hp)
    exact ⟨h,by omega⟩
  have cnt : (S.erase r).card ≤ hi-1 := by rw [card_erase_of_mem member]; omega
  have ga := budget_sum (cut := cut) charge good cnt ha (fun p hp => by
    have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    refine (charge_big (hcut.trans hp)).trans ((div_le_iff₀ pos).mpr ?_)
    have v : (cut:ℚ) ≤ p := by exact_mod_cast hp
    nlinarith [mul_le_mul_of_nonneg_right v ha])
  have gb := budget_sum (cut := cut) inverseGap good cnt hb (fun p hp => by
    have vp : (cut:ℚ) ≤ p := by exact_mod_cast hp
    have vc : (25:ℚ) ≤ cut := by exact_mod_cast hcut
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_le_mul_of_nonneg_right vp hb])
  have vr : (257 : ℚ) ≤ r := by exact_mod_cast far
  have ar : charge r ≤ 2/257 := (charge_big (by omega)).trans (by gcongr)
  have br : inverseGap r ≤ 1/256 := by
    unfold inverseGap
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  rw [← add_sum_erase S charge member, ← add_sum_erase S inverseGap member]
  constructor <;> linarith [limits.1,limits.2]

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

lemma toRealLE {x y : ℚ} (h : x ≤ y) : (x:ℝ) ≤ (y:ℝ) := by exact_mod_cast h

lemma nontrivial_fibers {L S : Finset ℕ} (u : ℕ → ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q % 3 = 1)
    (form : ∀ q ∈ L, ∃ j, q+1 = 2^(j+1) * u q)
    (factors : ∀ q ∈ L, u q ≠ 0 ∧ u q ≠ 1 ∧ ∀ p, p.Prime → p ∣ u q → p ∈ S)
    (base : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (cap : (∑ p ∈ S, inverseGap p) ≤ 17/40) :
    (∏ q ∈ L, (weight q : ℝ)) ≤ Real.exp ((∑ p ∈ S,
      (primeMass p + 29/20*(5/4 / ((p:ℚ)-1)-1/(p:ℚ))) : ℚ) : ℝ) := by
  classical
  let V := (L.image u).filter (fun v => ¬ v.Prime)
  have info {v} (hv : v ∈ V) : v ≠ 0 ∧ v ≠ 1 ∧ ¬v.Prime ∧ ∀ p, p.Prime → p ∣ v → p ∈ S := by
    obtain ⟨im,co⟩ := mem_filter.mp hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp im
    exact ⟨(factors q hq).1,(factors q hq).2.1,co,(factors q hq).2.2⟩
  have large {v} (hv : v ∈ V) : 25 ≤ v := by
    obtain ⟨pos,one,comp,fac⟩ := info hv
    have p := Nat.minFac_prime one
    have low := (base _ (fac _ p (Nat.minFac_dvd v))).2
    have high := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero pos) comp
    nlinarith
  have separate : Disjoint S V := Finset.disjoint_left.mpr (fun {p} h hv => (info hv).2.2.1 (base p h).1)
  have bitmap : ∀ q ∈ L, u q ∈ S ∪ V := by
    intro q hq
    by_cases h : (u q).Prime
    · exact mem_union_left _ ((factors q hq).2.2 _ h dvd_rfl)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hq,h⟩)
  have hU {v : ℕ} (hv : v ∈ S ∪ V) : 5 ≤ v := by
    rcases mem_union.mp hv with h | h
    · exact (base _ h).2
    · exact (show 5 ≤ 25 by decide).trans (large h)
  have byfiber {v} (hv : v ∈ S ∪ V) :
      (∏ q ∈ L.filter (fun q => u q = v), (weight q : ℝ)) ≤ Real.exp (primeMass v : ℚ) := by
    apply fiber_mass (hU hv)
    · intro q hq
      exact prime _ (mem_filter.mp hq).1
    · intro q hq
      obtain ⟨j,hj⟩ := form _ (mem_filter.mp hq).1
      exact ⟨j,(mem_filter.mp hq).2 ▸ hj⟩
  rw [← prod_fiberwise_of_maps_to bitmap (fun p => (weight p : ℝ))]
  apply le_trans (prod_le_prod (fun v hv => prod_nonneg fun q hq => by
    obtain ⟨pr,hr⟩ := prime _ (mem_filter.mp hq).1
    exact_mod_cast (le_trans (show (0:ℚ) ≤ 1+1/q by positivity) (uniform_weight pr hr).1))
    (fun v hv => byfiber hv))
  rw [← Real.exp_sum, Real.exp_le_exp, sum_union separate]
  have vc := composite_reciprocals (S := S) (V := V) (fun p hp => (base _ hp).1)
    (by have hh := toRealLE cap; unfold inverseGap at hh; push_cast at hh; exact hh) (fun v hv => ⟨(info hv).2.1,(info hv).2.2⟩)
  have vm : ∑ v ∈ V, (primeMass v : ℝ) ≤ (29/20)*∑ v ∈ V, (1 / (v:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have h := toRealLE (mass_scaled (large hv))
    push_cast at h
    rw [mul_one_div]
    exact h
  push_cast
  rw [sum_add_distrib, ← mul_sum]
  linarith

lemma leaf_product {L S : Finset ℕ} (prime : ∀ q ∈ L, q.Prime ∧ q % 3 = 1)
    (leaf : ∀ q ∈ L, ∀ p, p.Prime → p ≠ 2 → p ∣ q+1 → p ∈ S)
    (base : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (cap : (∑ p ∈ S, inverseGap p) ≤ 17/40) :
    (∏ q ∈ L, (weight q : ℝ)) ≤ (1326/1000) * Real.exp ((∑ p ∈ S,
      (primeMass p + 29/20*(5/4 / ((p:ℚ)-1)-1/(p:ℚ))) : ℚ) : ℝ) := by
  classical
  choose K u odd eq using fun q : ℕ => Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  let roots := L.filter (fun q => u q = 1)
  let other := L.filter (fun q => ¬ u q = 1)
  have wpos {p : ℕ} (hp : p ∈ L) : 0 < weight p :=
    lt_of_lt_of_le (by positivity) (uniform_weight (prime p hp).1 (prime p hp).2).1
  have rm := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mersenne_bound weight roots
    (fun p hp => (prime p (mem_filter.mp hp).1).1)
    (fun p hp => ⟨K p, by simpa only [(mem_filter.mp hp).2,mul_one] using eq p⟩)
    (fun p hp => ⟨wpos (mem_filter.mp hp).1,(uniform_weight (prime p (mem_filter.mp hp).1).1
      (prime p (mem_filter.mp hp).1).2).2⟩) (by decide +kernel)
  have upper : weight 3 * weight 7 * weight 31 * weight 127 * (2048/2047) ≤ 1326/1000 := by decide +kernel
  have rootR : (∏ p ∈ roots, (weight p : ℝ)) ≤ 1326/1000 := by
    have h := toRealLE (rm.trans upper)
    push_cast at h
    exact h
  have hother := nontrivial_fibers (L := other) u (fun p hp => prime p (mem_filter.mp hp).1) (by
    intro q hq
    have h := prime q (mem_filter.mp hq).1
    have qne : q ≠ 2 := by rintro rfl; omega
    have ev := Nat.odd_iff.mp (h.1.odd_of_ne_two qne)
    have ou := Nat.odd_iff.mp (odd q)
    have hk : K q ≠ 0 := by
      intro z
      have e := eq q
      rw [z,pow_zero,one_mul] at e
      omega
    exact ⟨K q - 1, by rw [show K q - 1 + 1 = K q by omega]; exact eq q⟩) (by
    intro q hq
    refine ⟨by obtain ⟨k,hk⟩ := odd q; omega,(mem_filter.mp hq).2,?_⟩
    intro p hp hd
    have ne : p ≠ 2 := fun he => (odd q).not_two_dvd_nat (he ▸ hd)
    apply leaf q (mem_filter.mp hq).1 p hp ne
    change p ∣ q.succ
    rw [eq q]
    exact dvd_mul_of_dvd_right hd _) base cap
  rw [← prod_filter_mul_prod_filter_not L (fun q => u q = 1)]
  exact mul_le_mul rootR hother (prod_nonneg fun p hp => by
    exact_mod_cast (wpos (mem_filter.mp hp).1).le) (by norm_num)

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

lemma close_pressure {n : ℕ} {S : Finset ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (num : 2 ≤ S.card) (separate : ∀ p ∈ S, S.card+3 ≤ p)
    (clean : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1)
    (caps : (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40)
    (a : 32 ≤ padicValNat 2 n) : False := by
  classical
  have nz := perfect.2.ne'
  have evenN : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega)
  have e2 : 32 ≤ n.factorization 2 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have base {p : ℕ} (hp : p ∈ S) := (spec p).mp hp
  have exp2 {p : ℕ} (hp : p ∈ S) : 2 ≤ n.factorization p :=
    ((base hp).1.pow_dvd_iff_le_factorization nz).mp (base hp).2.2
  have support {p : ℕ} (hp : p ∈ S) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(base hp).1,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans (base hp).2.2,nz⟩
  have une : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp ne out
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    have no : ¬ 2 ≤ n.factorization p := fun h => out ((spec p).mpr
      ⟨pp,ne,(pp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have mem {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    obtain ⟨hm,out⟩ := mem_filter.mp hp
    exact ⟨mem_of_mem_erase hm,ne_of_mem_erase hm,out⟩
  have pprime {p} (hp : p ∈ P) := Nat.prime_of_mem_primeFactors (mem hp).1
  have residue {p} (hp : p ∈ P) := clean p (mem hp).1 (mem hp).2.1 (une p (mem hp).1 (mem hp).2.1 (mem hp).2.2)
  have ids : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
      ⟨mem_erase.mpr ⟨(base h).2.1,support h⟩,h⟩⟩
  let D := ∏ p ∈ S, p^n.factorization p
  let U := ∏ p ∈ S, (1+p^n.factorization p)
  have den : 0 < D := prod_pos (fun p hp => pow_pos (base hp).1.pos _)
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance perfect evenN une
  rw [ids] at balance
  obtain ⟨L,sub,leaf,ineq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    (N := S) (K := D) (K' := U) (P := P) (fun p hp => ⟨pprime hp,(mem hp).2.1⟩) (by
      intro p pp hd
      obtain ⟨q,hq,h⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp hd
      rwa [(Nat.prime_dvd_prime_iff_eq pp (base hq).1).mp (pp.dvd_of_dvd_pow h)])
    den balance weight (fun _ hp => uniform_weight (pprime hp) (residue hp))
    (fun _ hp _ hc hd _ hn => clean_step (pprime hc) (residue hc) (pprime hp) (residue hp) hd hn)
  have wl := leaf_product (fun p hp => ⟨pprime (sub hp),residue (sub hp)⟩) leaf
    (fun p hp => ⟨(base hp).1,by have := separate p hp; omega⟩) caps.2
  have ku : (U:ℝ)/(D:ℝ) ≤ Real.exp (∑ p ∈ S, 1/(p:ℝ)^2) := by
    dsimp [U,D]
    push_cast
    rw [← prod_div_distrib, Real.exp_sum]
    apply prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      have h : (1:ℝ) ≤ p := by exact_mod_cast (base hp).1.one_le
      have hpw := pow_le_pow_right₀ h (exp2 hp)
      have pos : 0 < (p:ℝ)^n.factorization p := by positivity
      have bound : 1 / (p:ℝ)^n.factorization p ≤ 1/(p:ℝ)^2 := by gcongr
      have ee := Real.add_one_le_exp (1/(p:ℝ)^2)
      rw [add_div, div_self pos.ne']
      linarith
  have small2 : 1 + 1/(2:ℝ)^n.factorization 2 ≤ 10001/10000 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e2
    norm_num at h
    have inv : 1/(2:ℝ)^n.factorization 2 ≤ 1/10000 := by gcongr <;> linarith
    linarith
  have posL : 0 ≤ ∏ p ∈ L, (weight p : ℝ) := prod_nonneg fun p hp => by
    exact_mod_cast ((uniform_weight (pprime (sub hp)) (residue (sub hp))).1.trans'
      (show 0 ≤ 1 + 1/(p:ℚ) by positivity))
  have rineq : (2:ℝ) ≤ (1+1/(2:ℝ)^n.factorization 2) * ((U:ℝ)/D) * ∏ p ∈ L, (weight p:ℝ) := by
    have ii := toRealLE ineq
    push_cast at ii
    exact ii
  have f := rineq.trans (mul_le_mul (mul_le_mul small2 ku (by positivity) (by norm_num)) wl posL (by positivity))
  have combined : (∑ p ∈ S, 1/(p:ℝ)^2) + ((∑ p ∈ S, (primeMass p +
        29/20*(5/4/((p:ℚ)-1)-1/(p:ℚ))) : ℚ):ℝ) ≤ 409/1000 := by
    have hh := toRealLE caps.1
    unfold charge at hh
    push_cast at hh ⊢
    simp only [sum_add_distrib] at hh ⊢
    linarith
  rw [show ∀ x y : ℝ, 10001/10000 * Real.exp x * (1326/1000 * Real.exp y) =
      (10001/10000*(1326/1000))*Real.exp (x+y) by intro x y; rw [Real.exp_add]; ring] at f
  have mx := Real.exp_le_exp.mpr combined
  have en := Real.exp_bound' (show (0:ℝ) ≤ 409/1000 by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at en
  linarith

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def precision : ℕ := 10000000

def upward (x y : ℕ) := (x+y-1)/y

lemma upward_bound {x y : ℕ} (hy : 0 < y) : (x:ℚ)/(y:ℚ) ≤ upward x y := by
  have h : x ≤ upward x y * y := by
    unfold upward
    have hr := Nat.mod_lt (x+y-1) hy
    have he := Nat.mod_add_div (x+y-1) y
    rw [Nat.mul_comm y] at he
    omega
  apply (div_le_iff₀ (by exact_mod_cast hy)).mpr
  exact_mod_cast h

def digitFee (p j : ℕ) :=
  let q := 2^(j+1)*p-1
  if candidates q then upward (2*precision) (q-1) else 0

lemma digitFee_bound {p : ℕ} (hp : 129 ≤ p) (j : ℕ) :
    (precision:ℚ) * termCost p j ≤ digitFee p j := by
  let q := 2^(j+1)*p-1
  have t : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
  have big : 257 ≤ q := by dsimp [q]; have := Nat.mul_le_mul t hp; omega
  have positive : (1:ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  change (precision:ℚ) * (if candidates q then max 0 (weight q -1) else 0) ≤
    ((if candidates q then upward (2*precision) (q-1) else 0 : ℕ):ℚ)
  by_cases h : candidates q = true
  · simp only [h, if_true, large_weight big, generic]
    have eq : ((q:ℚ)+1)/((q:ℚ)-1)-1 = 2/((q:ℚ)-1) := by
      rw [div_sub_one (by linarith)]
      congr 1 <;> ring
    rw [eq, max_eq_right (div_nonneg (by norm_num) (by linarith)), ← mul_div_assoc]
    have ce := upward_bound (x := 2*precision) (y := q-1) (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at ce
    simpa only [mul_comm (precision:ℚ) 2] using ce
  · simp [h]

def fullFee (p : ℕ) := if p < 129 then ⌈(precision:ℚ)*charge p⌉₊ else
  upward precision (p^2) + upward (2*precision) (128*p-2) +
  upward (29*precision*(p+4)) (80*p*(p-1)) + ∑ j ∈ range 7, digitFee p j

lemma fullFee_bound {p : ℕ} (hp : 5 ≤ p) : (precision:ℚ)*charge p ≤ fullFee p := by
  by_cases small : p < 129
  · simpa [fullFee,small] using Nat.le_ceil ((precision:ℚ)*charge p)
  have big : 129 ≤ p := by omega
  have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have pos1 : (0:ℚ) < p-1 := by
    have : (5:ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have c := upward_bound (x := precision) (y := p^2) (by positivity)
  have d := upward_bound (x := 2*precision) (y := 128*p-2) (by omega)
  have e := upward_bound (x := 29*precision*(p+4)) (y := 80*p*(p-1)) (by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have digits := sum_le_sum (s := range 7) (fun j _ => digitFee_bound big j)
  rw [← mul_sum] at digits
  push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 2 ≤ 128*p by omega)] at c d e
  have correction : (precision:ℚ)*(29/20*(5/4/((p:ℚ)-1)-1/p)) =
      (29*precision*((p:ℚ)+4))/(80*p*((p:ℚ)-1)) := by
    field_simp [pos.ne',pos1.ne']
    <;> ring
  rw [fullFee, if_neg small]
  push_cast
  unfold charge primeMass
  rw [mul_add, correction]
  rw [mul_add, mul_add, mul_one_div, ← mul_div_assoc]
  rw [mul_comm (precision:ℚ) 2]
  linarith

def gapFee (p : ℕ) := upward precision (p-1)

lemma gapFee_bound {p : ℕ} (hp : 5 ≤ p) : (precision:ℚ)*(1/((p:ℚ)-1)) ≤ gapFee p := by
  have top := upward_bound (x := precision) (y := p-1) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at top
  change (precision:ℚ)*(1/((p:ℚ)-1)) ≤ _
  rw [mul_one_div]
  exact top

end OddComponentEstimate

namespace OddComponentEstimate
open Finset

def sieved (p : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71].all
    (fun d => p == d || p % d != 0)

lemma sieved_prime {p : ℕ} (h : p.Prime) : sieved p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases eq : p = d
  · exact Or.inl eq
  · right
    intro m
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero m) with u | u
    · subst d
      simp at hd
    · exact eq u.symm

def upperSum (fee : ℕ → ℕ) (lo cut t : ℕ) :=
  ∑ p ∈ (Ico (lo+3) cut).filter (fun n => sieved n = true), (fee p - t)

lemma upperSum_bounds (fee : ℕ → ℕ) (f : ℕ → ℚ) {lo cut t : ℕ} (low : 2 ≤ lo)
    (feeBound : ∀ p, 5 ≤ p → (precision:ℚ)*f p ≤ fee p) :
    (precision:ℚ)*surplus f lo cut ((t:ℚ)/precision) ≤ upperSum fee lo cut t := by
  have ppm : (0:ℚ) < precision := by decide
  unfold surplus upperSum
  push_cast
  rw [mul_sum]
  let W := (Ico (lo+3) cut).filter Nat.Prime
  have inc : W ⊆ (Ico (lo+3) cut).filter (fun n => sieved n = true) := by
    intro n hn
    obtain ⟨mem,prime⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem,sieved_prime prime⟩
  refine le_trans (b := ∑ p ∈ W, ((fee p - t : ℕ):ℚ)) ?_
    (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => by positivity))
  apply sum_le_sum
  intro p hp
  have lower := (mem_Ico.mp (mem_filter.mp hp).1).1
  have v := feeBound p (by omega)
  have sub : (fee p:ℚ) - t ≤ ((fee p - t : ℕ):ℚ) := by
    by_cases h : t ≤ fee p
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have hr : (fee p : ℚ) ≤ t := by exact_mod_cast (show fee p ≤ t by omega)
      simp; linarith
  by_cases h : f p ≤ (t:ℚ)/precision
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    positivity
  · rw [max_eq_right (by linarith),mul_sub, mul_div_cancel₀ _ ppm.ne']
    linarith

lemma int_budget {S : Finset ℕ} {lo hi cut r a b : ℕ}
    (member : r ∈ S) (far : 257 ≤ r) (pr : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p)
    (low : lo ≤ S.card) (high : S.card ≤ hi) (l0 : 2 ≤ lo)
    (band : 25 ≤ cut ∧ 2*precision ≤ cut*a ∧ precision ≤ (cut-1)*b)
    (limits : (hi-1)*a + upperSum fullFee lo cut a + 77822 ≤ 4090000 ∧
      (hi-1)*b + upperSum gapFee lo cut b + 39063 ≤ 4250000) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  have ppm : (0:ℚ) < precision := by decide
  apply pair_budget (a := (a:ℚ)/precision) (b := (b:ℚ)/precision)
    (cut := cut) member far pr low high
  · refine ⟨band.1, by positivity, by positivity, ?_, ?_⟩
    · rw [← mul_div_assoc, le_div_iff₀ ppm]
      exact_mod_cast band.2.1
    · rw [← mul_div_assoc, le_div_iff₀ ppm, one_mul]
      rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (show 1 ≤ cut by have := band.1; omega)]
      exact_mod_cast band.2.2
  · have ch := upperSum_bounds fullFee charge (cut := cut) (t := a) l0 (fun _ h => fullFee_bound h)
    have gp := upperSum_bounds gapFee inverseGap (cut := cut) (t := b) l0 (fun _ h => gapFee_bound h)
    have ac : ((hi-1:ℕ):ℚ)*a + upperSum fullFee lo cut a + 77822 ≤ 4090000 := by exact_mod_cast limits.1
    have bc : ((hi-1:ℕ):ℚ)*b + upperSum gapFee lo cut b + 39063 ≤ 4250000 := by exact_mod_cast limits.2
    change (10000000:ℚ) * _ ≤ _ at ch gp
    constructor <;> unfold precision at * <;> linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band0 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 2 ≤ S.card) (u : S.card ≤ 2) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 26) (a := 3299408) (b := 2500000) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band1 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 3 ≤ S.card) (u : S.card ≤ 4) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 26) (a := 819861) (b := 833333) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band2 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 5 ≤ S.card) (u : S.card ≤ 8) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 72) (a := 279979) (b := 333333) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band3 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 9 ≤ S.card) (u : S.card ≤ 11) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 110) (a := 182619) (b := 217391) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band4 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 12 ≤ S.card) (u : S.card ≤ 15) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 187) (a := 107016) (b := 142857) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band5 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 16 ≤ S.card) (u : S.card ≤ 19) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 276) (a := 72520) (b := 104166) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band6 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 20 ≤ S.card) (u : S.card ≤ 25) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 329) (a := 60823) (b := 76923) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band7 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 26 ≤ S.card) (u : S.card ≤ 30) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 441) (a := 45366) (b := 61728) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band8 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 31 ≤ S.card) (u : S.card ≤ 43) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 601) (a := 33319) (b := 41666) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band9 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 44 ≤ S.card) (u : S.card ≤ 64) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 1056) (a := 18944) (b := 25773) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band10 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 65 ≤ S.card) (u : S.card ≤ 106) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 1884) (a := 10619) (b := 14662) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band11 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 107 ≤ S.card) (u : S.card ≤ 214) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 3977) (a := 5030) (b := 6535) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma band12 {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (l : 215 ≤ S.card) (u : S.card ≤ 254) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  apply int_budget (cut := 5244) (a := 3814) (b := 5035) h hr hs l u (by decide)
  · decide +kernel
  · decide +kernel

lemma finite_budgets {S : Finset ℕ} {r : ℕ} (h : r ∈ S) (hr : 257 ≤ r)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) (low : 2 ≤ S.card) (high : S.card ≤ 254) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  by_cases u0 : S.card ≤ 2
  · exact band0 h hr hs (by omega) u0
  by_cases u1 : S.card ≤ 4
  · exact band1 h hr hs (by omega) u1
  by_cases u2 : S.card ≤ 8
  · exact band2 h hr hs (by omega) u2
  by_cases u3 : S.card ≤ 11
  · exact band3 h hr hs (by omega) u3
  by_cases u4 : S.card ≤ 15
  · exact band4 h hr hs (by omega) u4
  by_cases u5 : S.card ≤ 19
  · exact band5 h hr hs (by omega) u5
  by_cases u6 : S.card ≤ 25
  · exact band6 h hr hs (by omega) u6
  by_cases u7 : S.card ≤ 30
  · exact band7 h hr hs (by omega) u7
  by_cases u8 : S.card ≤ 43
  · exact band8 h hr hs (by omega) u8
  by_cases u9 : S.card ≤ 64
  · exact band9 h hr hs (by omega) u9
  by_cases u10 : S.card ≤ 106
  · exact band10 h hr hs (by omega) u10
  by_cases u11 : S.card ≤ 214
  · exact band11 h hr hs (by omega) u11
  exact band12 h hr hs (by omega) high

end OddComponentEstimate

namespace PeriodicCost
open Finset

def start (x r : ℕ) := (x + 2309 - r) / 2310

lemma residue_count (T : Finset ℕ) {l u r : ℕ} (rr : r < 2310)
    (interval : ∀ p ∈ T, l ≤ p ∧ p < u ∧ p % 2310 = r) :
    T.card ≤ start u r - start l r := by
  rw [← Nat.card_Ico]
  apply Finset.card_le_card_of_injOn (fun p => p / 2310)
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := interval p hp
    apply mem_Ico.mpr
    change start l r ≤ p/2310 ∧ p/2310 < start u r
    unfold start
    omega
  · intro p hp q hq e
    have h1 := (interval p hp).2.2
    have h2 := (interval q hq).2.2
    dsimp at e
    omega

def portions (a w : ℕ) := (w+9-a)/10

def taken (l w a p n : ℕ) := ∑ j ∈ range n, if (a+10*j)*p < l*w then 10 else 0

lemma partial_fill (l w a p : ℕ) (n : ℕ) :
    min (l*w) ((a+10*n)*p) ≤ (a + taken l w a p n)*p := by
  induction n with
  | zero => simp [taken]
  | succ n ih =>
    unfold taken at *
    rw [sum_range_succ]
    by_cases lt : (a+10*n)*p < l*w
    · rw [min_eq_right lt.le] at ih
      rw [if_pos lt]
      exact (min_le_right _ _).trans (by nlinarith)
    · rw [min_eq_left (by omega)] at ih
      rw [if_neg lt, add_zero]
      exact (min_le_left _ _).trans ih

lemma fill (l w a p : ℕ) (lp : l ≤ p) :
    l*w ≤ (a+taken l w a p (portions a w))*p := by
  have kw : w ≤ a+10*portions a w := by unfold portions; omega
  have h := partial_fill l w a p (portions a w)
  rwa [min_eq_left (by nlinarith [Nat.mul_le_mul kw lp] : l*w ≤ _)] at h

def stop (l w s : ℕ) := (l*w+s-1)/s

lemma stop_gt {l w s p : ℕ} (pos : 0 < s) (h : s*p < l*w) : p < stop l w s := by
  unfold stop
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.succ_mul, Nat.mul_comm p s]
  omega

def allowance (l a r w : ℕ) := ∑ j ∈ range (portions a w),
  10*(start (stop l w (a+10*j)) r - start l r)

lemma fiber_cost (T : Finset ℕ) {l a r w : ℕ} (ar : 0 < a) (rr : r < 2310)
    (member : ∀ p ∈ T, l ≤ p ∧ p % 2310 = r) :
    ∑ p ∈ T, taken l w a p (portions a w) ≤ allowance l a r w := by
  unfold taken allowance
  rw [sum_comm]
  apply sum_le_sum
  intro j hj
  let U := T.filter (fun p => (a+10*j)*p < l*w)
  have c := residue_count U rr (l := l) (u := stop l w (a+10*j)) (by
    intro p hp
    obtain ⟨mem,lt⟩ := mem_filter.mp hp
    exact ⟨(member p mem).1, stop_gt (by omega) lt, (member p mem).2⟩)
  rw [← sum_filter]
  rw [sum_const, nsmul_eq_mul]
  change U.card * 10 ≤ 10 * _
  simpa only [Nat.mul_comm 10 U.card] using Nat.mul_le_mul_left 10 c

def total (R : Finset ℕ) (w : ℕ → ℕ) (l a : ℕ) := ∑ r ∈ R, allowance l a r (w r)

lemma budget (R S : Finset ℕ) (w : ℕ → ℕ) (f : ℕ → ℚ) {l h a b : ℕ}
    (pos : 0 < l) (ar : 0 < a) (rangeR : ∀ r ∈ R, r < 2310)
    (dataS : ∀ p ∈ S, l ≤ p ∧ p % 2310 ∈ R ∧ 1000*(p:ℚ)*f p ≤ w (p%2310))
    (card : S.card ≤ h) (cert : a*h+total R w l a ≤ b*l) :
    (∑ p ∈ S, f p) ≤ (b:ℚ)/1000 := by
  classical
  let g (p : ℕ) := taken l (w (p%2310)) a p (portions a (w (p%2310)))
  have one (p : ℕ) (hp : p ∈ S) : (1000*(l:ℚ))*f p ≤ (a+g p : ℕ) := by
    obtain ⟨lp,_,cost⟩ := dataS p hp
    have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have lq : 0 ≤ (l:ℚ) := by positivity
    have filled : (l:ℚ)*w (p%2310) ≤ ((a+g p:ℕ):ℚ)*p := by exact_mod_cast fill l (w (p%2310)) a p lp
    apply le_of_mul_le_mul_right _ pp
    nlinarith [mul_le_mul_of_nonneg_left cost lq]
  have aggregate : ∑ p ∈ S, g p ≤ total R w l a := by
    rw [← sum_fiberwise_of_maps_to (fun p hp => (dataS p hp).2.1) g]
    apply sum_le_sum
    intro r hr
    refine le_trans (le_of_eq (sum_congr rfl (fun p hp => ?_))) (fiber_cost _ ar (rangeR r hr) (fun p hp =>
      ⟨(dataS p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
    dsimp [g]
    rw [(mem_filter.mp hp).2]
  have cap : (∑ p ∈ S, (a+g p)) ≤ b*l := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact (Nat.add_le_add (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left a card) aggregate).trans cert
  have rc : (∑ p ∈ S, ((a+g p:ℕ):ℚ)) ≤ (b:ℚ)*l := by exact_mod_cast cap
  have s := (sum_le_sum one).trans rc
  rw [← mul_sum] at s
  have lq : (0:ℚ) < l := by exact_mod_cast pos
  apply (le_div_iff₀ (by norm_num)).mpr
  apply le_of_mul_le_mul_left _ lq
  nlinarith

end PeriodicCost

namespace OddComponentEstimate
open Finset

def admissible (r : ℕ) : Bool :=
  r%2 != 0 && r%3 != 0 && r%5 != 0 && r%7 != 0 && r%11 != 0

lemma admitted {p : ℕ} (prime : p.Prime) (big : 257 ≤ p) : admissible (p%2310) = true := by
  have avoid (d : ℕ) (hd : 1 < d) (sm : d < p) : p%d ≠ 0 := by
    intro e
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero e) with e | e <;> omega
  simp only [admissible, Nat.mod_mod_of_dvd p (by decide : 2 ∣ 2310),
    Nat.mod_mod_of_dvd p (by decide : 3 ∣ 2310), Nat.mod_mod_of_dvd p (by decide : 5 ∣ 2310),
    Nat.mod_mod_of_dvd p (by decide : 7 ∣ 2310), Nat.mod_mod_of_dvd p (by decide : 11 ∣ 2310),
    Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨avoid _ (by decide) (by omega),avoid _ (by decide) (by omega)⟩,
    avoid _ (by decide) (by omega)⟩,avoid _ (by decide) (by omega)⟩,avoid _ (by decide) (by omega)⟩

def digitResidue (r j : ℕ) := (2^(j+1)*r+2309)%2310

def digitActive (r j : ℕ) : Bool :=
  let s := digitResidue r j
  s%3 == 1 && s%5 != 0 && s%7 != 0 && s%11 != 0

lemma active_of_test {p j : ℕ} (big : 257 ≤ p) (test : candidates (2^(j+1)*p-1) = true) :
    digitActive (p%2310) j = true := by
  let t := 2^(j+1)
  let q := t*p-1
  have height : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
  have prod := Nat.mul_le_mul height big
  have qlarge : 31 < q := by dsimp [q]; omega
  have mult : q+1 = t*p := by dsimp [q]; omega
  have modq : digitResidue (p%2310) j = q%2310 := by
    unfold digitResidue
    change (t*(p%2310)+2309)%2310 = q%2310
    rw [← Nat.add_mod_right q 2310, show q+2310=t*p+2309 by omega]
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  change candidates q = true at test
  simp only [candidates, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at test
  have m5 := test.2 5 (by decide)
  have m7 := test.2 7 (by decide)
  have m11 := test.2 11 (by decide)
  simp only [digitActive, modq, Bool.and_eq_true, beq_iff_eq,bne_iff_ne,
    Nat.mod_mod_of_dvd q (by decide : 3 ∣ 2310), Nat.mod_mod_of_dvd q (by decide : 5 ∣ 2310),
    Nat.mod_mod_of_dvd q (by decide : 7 ∣ 2310), Nat.mod_mod_of_dvd q (by decide : 11 ∣ 2310)]
  exact ⟨⟨⟨test.1,by omega⟩,by omega⟩,by omega⟩

def tariff (j : ℕ) := upward 50000 (24*2^(j+1))

def weightDigit (r j : ℕ) := if digitActive r j then tariff j else 0

lemma pricedDigit {p : ℕ} (big : 257 ≤ p) (j : ℕ) :
    1000*(p:ℚ)*termCost p j ≤ weightDigit (p%2310) j := by
  by_cases test : candidates (2^(j+1)*p-1) = true
  · rw [weightDigit,if_pos (active_of_test big test)]
    have env := term_envelope (show 25 ≤ p by omega) j
    have upper : envelope (p%3) j ≤ (25/24)*2/(2:ℚ)^(j+1) := by
      unfold envelope
      split
      · exact le_rfl
      · positivity
    have cost := env.trans upper
    have c := upward_bound (x := 50000) (y := 24*2^(j+1)) (by positivity)
    push_cast at c
    have h : (1000:ℚ)*((25/24)*2/(2:ℚ)^(j+1)) = 50000/(24*2^(j+1):ℚ) := by ring
    change _ ≤ ((upward 50000 (24*2^(j+1)) : ℕ):ℚ)
    calc
      _ = 1000*(termCost p j*(p:ℚ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℚ) ≤ 1000)).trans (h ▸ c)
  · have z : termCost p j = 0 := by
      change (if candidates (2^(j+1)*p-1) then _ else 0) = 0
      rw [if_neg test]
    rw [z,mul_zero]
    exact Nat.cast_nonneg _

def wheelPrice (r : ℕ) := 395 + ∑ j ∈ range 7, weightDigit r j

lemma chargedWheel {p : ℕ} (big : 257 ≤ p) : 1000*(p:ℚ)*charge p ≤ wheelPrice (p%2310) := by
  have minp : (257:ℚ) ≤ p := by exact_mod_cast big
  have ppos : (0:ℚ) < p := by linarith
  have pm : (0:ℚ) < p-1 := by linarith
  have tailpos : 0 < 128*(p:ℚ)-2 := by linarith
  have base : 1000*(p:ℚ)*(1/(p:ℚ)^2) ≤ 4 := by
    field_simp [ppos]
    nlinarith [mul_nonneg (show 0 ≤ (p:ℚ)-257 by linarith) ppos.le]
  have tail : 1000*(p:ℚ)*(2/(128*(p:ℚ)-2)) ≤ 16 := by
    rw [← mul_div_assoc,div_le_iff₀ tailpos]
    linarith
  have corr : 1000*(p:ℚ)*(29/20*(5/4/((p:ℚ)-1)-1/p)) ≤ 375 := by
    have he : 1000*(p:ℚ)*(29/20*(5/4/((p:ℚ)-1)-1/p)) = (725/2)*((p:ℚ)+4)/((p:ℚ)-1) := by
      field_simp [ppos.ne',pm.ne']
      <;> ring
    rw [he,div_le_iff₀ pm]
    linarith
  have ds := sum_le_sum (s := range 7) (fun j _ => pricedDigit big j)
  rw [← mul_sum] at ds
  unfold charge primeMass wheelPrice
  push_cast
  linarith

lemma gapWheel {p : ℕ} (big : 257 ≤ p) : 1000*(p:ℚ)*inverseGap p ≤ 1005 := by
  have minp : (257:ℚ) ≤ p := by exact_mod_cast big
  unfold inverseGap
  rw [mul_one_div, div_le_iff₀ (by linarith)]
  linarith

end OddComponentEstimate

namespace OddComponentEstimate
open Finset PeriodicCost

def permittedResidues := (range 2310).filter (fun r => admissible r = true)

lemma wide_caps {S : Finset ℕ} {lo hi : ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p)
    (lb : 255 ≤ lo) (kl : lo ≤ S.card) (kh : S.card ≤ hi)
    (cert : 175*hi + total permittedResidues wheelPrice lo 175 ≤ 409*lo ∧
      180*hi + total permittedResidues (fun _ => 1005) lo 180 ≤ 425*lo) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  have wh {r : ℕ} (hr : r ∈ permittedResidues) : r < 2310 := mem_range.mp (mem_filter.mp hr).1
  have far {p : ℕ} (hp : p ∈ S) : 257 ≤ p := by have := (pr p hp).2; omega
  have ok {p : ℕ} (hp : p ∈ S) : p%2310 ∈ permittedResidues :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),admitted (pr p hp).1 (far hp)⟩
  constructor
  · exact budget permittedResidues S wheelPrice charge (by omega) (by decide) (fun _ => wh)
      (fun p hp => ⟨by have := (pr p hp).2; omega,ok hp,chargedWheel (far hp)⟩) kh cert.1
  · have h := budget permittedResidues S (fun _ => 1005) inverseGap (by omega) (by decide) (fun _ => wh)
      (fun p hp => ⟨by have := (pr p hp).2; omega,ok hp,gapWheel (far hp)⟩) kh cert.2
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck0 :
    175*296 + total permittedResidues wheelPrice 255 175 ≤ 409*255 ∧
    180*296 + total permittedResidues (fun _ => 1005) 255 180 ≤ 425*255 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck1 :
    175*347 + total permittedResidues wheelPrice 297 175 ≤ 409*297 ∧
    180*347 + total permittedResidues (fun _ => 1005) 297 180 ≤ 425*297 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck2 :
    175*398 + total permittedResidues wheelPrice 348 175 ≤ 409*348 ∧
    180*398 + total permittedResidues (fun _ => 1005) 348 180 ≤ 425*348 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck3 :
    175*465 + total permittedResidues wheelPrice 399 175 ≤ 409*399 ∧
    180*465 + total permittedResidues (fun _ => 1005) 399 180 ≤ 425*399 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck4 :
    175*531 + total permittedResidues wheelPrice 466 175 ≤ 409*466 ∧
    180*531 + total permittedResidues (fun _ => 1005) 466 180 ≤ 425*466 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck5 :
    175*595 + total permittedResidues wheelPrice 532 175 ≤ 409*532 ∧
    180*595 + total permittedResidues (fun _ => 1005) 532 180 ≤ 425*532 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck6 :
    175*676 + total permittedResidues wheelPrice 596 175 ≤ 409*596 ∧
    180*676 + total permittedResidues (fun _ => 1005) 596 180 ≤ 425*596 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck7 :
    175*766 + total permittedResidues wheelPrice 677 175 ≤ 409*677 ∧
    180*766 + total permittedResidues (fun _ => 1005) 677 180 ≤ 425*677 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck8 :
    175*870 + total permittedResidues wheelPrice 767 175 ≤ 409*767 ∧
    180*870 + total permittedResidues (fun _ => 1005) 767 180 ≤ 425*767 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck9 :
    175*992 + total permittedResidues wheelPrice 871 175 ≤ 409*871 ∧
    180*992 + total permittedResidues (fun _ => 1005) 871 180 ≤ 425*871 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck10 :
    175*1131 + total permittedResidues wheelPrice 993 175 ≤ 409*993 ∧
    180*1131 + total permittedResidues (fun _ => 1005) 993 180 ≤ 425*993 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck11 :
    175*1288 + total permittedResidues wheelPrice 1132 175 ≤ 409*1132 ∧
    180*1288 + total permittedResidues (fun _ => 1005) 1132 180 ≤ 425*1132 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck12 :
    175*1468 + total permittedResidues wheelPrice 1289 175 ≤ 409*1289 ∧
    180*1468 + total permittedResidues (fun _ => 1005) 1289 180 ≤ 425*1289 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck13 :
    175*1667 + total permittedResidues wheelPrice 1469 175 ≤ 409*1469 ∧
    180*1667 + total permittedResidues (fun _ => 1005) 1469 180 ≤ 425*1469 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck14 :
    175*1909 + total permittedResidues wheelPrice 1668 175 ≤ 409*1668 ∧
    180*1909 + total permittedResidues (fun _ => 1005) 1668 180 ≤ 425*1668 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck15 :
    175*2184 + total permittedResidues wheelPrice 1910 175 ≤ 409*1910 ∧
    180*2184 + total permittedResidues (fun _ => 1005) 1910 180 ≤ 425*1910 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck16 :
    175*2501 + total permittedResidues wheelPrice 2185 175 ≤ 409*2185 ∧
    180*2501 + total permittedResidues (fun _ => 1005) 2185 180 ≤ 425*2185 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck17 :
    175*2852 + total permittedResidues wheelPrice 2502 175 ≤ 409*2502 ∧
    180*2852 + total permittedResidues (fun _ => 1005) 2502 180 ≤ 425*2502 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck18 :
    175*3246 + total permittedResidues wheelPrice 2853 175 ≤ 409*2853 ∧
    180*3246 + total permittedResidues (fun _ => 1005) 2853 180 ≤ 425*2853 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck19 :
    175*3700 + total permittedResidues wheelPrice 3247 175 ≤ 409*3247 ∧
    180*3700 + total permittedResidues (fun _ => 1005) 3247 180 ≤ 425*3247 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck20 :
    175*4222 + total permittedResidues wheelPrice 3701 175 ≤ 409*3701 ∧
    180*4222 + total permittedResidues (fun _ => 1005) 3701 180 ≤ 425*3701 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck21 :
    175*4820 + total permittedResidues wheelPrice 4223 175 ≤ 409*4223 ∧
    180*4820 + total permittedResidues (fun _ => 1005) 4223 180 ≤ 425*4223 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck22 :
    175*5505 + total permittedResidues wheelPrice 4821 175 ≤ 409*4821 ∧
    180*5505 + total permittedResidues (fun _ => 1005) 4821 180 ≤ 425*4821 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck23 :
    175*6290 + total permittedResidues wheelPrice 5506 175 ≤ 409*5506 ∧
    180*6290 + total permittedResidues (fun _ => 1005) 5506 180 ≤ 425*5506 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck24 :
    175*7193 + total permittedResidues wheelPrice 6291 175 ≤ 409*6291 ∧
    180*7193 + total permittedResidues (fun _ => 1005) 6291 180 ≤ 425*6291 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck25 :
    175*8219 + total permittedResidues wheelPrice 7194 175 ≤ 409*7194 ∧
    180*8219 + total permittedResidues (fun _ => 1005) 7194 180 ≤ 425*7194 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck26 :
    175*9382 + total permittedResidues wheelPrice 8220 175 ≤ 409*8220 ∧
    180*9382 + total permittedResidues (fun _ => 1005) 8220 180 ≤ 425*8220 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck27 :
    175*10706 + total permittedResidues wheelPrice 9383 175 ≤ 409*9383 ∧
    180*10706 + total permittedResidues (fun _ => 1005) 9383 180 ≤ 425*9383 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck28 :
    175*12215 + total permittedResidues wheelPrice 10707 175 ≤ 409*10707 ∧
    180*12215 + total permittedResidues (fun _ => 1005) 10707 180 ≤ 425*10707 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck29 :
    175*13938 + total permittedResidues wheelPrice 12216 175 ≤ 409*12216 ∧
    180*13938 + total permittedResidues (fun _ => 1005) 12216 180 ≤ 425*12216 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck30 :
    175*15913 + total permittedResidues wheelPrice 13939 175 ≤ 409*13939 ∧
    180*15913 + total permittedResidues (fun _ => 1005) 13939 180 ≤ 425*13939 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck31 :
    175*18160 + total permittedResidues wheelPrice 15914 175 ≤ 409*15914 ∧
    180*18160 + total permittedResidues (fun _ => 1005) 15914 180 ≤ 425*15914 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck32 :
    175*20725 + total permittedResidues wheelPrice 18161 175 ≤ 409*18161 ∧
    180*20725 + total permittedResidues (fun _ => 1005) 18161 180 ≤ 425*18161 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck33 :
    175*23668 + total permittedResidues wheelPrice 20726 175 ≤ 409*20726 ∧
    180*23668 + total permittedResidues (fun _ => 1005) 20726 180 ≤ 425*20726 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck34 :
    175*27013 + total permittedResidues wheelPrice 23669 175 ≤ 409*23669 ∧
    180*27013 + total permittedResidues (fun _ => 1005) 23669 180 ≤ 425*23669 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck35 :
    175*30835 + total permittedResidues wheelPrice 27014 175 ≤ 409*27014 ∧
    180*30835 + total permittedResidues (fun _ => 1005) 27014 180 ≤ 425*27014 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck36 :
    175*35191 + total permittedResidues wheelPrice 30836 175 ≤ 409*30836 ∧
    180*35191 + total permittedResidues (fun _ => 1005) 30836 180 ≤ 425*30836 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck37 :
    175*40163 + total permittedResidues wheelPrice 35192 175 ≤ 409*35192 ∧
    180*40163 + total permittedResidues (fun _ => 1005) 35192 180 ≤ 425*35192 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck38 :
    175*45856 + total permittedResidues wheelPrice 40164 175 ≤ 409*40164 ∧
    180*45856 + total permittedResidues (fun _ => 1005) 40164 180 ≤ 425*40164 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck39 :
    175*52348 + total permittedResidues wheelPrice 45857 175 ≤ 409*45857 ∧
    180*52348 + total permittedResidues (fun _ => 1005) 45857 180 ≤ 425*45857 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck40 :
    175*59752 + total permittedResidues wheelPrice 52349 175 ≤ 409*52349 ∧
    180*59752 + total permittedResidues (fun _ => 1005) 52349 180 ≤ 425*52349 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private lemma gridCheck41 :
    175*65534 + total permittedResidues wheelPrice 59753 175 ≤ 409*59753 ∧
    180*65534 + total permittedResidues (fun _ => 1005) 59753 180 ≤ 425*59753 := by
  decide +kernel

lemma all_wide {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p)
    (lo : 255 ≤ S.card) (hi : S.card ≤ 65534) :
    (∑ p ∈ S, charge p) ≤ 409/1000 ∧ (∑ p ∈ S, inverseGap p) ≤ 17/40 := by
  by_cases h0 : S.card ≤ 296
  · exact wide_caps pr (by decide) (by omega) h0 gridCheck0
  by_cases h1 : S.card ≤ 347
  · exact wide_caps pr (by decide) (by omega) h1 gridCheck1
  by_cases h2 : S.card ≤ 398
  · exact wide_caps pr (by decide) (by omega) h2 gridCheck2
  by_cases h3 : S.card ≤ 465
  · exact wide_caps pr (by decide) (by omega) h3 gridCheck3
  by_cases h4 : S.card ≤ 531
  · exact wide_caps pr (by decide) (by omega) h4 gridCheck4
  by_cases h5 : S.card ≤ 595
  · exact wide_caps pr (by decide) (by omega) h5 gridCheck5
  by_cases h6 : S.card ≤ 676
  · exact wide_caps pr (by decide) (by omega) h6 gridCheck6
  by_cases h7 : S.card ≤ 766
  · exact wide_caps pr (by decide) (by omega) h7 gridCheck7
  by_cases h8 : S.card ≤ 870
  · exact wide_caps pr (by decide) (by omega) h8 gridCheck8
  by_cases h9 : S.card ≤ 992
  · exact wide_caps pr (by decide) (by omega) h9 gridCheck9
  by_cases h10 : S.card ≤ 1131
  · exact wide_caps pr (by decide) (by omega) h10 gridCheck10
  by_cases h11 : S.card ≤ 1288
  · exact wide_caps pr (by decide) (by omega) h11 gridCheck11
  by_cases h12 : S.card ≤ 1468
  · exact wide_caps pr (by decide) (by omega) h12 gridCheck12
  by_cases h13 : S.card ≤ 1667
  · exact wide_caps pr (by decide) (by omega) h13 gridCheck13
  by_cases h14 : S.card ≤ 1909
  · exact wide_caps pr (by decide) (by omega) h14 gridCheck14
  by_cases h15 : S.card ≤ 2184
  · exact wide_caps pr (by decide) (by omega) h15 gridCheck15
  by_cases h16 : S.card ≤ 2501
  · exact wide_caps pr (by decide) (by omega) h16 gridCheck16
  by_cases h17 : S.card ≤ 2852
  · exact wide_caps pr (by decide) (by omega) h17 gridCheck17
  by_cases h18 : S.card ≤ 3246
  · exact wide_caps pr (by decide) (by omega) h18 gridCheck18
  by_cases h19 : S.card ≤ 3700
  · exact wide_caps pr (by decide) (by omega) h19 gridCheck19
  by_cases h20 : S.card ≤ 4222
  · exact wide_caps pr (by decide) (by omega) h20 gridCheck20
  by_cases h21 : S.card ≤ 4820
  · exact wide_caps pr (by decide) (by omega) h21 gridCheck21
  by_cases h22 : S.card ≤ 5505
  · exact wide_caps pr (by decide) (by omega) h22 gridCheck22
  by_cases h23 : S.card ≤ 6290
  · exact wide_caps pr (by decide) (by omega) h23 gridCheck23
  by_cases h24 : S.card ≤ 7193
  · exact wide_caps pr (by decide) (by omega) h24 gridCheck24
  by_cases h25 : S.card ≤ 8219
  · exact wide_caps pr (by decide) (by omega) h25 gridCheck25
  by_cases h26 : S.card ≤ 9382
  · exact wide_caps pr (by decide) (by omega) h26 gridCheck26
  by_cases h27 : S.card ≤ 10706
  · exact wide_caps pr (by decide) (by omega) h27 gridCheck27
  by_cases h28 : S.card ≤ 12215
  · exact wide_caps pr (by decide) (by omega) h28 gridCheck28
  by_cases h29 : S.card ≤ 13938
  · exact wide_caps pr (by decide) (by omega) h29 gridCheck29
  by_cases h30 : S.card ≤ 15913
  · exact wide_caps pr (by decide) (by omega) h30 gridCheck30
  by_cases h31 : S.card ≤ 18160
  · exact wide_caps pr (by decide) (by omega) h31 gridCheck31
  by_cases h32 : S.card ≤ 20725
  · exact wide_caps pr (by decide) (by omega) h32 gridCheck32
  by_cases h33 : S.card ≤ 23668
  · exact wide_caps pr (by decide) (by omega) h33 gridCheck33
  by_cases h34 : S.card ≤ 27013
  · exact wide_caps pr (by decide) (by omega) h34 gridCheck34
  by_cases h35 : S.card ≤ 30835
  · exact wide_caps pr (by decide) (by omega) h35 gridCheck35
  by_cases h36 : S.card ≤ 35191
  · exact wide_caps pr (by decide) (by omega) h36 gridCheck36
  by_cases h37 : S.card ≤ 40163
  · exact wide_caps pr (by decide) (by omega) h37 gridCheck37
  by_cases h38 : S.card ≤ 45856
  · exact wide_caps pr (by decide) (by omega) h38 gridCheck38
  by_cases h39 : S.card ≤ 52348
  · exact wide_caps pr (by decide) (by omega) h39 gridCheck39
  by_cases h40 : S.card ≤ 59752
  · exact wide_caps pr (by decide) (by omega) h40 gridCheck40
  exact wide_caps pr (by decide) (by omega) hi gridCheck41

end OddComponentEstimate
theorem oma_aux_6b64683701 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n perfect S spec nS sep _ _ a positive _ _ _ _ _ fermat _ _
  have support : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p :=
    fun p hp => ⟨((spec p).mp hp).1,sep p hp⟩
  have limits : (∑ p ∈ S, OddComponentEstimate.charge p) ≤ 409/1000 ∧
      (∑ p ∈ S, OddComponentEstimate.inverseGap p) ≤ 17/40 := by
    by_cases k : S.card ≤ 254
    · exact OddComponentEstimate.finite_budgets fermat (by decide) support nS k
    · exact OddComponentEstimate.all_wide support (by omega) (by have := sep 65537 fermat; omega)
  exact (OddComponentEstimate.close_pressure perfect spec nS sep positive limits (by omega)).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4]
  have aux2 := oma_aux_6b64683701
  dsimp only [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2] at aux2
  obtain ⟨oma_w0, aux2⟩ := aux2
  refine ⟨oma_w0, ?_⟩
  intros
  apply aux2
  all_goals assumption
