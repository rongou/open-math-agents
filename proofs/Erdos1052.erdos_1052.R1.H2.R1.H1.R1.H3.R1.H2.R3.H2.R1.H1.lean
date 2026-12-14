import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1

/-! Exact rational certificate for the two-repeat path bound. -/

namespace NoFive

open Finset

def eligible (p : ℕ) : Bool :=
  decide (7 ≤ p ∧ p%6=1 ∧ p%5≠4) &&
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53].all (fun d => decide (p=d ∨ p%d≠0))

def weight (p : ℕ) : ℚ :=
  match p with
  | 7 => 512/411
  | 13 => 448/411
  | 31 => 256/243
  | 37 => 266/255
  | 43 => 77/75
  | 61 => 248/243
  | 67 => 119/117
  | 73 => 259/255
  | 97 => 784/771
  | 103 => 416/411
  | 127 => 112/111
  | 151 => 133/132
  | 157 => 79/78
  | 163 => 656/651
  | 181 => 728/723
  | 193 => 776/771
  | q => ((q:ℚ)+1)/((q:ℚ)-1)

def box : Finset (ℕ×ℕ×ℕ) := range 12 ×ˢ (range 5 ×ˢ range 5)

def cap (R Z : ℕ) (t : ℕ×ℕ×ℕ) : ℚ :=
  let m := 2^(t.1+1)*R^t.2.1*Z^t.2.2
  let p := m-1
  if (R=61 ∧ 0<t.2.1) ∨ (Z=61 ∧ 0<t.2.2) ∨ 3000<p then (m:ℚ)/((m:ℚ)-2)
  else if eligible p ∧ (R=61 ∨ p≠R) ∧ (Z=61 ∨ p≠Z) then weight p
  else 1

def tailMass : ℚ := 4*(7/6)^2*((1/2)^12+2*(1/7)^5)

def finiteBound (R Z : ℕ) : ℚ :=
  (1+(1:ℚ)/2^7)*(4/3)*(1+1/(R:ℚ)^2)*(1+1/(Z:ℚ)^2)*
    (∏ t∈box,cap R Z t)/(1-tailMass)



open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_step B_anti two_mul_le)

theorem eligible_of_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p%6=1) (h5 : p%5≠4) :
    eligible p := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨h7,h6,h5⟩,?_⟩
  intro d hd
  have hbig : 1<d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  by_cases e : p=d
  · exact Or.inl e
  · right
    intro h0
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega

theorem weight_large {p : ℕ} (h : 200<p) : weight p=((p:ℚ)+1)/((p:ℚ)-1) := by
  unfold weight
  split <;> first | rfl | omega

set_option maxHeartbeats 8000000 in
section
set_option maxRecDepth 24000 in
section
theorem small_weights : ∀ p : Fin 201, eligible p.val →
    (1+1/(p.val:ℚ) ≤ weight p.val) ∧
    weight p.val ≤ ((p.val:ℚ)+1)/((p.val:ℚ)-1) ∧
    (1+1/(p.val:ℚ))*((3002:ℚ)/3000) ≤ weight p.val := by decide +kernel

theorem small_edges : ∀ c : Fin 201, eligible c.val → ∀ t : Fin 72,
    let p := (6*t.val+2)*c.val-1
    p≤3000 → eligible p → (1+1/(c.val:ℚ))*weight p ≤ weight c.val := by decide +kernel

theorem weight_bounds {p : ℕ} (el : eligible p) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases h : 200<p
  · rw [weight_large h]
    exact ⟨one_add_le_B (by omega),le_rfl⟩
  · have H := small_weights ⟨p,by omega⟩ el
    exact ⟨H.1,H.2.1⟩

theorem weight_step {c p : ℕ} (cp : c.Prime) (cb : 7 ≤ c) (cm : c%6=1) (cf : c%5≠4)
    (pp : p.Prime) (pb : 7 ≤ p) (pm : p%6=1) (pf : p%5≠4) (div : c∣p+1) :
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  have ec := eligible_of_prime cp cb cm cf
  have ep := eligible_of_prime pp pb pm pf
  have le := two_mul_le cp (by omega) pp (by omega) div
  by_cases bc : 200<c
  · rw [weight_large bc,weight_large (by omega : 200<p)]
    exact B_step (by omega) le
  by_cases bp : 3000<p
  · rw [weight_large (by omega : 200<p)]
    have hab := B_anti (a:=3001) (b:=p) (by norm_num) (by omega)
    have tab := (small_weights ⟨c,by omega⟩ ec).2.2
    change (1+1/(c:ℚ))*(3002/3000) ≤ weight c at tab
    norm_num at hab
    rw [show (3002:ℚ)/3000=1501/1500 by norm_num] at tab
    exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans tab
  obtain ⟨u,hu⟩ := div
  have um : u%6=2 := by
    have eq := congrArg (fun x : ℕ => x%6) hu
    change (p+1)%6 = (c*u)%6 at eq
    rw [Nat.add_mod,Nat.mul_mod,cm,pm] at eq
    simpa using eq.symm
  have huB : u≤429 := by nlinarith [Nat.sub_add_cancel cb, Nat.zero_le (c-7),mul_nonneg (by omega : 0≤c-7) (Nat.zero_le u)]
  let t : Fin 72 := ⟨u/6,by omega⟩
  have et : 6*t.val+2=u := by dsimp [t]; omega
  have pe : (6*t.val+2)*c-1=p := by rw [et,mul_comm,←hu]; omega
  have tab := small_edges ⟨c,by omega⟩ ec t
  dsimp only at tab
  rw [pe] at tab
  exact tab (by omega) ep


open Finset

theorem geometric_sum {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card=n → (∀ i∈s, a ≤ i) → ∑ i∈s, x^i ≤ x^a/(1-x) := by
  induction n with
  | zero =>
    intro s a h _
    rw [Finset.card_eq_zero.mp h]
    simpa using div_nonneg (pow_nonneg hx a) (by linarith : 0 ≤ 1-x)
  | succ n ih =>
    intro s a h ha
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' ne
    have hm := s.min'_mem ne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m+1) (by rw [Finset.card_erase_of_mem hm,h]; rfl) (by
      intro i hi
      have hl : m ≤ i := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne := Finset.ne_of_mem_erase hi
      omega)
    rw [←Finset.add_sum_erase _ _ hm]
    calc
      _ ≤ x^m+x^(m+1)/(1-x) := add_le_add le_rfl rest
      _ = x^m/(1-x) := by rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hlt)] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hlt.le ham) (by linarith)

theorem triple_sum (F : Finset (ℕ×ℕ×ℕ)) {a b c : ℕ}
    (lo : ∀ t∈F, a≤t.1 ∧ b≤t.2.1 ∧ c≤t.2.2) :
    ∑ t∈F, (1/2:ℚ)^t.1*(1/7:ℚ)^t.2.1*(1/7:ℚ)^t.2.2 ≤
      ((1/2:ℚ)^a/(1-1/2))*((1/7:ℚ)^b/(1-1/7))*((1/7:ℚ)^c/(1-1/7)) := by
  let X := F.image (fun t => t.1)
  let Y := F.image (fun t => t.2.1)
  let Z := F.image (fun t => t.2.2)
  have cover : F ⊆ X ×ˢ (Y ×ˢ Z) := by
    intro t ht
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩⟩
  have x := geometric_sum (x:=(1/2:ℚ)) (by norm_num) (by norm_num) X.card X a rfl (by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact (lo t ht).1)
  have y := geometric_sum (x:=(1/7:ℚ)) (by norm_num) (by norm_num) Y.card Y b rfl (by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact (lo t ht).2.1)
  have z := geometric_sum (x:=(1/7:ℚ)) (by norm_num) (by norm_num) Z.card Z c rfl (by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact (lo t ht).2.2)
  calc
    _ ≤ ∑ t∈X ×ˢ (Y ×ˢ Z), (1/2:ℚ)^t.1*(1/7:ℚ)^t.2.1*(1/7:ℚ)^t.2.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => by positivity)
    _ = (∑ i∈X,(1/2:ℚ)^i)*(∑ j∈Y,(1/7:ℚ)^j)*(∑ k∈Z,(1/7:ℚ)^k) := by
      rw [mul_assoc, Finset.sum_mul_sum Y Z, Finset.sum_mul]
      simp only [Finset.sum_product, Finset.mul_sum, mul_assoc]
    _ ≤ _ := by gcongr

/-- A uniform majorant for the union of the three coordinate tails. -/
theorem outside_sum (F : Finset (ℕ×ℕ×ℕ))
    (outside : ∀ t∈F, 12≤t.1 ∨ 5≤t.2.1 ∨ 5≤t.2.2) :
    ∑ t∈F, (1/2:ℚ)^t.1*(1/7:ℚ)^t.2.1*(1/7:ℚ)^t.2.2 ≤
      2*(7/6)^2*((1/2)^12+2*(1/7)^5) := by
  let f := fun t : ℕ×ℕ×ℕ => (1/2:ℚ)^t.1*(1/7:ℚ)^t.2.1*(1/7:ℚ)^t.2.2
  let X := F.filter fun t => 12≤t.1
  let Y := F.filter fun t => 5≤t.2.1
  let Z := F.filter fun t => 5≤t.2.2
  have x := triple_sum X (a:=12) (b:=0) (c:=0) (fun _ ht => ⟨(Finset.mem_filter.mp ht).2, Nat.zero_le _, Nat.zero_le _⟩)
  have y := triple_sum Y (a:=0) (b:=5) (c:=0) (fun _ ht => ⟨Nat.zero_le _, (Finset.mem_filter.mp ht).2, Nat.zero_le _⟩)
  have z := triple_sum Z (a:=0) (b:=0) (c:=5) (fun _ ht => ⟨Nat.zero_le _, Nat.zero_le _, (Finset.mem_filter.mp ht).2⟩)
  have cover : ∑ t∈F, f t ≤ (∑ t∈X,f t)+(∑ t∈Y,f t)+(∑ t∈Z,f t) := by
    simp only [X,Y,Z,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have ho := outside t ht
    have hn : 0≤f t := by dsimp [f]; positivity
    split_ifs <;> first | linarith | omega
  dsimp only [f] at cover
  linarith

theorem prod_bound_by_sum {ι : Type*} (F : Finset ι) (x : ι → ℚ)
    (hx : ∀ i∈F, 0≤x i) {C : ℚ} (hC : ∑ i∈F,x i ≤ C) (hlt : C<1) :
    ∏ i∈F,(1+x i) ≤ 1/(1-C) := by
  classical
  have main : ∀ G : Finset ι, G ⊆ F → (1-∑ i∈G,x i)*(∏ i∈G,(1+x i)) ≤ 1 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | @insert t G ht ih =>
      intro hg
      have g : G ⊆ F := (Finset.subset_insert _ _).trans hg
      have v := hx t (hg (Finset.mem_insert_self ..))
      have s : 0≤ ∑ i∈G,x i := Finset.sum_nonneg fun i hi => hx i (g hi)
      have pos : 0 ≤ ∏ i∈G,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i (g hi); linarith
      have step : (1-(x t+∑ i∈G,x i))*(1+x t) ≤ 1-∑ i∈G,x i := by nlinarith [mul_nonneg v s,sq_nonneg (x t)]
      rw [Finset.sum_insert ht,Finset.prod_insert ht,←mul_assoc]
      exact (mul_le_mul_of_nonneg_right step pos).trans (ih g)
  have pos : 0≤∏ i∈F,(1+x i) := Finset.prod_nonneg fun i hi => by have := hx i hi; linarith
  apply (le_div_iff₀ (by linarith : 0<1-C)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans (main F (Finset.Subset.refl F))


open Finset

theorem bound_7_11 : finiteBound 7 11 < 2 := by decide +kernel

theorem bound_7_13 : finiteBound 7 13 < 2 := by decide +kernel

theorem bound_7_17 : finiteBound 7 17 < 2 := by decide +kernel

theorem bound_7_19 : finiteBound 7 19 < 2 := by decide +kernel

theorem bound_7_23 : finiteBound 7 23 < 2 := by decide +kernel

theorem bound_7_29 : finiteBound 7 29 < 2 := by decide +kernel

theorem bound_7_31 : finiteBound 7 31 < 2 := by decide +kernel

theorem bound_7_37 : finiteBound 7 37 < 2 := by decide +kernel

theorem bound_7_41 : finiteBound 7 41 < 2 := by decide +kernel

theorem bound_7_43 : finiteBound 7 43 < 2 := by decide +kernel

theorem bound_7_47 : finiteBound 7 47 < 2 := by decide +kernel

theorem bound_7_53 : finiteBound 7 53 < 2 := by decide +kernel

theorem bound_7_59 : finiteBound 7 59 < 2 := by decide +kernel

theorem bound_7_61 : finiteBound 7 61 < 2 := by decide +kernel

theorem bound_11_13 : finiteBound 11 13 < 2 := by decide +kernel

theorem bound_11_17 : finiteBound 11 17 < 2 := by decide +kernel

theorem bound_11_19 : finiteBound 11 19 < 2 := by decide +kernel

theorem bound_11_23 : finiteBound 11 23 < 2 := by decide +kernel

theorem bound_11_29 : finiteBound 11 29 < 2 := by decide +kernel

theorem bound_11_31 : finiteBound 11 31 < 2 := by decide +kernel

theorem bound_11_37 : finiteBound 11 37 < 2 := by decide +kernel

theorem bound_11_41 : finiteBound 11 41 < 2 := by decide +kernel

theorem bound_11_43 : finiteBound 11 43 < 2 := by decide +kernel

theorem bound_11_47 : finiteBound 11 47 < 2 := by decide +kernel

theorem bound_11_53 : finiteBound 11 53 < 2 := by decide +kernel

theorem bound_11_59 : finiteBound 11 59 < 2 := by decide +kernel

theorem bound_11_61 : finiteBound 11 61 < 2 := by decide +kernel

theorem bound_13_17 : finiteBound 13 17 < 2 := by decide +kernel

theorem bound_13_19 : finiteBound 13 19 < 2 := by decide +kernel

theorem bound_13_23 : finiteBound 13 23 < 2 := by decide +kernel

theorem bound_13_29 : finiteBound 13 29 < 2 := by decide +kernel

theorem bound_13_31 : finiteBound 13 31 < 2 := by decide +kernel

theorem bound_13_37 : finiteBound 13 37 < 2 := by decide +kernel

theorem bound_13_41 : finiteBound 13 41 < 2 := by decide +kernel

theorem bound_13_43 : finiteBound 13 43 < 2 := by decide +kernel

theorem bound_13_47 : finiteBound 13 47 < 2 := by decide +kernel

theorem bound_13_53 : finiteBound 13 53 < 2 := by decide +kernel

theorem bound_13_59 : finiteBound 13 59 < 2 := by decide +kernel

theorem bound_13_61 : finiteBound 13 61 < 2 := by decide +kernel

theorem bound_17_19 : finiteBound 17 19 < 2 := by decide +kernel

theorem bound_17_23 : finiteBound 17 23 < 2 := by decide +kernel

theorem bound_17_29 : finiteBound 17 29 < 2 := by decide +kernel

theorem bound_17_31 : finiteBound 17 31 < 2 := by decide +kernel

theorem bound_17_37 : finiteBound 17 37 < 2 := by decide +kernel

theorem bound_17_41 : finiteBound 17 41 < 2 := by decide +kernel

theorem bound_17_43 : finiteBound 17 43 < 2 := by decide +kernel

theorem bound_17_47 : finiteBound 17 47 < 2 := by decide +kernel

theorem bound_17_53 : finiteBound 17 53 < 2 := by decide +kernel

theorem bound_17_59 : finiteBound 17 59 < 2 := by decide +kernel

theorem bound_17_61 : finiteBound 17 61 < 2 := by decide +kernel

theorem bound_19_23 : finiteBound 19 23 < 2 := by decide +kernel

theorem bound_19_29 : finiteBound 19 29 < 2 := by decide +kernel

theorem bound_19_31 : finiteBound 19 31 < 2 := by decide +kernel

theorem bound_19_37 : finiteBound 19 37 < 2 := by decide +kernel

theorem bound_19_41 : finiteBound 19 41 < 2 := by decide +kernel

theorem bound_19_43 : finiteBound 19 43 < 2 := by decide +kernel

theorem bound_19_47 : finiteBound 19 47 < 2 := by decide +kernel

theorem bound_19_53 : finiteBound 19 53 < 2 := by decide +kernel

theorem bound_19_59 : finiteBound 19 59 < 2 := by decide +kernel

theorem bound_19_61 : finiteBound 19 61 < 2 := by decide +kernel

theorem bound_23_29 : finiteBound 23 29 < 2 := by decide +kernel

theorem bound_23_31 : finiteBound 23 31 < 2 := by decide +kernel

theorem bound_23_37 : finiteBound 23 37 < 2 := by decide +kernel

theorem bound_23_41 : finiteBound 23 41 < 2 := by decide +kernel

theorem bound_23_43 : finiteBound 23 43 < 2 := by decide +kernel

theorem bound_23_47 : finiteBound 23 47 < 2 := by decide +kernel

theorem bound_23_53 : finiteBound 23 53 < 2 := by decide +kernel

theorem bound_23_59 : finiteBound 23 59 < 2 := by decide +kernel

theorem bound_23_61 : finiteBound 23 61 < 2 := by decide +kernel

theorem bound_29_31 : finiteBound 29 31 < 2 := by decide +kernel

theorem bound_29_37 : finiteBound 29 37 < 2 := by decide +kernel

theorem bound_29_41 : finiteBound 29 41 < 2 := by decide +kernel

theorem bound_29_43 : finiteBound 29 43 < 2 := by decide +kernel

theorem bound_29_47 : finiteBound 29 47 < 2 := by decide +kernel

theorem bound_29_53 : finiteBound 29 53 < 2 := by decide +kernel

theorem bound_29_59 : finiteBound 29 59 < 2 := by decide +kernel

theorem bound_29_61 : finiteBound 29 61 < 2 := by decide +kernel

theorem bound_31_37 : finiteBound 31 37 < 2 := by decide +kernel

theorem bound_31_41 : finiteBound 31 41 < 2 := by decide +kernel

theorem bound_31_43 : finiteBound 31 43 < 2 := by decide +kernel

theorem bound_31_47 : finiteBound 31 47 < 2 := by decide +kernel

theorem bound_31_53 : finiteBound 31 53 < 2 := by decide +kernel

theorem bound_31_59 : finiteBound 31 59 < 2 := by decide +kernel

theorem bound_31_61 : finiteBound 31 61 < 2 := by decide +kernel

theorem bound_37_41 : finiteBound 37 41 < 2 := by decide +kernel

theorem bound_37_43 : finiteBound 37 43 < 2 := by decide +kernel

theorem bound_37_47 : finiteBound 37 47 < 2 := by decide +kernel

theorem bound_37_53 : finiteBound 37 53 < 2 := by decide +kernel

theorem bound_37_59 : finiteBound 37 59 < 2 := by decide +kernel

theorem bound_37_61 : finiteBound 37 61 < 2 := by decide +kernel

theorem bound_41_43 : finiteBound 41 43 < 2 := by decide +kernel

theorem bound_41_47 : finiteBound 41 47 < 2 := by decide +kernel

theorem bound_41_53 : finiteBound 41 53 < 2 := by decide +kernel

theorem bound_41_59 : finiteBound 41 59 < 2 := by decide +kernel

theorem bound_41_61 : finiteBound 41 61 < 2 := by decide +kernel

theorem bound_43_47 : finiteBound 43 47 < 2 := by decide +kernel

theorem bound_43_53 : finiteBound 43 53 < 2 := by decide +kernel

theorem bound_43_59 : finiteBound 43 59 < 2 := by decide +kernel

theorem bound_43_61 : finiteBound 43 61 < 2 := by decide +kernel

theorem bound_47_53 : finiteBound 47 53 < 2 := by decide +kernel

theorem bound_47_59 : finiteBound 47 59 < 2 := by decide +kernel

theorem bound_47_61 : finiteBound 47 61 < 2 := by decide +kernel

theorem bound_53_59 : finiteBound 53 59 < 2 := by decide +kernel

theorem bound_53_61 : finiteBound 53 61 < 2 := by decide +kernel

theorem bound_59_61 : finiteBound 59 61 < 2 := by decide +kernel

theorem bound_61_61 : finiteBound 61 61 < 2 := by decide +kernel

theorem clipped_cases (r : ℕ) (hp : r.Prime) (hr : 7 ≤ r) : min r 61 ∈ ([7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ) := by
  by_cases h : 61 ≤ r
  · simp [min_eq_right h]
  · rw [min_eq_left (by omega : r ≤ 61)]
    interval_cases r <;> first | decide | norm_num at hp

theorem finite_cases (r z : ℕ) (rp : r.Prime) (zp : z.Prime) (hr : 7 ≤ r) (hz : r < z) :
    finiteBound (min r 61) (min z 61) < 2 := by
  generalize hR : min r 61 = R
  generalize hZ : min z 61 = Z
  have order : R < Z ∨ R = 61 ∧ Z = 61 := by omega
  have xs := clipped_cases r rp hr
  have ys := clipped_cases z zp (by omega)
  rw [hR] at xs
  rw [hZ] at ys
  simp only [List.mem_cons,List.not_mem_nil,or_false] at xs ys
  rcases xs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases ys with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | first | assumption | solve_by_elim only [bound_7_11,bound_7_13,bound_7_17,bound_7_19,bound_7_23,bound_7_29,bound_7_31,bound_7_37,bound_7_41,bound_7_43,bound_7_47,bound_7_53,bound_7_59,bound_7_61,bound_11_13,bound_11_17,bound_11_19,bound_11_23,bound_11_29,bound_11_31,bound_11_37,bound_11_41,bound_11_43,bound_11_47,bound_11_53,bound_11_59,bound_11_61,bound_13_17,bound_13_19,bound_13_23,bound_13_29,bound_13_31,bound_13_37,bound_13_41,bound_13_43,bound_13_47,bound_13_53,bound_13_59,bound_13_61,bound_17_19,bound_17_23,bound_17_29,bound_17_31,bound_17_37,bound_17_41,bound_17_43,bound_17_47,bound_17_53,bound_17_59,bound_17_61,bound_19_23,bound_19_29,bound_19_31,bound_19_37,bound_19_41,bound_19_43,bound_19_47,bound_19_53,bound_19_59,bound_19_61,bound_23_29,bound_23_31,bound_23_37,bound_23_41,bound_23_43,bound_23_47,bound_23_53,bound_23_59,bound_23_61,bound_29_31,bound_29_37,bound_29_41,bound_29_43,bound_29_47,bound_29_53,bound_29_59,bound_29_61,bound_31_37,bound_31_41,bound_31_43,bound_31_47,bound_31_53,bound_31_59,bound_31_61,bound_37_41,bound_37_43,bound_37_47,bound_37_53,bound_37_59,bound_37_61,bound_41_43,bound_41_47,bound_41_53,bound_41_59,bound_41_61,bound_43_47,bound_43_53,bound_43_59,bound_43_61,bound_47_53,bound_47_59,bound_47_61,bound_53_59,bound_53_61,bound_59_61,bound_61_61]


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)
end
end


theorem mass_large {R Z i j k : ℕ} (hr : 7 ≤ R) (hz : 7 ≤ Z)
    (h : (R=61 ∧ 0<j) ∨ (Z=61 ∧ 0<k) ∨ 3000<2^(i+1)*R^j*Z^k-1) :
    4 ≤ 2^(i+1)*R^j*Z^k := by
  have hi : 2 ≤ 2^(i+1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ i+1))
  have jp : 1≤R^j := Nat.one_le_pow _ _ (by omega)
  have kp : 1≤Z^k := Nat.one_le_pow _ _ (by omega)
  rcases h with ⟨_,hj⟩ | ⟨_,hk⟩ | hb
  · have hR : 7≤R^j := hr.trans (by simpa using Nat.pow_le_pow_right (show 0<R by omega) hj)
    exact le_trans (by decide : 4≤2*7*1) (Nat.mul_le_mul (Nat.mul_le_mul hi hR) kp)
  · have hZ : 7≤Z^k := hz.trans (by simpa using Nat.pow_le_pow_right (show 0<Z by omega) hk)
    exact le_trans (by decide : 4≤2*1*7) (Nat.mul_le_mul (Nat.mul_le_mul hi jp) hZ)
  · omega

theorem one_le_cap (R Z : ℕ) (hr : 7 ≤ R) (hz : 7 ≤ Z) (t : ℕ×ℕ×ℕ) : 1≤cap R Z t := by
  rcases t with ⟨i,j,k⟩
  simp only [cap]
  split
  next h =>
    have big := mass_large hr hz h
    have b : (4:ℚ) ≤ (2^(i+1)*R^j*Z^k : ℕ) := by exact_mod_cast big
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  split
  next h =>
    have pos : (0:ℚ) ≤ 1/((2^(i+1)*R^j*Z^k-1:ℕ):ℚ) := by positivity
    linarith [(weight_bounds h.1).1]
  exact le_rfl

theorem cap_root {p r z : ℕ} (hr : 7 ≤ r) (hz : r<z) (pp : p.Prime) (hp : 7 ≤ p)
    (hm : p%6=1) (hf : p%5≠4) (nr : p≠r) (nz : p≠z) (t : ℕ×ℕ×ℕ)
    (form : p+1=2^(t.1+1)*r^t.2.1*z^t.2.2) : weight p ≤ cap (min r 61) (min z 61) t := by
  rcases t with ⟨i,j,k⟩
  dsimp only at form
  let R := min r 61
  let Z := min z 61
  let m := 2^(i+1)*R^j*Z^k
  have rlo : 7≤R := by dsimp [R]; omega
  have zlo : 7≤Z := by dsimp [Z]; omega
  have le : m≤p+1 := by rw [form]; dsimp [m,R,Z]; gcongr <;> omega
  have ep := eligible_of_prime pp hp hm hf
  change weight p ≤ if (R=61 ∧ 0<j) ∨ (Z=61 ∧ 0<k) ∨ 3000 < m-1 then (m:ℚ)/((m:ℚ)-2)
    else if eligible (m-1) ∧ (R=61 ∨ m-1≠R) ∧ (Z=61 ∨ m-1≠Z) then weight (m-1) else 1
  split
  next h =>
    have big : 4 ≤ m := mass_large rlo zlo h
    have anti := B_anti (a:=m-1) (b:=p) (by omega) (by omega)
    apply (weight_bounds ep).2.trans (anti.trans ?_)
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    apply le_of_eq
    congr 1 <;> ring
  next h =>
    have eqr : R^j = r^j := by
      by_cases e : j=0
      · simp [e]
      · have : r<61 := by dsimp [R] at h; omega
        simp [R,min_eq_left this.le]
    have eqz : Z^k = z^k := by
      by_cases e : k=0
      · simp [e]
      · have : z<61 := by dsimp [Z] at h; omega
        simp [Z,min_eq_left this.le]
    have eqm : m=p+1 := by dsimp [m]; rw [eqr,eqz,←form]
    have eqp : m-1=p := by omega
    rw [eqp,if_pos ⟨ep,by dsimp [R]; omega,by dsimp [Z]; omega⟩]

theorem tail_root {p r z : ℕ} (hr : 7 ≤ r) (hz : r<z) (hp : 7≤p) (el : eligible p)
    (t : ℕ×ℕ×ℕ) (h : p+1=2^(t.1+1)*r^t.2.1*z^t.2.2) :
    weight p ≤ 1+2*((1/2:ℚ)^t.1*(1/7:ℚ)^t.2.1*(1/7:ℚ)^t.2.2) := by
  rcases t with ⟨i,j,k⟩
  dsimp only at *
  have pq : (7:ℚ)≤p := by exact_mod_cast hp
  have qr : (7:ℚ)≤r := by exact_mod_cast hr
  have qz : (7:ℚ)≤z := by exact_mod_cast (show 7≤z by omega)
  have hh : (p:ℚ)+1=2^(i+1)*(r:ℚ)^j*(z:ℚ)^k := by exact_mod_cast h
  calc
    weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := (weight_bounds el).2
    _ ≤ 1+4/((p:ℚ)+1) := by
      field_simp [(show (0:ℚ)<p-1 by linarith),(show (0:ℚ)<p+1 by linarith)]
      nlinarith
    _ ≤ 1+4/((2:ℚ)^(i+1)*7^j*7^k) := by rw [hh]; gcongr
    _ = _ := by rw [pow_succ]; simp only [div_pow,one_pow]; ring


open Finset

theorem roots_bound {r z : ℕ} (hr : 7 ≤ r) (hz : r < z) (L : Finset ℕ)
    (roots : ∀ p∈L, p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p≠r ∧ p≠z ∧
      ∃ i j k : ℕ, p+1=2^(i+1)*r^j*z^k) :
    (∏ p∈L,weight p) ≤ (∏ t∈box,cap (min r 61) (min z 61) t)/(1-tailMass) := by
  classical
  let M := fun t : ℕ×ℕ×ℕ => 2^(t.1+1)*r^t.2.1*z^t.2.2
  have ex : ∀ p, ∃ t : ℕ×ℕ×ℕ, p∈L → p+1=M t := by
    intro p
    by_cases h : p∈L
    · obtain ⟨i,j,k,e⟩ := (roots p h).2.2.2.2.2.2
      exact ⟨(i,j,k),fun _ => e⟩
    · exact ⟨(0,0,0),fun hh => (h hh).elim⟩
  choose g form using ex
  let T := L.image g
  let inside := T.filter (fun t => t∈box)
  let outside := T.filter (fun t => t∉box)
  let w := fun t => weight (M t-1)
  let C := cap (min r 61) (min z 61)
  let x := fun t : ℕ×ℕ×ℕ => 2*((1/2:ℚ)^t.1*(1/7:ℚ)^t.2.1*(1/7:ℚ)^t.2.2)
  have copy {p} (hp : p∈L) : M (g p)-1=p := by have := form p hp; omega
  have bij : (∏ p∈L, weight p) = ∏ t∈T, w t := by
    dsimp only [T]
    rw [Finset.prod_image (by
      intro p hp q hq e
      have h := form p hp
      rw [e,←form q hq] at h
      omega)]
    exact Finset.prod_congr rfl (fun p hp => by simp [w,copy hp])
  have tab {t} (ht : t∈T) : 0≤w t ∧ w t≤C t ∧ w t≤1+x t := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨pp,pb,pm,pf,pr,pz,_⟩ := roots p hp
    have el := eligible_of_prime pp pb pm pf
    simp only [w,copy hp]
    refine ⟨le_trans (by positivity : 0≤1+1/(p:ℚ)) (weight_bounds el).1,?_,?_⟩
    · exact cap_root hr hz pp pb pm pf pr pz (g p) (form p hp)
    · exact tail_root hr hz pb el (g p) (form p hp)
  have cpos (t) : 1≤C t := one_le_cap _ _ (by omega) (by omega) t
  have ib : (∏ t∈inside,w t) ≤ ∏ t∈box,C t := by
    calc
      _ ≤ ∏ t∈inside,C t := Finset.prod_le_prod (fun t ht => (tab (mem_filter.mp ht).1).1)
        (fun t ht => (tab (mem_filter.mp ht).1).2.1)
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (fun t ht => (mem_filter.mp ht).2)
        (fun t _ => zero_le_one.trans (cpos t)) (fun t _ _ => cpos t)
  have om := outside_sum outside (by
    intro t ht
    have hh := (mem_filter.mp ht).2
    simp only [box,Finset.mem_product,Finset.mem_range,not_and_or,not_lt] at hh
    tauto)
  have sm : ∑ t∈outside,x t ≤ tailMass := by
    dsimp [x,tailMass]
    rw [← Finset.mul_sum]
    linarith
  have ob : (∏ t∈outside,w t) ≤ 1/(1-tailMass) := by
    calc
      _ ≤ ∏ t∈outside,(1+x t) := Finset.prod_le_prod (fun t ht => (tab (mem_filter.mp ht).1).1)
        (fun t ht => (tab (mem_filter.mp ht).1).2.2)
      _ ≤ _ := prod_bound_by_sum outside x (fun _ _ => by dsimp [x]; positivity) sm (by norm_num [tailMass])
  rw [bij,← Finset.prod_filter_mul_prod_filter_not T (fun t => t∈box) w]
  have hprod := mul_le_mul ib ob
    (Finset.prod_nonneg (fun t ht => (tab (mem_filter.mp ht).1).1))
    (Finset.prod_nonneg (fun t _ => zero_le_one.trans (cpos t)))
  simpa only [one_div,div_eq_mul_inv,one_mul] using hprod

theorem certificate_bound {r z : ℕ} (rp : r.Prime) (zp : z.Prime) (hr : 7≤r) (hz : r<z)
    (L : Finset ℕ) (roots : ∀ p∈L, p.Prime ∧ 7≤p ∧ p%6=1 ∧ p%5≠4 ∧ p≠r ∧ p≠z ∧
      ∃ i j k : ℕ, p+1=2^(i+1)*r^j*z^k) :
    (1+(1:ℚ)/2^7)*(4/3)*(1+1/(r:ℚ)^2)*(1+1/(z:ℚ)^2)*(∏ p∈L,weight p) < 2 := by
  have rb := roots_bound hr hz L roots
  have fb := finite_cases r z rp zp hr hz
  let R := min r 61
  let Z := min z 61
  have rg : (0:ℚ)<R := by exact_mod_cast (show 0<R by dsimp [R]; omega)
  have zg : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by dsimp [Z]; omega)
  have rr : (R:ℚ)≤r := by exact_mod_cast min_le_left r 61
  have zz : (Z:ℚ)≤z := by exact_mod_cast min_le_left z 61
  have wr : 1+1/(r:ℚ)^2 ≤ 1+1/(R:ℚ)^2 := by gcongr
  have wz : 1+1/(z:ℚ)^2 ≤ 1+1/(Z:ℚ)^2 := by gcongr
  have lp : 0≤∏ p∈L,weight p := Finset.prod_nonneg fun p hp => by
    obtain ⟨pp,pb,pm,pf,_⟩ := roots p hp
    exact le_trans (by positivity : 0≤1+1/(p:ℚ)) (weight_bounds (eligible_of_prime pp pb pm pf)).1
  apply lt_of_le_of_lt _ fb
  unfold finiteBound
  change _ ≤ (1+(1:ℚ)/2^7)*(4/3)*(1+1/(R:ℚ)^2)*(1+1/(Z:ℚ)^2)*
    (∏ t∈box,cap R Z t)/(1-tailMass)
  rw [mul_div_assoc]
  gcongr


end NoFive

theorem NoFive.verified_weights : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1.H1 := by
  refine ⟨NoFive.weight,?_,(fun c p => @NoFive.weight_step c p),?_⟩
  · intro p pp h7 h6 h5
    exact (NoFive.weight_bounds (NoFive.eligible_of_prime pp h7 h6 h5)).1
  · intro r z rp zp hr hz L roots
    exact NoFive.certificate_bound rp zp hr hz L roots

/-- With odd binary exponent, the residue condition follows from the unique
factor of three. This conclusion applies to both odd residue branches. -/
theorem NoFive.no_two_odd {n r z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (odd : padicValNat 2 n % 2=1) (nf : ¬5∣n)
    (hr : 7≤r) (hz : r<z) (hs : ∀ q, q ∈ ({r,z}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n) : False :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1.excludes_two NoFive.verified_weights hn h3 hr hz nf hs
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd hn hs h3 odd).2.1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1.H1 := NoFive.verified_weights
