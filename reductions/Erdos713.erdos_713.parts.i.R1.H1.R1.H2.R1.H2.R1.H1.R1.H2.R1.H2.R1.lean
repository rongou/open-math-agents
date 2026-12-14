import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! A uniform ordinary-graph bound from oriented books and a bipartite cut. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, (cycleGraph 6).Free G →
    ∀ {t : ℕ}, 4≤t →
    2*(90856/100000:ℝ)*(1-1/(t:ℝ))*G.edgeFinset.card ≤
      (1+90856/100000-7937/10000)*(n:ℝ)^(4/3:ℝ)+(8*t+4)*n

def H2 : Prop :=
  let C := 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ)
  let cost := fun n : ℕ => (n : ℝ) ^ (4/3 : ℝ)
  let weight := fun n : ℕ => 1 + Real.log ((n : ℝ) + 1)
  ∀ a : ℝ, C < a → a ≤ 55743/90856 → ∃ b : ℝ, 0 < b ∧ 2*(1-(1/2:ℝ)^(1/3:ℝ))*b < 2*a-1 ∧
    ∃ t z : ℝ, 0<t ∧ 1+2*t^3+t*(61141/100000)*z < 6*a*t^2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (cycleGraph 6).Free G → G.edgeFinset.card = extremalNumber n (cycleGraph 6) →
    (∀ S : Finset (Fin n),
      (((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) / cost S.card) * weight S.card ≤
        ((G.edgeFinset.card : ℝ) / cost n) * weight n) →
    (∀ h : Fin n → ℕ,
      let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
      let Z := fun v => Finset.univ.filter (fun z => z ≠ v ∧ h v < c v z)
      b*cost n < (∑ v, (h v:ℝ)) +
        ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ)) →
    2*b^2*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) →
    z*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) →
    (G.edgeFinset.card : ℝ) ≤ a * cost n

theorem absolute (finite_bound : H1) {a : ℝ} (ha : 55743/90856 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (cycleGraph 6).Free G →
      (G.edgeFinset.card:ℝ) ≤ a*(n:ℝ)^(4/3:ℝ) := by
  classical
  let h : ℝ := 2*(90856/100000)
  let b : ℝ := 1+90856/100000-7937/10000
  have gap : 0<h*a-b := by dsimp only [h,b]; linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (max 4 (h*a/(h*a-b)))
  have nt : 4≤t := by
    have r : (4:ℝ)<t := lt_of_le_of_lt (le_max_left _ _) ht
    exact_mod_cast r.le
  have tp : 0<(t:ℝ) := by exact_mod_cast (by omega : 0<t)
  let k := h*(1-1/(t:ℝ))
  have kt : k*t=h*((t:ℝ)-1) := by dsimp only [k]; field_simp
  have kg : 0<k*a-b := by
    have j := (div_lt_iff₀ gap).1 (lt_of_le_of_lt (le_max_right _ _) ht)
    apply pos_of_mul_pos_left (b:= (t:ℝ)) _ tp.le
    linear_combination j - a*kt
  have kp : 0<k := by
    dsimp only [k,h]
    have one : (1:ℝ)<t := by exact_mod_cast (by omega : 1<t)
    have h := (div_lt_one tp).2 one
    positivity
  have tow : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tow.eventually_gt_atTop ((8*t+4)/(k*a-b)),eventually_ge_atTop (1:ℕ)] with n large nn
  intro G hf
  have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have eq : (n:ℝ)^(4/3:ℝ) = n*(n:ℝ)^(1/3:ℝ) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add pos,Real.rpow_one]
  have e := mul_lt_mul_of_pos_left ((div_lt_iff₀ kg).1 large) pos
  have bound := finite_bound hf nt
  change k*G.edgeFinset.card ≤ b*(n:ℝ)^(4/3:ℝ)+(8*t+4)*n at bound
  rw [eq] at bound ⊢
  by_contra! high
  have high' := mul_lt_mul_of_pos_left high kp
  have contra : (0:ℝ)<0 := by linear_combination e + high' + bound
  exact (lt_irrefl 0) contra

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by

  intro fin local_upper a ha
  by_cases small : a≤55743/90856
  · exact local_upper a ha small
  have big := lt_of_not_ge small
  refine ⟨1/100,by norm_num,?_,1,0,by norm_num,?_,?_⟩
  · have pos : 0≤(1/2:ℝ)^(1/3:ℝ) := Real.rpow_nonneg (by norm_num) _
    linarith only [big,pos]
  · linarith only [big]
  filter_upwards [absolute fin big] with n h
  intro G hf _ _ _ _ _
  exact h G hf

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
