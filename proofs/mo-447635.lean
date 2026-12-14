/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit d2b01d66be35ae0d88bc449e3e9bcea988681b8d).
Proof from @bufoproover (PR #195204, commit 6633f391451c1eb8f12f16a8b5f0d1be3d3fbb93).
Source: https://github.com/lefttosolve2/open-math-agents/blob/6633f391451c1eb8f12f16a8b5f0d1be3d3fbb93/proofs/mo-447635.lean
Changes: added source attribution, normalized line endings, and updated deprecated or redundant tactics and unused section variables.
-/

import OMAStatements.S_mo_447635

namespace CycRed
noncomputable section
open Filter Topology
abbrev Mat (I : Type) := Matrix I I ℝ
abbrev T (I : Type) := I → I → I → ℝ
abbrev Fam (I J : Type) := I → Mat J
abbrev O (J : Type) := Option J
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
def tr3 (A B C : Mat J) := Matrix.trace (A * B * C)
lemma cyc (A B C : Mat J) : tr3 A B C = tr3 B C A := (Matrix.trace_mul_cycle B C A).symm
def ten (A B C : Fam I J) : T I := fun i j k => tr3 (A i) (B j) (C k)
def lin (A H : Fam I J) : T I := ten H A A + ten A H A + ten A A H
abbrev remd (A H : Fam I J) := ten H H A + ten H A H + ten A H H + ten H H H
abbrev cub (A : Fam I J) := ten A A A
abbrev Alt (x : T I) := ∀ i j k, x i j k = -x i k j
abbrev Cyclic (x : T I) := ∀ i j k, x i j k = x j k i
abbrev Skew (A : Fam I J) := ∀ i, (A i).transpose = -A i
lemma rev (A B C : Mat J) (ha : A.transpose = -A) (hb : B.transpose = -B) (hc : C.transpose = -C) : tr3 A B C = -tr3 A C B := by
  unfold tr3; rw [← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_mul,ha,hb,hc]; simp [← Matrix.mul_assoc,Matrix.trace_mul_cycle C B A]
omit [Fintype I] in
lemma remSym (A H : Fam I J) : Cyclic (remd A H) := by
  intro i j k; simp only [remd,ten,Pi.add_apply]; rw [cyc (H i) (H j) (A k),cyc (H i) (A j) (H k),cyc (A i) (H j) (H k),cyc (H i) (H j) (H k)]; ring
omit [Fintype I] in
lemma remAlt (A H : Fam I J) (ha : Skew A) (hh : Skew H) : Alt (remd A H) := by
  intro i j k; simp only [remd,ten,Pi.add_apply]
  rw [rev (H i) (H j) (A k) (hh i) (hh j) (ha k),rev (H i) (A j) (H k) (hh i) (ha j) (hh k),rev (A i) (H j) (H k) (ha i) (hh j) (hh k),rev (H i) (H j) (H k) (hh i) (hh j) (hh k)]; ring
omit [Fintype I] in
lemma expand (A H : Fam I J) : cub (A+H) = cub A + lin A H + remd A H := by ext i j k; simp [cub,ten,tr3,lin,remd,add_mul,mul_add]; ring

lemma nearAux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : E → E)
    (hc : ContDiff ℝ 1 f) (hf : ∀ x, HasDerivAt (fun t : ℝ => f (t • x)) x 0) : Set.range f ∈ 𝓝 (f 0) := by
  have hd := hc.contDiffAt.hasStrictFDerivAt (x := (0 : E)) (by norm_num)
  have hi : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ E := by
    ext x
    have hh : HasFDerivAt f (fderiv ℝ f 0) (id (0 : ℝ) • x) := by simpa using hd.hasFDerivAt
    have h := hh.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const x)
    simpa using h.unique (hf x)
  rw [hi] at hd
  rw [← hd.map_nhds_eq_of_surj (by simp)]; exact Filter.range_mem_map
lemma trSmall (A : Fam I J) (P : T I → Fam I J)
    (hc : ∀ i j k, ContDiff ℝ 1 (fun x => P x i j k)) (hs : ∀ (t : ℝ) x, P (t • x) = t • P x) :
    Set.range (fun x => x + remd A (P x)) ∈ 𝓝 (0 : T I) := by
  let f := fun x => x + remd A (P x)
  have h0 : P 0 = 0 := by simpa using hs 0 (0 : T I)
  have hf0 : f 0 = 0 := by ext; simp [f,remd,ten,tr3,h0]
  change Set.range f ∈ _
  rw [← hf0]; apply nearAux
  · apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j; apply contDiff_pi.mpr; intro k
    simp only [f,remd,Pi.add_apply,ten,tr3,Matrix.trace,Matrix.diag,Matrix.mul_apply]; fun_prop
  · intro x
    let y := ten (P x) (P x) A + ten (P x) A (P x) + ten A (P x) (P x)
    let z := ten (P x) (P x) (P x)
    have he (t : ℝ) : f (t • x) = t • x + t^2 • y + t^3 • z := by
      ext i j k; simp [f,remd,y,z,hs,ten,tr3,Matrix.smul_mul,Matrix.mul_smul,smul_eq_mul]; ring
    simp_rw [he]
    have h := (((hasDerivAt_id (0:ℝ)).smul_const x).add (((hasDerivAt_id (0:ℝ)).pow 2).smul_const y)).add (((hasDerivAt_id (0:ℝ)).pow 3).smul_const z)
    simpa [Pi.add_def] using h
omit [Fintype I] in
lemma chart (b : Bool) (A : Fam I J) (P : T I → Fam I J) (hS : b=true → Skew A ∧ ∀ x, Skew (P x))
    (hL : ∀ x, Cyclic x → (b=true → Alt x) → lin A (P x) = x)
    (hN : Set.range (fun x => x+remd A (P x)) ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (cub A), Cyclic y → (b=true → Alt y) → ∃ B : Fam I J, cub B = y := by
  have ht : Tendsto (fun y : T I => y - cub A) (𝓝 (cub A)) (𝓝 0) := by simpa using ((show Continuous (fun y : T I => y - cub A) by fun_prop).continuousAt (x := cub A)).tendsto
  filter_upwards [ht hN] with y hy
  obtain ⟨x,hx⟩ := hy; change x+remd A (P x)=y-cub A at hx
  intro hc ha
  have he (i j k : I) : x i j k + remd A (P x) i j k = y i j k - cub A i j k := congrFun (congrFun (congrFun hx i) j) k
  have hcy : Cyclic x := by
    intro i j k; linarith only [he i j k,he j k i,remSym A (P x) i j k,hc i j k,show cub A i j k = cub A j k i from cyc ..]
  have hal : b=true → Alt x := by
    intro hb i j k; obtain ⟨hA,hP⟩ := hS hb
    linarith only [he i j k,he i k j,remAlt A (P x) hA (hP x) i j k,ha hb i j k,show cub A i j k = -cub A i k j from rev _ _ _ (hA _) (hA _) (hA _)]
  exact ⟨A+P x, by rw [expand,hL x hcy hal,add_assoc,hx]; abel⟩

section
variable [DecidableEq J]
def blk (a : ℝ) (M : Mat J) : Mat (O J)
  | none, none => a
  | some i, some j => M i j
  | _, _ => 0
def star (e : ℝ) (i : J) : Mat (O J)
  | none, some j => if i = j then 1 else 0
  | some j, none => if i = j then e else 0
  | _, _ => 0
def base (c e : ℝ) : Fam (O J) (O J)
  | none => blk c ((-c) • 1)
  | some i => star e i
omit [DecidableEq J] in
lemma hBB (a b c : ℝ) (P Q R : Mat J) : tr3 (blk a P) (blk b Q) (blk c R) = a*b*c + tr3 P Q R := by simp [tr3,blk,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_option]
lemma hBX (a b e : ℝ) (P Q : Mat J) (i : J) : tr3 (blk a P) (blk b Q) (star e i) = 0 := by simp [tr3,blk,star,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_option]
lemma hBXX (a e : ℝ) (P : Mat J) (i j : J) : tr3 (blk a P) (star e i) (star e j) = e * ((if i=j then a else 0) + P j i) := by
  simp [tr3,blk,star,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_option,mul_ite,ite_mul]
  split_ifs <;> first | contradiction | (exfalso; solve_by_elim [Eq.symm]) | ring
lemma hXXX (e : ℝ) (i j k : J) : tr3 (star e i) (star e j) (star e k) = 0 := by simp [tr3,star,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_option]
lemma hBB0 (a c e : ℝ) (P : Mat J) : tr3 (blk a P) (base c e none) (base c e none) = c^2*(a+P.trace) := by rw [base,hBB]; simp [tr3]; ring
lemma hBase (c e : ℝ) (i j k : O J) : tr3 (base c e i) (base c e j) (base c e k) = if i=none ∧ j=none ∧ k=none then (1-Fintype.card J : ℝ)*c^3 else 0 := by
  cases i <;> cases j <;> cases k <;> simp only [base,Option.some_ne_none,false_and,and_false,true_and,ite_false,ite_true]
  · rw [hBB]; simp [tr3]; ring
  · exact hBX ..
  · rw [← cyc]; exact hBX ..
  · rw [hBXX]; simp [Matrix.one_apply,eq_comm]; split_ifs <;> simp
  · rw [cyc]; exact hBX ..
  · rw [cyc,hBXX]; simp [Matrix.one_apply,eq_comm]; split_ifs <;> simp
  · rw [← cyc,hBXX]; simp [Matrix.one_apply,eq_comm]; split_ifs <;> simp
  · exact hXXX ..
def valB (b : Bool) (x : T (O J)) (i : O J) (j k : J) := (if b then -(x i (some j) (some k) - x i (some k) (some j))/2 else x i (some j) (some k)) / (if i=none then 1 else 3)
def valA (x : T (O J)) (i : O J) := x i none none / (if i=none then 3 else 1)
def sc (b : Bool) (x : T (O J)) (i : O J) := if b then 0 else (valA x i - ∑ j, valB b x i j j)/(1-Fintype.card J : ℝ)
def pert (b : Bool) (x : T (O J)) (i : O J) := blk (sc b x i) (Matrix.of fun k j => valB b x i j k - (if j=k then sc b x i else 0))
abbrev ctr (b : Bool) : ℝ := if b then 0 else 1
abbrev sgn (b : Bool) : ℝ := if b then -1 else 1
abbrev bas (b : Bool) : Fam (O J) (O J) := base (ctr b) (sgn b)
def slot (x : T (O J)) (i : O J) : O J → O J → ℝ
  | none,none => valA x i
  | some j,some k => x i (some j) (some k) / (if i=none then 1 else 3)
  | _,_ => 0
lemma calcSlot (b : Bool) (hd : (1-Fintype.card J : ℝ) ≠ 0) (x : T (O J)) (ha : b=true → Alt x) (i j k : O J) : tr3 (pert b x i) (bas b j) (bas b k) = slot x i j k := by
  cases j with
  | none => cases k with
    | none =>
      rw [pert,hBB0]; simp only [Matrix.trace,Matrix.diag,Matrix.of_apply,if_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slot]
      cases b
      · simp only [ctr,Bool.false_eq_true,if_false,one_pow,one_mul,sc]; field_simp [hd]; ring
      · have h := ha rfl i none none
        have hh : x i none none = 0 := by linarith
        simp [ctr,valA,hh]
    | some k => exact hBX ..
  | some j => cases k with
    | none => rw [← cyc]; exact hBX ..
    | some k =>
      rw [pert]; simp only [bas,base,hBXX,Matrix.of_apply,slot]
      cases b
      · simp [sgn,valB]
      · have hh := ha rfl i (some k) (some j); simp [sgn,valB,hh]; ring
lemma pertSm (b : Bool) (t : ℝ) (x : T (O J)) : pert b (t • x) = t • pert b x := by
  have h (i : O J) (j k : J) : valB b (t • x) i j k = t*valB b x i j k := by cases b <;> simp [valB,smul_eq_mul] <;> ring
  have hs (i : O J) : sc b (t • x) i = t*sc b x i := by cases b <;> simp [sc,valA,h,← Finset.mul_sum,smul_eq_mul]; ring
  ext i j k; cases j <;> cases k <;> simp [pert,blk,hs,h,smul_eq_mul]; split_ifs <;> ring
lemma pertC (b : Bool) (i j k : O J) : ContDiff ℝ 1 (fun x => pert b x i j k) := by
  cases j <;> cases k <;> simp only [pert,blk,Matrix.of_apply,sc,valB,valA] <;> (try split_ifs) <;> (try simp only [div_eq_mul_inv]) <;> fun_prop
lemma skewB : Skew (bas true : Fam (O J) (O J)) ∧ ∀ x : T (O J), Skew (pert true x) := by
  constructor
  · intro i; ext j k; cases i <;> cases j <;> cases k <;> simp [bas,base,blk,star,sgn,ctr,Matrix.transpose_apply] <;> split_ifs <;> simp_all
  · intro x i; ext j k; cases j <;> cases k <;> simp [pert,blk,sc,valB,Matrix.transpose_apply]; ring
lemma derivRight (b : Bool) (x : T (O J)) (hc : Cyclic x) (hs : ∀ i j k, tr3 (pert b x i) (bas b j) (bas b k) = slot x i j k) : lin (bas b) (pert b x) = x := by
  ext i j k; simp only [lin,ten,Pi.add_apply]
  rw [cyc (bas b i) (pert b x j) (bas b k), ← cyc (pert b x k) (bas b i) (bas b j)]
  simp only [hs]; have h := hc i j k; have h' := hc j k i
  cases i <;> cases j <;> cases k <;> simp [slot,valA] <;> linarith
lemma localImg (b : Bool) (hd : (1-Fintype.card J : ℝ) ≠ 0) :
    ∀ᶠ y in 𝓝 (cub (bas b : Fam (O J) (O J))), Cyclic y → (b=true → Alt y) → ∃ B : Fam (O J) (O J), cub B=y := by
  apply chart b (bas b) (pert b) (by rintro rfl; exact skewB)
  · exact fun x hc ha => derivRight b x hc (calcSlot b hd x ha)
  · exact trSmall _ _ (pertC b) (pertSm b)
end

def mix (A : Fam I J) (x : I → ℝ) := ∑ i, x i • A i
omit [Fintype J] in
lemma mAdd (A : Fam I J) (x y : I → ℝ) : mix A (x+y) = mix A x + mix A y := by simp [mix,add_smul,Finset.sum_add_distrib]
omit [Fintype J] in
lemma mSmul (A : Fam I J) (r : ℝ) (x : I → ℝ) : mix A (r • x) = r • mix A x := by simp [mix,Finset.smul_sum,smul_smul]
omit [Fintype J] in
lemma mOne [DecidableEq I] (A : Fam I J) (i : I) : mix A (Pi.single i 1) = A i := by simp [mix,Pi.single_apply,ite_smul]
lemma naturality (A : Fam I J) (B : Fam I K) (h : cub A = cub B) (x y z : I → ℝ) : tr3 (mix A x) (mix A y) (mix A z) = tr3 (mix B x) (mix B y) (mix B z) := by
  have hh (i j k : I) : tr3 (A i) (A j) (A k) = tr3 (B i) (B j) (B k) := congrFun (congrFun (congrFun h i) j) k
  simp only [tr3] at hh ⊢
  simp [mix,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_sum,hh]
lemma allAlt (A : Fam I J) (h : ∀ x, tr3 (mix A x) (mix A x) (mix A x) = 0) : Alt (cub A) := by
  classical
  intro i j k; let v : I → I → ℝ := fun a => Pi.single a 1
  have h1 := h (v i+v j+v k); have h2 := h (v i+v j); have h3 := h (v i+v k); have h4 := h (v j+v k)
  have h5 := h (v i); have h6 := h (v j); have h7 := h (v k)
  simp only [v,mAdd,mOne,tr3,add_mul,mul_add,Matrix.trace_add] at h1 h2 h3 h4 h5 h6 h7
  simp only [cub,ten,tr3]
  linarith only [h1,h2,h3,h4,h5,h6,h7,Matrix.trace_mul_cycle (A i) (A j) (A k),Matrix.trace_mul_cycle (A j) (A k) (A i),Matrix.trace_mul_cycle (A i) (A k) (A j),Matrix.trace_mul_cycle (A k) (A j) (A i)]
section
variable [DecidableEq I]
def path (A : Fam I J) (o : I) (w : I → ℝ) (t : ℝ) (i : I) := t • A i + (if i=o then mix A w else 0)
omit [Fintype J] in
lemma mPath (A : Fam I J) (o : I) (w : I → ℝ) (t : ℝ) : mix (path A o w t) w = (t+w o) • mix A w := by
  rw [add_smul]; simp [path,mix,smul_add,Finset.sum_add_distrib,smul_ite,Finset.smul_sum,smul_smul,mul_comm]
omit [Fintype J] in
lemma pathRec (A : Fam I J) (o : I) (w : I → ℝ) (t : ℝ) (ht : t ≠ 0) (ht' : t+w o ≠ 0) (i : I) : ∃ v : I → ℝ, mix (path A o w t) v = A i := by
  by_cases h : i=o
  · subst i; refine ⟨t⁻¹ • (Pi.single o 1 + (-(t+w o)⁻¹) • w),?_⟩
    rw [mSmul,mAdd,mOne,mSmul,mPath]; simp [path,smul_smul,ht,ht']
  · exact ⟨t⁻¹ • Pi.single i 1,by rw [mSmul,mOne]; simp [path,h,smul_smul,ht]⟩
lemma along (A : Fam I J) (b : Bool) (o : I) (w : I → ℝ) (hw : b=true → w=0 ∧ Alt (cub A))
    (hl : ∀ᶠ y in 𝓝 (cub (path A o w 0)), Cyclic y → (b=true → Alt y) → ∃ B : Fam I K, cub B=y) : ∃ B : Fam I K, cub B = cub A := by
  have hcont : Continuous (fun t => cub (path A o w t)) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j; apply continuous_pi; intro k
    simp only [cub,ten,tr3,Matrix.trace,Matrix.diag,Matrix.mul_apply,path,Matrix.add_apply,Matrix.smul_apply]; fun_prop
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hn : ∀ᶠ t : ℝ in 𝓝[>] 0, t + w o ≠ 0 := by
    by_cases h : w o = 0
    · filter_upwards [hpos] with t ht; simpa [h] using ht.ne'
    · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact (show Continuous (fun t : ℝ => t+w o) by fun_prop).continuousAt.eventually_ne (by simpa using h)
  have htt : Tendsto (fun t => cub (path A o w t)) (𝓝[>] 0) _ := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,hr,hp,hq⟩ := ((htt.eventually hl).and (hpos.and hn)).exists
  obtain ⟨B,hB⟩ := hr (fun i j k => cyc ..) (by
    intro hb; obtain ⟨rfl,ha⟩ := hw hb
    intro i j k; specialize ha i j k
    simp [cub,ten,path,mix,tr3,Matrix.smul_mul,Matrix.mul_smul,smul_eq_mul] at ha ⊢
    rw [ha]; ring)
  choose v hv using pathRec A o w t hp.ne' hq
  refine ⟨fun i => mix B (v i),?_⟩; ext i j k
  exact (naturality _ _ hB (v i) (v j) (v k)).trans (by rw [hv,hv,hv]; rfl)
end

lemma root3 (p q r s : ℝ) (hp : p ≠ 0) : ∃ x : ℝ, p*x^3+q*x^2+r*x+s = 0 := by
  let a := q/p; let b := r/p; let c := s/p; let R := 1+|a|+|b|+|c|
  have hr : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have h2 : 1 ≤ R^2 := one_le_pow₀ hr
  have h3 : R ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ R by linarith)]
  have hq := mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg R)
  have hq' := mul_le_mul_of_nonneg_right (neg_abs_le a) (sq_nonneg R)
  have hb := mul_le_mul_of_nonneg_right (le_abs_self b) (show 0 ≤ R by linarith)
  have hb' := mul_le_mul_of_nonneg_right (neg_abs_le b) (show 0 ≤ R by linarith)
  have ht : |a| *R^2+|b| *R+|c| ≤ R^3 := by
    calc _ ≤ |a| *R^2+|b| *R^2+|c| *R^2 := by nlinarith [mul_nonneg (abs_nonneg b) (sub_nonneg.mpr h3),mul_nonneg (abs_nonneg c) (sub_nonneg.mpr h2)]
         _ ≤ R^3 := by nlinarith [show R^3 = (1+|a|+|b|+|c|)*R^2 by rw [← show R = 1+|a|+|b|+|c| from rfl]; ring, sq_nonneg R]
  let f := fun x : ℝ => x^3+a*x^2+b*x+c
  have h : (0:ℝ) ∈ Set.Icc (f (-R)) (f R) := by constructor <;> dsimp [f] <;> nlinarith [le_abs_self c,neg_abs_le c]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith) (show ContinuousOn f _ by dsimp [f]; fun_prop) h
  refine ⟨x,?_⟩; dsimp [f,a,b,c] at hx; field_simp [hp] at hx; linarith
lemma cube (a : ℝ) : ∃ t : ℝ, t^3 = a := by
  obtain ⟨t,ht⟩ := root3 1 0 0 (-a) one_ne_zero
  exact ⟨t,by linarith⟩
lemma optionCase [DecidableEq I] (A : Fam (O I) J) (hd : (1-Fintype.card I : ℝ) ≠ 0) : ∃ B : Fam (O I) (O I), cub B = cub A := by
  suffices h : ∃ (b : Bool) (w : O I → ℝ), (b=true → w=0 ∧ Alt (cub A)) ∧ tr3 (mix A w) (mix A w) (mix A w) = (1-Fintype.card I : ℝ)*(ctr b)^3 by
    obtain ⟨b,w,hw,hz⟩ := h
    apply along A b none w hw
    have he : cub (path A none w 0) = cub (bas b : Fam (O I) (O I)) := by
      funext i j k
      rw [show cub (bas b : Fam (O I) (O I)) i j k = _ from hBase (ctr b) (sgn b) i j k]
      cases i <;> cases j <;> cases k <;> simp [cub,ten,path,tr3] at hz ⊢; exact hz
    rw [he]; exact localImg b hd
  by_cases ha : ∀ x, tr3 (mix A x) (mix A x) (mix A x) = 0
  · exact ⟨true,0,fun _ => ⟨rfl,allAlt A ha⟩,by simp [mix,tr3,ctr]⟩
  · push Not at ha; obtain ⟨w,hw⟩ := ha
    obtain ⟨t,ht⟩ := cube ((1-Fintype.card I : ℝ)/tr3 (mix A w) (mix A w) (mix A w))
    refine ⟨false,t • w,by simp,?_⟩; simp [mSmul,tr3,Matrix.smul_mul,Matrix.mul_smul,smul_eq_mul,ctr] at ht hw ⊢
    field_simp [hw] at ht; linarith

abbrev Pair (p q r s : ℝ) := ∃ U V : Mat (Fin 2), tr3 U U U = p ∧ tr3 U U V = q ∧ tr3 U V V = r ∧ tr3 V V V = s
lemma pair0 (q r s : ℝ) : Pair 0 q r s := by
  by_cases hq : q=0
  · subst q; by_cases hr : r=0
    · subst r; obtain ⟨x,hx⟩ := cube s
      exact ⟨0,!![x,0;0,0],by simp [tr3],by simp [tr3],by simp [tr3],by simpa [tr3,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,pow_succ] using hx⟩
    · refine ⟨!![0,1;0,0],!![1,(s-1)/(3*r);r,0],?_,?_,?_,?_⟩ <;> simp [tr3,Matrix.trace_fin_two]; field_simp [hr]; ring
  · let a := q/2; let d := r/(2*q)
    refine ⟨!![1,0;0,-1],!![a+d,1;(s-2*a^3-6*a*d^2)/(6*a),a-d],?_,?_,?_,?_⟩ <;> simp [tr3,Matrix.trace_fin_two,a,d] <;> field_simp [hq] <;> ring
lemma pairAll (p q r s : ℝ) : Pair p q r s := by
  by_cases hs : s = 0
  · subst s; obtain ⟨U,V,hu,hq,hr,hv⟩ := pair0 r q p
    exact ⟨V,U,hv,by rwa [cyc,cyc],by rwa [cyc],hu⟩
  obtain ⟨t,ht⟩ := root3 s (3*r) (3*q) p hs
  obtain ⟨U,V,hp,hq,hr,hv⟩ := pair0 (q+2*t*r+t^2*s) (r+t*s) s
  have h1 := cyc U U V; have h2 := cyc U V U; have h3 := cyc U V V; have h4 := cyc V V U
  refine ⟨U-t • V,V,?_,?_,?_,hv⟩ <;> simp only [tr3,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul] at * <;> rw [← h2,← h1,← h4,← h3] at * <;> simp only [hp,hq,hr,hv] <;> linarith only [ht]
lemma two (A : Fam (Fin 2) J) : ∃ B : Fam (Fin 2) (Fin 2), cub B = cub A := by
  obtain ⟨U,V,h1,h2,h3,h4⟩ := pairAll (tr3 (A 0) (A 0) (A 0)) (tr3 (A 0) (A 0) (A 1)) (tr3 (A 0) (A 1) (A 1)) (tr3 (A 1) (A 1) (A 1))
  refine ⟨![U,V],?_⟩; funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cub,ten] <;> first | assumption | (rw [cyc,cyc (A _)]; assumption) | (rw [← cyc,← cyc (A _)]; assumption)
lemma transfer (A : Fam I J) (e : I ≃ K) (B : Fam K K) (h : cub B = cub (A ∘ e.symm)) : ∃ C : Fam I I, cub C = cub A := by
  refine ⟨fun i => (B (e i)).submatrix e e,?_⟩; ext i j k
  have hh := congrFun (congrFun (congrFun h (e i)) (e j)) (e k)
  have hh' (M : Mat K) : (M.submatrix e e).trace = M.trace := e.sum_comp (fun a => M a a)
  simpa [cub,ten,tr3,Matrix.submatrix_mul_equiv,hh'] using hh
lemma finAll (n m : ℕ) (A : Fam (Fin n) (Fin m)) : ∃ B : Fam (Fin n) (Fin n), cub B = cub A := by
  cases n with
  | zero => exact ⟨0,funext fun i => i.elim0⟩
  | succ d =>
    by_cases hd : d=1
    · subst d; exact two A
    · let e := finSuccEquiv d
      have hh : (1 - Fintype.card (Fin d) : ℝ) ≠ 0 := by rw [Fintype.card_fin]; apply sub_ne_zero.mpr; exact_mod_cast (Ne.symm hd : 1 ≠ d)
      obtain ⟨B,h⟩ := optionCase (A ∘ e.symm) hh
      exact transfer A e B h
end
end CycRed

theorem OMA.solution : type_of% @OMA.S_mo_447635.main := by
  intro n m A
  obtain ⟨B,h⟩ := CycRed.finAll n m A
  exact ⟨B,fun i j k => congrFun (congrFun (congrFun h.symm i) j) k⟩