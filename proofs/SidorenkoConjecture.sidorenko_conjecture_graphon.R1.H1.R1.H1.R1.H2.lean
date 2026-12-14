import OMAReductions.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1_H1_R1_H1_R1
import Mathlib

/-! Proof of H2 for Sidorenko's conjecture counterexample, adapted under Apache-2.0
from OpenAI, openai/math (Sidorenko/*.lean). -/


namespace OAI

namespace SidorenkoCounterexample

private theorem ite_eq_right {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := if_neg h

private theorem ite_eq_left {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := if_pos h

def faces : Fin 22 → Finset (Fin 13) := ![
  {0,1,3}, {0,1,9}, {0,2,3}, {0,2,9}, {1,3,10}, {1,7,10},
  {1,7,12}, {1,9,12}, {2,3,4}, {2,4,9}, {3,4,11}, {3,10,11},
  {4,8,9}, {4,8,11}, {5,6,7}, {5,6,11}, {5,7,10}, {5,10,11},
  {6,7,12}, {6,8,11}, {6,8,12}, {8,9,12}]

end SidorenkoCounterexample

section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators

noncomputable def X8 {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

abbrev X60 := {q : ℕ // q.Prime ∧ q ≠ 2}
instance (q : X60) : Fact q.val.Prime := ⟨q.property.1⟩

def X58 : Filter X60 := Filter.comap Subtype.val Filter.atTop

section Mean
variable {A B : Type*} [Fintype A] [Fintype B]
theorem uniformMean_congr {f g : A → ℝ} (h : ∀ a, f a = g a) :
    X8 f = X8 g := by
  unfold X8
  congr 1
  exact Finset.sum_congr rfl fun a _ => h a

theorem uniformMean_equiv (e : A ≃ B) (f : B → ℝ) :
    X8 (f ∘ e) = X8 f := by
  unfold X8
  dsimp only [Function.comp_def]
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

theorem uniformMean_prod (f : A × B → ℝ) :
    X8 f = X8 fun a => X8 fun b => f (a,b) := by
  unfold X8
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [← Finset.sum_div]
  ring

theorem uniformMean_const [Nonempty A] (c : ℝ) : X8 (fun _ : A => c) = c := by
  simp [X8, (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := A)) :
    (Fintype.card A : ℝ) ≠ 0)]

theorem uniformMean_add (f g : A → ℝ) :
    X8 (fun a => f a + g a) = X8 f + X8 g := by
  simp [X8, Finset.sum_add_distrib, add_div]

theorem uniformMean_sub (f g : A → ℝ) :
    X8 (fun a => f a - g a) = X8 f - X8 g := by
  simp [X8, Finset.sum_sub_distrib, sub_div]

theorem uniformMean_mul (c : ℝ) (f : A → ℝ) :
    X8 (fun a => c * f a) = c * X8 f := by
  simp [X8, ← Finset.mul_sum, mul_div_assoc]

theorem uniformMean_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    X8 f ≤ X8 g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun a _ => h a

theorem uniformMean_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ X8 f :=
  div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem abs_uniformMean_le (f : A → ℝ) :
    |X8 f| ≤ X8 fun a => |f a| := by
  unfold X8
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ Fintype.card A from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)

theorem uniformMean_bound [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    X8 f ≤ c := by
  simpa only [uniformMean_const] using uniformMean_mono h

theorem uniformMean_indicator (p : A → Prop) [DecidablePred p] :
    X8 (fun a => if p a then 1 else 0) =
      (Fintype.card {a // p a} : ℝ) / Fintype.card A := by
  simp [X8, Fintype.card_subtype, Finset.sum_boole]
end Mean

section ExtraMeans
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

theorem uniformMean_sum (f : I → A → ℝ) :
    X8 (fun a => ∑ i, f i a)=∑ i, X8 (f i) := by
  unfold X8
  rw [Finset.sum_comm,Finset.sum_div]

theorem uniformMean_mul_right (f : A → ℝ) (c : ℝ) :
    X8 (fun a => f a*c)=X8 f*c := by
  simpa only [mul_comm] using uniformMean_mul c f

theorem uniformMean_swap (f : A → B → ℝ) :
    X8 (fun a => X8 (f a)) =
      X8 (fun b => X8 fun a => f a b) := by
  unfold X8
  simp only [←Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem uniformMean_finset_sum (s : Finset I) (f : I → A → ℝ) :
    X8 (fun a => ∑ i∈s, f i a)=∑ i∈s, X8 (f i) := by
  unfold X8
  rw [Finset.sum_comm,Finset.sum_div]

theorem uniformMean_pi_product (f : I → A → ℝ) :
    X8 (fun x : I → A => ∏ i, f i (x i))=∏ i, X8 (f i) := by
  unfold X8
  rw [←Fintype.prod_sum,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fun,Nat.cast_pow]

def X24 (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem boolSign_abs (b : Bool) : |X24 b|=1 := by cases b <;> norm_num [X24]
@[simp] theorem boolSign_sq (b : Bool) : X24 b^2=1 := by cases b <;> norm_num [X24]

noncomputable def X19 (F : Finset I) (η : I → Bool) : ℝ := ∏ i∈F, X24 (η i)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem boolMonomial_empty (η : I → Bool) : X19 ∅ η=1 := by simp [X19]

end ExtraMeans
end SidorenkoCounterexample

end

namespace SidorenkoCounterexample

def X57 : Fin 33 → Finset (Fin 13) := ![{0,2}, {0,3}, {2,3}, {0,9}, {2,9}, {0,1}, {1,3}, {2,4}, {3,4}, {1,9}, {4,9}, {1,10}, {3,10}, {3,11}, {4,11}, {1,12}, {9,12}, {4,8}, {8,9}, {1,7}, {7,10}, {10,11}, {8,11}, {7,12}, {8,12}, {5,7}, {5,10}, {5,11}, {6,8}, {6,11}, {6,7}, {6,12}, {5,6}]
def X27 : Fin 22 → Fin 3 → Fin 33 := ![![5, 1, 6], ![5, 3, 9], ![0, 1, 2], ![0, 3, 4], ![6, 11, 12], ![19, 11, 20], ![19, 15, 23], ![9, 15, 16], ![2, 7, 8], ![7, 4, 10], ![8, 13, 14], ![12, 13, 21], ![17, 10, 18], ![17, 14, 22], ![32, 25, 30], ![32, 27, 29], ![25, 26, 20], ![26, 27, 21], ![30, 31, 23], ![28, 29, 22], ![28, 31, 24], ![18, 24, 16]]
def X40 : Fin 33 → Fin 2 → Fin 22 := ![![2, 3], ![0, 2], ![2, 8], ![1, 3], ![3, 9], ![0, 1], ![0, 4], ![8, 9], ![8, 10], ![1, 7], ![9, 12], ![4, 5], ![4, 11], ![10, 11], ![10, 13], ![6, 7], ![7, 21], ![12, 13], ![12, 21], ![5, 6], ![5, 16], ![11, 17], ![13, 19], ![6, 18], ![20, 21], ![14, 16], ![16, 17], ![15, 17], ![19, 20], ![15, 19], ![14, 18], ![18, 20], ![14, 15]]
def pairParent : Fin 33 → Fin 33 := ![0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 4, 6, 6, 8, 8, 9, 9, 10, 10, 11, 11, 12, 14, 15, 16, 20, 20, 21, 22, 22, 23, 23, 25]
def X69 : Fin 33 → Fin 22 := ![2, 2, 2, 3, 3, 0, 0, 8, 8, 1, 9, 4, 4, 10, 10, 7, 7, 12, 12, 5, 5, 11, 13, 6, 21, 16, 16, 17, 19, 19, 18, 18, 14]
def faceBit : Fin 22 → Fin 3 → Bool := ![![false, false, false], ![false, true, false], ![false, false, true], ![true, true, false], ![false, false, true], ![false, false, false], ![true, false, false], ![true, true, false], ![true, false, true], ![true, false, false], ![true, true, true], ![true, false, true], ![true, false, true], ![false, true, true], ![false, false, false], ![true, true, false], ![false, true, false], ![true, true, true], ![false, false, true], ![false, true, false], ![false, true, true], ![true, true, true]]
def separationCount (e : Fin 33) : ℕ := (Finset.univ.filter fun b => faceBit (X40 e 0) b ≠ faceBit (X40 e 1) b).card

 theorem faces_card : ∀ j, (faces j).card = 3 := by decide
 theorem pairVertices_card : ∀ e, (X57 e).card = 2 := by decide
 theorem pairVertices_injective : Function.Injective X57 := by decide
 theorem facePair_injective : ∀ j, Function.Injective (X27 j) := by decide
 theorem facePair_correct : ∀ j e, X57 e ⊆ faces j ↔ ∃ k, X27 j k=e := by decide
 theorem pairFace_correct : ∀ e j, X57 e ⊆ faces j ↔ ∃ k, X40 e k=j := by decide
 theorem pairFace_injective : ∀ e, Function.Injective (X40 e) := by decide
 theorem pairParent_lt : ∀ e, e≠0 → (pairParent e).val < e.val := by decide
 theorem pairBridge_self : ∀ e, X57 e ⊆ faces (X69 e) := by decide
 theorem pairBridge_parent : ∀ e, X57 (pairParent e) ⊆ faces (X69 e) := by decide
 theorem separationCount_pos : ∀ e, 1 ≤ separationCount e := by decide
 theorem separationCount_root : separationCount 0=3 := by decide
 theorem separationCount_le : ∀ e, separationCount e ≤ 3 := by decide
 theorem root_pair : X57 0={0,2} := by rfl

end SidorenkoCounterexample

namespace SidorenkoCounterexample
open scoped BigOperators

def X23 : Fin 22 → Fin 3 → Fin 13 := ![![0, 1, 3], ![0, 1, 9], ![0, 2, 3], ![0, 2, 9], ![1, 3, 10], ![1, 7, 10], ![1, 7, 12], ![1, 9, 12], ![2, 3, 4], ![2, 4, 9], ![3, 4, 11], ![3, 10, 11], ![4, 8, 9], ![4, 8, 11], ![5, 6, 7], ![5, 6, 11], ![5, 7, 10], ![5, 10, 11], ![6, 7, 12], ![6, 8, 11], ![6, 8, 12], ![8, 9, 12]]

 theorem faceVertex_correct : ∀ j, faces j={X23 j 0,X23 j 1,X23 j 2} := by decide

 theorem faceVertex_injective : ∀ j, Function.Injective (X23 j) := by decide

end SidorenkoCounterexample

section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators

def X39 : Fin 3 → Fin 3 := ![0,0,1]
def X34 : Fin 3 → Fin 3 := ![1,2,2]

noncomputable def boolFacePolynomial (c : ℝ) (T : Finset (Fin 3)) (ξ : Fin 3 → ℤ)
    (j : Fin 22) (η : Fin 33 → Bool) : ℝ :=
  ∏ k : Fin 3, if X39 k∈T ∧ X34 k∈T then
    1+c*X24 (η (X27 j k))*(ξ (X39 k) : ℝ)*(ξ (X34 k) : ℝ) else 1

noncomputable def X33 (c : ℝ) (T : Fin 22 → Finset (Fin 3))
    (ξ : Fin 22 → Fin 3 → ℤ) (η : Fin 33 → Bool) : ℝ :=
  ∏ j,boolFacePolynomial c (T j) (ξ j) j η

end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators

structure X2 (A : Type*) [Fintype A] where
  weight : A → ℝ
  nonneg : ∀ a,0≤weight a
  total : ∑ a,weight a=1

namespace X2
variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [DecidableEq I]
noncomputable def mean (p : X2 A) (f : A → ℝ) : ℝ := ∑ a,p.weight a*f a

theorem mean_congr (p : X2 A) {f g : A → ℝ} (h : ∀ a,f a=g a) : p.mean f=p.mean g := by
  unfold mean; exact Finset.sum_congr rfl fun a _ => congrArg (p.weight a*·) (h a)
@[simp] theorem mean_const (p : X2 A) (c : ℝ) : p.mean (fun _ => c)=c := by
  rw [mean,←Finset.sum_mul,p.total,one_mul]
theorem mean_add (p : X2 A) (f g : A → ℝ) :
    p.mean (fun a => f a+g a)=p.mean f+p.mean g := by simp only [mean,mul_add,Finset.sum_add_distrib]
theorem mean_sub (p : X2 A) (f g : A → ℝ) :
    p.mean (fun a => f a-g a)=p.mean f-p.mean g := by simp only [mean,mul_sub,Finset.sum_sub_distrib]
theorem mean_mul (p : X2 A) (c : ℝ) (f : A → ℝ) :
    p.mean (fun a => c*f a)=c*p.mean f := by unfold mean; rw [Finset.mul_sum]; congr 1; funext a; ring
theorem mean_mul_right (p : X2 A) (f : A → ℝ) (c : ℝ) :
    p.mean (fun a => f a*c)=p.mean f*c := by unfold mean; rw [Finset.sum_mul]; congr 1; funext a; ring
omit [DecidableEq I] in
theorem mean_sum (p : X2 A) (f : I → A → ℝ) :
    p.mean (fun a => ∑ i,f i a)=∑ i,p.mean (f i) := by unfold mean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
omit [Fintype I] [DecidableEq I] in
theorem mean_finset_sum (p : X2 A) (s : Finset I) (f : I → A → ℝ) :
    p.mean (fun a => ∑ i∈s,f i a)=∑ i∈s,p.mean (f i) := by unfold mean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
theorem mean_nonneg (p : X2 A) {f : A → ℝ} (hf : ∀ a,0≤f a) : 0≤p.mean f :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (hf a))
theorem mean_mono (p : X2 A) {f g : A → ℝ} (h : ∀ a,f a≤g a) : p.mean f≤p.mean g :=
  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a))
theorem mean_bound (p : X2 A) {f : A → ℝ} {c : ℝ} (h : ∀ a,f a≤c) : p.mean f≤c := by
  simpa only [mean_const] using p.mean_mono h
theorem abs_mean_le (p : X2 A) (f : A → ℝ) : |p.mean f|≤p.mean (fun a => |f a|) := by
  calc
    _ ≤ ∑ a,|p.weight a*f a| := Finset.abs_sum_le_sum_abs ..
    _ = _ := by simp only [mean,abs_mul,abs_of_nonneg (p.nonneg _)]

noncomputable def dirac (a : A) : X2 A where
  weight b := if b=a then 1 else 0
  nonneg b := by split <;> norm_num
  total := by simp
@[simp] theorem mean_dirac (a : A) (f : A → ℝ) : (dirac a).mean f=f a := by simp [mean,dirac]

noncomputable def X70 [Nonempty A] : X2 A where
  weight _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul,ne_of_gt (Fintype.card_pos (α := A))]
theorem mean_uniform [Nonempty A] (f : A → ℝ) : X70.mean f=X8 f := by
  simp only [mean,X70,X8,div_eq_mul_inv,Finset.sum_mul,mul_comm]

noncomputable def prod (p : X2 A) (q : X2 B) : X2 (A × B) where
  weight x := p.weight x.1*q.weight x.2
  nonneg _ := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp_rw [←Finset.mul_sum,q.total,mul_one]; exact p.total
@[simp] theorem mean_prod (p : X2 A) (q : X2 B) (f : A × B → ℝ) :
    (p.prod q).mean f=p.mean (fun a => q.mean (fun b => f (a,b))) := by
  unfold mean prod; rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum,mul_assoc]

theorem mean_swap (p : X2 A) (q : X2 B) (f : A → B → ℝ) :
    p.mean (fun a => q.mean (f a))=q.mean (fun b => p.mean (fun a => f a b)) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _; ring

noncomputable def X13 (p : I → X2 A) : X2 (I → A) where
  weight x := ∏ i,(p i).weight (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (p i).nonneg (x i))
  total := by rw [←Fintype.prod_sum]; simp only [(p _).total,Finset.prod_const_one]

theorem independent_mean_product (p : I → X2 A) (f : I → A → ℝ) :
    (X13 p).mean (fun x => ∏ i,f i (x i))=∏ i,(p i).mean (f i) := by
  simp only [mean,X13,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (p i).weight a*f i a)).symm

theorem mean_map_product (p : I → X2 A) (f : I → A → ℝ) :
    (∏ i,(p i).mean (f i))=∑ x : I → A,∏ i,(p i).weight (x i)*f i (x i) := by
  simp only [mean,Fintype.prod_sum]

noncomputable def mixture (p q : X2 A) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) : X2 A where
  weight a := t*p.weight a+(1-t)*q.weight a
  nonneg a := add_nonneg (mul_nonneg ht (p.nonneg a)) (mul_nonneg (by linarith) (q.nonneg a))
  total := by rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,p.total,q.total]; ring

theorem mean_mixture (p q : X2 A) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (f : A → ℝ) :
    (mixture p q t ht ht1).mean f=t*p.mean f+(1-t)*q.mean f := by
  unfold mean mixture; simp only [add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

noncomputable def map (p : X2 A) (f : A → B) : X2 B where
  weight b := ∑ a,if f a=b then p.weight a else 0
  nonneg b := Finset.sum_nonneg (fun a _ => by split <;> simp only [p.nonneg,le_refl])
  total := by rw [Finset.sum_comm]; simpa using p.total

theorem mean_map (p : X2 A) (f : A → B) (g : B → ℝ) :
    (p.map f).mean g=p.mean (g ∘ f) := by
  simp only [mean,map,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  simp

theorem mean_tendsto {Q : Type*} {l : Filter Q} (p : X2 A) (f : Q → A → ℝ)
    (g : A → ℝ) (h : ∀ a,Filter.Tendsto (fun q => f q a) l (nhds (g a))) :
    Filter.Tendsto (fun q => p.mean (f q)) l (nhds (p.mean g)) := by
  exact tendsto_finsetSum Finset.univ (fun a _ => (h a).const_mul (p.weight a))
end X2
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators symmDiff
section BooleanMoments
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem boolMonomial_asprod (s : Finset K) (η : K → Bool) :
    X19 s η=∏ k,if k∈s then X24 (η k) else 1 := by
  simp [X19,Finset.prod_ite_mem]

omit [Fintype K] [DecidableEq K] in
theorem boolMonomial_abs (s : Finset K) (η : K → Bool) : |X19 s η|=1 := by
  simp [X19,Finset.abs_prod]

theorem boolMonomial_mul (s t : Finset K) (η : K → Bool) :
    X19 s η*X19 t η=X19 (s ∆ t) η := by
  simp_rw [boolMonomial_asprod]
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro k _
  by_cases hs : k∈s <;> by_cases ht : k∈t <;>
    simp only [Finset.mem_symmDiff,hs,ht,not_true_eq_false,not_false_eq_true,
      and_self,and_false,false_and,or_self,true_or,or_true,ite_true,ite_false,one_mul,mul_one]
  exact (pow_two (X24 (η k))).symm.trans (boolSign_sq (η k))

theorem boolSign_mean : X8 X24=0 := by
  norm_num [X8,Fintype.sum_bool,X24]

theorem boolMonomial_mean (s : Finset K) : X8 (X19 s)=if s=∅ then 1 else 0 := by
  rw [uniformMean_congr (boolMonomial_asprod s)]
  rw [uniformMean_pi_product (fun k b => if k∈s then X24 b else 1)]
  by_cases hs : s=∅
  · simp [hs,uniformMean_const]
  · rw [ite_eq_right hs]
    obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp only [hk,ite_true,boolSign_mean]

theorem boolMonomial_orthog (s t : Finset K) :
    X8 (fun η => X19 s η*X19 t η)=if s=t then 1 else 0 := by
  simp_rw [boolMonomial_mul,boolMonomial_mean,Finset.symmDiff_eq_empty]

noncomputable def tiltLaw (s : Finset K) (hs : s≠∅) (a : ℝ) (ha : |a|≤1) : X2 (K → Bool) where
  weight η := (Fintype.card (K → Bool):ℝ)⁻¹*(1+a*X19 s η)
  nonneg η := by
    apply mul_nonneg (by positivity)
    have hab : |a*X19 s η|≤1 := by simpa only [abs_mul,boolMonomial_abs,mul_one] using ha
    have := neg_abs_le (a*X19 s η); linarith
  total := by
    simp only [←div_eq_inv_mul]
    rw [←Finset.sum_div]
    change X8 (fun η : K → Bool => 1+a*X19 s η)=1
    rw [uniformMean_add,uniformMean_const,uniformMean_mul,boolMonomial_mean,ite_eq_right hs]; ring

theorem tiltLaw_mean (s : Finset K) (hs : s≠∅) (a : ℝ) (ha : |a|≤1) (f : (K → Bool) → ℝ) :
    (tiltLaw s hs a ha).mean f=X8 (fun η => (1+a*X19 s η)*f η) := by
  unfold X2.mean tiltLaw X8
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro η _; ring

theorem tiltLaw_monomial (s t : Finset K) (hs : s≠∅) (a : ℝ) (ha : |a|≤1) :
    (tiltLaw s hs a ha).mean (X19 t)=(if t=∅ then 1 else 0)+a*(if t=s then 1 else 0) := by
  rw [tiltLaw_mean]
  simp_rw [add_mul,one_mul,mul_assoc]
  rw [uniformMean_add,uniformMean_mul,boolMonomial_mean,boolMonomial_orthog]
  simp only [eq_comm (a := s) (b := t)]

abbrev X9 (K : Type*) := Finset K × (K → Bool)
noncomputable def X11 (α : Finset K) (z : X9 K) : ℝ :=
  if α⊆z.1 then X19 α z.2 else 0

omit [Fintype K] in
@[simp] theorem activationPhi_empty (z : X9 K) : X11 ∅ z=1 := by
  simp [X11]

theorem activationPhi_mul (α β : Finset K) (z : X9 K) :
    X11 α z*X11 β z=
      if α∪β⊆z.1 then X19 (α ∆ β) z.2 else 0 := by
  unfold X11
  simp only [Finset.union_subset_iff]
  by_cases hα : α⊆z.1 <;> by_cases hβ : β⊆z.1 <;> simp [hα,hβ,boolMonomial_mul]

theorem activationPhi_disjoint (α β : Finset K) (h : Disjoint α β) (z : X9 K) :
    X11 α z*X11 β z=X11 (α∪β) z := by
  rw [activationPhi_mul,Finset.symmDiff_eq_union h]
  rfl

noncomputable def X68 (S Γ : Finset K) (hΓ : Γ≠∅) (a : ℝ) (ha : |a|≤1) : X2 (X9 K) :=
  (X2.dirac S).prod (tiltLaw Γ hΓ a ha)

theorem branchLaw_phi (S Γ α : Finset K) (hΓ : Γ≠∅) (a : ℝ) (ha : |a|≤1) :
    (X68 S Γ hΓ a ha).mean (X11 α)=
      if α⊆S then (if α=∅ then 1 else 0)+a*(if α=Γ then 1 else 0) else 0 := by
  unfold X68
  rw [X2.mean_prod,X2.mean_dirac]
  by_cases hα : α⊆S
  · simp only [X11,hα,ite_true]; exact tiltLaw_monomial Γ α hΓ a ha
  · simp only [X11,hα,ite_false,X2.mean_const]

theorem branchLaw_second (S Γ α β : Finset K) (hΓ : Γ≠∅) (a : ℝ) (ha : |a|≤1) :
    (X68 S Γ hΓ a ha).mean (fun z => X11 α z*X11 β z)=
      if α∪β⊆S then (if α=β then 1 else 0)+a*(if α ∆ β=Γ then 1 else 0) else 0 := by
  unfold X68
  rw [X2.mean_prod,X2.mean_dirac]
  simp_rw [activationPhi_mul]
  by_cases h : α∪β⊆S
  · simp only [h,ite_true]
    rw [tiltLaw_monomial]
    simp only [Finset.symmDiff_eq_empty]
  · simp only [h,ite_false,X2.mean_const]

noncomputable def X65 (M Γ : Finset K) (hΓ : Γ≠∅) (a : ℝ) (ha : |a|≤1) : X2 (X9 K) :=
  X2.mixture (X68 M Γ hΓ a ha) (X68 Γ Γ hΓ (-a) (by simpa using ha))
    (1/2) (by norm_num) (by norm_num)

theorem baseActivation_zero (M Γ α : Finset K) (hΓ : Γ≠∅) (hΓM : Γ⊆M)
    (a : ℝ) (ha : |a|≤1) (hα : α≠∅) : (X65 M Γ hΓ a ha).mean (X11 α)=0 := by
  unfold X65
  rw [X2.mean_mixture,branchLaw_phi,branchLaw_phi]
  by_cases h : α=Γ
  · subst α; simp [hΓ,hΓM]; ring
  · simp [h,hα]

noncomputable def X10 (p : X2 (X9 K)) (α β : Finset K) : ℝ :=
  p.mean (fun z => X11 α z*X11 β z)

@[simp] theorem activationMoment_empty (p : X2 (X9 K)) : X10 p ∅ ∅=1 := by
  simp [X10]

theorem activationMoment_disjoint (p : X2 (X9 K))
    (hp : ∀ α,α≠∅ → p.mean (X11 α)=0) (α β : Finset K)
    (hd : Disjoint α β) (hn : α∪β≠∅) : X10 p α β=0 := by
  unfold X10
  simp_rw [activationPhi_disjoint α β hd]
  exact hp _ hn

theorem baseActivation_moment (M Γ α β : Finset K) (hΓ : Γ≠∅)
    (a : ℝ) (ha : |a|≤1) : X10 (X65 M Γ hΓ a ha) α β=
    (1/2)*(if α∪β⊆M then (if α=β then 1 else 0)+a*(if α ∆ β=Γ then 1 else 0) else 0)+
    (1/2)*(if α∪β⊆Γ then (if α=β then 1 else 0)-a*(if α ∆ β=Γ then 1 else 0) else 0) := by
  unfold X10 X65
  rw [X2.mean_mixture,branchLaw_second,branchLaw_second]
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num,neg_mul,←sub_eq_add_neg]
end BooleanMoments
end SidorenkoCounterexample

end

end OAI


namespace OAI


section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators symmDiff

abbrev X3 := Fin 22 × Fin 3
def X15 (k : X3) : Fin 13 := X23 k.1 k.2
def X7 (k : X3) : Fin 33 := X27 k.1 (X39 k.2)
def X6 (k : X3) : Fin 33 := X27 k.1 (X34 k.2)
def X0 (e : Fin 33) : Finset X3 :=
  Finset.univ.filter fun k => X7 k=e ∨ X6 k=e
def X1 (k : X3) : Finset X3 := X0 (X7 k) ∪ X0 (X6 k)
def X32 (k : X3) : Finset X3 := X0 (X7 k) ∆ X0 (X6 k)

theorem pairCorners_mem (k : X3) (e : Fin 33) :
    k∈X0 e ↔ X7 k=e ∨ X6 k=e := by simp [X0]
def X5 : Fin 33 → Finset X3 := ![{(2,0), (2,1), (3,0), (3,1)},
  {(0,0), (0,2), (2,0), (2,2)},
  {(2,1), (2,2), (8,0), (8,1)},
  {(1,0), (1,2), (3,0), (3,2)},
  {(3,1), (3,2), (9,0), (9,2)},
  {(0,0), (0,1), (1,0), (1,1)},
  {(0,1), (0,2), (4,0), (4,1)},
  {(8,0), (8,2), (9,0), (9,1)},
  {(8,1), (8,2), (10,0), (10,1)},
  {(1,1), (1,2), (7,0), (7,1)},
  {(9,1), (9,2), (12,0), (12,2)},
  {(4,0), (4,2), (5,0), (5,2)},
  {(4,1), (4,2), (11,0), (11,1)},
  {(10,0), (10,2), (11,0), (11,2)},
  {(10,1), (10,2), (13,0), (13,2)},
  {(6,0), (6,2), (7,0), (7,2)},
  {(7,1), (7,2), (21,1), (21,2)},
  {(12,0), (12,1), (13,0), (13,1)},
  {(12,1), (12,2), (21,0), (21,1)},
  {(5,0), (5,1), (6,0), (6,1)},
  {(5,1), (5,2), (16,1), (16,2)},
  {(11,1), (11,2), (17,1), (17,2)},
  {(13,1), (13,2), (19,1), (19,2)},
  {(6,1), (6,2), (18,1), (18,2)},
  {(20,1), (20,2), (21,0), (21,2)},
  {(14,0), (14,2), (16,0), (16,1)},
  {(16,0), (16,2), (17,0), (17,1)},
  {(15,0), (15,2), (17,0), (17,2)},
  {(19,0), (19,1), (20,0), (20,1)},
  {(15,1), (15,2), (19,0), (19,2)},
  {(14,1), (14,2), (18,0), (18,1)},
  {(18,0), (18,2), (20,0), (20,2)},
  {(14,0), (14,1), (15,0), (15,1)}]
lemma pairCorners_table_0 : X0 0=X5 0 := by decide
lemma pairCorners_table_1 : X0 1=X5 1 := by decide
lemma pairCorners_table_2 : X0 2=X5 2 := by decide
lemma pairCorners_table_3 : X0 3=X5 3 := by decide
lemma pairCorners_table_4 : X0 4=X5 4 := by decide
lemma pairCorners_table_5 : X0 5=X5 5 := by decide
lemma pairCorners_table_6 : X0 6=X5 6 := by decide
lemma pairCorners_table_7 : X0 7=X5 7 := by decide
lemma pairCorners_table_8 : X0 8=X5 8 := by decide
lemma pairCorners_table_9 : X0 9=X5 9 := by decide
lemma pairCorners_table_10 : X0 10=X5 10 := by decide
lemma pairCorners_table_11 : X0 11=X5 11 := by decide
lemma pairCorners_table_12 : X0 12=X5 12 := by decide
lemma pairCorners_table_13 : X0 13=X5 13 := by decide
lemma pairCorners_table_14 : X0 14=X5 14 := by decide
lemma pairCorners_table_15 : X0 15=X5 15 := by decide
lemma pairCorners_table_16 : X0 16=X5 16 := by decide
lemma pairCorners_table_17 : X0 17=X5 17 := by decide
lemma pairCorners_table_18 : X0 18=X5 18 := by decide
lemma pairCorners_table_19 : X0 19=X5 19 := by decide
lemma pairCorners_table_20 : X0 20=X5 20 := by decide
lemma pairCorners_table_21 : X0 21=X5 21 := by decide
lemma pairCorners_table_22 : X0 22=X5 22 := by decide
lemma pairCorners_table_23 : X0 23=X5 23 := by decide
lemma pairCorners_table_24 : X0 24=X5 24 := by decide
lemma pairCorners_table_25 : X0 25=X5 25 := by decide
lemma pairCorners_table_26 : X0 26=X5 26 := by decide
lemma pairCorners_table_27 : X0 27=X5 27 := by decide
lemma pairCorners_table_28 : X0 28=X5 28 := by decide
lemma pairCorners_table_29 : X0 29=X5 29 := by decide
lemma pairCorners_table_30 : X0 30=X5 30 := by decide
lemma pairCorners_table_31 : X0 31=X5 31 := by decide
lemma pairCorners_table_32 : X0 32=X5 32 := by decide
theorem pairCorners_table (e : Fin 33) : X0 e=X5 e := by
  fin_cases e
  · exact pairCorners_table_0
  · exact pairCorners_table_1
  · exact pairCorners_table_2
  · exact pairCorners_table_3
  · exact pairCorners_table_4
  · exact pairCorners_table_5
  · exact pairCorners_table_6
  · exact pairCorners_table_7
  · exact pairCorners_table_8
  · exact pairCorners_table_9
  · exact pairCorners_table_10
  · exact pairCorners_table_11
  · exact pairCorners_table_12
  · exact pairCorners_table_13
  · exact pairCorners_table_14
  · exact pairCorners_table_15
  · exact pairCorners_table_16
  · exact pairCorners_table_17
  · exact pairCorners_table_18
  · exact pairCorners_table_19
  · exact pairCorners_table_20
  · exact pairCorners_table_21
  · exact pairCorners_table_22
  · exact pairCorners_table_23
  · exact pairCorners_table_24
  · exact pairCorners_table_25
  · exact pairCorners_table_26
  · exact pairCorners_table_27
  · exact pairCorners_table_28
  · exact pairCorners_table_29
  · exact pairCorners_table_30
  · exact pairCorners_table_31
  · exact pairCorners_table_32
theorem cornerPair_ne (k : X3) : X7 k≠X6 k := by
  intro h
  have he := facePair_injective k.1 h
  have hn : ∀ k : Fin 3,X39 k≠X34 k := by decide
  exact hn k.2 he
lemma pairCorners_inter_0_0 : X0 (X7 (0,0)) ∩ X0 (X6 (0,0))={(0,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_0_1 : X0 (X7 (0,1)) ∩ X0 (X6 (0,1))={(0,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_0_2 : X0 (X7 (0,2)) ∩ X0 (X6 (0,2))={(0,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_1_0 : X0 (X7 (1,0)) ∩ X0 (X6 (1,0))={(1,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_1_1 : X0 (X7 (1,1)) ∩ X0 (X6 (1,1))={(1,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_1_2 : X0 (X7 (1,2)) ∩ X0 (X6 (1,2))={(1,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_2_0 : X0 (X7 (2,0)) ∩ X0 (X6 (2,0))={(2,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_2_1 : X0 (X7 (2,1)) ∩ X0 (X6 (2,1))={(2,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_2_2 : X0 (X7 (2,2)) ∩ X0 (X6 (2,2))={(2,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_3_0 : X0 (X7 (3,0)) ∩ X0 (X6 (3,0))={(3,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_3_1 : X0 (X7 (3,1)) ∩ X0 (X6 (3,1))={(3,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_3_2 : X0 (X7 (3,2)) ∩ X0 (X6 (3,2))={(3,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_4_0 : X0 (X7 (4,0)) ∩ X0 (X6 (4,0))={(4,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_4_1 : X0 (X7 (4,1)) ∩ X0 (X6 (4,1))={(4,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_4_2 : X0 (X7 (4,2)) ∩ X0 (X6 (4,2))={(4,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_5_0 : X0 (X7 (5,0)) ∩ X0 (X6 (5,0))={(5,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_5_1 : X0 (X7 (5,1)) ∩ X0 (X6 (5,1))={(5,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_5_2 : X0 (X7 (5,2)) ∩ X0 (X6 (5,2))={(5,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_6_0 : X0 (X7 (6,0)) ∩ X0 (X6 (6,0))={(6,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_6_1 : X0 (X7 (6,1)) ∩ X0 (X6 (6,1))={(6,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_6_2 : X0 (X7 (6,2)) ∩ X0 (X6 (6,2))={(6,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_7_0 : X0 (X7 (7,0)) ∩ X0 (X6 (7,0))={(7,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_7_1 : X0 (X7 (7,1)) ∩ X0 (X6 (7,1))={(7,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_7_2 : X0 (X7 (7,2)) ∩ X0 (X6 (7,2))={(7,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_8_0 : X0 (X7 (8,0)) ∩ X0 (X6 (8,0))={(8,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_8_1 : X0 (X7 (8,1)) ∩ X0 (X6 (8,1))={(8,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_8_2 : X0 (X7 (8,2)) ∩ X0 (X6 (8,2))={(8,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_9_0 : X0 (X7 (9,0)) ∩ X0 (X6 (9,0))={(9,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_9_1 : X0 (X7 (9,1)) ∩ X0 (X6 (9,1))={(9,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_9_2 : X0 (X7 (9,2)) ∩ X0 (X6 (9,2))={(9,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_10_0 : X0 (X7 (10,0)) ∩ X0 (X6 (10,0))={(10,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_10_1 : X0 (X7 (10,1)) ∩ X0 (X6 (10,1))={(10,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_10_2 : X0 (X7 (10,2)) ∩ X0 (X6 (10,2))={(10,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_11_0 : X0 (X7 (11,0)) ∩ X0 (X6 (11,0))={(11,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_11_1 : X0 (X7 (11,1)) ∩ X0 (X6 (11,1))={(11,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_11_2 : X0 (X7 (11,2)) ∩ X0 (X6 (11,2))={(11,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_12_0 : X0 (X7 (12,0)) ∩ X0 (X6 (12,0))={(12,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_12_1 : X0 (X7 (12,1)) ∩ X0 (X6 (12,1))={(12,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_12_2 : X0 (X7 (12,2)) ∩ X0 (X6 (12,2))={(12,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_13_0 : X0 (X7 (13,0)) ∩ X0 (X6 (13,0))={(13,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_13_1 : X0 (X7 (13,1)) ∩ X0 (X6 (13,1))={(13,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_13_2 : X0 (X7 (13,2)) ∩ X0 (X6 (13,2))={(13,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_14_0 : X0 (X7 (14,0)) ∩ X0 (X6 (14,0))={(14,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_14_1 : X0 (X7 (14,1)) ∩ X0 (X6 (14,1))={(14,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_14_2 : X0 (X7 (14,2)) ∩ X0 (X6 (14,2))={(14,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_15_0 : X0 (X7 (15,0)) ∩ X0 (X6 (15,0))={(15,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_15_1 : X0 (X7 (15,1)) ∩ X0 (X6 (15,1))={(15,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_15_2 : X0 (X7 (15,2)) ∩ X0 (X6 (15,2))={(15,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_16_0 : X0 (X7 (16,0)) ∩ X0 (X6 (16,0))={(16,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_16_1 : X0 (X7 (16,1)) ∩ X0 (X6 (16,1))={(16,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_16_2 : X0 (X7 (16,2)) ∩ X0 (X6 (16,2))={(16,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_17_0 : X0 (X7 (17,0)) ∩ X0 (X6 (17,0))={(17,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_17_1 : X0 (X7 (17,1)) ∩ X0 (X6 (17,1))={(17,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_17_2 : X0 (X7 (17,2)) ∩ X0 (X6 (17,2))={(17,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_18_0 : X0 (X7 (18,0)) ∩ X0 (X6 (18,0))={(18,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_18_1 : X0 (X7 (18,1)) ∩ X0 (X6 (18,1))={(18,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_18_2 : X0 (X7 (18,2)) ∩ X0 (X6 (18,2))={(18,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_19_0 : X0 (X7 (19,0)) ∩ X0 (X6 (19,0))={(19,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_19_1 : X0 (X7 (19,1)) ∩ X0 (X6 (19,1))={(19,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_19_2 : X0 (X7 (19,2)) ∩ X0 (X6 (19,2))={(19,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_20_0 : X0 (X7 (20,0)) ∩ X0 (X6 (20,0))={(20,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_20_1 : X0 (X7 (20,1)) ∩ X0 (X6 (20,1))={(20,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_20_2 : X0 (X7 (20,2)) ∩ X0 (X6 (20,2))={(20,2)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_21_0 : X0 (X7 (21,0)) ∩ X0 (X6 (21,0))={(21,0)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_21_1 : X0 (X7 (21,1)) ∩ X0 (X6 (21,1))={(21,1)} := by
  simp only [pairCorners_table]
  decide
lemma pairCorners_inter_21_2 : X0 (X7 (21,2)) ∩ X0 (X6 (21,2))={(21,2)} := by
  simp only [pairCorners_table]
  decide
theorem pairCorners_inter (k : X3) : X0 (X7 k) ∩ X0 (X6 k)={k} := by
  rcases k with ⟨j,k⟩
  fin_cases j <;> fin_cases k
  · exact pairCorners_inter_0_0
  · exact pairCorners_inter_0_1
  · exact pairCorners_inter_0_2
  · exact pairCorners_inter_1_0
  · exact pairCorners_inter_1_1
  · exact pairCorners_inter_1_2
  · exact pairCorners_inter_2_0
  · exact pairCorners_inter_2_1
  · exact pairCorners_inter_2_2
  · exact pairCorners_inter_3_0
  · exact pairCorners_inter_3_1
  · exact pairCorners_inter_3_2
  · exact pairCorners_inter_4_0
  · exact pairCorners_inter_4_1
  · exact pairCorners_inter_4_2
  · exact pairCorners_inter_5_0
  · exact pairCorners_inter_5_1
  · exact pairCorners_inter_5_2
  · exact pairCorners_inter_6_0
  · exact pairCorners_inter_6_1
  · exact pairCorners_inter_6_2
  · exact pairCorners_inter_7_0
  · exact pairCorners_inter_7_1
  · exact pairCorners_inter_7_2
  · exact pairCorners_inter_8_0
  · exact pairCorners_inter_8_1
  · exact pairCorners_inter_8_2
  · exact pairCorners_inter_9_0
  · exact pairCorners_inter_9_1
  · exact pairCorners_inter_9_2
  · exact pairCorners_inter_10_0
  · exact pairCorners_inter_10_1
  · exact pairCorners_inter_10_2
  · exact pairCorners_inter_11_0
  · exact pairCorners_inter_11_1
  · exact pairCorners_inter_11_2
  · exact pairCorners_inter_12_0
  · exact pairCorners_inter_12_1
  · exact pairCorners_inter_12_2
  · exact pairCorners_inter_13_0
  · exact pairCorners_inter_13_1
  · exact pairCorners_inter_13_2
  · exact pairCorners_inter_14_0
  · exact pairCorners_inter_14_1
  · exact pairCorners_inter_14_2
  · exact pairCorners_inter_15_0
  · exact pairCorners_inter_15_1
  · exact pairCorners_inter_15_2
  · exact pairCorners_inter_16_0
  · exact pairCorners_inter_16_1
  · exact pairCorners_inter_16_2
  · exact pairCorners_inter_17_0
  · exact pairCorners_inter_17_1
  · exact pairCorners_inter_17_2
  · exact pairCorners_inter_18_0
  · exact pairCorners_inter_18_1
  · exact pairCorners_inter_18_2
  · exact pairCorners_inter_19_0
  · exact pairCorners_inter_19_1
  · exact pairCorners_inter_19_2
  · exact pairCorners_inter_20_0
  · exact pairCorners_inter_20_1
  · exact pairCorners_inter_20_2
  · exact pairCorners_inter_21_0
  · exact pairCorners_inter_21_1
  · exact pairCorners_inter_21_2
theorem pairCorners_card (e : Fin 33) : (X0 e).card=4 := by
  rw [pairCorners_table]
  have ht : ∀ e,(X5 e).card=4 := by decide
  exact ht e

theorem cornerPairL_mem (k : X3) : k∈X0 (X7 k) := (pairCorners_mem _ _).mpr (Or.inl rfl)
theorem cornerPairR_mem (k : X3) : k∈X0 (X6 k) := (pairCorners_mem _ _).mpr (Or.inr rfl)

theorem cornerGamma_nonempty (k : X3) : X32 k≠∅ := by
  intro he
  have he : X0 (X7 k)=X0 (X6 k) := Finset.symmDiff_eq_empty.mp he
  have hi := pairCorners_inter k
  rw [he,Finset.inter_self] at hi
  have hc := pairCorners_card (X6 k)
  rw [hi] at hc
  simp at hc

theorem cornerMax_not_sub (k : X3) : ¬X1 k⊆X32 k := by
  intro h
  have hk := h (Finset.mem_union_left _ (cornerPairL_mem k))
  have hn : k∉X32 k := by
    simp only [X32,Finset.mem_symmDiff,cornerPairL_mem,cornerPairR_mem,not_true_eq_false,and_false,or_self,not_false_eq_true]
  exact hn hk
lemma supportIntersect_0 : X1 (2,0) ∩ X1 (2,1) ∩ X1 (3,0) ∩ X1 (3,1)=X0 0 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_0 (k : X3) : (∀ b∈X0 0,k∈X1 b) ↔ k∈X0 0 := by
  have h := Finset.ext_iff.mp supportIntersect_0 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_0] at h ⊢
  change (∀ b∈{(2,0),(2,1),(3,0),(3,1)},k∈X1 b) ↔ k∈X5 0
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_1 : X1 (0,0) ∩ X1 (0,2) ∩ X1 (2,0) ∩ X1 (2,2)=X0 1 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_1 (k : X3) : (∀ b∈X0 1,k∈X1 b) ↔ k∈X0 1 := by
  have h := Finset.ext_iff.mp supportIntersect_1 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_1] at h ⊢
  change (∀ b∈{(0,0),(0,2),(2,0),(2,2)},k∈X1 b) ↔ k∈X5 1
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_2 : X1 (2,1) ∩ X1 (2,2) ∩ X1 (8,0) ∩ X1 (8,1)=X0 2 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_2 (k : X3) : (∀ b∈X0 2,k∈X1 b) ↔ k∈X0 2 := by
  have h := Finset.ext_iff.mp supportIntersect_2 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_2] at h ⊢
  change (∀ b∈{(2,1),(2,2),(8,0),(8,1)},k∈X1 b) ↔ k∈X5 2
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_3 : X1 (1,0) ∩ X1 (1,2) ∩ X1 (3,0) ∩ X1 (3,2)=X0 3 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_3 (k : X3) : (∀ b∈X0 3,k∈X1 b) ↔ k∈X0 3 := by
  have h := Finset.ext_iff.mp supportIntersect_3 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_3] at h ⊢
  change (∀ b∈{(1,0),(1,2),(3,0),(3,2)},k∈X1 b) ↔ k∈X5 3
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_4 : X1 (3,1) ∩ X1 (3,2) ∩ X1 (9,0) ∩ X1 (9,2)=X0 4 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_4 (k : X3) : (∀ b∈X0 4,k∈X1 b) ↔ k∈X0 4 := by
  have h := Finset.ext_iff.mp supportIntersect_4 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_4] at h ⊢
  change (∀ b∈{(3,1),(3,2),(9,0),(9,2)},k∈X1 b) ↔ k∈X5 4
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_5 : X1 (0,0) ∩ X1 (0,1) ∩ X1 (1,0) ∩ X1 (1,1)=X0 5 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_5 (k : X3) : (∀ b∈X0 5,k∈X1 b) ↔ k∈X0 5 := by
  have h := Finset.ext_iff.mp supportIntersect_5 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_5] at h ⊢
  change (∀ b∈{(0,0),(0,1),(1,0),(1,1)},k∈X1 b) ↔ k∈X5 5
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_6 : X1 (0,1) ∩ X1 (0,2) ∩ X1 (4,0) ∩ X1 (4,1)=X0 6 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_6 (k : X3) : (∀ b∈X0 6,k∈X1 b) ↔ k∈X0 6 := by
  have h := Finset.ext_iff.mp supportIntersect_6 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_6] at h ⊢
  change (∀ b∈{(0,1),(0,2),(4,0),(4,1)},k∈X1 b) ↔ k∈X5 6
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_7 : X1 (8,0) ∩ X1 (8,2) ∩ X1 (9,0) ∩ X1 (9,1)=X0 7 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_7 (k : X3) : (∀ b∈X0 7,k∈X1 b) ↔ k∈X0 7 := by
  have h := Finset.ext_iff.mp supportIntersect_7 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_7] at h ⊢
  change (∀ b∈{(8,0),(8,2),(9,0),(9,1)},k∈X1 b) ↔ k∈X5 7
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_8 : X1 (8,1) ∩ X1 (8,2) ∩ X1 (10,0) ∩ X1 (10,1)=X0 8 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_8 (k : X3) : (∀ b∈X0 8,k∈X1 b) ↔ k∈X0 8 := by
  have h := Finset.ext_iff.mp supportIntersect_8 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_8] at h ⊢
  change (∀ b∈{(8,1),(8,2),(10,0),(10,1)},k∈X1 b) ↔ k∈X5 8
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_9 : X1 (1,1) ∩ X1 (1,2) ∩ X1 (7,0) ∩ X1 (7,1)=X0 9 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_9 (k : X3) : (∀ b∈X0 9,k∈X1 b) ↔ k∈X0 9 := by
  have h := Finset.ext_iff.mp supportIntersect_9 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_9] at h ⊢
  change (∀ b∈{(1,1),(1,2),(7,0),(7,1)},k∈X1 b) ↔ k∈X5 9
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_10 : X1 (9,1) ∩ X1 (9,2) ∩ X1 (12,0) ∩ X1 (12,2)=X0 10 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_10 (k : X3) : (∀ b∈X0 10,k∈X1 b) ↔ k∈X0 10 := by
  have h := Finset.ext_iff.mp supportIntersect_10 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_10] at h ⊢
  change (∀ b∈{(9,1),(9,2),(12,0),(12,2)},k∈X1 b) ↔ k∈X5 10
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_11 : X1 (4,0) ∩ X1 (4,2) ∩ X1 (5,0) ∩ X1 (5,2)=X0 11 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_11 (k : X3) : (∀ b∈X0 11,k∈X1 b) ↔ k∈X0 11 := by
  have h := Finset.ext_iff.mp supportIntersect_11 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_11] at h ⊢
  change (∀ b∈{(4,0),(4,2),(5,0),(5,2)},k∈X1 b) ↔ k∈X5 11
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_12 : X1 (4,1) ∩ X1 (4,2) ∩ X1 (11,0) ∩ X1 (11,1)=X0 12 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_12 (k : X3) : (∀ b∈X0 12,k∈X1 b) ↔ k∈X0 12 := by
  have h := Finset.ext_iff.mp supportIntersect_12 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_12] at h ⊢
  change (∀ b∈{(4,1),(4,2),(11,0),(11,1)},k∈X1 b) ↔ k∈X5 12
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_13 : X1 (10,0) ∩ X1 (10,2) ∩ X1 (11,0) ∩ X1 (11,2)=X0 13 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_13 (k : X3) : (∀ b∈X0 13,k∈X1 b) ↔ k∈X0 13 := by
  have h := Finset.ext_iff.mp supportIntersect_13 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_13] at h ⊢
  change (∀ b∈{(10,0),(10,2),(11,0),(11,2)},k∈X1 b) ↔ k∈X5 13
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_14 : X1 (10,1) ∩ X1 (10,2) ∩ X1 (13,0) ∩ X1 (13,2)=X0 14 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_14 (k : X3) : (∀ b∈X0 14,k∈X1 b) ↔ k∈X0 14 := by
  have h := Finset.ext_iff.mp supportIntersect_14 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_14] at h ⊢
  change (∀ b∈{(10,1),(10,2),(13,0),(13,2)},k∈X1 b) ↔ k∈X5 14
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_15 : X1 (6,0) ∩ X1 (6,2) ∩ X1 (7,0) ∩ X1 (7,2)=X0 15 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_15 (k : X3) : (∀ b∈X0 15,k∈X1 b) ↔ k∈X0 15 := by
  have h := Finset.ext_iff.mp supportIntersect_15 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_15] at h ⊢
  change (∀ b∈{(6,0),(6,2),(7,0),(7,2)},k∈X1 b) ↔ k∈X5 15
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_16 : X1 (7,1) ∩ X1 (7,2) ∩ X1 (21,1) ∩ X1 (21,2)=X0 16 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_16 (k : X3) : (∀ b∈X0 16,k∈X1 b) ↔ k∈X0 16 := by
  have h := Finset.ext_iff.mp supportIntersect_16 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_16] at h ⊢
  change (∀ b∈{(7,1),(7,2),(21,1),(21,2)},k∈X1 b) ↔ k∈X5 16
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_17 : X1 (12,0) ∩ X1 (12,1) ∩ X1 (13,0) ∩ X1 (13,1)=X0 17 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_17 (k : X3) : (∀ b∈X0 17,k∈X1 b) ↔ k∈X0 17 := by
  have h := Finset.ext_iff.mp supportIntersect_17 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_17] at h ⊢
  change (∀ b∈{(12,0),(12,1),(13,0),(13,1)},k∈X1 b) ↔ k∈X5 17
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_18 : X1 (12,1) ∩ X1 (12,2) ∩ X1 (21,0) ∩ X1 (21,1)=X0 18 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_18 (k : X3) : (∀ b∈X0 18,k∈X1 b) ↔ k∈X0 18 := by
  have h := Finset.ext_iff.mp supportIntersect_18 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_18] at h ⊢
  change (∀ b∈{(12,1),(12,2),(21,0),(21,1)},k∈X1 b) ↔ k∈X5 18
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_19 : X1 (5,0) ∩ X1 (5,1) ∩ X1 (6,0) ∩ X1 (6,1)=X0 19 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_19 (k : X3) : (∀ b∈X0 19,k∈X1 b) ↔ k∈X0 19 := by
  have h := Finset.ext_iff.mp supportIntersect_19 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_19] at h ⊢
  change (∀ b∈{(5,0),(5,1),(6,0),(6,1)},k∈X1 b) ↔ k∈X5 19
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_20 : X1 (5,1) ∩ X1 (5,2) ∩ X1 (16,1) ∩ X1 (16,2)=X0 20 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_20 (k : X3) : (∀ b∈X0 20,k∈X1 b) ↔ k∈X0 20 := by
  have h := Finset.ext_iff.mp supportIntersect_20 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_20] at h ⊢
  change (∀ b∈{(5,1),(5,2),(16,1),(16,2)},k∈X1 b) ↔ k∈X5 20
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_21 : X1 (11,1) ∩ X1 (11,2) ∩ X1 (17,1) ∩ X1 (17,2)=X0 21 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_21 (k : X3) : (∀ b∈X0 21,k∈X1 b) ↔ k∈X0 21 := by
  have h := Finset.ext_iff.mp supportIntersect_21 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_21] at h ⊢
  change (∀ b∈{(11,1),(11,2),(17,1),(17,2)},k∈X1 b) ↔ k∈X5 21
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_22 : X1 (13,1) ∩ X1 (13,2) ∩ X1 (19,1) ∩ X1 (19,2)=X0 22 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_22 (k : X3) : (∀ b∈X0 22,k∈X1 b) ↔ k∈X0 22 := by
  have h := Finset.ext_iff.mp supportIntersect_22 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_22] at h ⊢
  change (∀ b∈{(13,1),(13,2),(19,1),(19,2)},k∈X1 b) ↔ k∈X5 22
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_23 : X1 (6,1) ∩ X1 (6,2) ∩ X1 (18,1) ∩ X1 (18,2)=X0 23 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_23 (k : X3) : (∀ b∈X0 23,k∈X1 b) ↔ k∈X0 23 := by
  have h := Finset.ext_iff.mp supportIntersect_23 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_23] at h ⊢
  change (∀ b∈{(6,1),(6,2),(18,1),(18,2)},k∈X1 b) ↔ k∈X5 23
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_24 : X1 (20,1) ∩ X1 (20,2) ∩ X1 (21,0) ∩ X1 (21,2)=X0 24 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_24 (k : X3) : (∀ b∈X0 24,k∈X1 b) ↔ k∈X0 24 := by
  have h := Finset.ext_iff.mp supportIntersect_24 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_24] at h ⊢
  change (∀ b∈{(20,1),(20,2),(21,0),(21,2)},k∈X1 b) ↔ k∈X5 24
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_25 : X1 (14,0) ∩ X1 (14,2) ∩ X1 (16,0) ∩ X1 (16,1)=X0 25 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_25 (k : X3) : (∀ b∈X0 25,k∈X1 b) ↔ k∈X0 25 := by
  have h := Finset.ext_iff.mp supportIntersect_25 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_25] at h ⊢
  change (∀ b∈{(14,0),(14,2),(16,0),(16,1)},k∈X1 b) ↔ k∈X5 25
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_26 : X1 (16,0) ∩ X1 (16,2) ∩ X1 (17,0) ∩ X1 (17,1)=X0 26 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_26 (k : X3) : (∀ b∈X0 26,k∈X1 b) ↔ k∈X0 26 := by
  have h := Finset.ext_iff.mp supportIntersect_26 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_26] at h ⊢
  change (∀ b∈{(16,0),(16,2),(17,0),(17,1)},k∈X1 b) ↔ k∈X5 26
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_27 : X1 (15,0) ∩ X1 (15,2) ∩ X1 (17,0) ∩ X1 (17,2)=X0 27 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_27 (k : X3) : (∀ b∈X0 27,k∈X1 b) ↔ k∈X0 27 := by
  have h := Finset.ext_iff.mp supportIntersect_27 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_27] at h ⊢
  change (∀ b∈{(15,0),(15,2),(17,0),(17,2)},k∈X1 b) ↔ k∈X5 27
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_28 : X1 (19,0) ∩ X1 (19,1) ∩ X1 (20,0) ∩ X1 (20,1)=X0 28 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_28 (k : X3) : (∀ b∈X0 28,k∈X1 b) ↔ k∈X0 28 := by
  have h := Finset.ext_iff.mp supportIntersect_28 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_28] at h ⊢
  change (∀ b∈{(19,0),(19,1),(20,0),(20,1)},k∈X1 b) ↔ k∈X5 28
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_29 : X1 (15,1) ∩ X1 (15,2) ∩ X1 (19,0) ∩ X1 (19,2)=X0 29 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_29 (k : X3) : (∀ b∈X0 29,k∈X1 b) ↔ k∈X0 29 := by
  have h := Finset.ext_iff.mp supportIntersect_29 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_29] at h ⊢
  change (∀ b∈{(15,1),(15,2),(19,0),(19,2)},k∈X1 b) ↔ k∈X5 29
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_30 : X1 (14,1) ∩ X1 (14,2) ∩ X1 (18,0) ∩ X1 (18,1)=X0 30 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_30 (k : X3) : (∀ b∈X0 30,k∈X1 b) ↔ k∈X0 30 := by
  have h := Finset.ext_iff.mp supportIntersect_30 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_30] at h ⊢
  change (∀ b∈{(14,1),(14,2),(18,0),(18,1)},k∈X1 b) ↔ k∈X5 30
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_31 : X1 (18,0) ∩ X1 (18,2) ∩ X1 (20,0) ∩ X1 (20,2)=X0 31 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_31 (k : X3) : (∀ b∈X0 31,k∈X1 b) ↔ k∈X0 31 := by
  have h := Finset.ext_iff.mp supportIntersect_31 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_31] at h ⊢
  change (∀ b∈{(18,0),(18,2),(20,0),(20,2)},k∈X1 b) ↔ k∈X5 31
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
lemma supportIntersect_32 : X1 (14,0) ∩ X1 (14,1) ∩ X1 (15,0) ∩ X1 (15,1)=X0 32 := by
  simp only [X1,pairCorners_table]
  decide
lemma corner_support_32 (k : X3) : (∀ b∈X0 32,k∈X1 b) ↔ k∈X0 32 := by
  have h := Finset.ext_iff.mp supportIntersect_32 k
  simp only [Finset.mem_inter] at h
  rw [pairCorners_table_32] at h ⊢
  change (∀ b∈{(14,0),(14,1),(15,0),(15,1)},k∈X1 b) ↔ k∈X5 32
  simp only [Finset.mem_insert,Finset.mem_singleton,forall_eq_or_imp,forall_eq]
  tauto
theorem corner_support (e : Fin 33) (k : X3) : (∀ b∈X0 e,k∈X1 b) ↔ k∈X0 e := by
  fin_cases e
  · exact corner_support_0 k
  · exact corner_support_1 k
  · exact corner_support_2 k
  · exact corner_support_3 k
  · exact corner_support_4 k
  · exact corner_support_5 k
  · exact corner_support_6 k
  · exact corner_support_7 k
  · exact corner_support_8 k
  · exact corner_support_9 k
  · exact corner_support_10 k
  · exact corner_support_11 k
  · exact corner_support_12 k
  · exact corner_support_13 k
  · exact corner_support_14 k
  · exact corner_support_15 k
  · exact corner_support_16 k
  · exact corner_support_17 k
  · exact corner_support_18 k
  · exact corner_support_19 k
  · exact corner_support_20 k
  · exact corner_support_21 k
  · exact corner_support_22 k
  · exact corner_support_23 k
  · exact corner_support_24 k
  · exact corner_support_25 k
  · exact corner_support_26 k
  · exact corner_support_27 k
  · exact corner_support_28 k
  · exact corner_support_29 k
  · exact corner_support_30 k
  · exact corner_support_31 k
  · exact corner_support_32 k

theorem cornerGamma_sub (k : X3) : X32 k⊆X1 k :=
  Finset.symmDiff_subset_union

def X49 (k : X3) : ℝ := if k=(0,0) then -1 else 1
lemma cornerSigma_abs (k : X3) : |X49 k|=1 := by unfold X49; split <;> norm_num
noncomputable def X55 (k : X3) : X2 (X9 X3) :=
  X65 (X1 k) (X32 k) (cornerGamma_nonempty k) (X49 k/2)
    (by rw [abs_div,cornerSigma_abs]; norm_num)
lemma cornerLaw_zero (k : X3) (α : Finset X3) (hα : α≠∅) :
    (X55 k).mean (X11 α)=0 :=
  baseActivation_zero _ _ _ _ (cornerGamma_sub k) _ _ hα
lemma cornerLaw_moment (k : X3) (α β : Finset X3) :
    X10 (X55 k) α β=
    (1/2)*(if α∪β⊆X1 k then (if α=β then 1 else 0)+(X49 k/2)*(if α ∆ β=X32 k then 1 else 0) else 0)+
    (1/2)*(if α∪β⊆X32 k then (if α=β then 1 else 0)-(X49 k/2)*(if α ∆ β=X32 k then 1 else 0) else 0) :=
  baseActivation_moment ..
lemma cornerLaw_support (k : X3) (α β : Finset X3)
    (h : X10 (X55 k) α β≠0) : α∪β⊆X1 k := by
  by_contra hn
  have hn' : ¬α∪β⊆X32 k := fun h => hn (h.trans (cornerGamma_sub k))
  rw [cornerLaw_moment] at h
  simp only [hn,hn',ite_false,mul_zero,add_zero,ne_self_iff_false] at h
lemma cornerLaw_disjoint (k : X3) (α β : Finset X3)
    (hd : Disjoint α β) (hn : α∪β≠∅) : X10 (X55 k) α β=0 :=
  activationMoment_disjoint _ (cornerLaw_zero k) α β hd hn
lemma cornerLaw_value (k : X3) :
    X10 (X55 k) (X0 (X7 k)) (X0 (X6 k))=X49 k/4 := by
  have hn : X0 (X7 k)≠X0 (X6 k) := by
    intro h
    have hi := pairCorners_inter k
    rw [h,Finset.inter_self] at hi
    have hc := pairCorners_card (X6 k)
    rw [hi] at hc
    simp at hc
  rw [cornerLaw_moment]
  change (1/2)*(if X1 k⊆X1 k then (if _ then 1 else 0)+(X49 k/2)*(if X32 k=X32 k then 1 else 0) else 0)+
    (1/2)*(if X1 k⊆X32 k then (if _ then 1 else 0)-(X49 k/2)*(if X32 k=X32 k then 1 else 0) else 0)=_
  simp only [le_refl,ite_true,hn,ite_false,cornerMax_not_sub,mul_one,zero_add,mul_zero,add_zero]
  ring
end SidorenkoCounterexample

end

end OAI

namespace OAI


section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators symmDiff
section Coefficients
variable {K : Type*} [Fintype K] [DecidableEq K]
noncomputable def X25 (A : X3 → Finset K → Finset K → ℝ) (α : Fin 33 → Finset K) : ℝ :=
  ∏ k,A k (α (X7 k)) (α (X6 k))
noncomputable def X53 : Finset (Fin 33 → Finset K) := Finset.univ.filter (fun α => ∀ e,α e≠∅)
lemma mem_nonemptyLabels (α : Fin 33 → Finset K) : α∈X53 ↔ ∀ e,α e≠∅ := by
  simp only [X53,Finset.mem_filter,Finset.mem_univ,true_and]
noncomputable def X18 (A : X3 → Finset K → Finset K → ℝ) : ℝ :=
  ∑ α∈X53,X25 A α

omit [Fintype K] [DecidableEq K] in
lemma labelProduct_nonzero (A : X3 → Finset K → Finset K → ℝ) (α : Fin 33 → Finset K)
    (h : X25 A α≠0) (k : X3) : A k (α (X7 k)) (α (X6 k))≠0 :=
  (Finset.prod_ne_zero_iff.mp h) k (Finset.mem_univ k)

lemma empty_propagation (P : Fin 33 → Prop) (hs : ∀ j p q,P (X27 j p) ↔ P (X27 j q)) :
    ∀ e,P e ↔ P 0 := by
  have hstep (e : Fin 33) : P e ↔ P (pairParent e) := by
    obtain ⟨i,hi⟩ := (facePair_correct (X69 e) e).mp (pairBridge_self e)
    obtain ⟨k,hk⟩ := (facePair_correct (X69 e) (pairParent e)).mp (pairBridge_parent e)
    simpa only [hi,hk] using hs (X69 e) i k
  have hmain : ∀ m,∀ e : Fin 33,e.val=m → (P e ↔ P 0) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro e hem
      by_cases he : e=0
      · subst e; rfl
      · exact (hstep e).trans (ih _ (by simpa only [hem] using pairParent_lt e he) _ rfl)
  intro e; exact hmain e.val e rfl

lemma labelProduct_empty_dichotomy (p : X3 → X2 (X9 K))
    (hp : ∀ k α,α≠∅ → (p k).mean (X11 α)=0) (α : Fin 33 → Finset K)
    (h : X25 (fun k => X10 (p k)) α≠0) :
    (∀ e,α e=∅) ∨ (∀ e,α e≠∅) := by
  have hs (k : X3) : α (X7 k)=∅ ↔ α (X6 k)=∅ := by
    have hn := labelProduct_nonzero _ _ h k
    constructor
    · intro he
      by_contra hr
      rw [he,X10] at hn
      simp only [activationPhi_empty,one_mul] at hn
      exact hn (hp k _ hr)
    · intro he
      by_contra hl
      rw [he,X10] at hn
      simp only [activationPhi_empty,mul_one] at hn
      exact hn (hp k _ hl)
  have hf (j : Fin 22) (a b : Fin 3) : α (X27 j a)=∅ ↔ α (X27 j b)=∅ := by
    have h0 := hs (j,0); have h1 := hs (j,1); have h2 := hs (j,2)
    change (α (X27 j 0)=∅ ↔ α (X27 j 1)=∅) at h0
    change (α (X27 j 0)=∅ ↔ α (X27 j 2)=∅) at h1
    change (α (X27 j 1)=∅ ↔ α (X27 j 2)=∅) at h2
    fin_cases a <;> fin_cases b <;> tauto
  have ht := empty_propagation (fun e => α e=∅) hf
  by_cases hz : α 0=∅
  · exact Or.inl (fun e => (ht e).mpr hz)
  · exact Or.inr (fun e he => hz ((ht e).mp he))

lemma allCoefficient_eq (p : X3 → X2 (X9 K))
    (hp : ∀ k α,α≠∅ → (p k).mean (X11 α)=0) :
    (∑ α : Fin 33 → Finset K,X25 (fun k => X10 (p k)) α)=
      1+X18 (fun k => X10 (p k)) := by
  classical
  let z : Fin 33 → Finset K := fun _ => ∅
  have hz : z∉(X53 : Finset (Fin 33 → Finset K)) := by simp [X53,z]
  have hi : (insert z X53 : Finset (Fin 33 → Finset K))⊆Finset.univ := Finset.subset_univ _
  have he := Finset.sum_subset hi (f := X25 (fun k => X10 (p k)))
  rw [←he,Finset.sum_insert hz]
  · simp [X25,z,X18]
  · intro α _ hα
    by_contra hn
    rcases labelProduct_empty_dichotomy p hp α hn with h|h
    · have : α=z := funext h
      exact hα (by simp [this])
    · exact hα (Finset.mem_insert_of_mem (by simpa [X53] using h))
lemma activeCoefficient_unique (A : X3 → Finset K → Finset K → ℝ)
    (α₀ : Fin 33 → Finset K) (h₀ : ∀ e,α₀ e≠∅)
    (hu : ∀ α,(∀ e,α e≠∅) → X25 A α≠0 → α=α₀) :
    X18 A=X25 A α₀ := by
  unfold X18
  apply Finset.sum_eq_single α₀
  · intro α hα hne
    by_contra hn
    exact hne (hu α ((mem_nonemptyLabels α).mp hα) hn)
  · intro hn; exact (hn ((mem_nonemptyLabels α₀).mpr h₀)).elim

end Coefficients

lemma identity_labels_forced (α : Fin 33 → Finset X3) (hne : ∀ e,α e≠∅)
    (h : X25 (fun k => X10 (X55 k)) α≠0) : α=X0 := by
  have hl (k : X3) := labelProduct_nonzero _ _ h k
  have hsub (e : Fin 33) : α e⊆X0 e := by
    intro k hk
    apply (corner_support e k).mp
    intro b hb
    have hs := cornerLaw_support b _ _ (hl b)
    rcases (pairCorners_mem b e).mp hb with hb|hb
    · exact hs (Finset.mem_union_left _ (by simpa only [hb] using hk))
    · exact hs (Finset.mem_union_right _ (by simpa only [hb] using hk))
  have hmem (k : X3) : k∈α (X7 k) ∧ k∈α (X6 k) := by
    have hd : ¬Disjoint (α (X7 k)) (α (X6 k)) := by
      intro hd
      apply hl k
      exact cornerLaw_disjoint k _ _ hd (fun he => hne _ ((Finset.union_eq_empty.mp he).1))
    obtain ⟨b,hbl,hbr⟩ := Finset.not_disjoint_iff.mp hd
    have hb : b∈X0 (X7 k) ∩ X0 (X6 k) :=
      Finset.mem_inter.mpr ⟨hsub _ hbl,hsub _ hbr⟩
    rw [pairCorners_inter,Finset.mem_singleton] at hb
    simpa only [hb] using And.intro hbl hbr
  funext e
  apply Finset.Subset.antisymm (hsub e)
  intro k hk
  rcases (pairCorners_mem k e).mp hk with hk|hk
  · simpa only [hk] using (hmem k).1
  · simpa only [hk] using (hmem k).2

lemma identity_labelProduct : X25 (fun k => X10 (X55 k)) X0= -(1/4:ℝ)^66 := by
  unfold X25
  simp_rw [cornerLaw_value,div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  have hs : (∏ k : X3,X49 k)= -1 := by
    rw [Finset.prod_eq_single (0,0)]
    · simp [X49]
    · intro b _ hb; simp [X49,hb]
    · simp
  rw [hs]
  simp [Fintype.card_prod]

lemma pairCorners_nonempty (e : Fin 33) : X0 e≠∅ := by
  intro he
  have := pairCorners_card e
  rw [he] at this
  simp at this

lemma identity_activeCoefficient : X18 (fun k => X10 (X55 k))= -(1/4:ℝ)^66 := by
  rw [activeCoefficient_unique _ X0 pairCorners_nonempty identity_labels_forced]
  exact identity_labelProduct
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
variable {K : Type*} [Fintype K] [DecidableEq K]
noncomputable def X16 (z : X9 K) (k : K) : ℝ := if k∈z.1 then X24 (z.2 k) else 0
omit [Fintype K] in
lemma activationPhi_product (α : Finset K) (z : X9 K) :
    X11 α z=∏ k∈α,X16 z k := by
  unfold X11
  by_cases h : α⊆z.1
  · simp only [h,ite_true,X19]
    apply Finset.prod_congr rfl; intro k hk
    simp only [X16,h hk,ite_true]
  · rw [ite_eq_right h]
    obtain ⟨k,hk,hz⟩ := Finset.not_subset.mp h
    symm; apply Finset.prod_eq_zero hk
    simp only [X16,hz,ite_false]
omit [Fintype K] in
lemma activationEntry_abs (z : X9 K) (k : K) : |X16 z k|≤1 := by
  unfold X16; split <;> simp
lemma bool_double_mean (a b : ℝ) : X8 (fun η : Bool => (1+X24 η*a)*(1+X24 η*b))=1+a*b := by
  simp [X8,Fintype.card_bool,X24]
  ring
omit [DecidableEq K] in
lemma product_one_add_expansion {I : Type*} [Fintype I] [DecidableEq I] (f : I → K → ℝ) :
    (∏ i,∏ k,(1+f i k))=∑ α : I → Finset K,∏ i,∏ k∈α i,f i k := by
  simp_rw [Finset.prod_one_add,Finset.powerset_univ]
  exact Fintype.prod_sum _
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
def X45 : Fin 33 → Fin 2 → Fin 3 := ![![0, 0], ![1, 1], ![2, 0], ![1, 1], ![2, 1], ![0, 0], ![2, 0], ![1, 0], ![2, 0], ![2, 0], ![2, 1], ![1, 1], ![2, 0], ![1, 1], ![2, 1], ![1, 1], ![2, 2], ![0, 0], ![2, 0], ![0, 0], ![2, 2], ![2, 2], ![2, 2], ![2, 2], ![2, 1], ![1, 0], ![1, 0], ![1, 1], ![0, 0], ![2, 1], ![2, 0], ![1, 1], ![0, 0]]
def X71 : Fin 22 → Fin 3 → Fin 2 := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 0], ![1, 1, 1]]
theorem faceSlot_correct : ∀ e b,X27 (X40 e b) (X45 e b)=e := by decide
theorem faceSide_correct : ∀ j k,X40 (X27 j k) (X71 j k)=j := by decide
theorem faceSlot_side : ∀ j k,X45 (X27 j k) (X71 j k)=k := by decide
theorem faceSide_slot : ∀ e b,X71 (X40 e b) (X45 e b)=b := by decide

def occurrencePairEquiv : (Fin 22 × Fin 3) ≃ (Fin 33 × Fin 2) where
  toFun a := (X27 a.1 a.2,X71 a.1 a.2)
  invFun b := (X40 b.1 b.2,X45 b.1 b.2)
  left_inv a := by simp only [faceSide_correct,faceSlot_side]
  right_inv b := by simp only [faceSlot_correct,faceSide_slot]

def X14 (e : Fin 33) (a : Fin 2 × Fin 2) : X3 :=
  (X40 e a.1,if a.2=0 then X39 (X45 e a.1) else X34 (X45 e a.1))
lemma pairCorner_image_0 : Finset.univ.image (X14 0)=X0 0 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_1 : Finset.univ.image (X14 1)=X0 1 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_2 : Finset.univ.image (X14 2)=X0 2 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_3 : Finset.univ.image (X14 3)=X0 3 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_4 : Finset.univ.image (X14 4)=X0 4 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_5 : Finset.univ.image (X14 5)=X0 5 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_6 : Finset.univ.image (X14 6)=X0 6 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_7 : Finset.univ.image (X14 7)=X0 7 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_8 : Finset.univ.image (X14 8)=X0 8 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_9 : Finset.univ.image (X14 9)=X0 9 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_10 : Finset.univ.image (X14 10)=X0 10 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_11 : Finset.univ.image (X14 11)=X0 11 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_12 : Finset.univ.image (X14 12)=X0 12 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_13 : Finset.univ.image (X14 13)=X0 13 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_14 : Finset.univ.image (X14 14)=X0 14 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_15 : Finset.univ.image (X14 15)=X0 15 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_16 : Finset.univ.image (X14 16)=X0 16 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_17 : Finset.univ.image (X14 17)=X0 17 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_18 : Finset.univ.image (X14 18)=X0 18 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_19 : Finset.univ.image (X14 19)=X0 19 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_20 : Finset.univ.image (X14 20)=X0 20 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_21 : Finset.univ.image (X14 21)=X0 21 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_22 : Finset.univ.image (X14 22)=X0 22 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_23 : Finset.univ.image (X14 23)=X0 23 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_24 : Finset.univ.image (X14 24)=X0 24 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_25 : Finset.univ.image (X14 25)=X0 25 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_26 : Finset.univ.image (X14 26)=X0 26 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_27 : Finset.univ.image (X14 27)=X0 27 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_28 : Finset.univ.image (X14 28)=X0 28 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_29 : Finset.univ.image (X14 29)=X0 29 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_30 : Finset.univ.image (X14 30)=X0 30 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_31 : Finset.univ.image (X14 31)=X0 31 := by
  rw [pairCorners_table]
  decide
lemma pairCorner_image_32 : Finset.univ.image (X14 32)=X0 32 := by
  rw [pairCorners_table]
  decide
theorem pairCorner_image (e : Fin 33) : Finset.univ.image (X14 e)=X0 e := by
  fin_cases e
  · exact pairCorner_image_0
  · exact pairCorner_image_1
  · exact pairCorner_image_2
  · exact pairCorner_image_3
  · exact pairCorner_image_4
  · exact pairCorner_image_5
  · exact pairCorner_image_6
  · exact pairCorner_image_7
  · exact pairCorner_image_8
  · exact pairCorner_image_9
  · exact pairCorner_image_10
  · exact pairCorner_image_11
  · exact pairCorner_image_12
  · exact pairCorner_image_13
  · exact pairCorner_image_14
  · exact pairCorner_image_15
  · exact pairCorner_image_16
  · exact pairCorner_image_17
  · exact pairCorner_image_18
  · exact pairCorner_image_19
  · exact pairCorner_image_20
  · exact pairCorner_image_21
  · exact pairCorner_image_22
  · exact pairCorner_image_23
  · exact pairCorner_image_24
  · exact pairCorner_image_25
  · exact pairCorner_image_26
  · exact pairCorner_image_27
  · exact pairCorner_image_28
  · exact pairCorner_image_29
  · exact pairCorner_image_30
  · exact pairCorner_image_31
  · exact pairCorner_image_32
theorem pairCorner_inj (e : Fin 33) : Function.Injective (X14 e) := by
  intro a b h
  have h1 := pairFace_injective e (congrArg Prod.fst h)
  rcases a with ⟨a,c⟩; rcases b with ⟨b,d⟩
  dsimp at h1; subst b
  have h2 := congrArg Prod.snd h
  have hn : X39 (X45 e a)≠X34 (X45 e a) := by
    have hn : ∀ k : Fin 3,X39 k≠X34 k := by decide
    exact hn _
  have : c=d := by fin_cases c <;> fin_cases d <;> simp_all [X14]
  subst d; rfl

theorem pairCorners_product (e : Fin 33) (f : X3 → ℝ) :
    (∏ k∈X0 e,f k)=∏ b : Fin 2,
      f (X40 e b,X39 (X45 e b))*f (X40 e b,X34 (X45 e b)) := by
  rw [←pairCorner_image,Finset.prod_image (fun _ _ _ _ h => pairCorner_inj e h),Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro b _
  simp [Fin.prod_univ_two,X14]
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section
variable {I L A : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Fintype A]
lemma X2.mean_expansion_product (p : I → X2 A) (f : L → I → A → ℝ)
    (g : (I → A) → ℝ) (c : L → ℝ) (hg : ∀ z,g z=∑ l,∏ i,f l i (z i))
    (hc : ∀ l,(∏ i,(p i).mean (f l i))=c l) :
    (X2.X13 p).mean g=∑ l,c l := by
  calc
    _ = (X2.X13 p).mean (fun z => ∑ l,∏ i,f l i (z i)) := X2.mean_congr _ hg
    _ = ∑ l,(X2.X13 p).mean (fun z => ∏ i,f l i (z i)) := X2.mean_sum _ _
    _ = _ := Finset.sum_congr rfl (fun l _ => (X2.independent_mean_product p (f l)).trans (hc l))
lemma uniformMean_double_product (a b : I → ℝ) :
    X8 (fun η : I → Bool => ∏ i,(1+X24 (η i)*a i)*(1+X24 (η i)*b i))=
    ∏ i,(1+a i*b i) := by
  rw [uniformMean_pi_product (fun i η => (1+X24 η*a i)*(1+X24 η*b i))]
  simp_rw [bool_double_mean]
end
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
variable {K : Type*} [Fintype K] [DecidableEq K]
lemma activationMoment_product (p : X3 → X2 (X9 K)) (α : Fin 33 → Finset K) :
    (∏ k,(p k).mean (fun z => X11 (α (X7 k)) z*X11 (α (X6 k)) z))=
    X25 (fun k => X10 (p k)) α := by rfl
lemma mean_activation_expansion (p : X3 → X2 (X9 K)) (g : (X3 → X9 K) → ℝ)
    (hg : ∀z,g z=∑ α : Fin 33 → Finset K,∏ k,X11 (α (X7 k)) (z k)*X11 (α (X6 k)) (z k)) :
    (X2.X13 p).mean g=∑ α : Fin 33 → Finset K,X25 (fun k => X10 (p k)) α := by
  exact X2.mean_expansion_product (I := X3) (L := Fin 33 → Finset K) (A := X9 K) p
    (fun α k z => X11 (α (X7 k)) z*X11 (α (X6 k)) z)
    g (X25 (fun k => X10 (p k))) hg (activationMoment_product p)
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section Expansion
variable {K : Type*} [Fintype K] [DecidableEq K]

omit [Fintype K] in
lemma labels_incidence_product (α : Fin 33 → Finset K) (z : X3 → X9 K) :
    (∏ e,∏ κ∈α e,∏ k∈X0 e,X16 (z k) κ)=
    ∏ k,X11 (α (X7 k)) (z k)*X11 (α (X6 k)) (z k) := by
  have he (e : Fin 33) : (∏ κ∈α e,∏ k∈X0 e,X16 (z k) κ)=
      ∏ k∈X0 e,X11 (α e) (z k) := by
    rw [Finset.prod_comm]; simp_rw [activationPhi_product]
  simp_rw [he,X0,Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl; intro k _
  have hi (e : Fin 33) : (X7 k=e ∨ X6 k=e) ↔ e∈({X7 k,X6 k} : Finset (Fin 33)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  simp_rw [hi]
  rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_pair (cornerPair_ne k)]

noncomputable def X59 (z : X3 → X9 K) : ℝ :=
  ∏ κ,∏ e,(1+∏ k∈X0 e,X16 (z k) κ)

lemma expandedModel_expansion (z : X3 → X9 K) :
    X59 z=∑ α : Fin 33 → Finset K,
      ∏ k,X11 (α (X7 k)) (z k)*X11 (α (X6 k)) (z k) := by
  unfold X59
  rw [Finset.prod_comm,product_one_add_expansion]
  apply Finset.sum_congr rfl; intro α _
  exact labels_incidence_product α z

lemma expandedModel_mean (p : X3 → X2 (X9 K))
    (hp : ∀ k α,α≠∅ → (p k).mean (X11 α)=0) :
    (X2.X13 p).mean X59=1+X18 (fun k => X10 (p k)) := by
  have he : (X2.X13 p).mean X59=
      ∑ α : Fin 33 → Finset K,X25 (fun k => X10 (p k)) α := by
    apply mean_activation_expansion p X59
    intro z
    exact expandedModel_expansion z
  rw [he,allCoefficient_eq p hp]

noncomputable def X26 (z : X3 → X9 K) (κ : K) (j : Fin 22) : Finset (Fin 3) :=
  Finset.univ.filter (fun k => κ∈(z (j,k)).1)
def X21 (z : X3 → X9 K) (κ : K) (j : Fin 22) (k : Fin 3) : ℤ :=
  if (z (j,k)).2 κ then 1 else -1
omit [Fintype K] [DecidableEq K] in
lemma coordinateSigns_good (z : X3 → X9 K) (κ : K) :
    ∀ j k,X21 z κ j k=1 ∨ X21 z κ j k= -1 := by
  intro j k; unfold X21; split <;> tauto
omit [Fintype K] [DecidableEq K] in
lemma coordinateSigns_real (z : X3 → X9 K) (κ : K) (j : Fin 22) (k : Fin 3) :
    (X21 z κ j k : ℝ)=X24 ((z (j,k)).2 κ) := by
  unfold X21 X24; split <;> simp

omit [Fintype K] in
lemma coordinate_factor (z : X3 → X9 K) (κ : K) (j : Fin 22) (k : Fin 3) (η : Fin 33 → Bool) :
    (if X39 k∈X26 z κ j ∧ X34 k∈X26 z κ j then
      1+(1:ℝ)*X24 (η (X27 j k))*(X21 z κ j (X39 k):ℝ)*
        (X21 z κ j (X34 k):ℝ) else 1)=
      1+X24 (η (X27 j k))*(X16 (z (j,X39 k)) κ*X16 (z (j,X34 k)) κ) := by
  simp only [X26,Finset.mem_filter,Finset.mem_univ,true_and,coordinateSigns_real,one_mul,X16]
  by_cases hl : κ∈(z (j,X39 k)).1 <;> by_cases hr : κ∈(z (j,X34 k)).1 <;>
    simp [hl,hr,mul_assoc]

omit [Fintype K] in
lemma coordinate_boolean_product (z : X3 → X9 K) (κ : K) (η : Fin 33 → Bool) :
    X33 1 (X26 z κ) (X21 z κ) η=
      ∏ e,∏ b : Fin 2,(1+X24 (η e)*
        (X16 (z (X40 e b,X39 (X45 e b))) κ*
         X16 (z (X40 e b,X34 (X45 e b))) κ)) := by
  unfold X33 boolFacePolynomial
  simp_rw [coordinate_factor]
  let f (a : Fin 22 × Fin 3) := 1+X24 (η (X27 a.1 a.2))*
    (X16 (z (a.1,X39 a.2)) κ*X16 (z (a.1,X34 a.2)) κ)
  let g (a : Fin 33 × Fin 2) := 1+X24 (η a.1)*
    (X16 (z (X40 a.1 a.2,X39 (X45 a.1 a.2))) κ*
     X16 (z (X40 a.1 a.2,X34 (X45 a.1 a.2))) κ)
  change (∏ j,∏ k,f (j,k))=∏ e,∏ b,g (e,b)
  rw [←Fintype.prod_prod_type f,←Fintype.prod_prod_type g]
  exact Fintype.prod_equiv occurrencePairEquiv f g (fun a => by
    change f a=g (X27 a.1 a.2,X71 a.1 a.2)
    simp only [f,g,faceSide_correct,faceSlot_side])

omit [Fintype K] in
lemma coordinateModel_eq (z : X3 → X9 K) (κ : K) :
    X8 (X33 1 (X26 z κ) (X21 z κ))=
      ∏ e,(1+∏ k∈X0 e,X16 (z k) κ) := by
  let a (e : Fin 33) := X16 (z (X40 e 0,X39 (X45 e 0))) κ*
    X16 (z (X40 e 0,X34 (X45 e 0))) κ
  let b (e : Fin 33) := X16 (z (X40 e 1,X39 (X45 e 1))) κ*
    X16 (z (X40 e 1,X34 (X45 e 1))) κ
  calc
    _ = X8 (fun η : Fin 33 → Bool => ∏ e,(1+X24 (η e)*a e)*(1+X24 (η e)*b e)) := by
      apply uniformMean_congr; intro η
      rw [coordinate_boolean_product]
      simp only [Fin.prod_univ_two,a,b]
    _ = ∏ e,(1+a e*b e) := uniformMean_double_product a b
    _ = _ := by
      apply Finset.prod_congr rfl; intro e _
      rw [pairCorners_product]
      simp only [Fin.prod_univ_two,a,b]

lemma coordinateModels_product (z : X3 → X9 K) :
    (∏ κ,X8 (X33 1 (X26 z κ) (X21 z κ)))=X59 z := by
  simp_rw [coordinateModel_eq]; rfl
end Expansion
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section Fubini
variable {I J K A B : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J] [DecidableEq K]

noncomputable def coordinateArrayEquiv : ((I → K → A) × (J → K → B)) ≃ (K → (I → A) × (J → B)) where
  toFun x k := (fun i => x.1 i k,fun j => x.2 j k)
  invFun x := (fun i k => (x k).1 i,fun j k => (x k).2 j)
  left_inv _x := rfl
  right_inv _x := rfl

lemma uniformMean_coordinate_factor (f : K → (I → A) → (J → B) → ℝ) :
    X8 (fun x : (I → K → A) × (J → K → B) =>
      ∏ k,f k (fun i => x.1 i k) (fun j => x.2 j k))=
      ∏ k,X8 (fun x : (I → A) × (J → B) => f k x.1 x.2) := by
  have h := uniformMean_equiv (coordinateArrayEquiv (I := I) (J := J) (K := K) (A := A) (B := B))
    (fun x => ∏ k,f k (x k).1 (x k).2)
  exact h.trans (uniformMean_pi_product (fun k (x : (I → A) × (J → B)) => f k x.1 x.2))

lemma uniformMean_law_swap (p : X2 A) (f : A → B → ℝ) :
    X8 (fun b => p.mean (fun a => f a b))=p.mean (fun a => X8 (f a)) := by
  unfold X8 X2.mean
  rw [Finset.sum_comm,Finset.sum_div]
  simp_rw [←Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _; ring

lemma independent_mean_equiv {C : Type*} [Fintype C]
    (e : I ≃ J) (p : J → X2 C) (f : (J → C) → ℝ) :
    (X2.X13 (fun i => p (e i))).mean (fun x => f (fun j => x (e.symm j)))=
      (X2.X13 p).mean f := by
  unfold X2.mean X2.X13
  let E : (I → C) ≃ (J → C) := Equiv.arrowCongr e (Equiv.refl C)
  apply Fintype.sum_equiv E
  intro x
  dsimp [E]
  congr 1
  symm
  exact Fintype.prod_equiv e.symm _ _ (fun j => by simp)

lemma independent_mean_prod (p : I → X2 A) (q : I → X2 B) (f : (I → A × B) → ℝ) :
    (X2.X13 (fun i => (p i).prod (q i))).mean f=
      (X2.X13 p).mean (fun x => (X2.X13 q).mean (fun y => f (fun i => (x i,y i)))) := by
  unfold X2.mean X2.X13 X2.prod
  simp_rw [Finset.mul_sum,←mul_assoc,←Finset.prod_mul_distrib]
  rw [←Fintype.sum_prod_type (fun xy : (I → A) × (I → B) =>
    (∏ i,(p i).weight (xy.1 i)*(q i).weight (xy.2 i))*f (fun i => (xy.1 i,xy.2 i)))]
  let e : (I → A × B) ≃ ((I → A) × (I → B)) := {
    toFun x := (fun i => (x i).1,fun i => (x i).2)
    invFun x i := (x.1 i,x.2 i)
    left_inv _ := rfl
    right_inv _ := rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => by rfl)
end Fubini
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Filter
instance primeInfinity_neBot : NeBot X58 := by
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨N,hN⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max N 3)
  refine ⟨⟨q,hprime,by omega⟩,hN q (by omega)⟩
end SidorenkoCounterexample

end

end OAI

namespace OAI

section

namespace SidorenkoCounterexample
open Classical Filter
open scoped BigOperators

section AbstractMatrixActivation
variable {K W : Type*} [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W]

noncomputable def X46 (R : ℤ → W → ℝ) (z : X9 K) (x y : K → W) : ℝ :=
  ∏ κ ∈ z.1, R (if z.2 κ then 1 else -1) (x κ - y κ)

noncomputable def X41 (R : ℤ → W → ℝ) (p : X2 (X9 K))
    (x y : K → W) : ℝ := p.mean (fun z => X46 R z x y)

noncomputable def sampleProduct (R : ℤ → W → ℝ) (z : X3 → X9 K)
    (x : Fin 13 → K → W) (y : Fin 22 → K → W) : ℝ :=
  ∏ k, X46 R (z k) (x (X15 k)) (y k.1)

noncomputable def X52 (R : ℤ → W → ℝ)
    (p : X3 → X2 (X9 K)) : ℝ :=
  X8 (fun xy : (Fin 13 → K → W) × (Fin 22 → K → W) =>
    ∏ k, X41 R (p k) (xy.1 (X15 k)) (xy.2 k.1))

noncomputable def X42 (R : ℤ → W → ℝ)
    (T : Fin 22 → Finset (Fin 3)) (ξ : Fin 22 → Fin 3 → ℤ) : ℝ :=
  X8 (fun xy : (Fin 13 → W) × (Fin 22 → W) =>
    ∏ j, ∏ k ∈ T j, R (ξ j k) (xy.1 (X23 j k) - xy.2 j))

lemma sampleProduct_coordinates (R : ℤ → W → ℝ) (z : X3 → X9 K)
    (x : Fin 13 → K → W) (y : Fin 22 → K → W) :
    sampleProduct R z x y = ∏ κ, ∏ j, ∏ k ∈ X26 z κ j,
      R (X21 z κ j k) (x (X23 j k) κ - y j κ) := by
  unfold sampleProduct X46
  have he (k : X3) :
      (∏ κ ∈ (z k).1, R (if (z k).2 κ then 1 else -1) (x (X15 k) κ - y k.1 κ)) =
      ∏ κ, if κ ∈ (z k).1 then R (if (z k).2 κ then 1 else -1) (x (X15 k) κ - y k.1 κ) else 1 := by
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [he]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl; intro κ _
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro j _
  rw [X26, Finset.prod_filter]
  rfl

lemma sampleProduct_mean (R : ℤ → W → ℝ) (z : X3 → X9 K) :
    X8 (fun xy : (Fin 13 → K → W) × (Fin 22 → K → W) =>
      sampleProduct R z xy.1 xy.2) =
      ∏ κ, X42 R (X26 z κ) (X21 z κ) := by
  simp_rw [sampleProduct_coordinates]
  rw [uniformMean_coordinate_factor (fun κ X Y => ∏ j, ∏ k ∈ X26 z κ j,
    R (X21 z κ j k) (X (X23 j k) - Y j))]
  rfl

lemma conditionalMoment_law (R : ℤ → W → ℝ) (p : X3 → X2 (X9 K)) :
    X52 R p = (X2.X13 p).mean (fun z =>
      ∏ κ, X42 R (X26 z κ) (X21 z κ)) := by
  unfold X52 X41
  simp_rw [← X2.independent_mean_product]
  rw [uniformMean_law_swap]
  apply X2.mean_congr; intro z
  exact sampleProduct_mean R z

lemma sampleKernel_nonneg (R : ℤ → W → ℝ) (hR0 : ∀ ξ w, 0 ≤ R ξ w)
    (z : X9 K) (x y : K → W) : 0 ≤ X46 R z x y :=
  Finset.prod_nonneg (fun _ _ => hR0 _ _)

lemma activationKernel_nonneg (R : ℤ → W → ℝ) (hR0 : ∀ ξ w, 0 ≤ R ξ w)
    (p : X2 (X9 K)) (x y : K → W) : 0 ≤ X41 R p x y :=
  p.mean_nonneg (fun z => sampleKernel_nonneg R hR0 z x y)
end AbstractMatrixActivation

lemma conditionalMoment_tendsto {K : Type*} [Fintype K] [DecidableEq K]
    (M : X60 → Type) [∀ q, AddCommGroup (M q)] [∀ q, Fintype (M q)]
    (R : ∀ q, ℤ → M q → ℝ)
    (hlim : ∀ (T : Fin 22 → Finset (Fin 3)) (ξ : Fin 22 → Fin 3 → ℤ),
      (∀ j k, ξ j k = 1 ∨ ξ j k = -1) →
      Tendsto (fun q : X60 => X42 (R q) T ξ) X58
        (nhds (X8 (X33 1 T ξ))))
    (p : X3 → X2 (X9 K))
    (hp : ∀ k α, α ≠ ∅ → (p k).mean (X11 α) = 0) :
    Tendsto (fun q : X60 => X52 (R q) p) X58
      (nhds (1 + X18 (fun k => X10 (p k)))) := by
  have h (z : X3 → X9 K) := tendsto_finsetProd Finset.univ (fun κ _ =>
    hlim (X26 z κ) (X21 z κ) (coordinateSigns_good z κ))
  have ht := X2.mean_tendsto (X2.X13 p) _ _ h
  simp only [coordinateModels_product, expandedModel_mean p hp] at ht
  simpa only [conditionalMoment_law] using ht

end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section Types
variable {K : Type*} [Fintype K] [DecidableEq K]
noncomputable def X44 : X2 (X9 K) := X2.dirac (∅,fun _ => false)
omit [Fintype K] in
lemma inactivePhi (α : Finset K) : X11 α (∅,fun _ => false)=if α=∅ then 1 else 0 := by
  by_cases he : α=∅
  · subst α; simp
  · simp [X11,Finset.subset_empty,he]
lemma inactiveLaw_zero (α : Finset K) (hα : α≠∅) : X44.mean (X11 α)=0 := by
  simp only [X44,X2.mean_dirac,inactivePhi,ite_eq_right hα]
lemma inactiveLaw_moment (α β : Finset K) : X10 X44 α β=if α=∅ ∧ β=∅ then 1 else 0 := by
  simp only [X10,X44,X2.mean_dirac,inactivePhi]
  by_cases hα : α=∅ <;> by_cases hβ : β=∅ <;> simp [hα,hβ]
noncomputable def X61 (p : X2 (X9 K)) (lam : ℝ) (hlam : 0≤lam) (hlam1 : lam≤1) :=
  X2.mixture p X44 lam hlam hlam1
lemma thinnedLaw_zero (p : X2 (X9 K)) (hp : ∀ α,α≠∅ → p.mean (X11 α)=0)
    (lam : ℝ) (hlam : 0≤lam) (hlam1 : lam≤1) (α : Finset K) (hα : α≠∅) :
    (X61 p lam hlam hlam1).mean (X11 α)=0 := by
  rw [X61,X2.mean_mixture,hp α hα,inactiveLaw_zero α hα]; ring
lemma thinnedLaw_active (p : X2 (X9 K)) (lam : ℝ) (hlam : 0≤lam) (hlam1 : lam≤1)
    (α β : Finset K) (hα : α≠∅) :
    X10 (X61 p lam hlam hlam1) α β=lam*X10 p α β := by
  unfold X10 X61
  rw [X2.mean_mixture]
  have hz : X44.mean (fun z : X9 K => X11 α z*X11 β z)=0 := by
    change X10 X44 α β=0
    simp only [inactiveLaw_moment,hα,false_and,ite_false]
  rw [hz]; ring
lemma activeCoefficient_scaling (p : X3 → X2 (X9 K)) (lam : X3 → ℝ)
    (hlam : ∀ k,0≤lam k) (hlam1 : ∀ k,lam k≤1) :
    X18 (fun k => X10 (X61 (p k) (lam k) (hlam k) (hlam1 k)))=
      (∏ k,lam k)*X18 (fun k => X10 (p k)) := by
  unfold X18
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro α hα
  have ha := (mem_nonemptyLabels α).mp hα
  unfold X25
  simp_rw [thinnedLaw_active _ _ _ _ _ _ (ha _),Finset.prod_mul_distrib]
lemma activeCoefficient_inactive (p : X3 → X2 (X9 K)) (k : X3)
    (hk : p k=X44) : X18 (fun k => X10 (p k))=0 := by
  unfold X18
  apply Finset.sum_eq_zero; intro α hα
  have ha := (mem_nonemptyLabels α).mp hα
  unfold X25
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  dsimp only
  rw [hk,inactiveLaw_moment]
  simp only [ha,false_and,ite_false]
end Types
noncomputable def X50 (a : Fin 13) (b : Fin 22) : X2 (X9 X3) :=
  if a=X23 b 0 then X55 (b,0) else
    if a=X23 b 1 then X55 (b,1) else
      if a=X23 b 2 then X55 (b,2) else X44
lemma basePairLaw_corner (k : X3) : X50 (X15 k) k.1=X55 k := by
  obtain ⟨j,k⟩ := k
  have hinj := faceVertex_injective j
  have h01 : X23 j 1≠X23 j 0 := fun h => (by decide : (1:Fin 3)≠0) (hinj h)
  have h20 : X23 j 2≠X23 j 0 := fun h => (by decide : (2:Fin 3)≠0) (hinj h)
  have h21 : X23 j 2≠X23 j 1 := fun h => (by decide : (2:Fin 3)≠1) (hinj h)
  fin_cases k <;> simp [X50,X15,h01,h20,h21]
lemma basePairLaw_zero (a : Fin 13) (b : Fin 22) (α : Finset X3) (hα : α≠∅) :
    (X50 a b).mean (X11 α)=0 := by
  unfold X50; split
  · exact cornerLaw_zero _ α hα
  · split
    · exact cornerLaw_zero _ α hα
    · split
      · exact cornerLaw_zero _ α hα
      · exact inactiveLaw_zero α hα
lemma basePairLaw_identity : X18 (fun k => X10 (X50 (X15 k) k.1))= -(1/4:ℝ)^66 := by
  simp only [basePairLaw_corner]
  exact identity_activeCoefficient
lemma cornerPoint_surjective : Function.Surjective X15 := by decide
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section Typed
variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
noncomputable def X22 (p : A → B → X2 (X9 K)) (a : Fin 13 → A) (b : Fin 22 → B) : ℝ :=
  X18 (fun k => X10 (p (a (X15 k)) (b k.1)))
noncomputable def X66 (π : X2 A) (ν : X2 B) : X2 ((Fin 13 → A) × (Fin 22 → B)) :=
  (X2.X13 (fun _ => π)).prod (X2.X13 (fun _ => ν))
noncomputable def X17 (π : X2 A) (ν : X2 B) (p : A → B → X2 (X9 K)) : ℝ :=
  (X66 π ν).mean (fun ab => X22 p ab.1 ab.2)
omit [Fintype A] [Fintype B] in
lemma typedCoefficient_thinned (p : A → B → X2 (X9 K)) (lam : A → B → ℝ)
    (h0 : ∀ a b,0≤lam a b) (h1 : ∀ a b,lam a b≤1) (a : Fin 13 → A) (b : Fin 22 → B) :
    X22 (fun a b => X61 (p a b) (lam a b) (h0 a b) (h1 a b)) a b=
      (∏ k : X3,lam (a (X15 k)) (b k.1))*X22 p a b :=
  activeCoefficient_scaling _ _ _ _
omit [Fintype A] [Fintype B] in
lemma typedCoefficient_inactive_left (p : A → B → X2 (X9 K)) (a : Fin 13 → A)
    (b : Fin 22 → B) (i : Fin 13) (hi : ∀ j,p (a i) j=X44) : X22 p a b=0 := by
  obtain ⟨k,hk⟩ := cornerPoint_surjective i
  exact activeCoefficient_inactive _ k (by rw [hk]; exact hi _)
omit [Fintype A] [Fintype B] in
lemma typedCoefficient_inactive_right (p : A → B → X2 (X9 K)) (a : Fin 13 → A)
    (b : Fin 22 → B) (j : Fin 22) (hj : ∀ i,p i (b j)=X44) : X22 p a b=0 :=
  activeCoefficient_inactive _ (j,0) (hj _)
end Typed
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section Kernel
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
noncomputable def kernelMean (π : X2 X) (ν : X2 Y) (W : X → Y → ℝ) : ℝ :=
  π.mean (fun x => ν.mean (W x))
noncomputable def X20 (π : X2 X) (ν : X2 Y) (W : X → Y → ℝ) : ℝ :=
  (X2.X13 (fun _ : Fin 13 => π)).mean (fun x =>
    (X2.X13 (fun _ : Fin 22 => ν)).mean (fun y =>
      ∏ k : X3,W (x (X15 k)) (y k.1)))
lemma bipartiteMoment_nonneg (π : X2 X) (ν : X2 Y) (W : X → Y → ℝ)
    (hW : ∀ x y,0≤W x y) : 0≤X20 π ν W :=
  X2.mean_nonneg _ (fun _ => X2.mean_nonneg _ (fun _ => Finset.prod_nonneg (fun _ _ => hW _ _)))
lemma bipartiteMoment_congr (π : X2 X) (ν : X2 Y) {W Z : X → Y → ℝ}
    (h : ∀ x y,W x y=Z x y) : X20 π ν W=X20 π ν Z := by
  unfold X20
  apply X2.mean_congr; intro x
  apply X2.mean_congr; intro y
  exact Finset.prod_congr rfl fun k _ => h _ _
lemma bipartiteMoment_typed (π : X2 A) (ν : X2 B) (σ : X2 X) (τ : X2 Y)
    (W : A × X → B × Y → ℝ) :
    X20 (π.prod σ) (ν.prod τ) W=
      (X66 π ν).mean (fun ab => (X2.X13 (fun _ : Fin 13 => σ)).mean (fun x =>
        (X2.X13 (fun _ : Fin 22 => τ)).mean (fun y =>
          ∏ k : X3,W (ab.1 (X15 k),x (X15 k)) (ab.2 k.1,y k.1)))) := by
  unfold X20 X66
  rw [X2.mean_prod,independent_mean_prod]
  apply X2.mean_congr; intro a
  simp_rw [independent_mean_prod]
  exact X2.mean_swap _ _ _
lemma kernelMean_prod (π : X2 A) (ν : X2 B) (σ : X2 X) (τ : X2 Y)
    (W : A × X → B × Y → ℝ) : kernelMean (π.prod σ) (ν.prod τ) W=
      π.mean (fun a => ν.mean (fun b => σ.mean (fun x => τ.mean (fun y => W (a,x) (b,y))))) := by
  unfold kernelMean
  rw [X2.mean_prod]
  apply X2.mean_congr; intro a
  simp_rw [X2.mean_prod]
  exact X2.mean_swap _ _ _
end Kernel
namespace X2
lemma independent_uniform_mean {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (f : (I → A) → ℝ) : (X13 (fun _ : I => (X70 : X2 A))).mean f=X8 f := by
  unfold mean X13 X70 X8
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow,←inv_pow,←Finset.mul_sum,div_eq_mul_inv]
  ring
end X2
end SidorenkoCounterexample

end


section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section AbstractMean
variable {K W : Type*} [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W]

lemma uniformMean_sub_right {A : Type*} [AddGroup A] [Fintype A] (y : A) (f : A → ℝ) :
    X8 (fun x => f (x - y)) = X8 f := uniformMean_equiv (Equiv.subRight y) f

lemma sampleKernel_mean (R : ℤ → W → ℝ)
    (hR1 : ∀ ξ, (ξ = 1 ∨ ξ = -1) → X8 (R ξ) = 1)
    (z : X9 K) (y : K → W) :
    X8 (fun x => X46 R z x y) = 1 := by
  letI : Nonempty W := ⟨0⟩
  have he (x : K → W) : X46 R z x y =
      ∏ κ, if κ ∈ z.1 then R (if z.2 κ then 1 else -1) (x κ - y κ) else 1 := by
    simp only [X46, Finset.prod_ite_mem, Finset.univ_inter]
  simp only [he]
  rw [uniformMean_pi_product (fun κ x => if κ ∈ z.1 then R (if z.2 κ then 1 else -1) (x - y κ) else 1)]
  have hm (κ : K) : X8 (fun x : W =>
      if κ ∈ z.1 then R (if z.2 κ then 1 else -1) (x - y κ) else 1) = 1 := by
    by_cases hκ : κ ∈ z.1
    · simp only [hκ, ite_true, uniformMean_sub_right]
      exact hR1 _ (by split <;> simp)
    · simp only [hκ, ite_false, uniformMean_const]
  simp only [hm, Finset.prod_const_one]

lemma activationKernel_mean (R : ℤ → W → ℝ)
    (hR1 : ∀ ξ, (ξ = 1 ∨ ξ = -1) → X8 (R ξ) = 1)
    (p : X2 (X9 K)) (y : K → W) :
    X8 (fun x => X41 R p x y) = 1 := by
  unfold X41
  rw [uniformMean_law_swap]
  simp only [sampleKernel_mean R hR1, X2.mean_const]

lemma sampleKernel_symm (R : ℤ → W → ℝ) (hRs : ∀ ξ w, R ξ (-w) = R ξ w)
    (z : X9 K) (x y : K → W) :
    X46 R z x y = X46 R z y x := by
  unfold X46
  apply Finset.prod_congr rfl; intro κ _
  rw [← neg_sub (x κ) (y κ), hRs]

lemma activationKernel_symm (R : ℤ → W → ℝ) (hRs : ∀ ξ w, R ξ (-w) = R ξ w)
    (p : X2 (X9 K)) (x y : K → W) :
    X41 R p x y = X41 R p y x := by
  apply X2.mean_congr; intro z; exact sampleKernel_symm R hRs z x y
end AbstractMean
end SidorenkoCounterexample

end

section

namespace SidorenkoCounterexample
open Classical Filter
open scoped BigOperators
section TypedAbstract
variable {A B K W : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K] [AddCommGroup W] [Fintype W]

noncomputable def X56 (π : X2 A) : X2 (A × (K → W)) :=
  letI : Nonempty (K → W) := ⟨fun _ => 0⟩
  π.prod X2.X70

noncomputable def X47 (R : ℤ → W → ℝ) (p : A → B → X2 (X9 K))
    (x : A × (K → W)) (y : B × (K → W)) : ℝ :=
  X41 R (p x.1 y.1) x.2 y.2

lemma typedKernel_nonneg (R : ℤ → W → ℝ) (hR0 : ∀ ξ w, 0 ≤ R ξ w)
    (p : A → B → X2 (X9 K)) (x : A × (K → W)) (y : B × (K → W)) :
    0 ≤ X47 R p x y := activationKernel_nonneg R hR0 _ _ _

lemma typedKernel_moment (R : ℤ → W → ℝ) (π : X2 A) (ν : X2 B)
    (p : A → B → X2 (X9 K)) :
    X20 (X56 (K := K) (W := W) π) (X56 (K := K) (W := W) ν) (X47 R p) =
      (X66 π ν).mean (fun ab => X52 R (fun k => p (ab.1 (X15 k)) (ab.2 k.1))) := by
  letI : Nonempty (K → W) := ⟨fun _ => 0⟩
  rw [X56, X56, bipartiteMoment_typed]
  apply X2.mean_congr; intro ab
  simp_rw [X2.independent_uniform_mean]
  rw [X52, uniformMean_prod]
  rfl

lemma typedKernel_mean (R : ℤ → W → ℝ) (hR1 : ∀ ξ, (ξ = 1 ∨ ξ = -1) → X8 (R ξ) = 1)
    (π : X2 A) (ν : X2 B) (p : A → B → X2 (X9 K)) :
    kernelMean (X56 (K := K) (W := W) π) (X56 (K := K) (W := W) ν) (X47 R p) = 1 := by
  letI : Nonempty (K → W) := ⟨fun _ => 0⟩
  rw [X56, X56, kernelMean_prod]
  have h (a : A) (b : B) :
      (X2.X70 : X2 (K → W)).mean (fun x =>
        X2.X70.mean (fun y => X47 R p (a, x) (b, y))) = 1 := by
    rw [X2.mean_swap]
    simp only [X2.mean_uniform, X47, activationKernel_mean R hR1, uniformMean_const]
  simp only [h, X2.mean_const]

lemma typedKernel_transpose (R : ℤ → W → ℝ) (hRs : ∀ ξ w, R ξ (-w) = R ξ w)
    (p : A → B → X2 (X9 K)) (x : A × (K → W)) (y : B × (K → W)) :
    X47 R p x y = X47 R (fun b a => p a b) y x :=
  activationKernel_symm R hRs _ _ _
end TypedAbstract

lemma typedKernel_tendsto {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (M : X60 → Type) [∀ q, AddCommGroup (M q)] [∀ q, Fintype (M q)]
    (R : ∀ q, ℤ → M q → ℝ)
    (hlim : ∀ (T : Fin 22 → Finset (Fin 3)) (ξ : Fin 22 → Fin 3 → ℤ),
      (∀ j k, ξ j k = 1 ∨ ξ j k = -1) →
      Tendsto (fun q : X60 => X42 (R q) T ξ) X58
        (nhds (X8 (X33 1 T ξ))))
    (π : X2 A) (ν : X2 B) (p : A → B → X2 (X9 K))
    (hp : ∀ a b α, α ≠ ∅ → (p a b).mean (X11 α) = 0) :
    Tendsto (fun q : X60 => X20
      (X56 (K := K) (W := M q) π) (X56 (K := K) (W := M q) ν) (X47 (R q) p))
      X58 (nhds (1 + X17 π ν p)) := by
  have ht := X2.mean_tendsto (X66 π ν)
    (fun q : X60 => fun ab => X52 (R q) (fun k => p (ab.1 (X15 k)) (ab.2 k.1)))
    (fun ab => 1 + X22 p ab.1 ab.2)
    (fun ab => conditionalMoment_tendsto M R hlim _ (fun k => hp _ _))
  simp only [X2.mean_add, X2.mean_const] at ht
  simpa only [typedKernel_moment, X17] using ht
end SidorenkoCounterexample

end

end OAI


namespace OAI


section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
namespace X2
variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
noncomputable def X72 (p : X2 A) (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) : X2 (Option A) where
  weight x := match x with | none => 1-ε | some a => ε*p.weight a
  nonneg x := by cases x with | none => exact sub_nonneg.mpr h1 | some a => exact mul_nonneg h0 (p.nonneg a)
  total := by rw [Fintype.sum_option,←Finset.mul_sum,p.total]; ring
omit [Fintype A] [Fintype I] [DecidableEq I] in
lemma someFunction_injective : Function.Injective (fun a : I → A => fun i => some (a i)) := by
  intro a b h
  funext i; exact Option.some_injective _ (congrFun h i)
omit [Fintype A] [DecidableEq I] in
lemma exists_none_of_not_some (z : I → Option A) (hz : ∀ a : I → A,(fun i => some (a i))≠z) : ∃ i,z i=none := by
  by_contra hn
  push Not at hn
  have hs (i : I) : ∃ a,z i=some a := by
    cases hi : z i with
    | none => exact False.elim (hn i hi)
    | some a => exact ⟨a,rfl⟩
  exact hz (fun i => (hs i).choose) (funext (fun i => (hs i).choose_spec.symm))
lemma diluted_independent_mean (p : X2 A) (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1)
    (f : (I → Option A) → ℝ) (hf : ∀ z,(∃ i,z i=none) → f z=0) :
    (X13 (fun _ : I => p.X72 ε h0 h1)).mean f=
      ε^Fintype.card I*(X13 (fun _ : I => p)).mean (fun a => f (fun i => some (a i))) := by
  unfold mean X13
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective (fun a : I → A => fun i => some (a i)) someFunction_injective
  · intro z hz
    rw [hf z (exists_none_of_not_some z (fun a ha => hz ⟨a,ha⟩)),mul_zero]
  · intro a
    simp only [X72,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    ring
end X2
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical Filter
open scoped BigOperators Topology
section Dilution
variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
noncomputable def X54 (p : A → B → X2 (X9 K)) : Option A → B → X2 (X9 K)
  | none,_ => X44
  | some a,b => p a b
omit [Fintype A] [Fintype B] in
lemma dilutedPairLaw_zero (p : A → B → X2 (X9 K))
    (hp : ∀ a b α,α≠∅ → (p a b).mean (X11 α)=0) :
    ∀ a b α,α≠∅ → (X54 p a b).mean (X11 α)=0 := by
  intro a b α hα; cases a with
  | none => exact inactiveLaw_zero α hα
  | some a => exact hp a b α hα
lemma coefficient_dilution_left (π : X2 A) (ν : X2 B) (p : A → B → X2 (X9 K))
    (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) :
    X17 (π.X72 ε h0 h1) ν (X54 p)=ε^13*X17 π ν p := by
  unfold X17 X66
  rw [X2.mean_prod,X2.mean_prod]
  have hz (a : Fin 13 → Option A) (ha : ∃ i,a i=none) :
      (X2.X13 (fun _ : Fin 22 => ν)).mean (fun b => X22 (X54 p) a b)=0 := by
    obtain ⟨i,hi⟩ := ha
    have he (b : Fin 22 → B) : X22 (X54 p) a b=0 :=
      typedCoefficient_inactive_left _ a b i (fun j => by rw [hi]; rfl)
    simp only [he,X2.mean_const]
  rw [X2.diluted_independent_mean π ε h0 h1 _ hz]
  rfl
lemma coefficient_dilution_right (π : X2 A) (ν : X2 B) (p : A → B → X2 (X9 K))
    (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) :
    X17 ν (π.X72 ε h0 h1) (fun b a => X54 p a b)=
      ε^22*X17 ν π (fun b a => p a b) := by
  unfold X17 X66
  rw [X2.mean_prod,X2.mean_prod]
  have hd (b : Fin 13 → B) :
      (X2.X13 (fun _ : Fin 22 => π.X72 ε h0 h1)).mean
        (fun a => X22 (fun b a => X54 p a b) b a)=
      ε^22*(X2.X13 (fun _ : Fin 22 => π)).mean
        (fun a => X22 (fun b a => p a b) b a) := by
    apply X2.diluted_independent_mean
    intro a ha
    obtain ⟨j,hj⟩ := ha
    exact typedCoefficient_inactive_right _ b a j (fun i => by rw [hj]; rfl)
  simp only [hd,X2.mean_mul]
end Dilution
lemma exists_dilution_gap (t0 t1 : ℝ) (hneg : t0<0) :
    ∃ ε : ℝ,0<ε ∧ ε<1 ∧ (1+ε^13*t0)*(1+ε^22*t1)<1 := by
  let f := fun ε : ℝ => t0+ε^9*t1+ε^22*t0*t1
  have hl : Tendsto f (nhds 0) (nhds t0) := by
    have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
    simpa only [f,zero_pow (by omega : 9≠0),zero_pow (by omega : 22≠0),zero_mul,add_zero] using hc.tendsto
  have he : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),f ε<0 :=
    (hl.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hneg)
  have hlt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),ε<1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),0<ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hε1,hε0⟩ := (he.and (hlt.and hpos)).exists
  refine ⟨ε,hε0,hε1,?_⟩
  have halg : (1+ε^13*t0)*(1+ε^22*t1)=1+ε^13*f ε := by dsimp [f]; ring
  rw [halg]
  exact add_lt_of_neg_right 1 (mul_neg_of_pos_of_neg (pow_pos hε0 _) hε)
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section PinningRound
variable {I J E C : Type*} [Fintype I] [Fintype J] [Fintype E] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C]
def X4 (t : E → I) (c : E → C) (i : I) (d : C) : ℕ :=
  ∑ e,if t e=i ∧ c e=d then 1 else 0
lemma histogram_weighted (t : E → I) (c : E → C) (f : I → C → ℝ) :
    (∑ i,∑ d,(X4 t c i d:ℝ)*f i d)=∑ e,f (t e) (c e) := by
  simp only [X4,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul]
  calc
    _ = ∑ i,∑ e,∑ d,(if t e=i ∧ c e=d then (1:ℝ) else 0)*f i d := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    _ = ∑ e,∑ i,∑ d,(if t e=i ∧ c e=d then (1:ℝ) else 0)*f i d := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro e _
      simp [ite_and,ite_mul]

structure X12 (I J : Type*) where
  left : I → ℝ
  right : J → ℝ
  pair : I → J → ℝ
noncomputable def X12.score (s : X12 I J) (t : E → I) (h : E → J)
    (a : I → I) (b : J → J) : ℝ := ∑ i,s.left (a i)+(∑ j,s.right (b j))+∑ e,s.pair (a (t e)) (b (h e))
noncomputable def X62 (t : E → I) (h : E → J) (cI : I → C) (cJ : J → C) : X12 I J where
  left a := -(∑ c,(X4 t (cJ ∘ h) a c:ℝ)^2)
  right b := -(∑ c,(X4 h (cI ∘ t) b c:ℝ)^2)
  pair a b := 2*(X4 t (cJ ∘ h) a (cJ b):ℝ)+2*(X4 h (cI ∘ t) b (cI a):ℝ)

lemma roundScore_formula (t : E → I) (h : E → J) (cI : I → C) (cJ : J → C)
    (a : I → I) (b : J → J) (ha : ∀ i,cI (a i)=cI i) (hb : ∀ j,cJ (b j)=cJ j) :
    (X62 t h cI cJ).score t h a b=
    (∑ i,∑ c,(2*(X4 t (cJ ∘ h) i c:ℝ)*(X4 t (cJ ∘ h) (a i) c:ℝ)-
      (X4 t (cJ ∘ h) (a i) c:ℝ)^2))+
    (∑ j,∑ c,(2*(X4 h (cI ∘ t) j c:ℝ)*(X4 h (cI ∘ t) (b j) c:ℝ)-
      (X4 h (cI ∘ t) (b j) c:ℝ)^2)) := by
  have hL := histogram_weighted t (cJ ∘ h) (fun i c => 2*(X4 t (cJ ∘ h) (a i) c:ℝ))
  have hR := histogram_weighted h (cI ∘ t) (fun j c => 2*(X4 h (cI ∘ t) (b j) c:ℝ))
  simp only [Function.comp_apply] at hL hR
  simp only [X12.score,X62,ha,hb,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [←hL,←hR]
  simp only [Finset.sum_sub_distrib]
  have hmul (x y : ℝ) : x*(2*y)=2*x*y := by ring
  simp only [hmul]
  ring

lemma roundScore_loss (t : E → I) (h : E → J) (cI : I → C) (cJ : J → C)
    (a : I → I) (b : J → J) (ha : ∀ i,cI (a i)=cI i) (hb : ∀ j,cJ (b j)=cJ j) :
    (X62 t h cI cJ).score t h id id-(X62 t h cI cJ).score t h a b=
    (∑ i,∑ c,((X4 t (cJ ∘ h) (a i) c:ℝ)-(X4 t (cJ ∘ h) i c:ℝ))^2)+
    (∑ j,∑ c,((X4 h (cI ∘ t) (b j) c:ℝ)-(X4 h (cI ∘ t) j c:ℝ))^2) := by
  rw [roundScore_formula t h cI cJ id id (fun _ => rfl) (fun _ => rfl),roundScore_formula t h cI cJ a b ha hb]
  simp only [id_eq]
  have halg (x y : ℝ) : (2*x*x-x^2)-(2*x*y-y^2)=(y-x)^2 := by ring
  rw [show ∀ x y z w : ℝ,x+y-(z+w)=(x-z)+(y-w) by intros; ring]
  simp only [←Finset.sum_sub_distrib,halg]
end PinningRound
end SidorenkoCounterexample

end

end OAI

namespace OAI


section

namespace SidorenkoCounterexample
open scoped BigOperators
def X48 : Fin 13 → Fin 35 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def X43 : Fin 22 → Fin 35 := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def X37 : Fin 13 → Fin 35 := ![0, 2, 0, 2, 1, 0, 1, 1, 1, 2, 1, 2, 1]
def X30 : Fin 22 → Fin 35 := ![3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
def X36 : Fin 13 → Fin 35 := ![0, 2, 0, 2, 1, 0, 1, 1, 1, 2, 1, 2, 1]
def X29 : Fin 22 → Fin 35 := ![6, 6, 9, 9, 3, 4, 4, 3, 7, 7, 3, 3, 4, 4, 8, 7, 8, 7, 5, 4, 5, 4]
def X35 : Fin 13 → Fin 35 := ![2, 11, 0, 12, 6, 1, 3, 4, 5, 9, 8, 10, 7]
def X28 : Fin 22 → Fin 35 := ![16, 16, 19, 19, 13, 14, 14, 13, 17, 17, 13, 13, 14, 14, 18, 17, 18, 17, 15, 14, 15, 14]
def X67 : Fin 13 → Fin 35 := ![2, 11, 0, 12, 6, 1, 3, 4, 5, 9, 8, 10, 7]
def X63 : Fin 22 → Fin 35 := ![25, 26, 33, 34, 13, 20, 21, 15, 29, 30, 16, 14, 19, 18, 32, 28, 31, 27, 24, 22, 23, 17]
def histLeft0 : Fin 13 → Fin 35 → ℕ := ![![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histLeft0_correct : ∀ v c, X4 X15 (fun k : X3 => X43 k.1) v c=histLeft0 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineLeft0_iff : ∀ v w, X37 v=X37 w ↔ X48 v=X48 w ∧ histLeft0 v=histLeft0 w := by
  intro v; fin_cases v <;> decide +kernel
def histRight0 : Fin 22 → Fin 35 → ℕ := ![![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histRight0_correct : ∀ v c, X4 (fun k : X3 => k.1) (fun k : X3 => X48 (X15 k)) v c=histRight0 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineRight0_iff : ∀ v w, X30 v=X30 w ↔ X43 v=X43 w ∧ histRight0 v=histRight0 w := by
  intro v; fin_cases v <;> decide +kernel
def histLeft1 : Fin 13 → Fin 35 → ℕ := ![![0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histLeft1_correct : ∀ v c, X4 X15 (fun k : X3 => X30 k.1) v c=histLeft1 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineLeft1_iff : ∀ v w, X36 v=X36 w ↔ X37 v=X37 w ∧ histLeft1 v=histLeft1 w := by
  intro v; fin_cases v <;> decide +kernel
def histRight1 : Fin 22 → Fin 35 → ℕ := ![![1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histRight1_correct : ∀ v c, X4 (fun k : X3 => k.1) (fun k : X3 => X37 (X15 k)) v c=histRight1 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineRight1_iff : ∀ v w, X29 v=X29 w ↔ X30 v=X30 w ∧ histRight1 v=histRight1 w := by
  intro v; fin_cases v <;> decide +kernel
def histLeft2 : Fin 13 → Fin 35 → ℕ := ![![0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 3, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histLeft2_correct : ∀ v c, X4 X15 (fun k : X3 => X29 k.1) v c=histLeft2 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineLeft2_iff : ∀ v w, X35 v=X35 w ↔ X36 v=X36 w ∧ histLeft2 v=histLeft2 w := by
  intro v; fin_cases v <;> decide +kernel
def histRight2 : Fin 22 → Fin 35 → ℕ := ![![1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histRight2_correct : ∀ v c, X4 (fun k : X3 => k.1) (fun k : X3 => X36 (X15 k)) v c=histRight2 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineRight2_iff : ∀ v w, X28 v=X28 w ↔ X29 v=X29 w ∧ histRight2 v=histRight2 w := by
  intro v; fin_cases v <;> decide +kernel
def histLeft3 : Fin 13 → Fin 35 → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histLeft3_correct : ∀ v c, X4 X15 (fun k : X3 => X28 k.1) v c=histLeft3 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineLeft3_iff : ∀ v w, X67 v=X67 w ↔ X35 v=X35 w ∧ histLeft3 v=histLeft3 w := by
  intro v; fin_cases v <;> decide +kernel
def histRight3 : Fin 22 → Fin 35 → ℕ := ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
set_option maxHeartbeats 400000000 in
lemma histRight3_correct : ∀ v c, X4 (fun k : X3 => k.1) (fun k : X3 => X35 (X15 k)) v c=histRight3 v c := by
  intro v; fin_cases v <;> decide +kernel
set_option maxHeartbeats 400000000 in
lemma refineRight3_iff : ∀ v w, X63 v=X63 w ↔ X28 v=X28 w ∧ histRight3 v=histRight3 w := by
  intro v; fin_cases v <;> decide +kernel
lemma refineLeft_final : Function.Injective X67 := by decide +kernel
lemma refineRight_final : Function.Injective X63 := by decide +kernel
end SidorenkoCounterexample

end

end OAI

namespace OAI


section

namespace SidorenkoCounterexample
open Classical Filter
open scoped BigOperators Topology
section Mix
variable {A : Type*} [Fintype A]
lemma exists_positive_perturbation (f g : A → ℝ) (hf : ∀ a,0≤f a)
    (hg : ∀ a,f a=0 → 0≤g a) :
    ∃ ε : ℝ,0<ε ∧ ∀ a,0≤f a+ε*g a ∧ (f a+ε*g a=0 ↔ f a=0 ∧ g a=0) := by
  have hv : ∀ᶠ ε : ℝ in nhds 0,∀ a,f a≠0 → 0<f a+ε*g a := by
    apply eventually_all.mpr; intro a
    by_cases h : f a=0
    · exact Filter.Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hpos : 0<f a := lt_of_le_of_ne (hf a) (Ne.symm h)
      have ht : Tendsto (fun ε : ℝ => f a+ε*g a) (nhds 0) (nhds (f a)) := by
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => f a) (nhds 0) (nhds (f a))).add ((tendsto_id : Tendsto (fun ε : ℝ => ε) (nhds 0) (nhds 0)).mul_const (g a))
      exact (ht.eventually (lt_mem_nhds hpos)).mono (fun _ h _ => h)
  have hw : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),0<ε ∧ ∀ a,f a≠0 → 0<f a+ε*g a :=
    eventually_mem_nhdsWithin.and (hv.filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,hε,he⟩ := hw.exists
  refine ⟨ε,hε,fun a => ?_⟩
  by_cases ha : f a=0
  · have hga := hg a ha
    rw [ha,zero_add]
    refine ⟨mul_nonneg hε.le hga,?_⟩
    simp only [true_and]
    exact mul_eq_zero.trans (or_iff_right (ne_of_gt hε))
  · have hp := he a ha
    exact ⟨hp.le,iff_of_false (ne_of_gt hp) (fun h => ha h.1)⟩
end Mix
section Pin
variable {I J E C : Type*} [Fintype I] [Fintype J] [Fintype E] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C]
omit [DecidableEq I] [DecidableEq C] in
lemma sum_hist_sq_nonneg (f g : I → C → ℕ) :
    0≤∑ i,∑ c,((f i c:ℝ)-(g i c:ℝ))^2 :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
omit [DecidableEq I] [DecidableEq C] in
lemma sum_hist_sq_eq_zero (f g : I → C → ℕ) :
    (∑ i,∑ c,((f i c:ℝ)-(g i c:ℝ))^2)=0 ↔ f=g := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Finset.mem_univ,forall_true_left]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),Finset.mem_univ,forall_true_left,
    sq_eq_zero_iff,sub_eq_zero,Nat.cast_inj]
  exact ⟨fun h => funext (fun i => funext (h i)),fun h => by rw [h]; simp⟩
lemma roundScore_loss_properties (t : E → I) (h : E → J) (cI : I → C) (cJ : J → C)
    (a : I → I) (b : J → J) (ha : ∀ i,cI (a i)=cI i) (hb : ∀ j,cJ (b j)=cJ j) :
    let loss := (X62 t h cI cJ).score t h id id-(X62 t h cI cJ).score t h a b
    0≤loss ∧ (loss=0 ↔
      (∀ i,X4 t (cJ ∘ h) (a i)=X4 t (cJ ∘ h) i) ∧
      (∀ j,X4 h (cI ∘ t) (b j)=X4 h (cI ∘ t) j)) := by
  dsimp only
  rw [roundScore_loss t h cI cJ a b ha hb]
  have hL := sum_hist_sq_nonneg (fun i => X4 t (cJ ∘ h) (a i)) (X4 t (cJ ∘ h))
  have hR := sum_hist_sq_nonneg (fun j => X4 h (cI ∘ t) (b j)) (X4 h (cI ∘ t))
  refine ⟨add_nonneg hL hR,?_⟩
  rw [add_eq_zero_iff_of_nonneg hL hR,sum_hist_sq_eq_zero,sum_hist_sq_eq_zero]
  simp only [funext_iff]

noncomputable def X12.mix (s r : X12 I J) (ε : ℝ) : X12 I J where
  left i := s.left i+ε*r.left i
  right j := s.right j+ε*r.right j
  pair i j := s.pair i j+ε*r.pair i j
omit [DecidableEq I] [DecidableEq J] in
lemma X12.score_mix (s r : X12 I J) (ε : ℝ)
    (t : E → I) (h : E → J) (a : I → I) (b : J → J) :
    (s.mix r ε).score t h a b=s.score t h a b+ε*r.score t h a b := by
  simp only [score,mix,Finset.sum_add_distrib,←Finset.mul_sum]; ring

def PreservesColors (cI : I → C) (cJ : J → C) (m : (I → I) × (J → J)) : Prop :=
  (∀ i,cI (m.1 i)=cI i) ∧ ∀ j,cJ (m.2 j)=cJ j
lemma pinning_step (t : E → I) (h : E → J) (cI dI : I → C) (cJ dJ : J → C)
    (hI : ∀ v w,dI v=dI w ↔ cI v=cI w ∧ X4 t (cJ ∘ h) v=X4 t (cJ ∘ h) w)
    (hJ : ∀ v w,dJ v=dJ w ↔ cJ v=cJ w ∧ X4 h (cI ∘ t) v=X4 h (cI ∘ t) w)
    (s : X12 I J)
    (hs : ∀ m : (I → I) × (J → J),0≤ s.score t h id id-s.score t h m.1 m.2 ∧
      (s.score t h id id-s.score t h m.1 m.2=0 ↔ PreservesColors cI cJ m)) :
    ∃ snew : X12 I J,∀ m : (I → I) × (J → J),0≤ snew.score t h id id-snew.score t h m.1 m.2 ∧
      (snew.score t h id id-snew.score t h m.1 m.2=0 ↔ PreservesColors dI dJ m) := by
  let r := X62 t h cI cJ
  let f (m : (I → I) × (J → J)) := s.score t h id id-s.score t h m.1 m.2
  let g (m : (I → I) × (J → J)) := r.score t h id id-r.score t h m.1 m.2
  have hg (m) (hm : f m=0) := (hs m).2.mp hm
  have hp (m) (hm : f m=0) := roundScore_loss_properties t h cI cJ m.1 m.2 (hg m hm).1 (hg m hm).2
  obtain ⟨ε,hε,he⟩ := exists_positive_perturbation f g (fun m => (hs m).1) (fun m hm => (hp m hm).1)
  refine ⟨s.mix r ε,fun m => ?_⟩
  have halg : (s.mix r ε).score t h id id-(s.mix r ε).score t h m.1 m.2=f m+ε*g m := by
    simp only [X12.score_mix,f,g]; ring
  rw [halg]
  refine ⟨(he m).1,(he m).2.trans ?_⟩
  constructor
  · rintro ⟨hf,hg0⟩
    obtain ⟨hL,hR⟩ := (hp m hf).2.mp hg0
    exact ⟨fun i => (hI _ _).mpr ⟨(hg m hf).1 i,hL i⟩,fun j => (hJ _ _).mpr ⟨(hg m hf).2 j,hR j⟩⟩
  · intro hm
    have hc : PreservesColors cI cJ m := ⟨fun i => ((hI _ _).mp (hm.1 i)).1,fun j => ((hJ _ _).mp (hm.2 j)).1⟩
    have hf := (hs m).2.mpr hc
    exact ⟨hf,(hp m hf).2.mpr ⟨fun i => ((hI _ _).mp (hm.1 i)).2,fun j => ((hJ _ _).mp (hm.2 j)).2⟩⟩
end Pin
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
lemma pinning_complex : ∃ s : X12 (Fin 13) (Fin 22),
    ∀ a b,(a,b)≠(id,id) → s.score X15 (fun k : X3 => k.1) a b < s.score X15 (fun k : X3 => k.1) id id := by
  let t := X15
  let h := fun k : X3 => k.1
  let s0 : X12 (Fin 13) (Fin 22) := ⟨fun _ => 0,fun _ => 0,fun _ _ => 0⟩
  have hcI : ∀ i,X48 i=0 := by decide
  have hcJ : ∀ j,X43 j=1 := by decide
  have hs0 (m : (Fin 13 → Fin 13) × (Fin 22 → Fin 22)) :
      0 ≤ s0.score t h id id-s0.score t h m.1 m.2 ∧
      (s0.score t h id id-s0.score t h m.1 m.2=0 ↔ PreservesColors X48 X43 m) := by
    simp only [X12.score,s0,Finset.sum_const_zero,add_zero,sub_self,le_refl,true_and]
    exact iff_of_true trivial ⟨fun i => (hcI _).trans (hcI i).symm,fun j => (hcJ _).trans (hcJ j).symm⟩
  have hL0 : X4 t (X43 ∘ h)=histLeft0 := funext (fun i => funext (histLeft0_correct i))
  have hR0 : X4 h (X48 ∘ t)=histRight0 := funext (fun j => funext (histRight0_correct j))
  have hI0 : ∀ v w,X37 v=X37 w ↔ X48 v=X48 w ∧
      X4 t (X43 ∘ h) v=X4 t (X43 ∘ h) w := by
    simpa only [hL0] using refineLeft0_iff
  have hJ0 : ∀ v w,X30 v=X30 w ↔ X43 v=X43 w ∧
      X4 h (X48 ∘ t) v=X4 h (X48 ∘ t) w := by
    simpa only [hR0] using refineRight0_iff
  obtain ⟨s1,hs1⟩ := pinning_step t h X48 X37 X43 X30 hI0 hJ0 s0 hs0
  have hL1 : X4 t (X30 ∘ h)=histLeft1 := funext (fun i => funext (histLeft1_correct i))
  have hR1 : X4 h (X37 ∘ t)=histRight1 := funext (fun j => funext (histRight1_correct j))
  have hI1 : ∀ v w,X36 v=X36 w ↔ X37 v=X37 w ∧
      X4 t (X30 ∘ h) v=X4 t (X30 ∘ h) w := by
    simpa only [hL1] using refineLeft1_iff
  have hJ1 : ∀ v w,X29 v=X29 w ↔ X30 v=X30 w ∧
      X4 h (X37 ∘ t) v=X4 h (X37 ∘ t) w := by
    simpa only [hR1] using refineRight1_iff
  obtain ⟨s2,hs2⟩ := pinning_step t h X37 X36 X30 X29 hI1 hJ1 s1 hs1
  have hL2 : X4 t (X29 ∘ h)=histLeft2 := funext (fun i => funext (histLeft2_correct i))
  have hR2 : X4 h (X36 ∘ t)=histRight2 := funext (fun j => funext (histRight2_correct j))
  have hI2 : ∀ v w,X35 v=X35 w ↔ X36 v=X36 w ∧
      X4 t (X29 ∘ h) v=X4 t (X29 ∘ h) w := by
    simpa only [hL2] using refineLeft2_iff
  have hJ2 : ∀ v w,X28 v=X28 w ↔ X29 v=X29 w ∧
      X4 h (X36 ∘ t) v=X4 h (X36 ∘ t) w := by
    simpa only [hR2] using refineRight2_iff
  obtain ⟨s3,hs3⟩ := pinning_step t h X36 X35 X29 X28 hI2 hJ2 s2 hs2
  have hL3 : X4 t (X28 ∘ h)=histLeft3 := funext (fun i => funext (histLeft3_correct i))
  have hR3 : X4 h (X35 ∘ t)=histRight3 := funext (fun j => funext (histRight3_correct j))
  have hI3 : ∀ v w,X67 v=X67 w ↔ X35 v=X35 w ∧
      X4 t (X28 ∘ h) v=X4 t (X28 ∘ h) w := by
    simpa only [hL3] using refineLeft3_iff
  have hJ3 : ∀ v w,X63 v=X63 w ↔ X28 v=X28 w ∧
      X4 h (X35 ∘ t) v=X4 h (X35 ∘ t) w := by
    simpa only [hR3] using refineRight3_iff
  obtain ⟨s4,hs4⟩ := pinning_step t h X35 X67 X28 X63 hI3 hJ3 s3 hs3
  refine ⟨s4,fun a b hne => ?_⟩
  have hp := hs4 (a,b)
  have hn : s4.score t h id id-s4.score t h a b≠0 := by
    intro hz
    have hc := hp.2.mp hz
    apply hne
    exact Prod.ext (funext (fun i => refineLeft_final (hc.1 i))) (funext (fun j => refineRight_final (hc.2 j)))
  exact sub_pos.mp (lt_of_le_of_ne hp.1 (Ne.symm hn))
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical Filter
open scoped BigOperators Topology
section Weights
variable {A I : Type*} [Fintype A] [Nonempty A] [Fintype I]
noncomputable def X51 (s : A → ℝ) (ρ : ℝ) : ℝ := ∑ a,Real.exp (ρ*s a)
lemma exponentialNormalizer_pos (s : A → ℝ) (ρ : ℝ) : 0<X51 s ρ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
noncomputable def X31 (s : A → ℝ) (ρ : ℝ) : X2 A where
  weight a := Real.exp (ρ*s a)/X51 s ρ
  nonneg _ := div_nonneg (Real.exp_pos _).le (exponentialNormalizer_pos s ρ).le
  total := by rw [←Finset.sum_div]; exact div_self (ne_of_gt (exponentialNormalizer_pos s ρ))
lemma prod_exp_weight (ρ : ℝ) (s : I → ℝ) :
    (∏ i,Real.exp (ρ*s i))=Real.exp (ρ*∑ i,s i) := by
  rw [Finset.mul_sum,Real.exp_sum]
lemma exponentialPrior_product (s : A → ℝ) (ρ : ℝ) (a : I → A) :
    (∏ i,(X31 s ρ).weight (a i))=
      Real.exp (ρ*∑ i,s (a i))/(X51 s ρ)^Fintype.card I := by
  simp only [X31,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,prod_exp_weight]
omit [Nonempty A] in
lemma exponential_dominant_limit (s c : A → ℝ) (a₀ : A) (hs : ∀ a,a≠a₀ → s a<s a₀) :
    Tendsto (fun ρ : ℝ => ∑ a,c a*Real.exp (ρ*(s a-s a₀))) atTop (nhds (c a₀)) := by
  have h (a : A) : Tendsto (fun ρ : ℝ => c a*Real.exp (ρ*(s a-s a₀))) atTop
      (nhds (if a=a₀ then c a₀ else 0)) := by
    by_cases ha : a=a₀
    · subst a; simp
    · have hd : s a-s a₀<0 := sub_neg.mpr (hs a ha)
      have ht := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hd (tendsto_id : Tendsto (fun ρ : ℝ => ρ) atTop atTop))
      simpa only [ha,ite_false,mul_comm,mul_zero,Function.comp_def,id_eq] using ht.const_mul (c a)
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] using tendsto_finsetSum Finset.univ (fun a _ => h a)
omit [Nonempty A] in
lemma exponential_dominant_negative (s c : A → ℝ) (a₀ : A) (hs : ∀ a,a≠a₀ → s a<s a₀)
    (hc : c a₀<0) : ∃ ρ : ℝ,0<ρ ∧ (∑ a,c a*Real.exp (ρ*s a))<0 := by
  have hlim := exponential_dominant_limit s c a₀ hs
  have he := (hlim.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 0)
  obtain ⟨ρ,hρ,hpos⟩ := he.exists
  refine ⟨ρ,hpos,?_⟩
  have halg : (∑ a,c a*Real.exp (ρ*s a))=
      Real.exp (ρ*s a₀)*(∑ a,c a*Real.exp (ρ*(s a-s a₀))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [mul_left_comm,←Real.exp_add]
    congr 2; ring
  rw [halg]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hρ
end Weights
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
section Gibbs
variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E] [Nonempty I] [Nonempty J]
noncomputable def X38 (s : X12 I J) (ρ M : ℝ) (a : I) (b : J) : ℝ :=
  Real.exp (ρ*(s.pair a b-M))
omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
lemma gibbsThinning_pos (s : X12 I J) (ρ M : ℝ) (a : I) (b : J) :
    0<X38 s ρ M a b := Real.exp_pos _
omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
lemma gibbsThinning_le_one (s : X12 I J) (ρ M : ℝ) (hρ : 0≤ρ)
    (hM : ∀ a b,s.pair a b≤M) (a : I) (b : J) : X38 s ρ M a b≤1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos hρ (sub_nonpos.mpr (hM a b))
noncomputable def X64 (s : X12 I J) (ρ M : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-ρ*(n:ℝ)*M)/((X51 s.left ρ)^Fintype.card I*(X51 s.right ρ)^Fintype.card J)
lemma gibbsPrefactor_pos (s : X12 I J) (ρ M : ℝ) (n : ℕ) : 0<X64 s ρ M n := by
  unfold X64
  exact div_pos (Real.exp_pos _) (mul_pos (pow_pos (exponentialNormalizer_pos _ _) _) (pow_pos (exponentialNormalizer_pos _ _) _))
lemma gibbs_weight_formula (s : X12 I J) (ρ M : ℝ) (t : E → I) (h : E → J)
    (a : I → I) (b : J → J) :
    (∏ i,(X31 s.left ρ).weight (a i))*(∏ j,(X31 s.right ρ).weight (b j))*
        (∏ e,X38 s ρ M (a (t e)) (b (h e)))=
      X64 s ρ M (Fintype.card E)*Real.exp (ρ*s.score t h a b) := by
  simp only [exponentialPrior_product,X38,prod_exp_weight]
  rw [div_mul_div_comm,div_mul_eq_mul_div,mul_assoc,←Real.exp_add,←Real.exp_add]
  unfold X64
  rw [div_mul_eq_mul_div,←Real.exp_add]
  congr 2
  simp only [X12.score,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring
end Gibbs
end SidorenkoCounterexample

end



section

namespace SidorenkoCounterexample
open Classical
open scoped BigOperators
lemma averagedCoefficient_gibbs (s : X12 (Fin 13) (Fin 22)) (ρ M : ℝ)
    (h0 : ∀ a b,0≤X38 s ρ M a b) (h1 : ∀ a b,X38 s ρ M a b≤1) :
    X17 (X31 s.left ρ) (X31 s.right ρ)
      (fun a b => X61 (X50 a b) (X38 s ρ M a b) (h0 a b) (h1 a b))=
      X64 s ρ M 66*(∑ m : (Fin 13 → Fin 13) × (Fin 22 → Fin 22),
        X22 X50 m.1 m.2*Real.exp (ρ*s.score X15 (fun k : X3 => k.1) m.1 m.2)) := by
  unfold X17 X2.mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  dsimp only
  rw [typedCoefficient_thinned]
  change ((∏ i,(X31 s.left ρ).weight (m.1 i))*(∏ j,(X31 s.right ρ).weight (m.2 j)))*
    ((∏ k : X3,X38 s ρ M (m.1 (X15 k)) (m.2 k.1))*X22 X50 m.1 m.2)=_
  rw [←mul_assoc,gibbs_weight_formula]
  have hc : Fintype.card X3=66 := by decide
  rw [hc]; ring
lemma exists_negative_coefficient : ∃ (π : X2 (Fin 13)) (ν : X2 (Fin 22))
    (p : Fin 13 → Fin 22 → X2 (X9 X3)),
    (∀ a b α,α≠∅ → (p a b).mean (X11 α)=0) ∧ X17 π ν p<0 := by
  obtain ⟨s,hs⟩ := pinning_complex
  let Q := fun m : (Fin 13 → Fin 13) × (Fin 22 → Fin 22) => s.score X15 (fun k : X3 => k.1) m.1 m.2
  let C := fun m : (Fin 13 → Fin 13) × (Fin 22 → Fin 22) => X22 X50 m.1 m.2
  have hc : C (id,id)<0 := by
    change X18 (fun k => X10 (X50 (X15 k) k.1))<0
    rw [basePairLaw_identity]; exact neg_neg_of_pos (pow_pos (by norm_num) _)
  obtain ⟨ρ,hρ,hneg⟩ := exponential_dominant_negative Q C (id,id) (fun m hm => hs m.1 m.2 hm) hc
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ab : Fin 13 × Fin 22 => s.pair ab.1 ab.2)
  have hM (a : Fin 13) (b : Fin 22) : s.pair a b≤M := Finset.le_sup' (fun ab : Fin 13 × Fin 22 => s.pair ab.1 ab.2) (Finset.mem_univ (a,b))
  have h0 (a : Fin 13) (b : Fin 22) : 0≤X38 s ρ M a b := (gibbsThinning_pos s ρ M a b).le
  have h1 (a : Fin 13) (b : Fin 22) : X38 s ρ M a b≤1 := gibbsThinning_le_one s ρ M hρ.le hM a b
  refine ⟨X31 s.left ρ,X31 s.right ρ,
    (fun a b => X61 (X50 a b) (X38 s ρ M a b) (h0 a b) (h1 a b)),?_,?_⟩
  · intro a b α hα
    exact thinnedLaw_zero _ (basePairLaw_zero a b) _ _ _ α hα
  · rw [averagedCoefficient_gibbs]
    exact mul_neg_of_pos_of_neg (gibbsPrefactor_pos s ρ M 66) hneg
end SidorenkoCounterexample

end

end OAI

open OAI.SidorenkoCounterexample in
theorem OMA.solution : OMA.R_SidorenkoConjecture_sidorenko_conjecture_graphon_R1_H1_R1_H1_R1.H2 := by
  intro M _ _ R hR0 hR1 hRs hlim_raw
  have hlim : ∀ (T : Fin 22 → Finset (Fin 3)) (ξ : Fin 22 → Fin 3 → ℤ),
      (∀ j k, ξ j k = 1 ∨ ξ j k = -1) →
      Filter.Tendsto (fun q : X60 => X42 (R q) T ξ) X58
        (nhds (X8 (X33 1 T ξ))) := by
    intro T ξ hξ
    have ht := hlim_raw T ξ hξ
    have hfn : (fun q : X60 => X42 (R q) T ξ) = fun q =>
        (∑ xy : (Fin 13 → M q) × (Fin 22 → M q),
          ∏ j, ∏ k ∈ T j, R q (ξ j k) (xy.1 (X23 j k) - xy.2 j)) /
        (Fintype.card ((Fin 13 → M q) × (Fin 22 → M q)) : ℝ) := by
      funext q
      unfold X42 X8
      convert rfl
    have hlim_eq : X8 (X33 1 T ξ) = (∑ η : Fin 33 → Bool, ∏ j, ∏ k,
        if X39 k ∈ T j ∧ X34 k ∈ T j then
          1 + (if η (X27 j k) then (1 : ℝ) else -1) * (ξ j (X39 k) : ℝ) * (ξ j (X34 k) : ℝ)
        else 1) / (Fintype.card (Fin 33 → Bool) : ℝ) := by
      unfold X8 X33 boolFacePolynomial
      simp only [one_mul, X24]
    rw [hfn, hlim_eq]
    exact ht
  obtain ⟨π, ν, p, hp, hneg⟩ := exists_negative_coefficient
  obtain ⟨ε, hε, hε1, hgap⟩ := exists_dilution_gap (X17 π ν p)
    (X17 ν π (fun b a => p a b)) hneg
  let π' := π.X72 ε hε.le hε1.le
  let p' := X54 p
  have hp' := dilutedPairLaw_zero p hp
  have ht0 := typedKernel_tendsto M R hlim π' ν p' hp'
  have ht1 := typedKernel_tendsto M R hlim ν π' (fun b a => p' a b) (fun b a => hp' a b)
  have ht := ht0.mul ht1
  have hcoef : (1 + X17 π' ν p') * (1 + X17 ν π' (fun b a => p' a b)) < 1 := by
    simpa only [π', p', coefficient_dilution_left, coefficient_dilution_right] using hgap
  obtain ⟨q, hq⟩ := (ht.eventually (gt_mem_nhds hcoef)).exists
  let L := X56 (K := X3) (W := M q) π'
  let Rlaw := X56 (K := X3) (W := M q) ν
  let Wker := X47 (R q) p'
  refine ⟨Option (Fin 13) × (X3 → M q), Fin 22 × (X3 → M q),
    inferInstance, inferInstance, ⟨(none, fun _ => 0)⟩, ⟨(0, fun _ => 0)⟩,
    L.weight, Rlaw.weight, Wker, L.nonneg, L.total, Rlaw.nonneg, Rlaw.total,
    typedKernel_nonneg (R q) (hR0 q) p', ?_, ?_⟩
  · exact typedKernel_mean (R q) (hR1 q) π' ν p'
  · have he : X20 Rlaw L (fun y x => Wker x y) =
        X20 Rlaw L (X47 (R q) (fun b a => p' a b)) := by
      apply bipartiteMoment_congr
      intro y x; exact typedKernel_transpose (R q) (hRs q) p' x y
    change X20 L Rlaw Wker * X20 Rlaw L (X47 (R q) (fun b a => p' a b)) < 1 at hq
    rw [← he] at hq
    have h1 : (∑ x : Fin 13 → Option (Fin 13) × (X3 → M q), (∏ i, L.weight (x i)) *
        ∑ y : Fin 22 → Fin 22 × (X3 → M q), (∏ j, Rlaw.weight (y j)) *
          ∏ k : Fin 22 × Fin 3, Wker (x (X23 k.1 k.2)) (y k.1)) =
        X20 L Rlaw Wker := by
      unfold X20 X2.mean X2.X13
      simp only [X15]
    have h2 : (∑ y : Fin 13 → Fin 22 × (X3 → M q), (∏ i, Rlaw.weight (y i)) *
        ∑ x : Fin 22 → Option (Fin 13) × (X3 → M q), (∏ j, L.weight (x j)) *
          ∏ k : Fin 22 × Fin 3, Wker (x k.1) (y (X23 k.1 k.2))) =
        X20 Rlaw L (fun y x => Wker x y) := by
      unfold X20 X2.mean X2.X13
      simp only [X15]
    dsimp only
    change (∑ x : Fin 13 → Option (Fin 13) × (X3 → M q), (∏ i, L.weight (x i)) *
        ∑ y : Fin 22 → Fin 22 × (X3 → M q), (∏ j, Rlaw.weight (y j)) *
          ∏ k : Fin 22 × Fin 3, Wker (x (X23 k.1 k.2)) (y k.1)) *
      (∑ y : Fin 13 → Fin 22 × (X3 → M q), (∏ i, Rlaw.weight (y i)) *
        ∑ x : Fin 22 → Option (Fin 13) × (X3 → M q), (∏ j, L.weight (x j)) *
          ∏ k : Fin 22 × Fin 3, Wker (x k.1) (y (X23 k.1 k.2))) < 1
    rw [h1, h2]
    exact hq
