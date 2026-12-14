import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.IntervalCases

/- Erdős 23, n5 low-degree branch.
This is a reduction, not an unconditional proof. The three discharged cases are
at most 50 edges, at least 117 edges, and an independent set of size at least 15.
The two remaining hypotheses separate the sparse catalogue range from the
higher-density range. -/

open Finset BigOperators
namespace E23Sparse
variable {V : Type} [Fintype V] [DecidableEq V]


lemma toggle_invol (u : V) : Function.Involutive ((fun f : V → Bool => Function.update f u (!(f u)))) := by
  intro f
  funext x
  by_cases h : x = u
  · subst x
    simp 
  · simp [h]

lemma paired_colors (u v : V) (hne : u ≠ v) :
    2 * (∑ f : V → Bool, if f u = f v then (1 : ℕ) else 0) =
      Fintype.card (V → Bool) := by
  let e : Equiv.Perm (V → Bool) := (toggle_invol u).toPerm ((fun f : V → Bool => Function.update f u (!(f u))))
  have he (f : V → Bool) : e f u = !f u := by simp [e,Function.Involutive.toPerm]
  have hev (f : V → Bool) : e f v = f v := by
    simp [e,Function.Involutive.toPerm,Ne.symm hne]
  have hs := e.sum_comp Finset.univ (fun f : V → Bool => if f u = f v then (1 : ℕ) else 0) (by simp)
  have hh (f : V → Bool) :
      (if e f u = e f v then (1 : ℕ) else 0) +
      (if f u = f v then (1 : ℕ) else 0) = 1 := by
    rw [he,hev]
    cases f u <;> cases f v <;> decide
  have htotal : (∑ f : V → Bool, ((if e f u = e f v then (1 : ℕ) else 0) +
        (if f u = f v then (1 : ℕ) else 0))) = Fintype.card (V → Bool) := by
    simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [Finset.sum_add_distrib] at htotal
  change (∑ f : V → Bool, if e f u = e f v then (1 : ℕ) else 0) =
    (∑ f : V → Bool, if f u = f v then (1 : ℕ) else 0) at hs
  rw [hs] at htotal
  omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]


lemma defect_total :
    2 * (∑ f : V → Bool, (fun f : V → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f) =
      Fintype.card (V → Bool) * (∑ u, ∑ v, if G.Adj u v then (1 : ℕ) else 0) := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (V → Bool))),Finset.mul_sum]
  have perpair (u v : V) :
      2 * (∑ f : V → Bool, if G.Adj u v ∧ f u = f v then (1 : ℕ) else 0) =
        Fintype.card (V → Bool) * (if G.Adj u v then 1 else 0) := by
    by_cases h : G.Adj u v
    · simp only [h,true_and,if_true,mul_one]
      exact paired_colors u v h.ne
    · simp [h]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Finset.mul_sum, perpair]

theorem sparse_cut (h : (∑ u, ∑ v, if G.Adj u v then (1 : ℕ) else 0) ≤ 100) :
    ∃ f : V → Bool, (fun f : V → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f ≤ 50 := by
  classical
  by_contra! hn
  have hge : Fintype.card (V → Bool) * 51 ≤ ∑ f : V → Bool, (fun f : V → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f := by
    calc
      _ = ∑ _ : V → Bool, (51 : ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun f _ => hn f)
  have hpos : 0 < Fintype.card (V → Bool) := Fintype.card_pos
  have htt := defect_total G
  have hupper : ∑ f : V → Bool, (fun f : V → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f ≤ Fintype.card (V → Bool) * 50 := by
    have hl := Nat.mul_le_mul_left (Fintype.card (V → Bool)) h
    rw [← htt] at hl
    nlinarith
  nlinarith

lemma degree_as_sum (u : V) :
    (∑ v, if G.Adj u v then (1 : ℕ) else 0) = G.degree u := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext v
  simp

theorem sparse_cut_edges (h : G.edgeFinset.card ≤ 50) :
    ∃ f : V → Bool, (fun f : V → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f ≤ 50 := by
  apply sparse_cut
  simp_rw [degree_as_sum, G.sum_degrees_eq_twice_card_edges]
  omega

end E23Sparse

open Finset BigOperators
namespace E23DenseGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma row (u : V) : (∑ v, (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) u v) = G.degree u := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← G.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext v
  simp

lemma rowswap (u v : V) : (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) u v = (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) v u := by
  simp only [G.adj_comm u v]

theorem totals :
    (∑ x, ∑ u, (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) x u * G.degree u) = ∑ u, G.degree u * G.degree u := by
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [←sum_mul, ←row G u]
  congr 1
  exact sum_congr rfl (fun x _ => rowswap G x u)


theorem chord_le (d : ℕ) : 19*d ≤ d*d + 90 := by
  by_cases h : d ≤ 9
  · have he : (d:ℤ) ≤ 9 := by omega
    have hp := Int.mul_nonneg (show 0 ≤ 9-(d:ℤ) by omega) (show 0 ≤ 10-(d:ℤ) by omega)
    exact_mod_cast (show 19*(d:ℤ) ≤ (d:ℤ)*(d:ℤ)+90 by nlinarith)
  · have hp := Int.mul_nonneg (show 0 ≤ (d:ℤ)-9 by omega) (show 0 ≤ (d:ℤ)-10 by omega)
    exact_mod_cast (show 19*(d:ℤ) ≤ (d:ℤ)*(d:ℤ)+90 by nlinarith)

end E23DenseGraph

open Finset BigOperators
namespace E23Extension
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]



lemma add_bad (s : Finset V) (f : V → Bool) (x : V) (b : Bool) (hx : x ∉ s) :
    (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (insert x s) (Function.update f x b) = (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) s f + 2 * (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x b := by
  let g := Function.update f x b
  have hf (u : V) (hu : u ∈ s) : g u = f u := Function.update_of_ne (by rintro rfl; exact hx hu) _ _
  have hgx : g x = b := Function.update_self _ _ _
  change (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (insert x s) g = _
  dsimp only
  rw [sum_insert hx]
  have hline (u : V) (hu : u ∈ s) :
      (∑ v ∈ insert x s, if G.Adj u v ∧ g u = g v then 1 else 0) =
      (if G.Adj x u ∧ f u = b then (1:ℕ) else 0) +
      (∑ v ∈ s, if G.Adj u v ∧ f u = f v then 1 else 0) := by
    rw [sum_insert hx, hf u hu, hgx]
    simp only [G.adj_comm u x]
    congr 1
    exact sum_congr rfl (fun v hv => by rw [hf v hv])
  rw [sum_congr rfl hline, sum_add_distrib, sum_insert hx, hgx]
  simp only [show ¬ G.Adj x x from fun hh => hh.ne rfl, false_and, if_false, zero_add]
  have hcol : (∑ v ∈ s, if G.Adj x v ∧ b = g v then (1:ℕ) else 0) =
      ∑ v ∈ s, if G.Adj x v ∧ f v = b then 1 else 0 :=
    sum_congr rfl fun v hv => by simp only [hf v hv, eq_comm (a:=b)]
  rw [hcol]
  omega

lemma around_pair (s : Finset V) (f : V → Bool) (x : V) :
    (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x false + (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x true ≤ G.degree x := by
  rw [← sum_add_distrib]
  have step (v : V) : (if G.Adj x v ∧ f v = false then 1 else 0) +
      (if G.Adj x v ∧ f v = true then 1 else 0) = (if G.Adj x v then (1:ℕ) else 0) := by
    cases e : f v <;> by_cases h : G.Adj x v <;> simp [e,h]
  simp_rw [step]
  calc
    _ ≤ ∑ v : V, if G.Adj x v then (1:ℕ) else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = G.degree x := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ←G.card_neighborFinset_eq_degree]
      apply congrArg Finset.card
      ext v
      simp

theorem extend (s t : Finset V) (f : V → Bool) (dis : Disjoint s t)
    (k : ℕ) (hd : ∀ v ∈ t, G.degree v ≤ 2*k+1) :
    ∃ g : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (s ∪ t) g ≤ (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) s f + 2*k*t.card := by
  induction t using Finset.induction_on generalizing s f with
  | empty => exact ⟨f, by simp⟩
  | @insert x t hx ih =>
    have xs : x ∉ s := fun h => Finset.disjoint_left.mp dis h (mem_insert_self _ _)
    have xt : Disjoint (insert x s) t := by
      apply Finset.disjoint_left.mpr
      intro y hy ht
      rcases mem_insert.mp hy with rfl|hy
      · exact hx ht
      · exact Finset.disjoint_left.mp dis hy (mem_insert_of_mem ht)
    have hpair := around_pair G s f x
    have hbound := hd x (mem_insert_self _ _)
    obtain ⟨b, hb⟩ : ∃ b:Bool, (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x b ≤ k := by
      by_cases h : (fun (U : Finset V) (f : V → Bool) (i : V) (b : Bool) => (∑ j ∈ U, if G.Adj i j ∧ f j = b then (1 : ℕ) else 0)) s f x false ≤ k
      · exact ⟨false,h⟩
      · exact ⟨true,by omega⟩
    obtain ⟨g,hg⟩ := ih (insert x s) (Function.update f x b) xt (fun v hv => hd v (mem_insert_of_mem hv))
    refine ⟨g,?_⟩
    rw [add_bad G s f x b xs] at hg
    rw [card_insert_of_notMem hx, Nat.mul_add, Nat.mul_one, union_insert, ←insert_union]
    omega
end E23Extension

namespace E23Extension
open Finset BigOperators
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem goodCore (A B : Finset V) (dis : Disjoint A B)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) (A∪B) (fun x => decide (x∈A)) = 0 := by
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  apply if_neg
  intro ⟨he,hh⟩
  by_cases ax : x ∈ A <;> by_cases ay : y ∈ A
  · exact ai x ax y ay he
  · simp [ax,ay] at hh
  · simp [ax,ay] at hh
  · exact bi x ((mem_union.mp hx).resolve_left ax) y ((mem_union.mp hy).resolve_left ay) he

theorem bipCore (A B : Finset V) (dis : Disjoint A B)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (k : ℕ) (bound : ∀ z ∉ A ∪ B, G.degree z ≤ 2*k+1) :
    ∃ g : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) univ g ≤ 2*k*(Fintype.card V - (A.card + B.card)) := by
  obtain ⟨g,h⟩ := extend G (A∪B) (A∪B)ᶜ (fun x => decide (x∈A)) disjoint_compl_right k
    (fun v hv => bound v (mem_compl.mp hv))
  rw [goodCore G A B dis ai bi,zero_add,Finset.card_compl,card_union_of_disjoint dis] at h
  have hall : (A∪B) ∪ (A∪B)ᶜ = univ := by ext x; simp only [mem_union, mem_compl, mem_univ, iff_true]; tauto
  rw [hall] at h
  exact ⟨g,h⟩

theorem adjacent_core (hV : Fintype.card V = 25)
    (ht : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False)
    (hd : ∀ v, G.degree v ≤ 11) (x y : V) (hxy : G.Adj x y) (hs : 20 ≤ G.degree x + G.degree y) :
    ∃ g : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) univ g ≤ 50 := by
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z ha hb
    exact ht z x y ((G.mem_neighborFinset _ _).mp ha).symm ((G.mem_neighborFinset _ _).mp hb).symm hxy
  have ind (z : V) : ∀ u ∈ G.neighborFinset z, ∀ v ∈ G.neighborFinset z, ¬G.Adj u v :=
    fun u hu v hv => ht z u v ((G.mem_neighborFinset _ _).mp hu) ((G.mem_neighborFinset _ _).mp hv)
  obtain ⟨g,hg⟩ := bipCore G A B dis (ind x) (ind y) 5 (fun z _ => hd z)
  simp only [A,B,G.card_neighborFinset_eq_degree,hV] at hg
  dsimp only at hg ⊢
  exact ⟨g,by omega⟩
end E23Extension

open Finset BigOperators E23DenseGraph E23Extension
namespace E23Combined
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem big_edge (hV : Fintype.card V = 25) (he : 119 ≤ G.edgeFinset.card) :
    ∃ x y, G.Adj x y ∧ 20 ≤ G.degree x + G.degree y := by
  by_contra! hn
  have bp (x y : V) :
      (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) x y * G.degree y + (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) y x * G.degree x ≤ 19*(fun i j : V => if G.Adj i j then (1 : ℕ) else 0) x y := by
    rw [←rowswap G x y]
    by_cases h : G.Adj x y
    · have hi := hn x y h
      simp only [h,if_true,one_mul,mul_one]
      omega
    · simp [h]
  have hp := sum_le_sum (s:=(univ : Finset V)) (fun x _ => sum_le_sum
    (s:=(univ : Finset V)) (fun y _ => bp x y))
  simp only [sum_add_distrib, ← mul_sum] at hp
  rw [sum_comm (f:= fun x y => (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) y x * G.degree x)] at hp
  simp_rw [totals,row,G.sum_degrees_eq_twice_card_edges] at hp
  have ch := sum_le_sum (s:= (univ : Finset V)) (fun x _ => chord_le (G.degree x))
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,hV,nsmul_eq_mul,
    G.sum_degrees_eq_twice_card_edges] at ch
  omega

theorem dense119 (hV : Fintype.card V = 25) (he : 119 ≤ G.edgeFinset.card)
    (ht : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False) (hd : ∀ v, G.degree v ≤ 11) :
    ∃ f : V → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then (1:ℕ) else 0) ≤ 50 := by
  obtain ⟨x,y,hxy,hs⟩ := big_edge G hV he
  exact adjacent_core G hV ht hd x y hxy hs

end E23Combined

open Finset BigOperators E23DenseGraph E23Extension
namespace E23Sharp
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem high_core (hV : Fintype.card V = 25) (x : V) (hx : 10 ≤ G.degree x)
    (ht : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False)
    (small : ∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 19)
    (hc : 19 ≤ (univ.filter (fun z => 10 ≤ G.degree z)).card + G.degree x) :
    ∃ f : V → Bool, (fun (U : Finset V) (f : V → Bool) => (∑ i ∈ U, ∑ j ∈ U, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) univ f ≤ 50 := by
  let H := univ.filter (fun z => 10 ≤ G.degree z)
  have memH (z : V) : z ∈ H ↔ 10 ≤ G.degree z := by simp [H]
  have ih : ∀ a ∈ H, ∀ b ∈ H, ¬G.Adj a b := by
    intro a ha b hb he
    have := small a b he
    have := (memH a).mp ha
    have := (memH b).mp hb
    omega
  have dis : Disjoint H (G.neighborFinset x) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact ih x ((memH x).mpr hx) z hz ((G.mem_neighborFinset x z).mp hz')
  have ind : ∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬G.Adj u v :=
    fun u hu v hv => ht x u v ((G.mem_neighborFinset _ _).mp hu) ((G.mem_neighborFinset _ _).mp hv)
  have hd (z : V) (hz : z ∉ H ∪ G.neighborFinset x) : G.degree z ≤ 2*4+1 := by
    have hn : z ∉ H := fun h => hz (mem_union_left _ h)
    rw [memH] at hn
    omega
  obtain ⟨g,hg⟩ := bipCore G H (G.neighborFinset x) dis ih ind 4 hd
  change 19 ≤ H.card + G.degree x at hc
  rw [hV,G.card_neighborFinset_eq_degree] at hg
  exact ⟨g,by omega⟩

theorem large_H (hV : Fintype.card V = 25) (he : 117 ≤ G.edgeFinset.card)
    (hd : ∀ v, G.degree v ≤ 11)
    (small : ∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 19) :
    ∃ x, 10 ≤ G.degree x ∧ 19 ≤ (univ.filter (fun z => 10 ≤ G.degree z)).card + G.degree x := by
  let H := univ.filter (fun z => 10 ≤ G.degree z)
  have cnt (p : V → Prop) [DecidablePred p] :
      (∑ v : V, if p v then (1:ℕ) else 0) = (univ.filter p).card := by
    rw [←sum_filter, sum_const,nsmul_eq_mul,mul_one]
    rfl
  by_cases high : ∃ x, G.degree x = 11
  · obtain ⟨x,hx⟩ := high
    refine ⟨x,by omega,?_⟩
    have hh (v : V) : G.degree v + (if G.Adj x v then 1 else 0) ≤
        9 + 2*(if 10 ≤ G.degree v then (1:ℕ) else 0) := by
      have hv := hd v
      by_cases e : G.Adj x v <;> by_cases h : 10 ≤ G.degree v <;> simp only [e,h,if_true,if_false] <;>
        first | (have := small x v e; omega) | omega
    have hs := sum_le_sum (s:=(univ : Finset V)) (fun v _ => hh v)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,hV,nsmul_eq_mul,
      G.sum_degrees_eq_twice_card_edges] at hs
    change 2*G.edgeFinset.card + (∑ v, (fun i j : V => if G.Adj i j then (1 : ℕ) else 0) x v) ≤ _ at hs
    rw [row G x, cnt] at hs
    omega
  · push_neg at high
    have hh (v : V) : G.degree v ≤ 9 + (if 10 ≤ G.degree v then (1:ℕ) else 0) := by
      have hv := hd v
      have hn := high v
      split <;> omega
    have hs := sum_le_sum (s:=(univ : Finset V)) (fun v _ => hh v)
    simp only [sum_add_distrib,sum_const,card_univ,hV,nsmul_eq_mul,
      G.sum_degrees_eq_twice_card_edges, cnt] at hs
    have hc : 9 ≤ H.card := by change 9 ≤ (univ.filter _).card; omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
    have hx' : 10 ≤ G.degree x := (mem_filter.mp hx).2
    refine ⟨x,hx',?_⟩
    change 19 ≤ H.card + _
    omega

theorem dense117 (hV : Fintype.card V = 25) (he : 117 ≤ G.edgeFinset.card)
    (ht : ∀ x u v, G.Adj x u → G.Adj x v → G.Adj u v → False) (hd : ∀ v, G.degree v ≤ 11) :
    ∃ f : V → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then (1:ℕ) else 0) ≤ 50 := by
  by_cases sm : ∀ a b, G.Adj a b → G.degree a + G.degree b ≤ 19
  · obtain ⟨x,hx,hc⟩ := large_H G hV he hd sm
    exact high_core G hV x hx ht sm hc
  · push_neg at sm
    obtain ⟨x,y,hxy,hh⟩ := sm
    exact adjacent_core G hV ht hd x y hxy hh

end E23Sharp

open Finset BigOperators
open scoped Classical

namespace E23Indep
theorem sum_restrict {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) (g : V → ℕ) :
    (∑ u, if u ∈ T then g u else 0) = ∑ u : {u // u ∈ T}, g u := by
  calc
    _ = ∑ u ∈ (univ : Finset V).filter (fun u => u ∈ T), g u :=
      (Finset.sum_filter (fun u => u ∈ T) g).symm
    _ = ∑ u ∈ (univ : Finset V).subtype (fun u => u ∈ T), g u.1 :=
      (Finset.sum_subtype_eq_sum_filter (s := (univ : Finset V)) (p := fun u => u ∈ T) g).symm
    _ = _ := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp
theorem cut_of_independent15 (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25))
    (hS : 15 ≤ S.card) (hi : G.IsIndepSet (S : Set (Fin 25)))
    (ht : G.CliqueFree 3) :
    ∃ f : Fin 25 → Bool, (fun f : Fin 25 → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f ≤ 50 := by
  classical
  let T := Sᶜ
  let W := {x : Fin 25 // x ∈ T}
  let J : SimpleGraph W := G.induce (T : Set (Fin 25))
  have htJ : J.CliqueFree 3 := by
    exact (G.cliqueFree_induce_iff (T : Set (Fin 25)) 3).mpr
      (fun s _ h => ht s h)
  have htcard : Fintype.card W ≤ 10 := by
    change Fintype.card {x : Fin 25 // x ∈ T} ≤ 10
    rw [Fintype.card_coe]
    change Sᶜ.card ≤ 10
    rw [Finset.card_compl]
    simp only [Fintype.card_fin]
    omega
  have hJ := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) htJ
  dsimp only at hJ
  have hnum : (Fintype.card W ^ 2 - (Fintype.card W % 2) ^ 2) * (2-1) / (2*2) +
      (Fintype.card W % 2).choose 2 ≤ 25 := by
    generalize Fintype.card W = k at *
    interval_cases k <;> decide
  have hJsmall : J.edgeFinset.card ≤ 25 := hJ.trans hnum
  let f : Fin 25 → Bool := fun u => decide (u ∈ S)
  refine ⟨f, ?_⟩
  have hpair (u v : Fin 25) :
      (if G.Adj u v ∧ f u = f v then 1 else 0 : ℕ) =
        (if u ∈ T then if v ∈ T then if G.Adj u v then 1 else 0 else 0 else 0) := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · by_cases huv : G.Adj u v
      · exact (hi hu hv huv.ne huv).elim
      · simp [f, T, hu, hv, huv]
    · simp [f,T,hu,hv]
    · simp [f,T,hu,hv]
    · simp [f,T,hu,hv]
  have hsum : (fun f : Fin 25 → Bool => (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0)) f =
      ∑ u : W, ∑ v : W, if J.Adj u v then (1 : ℕ) else 0 := by
    have hrow (u : Fin 25) :
        (∑ v : Fin 25, if u ∈ T then if v ∈ T then if G.Adj u v then (1 : ℕ) else 0 else 0 else 0) =
          (if u ∈ T then ∑ v : W, if G.Adj u v then (1 : ℕ) else 0 else 0) := by
      by_cases hu : u ∈ T
      · simp only [hu,if_true]
        exact sum_restrict T (fun v => if G.Adj u v then 1 else 0)
      · simp [hu]
    dsimp only
    simp_rw [hpair,hrow]
    rw [sum_restrict]
    rfl
  rw [hsum]
  have hsJ : (∑ u : W, ∑ v : W, if J.Adj u v then (1 : ℕ) else 0) = 2 * J.edgeFinset.card := by
    simp_rw [E23Sparse.degree_as_sum J]
    exact J.sum_degrees_eq_twice_card_edges
  rw [hsJ]
  omega
end E23Indep

open Finset BigOperators
open scoped Classical

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    51 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ S : Finset (Fin 25), G.IsIndepSet (S : Set (Fin 25)) → S.card ≤ 14) →
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    100 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 116 →
    (∀ S : Finset (Fin 25), G.IsIndepSet (S : Set (Fin 25)) → S.card ≤ 14) →
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2.H2 := by
  classical
  intro hlow hhigh G htri hdeg hno
  by_cases helo : G.edgeFinset.card ≤ 50
  · exact E23Sparse.sparse_cut_edges G helo
  by_cases hehi : 117 ≤ G.edgeFinset.card
  · refine E23Sharp.dense117 G (by simp) hehi ?_ hdeg
    intro x u v hxu hxv huv
    exact (G.isIndepSet_neighborSet_of_triangleFree htri x hxu hxv) huv.ne huv
  by_cases hlg : ∃ S : Finset (Fin 25), 15 ≤ S.card ∧ G.IsIndepSet (S : Set (Fin 25))
  · obtain ⟨S, hS, hindep⟩ := hlg
    exact E23Indep.cut_of_independent15 G S hS hindep htri
  have hsmall (S : Finset (Fin 25)) (hs : G.IsIndepSet (S : Set (Fin 25))) : S.card ≤ 14 := by
    by_contra! hcontra
    exact hlg ⟨S, hcontra, hs⟩
  by_cases hsplit : G.edgeFinset.card ≤ 99
  · exact hlow G htri hdeg hno (by omega) hsplit hsmall
  · exact hhigh G htri hdeg hno (by omega) (by omega) hsmall

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2
