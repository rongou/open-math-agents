import FormalConjectures.ErdosProblems.«1162»
import Mathlib

/-
# A permutation tuple asymptotic for the number of subgroups of S_n

Let N = n!, r = floor(log₂ N) + 1 + n, t = floor(max(floor(n/4)^2 - n, 0) / r).
For each r-tuple x of permutations form the undirected graph on permutations with
edges from g to g * x_i. Write s for the size of the component of the identity.
Sum s^(-r) over tuples satisfying 2^t ≤ s and s * 2^t ≤ N.

* The absolute error is at most 4 * 2^(-n) times the subgroup count for n ≥ 64.
* The cutoff exponent t tends to infinity. Once t > 0, at most a fraction
  2^(-n) of the tuples contribute. The ambient sum still has N^r terms.
* At most a proportion 3 * 2^(-n) of subgroups have order or index below 2^t
  for n ≥ 64. We also obtain a relative approximation uniform over all
  nonnegative weights on subgroup orders, including indicators of single orders.

The proof groups tuples by the subgroup generated. In a finite group the expected
index minus one contracts by a factor of at least two at each random draw.
For the small-order and small-index tails we compare tuple counts to the family
of graphs of binary linear maps realised by disjoint transpositions.

The construction in graphSub and lower is adapted from @LordMike's proof in
proofs/Erdos1162.erdos_1162.variants.pyber.lean in lefttosolve2/open-math-agents
(blob eaffdea2839b373cef64467bb14f0ca4920b38ec).
-/

/-
Tools for counting finite subgroups through random generation.
-/

noncomputable section
namespace E1162
open Finset
variable {G : Type} [Group G] [Fintype G]

def gen {r : ℕ} (x : Fin r → G) : Subgroup G := Subgroup.closure (Set.range x)

def fails (G : Type) [Group G] [Fintype G] (r : ℕ) : Finset (Fin r → G) := by
  classical
  exact univ.filter (fun x => gen x ≠ ⊤)

def gens (H : Subgroup G) (r : ℕ) : Finset (Fin r → G) := by
  classical
  exact univ.filter (fun x => gen x = H)

def mass (H : Subgroup G) (r : ℕ) : ℝ :=
  ((gens H r).card : ℝ) / (Nat.card H : ℝ)^r

end E1162
end

/- Counting the vertices reachable from the identity by translations. -/

noncomputable section
namespace E1162

/-- Edges join a permutation to any of its right translates by an entry of the tuple.
The graph is undirected, and loops can be discarded. -/
def translations {G : Type} [Group G] {r : ℕ} (x : Fin r → G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun u v ↦ ∃ i, u * x i = v)

/-- Size of the connected component containing the identity. -/
def size {G : Type} [Group G] {r : ℕ} (x : Fin r → G) : ℕ :=
  Nat.card {g : G // (translations x).Reachable 1 g}

private theorem reach_step {G : Type} [Group G] {r : ℕ} (x : Fin r → G) (u : G) (i : Fin r) :
    (translations x).Reachable u (u * x i) := by
  by_cases he : u = u * x i
  · exact he ▸ SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨he, Or.inl ⟨i, rfl⟩⟩)

/-- The vertices reachable from the identity are precisely the products of entries
and their inverses. -/
theorem size_eq {G : Type} [Group G] [Fintype G] {r : ℕ} (x : Fin r → G) :
    size x = Nat.card (gen x) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact (gen x).one_mem
    | @tail a b _ hab ha =>
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
      · rw [← hi]
        exact (gen x).mul_mem ha (Subgroup.subset_closure ⟨i, rfl⟩)
      · rw [← hi] at ha
        simpa using (gen x).mul_mem ha ((gen x).inv_mem (Subgroup.subset_closure ⟨i, rfl⟩))
  · intro h
    refine Subgroup.closure_induction_right (p := fun g _ ↦ (translations x).Reachable 1 g)
      SimpleGraph.Reachable.rfl ?_ ?_ h
    · rintro a _ b ⟨i, rfl⟩ ha
      exact ha.trans (reach_step x a i)
    · rintro a _ b ⟨i, rfl⟩ ha
      apply ha.trans
      simpa using (reach_step x (a * (x i)⁻¹) i).symm

end E1162
end

/-
## Random generation by a potential function

At a subgroup of index m, the expected value of the index minus one
drops by at least a factor two after adjoining a uniform group element.
Summing the potential over all tuples gives the failure bound.
-/

noncomputable section
namespace E1162
open Finset
variable {G : Type} [Group G] [Fintype G]

private lemma gen_index_step {r : ℕ} (x : Fin r → G) :
    (∑ g : G, (((gen (Fin.cons g x : Fin (r+1) → G)).index : ℝ) - 1)) ≤
      ((Nat.card G : ℝ) / 2) * (((gen x).index : ℝ) - 1) := by
  classical
  let H := gen x
  let K (g : G) := gen (Fin.cons g x : Fin (r+1) → G)
  have plus (g : G) : H ≤ K g := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure ⟨i.succ, Fin.cons_succ _ _ _⟩
  have inside (g : G) : g ∈ K g :=
    Subgroup.subset_closure ⟨0, Fin.cons_zero _ _⟩
  have step (g : G) : 2 * (((K g).index : ℝ) - 1) ≤
      (H.index : ℝ) - 2 + (if g ∈ H then (H.index : ℝ) else 0) := by
    by_cases h : g ∈ H
    · rw [if_pos h]
      have hle : ((K g).index : ℝ) ≤ H.index := by
        exact_mod_cast Subgroup.index_antitone (plus g)
      linarith
    · rw [if_neg h]
      have hne : H.relIndex (K g) ≠ 1 :=
        fun e => h ((Subgroup.relIndex_eq_one.mp e) (inside g))
      have h0 : H.relIndex (K g) ≠ 0 := by
        intro he
        have hprod := Subgroup.relIndex_mul_index (plus g)
        rw [he, zero_mul] at hprod
        exact H.index_ne_zero_of_finite hprod.symm
      have hle : 2 * (K g).index ≤ H.index := by
        calc
          _ ≤ H.relIndex (K g) * (K g).index := Nat.mul_le_mul_right _ (by omega)
          _ = _ := Subgroup.relIndex_mul_index (plus g)
      have hle' : 2 * ((K g).index : ℝ) ≤ H.index := by exact_mod_cast hle
      linarith
  have hcard : (univ.filter fun g => g ∈ H).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun g => g ∈ H)).symm
  have he : (∑ g : G, if g ∈ H then (H.index : ℝ) else 0) = Nat.card G := by
    rw [← sum_filter, sum_const, hcard, nsmul_eq_mul]
    exact_mod_cast H.card_mul_index
  have hsum := sum_le_sum (s := univ) (fun g _ => step g)
  rw [← mul_sum, sum_add_distrib, he, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul] at hsum
  change (∑ g : G, (((K g).index : ℝ) - 1)) ≤ ((Nat.card G : ℝ) / 2) * (H.index - 1 : ℝ)
  linarith

private lemma sum_index_bound (G : Type) [Group G] [Fintype G] (r : ℕ) :
    (∑ x : Fin r → G, (((gen x).index : ℝ) - 1)) ≤
      ((Nat.card G : ℝ) / 2)^r * ((Nat.card G : ℝ) - 1) := by
  induction r with
  | zero =>
    have hb (x : Fin 0 → G) : gen x = ⊥ := by simp [gen]
    simp [hb, Subgroup.index_bot]
  | succ r ih =>
    let e : G × (Fin r → G) ≃ (Fin (r+1) → G) := Fin.consEquiv (fun _ => G)
    rw [← e.sum_comp (fun x => ((gen x).index : ℝ) - 1), Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ x : Fin r → G, ((Nat.card G : ℝ) / 2) * (((gen x).index : ℝ) - 1) :=
        sum_le_sum fun x _ => gen_index_step x
      _ ≤ _ := by
        rw [← mul_sum, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem fail_bound (G : Type) [Group G] [Fintype G] (r : ℕ) :
    ((fails G r).card : ℝ) / (Nat.card G : ℝ)^r ≤ ((Nat.card G : ℝ) - 1) / (2:ℝ)^r := by
  classical
  have hcount : ((fails G r).card : ℝ) ≤ ∑ x : Fin r → G, (((gen x).index : ℝ) - 1) := by
    rw [fails, card_filter, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    have hne := (gen x).index_ne_zero_of_finite
    by_cases h : gen x = ⊤
    · simp [h]
    · have h1 : (gen x).index ≠ 1 := mt Subgroup.index_eq_one.mp h
      have ht : (2:ℝ) ≤ (gen x).index := by exact_mod_cast (show 2 ≤ (gen x).index by omega)
      rw [if_pos h, Nat.cast_one]
      linarith
  have hG : (0:ℝ) < Nat.card G := by exact_mod_cast (Nat.card_pos (α := G))
  rw [div_le_iff₀ (by positivity : 0 < (Nat.card G : ℝ)^r)]
  refine (hcount.trans (sum_index_bound G r)).trans_eq ?_
  rw [div_pow]
  ring

end E1162
end

/-
## Exact mass by restricting the tuple to its generated subgroup

The tuples in the ambient group generating H correspond bijectively to
the tuples in H generating the whole subgroup. The latter are precisely
the complement of the unsuccessful tuples in H.
-/

namespace E1162
open Finset

theorem mass_eq {G : Type} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] (r : ℕ) :
    mass H r = 1 - ((fails H r).card : ℝ) / (Nat.card H : ℝ)^r := by
  classical
  let good := univ.filter (fun x : Fin r → H => gen x = ⊤)
  have hmap (x : Fin r → H) : gen (H.subtype ∘ x) = H ↔ gen x = ⊤ := by
    have htop : Subgroup.map H.subtype ⊤ = H := by
      rw [← MonoidHom.range_eq_map, H.range_subtype]
    unfold gen
    rw [Set.range_comp, ← MonoidHom.map_closure]
    exact ⟨fun h => Subgroup.map_injective H.subtype_injective (h.trans htop.symm),
      fun h => by rw [h, htop]⟩
  have heq : good.card = (gens H r).card := by
    refine Finset.card_bij (fun x _ => H.subtype ∘ x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (hmap x).mpr (mem_filter.mp hx).2⟩
    · intro x _ y _ h
      funext i
      exact H.subtype_injective (congrFun h i)
    · intro y hy
      have hygen : gen y = H := (mem_filter.mp hy).2
      have hyH (i : Fin r) : y i ∈ H := by
        rw [← hygen]
        exact Subgroup.subset_closure ⟨i, rfl⟩
      let x : Fin r → H := fun i => ⟨y i, hyH i⟩
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, (hmap x).mp hygen⟩, rfl⟩
  have hcount : (gens H r).card + (fails H r).card = Nat.card H ^ r := by
    have hfail : fails H r = univ.filter (fun x : Fin r → H => ¬ gen x = ⊤) := by
      ext x
      simp [fails]
    rw [← heq, hfail, Nat.card_eq_fintype_card]
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := univ) (fun x : Fin r → H => gen x = ⊤)
  have hreal : ((gens H r).card : ℝ) + ((fails H r).card : ℝ) = (Nat.card H : ℝ)^r := by
    exact_mod_cast hcount
  have hpos : 0 < (Nat.card H : ℝ)^r := by
    have : 0 < Nat.card H := Nat.card_pos
    positivity
  rw [mass, eq_sub_iff_add_eq, ← add_div, hreal, div_self hpos.ne']

end E1162

/-
A uniform order estimate via the sizes of components of translation graphs.
-/

noncomputable section
namespace E1162
open Finset Filter Asymptotics Topology
open scoped Classical

/-- A finite sum involving only graph component sizes. -/
def estimate (G : Type) [Group G] [Fintype G] (r : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ x : Fin r → G, w (size x) / (size x : ℝ)^r

/-- The order statistic to be estimated. -/
def statistic (G : Type) [Group G] [Fintype G] (w : ℕ → ℝ) : ℝ :=
  ∑ H : Subgroup G, w (Nat.card H)

theorem by_generated_group (G : Type) [Group G] [Fintype G] (r : ℕ) (w : ℕ → ℝ) :
    estimate G r w = ∑ H : Subgroup G, w (Nat.card H) * mass H r := by
  unfold estimate
  rw [← sum_fiberwise univ (gen (G := G) (r := r))]
  refine sum_congr rfl fun H _ => ?_
  calc
    _ = ∑ _x ∈ gens H r, w (Nat.card H) / (Nat.card H : ℝ)^r := by
      apply sum_congr
      · ext x
        simp [gens]
      · intro x hx
        have h : gen x = H := (mem_filter.mp hx).2
        rw [size_eq, h]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mass]
      ring

/-- Uniform in the nonnegative weight, even for indicators of single orders. -/
theorem weighted_error (G : Type) [Group G] [Fintype G] (r : ℕ) (w : ℕ → ℝ)
    (hw : ∀ t, 0 ≤ w t) :
    0 ≤ statistic G w - estimate G r w ∧
    statistic G w - estimate G r w ≤ ((Nat.card G : ℝ) - 1) / 2^r * statistic G w := by
  rw [by_generated_group, statistic, ← sum_sub_distrib, Finset.mul_sum]
  constructor
  · apply sum_nonneg
    intro H _
    rw [mass_eq]
    have hu : 0 ≤ ((fails H r).card : ℝ) / (Nat.card H : ℝ)^r := by positivity
    nlinarith only [mul_nonneg (hw (Nat.card H)) hu]
  · apply sum_le_sum
    intro H _
    rw [mass_eq]
    have hc : (Nat.card H : ℝ) ≤ Nat.card G := by exact_mod_cast H.card_le_card_group
    have hp := (fail_bound H r).trans
      (div_le_div_of_nonneg_right (sub_le_sub hc (le_refl 1)) (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_right hp (hw (Nat.card H))]

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

def lengthFor (n : ℕ) : ℕ := (Nat.log 2 n.factorial).succ + n

theorem order_estimate (n : ℕ) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    |estimate (Sym n) (lengthFor n) w - statistic (Sym n) w| ≤
      (1/2 : ℝ)^n * statistic (Sym n) w := by
  obtain ⟨hl,hu⟩ := weighted_error (Sym n) (lengthFor n) w hw
  rw [abs_sub_comm, abs_of_nonneg hl]
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => hw _))
  have hk : (n.factorial : ℝ) < 2 ^ (Nat.log 2 n.factorial).succ := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n.factorial
  rw [lengthFor, pow_add, div_le_iff₀ (by positivity), one_div, inv_pow, mul_comm, mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]
  change ((Nat.card (Equiv.Perm (Fin n)) : ℝ) - 1) ≤ _
  rw [Nat.card_perm, Nat.card_fin]
  linarith

end E1162
end

/- Graph subgroups on disjoint transpositions, adapted from the Pyber variant. -/
namespace E1162
/-- the graph subgroup attached to a 0/1 matrix -/
def graphSub (a : ℕ) (S : Fin a → Finset (Fin a)) : Subgroup (Fin a ⊕ Fin a → ℤˣ) where
  carrier := {w | ∀ j, w (Sum.inr j) = ∏ i ∈ S j, w (Sum.inl i)}
  mul_mem' hu hv j := by simp [hu j, hv j, Finset.prod_mul_distrib]
  one_mem' := by simp
  inv_mem' hu j := by simp [hu j]

theorem lower (n : ℕ) : 2 ^ ((n / 4) * (n / 4)) ≤ Erdos1162.f n := by
  classical
  set a := n / 4
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Σ _ : Fin a ⊕ Fin a, ℤˣ) ≤ Fintype.card (Fin n) by simp; omega)
  have hψ : Function.Injective ((Equiv.Perm.viaEmbeddingHom e).comp
      ((Equiv.Perm.sigmaCongrRightHom _).comp (MonoidHom.compLeft (MulAction.toPermHom ℤˣ ℤˣ) _))) :=
    (Equiv.Perm.viaEmbeddingHom_injective e).comp (Equiv.Perm.sigmaCongrRightHom_injective.comp
      fun u v h => funext fun i => by simpa using Equiv.congr_fun (congrFun h i) 1)
  have hinj : Function.Injective fun S : Fin a → Finset (Fin a) => (graphSub a S).map _ :=
    (Subgroup.map_injective hψ).comp fun S S' h => by
      ext j i
      have hw : (Sum.elim (fun i' => if i' = i then -1 else 1) fun j' => if i ∈ S j' then -1 else 1)
          ∈ graphSub a S := by
        intro j'
        simp [Finset.prod_ite_eq']
      rw [h] at hw
      have := hw j
      by_cases h1 : i ∈ S j <;> by_cases h2 : i ∈ S' j <;> simp_all [Finset.prod_ite_eq', (by decide : (-1 : ℤˣ) ≠ 1)]
  unfold Erdos1162.f
  refine le_trans (le_of_eq ?_) (Nat.card_le_card_of_injective _ hinj)
  simp [← pow_mul]

end E1162

/-
## A bound for subgroups of small order

When the order of H is at most 2^t, the chance that t random elements
generate H is at least 2^(-t).  Summing over the small subgroups bounds
their number in terms of the total number of tuples.
-/

namespace E1162
open Finset
open scoped Classical

private theorem small_order_bound (G : Type) [Group G] [Fintype G] (t : ℕ) :
    statistic G (fun s => if s < 2^t then 1 else 0) ≤ (2 * (Nat.card G : ℝ))^t := by
  let w : ℕ → ℝ := fun s => if s < 2^t then 1 else 0
  calc
    _ ≤ 2^t * estimate G t w := by
      change statistic G w ≤ _
      rw [statistic, by_generated_group, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro H _
      by_cases hs : Nat.card H < 2^t
      · have hc : (Nat.card H : ℝ) ≤ (2:ℝ)^t := by exact_mod_cast hs.le
        have hp := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^t)).mp (fail_bound H t)
        rw [show w (Nat.card H) = 1 from if_pos hs, one_mul, mass_eq]
        nlinarith only [hc, hp]
      · simp only [w, if_neg hs, zero_mul, mul_zero, le_refl]
    _ ≤ 2^t * ∑ _x : Fin t → G, (1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro x _
      have hsize : 1 ≤ (size x : ℝ) := by
        rw [size_eq]
        exact_mod_cast (Nat.card_pos : 0 < Nat.card (gen x))
      have hden : 1 ≤ (size x : ℝ)^t := one_le_pow₀ hsize
      rw [div_le_iff₀ (zero_lt_one.trans_le hden), one_mul]
      exact le_trans (by unfold w; split <;> norm_num) hden
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, mul_one, mul_pow]

theorem small_order (n t : ℕ) (hn : 1 ≤ n) :
    statistic (Sym n) (fun s => if s < 2^t then 1 else 0) ≤ (2 : ℝ)^(t * lengthFor n) := by
  apply (small_order_bound (Sym n) t).trans
  rw [Nat.mul_comm t, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have hk : (n.factorial : ℝ) < 2 ^ (Nat.log 2 n.factorial).succ := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n.factorial
  have hn2 : (2:ℝ) ≤ 2^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  change 2 * (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤ _
  rw [Nat.card_perm, Nat.card_fin, lengthFor, pow_add, mul_comm 2]
  exact mul_le_mul hk.le hn2 (by norm_num) (by positivity)

end E1162

/- A bound on the number of subgroups of large order. -/

namespace E1162
open Finset

/-- Count subgroups of index less than `2^t` by bounding the contribution of
each tuple to the order statistic. -/
theorem small_index (n t : ℕ) (hn : 1 ≤ n) :
    statistic (Sym n) (fun s => if n.factorial < s * 2^t then 1 else 0) ≤
      2 * (2 : ℝ)^(t * lengthFor n) := by
  let w : ℕ → ℝ := fun s => if n.factorial < s * 2^t then 1 else 0
  have hw : ∀ s, 0 ≤ w s := by intro s; unfold w; split <;> norm_num
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have he : estimate (Sym n) (lengthFor n) w ≤ (2 : ℝ)^(t * lengthFor n) := by
    calc
      _ ≤ ∑ _x : Fin (lengthFor n) → Sym n, ((2 : ℝ)^t / n.factorial)^(lengthFor n) := by
        apply sum_le_sum
        intro x _
        unfold w
        split
        · rename_i h
          have hp : 0 < (size x : ℝ) := by
            rw [size_eq]
            exact_mod_cast (Nat.card_pos : 0 < Nat.card (gen x))
          rw [← one_pow (M := ℝ) (lengthFor n), ← div_pow]
          apply pow_le_pow_left₀ (by positivity)
          rw [div_le_div_iff₀ hp hf, one_mul, mul_comm]
          exact_mod_cast h.le
        · rw [zero_div]
          positivity
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun,
          Nat.card_fin, Nat.card_perm, Nat.card_fin, Nat.cast_pow, ← mul_pow,
          mul_div_cancel₀ _ hf.ne', ← pow_mul]
  have hw' : 0 ≤ statistic (Sym n) w := sum_nonneg fun _ _ => hw _
  have hb : (1 / 2 : ℝ)^n ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hn
  have hl := (neg_le_abs _).trans ((order_estimate n w hw).trans (mul_le_mul_of_nonneg_right hb hw'))
  change statistic (Sym n) w ≤ _
  linarith

end E1162

/-
The degree cutoff grows unboundedly. An elementary estimate avoids taking
real logarithms and gives a sufficient threshold for each desired degree.
-/

namespace E1162
open Filter

private lemma square_le_exp (m : ℕ) (h : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

/-- All degrees up through k are included once n ≥ 2(64(k+1))². -/
theorem cutoff_ge (n k : ℕ) (hn : 2 * (64 * (k+1)) * (64 * (k+1)) ≤ n) :
    k ≤ ((n / 4) * (n / 4) - n) / lengthFor n := by
  let d := 64 * (k+1)
  let m := n / d
  have hd : 64 ≤ d := by unfold d; omega
  have hm : 2*d ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hn
  have hmn : m*d ≤ n := Nat.div_mul_le_self n d
  have hn8 : 8 ≤ n := by nlinarith only [hm, hd, hmn]
  have hpow : n ≤ 2^m := by
    calc
      n ≤ d*(m+1) := (Nat.lt_mul_div_succ n (by omega : 0 < d)).le
      _ ≤ m^2 := by nlinarith [Nat.mul_le_mul_right m hm]
      _ ≤ 2^m := square_le_exp m (by omega)
  have hlog : Nat.log 2 n.factorial ≤ m*n := by
    have hu := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hpow n)
    rw [← pow_mul] at hu
    exact (Nat.log_mono_right hu).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  have hlength : lengthFor n ≤ (m+2) * n := by
    rw [lengthFor, add_mul]
    omega
  have hscaled : 32 * (k*(m+2)+1) ≤ n := by
    apply le_trans _ hmn
    change 32 * (k*(m+2)+1) ≤ m*(64*(k+1))
    nlinarith only [Nat.mul_le_mul_left k (show 2 ≤ m by omega), show 2 ≤ m by omega]
  apply (Nat.le_div_iff_mul_le (by unfold lengthFor; omega : 0 < lengthFor n)).mpr
  apply Nat.le_sub_of_add_le
  calc
    _ ≤ k * ((m+2) * n) + n := Nat.add_le_add_right (Nat.mul_le_mul_left k hlength) _
    _ = (k*(m+2)+1) * n := by ring
    _ ≤ (k*(m+2)+1) * (8 * (n/4)) := Nat.mul_le_mul_left _ (by omega)
    _ = (8*(k*(m+2)+1)) * (n/4) := by ring
    _ ≤ (n/4)*(n/4) := Nat.mul_le_mul_right _ (by omega)

theorem cutoff_grows :
    Tendsto (fun n : ℕ => ((n / 4) * (n / 4) - n) / lengthFor n) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  exact (eventually_ge_atTop (2 * (64 * (k+1)) * (64 * (k+1)))).mono
    fun n hn => cutoff_ge n k hn

end E1162

/- Concentration of the order and index, and a sparse main term. -/
noncomputable section
namespace E1162
open Finset Filter Asymptotics Topology
open scoped Classical

def threshold (n : ℕ) : ℕ := ((n / 4) * (n / 4) - n) / lengthFor n

def band (n s : ℕ) : ℝ :=
  if 2 ^ threshold n ≤ s ∧ s * 2 ^ threshold n ≤ n.factorial then 1 else 0

def sparseFormula (n : ℕ) : ℝ := estimate (Sym n) (lengthFor n) (band n)

private lemma band_nn (n s : ℕ) : 0 ≤ band n s := by unfold band; split <;> norm_num

private lemma all_count (n : ℕ) :
    statistic (Sym n) (fun _ => 1) = (Erdos1162.f n : ℝ) := by
  simp [statistic, Erdos1162.f, Sym, Nat.card_eq_fintype_card]

private lemma tail_scale (n : ℕ) (hn : 64 ≤ n) :
    (2:ℝ)^(threshold n * lengthFor n) ≤ (1/2 : ℝ)^n * (Erdos1162.f n : ℝ) := by
  have hn4 : n ≤ (n / 4) * (n / 4) := by
    have hh : n ≤ (n/4)*8 := by omega
    exact hh.trans (Nat.mul_le_mul_left _ (by omega))
  have p := Nat.div_mul_le_self ((n / 4) * (n / 4) - n) (lengthFor n)
  have he : n + threshold n * lengthFor n ≤ (n / 4) * (n / 4) := by
    unfold threshold
    omega
  rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
    mul_comm ((2:ℝ)^_) ((2:ℝ)^n), ← pow_add]
  exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) he).trans (lower n)

/-- At most a proportion 3·2^(-n) of subgroups have order or index below 2^threshold. -/
theorem order_concentration (n : ℕ) (hn : 64 ≤ n) :
    0 ≤ (Erdos1162.f n : ℝ) - statistic (Sym n) (band n) ∧
    (Erdos1162.f n : ℝ) - statistic (Sym n) (band n) ≤
      3 * (1/2 : ℝ)^n * (Erdos1162.f n : ℝ) := by
  have ho := small_order n (threshold n) (by omega)
  have hi := small_index n (threshold n) (by omega)
  have hb : (Erdos1162.f n : ℝ) - statistic (Sym n) (band n) ≤
      statistic (Sym n) (fun s => if s < 2 ^ threshold n then 1 else 0) +
      statistic (Sym n) (fun s => if n.factorial < s * 2 ^ threshold n then 1 else 0) := by
    simp only [← all_count, statistic, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro H _
    unfold band
    split_ifs <;> norm_num
    omega
  refine ⟨?_, ?_⟩
  · rw [← all_count, statistic, statistic, ← sum_sub_distrib]
    apply sum_nonneg
    intro H _
    unfold band
    split <;> norm_num
  · linarith only [hb, ho, hi, tail_scale n hn]

/-- Most tuples are never used. The support occupies at most a fraction 2^(-n)
of the tuple space as soon as the threshold exponent is positive. -/
theorem sparse (n : ℕ) (ht : 0 < threshold n) :
    (((univ.filter fun x : Fin (lengthFor n) → Sym n => band n (size x) ≠ 0).card : ℝ) /
      (n.factorial : ℝ)^lengthFor n) ≤ (1/2 : ℝ)^n := by
  have hsub : (univ.filter fun x : Fin (lengthFor n) → Sym n => band n (size x) ≠ 0)
      ⊆ fails (Sym n) (lengthFor n) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro h
    have hm := (mem_filter.mp hx).2
    rw [size_eq, h, Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hm
    have hh : n.factorial < n.factorial * 2 ^ threshold n :=
      lt_mul_of_one_lt_right n.factorial_pos (one_lt_pow₀ (by decide) ht.ne')
    exact hm (if_neg (fun H => hh.not_ge H.2))
  have hu := fail_bound (Sym n) (lengthFor n)
  have he : Nat.card (Sym n) = n.factorial := by rw [Sym, Nat.card_perm, Nat.card_fin]
  rw [he] at hu
  refine (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub)
    (by positivity)).trans (hu.trans ?_)
  have hk : (n.factorial : ℝ) < 2 ^ (Nat.log 2 n.factorial).succ := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n.factorial
  rw [lengthFor, pow_add, div_le_iff₀ (by positivity), one_div, inv_pow, mul_comm, mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]
  linarith

theorem sparse_error (n : ℕ) (hn : 64 ≤ n) :
    |sparseFormula n - (Erdos1162.f n : ℝ)| ≤ 4 * (1/2:ℝ)^n * (Erdos1162.f n : ℝ) := by
  have h := order_estimate n (band n) (band_nn n)
  obtain ⟨h0,h1⟩ := order_concentration n hn
  have h2 := mul_nonneg (by positivity : 0 ≤ (1/2:ℝ)^n) h0
  unfold sparseFormula
  refine (abs_sub_le _ (statistic (Sym n) (band n)) _).trans ?_
  rw [abs_sub_comm (statistic (Sym n) (band n)), abs_of_nonneg h0]
  linarith only [h,h2,h1]

theorem sparse_asymptotic : (fun n ↦ (Erdos1162.f n : ℝ)) ~[atTop] sparseFormula := by
  apply Asymptotics.IsEquivalent.symm
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ ↦ (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h4 : Tendsto (fun n : ℕ ↦ 4 * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa using ht.const_mul (4:ℝ)
  filter_upwards [h4.eventually (gt_mem_nhds hε), eventually_ge_atTop 64] with n he hn
  simp only [Pi.sub_apply, Real.norm_eq_abs, Nat.abs_cast]
  exact (sparse_error n hn).trans (mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg _))

end E1162
end

noncomputable def OMA.answer : ℕ → ℝ := E1162.sparseFormula

theorem OMA.solution : Erdos1162.erdos_1162.answer = OMA.answer → type_of% @Erdos1162.erdos_1162 := by
  intro h
  rw [h]
  exact E1162.sparse_asymptotic
