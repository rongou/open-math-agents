import OMAReductions.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2
import Mathlib

namespace OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
def PlatformStatement : Prop := 
    ∀ d : ℕ, 4 ≤ d → d ≠ 5 →
      m (hypercube d) 4 = (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

end OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

section


namespace Hypercube.Rank
open Polynomial Finset
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
noncomputable section
variable {d : ℕ}
abbrev Vertex (d : ℕ) := Fin d → Bool
abbrev Params (d : ℕ) := (s : Finset (Fin d)) → (Fin (4 - s.card) → ℚ)
private def Rank_factor (s : Finset (Fin d)) : ℚ[X] := ∏ i ∈ s, (X - C (i.val : ℚ))
private def Rank_coeffP (c : Params d) (s : Finset (Fin d)) : ℚ[X] :=
  ((degreeLTEquiv ℚ (4 - s.card)).symm (c s)).val
private def Rank_term (c : Params d) (s : Finset (Fin d)) : ℚ[X] := Rank_factor s * Rank_coeffP c s
private def Rank_fieldP (c : Params d) (s : Finset (Fin d)) : ℚ[X] := ∑ t ∈ s.powerset, Rank_term c t
private def Rank_support (x : Vertex d) := univ.filter (fun i => x i = true)
private theorem Rank_term_low (c : Params d) (s : Finset (Fin d)) : Rank_term c s ∈ degreeLT ℚ 4 := by
  have h := mem_degreeLT.mp ((degreeLTEquiv ℚ (4-s.card)).symm (c s)).prop
  change (Rank_coeffP c s).degree < _ at h
  by_cases hz : Rank_coeffP c s = 0
  · simp [Rank_term,hz]
  rw [← natDegree_lt_iff_degree_lt hz] at h
  have ha : (Rank_factor s).natDegree ≤ s.card := by
    simpa only [Rank_factor, natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using (natDegree_prod_le s (fun (i : Fin d) => (X : ℚ[X]) - C (i.val : ℚ)))
  have hb : (Rank_factor s * Rank_coeffP c s).natDegree ≤ (Rank_factor s).natDegree + (Rank_coeffP c s).natDegree := natDegree_mul_le
  by_cases ht : Rank_term c s = 0
  · simp [ht]
  rw [mem_degreeLT]
  rw [← natDegree_lt_iff_degree_lt ht]
  unfold Rank_term
  omega
private theorem Rank_field_low (c : Params d) (s : Finset (Fin d)) : Rank_fieldP c s ∈ degreeLT ℚ 4 :=
  (degreeLT ℚ 4).sum_mem fun t _ => Rank_term_low c t

private theorem Rank_recover (c : Params d) (h : ∀ s, Rank_fieldP c s = 0) : c = 0 := by
  classical
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he : Rank_term c s = 0 := by
      have hh := h s
      unfold Rank_fieldP at hh
      rw [Finset.sum_eq_single s] at hh
      · exact hh
      · intro t hts ht
        have hi := ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hts,ht⟩)
        simp [Rank_term,Rank_coeffP,hi]
      · simp
    have hf : Rank_factor s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
    have hz := (mul_eq_zero.mp he).resolve_left hf
    have hh : (degreeLTEquiv ℚ (4 - s.card)).symm (c s) = 0 := Subtype.ext hz
    exact (degreeLTEquiv ℚ (4 - s.card)).symm.injective (by simpa using hh)
private theorem Rank_eval_insert (c : Params d) (s : Finset (Fin d)) (i : Fin d) (hi : i ∉ s) :
    (Rank_fieldP c (insert i s)).eval (i.val : ℚ) = (Rank_fieldP c s).eval (i.val : ℚ) := by
  rw [Rank_fieldP, sum_powerset_insert hi, eval_add, eval_finsetSum]
  suffices hh : ∀ t ∈ s.powerset, (Rank_term c (insert i t)).eval (i.val : ℚ) = 0 by
    simp [Finset.sum_eq_zero hh, Rank_fieldP, eval_finsetSum]
  intro t ht
  have hnot : i ∉ t := fun hit => hi (mem_powerset.mp ht hit)
  simp [Rank_term, Rank_factor, Finset.prod_insert hnot]

private theorem Rank_eval_erase (c : Params d) (s : Finset (Fin d)) (i : Fin d) :
    (Rank_fieldP c s).eval (i.val : ℚ) = (Rank_fieldP c (s.erase i)).eval (i.val : ℚ) := by
  by_cases hi : i ∈ s
  · simpa [hi] using Rank_eval_insert c (s.erase i) i (Finset.notMem_erase i s)
  · simp [hi]

private theorem Rank_direction {x y : Vertex d} (h : (hypercube d).Adj x y) : DiffOne x y := by
  obtain ⟨_, hxy | hyx⟩ := h
  · exact hxy
  · obtain ⟨i,hi,hj⟩ := hyx
    exact ⟨i,Ne.symm hi,fun j hj' => (hj j hj').symm⟩

private theorem Rank_propagate (c : Params d) {x : Vertex d} {A : Set (Vertex d)}
    (ha : ∀ y ∈ A, Rank_fieldP c (Rank_support y) = 0)
    (hx : 4 ≤ ((hypercube d).neighborSet x ∩ A).ncard) : Rank_fieldP c (Rank_support x) = 0 := by
  classical
  let N := (hypercube d).neighborSet x ∩ A
  have spec (y : N) := Rank_direction y.property.1
  let dir (y : N) : Fin d := (spec y).choose
  have hd (y : N) : x (dir y) ≠ y.val (dir y) ∧ ∀ j, j ≠ dir y → x j = y.val j :=
    (spec y).choose_spec
  have inj : Function.Injective dir := by
    intro a b hab
    apply Subtype.ext
    funext j
    by_cases hj : j = dir a
    · have h1 := (hd a).1
      have h2 := (hd b).1
      rw [←hab] at h2
      subst j
      have hb (u v w : Bool) (hv : u ≠ v) (hw : u ≠ w) : v = w := by
        cases u <;> cases v <;> cases w <;> simp_all
      exact hb _ _ _ h1 h2
    · exact ((hd a).2 j hj).symm.trans ((hd b).2 j (hab ▸ hj))
  by_contra hn
  apply hn
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun y : N => ((dir y).val : ℚ))
  · intro a b h
    apply inj
    apply Fin.ext
    change ((dir a).val : ℚ) = ((dir b).val : ℚ) at h
    exact_mod_cast h
  · intro y
    have he : (Rank_support x).erase (dir y) = (Rank_support y.val).erase (dir y) := by
      ext j
      by_cases hj : j = dir y
      · simp [hj]
      · simp [Rank_support,hj,(hd y).2 j hj]
    rw [Rank_eval_erase c (Rank_support x) (dir y), he, ← Rank_eval_erase, ha y.val y.property.2, eval_zero]
  · have hl := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (Rank_field_low c (Rank_support x)))
    apply hl.trans_le
    simpa only [N,Set.fintypeCard_eq_ncard] using hx
private def Rank_sample (A : Set (Vertex d)) : Params d →ₗ[ℚ] (A → Fin 4 → ℚ) where
  toFun c x := degreeLTEquiv ℚ 4 ⟨_,Rank_field_low c (Rank_support x.val)⟩
  map_add' c b := by
    funext x
    change degreeLTEquiv ℚ 4 _ = degreeLTEquiv ℚ 4 _ + degreeLTEquiv ℚ 4 _
    rw [← map_add]; congr 1; apply Subtype.ext
    simp [Rank_fieldP,Rank_term,Rank_coeffP,Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' k c := by
    funext x
    change degreeLTEquiv ℚ 4 _ = k • degreeLTEquiv ℚ 4 _
    rw [← map_smul]; congr 1; apply Subtype.ext
    simp [Rank_fieldP,Rank_term,Rank_coeffP,Pi.smul_apply, Finset.smul_sum]

private theorem Rank_sample_inj {A : Set (Vertex d)} (hA : Percolates (hypercube d) 4 A) :
    Function.Injective (Rank_sample A) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro c hc
  change Rank_sample A c = 0 at hc
  have hz : ∀ n, ∀ x ∈ infectIter (hypercube d) 4 A n, Rank_fieldP c (Rank_support x) = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hh := congrFun hc (⟨x,hx⟩ : A)
      change degreeLTEquiv ℚ 4 ⟨_,Rank_field_low c (Rank_support x)⟩ = 0 at hh
      exact congrArg Subtype.val ((degreeLTEquiv ℚ 4).map_eq_zero_iff.mp hh)
    | succ n ih =>
      intro x hx
      rcases hx with old | new
      · exact ih x old
      · exact Rank_propagate c ih new
  apply Rank_recover c
  intro s
  let x : Vertex d := fun i => decide (i ∈ s)
  obtain ⟨n,hn⟩ := hA x
  simpa [Rank_support,x] using hz n x hn


theorem parameter_bound {A : Set (Vertex d)} (hA : Percolates (hypercube d) 4 A) :
    (∑ s : Finset (Fin d), (4 - s.card)) ≤ 4 * A.ncard := by
  classical
  have h := LinearMap.finrank_le_finrank_of_injective (Rank_sample_inj hA)
  change Module.finrank ℚ ((s : Finset (Fin d)) → Fin (4-s.card) → ℚ) ≤
    Module.finrank ℚ (A → Fin 4 → ℚ) at h
  rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype] at h
  simpa only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Set.fintypeCard_eq_ncard, Nat.mul_comm] using h

private theorem Rank_count (d : ℕ) : (∑ s : Finset (Fin d), (4 - s.card)) =
    4 + 3*d + 2*d.choose 2 + d.choose 3 := by
  classical
  have hh := Finset.sum_powerset_apply_card (fun m => 4-m) (x := (univ : Finset (Fin d)))
  simp only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
  rw [hh]
  have he : (∑ m ∈ range (d+1), d.choose m * (4-m)) = ∑ m ∈ range 4, d.choose m * (4-m) := by
    rcases le_total (d+1) 4 with h | h
    · apply Finset.sum_subset (Finset.range_mono h)
      intro m _ hm
      have hm' : d < m := by simp only [mem_range] at hm; omega
      simp [Nat.choose_eq_zero_of_lt hm']
    · symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro m _ hm
      have hm' : 4 ≤ m := by simp only [mem_range] at hm; omega
      simp [Nat.sub_eq_zero_of_le hm']
  rw [he]
  simp [sum_range_succ]; ring


private theorem Rank_six_count (d : ℕ) :
    6 * (4 + 3*d + 2*d.choose 2 + d.choose 3) = d*(d^2 + 3*d + 14) + 24 := by
  have h2 (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.choose_succ_succ]; simp; nlinarith
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [show (3:ℕ) = 2+1 from rfl, Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith [h2 d]

theorem seed_lower {A : Set (Vertex d)} (hA : Percolates (hypercube d) 4 A) :
    (d*(d^2+3*d+14)+23)/24+1 ≤ A.ncard := by
  have hh := parameter_bound hA
  rw [Rank_count] at hh
  have he := Rank_six_count d
  omega

end
end Hypercube.Rank

namespace Hypercube
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

theorem rank_lower (d : ℕ) : (d*(d^2+3*d+14)+23)/24+1 ≤ m (hypercube d) 4 := by
  apply le_csInf
  · exact ⟨(Set.univ : Set (Rank.Vertex d)).ncard, Set.univ,rfl,fun x => ⟨0,Set.mem_univ x⟩⟩
  · rintro k ⟨A,rfl,hA⟩
    exact Rank.seed_lower hA
end Hypercube

end
section
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

namespace Hypercube
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}

def Eventually (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  {v | ∃ n, v ∈ infectIter G r A n}

theorem eventually_seed : A ⊆ Eventually G r A := fun _ h => ⟨0,h⟩

theorem iter_mono_time (s t : ℕ) (h : s ≤ t) : infectIter G r A s ⊆ infectIter G r A t := by
  induction t, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ t _ ih => exact fun _ hx => Or.inl (ih hx)

theorem eventually_spread {v : V} (T : Finset V) (hr : r ≤ T.card)
    (ht : ∀ u ∈ T, G.Adj v u ∧ u ∈ Eventually G r A) : v ∈ Eventually G r A := by
  classical
  choose time htime using fun u : T => (ht u u.property).2
  let t := Finset.univ.sup time
  refine ⟨t+1, Or.inr (hr.trans ?_)⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro u hu
  exact ⟨(ht u hu).1, iter_mono_time _ t (Finset.le_sup (f := time) (Finset.mem_univ ⟨u,hu⟩)) (htime ⟨u,hu⟩)⟩

theorem minimum_le {A : Set V} (h : Percolates G r A) : m G r ≤ A.ncard :=
  Nat.sInf_le ⟨A,rfl,h⟩

theorem minimum_lower {k : ℕ} (h : ∀ A : Set V, Percolates G r A → k ≤ A.ncard) : k ≤ m G r := by
  apply le_csInf
  · exact ⟨_,Set.univ,rfl,fun _ => ⟨0,Set.mem_univ _⟩⟩
  · rintro _ ⟨A,rfl,ha⟩
    exact h A ha

def bits (d x : ℕ) : Fin d → Bool := fun i => x.testBit i.val

theorem bits_inj {d a b : ℕ} (ha : a < 2^d) (hb : b < 2^d) (h : bits d a = bits d b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · exact congrFun h ⟨i,hi⟩
  · have H : 2^d ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le H), Nat.testBit_lt_two_pow (hb.trans_le H)]

theorem bits_surj (d : ℕ) : Function.Surjective (fun x : Fin (2^d) => bits d x.val) := by
  exact ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun a b h => Fin.ext (bits_inj a.isLt b.isLt h), by simp⟩).2

theorem bits_flip_adj (d x i : ℕ) (hi : i < d) :
    (hypercube d).Adj (bits d x) (bits d (x ^^^ 2^i)) := by
  have H : DiffOne (bits d x) (bits d (x ^^^ 2^i)) := by
    refine ⟨⟨i,hi⟩, ?_, ?_⟩
    · simp [bits, Nat.testBit_xor, Nat.testBit_two_pow]
    · intro j hj
      have hh : i ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [bits, Nat.testBit_xor, Nat.testBit_two_pow, hh, Ne.symm hh]
  exact ⟨fun he => H.choose_spec.1 (congrFun he _), Or.inl H⟩

def exactValue (d : ℕ) : ℕ :=
  if d < 4 then 2^d else if d = 5 then 14 else (d*(d^2+3*d+14)+23)/24+1

def ExactMinimum : Prop := ∀ d, m (hypercube d) 4 = exactValue d

end Hypercube

end
section
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

namespace Hypercube.Alignment
abbrev Cube (d : ℕ) := Fin d → Bool
def zero (n : ℕ) : Cube n := fun _ => false

def change (p : Equiv.Perm (Fin n)) (c : Cube n) : Cube n ≃ Cube n where
  toFun x i := xor (x (p i)) (c i)
  invFun x i := xor (x (p.symm i)) (c (p.symm i))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem change_adj (p : Equiv.Perm (Fin n)) (c : Cube n) {x y : Cube n}
    (h : (hypercube n).Adj x y) : (hypercube n).Adj (change p c x) (change p c y) := by
  have hd : DiffOne x y := by
    rcases h.2 with he | ⟨i,hi,ho⟩
    · exact he
    · exact ⟨i,Ne.symm hi,fun j hj => (ho j hj).symm⟩
  obtain ⟨i,hi,ho⟩ := hd
  refine ⟨(change p c).injective.ne h.ne, Or.inl ⟨p.symm i,?_,?_⟩⟩
  · simpa [change] using hi
  · intro j hj
    have H : p j ≠ i := fun e => hj ((Equiv.eq_symm_apply _).2 e)
    simp [change,ho _ H]

theorem change_back_adj (p : Equiv.Perm (Fin n)) (c : Cube n) {x y : Cube n}
    (h : (hypercube n).Adj x y) :
    (hypercube n).Adj ((change p c).symm x) ((change p c).symm y) :=
  change_adj p.symm (fun i => c (p.symm i)) h


theorem chart {k t : ℕ} (h4 : 4 ≤ k) (h12 : k ≤ 12) (hn : k = 4 ∨ 12 ≤ k+t)
    (marks : Fin 4 → Cube (k+t))
    (low : ∀ j (i : Fin (k+t)), i.val < 4 → marks j i = decide (j.val = i.val))
    (zeros : ∀ j (i : Fin (k+t)), 12 ≤ k+t → k+t-8 ≤ i.val → marks j i = false)
    (q : Fin k → Fin k) (hq : Function.Injective q) (root : Cube k)
    (helpers : Cube k → Prop)
    (shape : ∀ a, helpers a → ∃ j : Fin 4, ∀ i, xor (a i) (root i) = decide (j.val = (q i).val)) :
    ∃ e : Cube (k+t) ≃ Cube (k+t),
      (∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (e.symm x) (e.symm y)) ∧
      ∀ a, helpers a → ∃ j s, e (marks j) = Fin.append a s := by
  let sel (i : Fin k) : Fin (k+t) :=
    ⟨if (q i).val < 4 then (q i).val else t + (q i).val,by split <;> have := (q i).isLt <;> omega⟩
  have inj : Function.Injective sel := by
    intro i j h
    apply hq
    apply Fin.ext
    have he := congrArg Fin.val h
    change (if (q i).val < 4 then _ else _) = (if (q j).val < 4 then _ else _) at he
    split at he <;> split at he <;> omega
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (Fin.castAdd t : Fin k → Fin (k+t)) sel
    (by intro a b h; exact Fin.ext (congrArg (fun i : Fin (k+t) => i.val) h)) inj
  let c : Cube (k+t) := Fin.append root (zero t)
  refine ⟨change p c,change_back_adj p c,?_⟩
  intro a ha
  obtain ⟨j,hj⟩ := shape a ha
  refine ⟨j,fun i => change p c (marks j) (Fin.natAdd k i),?_⟩
  funext i
  refine Fin.addCases (fun b => ?_) (fun x => by simp) i
  simp only [change, Equiv.coe_fn_mk, hp,c,Fin.append_left]
  have atSel : marks j (sel b) = decide (j.val = (q b).val) := by
    by_cases h : (q b).val < 4
    · rw [low j _ (by simpa [sel,h] using h)]
      simp [sel,h]
    · have hbig : 12 ≤ k+t := hn.resolve_left (fun e => h (lt_of_lt_of_eq (q b).isLt e))
      rw [zeros j _ hbig (by change k+t-8 ≤ (if _ then _ else _); simp [h]; omega)]
      have ne : j.val ≠ (q b).val := by have := j.isLt; omega
      simp [ne]
  rw [atSel, ← hj b]
  simp
end Hypercube.Alignment

end
section


namespace Hypercube.Marked

def neighbors (d x : Nat) : List Nat :=
  (List.range d).map (fun i => x ^^^ 2^i)

theorem neighbors_nodup (d x : Nat) : (neighbors d x).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j h
  have hh := congrArg (fun y => x ^^^ y) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hh
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hh

theorem neighbor_bound {d x y : Nat} (hx : x < 2^d) (hy : y ∈ neighbors d x) :
    y < 2^d := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi))


inductive Active (d : Nat) (seed : Nat → Bool) : Nat → Prop
  | start {x} : x < 2^d → seed x = true → Active d seed x
  | spread {x} (hx : x < 2^d) (ns : List Nat) (hd : ns.Nodup) (hc : 4 ≤ ns.length)
      (hn : ∀ y ∈ ns, y ∈ neighbors d x) (ha : ∀ y ∈ ns, Active d seed y) : Active d seed x

def flip (x i : Nat) : Nat :=
  let p := 2^i
  let q := x / p
  x%p + p * (if q%2 = 0 then q+1 else q-1)

theorem flip_eq (x i : Nat) : flip x i = x ^^^ 2^i := by
  conv_rhs => rw [← Nat.mod_add_div (x ^^^ 2^i) (2^i), Nat.xor_mod_two_pow, Nat.xor_div_two_pow]
  simp only [Nat.mod_self, Nat.xor_zero, Nat.div_self (Nat.two_pow_pos i)]
  by_cases h : x / 2^i % 2 = 0
  · simp [flip, h, Nat.xor_one_of_even (Nat.even_iff.mpr h)]
  · have ho : Odd (x / 2^i) := Nat.odd_iff.mpr (by omega)
    simp [flip, h, Nat.xor_one_of_odd ho]

def verifyAt (d : Nat) (seed : Nat → Bool) (rank : Nat → Nat) (x : Nat) : Bool :=
  if rank x = 0 then seed x else
    decide (4 ≤ (((List.range d).map (fun i => flip x i)).filter (fun y => decide (rank y < rank x))).length)

theorem rank_sound {d : Nat} {seed : Nat → Bool} {rank : Nat → Nat}
    (h : ∀ x < 2^d, verifyAt d seed rank x = true) :
    ∀ x < 2^d, Active d seed x := by
  intro x hx
  induction ht : rank x using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hv := h x hx
    by_cases hz : rank x = 0
    · exact .start hx (by simpa [verifyAt, hz] using hv)
    · have ff : (fun i => flip x i) = (fun i => x ^^^ 2^i) := funext (flip_eq x)
      simp only [verifyAt, if_neg hz, decide_eq_true_eq, ff] at hv
      apply Active.spread hx _ ((neighbors_nodup d x).filter _) hv
      · exact fun _ hy => (List.mem_filter.mp hy).1
      intro y hy
      obtain ⟨hm, he⟩ := List.mem_filter.mp hy
      exact ih (rank y) (by simpa [ht] using of_decide_eq_true he)
        y (neighbor_bound hx hm) rfl


def checkBlock (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | k+1, a => checkBlock p k a && checkBlock p k (a + 2^k)

theorem block_sound {p : Nat → Bool} {k a : Nat} (h : checkBlock p k a = true) :
    ∀ x, a ≤ x → x < a + 2^k → p x = true := by
  induction k generalizing a with
  | zero =>
    intro x h₁ h₂
    have : x = a := by simp at h₂; omega
    simpa [this, checkBlock] using h
  | succ k ih =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    intro x h₁ h₂
    rw [pow_succ] at h₂
    by_cases hx : x < a + 2^k
    · exact ih hl x h₁ hx
    · exact ih hr x (by omega) (by omega)

theorem certified {d : Nat} {seed : Nat → Bool} {rank : Nat → Nat}
    (h : checkBlock (verifyAt d seed rank) d 0 = true) : ∀ x < 2^d, Active d seed x :=
  rank_sound fun x hx => block_sound h x (Nat.zero_le _) (by simpa using hx)


inductive Table
  | leaf (bytes : Nat)
  | fork (even odd : Table)

def Table.get : Table → Nat → Nat
  | .leaf bytes, x => (bytes / 2^(8*x)) % 256
  | .fork e o, x => if x % 2 = 0 then e.get (x/2) else o.get (x/2)

def markedSeed (n : Nat) (paid : List Nat) (x : Nat) :=
  decide (x < 2^n) || paid.contains x

def singletonLayer (n x : Nat) : Bool :=
  [1,2,4].contains (x / 2^n)

def MarkedBase (n : Nat) (paid : List Nat) : Prop :=
  paid.Nodup ∧ paid.length = 1 + (16 + 9*n + 3*(n*(n-1)/2) + 3)/4 ∧
  (∀ x ∈ paid, 2^n ≤ x ∧ x < 2^(n+3)) ∧
  ((paid.filter (singletonLayer n)).map (· % 16)).Perm [1,2,4,8] ∧
  ∀ x < 2^(n+3), Active (n+3) (markedSeed n paid) x

end Hypercube.Marked

end
section


namespace Hypercube.Fibres
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
private abbrev FibreGeometry_Vertex (d : ℕ) := Fin d → Bool
variable {k t : ℕ}

private theorem FibreGeometry_diffAdj {d} {u v : FibreGeometry_Vertex d} (h : DiffOne u v) : (hypercube d).Adj u v := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i,hi,hh⟩⟩

private theorem FibreGeometry_adjDiff {d} {u v : FibreGeometry_Vertex d} (h : (hypercube d).Adj u v) : DiffOne u v := by
  rcases h.2 with huv | ⟨i,hi,rest⟩
  · exact huv
  · exact ⟨i,Ne.symm hi,fun j hj => (rest j hj).symm⟩

theorem appendAcross {a b : FibreGeometry_Vertex k} (x : FibreGeometry_Vertex t) (h : (hypercube k).Adj a b) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append b x) := by
  obtain ⟨i,hi,hr⟩ := FibreGeometry_adjDiff h
  apply FibreGeometry_diffAdj
  refine ⟨Fin.castAdd t i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q hq => ?_) (fun q _ => ?_) j
  · simp only [Fin.append_left]
    exact hr q (fun e => hq (congrArg (Fin.castAdd t) e))
  · simp

theorem appendWithin (a : FibreGeometry_Vertex k) {x y : FibreGeometry_Vertex t} (h : (hypercube t).Adj x y) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append a y) := by
  obtain ⟨i,hi,hr⟩ := FibreGeometry_adjDiff h
  apply FibreGeometry_diffAdj
  refine ⟨Fin.natAdd k i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q _ => ?_) (fun q hq => ?_) j
  · simp
  · simp only [Fin.append_right]
    exact hr q (fun e => hq (congrArg (Fin.natAdd k) e))

theorem appendInj {u v : FibreGeometry_Vertex k} {x y : FibreGeometry_Vertex t} (h : Fin.append u x = Fin.append v y) :
    u = v ∧ x = y := by
  constructor
  · funext i; simpa using congrFun h (Fin.castAdd t i)
  · funext i; simpa using congrFun h (Fin.natAdd k i)

end Hypercube.Fibres

end
section


namespace Hypercube.Fibres
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
abbrev Cube (d : ℕ) := Fin d → Bool
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
abbrev Eventually (G : SimpleGraph V) (A : Set V) (v : V) : Prop :=
  v ∈ Hypercube.Eventually G 4 A

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_seed {v : V} (h : v ∈ A) : Eventually G A v := Hypercube.eventually_seed h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_spread {v : V} (N : Finset V) (hn : 4 ≤ N.card)
    (h : ∀ w ∈ N, G.Adj v w ∧ Eventually G A w) : Eventually G A v :=
  Hypercube.eventually_spread N hn h


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
structure Frame (k t : ℕ) (G : SimpleGraph V) where
  site : Cube k × Cube t ↪ V
  across : ∀ {a b x}, (hypercube k).Adj a b → G.Adj (site (a,x)) (site (b,x))
  within : ∀ {a x y}, (hypercube t).Adj x y → G.Adj (site (a,x)) (site (a,y))

variable {k t : ℕ} (F : Frame k t G)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
abbrev Full (a : Cube k) := ∀ x, Eventually G A (F.site (a,x))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def Support (a : Cube k) (B : Finset (Cube k)) : Prop :=
  ∀ b ∈ B, (hypercube k).Adj a b ∧ Full (A := A) F b

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_combine (a : Cube k) (x : Cube t) (B : Finset (Cube k))
    (hB : Support (A := A) F a B) (D : Finset (Cube t))
    (hD : ∀ y ∈ D, (hypercube t).Adj x y ∧ Eventually G A (F.site (a,y)))
    (hc : 4 ≤ B.card + D.card) : Eventually G A (F.site (a,x)) := by
  classical
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ h => congrArg Prod.fst (F.site.injective h)⟩
  let g : Cube t ↪ V := ⟨fun y => F.site (a,y), fun _ _ h => congrArg Prod.snd (F.site.injective h)⟩
  have hd : Disjoint (B.map f) (D.map g) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨y,_,he⟩ := Finset.mem_map.mp hw'
    exact (hB b hb).1.ne (congrArg Prod.fst (F.site.injective he))
  apply Fibres_spread (B.map f ∪ D.map g)
  · simpa [Finset.card_union_of_disjoint hd] using hc
  · intro w hw
    rcases Finset.mem_union.mp hw with hb | hy
    · obtain ⟨b,hin,rfl⟩ := Finset.mem_map.mp hb
      exact ⟨F.across (hB b hin).1, (hB b hin).2 x⟩
    · obtain ⟨y,hin,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨F.within (hD y hin).1,(hD y hin).2⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fill (a : Cube k) (S : Set (Cube t)) (j : ℕ)
    (hs : ∀ x ∈ S, Eventually G A (F.site (a,x))) (hp : Percolates (hypercube t) j S)
    (B : Finset (Cube k)) (hB : Support (A := A) F a B) (hc : 4 ≤ B.card + j) :
    Full (A := A) F a := by
  classical
  have lift (n : ℕ) : ∀ x ∈ infectIter (hypercube t) j S n, Eventually G A (F.site (a,x)) := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      intro x hx
      rcases hx with hx | hx
      · exact ih x hx
      · let U := (hypercube t).neighborSet x ∩ infectIter (hypercube t) j S n
        change j ≤ U.ncard at hx
        apply Fibres_combine F a x B hB U.toFinset
        · intro y hy
          have hm := Set.mem_toFinset.mp hy
          exact ⟨hm.1, ih y hm.2⟩
        · rw [← Set.ncard_eq_toFinset_card']
          omega
  intro x
  obtain ⟨n,h⟩ := hp x
  exact lift n x h


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem copy (a : Cube k) (x : Cube t) (B : Finset (Cube k)) (hc : 4 ≤ B.card)
    (h : ∀ b ∈ B, (hypercube k).Adj a b ∧ Eventually G A (F.site (b,x))) :
    Eventually G A (F.site (a,x)) := by
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ e => congrArg Prod.fst (F.site.injective e)⟩
  apply Fibres_spread (B.map f) (by simpa using hc)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
  exact ⟨F.across (h b hb).1,(h b hb).2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_diffAdj {d} {u v : Cube d} (h : DiffOne u v) : (hypercube d).Adj u v := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i,hi,hh⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem cube_induction {d} (P : Cube d → Prop) (s : Cube d) (hs : P s)
    (step : ∀ u v, (hypercube d).Adj v u → P u → P v) (x : Cube d) : P x := by
  classical
  let patch (B : Finset (Fin d)) (i : Fin d) := if i ∈ B then x i else s i
  have aux (B : Finset (Fin d)) : P (patch B) := by
    induction B using Finset.induction_on with
    | empty => simpa [patch] using hs
    | @insert i B hi ih =>
      by_cases he : x i = s i
      · convert ih using 1
        funext j
        by_cases hj : j = i
        · subst j; simp [patch,he,hi]
        · simp [patch,hj]
      · apply step _ _ (Fibres_diffAdj ⟨i,by simpa [patch,hi] using he,?_⟩) ih
        intro j hj
        simp [patch,hj]
  simpa [patch] using aux Finset.univ


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def Helper (a : Cube k) : Prop :=
  ∃ x w, G.Adj (F.site (a,x)) w ∧ Eventually G A w ∧ ∀ p, w ≠ F.site p

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem helper_fill (a : Cube k) (B : Finset (Cube k)) (hB : Support (A := A) F a B)
    (hc : 3 ≤ B.card) (help : Helper (A := A) F a) : Full (A := A) F a := by
  classical
  obtain ⟨s,w,hw,ha,ho⟩ := help
  let f : Cube k ↪ V := ⟨fun b => F.site (b,s), fun _ _ e => congrArg Prod.fst (F.site.injective e)⟩
  have hnot : w ∉ B.map f := by
    intro h
    obtain ⟨b,_,he⟩ := Finset.mem_map.mp h
    exact ho (b,s) he.symm
  have start : Eventually G A (F.site (a,s)) := by
    apply Fibres_spread (insert w (B.map f))
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_map]; omega
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨hw,ha⟩
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
        exact ⟨F.across (hB b hb).1,(hB b hb).2 s⟩
  intro x
  apply cube_induction (fun y => Eventually G A (F.site (a,y))) s start _ x
  intro u v hadj hu
  apply Fibres_combine F a v B hB {u}
  · simpa using And.intro hadj hu
  · simp; omega


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
inductive Derives (k : ℕ) (initial : Cube k → ℕ) (helpers : Cube k → Prop) :
    Cube k → ℕ → Prop
  | start (a) : Derives k initial helpers a (initial a)
  | lower {a i j} : j ≤ i → Derives k initial helpers a i → Derives k initial helpers a j
  | fill {a j} (B : Finset (Cube k)) : Derives k initial helpers a j → 4 ≤ B.card + j →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives k initial helpers b 4) →
      Derives k initial helpers a 4
  | raise {a j} (B : Finset (Cube k)) : j < 4 → 4 ≤ B.card →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives k initial helpers b (j+1)) →
      Derives k initial helpers a (j+1)
  | help {a} (B : Finset (Cube k)) : helpers a → 3 ≤ B.card →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives k initial helpers b 4) →
      Derives k initial helpers a 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def sites (S : ℕ → Set (Cube t)) (j : ℕ) : Set (Cube t) :=
  if j < 4 then S j else Set.univ

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem label_sound (S : ℕ → Set (Cube t))
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ 4)
    (placed : ∀ a x, x ∈ S (initial a) → F.site (a,x) ∈ A)
    (helpers : Cube k → Prop) (external : ∀ a, helpers a → Helper (A := A) F a)
    {a j} (cert : Derives k initial helpers a j) :
    ∀ x ∈ sites S j, Eventually G A (F.site (a,x)) := by
  classical
  induction cert with
  | start a =>
    intro x hx
    by_cases h : initial a < 4
    · exact Fibres_seed (placed a x (by simpa [sites,h] using hx))
    · have h4 : initial a = 4 := by have := bounded a; omega
      apply fill F a (S (initial a)) (initial a) (fun y hy => Fibres_seed (placed a y hy))
        (perc _ (bounded a)) ∅ (by simp [Support]) (by simp [h4]) x
  | @lower a i j h _ ih =>
    intro x hx
    apply ih
    by_cases hi : i < 4
    · have hj : j < 4 := lt_of_le_of_lt h hi
      simpa [sites,hi] using nested j i h hi (by simpa [sites,hj] using hx : x ∈ S j)
    · simp [sites,hi]
  | @fill a j B _ hc hn _ ih hBs =>
    intro x _
    by_cases hj : j < 4
    · apply fill F a (S j) j (by simpa [sites,hj] using ih) (perc _ (by omega)) B _ hc x
      intro b hb
      exact ⟨hn b hb,fun y => hBs b hb y (by simp [sites])⟩
    · exact ih x (by simp [sites,hj])
  | @raise a j B _ hc hn _ hBs =>
    intro x hx
    exact copy F a x B hc (fun b hb => ⟨hn b hb,hBs b hb x hx⟩)
  | @help a B hh hc hn _ hBs =>
    intro x _
    exact helper_fill F a B (fun b hb => ⟨hn b hb,fun y => hBs b hb y (by simp [sites])⟩)
      hc (external a hh) x

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def puncture (initial : Cube k → ℕ) (root : Cube k) (a : Cube k) : ℕ :=
  if a = root then 0 else initial a


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem punctured_face (S : ℕ → Set (Cube t)) (empty : S 0 = ∅)
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ 4) (root : Cube k)
    (placed : ∀ a ≠ root, ∀ x ∈ S (initial a), F.site (a,x) ∈ A)
    (helpers : Cube k → Prop) (external : ∀ a, helpers a → Helper (A := A) F a)
    (cert : ∀ a, Derives k (puncture initial root) helpers a 4) :
    ∀ a, Full (A := A) F a := by
  intro a x
  apply label_sound F S nested perc (puncture initial root) _ _ helpers external (cert a) x
  · simp [sites]
  · intro b
    by_cases h : b = root <;> simp [puncture,h,bounded]
  · intro b y hy
    by_cases h : b = root
    · simp [puncture,h,empty] at hy
    · exact placed b h y (by simpa [puncture,h] using hy)


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def cubeFrame {o : ℕ} (z : Cube o) (k t : ℕ) : Frame k t (hypercube (o+(k+t))) where
  site := ⟨fun p => Fin.append z (Fin.append p.1 p.2),fun _ _ h =>
    Prod.ext (appendInj (appendInj h).2).1 (appendInj (appendInj h).2).2⟩
  across h := appendWithin _ (appendAcross _ h)
  within h := appendWithin _ (appendWithin _ h)


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem outer_helper {o : ℕ} {z z' : Cube o} (hz : (hypercube o).Adj z z')
    (a : Cube k) (s : Cube t) {A : Set (Cube (o+(k+t)))}
    (hs : Fin.append z' (Fin.append a s) ∈ A) :
    Helper (A := A) (cubeFrame z k t) a := by
  refine ⟨s,_,appendAcross _ hz,Fibres_seed hs,fun p he => ?_⟩
  exact hz.ne (appendInj he).1.symm


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def layout (S : ℕ → Set (Cube t)) (initial : Cube k → ℕ) : Set V :=
  {v | ∃ a x, x ∈ S (initial a) ∧ v = F.site (a,x)}

omit [Fintype V] in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem puncture_layout (S : ℕ → Set (Cube t)) (empty : S 0 = ∅)
    (s : Cube t) (single : S 1 = {s}) (initial : Cube k → ℕ)
    (r : Cube k) (one : initial r = 1) :
    layout F S (puncture initial r) = layout F S initial \ {F.site (r,s)} := by
  ext v
  constructor
  · rintro ⟨a,x,hx,rfl⟩
    by_cases h : a = r
    · simp [puncture,h,empty] at hx
    · refine ⟨⟨a,x,by simpa [puncture,h] using hx,rfl⟩,?_⟩
      intro he
      exact h (congrArg Prod.fst (F.site.injective he))
  · rintro ⟨⟨a,x,hx,rfl⟩,ne⟩
    by_cases h : a = r
    · subst a
      have e : x = s := by simpa [one,single] using hx
      exact False.elim (ne (by simp [e]))
    · exact ⟨a,x,by simpa [puncture,h] using hx,rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem layout_cost (S : ℕ → Set (Cube t)) (initial : Cube k → ℕ) :
    (layout F S initial).ncard = ∑ a, (S (initial a)).ncard := by
  classical
  let f : (Σ a, ↥(S (initial a))) → ↥(layout F S initial) := fun p =>
    ⟨F.site (p.1,p.2.val),p.1,p.2.val,p.2.property,rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have hab := F.site.injective (congrArg Subtype.val he)
    have h₁ := congrArg Prod.fst hab
    dsimp at h₁
    subst b
    have h₂ : x = y := Subtype.ext (congrArg Prod.snd hab)
    cases h₂
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨v,a,x,hx,rfl⟩
    exact ⟨⟨a,⟨x,hx⟩⟩,rfl⟩
  simpa only [Fintype.card_sigma, Set.fintypeCard_eq_ncard] using
    (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem puncture_cost (S : ℕ → Set (Cube t)) (empty : S 0 = ∅)
    (s : Cube t) (single : S 1 = {s}) (initial : Cube k → ℕ)
    (r : Cube k) (one : initial r = 1) :
    (layout F S (puncture initial r)).ncard + 1 = (layout F S initial).ncard := by
  rw [puncture_layout F S empty s single initial r one]
  exact Set.ncard_sdiff_singleton_add_one ⟨r,s,by simp [one,single],rfl⟩ (Set.toFinite _)


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def addressEquiv (k : ℕ) : Fin (2^k) ≃ Cube k :=
  Equiv.ofBijective (fun x => Hypercube.bits k x.val)
    ⟨fun a b h => Fin.ext (Hypercube.bits_inj a.isLt b.isLt h), Hypercube.bits_surj k⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def addressCode (a : Cube k) : ℕ := ((addressEquiv k).symm a).val

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_code_bits {x : ℕ} (h : x < 2^k) : addressCode (Hypercube.bits k x) = x := by
  exact congrArg Fin.val ((addressEquiv k).symm_apply_apply ⟨x,h⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_dirs (k x : ℕ) (p : ℕ → Bool) :=
  (List.range k).filter (fun i => p (Hypercube.Marked.flip x i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_witness {x : ℕ} (hx : x < 2^k) (p : ℕ → Bool) :
    ∃ B : Finset (Cube k), B.card = (Fibres_dirs k x p).length ∧
    ∀ b ∈ B, (hypercube k).Adj (Hypercube.bits k x) b ∧
      ∃ y < 2^k, b = Hypercube.bits k y ∧ p y = true := by
  classical
  let f (i : ℕ) := Hypercube.bits k (x ^^^ 2^i)
  let L := Fibres_dirs k x p
  have prop {i : ℕ} (h : i ∈ L) : i < k ∧ p (x ^^^ 2^i) = true := by
    obtain ⟨hi,hp⟩ := List.mem_filter.mp h
    exact ⟨List.mem_range.mp hi,by simpa [Hypercube.Marked.flip_eq] using hp⟩
  have bound {i : ℕ} (hi : i < k) : x ^^^ 2^i < 2^k :=
    Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hi)
  refine ⟨L.toFinset.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup]
    · exact List.nodup_range.filter _
    · intro i hi j hj he
      have eq := Hypercube.bits_inj (bound (prop (List.mem_toFinset.mp hi)).1)
        (bound (prop (List.mem_toFinset.mp hj)).1) he
      have h := congrArg (fun z => x ^^^ z) eq
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hlt,hp⟩ := prop (List.mem_toFinset.mp hi)
    exact ⟨Hypercube.bits_flip_adj k x i hlt,_,bound hlt,rfl,hp⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_verifyLabel (k : ℕ) (start : ℕ → ℕ) (helper : ℕ → Bool) (rank : ℕ → ℕ → ℕ)
    (x j : ℕ) : Bool :=
  if j ≤ start x then true else
    let time := rank x j
    let full := (Fibres_dirs k x (fun y => decide (rank y 4 < time))).length
    let needed := 4-full
    decide (rank x needed < time) ||
      (helper x && decide (3 ≤ full)) ||
      decide (4 ≤ (Fibres_dirs k x (fun y => decide (rank y j < time))).length)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_verify_sound (start : ℕ → ℕ) (helper : ℕ → Bool) (rank : ℕ → ℕ → ℕ)
    (valid : ∀ x < 2^k, ∀ j ≤ 4, Fibres_verifyLabel k start helper rank x j = true) :
    ∀ a : Cube k, Derives k (start ∘ addressCode) (fun b => helper (addressCode b)) a 4 := by
  let D := Derives k (start ∘ addressCode) (fun b => helper (addressCode b))
  have go (time : ℕ) : ∀ x < 2^k, ∀ j ≤ 4, rank x j = time → D (Hypercube.bits k x) j := by
    induction time using Nat.strong_induction_on with
    | h time ih =>
      intro x hx j hj ht
      by_cases base : j ≤ start x
      · apply Derives.lower _ (Derives.start _)
        simpa [Function.comp_def,Fibres_code_bits hx] using base
      have hv := valid x hx j hj
      simp only [Fibres_verifyLabel,if_neg base, Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq] at hv
      let p (y : ℕ) := decide (rank y 4 < rank x j)
      obtain ⟨B,hc,hB⟩ := Fibres_witness hx p
      have earlier : ∀ b ∈ B, D b 4 := by
        intro b hb
        obtain ⟨y,hy,rfl,hp⟩ := (hB b hb).2
        exact ih _ (ht ▸ of_decide_eq_true hp) y hy 4 (by decide) rfl
      rcases hv with (fillNow | helpNow) | raiseNow
      · have hk : 4 - B.card ≤ 4 := Nat.sub_le _ _
        have hh : rank x (4 - B.card) < time := by simpa [hc,p,← ht] using fillNow
        exact Derives.lower hj (Derives.fill B (ih _ hh x hx _ hk rfl)
          (by omega) (fun b hb => (hB b hb).1) earlier)
      · exact Derives.lower hj (Derives.help B (by simpa [Fibres_code_bits hx] using helpNow.1)
          (by simpa [hc,p] using helpNow.2) (fun b hb => (hB b hb).1) earlier)
      · obtain ⟨C,hcard,hC⟩ := Fibres_witness hx (fun y => decide (rank y j < rank x j))
        cases j with
        | zero => omega
        | succ j =>
          apply Derives.raise C (by omega) (by rwa [hcard]) (fun b hb => (hC b hb).1)
          intro b hb
          obtain ⟨y,hy,rfl,hr⟩ := (hC b hb).2
          exact ih _ (ht ▸ of_decide_eq_true hr) y hy _ hj rfl
  intro a
  obtain ⟨x,hx⟩ := Hypercube.bits_surj k a
  exact hx ▸ go _ x x.isLt 4 (by decide) rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def checkedRow (k : ℕ) (start : ℕ → ℕ) (helper : ℕ → Bool)
    (rank : ℕ → ℕ → ℕ) (x : ℕ) :=
  (List.range 5).all (Fibres_verifyLabel k start helper rank x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked_sound (k : ℕ) (start : ℕ → ℕ) (helper : ℕ → Bool)
    (rank : ℕ → ℕ → ℕ)
    (h : Hypercube.Marked.checkBlock (checkedRow k start helper rank) k 0 = true) :
    ∀ a : Cube k, Derives k (start ∘ addressCode) (fun b => helper (addressCode b)) a 4 := by
  apply Fibres_verify_sound start helper rank
  intro x hx j hj
  have hr := Hypercube.Marked.block_sound h x (Nat.zero_le _) (by simpa using hx)
  exact List.all_eq_true.mp hr j (List.mem_range.mpr (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def rawLabel (g₁ g₂ g₃ g₄ : List ℕ) (x : ℕ) : ℕ :=
  if g₄.contains x then 4 else if g₃.contains x then 3
  else if g₂.contains x then 2 else if g₁.contains x then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def deletedLabel (start : ℕ → ℕ) (root x : ℕ) := if x = root then 0 else start x

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem deleted_eq (start : ℕ → ℕ) (r : Fin (2^k)) :
    deletedLabel start r.val ∘ addressCode = puncture (start ∘ addressCode) ((addressEquiv k) r) := by
  funext a
  have e : addressCode a = r.val ↔ a = (addressEquiv k) r := by
    change ((addressEquiv k).symm a).val = r.val ↔ _
    rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  simp [deletedLabel,puncture,e]




set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def initial4 : ℕ → ℕ := rawLabel [3] [0, 5, 9] [10, 12, 15] [6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def helpers4 (x : ℕ) : Bool := ([2, 1, 7, 11] : List ℕ).contains x

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem root4_one : initial4 3 = 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4O_1 : Hypercube.Marked.Table :=
  (.leaf 0x10100010000010100000100010100)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4O_2 : Hypercube.Marked.Table :=
  (.leaf 0x20200080000020800000209080800)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4O_3 : Hypercube.Marked.Table :=
  (.leaf 0x30600080007060800070609080807)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4O_4 : Hypercube.Marked.Table :=
  (.leaf 0x5040605080507060800070609080807)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_time4O (x : ℕ) : ℕ → ℕ
  | 1 => Fibres_t4O_1.get x
  | 2 => Fibres_t4O_2.get x
  | 3 => Fibres_t4O_3.get x
  | 4 => Fibres_t4O_4.get x
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_accept4O : Hypercube.Marked.checkBlock (checkedRow 4 initial4 (fun _ => false) Fibres_time4O) 4 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ordinary4 : ∀ a : Cube 4, Derives 4 (initial4 ∘ addressCode) (fun _ => False) a 4 := by
  simpa using checked_sound _ _ _ _ Fibres_accept4O

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4P_1 : Hypercube.Marked.Table :=
  (.leaf 0x10100080000010800000109080800)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4P_2 : Hypercube.Marked.Table :=
  (.leaf 0x20200080000020800000209080800)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4P_3 : Hypercube.Marked.Table :=
  (.leaf 0x30600080007060800070609080807)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t4P_4 : Hypercube.Marked.Table :=
  (.leaf 0x5040605080507060800070609080807)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_time4P (x : ℕ) : ℕ → ℕ
  | 1 => Fibres_t4P_1.get x
  | 2 => Fibres_t4P_2.get x
  | 3 => Fibres_t4P_3.get x
  | 4 => Fibres_t4P_4.get x
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_accept4P : Hypercube.Marked.checkBlock (checkedRow 4 (deletedLabel initial4 3) helpers4 Fibres_time4P) 4 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem punctured4 : ∀ a : Cube 4, Derives 4 (puncture (initial4 ∘ addressCode) ((addressEquiv 4) ⟨3,by decide⟩)) (fun b => helpers4 (addressCode b)) a 4 := by
  rw [← deleted_eq]
  exact checked_sound _ _ _ _ Fibres_accept4P

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def initial8 : ℕ → ℕ := rawLabel [10, 24, 57, 92, 130, 149, 155, 158, 191, 195, 204, 229, 249, 254] [36, 43, 48, 66, 71, 80, 86, 90, 96, 123, 136, 170, 201, 207] [106, 108, 111, 160, 192, 240] [102]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def helpers8 (x : ℕ) : Bool := ([228, 231, 225, 237] : List ℕ).contains x

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem root8_one : initial8 229 = 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8O_1 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x70006010a0b01000c0d05000b0c000106010300010002010500040100050304) (.leaf 0xa0b090a0b0c000b17181a1916171b1a090a0001000503041a191b001b1a1c1b)) (.fork (.leaf 0x8090708090a02010d0e00070a0d010007080001000101000c0d01060b0c0005) (.leaf 0xc080b060d050c0e191b1a00181c1b08090100050004011b1a1c1b1c1b1d1c))) (.fork (.fork (.leaf 0x171114111600150f1812191217131807181215121713160019131a13181419) (.leaf 0x131612001415131416191b1a15001c1b14171314151614151b1a1c1b1c1b1d1c)) (.fork (.leaf 0xf181013101703000e19111a0018121900190114111806070d1a001b1219131a) (.leaf 0x121711121316000d001a1c1b14191d1c13180013141705001c1b1d1c1d1c1e1d))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8O_2 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001602160d1400190e17001a1b001a11020800120013021a0019021b1c1a1b) (.leaf 0x2526242524252324262725262526242512100002130f140e1b1a1c001c1d1d1c)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e001d1e1f1d1e0f0e0002000212001c1d1a1c1d1e1c1d) (.leaf 0x24252324232422232526242524252324110f0200120013021d1e1d1d1e1f1e1e))) (.fork (.fork (.leaf 0x2324222322230022242523242324222324252324232422232526242524252324) (.leaf 0x2627252625262425272826272627252625262425242523242627252625262425)) (.fork (.leaf 0x2223212221221f212324222322232122001a0218171916171d1e001d1e1f1d1e) (.leaf 0x2324222322230022242523242324222314190017161814001e1f1e1e1f201f1f))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8O_3 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001608160d1500190e18001a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x2526242524252324262725262526242512100006130f140e1b1a1c0c1c1d1d1c)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0006110d120c1c1d1b1c1d1e1c1d) (.leaf 0x24252324232422232526242524252324110f0300120e130d1d1e1d1d1e1f1e1e))) (.fork (.fork (.leaf 0x2324222322232122242523242324222324252324232422232526242524252324) (.leaf 0x2627252625262425272826272627252625262425242523242627252625262425)) (.fork (.leaf 0x22232122212220212324222322232122111a0618171916171d1e1c1d1e1f1d1e) (.leaf 0x2324222322232122242523242324222314190017161815161e1f1e1e1f201f1f))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8O_4 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x170a1609160d150a190e180a1a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x2526242524252324262725262526242512100506130f140e1b1a1c0c1c1d1d1c)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0506110d120c1c1d1b1c1d1e1c1d) (.leaf 0x24252324232422232526242524252324110f0400120e130d1d1e1d1d1e1f1e1e))) (.fork (.fork (.leaf 0x2324222322232122242523242324222324252324232422232526242524252324) (.leaf 0x2627252625262425272826272627252625262425242523242627252625262425)) (.fork (.leaf 0x22232122212220212324222322232122111a0618171916171d1e1c1d1e1f1d1e) (.leaf 0x2324222322232122242523242324222314190517161815161e1f1e1e1f201f1f))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_time8O (x : ℕ) : ℕ → ℕ
  | 1 => Fibres_t8O_1.get x
  | 2 => Fibres_t8O_2.get x
  | 3 => Fibres_t8O_3.get x
  | 4 => Fibres_t8O_4.get x
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_accept8O : Hypercube.Marked.checkBlock (checkedRow 8 initial8 (fun _ => false) Fibres_time8O) 8 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ordinary8 : ∀ a : Cube 8, Derives 8 (initial8 ∘ addressCode) (fun _ => False) a 4 := by
  simpa using checked_sound _ _ _ _ Fibres_accept8O

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8P_1 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x70006010a0b01000c0d05000b0c000106010300010002010500040100050304) (.leaf 0xa2609250b2700262a2b2d2c292a2e2d090a0001000503042d2c2e002e2d2f2e)) (.fork (.leaf 0x8090708090a02010d0e00070a0d010007080001000101000c0d01060b0c0005) (.leaf 0x270826062805270e2c2e2d002b2f2e08090100050004012e2d2f2e2f2e302f))) (.fork (.fork (.leaf 0x30112b112f002c0f311232123013310731122c1230132d0032133313311432) (.leaf 0x262f252c272e262d29302e3128002f302730262d282f272e2e312f322f303031)) (.fork (.leaf 0xf31102a103003000e321133003112320032012b113106070d33003412321333) (.leaf 0x12301129132f002800312f32143030311331002a143005002f32303330313132))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8P_2 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001602160d1400190e17001a1b001a11020800120013021a0019021b1c1a1b) (.leaf 0x25262425242723262f2e2e2d302f2f2e12100002130f140e2e2d2f002f2e302f)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e001d1e1f1d1e0f0e0002000212001c1d1a1c1d1e1c1d) (.leaf 0x2427232623282227302f2f2e3130302f110f0200120013022f2e302f302f3130))) (.fork (.fork (.leaf 0x2331222b2230002c24322333233122322432232c2331222d2533243424322333) (.leaf 0x2630252c272f262d30312f32313230312731262d2830272e2f32303330313132)) (.fork (.leaf 0x2232212a21311f2123332234223221330033022b173216171d3400351e331d34) (.leaf 0x233122292230002831323033323331321432002a163114003033313431323233))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8P_3 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001608160d1500190e18001a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x25262425242723262f2e2e2d302f2f2e12100006130f140e2e2d2f0c2f2e302f)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0006110d120c1c1d1b1c1d1e1c1d) (.leaf 0x2427232623282227302f2f2e3130302f110f0300120e130d2f2e302f302f3130))) (.fork (.fork (.leaf 0x2331222b2230212c24322333233122322432232c2331222d2533243424322333) (.leaf 0x2630252c272f262d30312f32313230312731262d2830272e2f32303330313132)) (.fork (.leaf 0x2232212a2131202123332234223221331133062b173216171d341c351e331d34) (.leaf 0x233122292230212831323033323331321432002a163115163033313431323233))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_t8P_4 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x170a1609160d150a190e180a1a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x25262425242723262f2e2e2d302f2f2e12100506130f140e2e2d2f0c2f2e302f)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0506110d120c1c1d1b1c1d1e1c1d) (.leaf 0x2427232623282227302f2f2e3130302f110f0400120e130d2f2e302f302f3130))) (.fork (.fork (.leaf 0x2331222b2230212c24322333233122322432232c2331222d2533243424322333) (.leaf 0x2630252c272f262d30312f32313230312731262d2830272e2f32303330313132)) (.fork (.leaf 0x2232212a2131202123332234223221331133062b173216171d341c351e331d34) (.leaf 0x233122292230212831323033323331321432052a163115163033313431323233))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def Fibres_time8P (x : ℕ) : ℕ → ℕ
  | 1 => Fibres_t8P_1.get x
  | 2 => Fibres_t8P_2.get x
  | 3 => Fibres_t8P_3.get x
  | 4 => Fibres_t8P_4.get x
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem Fibres_accept8P : Hypercube.Marked.checkBlock (checkedRow 8 (deletedLabel initial8 229) helpers8 Fibres_time8P) 8 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem punctured8 : ∀ a : Cube 8, Derives 8 (puncture (initial8 ∘ addressCode) ((addressEquiv 8) ⟨229,by decide⟩)) (fun b => helpers8 (addressCode b)) a 4 := by
  rw [← deleted_eq]
  exact checked_sound _ _ _ _ Fibres_accept8P

end Hypercube.Fibres

end
section
namespace Hypercube.Alignment
open Fibres (addressCode addressEquiv)
private theorem Charts_recode {k : ℕ} (a : Cube k) : bits k (addressCode a) = a :=
  (addressEquiv k).apply_symm_apply a


def perm12 (i : Fin 12) : Fin 12 :=
  (![6,7,3,2,4,5,0,1,8,9,10,11] : Fin 12 → Fin 12) i

theorem perm12_inj : Function.Injective perm12 := by decide +kernel

theorem shape4 (a : Cube 4) (h : ([2, 1, 7, 11] : List ℕ).contains (addressCode a)) :
    ∃ j : Fin 4, ∀ i, xor (a i) (bits 4 3 i) = decide (j.val = (i).val) := by
  have H (x : ℕ) (hx : x ∈ ([2, 1, 7, 11] : List ℕ)) :
      ∃ j : Fin 4, ∀ i : Fin 4, xor (bits 4 x i) (bits 4 3 i) = decide (j.val = (i).val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
  simpa only [Charts_recode] using H (addressCode a) (List.contains_iff_mem.mp h)

theorem shape8 (a : Cube 8) (h : ([228, 231, 225, 237] : List ℕ).contains (addressCode a)) :
    ∃ j : Fin 4, ∀ i, xor (a i) (bits 8 229 i) = decide (j.val = (i).val) := by
  have H (x : ℕ) (hx : x ∈ ([228, 231, 225, 237] : List ℕ)) :
      ∃ j : Fin 4, ∀ i : Fin 8, xor (bits 8 x i) (bits 8 229 i) = decide (j.val = (i).val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
  simpa only [Charts_recode] using H (addressCode a) (List.contains_iff_mem.mp h)

theorem shape12 (a : Cube 12) (h : ([137, 73, 193, 205] : List ℕ).contains (addressCode a)) :
    ∃ j : Fin 4, ∀ i, xor (a i) (bits 12 201 i) = decide (j.val = (perm12 i).val) := by
  have H (x : ℕ) (hx : x ∈ ([137, 73, 193, 205] : List ℕ)) :
      ∃ j : Fin 4, ∀ i : Fin 12, xor (bits 12 x i) (bits 12 201 i) = decide (j.val = (perm12 i).val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide +kernel
  simpa only [Charts_recode] using H (addressCode a) (List.contains_iff_mem.mp h)
end Hypercube.Alignment

end
section


namespace Hypercube.Fibres



set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_joinBlocks {p : ℕ → Bool} {d a : ℕ}
    (l : Hypercube.Marked.checkBlock p d a = true)
    (r : Hypercube.Marked.checkBlock p d (a+2^d) = true) :
    Hypercube.Marked.checkBlock p (d+1) a = true :=
  Bool.and_eq_true_iff.mpr ⟨l,r⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def initial12 : ℕ → ℕ := rawLabel [129, 201, 297, 390, 673, 785, 931, 1059, 1060, 1120, 1212, 1233, 1243, 1286, 1314, 1610, 1638, 1793, 1865, 1923, 2091, 2121, 2216, 2233, 2339, 2349, 2405, 2432, 2569, 2626, 2659, 2665, 2704, 2818, 2931, 2948, 3269, 3340, 3348, 3375, 3469, 3595, 3666, 3671, 3711, 3722, 3736, 3741, 3784, 3855, 3869, 3953, 3977, 4007, 4053] [1031, 1035, 1097, 1185, 1601, 2051, 2052, 2056, 2069, 2145, 2181, 2369, 2565, 3073, 3091, 3101, 3138, 3202, 3208, 3221, 3232, 3297, 3335, 3353, 3369, 3392, 3600, 3619, 3625, 3653, 3665, 3713, 3843] [17, 1040, 1283, 1345, 1409, 2064, 3125, 3129, 3633] [0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def helpers12 (x : ℕ) : Bool := ([137, 73, 193, 205] : List ℕ).contains x

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem root12_one : initial12 201 = 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12O_1 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x21201819201f0d0e1c1d1b1c001e0e012c2b2b2a2722280f2d2c2c2b26232700) (.leaf 0x242121202500220f25222221262323222b2a2a29282329102c2b2b2a27242823)) (.fork (.leaf 0x2e2d2d2c252400112f2e2e2d262513142d2c2c2b282329102e2d2d2c27242815) (.leaf 0x2d2c2c2b262523122e2d2d2c272624232c2b2b2a29242a002d2c2c2b28252924))) (.fork (.fork (.leaf 0x22211700212018052322001d222119002d2c2c2b282329002e2d2d2c27242801) (.leaf 0x252224212627252626232522272826272c2b2b2a29282a272d2c2c2b28292928)) (.fork (.leaf 0x2f2e2e2d2c2d2b2c302f2f2e2d2e2c2d32333132313230313334323332333132) (.leaf 0x2e2f2d2e2d2e2c2d2f302e2f2e2f2d2e33343233323331323435333433343233)))) (.fork
(.fork (.fork (.leaf 0x2221011a2120000f23221c1d22210f002d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x252200212623232226232322272424232c2b2b2a2b2a2a292d2c2c2b2c2b2b2a)) (.fork (.leaf 0x2f2e2e2d26251314302f2f2e272600152e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x2e2d2d2c272624232f2e2e2d282725242d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b))) (.fork (.fork (.leaf 0x2322001b2221191a24231d1e23221c1d30312f302f302e2f3132303130312f30) (.leaf 0x2c2b2b2a2d2c2c2b2d2c2c2b2e2d2d2c2f302e2f2e2f2d2e30312f302f302e2f)) (.fork (.leaf 0x302f2f2e2b2c2a2b3130302f2c2d2b2c3132303130312f303233313231323031) (.leaf 0x2f2e2e2d2e2d2d2c302f2f2e2f2e2e2d32333132313230313334323332333132))))) (.fork
(.fork (.fork (.fork (.leaf 0x242325242320242100222423222123003130302f282529243231313029282a29) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332)) (.fork (.leaf 0x2f2e2e2d26252722302f2f2e27262823302f2f2e29262a003130302f2a292b2a) (.leaf 0x302f2f2e3130302f3130302f323131303130302f323131303231313033323231))) (.fork (.fork (.leaf 0x2524262524002522242325242322242332333132313230313334323332333132) (.leaf 0x3231313033323231333232313433333233343233343333323435333435343433)) (.fork (.leaf 0x302f2f2e2b2c2a2b3130302f2c2d2b2c33343233323331323435333433343233) (.leaf 0x3130302f32313130323131303332323134353334333432333536343534353334)))) (.fork
(.fork (.fork (.leaf 0x25242625240025222423252423222423323131302f302e2f3332323130312f30) (.leaf 0x3231313033323231333232313433333233323231343333323433333235343433)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2e2f2d2e323131302f302e2f) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332))) (.fork (.fork (.leaf 0x262527262522262325242625242325243332323130312f303433333231323031) (.leaf 0x3332323134333332343333323534343334333332353434333534343336353534)) (.fork (.leaf 0x3130302f2a2b292a323131302b2c2a2b32333132313200313334323332333132) (.leaf 0x3231313033323231333232313433333233343233343333323435333435343433)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x22211f1e2320000f2300221d241f231e2b2a2a29262127222c2b2b2a25242623) (.leaf 0x2b222a1f2a2329002c232b002b242a232c292b2829282a272d2a2c292a292928)) (.fork (.leaf 0x2d2c2c2b262525242e2d2d2c272626252c2b2b2a270028232d2c2c2b28252724) (.leaf 0x2c2b2b2a2b262a252d2c2c2b2c272b262d2a2c292a292b282e2b2d2a2b2a2a29))) (.fork (.fork (.leaf 0x312c3023302d2f24322d312c312e302d32333132313230313334323332333132) (.leaf 0x302b2f002f2c2e27312c302b302d2f2c3132303130312f303233313231323031)) (.fork (.leaf 0x322f312e312e302d3330322f322f312e33343233323331323435333433343233) (.leaf 0x3130302f302f2f2e323131303130302f34353334333432333536343534353334)))) (.fork
(.fork (.fork (.leaf 0x2322001f2421212024232320252224212c2b2b2a2b2a2a292d2c2c2b2c2b2b2a) (.leaf 0x2a232922292428232b242a232a2529242b2a2c002a292b282c2b2b2a2b2a2a29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x2d2c2c2b2a2729262e2d2d2c2b282a272c2b2d2a2b2a2c292d2c2c2b2c2b2b2a))) (.fork (.fork (.leaf 0x302d2f2c2f2e2e2d312e302d302f2f2e3132303130312f303233313231323031) (.leaf 0x2f2c2e2b2e2d2d2c302d2f2c2f2e2e2d30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x3130302f302f2f2e323131303130302f32333132313230313334323332333132) (.leaf 0x302f2f2e2f2e2e2d3130302f302f2f2e33343233323331323435333433343233))))) (.fork
(.fork (.fork (.fork (.leaf 0x25242625242125222627272825262627302f2f2e270028233130302f00272928) (.leaf 0x302f2f2e3130302f3130302f323131303130302f323131303231313033323231)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282729282f2e2e2d28272926302f2f2e29282a29) (.leaf 0x2f2e2e2d302f2f2e302f2f2e3130302f302f2f003130302f3130302f32313130))) (.fork (.fork (.leaf 0x322d3126312e3025332e322d322f312e33343233323331323435333433343233) (.leaf 0x3130302f32313130323131303332323134353334333432333536343534353334)) (.fork (.leaf 0x332e322d322d312c342f332e332e322d34353334333432333536343534353334) (.leaf 0x323131303130302f333232313231313035363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x262527262522262327282829262727283132303130312f303233313231323031) (.leaf 0x3130302f32313130323131303332323132333132333232313334323334333332)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a2930312f302f302e2f3132303130312f30) (.leaf 0x302f2f2e3130302f3130302f3231313031323031323131303233313233323231))) (.fork (.fork (.leaf 0x312e302b302f2f2c322f312e3130302f32333132313230313334323332333132) (.leaf 0x3231313033323231333232313433333233343233343333323435333435343433)) (.fork (.leaf 0x322f312e312e302d3330322f322f312e33343233323331323435333433343233) (.leaf 0x3130302f32313130323131303332323134353334333432333536343534353334))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x100b00060f0a0c001b161a0714130d0211001207000105041a17191817160003) (.leaf 0x230c200724090d082417211225001e032401210025000e05251e221d261d1d1c)) (.fork (.leaf 0x1d161c071e110b0a1c171b101d12120d1c1b1b1a1d12000b1b1a00191c151314) (.leaf 0x241521122514000b2518221126131f00251c221b26150f0c261f231e271e1e1d))) (.fork (.fork (.leaf 0x17161605181317041e1d1b1c1f1e1a03201f1f1e212018051f001e1d201f1b00) (.leaf 0x2417230025262425252024212627252625262425262700262627252627282627)) (.fork (.leaf 0x1e171d001f1818051f1e1e1d201f1b1c33343233323331323435333433343233) (.leaf 0x2500241326272526261f25202728262734353334333432333536343534353334)))) (.fork
(.fork (.fork (.leaf 0xc08070e0b0d081c171b00151410031e171d161d181c091d1a1c1b1c191b1a) (.leaf 0x24151f1425161e092518201326171f002500201526171d00261d211c271c001b)) (.fork (.leaf 0x1e171d001f0012091d181c0f1e0f110e1f1c1e1b1e191d1a1e1b1d1c1d001c1b) (.leaf 0x2518201326171f10261921002718200f261d211c271a1e1b271e221d281d1f1c))) (.fork (.fork (.leaf 0x18151514190016051f1e1c1d201f1b1c2f302e2f2e2f2d2e30312f302f302e2f) (.leaf 0x2b2a2a292c2b2b2a2c2b2b2a2d2c2c2b2e2f2d2e2d2e2c2d2f302e2f2e2f2d2e)) (.fork (.leaf 0x1f181e1520191700201f1f1e2120001d32333132313230313334323332333132) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a33343233323331323435333433343233))))) (.fork
(.fork (.fork (.fork (.leaf 0x1512140f12110d0e1c1d1b001d1e00013231313029262a25333232312a292b2a) (.leaf 0x22192100231a000f23202221241f212033323231343333323433333235343433)) (.fork (.leaf 0x242325242520262125242625261f27223130302f2a272b26323131302b2a2c2b) (.leaf 0x2524262526212722262527262700282332313130333232313332323134333332))) (.fork (.fork (.leaf 0x16151514171200011f1e1c1d201f1b0033343233323331323435333433343233) (.leaf 0x18221526272526242123222728262734353334353434333536343536353534)) (.fork (.leaf 0x2524262526212700262527262722282334353334333432333536343534353334) (.leaf 0x2625272627282827272628272829292835363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x141113120010121121202221201f21203332323130312f303433333231323031) (.leaf 0x292828272a2929282a2929282b2a2a2934333332353434333534343336353534)) (.fork (.leaf 0x25242625261127222625272627002823323131302f302e2f3332323130312f30) (.leaf 0x2827272629282827292828272a29292833323231343333323433333235343433))) (.fork (.fork (.leaf 0x1700001318111300222123222120222134333332313230313534343332333132) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a35343433363535343635353437363635)) (.fork (.leaf 0x2625272627222823272628272823292433343233323331323435333433343233) (.leaf 0x292828272a2929282a2929282b2a2a2934353334353434333536343536353534)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x1f00200322032102201521122314220000012108230022011f1e221f241f2320) (.leaf 0x2a212920292228212b1a2a132a23292229262825282727262a27292629282827)) (.fork (.leaf 0x1e1721002310220b1f1822112400230c1d1c221b24112300001d231e251e241f) (.leaf 0x2b222a212a2329222c192b002b242a232a272926292828272b282a272a292928))) (.fork (.fork (.leaf 0x302b2f222f2c2e00312c302b302d2f2c3132303130312f303233313231323031) (.leaf 0x2f2a2e212e2b2d26302b2f2a2f2c2e2b30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x312a3029302b2f2a322b312a312c302b34353334333432333536343534353334) (.leaf 0x30292f282f2a2e2931003029302b2f2a35363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x220d2100230e2209231622132415230a2318221724192300241f232025202421) (.leaf 0x29242823282527242a2529242926282528252724272626252926282528272726)) (.fork (.leaf 0x2318220d240f230c2419231225102400241d231c251a241b251e241f261f2520) (.leaf 0x2a252924292628252b262a252a27292629262825282727262a27292629282827))) (.fork (.fork (.leaf 0x2f2c2e2b2e2d2d2c302d2f2c2f2e2e2d30312f302f302e2f3132303130312f30) (.leaf 0x2e2b2d2a2d2c2c2b2f2c2e2b2e2d2d2c2f302e2f2e2f002e30312f302f302e2f)) (.fork (.leaf 0x302b2f2a2f2c2e2b312c302b302d2f2c33343233323331323435333433343233) (.leaf 0x2f2a2e292e2b2d2a302b2f2a2f2c2e2b34353334333432333536343534353334))))) (.fork
(.fork (.fork (.fork (.leaf 0x201321142300220f27282829262727283130302f280129003231313029282a29) (.leaf 0x2b222a212a2329222c292b2a2b282a2932313130333232313332323134333332)) (.fork (.leaf 0x222423242125222829292a27282829302f2f2e29282a273130302f2a292b2a) (.leaf 0x2c252b242b242a232d2a2c2b2c292b2a3130302f323131303231313033323231))) (.fork (.fork (.leaf 0x312c3023302d2f24322d312c312e302d34353334333432333536343534353334) (.leaf 0x302b2f002f2c2e27312c302b302d2f2c35363435343533343637353635363435)) (.fork (.leaf 0x322b3128312c3029332c322b322d312c35363435343533343637353635363435) (.leaf 0x312a3027302b2f28322b312c312c302b36373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x23002213240f23122829292a2728282932333132313230313334323332333132) (.leaf 0x2a2729262b282a272b2a2a2b2c292b2a33343233343333323435333435343433)) (.fork (.leaf 0x2423252425002623292a2a2b2829292a3132303130312f303233313231323031) (.leaf 0x2b262a252a2729262c2b2b2c2b2a2a2b32333132333232313334323334333332))) (.fork (.fork (.leaf 0x302d2f2a2f2e2e2b312e302d302f2f2e33343233323331323435333433343233) (.leaf 0x2f2c2e292e2d2d2a302d2f2c2f2e2e2d34353334353434333536343536353534)) (.fork (.leaf 0x312c3029302d2f2a322d312c312e302d34353334333432333536343534353334) (.leaf 0x302b2f002f2c2e29312c302d302d2f2c35363435343533343637353635363435))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12O_2 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x2221211a2120100f2522241d242123022d2c2c2b282329102e2d2d2c27242800) (.leaf 0x252224212600231626232522272424232c2b2b2a29242a182d2c2c2b28252924)) (.fork (.leaf 0x2f2e2e2d26250022302f2f2e272624232e2d2d2c29242a232f2e2e2d28252924) (.leaf 0x2e2d2d2c272624232f2e2e2d282725242d2c2c2b2a252b242e2d2d2c29262a25))) (.fork (.fork (.leaf 0x25232400242223062624251e252324002e2d2d2c29242a002f2e2e2d28252902) (.leaf 0x262425222728262727252623282927282d2c2c2b2a292b282e2d2d2c292a2a29)) (.fork (.leaf 0x302f2f2e2d2e2c2d3130302f2e2f2d2e33343233323331323435333433343233) (.leaf 0x2f302e2f2e2f2d2e30312f302f302e2f34353334333432333536343534353334)))) (.fork
(.fork (.fork (.leaf 0x232222202221001e26232521252224002e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x262425232724242327252624282525242d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b)) (.fork (.leaf 0x302f2f2e272624233130302f282725242f2e2e2d2e2d2d2c302f2f2e2f2e2e2d) (.leaf 0x2f2e2e2d28272524302f2f2e292826252e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c))) (.fork (.fork (.leaf 0x262325212522242027242622262325213132303130312f303233313231323031) (.leaf 0x2d2c2c2b2e2d2d2c2e2d2d2c2f2e2e2d30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d32333132313230313334323332333132) (.leaf 0x302f2f2e2f2e2e2d3130302f302f2f2e33343233323331323435333433343233))))) (.fork
(.fork (.fork (.fork (.leaf 0x252426252423252226232524252224003231313029262a25333232312a292b2a) (.leaf 0x3231313033323231333232313433333233323231343333323433333235343433)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2a272b26323131302b2a2c2b) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332))) (.fork (.fork (.leaf 0x2625272625242623272526252624252433343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x262527262524262327252625262425243332323130312f303433333231323031) (.leaf 0x3332323134333332343333323534343334333332353434333534343336353534)) (.fork (.leaf 0x3130302f282729243231313029282a25323131302f302e2f3332323130312f30) (.leaf 0x3231313033323231333232313433333233323231343333323433333235343433))) (.fork (.fork (.leaf 0x2726282726252724282627262725262534333332313230313534343332333132) (.leaf 0x3433333235343433353434333635353435343433363535343635353437363635)) (.fork (.leaf 0x323131302b2c2a2b333232312c2d2b2c33343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x2322221f24210010262325202522241f2c2b2b2a272428232d2c2c2b26252724) (.leaf 0x2c232b222b242a002d242c232c252b242d2a2c292a292b282e2b2d2a2b2a2a29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b282529242e2d2d2c29262825) (.leaf 0x2d2c2c2b2c272b262e2d2d2c2d282c272e2b2d2a2b2a2c292f2c2e2b2c2b2b2a))) (.fork (.fork (.leaf 0x322d3124312e3025332e322d322f312e33343233323331323435333433343233) (.leaf 0x312c3025302d2f28322d312c312e302d32333132313230313334323332333132)) (.fork (.leaf 0x3330322f322f312e343133303330322f34353334333432333536343534353334) (.leaf 0x323131303130302f333232313231313035363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x252424232523232227252624262425232d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x2b252a242a2529242c262b252b262a252c2b2d2a2b2a2c292d2c2c2b2c2b2b2a)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e292828272e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x2e2d2d2c2b282a272f2e2e2d2c292b282d2c2e2b2c2b2d2a2e2d2d2c2d2c2c2b))) (.fork (.fork (.leaf 0x312e302d302f2f2e322f312e3130302f32333132313230313334323332333132) (.leaf 0x302d2f2c2f2e2e2d312e302d302f2f2e3132303130312f303233313231323031)) (.fork (.leaf 0x323131303130302f333232313231313033343233323331323435333433343233) (.leaf 0x3130302f302f2f2e323131303130302f34353334333432333536343534353334))))) (.fork
(.fork (.fork (.fork (.leaf 0x262527262524262327282829262727283130302f282529243231313029282a29) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a29302f2f2e29282a273130302f2a292b2a) (.leaf 0x302f2f2e3130302f3130302f323131303130302f323131303231313033323231))) (.fork (.fork (.leaf 0x332e3227322f3126342f332e3330322f34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435)) (.fork (.leaf 0x342f332e332e322d3530342f342f332e35363435343533343637353635363435) (.leaf 0x3332323132313130343333323332323136373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x27262827262527242829292a2728282932333132313230313334323332333132) (.leaf 0x3231313033323231333232313433333233343233343333323435333435343433)) (.fork (.leaf 0x302f2f2e292828273130302f2a292b2a3132303130312f303233313231323031) (.leaf 0x3130302f32313130323131303332323132333132333232313334323334333332))) (.fork (.fork (.leaf 0x322f312c3130302d3330322f3231313033343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)) (.fork (.leaf 0x3330322f322f312e343133303330322f34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x211b001720121c00241c231b23192203221c211b000b1d0a251d241c241a2308) (.leaf 0x241c231625132215251d241c26002316251d24002600230b261f251e271e241d)) (.fork (.leaf 0x2322211822211b1a2523241f2422231e24242223232300222625252425242423) (.leaf 0x2523221d2622001b2624251e2723240026252524272424232726262528252524))) (.fork (.fork (.leaf 0x24222306232122052523241d242223042523241f242223092624251e25232400) (.leaf 0x2523240026272526262425222728262726272526272826272728262728292728)) (.fork (.leaf 0x2523240024222306262425202523241f34353334333432333536343534353334) (.leaf 0x2624251e27282627272526212829272835363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x2420231e231e221d2523242224222321252124202420231e2624252325232422) (.leaf 0x2523242226222321262425232723242226222521272124002725262428242523)) (.fork (.leaf 0x252124002400231b262425232523242226252524252424232726262526252524) (.leaf 0x2624252327232422272526242824252327262625282525242827272629262625))) (.fork (.fork (.leaf 0x2521241f24002306262425232523242230312f302f302e2f3132303130312f30) (.leaf 0x2c2b2b2a2d2c2c2b2d2c2c2b2e2d2d2c2f302e2f2e2f2d2e30312f302f302e2f)) (.fork (.leaf 0x2622251e25212400272526242624252333343233323331323435333433343233) (.leaf 0x2b2a2a292c2b2b2a2c2b2b2a2d2c2c2b34353334333432333536343534353334))))) (.fork
(.fork (.fork (.fork (.leaf 0x221c211821131d0f231e2200221f0002333232312a272b26343333322b2a2c2b) (.leaf 0x251d2400241c231b262125222520242134333332353434333534343336353534)) (.fork (.leaf 0x25242625262327222625272627242823323131302b282c27333232312c2b2d2c) (.leaf 0x2625272627242823272628272825292433323231343333323433333235343433))) (.fork (.fork (.leaf 0x2423221a232200022524231e2423220034353334333432333536343534353334) (.leaf 0x2624251b27282627272526232829272835363435363535343637353637363635)) (.fork (.leaf 0x2625272627232800272628272824292435363435343533343637353635363435) (.leaf 0x272628272829292828272928292a2a2936373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x2521241f2420231e262425232523242234333332313230313534343332333132) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a35343433363535343635353437363635)) (.fork (.leaf 0x262527262724282327262827282529243332323130312f303433333231323031) (.leaf 0x292828272a2929282a2929282b2a2a2934333332353434333534343336353534))) (.fork (.fork (.leaf 0x2622252025212400272526242624252335343433323331323635353433343233) (.leaf 0x2b2a2a292c2b2b2a2c2b2b2a2d2c2c2b36353534373636353736363538373736)) (.fork (.leaf 0x27262827282429242827292829252a2534353334333432333536343534353334) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a35363435363535343637353637363635)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x24002318230d220c251d241c241a2300251d241c2400230b261f252025202421) (.leaf 0x2b242a232a2329222c252b242b242a232a272926292828272b282a272a292928)) (.fork (.leaf 0x252324002422231b262425202523241f26252524252424232726262526252524) (.leaf 0x2c252b242b242a232d262c252c252b242b282a272a2929282c292b282b2a2a29))) (.fork (.fork (.leaf 0x312c3023302d2f00322d312c312e302d32333132313230313334323332333132) (.leaf 0x302b2f242f2c2e27312c302b302d2f2c3132303130312f303233313231323031)) (.fork (.leaf 0x322b312a312c302b332c322b322d312c35363435343533343637353635363435) (.leaf 0x312a3029302b2f2a322b312a312c302b36373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x2523242224222321262425232523242226222521252124002725262426242523) (.leaf 0x2a252924292628252b262a252a27292629262825282727262a27292629282827)) (.fork (.leaf 0x2624252325232422272526242624252327262625262525242827272627262625) (.leaf 0x2b262a252a2729262c272b262b282a272a272926292828272b282a272a292928))) (.fork (.fork (.leaf 0x302d2f2c2f2e2e2d312e302d302f2f2e3132303130312f303233313231323031) (.leaf 0x2f2c2e2b2e2d2d2c302d2f2c2f2e2e2d30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x312c302b302d2f2c322d312c312e302d34353334333432333536343534353334) (.leaf 0x302b2f2a2f2c2e2b312c302b302d2f2c35363435343533343637353635363435))))) (.fork
(.fork (.fork (.fork (.leaf 0x251b241a240023102829292a272828293231313029132a00333232312a292b2a) (.leaf 0x2c252b242b242a232d2a2c2b2c292b2a33323231343333323433333235343433)) (.fork (.leaf 0x2625252425242623292a2a2b2829292a3130302f2a292b28323131302b2a2c2b) (.leaf 0x2d262c252c252b242e2b2d2c2d2a2c2b32313130333232313332323134333332))) (.fork (.fork (.leaf 0x322d3124312e3025332e322d322f312e35363435343533343637353635363435) (.leaf 0x312c3025302d2f28322d312c312e302d36373536353634353738363736373536)) (.fork (.leaf 0x332c3229322d312a342d332c332e322d36373536353634353738363736373536) (.leaf 0x322b3128312c3029332c322d322d312c37383637363735363839373837383637)))) (.fork
(.fork (.fork (.leaf 0x2624252325232422292a2a2b2829292a33343233323331323435333433343233) (.leaf 0x2b282a272c292b282c2b2b2c2d2a2c2b34353334353434333536343536353534)) (.fork (.leaf 0x27262625262527242a2b2b2c292a2a2b32333132313230313334323332333132) (.leaf 0x2c272b262b282a272d2c2c2d2c2b2b2c33343233343333323435333435343433))) (.fork (.fork (.leaf 0x312e302b302f2f2c322f312e3130302f34353334333432333536343534353334) (.leaf 0x302d2f2a2f2e2e2b312e302d302f2f2e35363435363535343637353637363635)) (.fork (.leaf 0x322d312a312e302b332e322d322f312e35363435343533343637353635363435) (.leaf 0x312c3029302d2f2a322d312e312e302d36373536353634353738363736373536))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12O_3 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x2221211a2120200f2522241d242123062d2c2c2b282329102e2d2d2c27242800) (.leaf 0x252224212618231726232522272424232c2b2b2a29242a182d2c2c2b28252924)) (.fork (.leaf 0x2f2e2e2d26252122302f2f2e272624232e2d2d2c29242a232f2e2e2d28252924) (.leaf 0x2e2d2d2c272624232f2e2e2d282725242d2c2c2b2a252b242e2d2d2c29262a25))) (.fork (.fork (.leaf 0x2523240d242223072624251e252324002e2d2d2c29242a002f2e2e2d28252903) (.leaf 0x262425222728262727252623282927282d2c2c2b2a292b282e2d2d2c292a2a29)) (.fork (.leaf 0x302f2f2e2d2e2c2d3130302f2e2f2d2e33343233323331323435333433343233) (.leaf 0x2f302e2f2e2f2d2e30312f302f302e2f34353334333432333536343534353334)))) (.fork
(.fork (.fork (.leaf 0x232222202221211f26232521252224202e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x262425232724242327252624282525242d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b)) (.fork (.leaf 0x302f2f2e272624233130302f282725242f2e2e2d2e2d2d2c302f2f2e2f2e2e2d) (.leaf 0x2f2e2e2d28272524302f2f2e292826252e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c))) (.fork (.fork (.leaf 0x262325212522242027242622262325213132303130312f303233313231323031) (.leaf 0x2d2c2c2b2e2d2d2c2e2d2d2c2f2e2e2d30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d32333132313230313334323332333132) (.leaf 0x302f2f2e2f2e2e2d3130302f302f2f2e33343233323331323435333433343233))))) (.fork
(.fork (.fork (.fork (.leaf 0x2524262524232522262325242522240f3231313029262a25333232312a292b2a) (.leaf 0x3231313033323231333232313433333233323231343333323433333235343433)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2a272b26323131302b2a2c2b) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332))) (.fork (.fork (.leaf 0x2625272625242623272526252624252433343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x262527262524262327252625262425243332323130312f303433333231323031) (.leaf 0x3332323134333332343333323534343334333332353434333534343336353534)) (.fork (.leaf 0x3130302f282729243231313029282a25323131302f302e2f3332323130312f30) (.leaf 0x3231313033323231333232313433333233323231343333323433333235343433))) (.fork (.fork (.leaf 0x2726282726252724282627262725262534333332313230313534343332333132) (.leaf 0x3433333235343433353434333635353435343433363535343635353437363635)) (.fork (.leaf 0x323131302b2c2a2b333232312c2d2b2c33343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x2322221f24212111262325202522241f2c2b2b2a272428232d2c2c2b26252724) (.leaf 0x2c232b222b242a182d242c232c252b242d2a2c292a292b282e2b2d2a2b2a2a29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b282529242e2d2d2c29262825) (.leaf 0x2d2c2c2b2c272b262e2d2d2c2d282c272e2b2d2a2b2a2c292f2c2e2b2c2b2b2a))) (.fork (.fork (.leaf 0x322d3124312e3025332e322d322f312e33343233323331323435333433343233) (.leaf 0x312c3025302d2f28322d312c312e302d32333132313230313334323332333132)) (.fork (.leaf 0x3330322f322f312e343133303330322f34353334333432333536343534353334) (.leaf 0x323131303130302f333232313231313035363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x252424232523232227252624262425232d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x2b252a242a2529242c262b252b262a252c2b2d2a2b2a2c292d2c2c2b2c2b2b2a)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e292828272e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x2e2d2d2c2b282a272f2e2e2d2c292b282d2c2e2b2c2b2d2a2e2d2d2c2d2c2c2b))) (.fork (.fork (.leaf 0x312e302d302f2f2e322f312e3130302f32333132313230313334323332333132) (.leaf 0x302d2f2c2f2e2e2d312e302d302f2f2e3132303130312f303233313231323031)) (.fork (.leaf 0x323131303130302f333232313231313033343233323331323435333433343233) (.leaf 0x3130302f302f2f2e323131303130302f34353334333432333536343534353334))))) (.fork
(.fork (.fork (.fork (.leaf 0x262527262524262327282829262727283130302f282529243231313029282a29) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a29302f2f2e29282a273130302f2a292b2a) (.leaf 0x302f2f2e3130302f3130302f323131303130302f323131303231313033323231))) (.fork (.fork (.leaf 0x332e3227322f3126342f332e3330322f34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435)) (.fork (.leaf 0x342f332e332e322d3530342f342f332e35363435343533343637353635363435) (.leaf 0x3332323132313130343333323332323136373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x27262827262527242829292a2728282932333132313230313334323332333132) (.leaf 0x3231313033323231333232313433333233343233343333323435333435343433)) (.fork (.leaf 0x302f2f2e292828273130302f2a292b2a3132303130312f303233313231323031) (.leaf 0x3130302f32313130323131303332323132333132333232313334323334333332))) (.fork (.fork (.leaf 0x322f312c3130302d3330322f3231313033343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)) (.fork (.leaf 0x3330322f322f312e343133303330322f34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x211b201820121f09241c231b23192207221c211b000c1e0a251d241c241a2308) (.leaf 0x241c231925142215251d241c26182317251d241a2600230f261f251e271e241d)) (.fork (.leaf 0x232221192221201a2523241f2422231e24242223232321222625252425242423) (.leaf 0x2523221d2622211c2624251e2723241d26252524272424232726262528252524))) (.fork (.fork (.leaf 0x2422230c232122082523241d242223062523241f242223092624251e25232400) (.leaf 0x2523241a26272526262425222728262726272526272826272728262728292728)) (.fork (.leaf 0x2523240024222309262425202523241f34353334333432333536343534353334) (.leaf 0x2624251e27282627272526212829272835363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x2420231e231f221d2523242224222321252124202420231f2624252325232422) (.leaf 0x2523242226222321262425232723242226222521272124202725262428242523)) (.fork (.leaf 0x2521241d2420231c262425232523242226252524252424232726262526252524) (.leaf 0x2624252327232422272526242824252327262625282525242827272629262625))) (.fork (.fork (.leaf 0x2521241f2420230c262425232523242230312f302f302e2f3132303130312f30) (.leaf 0x2c2b2b2a2d2c2c2b2d2c2c2b2e2d2d2c2f302e2f2e2f2d2e30312f302f302e2f)) (.fork (.leaf 0x2622251e25212400272526242624252333343233323331323435333433343233) (.leaf 0x2b2a2a292c2b2b2a2c2b2b2a2d2c2c2b34353334333432333536343534353334))))) (.fork
(.fork (.fork (.fork (.leaf 0x221c21192113200f231e221a221f210e333232312a272b26343333322b2a2c2b) (.leaf 0x251d241a241c231b262125222520242134333332353434333534343336353534)) (.fork (.leaf 0x25242625262327222625272627242823323131302b282c27333232312c2b2d2c) (.leaf 0x2625272627242823272628272825292433323231343333323433333235343433))) (.fork (.fork (.leaf 0x2423221a2322210c2524231e2423220d34353334333432333536343534353334) (.leaf 0x2624251b27282627272526232829272835363435363535343637353637363635)) (.fork (.leaf 0x2625272627232800272628272824292435363435343533343637353635363435) (.leaf 0x272628272829292828272928292a2a2936373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x2521241f2420231e262425232523242234333332313230313534343332333132) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a35343433363535343635353437363635)) (.fork (.leaf 0x262527262724282327262827282529243332323130312f303433333231323031) (.leaf 0x292828272a2929282a2929282b2a2a2934333332353434333534343336353534))) (.fork (.fork (.leaf 0x262225202521240d272526242624252335343433323331323635353433343233) (.leaf 0x2b2a2a292c2b2b2a2c2b2b2a2d2c2c2b36353534373636353736363538373736)) (.fork (.leaf 0x27262827282429242827292829252a2534353334333432333536343534353334) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a35363435363535343637353637363635)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x241a231923112210251d241c241a2311251d241c2400230f261f252025202421) (.leaf 0x2b242a232a2329222c252b242b242a232a272926292828272b282a272a292928)) (.fork (.leaf 0x2523241a2422231b262425202523241f26252524252424232726262526252524) (.leaf 0x2c252b242b242a232d262c252c252b242b282a272a2929282c292b282b2a2a29))) (.fork (.fork (.leaf 0x312c3023302d2f11322d312c312e302d32333132313230313334323332333132) (.leaf 0x302b2f242f2c2e27312c302b302d2f2c3132303130312f303233313231323031)) (.fork (.leaf 0x322b312a312c302b332c322b322d312c35363435343533343637353635363435) (.leaf 0x312a3029302b2f2a322b312a312c302b36373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x2523242224222321262425232523242226222521252124202725262426242523) (.leaf 0x2a252924292628252b262a252a27292629262825282727262a27292629282827)) (.fork (.leaf 0x2624252325232422272526242624252327262625262525242827272627262625) (.leaf 0x2b262a252a2729262c272b262b282a272a272926292828272b282a272a292928))) (.fork (.fork (.leaf 0x302d2f2c2f2e2e2d312e302d302f2f2e3132303130312f303233313231323031) (.leaf 0x2f2c2e2b2e2d2d2c302d2f2c2f2e2e2d30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x312c302b302d2f2c322d312c312e302d34353334333432333536343534353334) (.leaf 0x302b2f2a2f2c2e2b312c302b302d2f2c35363435343533343637353635363435))))) (.fork
(.fork (.fork (.fork (.leaf 0x251b241a241223112829292a272828293231313029132a12333232312a292b2a) (.leaf 0x2c252b242b242a232d2a2c2b2c292b2a33323231343333323433333235343433)) (.fork (.leaf 0x2625252425242623292a2a2b2829292a3130302f2a292b28323131302b2a2c2b) (.leaf 0x2d262c252c252b242e2b2d2c2d2a2c2b32313130333232313332323134333332))) (.fork (.fork (.leaf 0x322d3124312e3025332e322d322f312e35363435343533343637353635363435) (.leaf 0x312c3025302d2f28322d312c312e302d36373536353634353738363736373536)) (.fork (.leaf 0x332c3229322d312a342d332c332e322d36373536353634353738363736373536) (.leaf 0x322b3128312c3029332c322d322d312c37383637363735363839373837383637)))) (.fork
(.fork (.fork (.leaf 0x2624252325232422292a2a2b2829292a33343233323331323435333433343233) (.leaf 0x2b282a272c292b282c2b2b2c2d2a2c2b34353334353434333536343536353534)) (.fork (.leaf 0x27262625262527242a2b2b2c292a2a2b32333132313230313334323332333132) (.leaf 0x2c272b262b282a272d2c2c2d2c2b2b2c33343233343333323435333435343433))) (.fork (.fork (.leaf 0x312e302b302f2f2c322f312e3130302f34353334333432333536343534353334) (.leaf 0x302d2f2a2f2e2e2b312e302d302f2f2e35363435363535343637353637363635)) (.fork (.leaf 0x322d312a312e302b332e322d322f312e35363435343533343637353635363435) (.leaf 0x312c3029302d2f2a322d312e312e302d36373536353634353738363736373536))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12O_4 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x2221211a2120200f2522241d242123062d2c2c2b282329102e2d2d2c27242800) (.leaf 0x252224212618231726232522272424232c2b2b2a29242a182d2c2c2b28252924)) (.fork (.leaf 0x2f2e2e2d26252122302f2f2e272624232e2d2d2c29242a232f2e2e2d28252924) (.leaf 0x2e2d2d2c272624232f2e2e2d282725242d2c2c2b2a252b242e2d2d2c29262a25))) (.fork (.fork (.leaf 0x2523240d242223072624251e252324052e2d2d2c29242a052f2e2e2d28252904) (.leaf 0x262425222728262727252623282927282d2c2c2b2a292b282e2d2d2c292a2a29)) (.fork (.leaf 0x302f2f2e2d2e2c2d3130302f2e2f2d2e33343233323331323435333433343233) (.leaf 0x2f302e2f2e2f2d2e30312f302f302e2f34353334333432333536343534353334)))) (.fork
(.fork (.fork (.leaf 0x232222202221211f26232521252224202e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x262425232724242327252624282525242d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b)) (.fork (.leaf 0x302f2f2e272624233130302f282725242f2e2e2d2e2d2d2c302f2f2e2f2e2e2d) (.leaf 0x2f2e2e2d28272524302f2f2e292826252e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c))) (.fork (.fork (.leaf 0x262325212522242027242622262325213132303130312f303233313231323031) (.leaf 0x2d2c2c2b2e2d2d2c2e2d2d2c2f2e2e2d30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d32333132313230313334323332333132) (.leaf 0x302f2f2e2f2e2e2d3130302f302f2f2e33343233323331323435333433343233))))) (.fork
(.fork (.fork (.fork (.leaf 0x2524262524232522262325242522240f3231313029262a25333232312a292b2a) (.leaf 0x3231313033323231333232313433333233323231343333323433333235343433)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2a272b26323131302b2a2c2b) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332))) (.fork (.fork (.leaf 0x2625272625242623272526252624252433343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x262527262524262327252625262425243332323130312f303433333231323031) (.leaf 0x3332323134333332343333323534343334333332353434333534343336353534)) (.fork (.leaf 0x3130302f282729243231313029282a25323131302f302e2f3332323130312f30) (.leaf 0x3231313033323231333232313433333233323231343333323433333235343433))) (.fork (.fork (.leaf 0x2726282726252724282627262725262534333332313230313534343332333132) (.leaf 0x3433333235343433353434333635353435343433363535343635353437363635)) (.fork (.leaf 0x323131302b2c2a2b333232312c2d2b2c33343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x2322221f24212111262325202522241f2c2b2b2a272428232d2c2c2b26252724) (.leaf 0x2c232b222b242a182d242c232c252b242d2a2c292a292b282e2b2d2a2b2a2a29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b282529242e2d2d2c29262825) (.leaf 0x2d2c2c2b2c272b262e2d2d2c2d282c272e2b2d2a2b2a2c292f2c2e2b2c2b2b2a))) (.fork (.fork (.leaf 0x322d3124312e3025332e322d322f312e33343233323331323435333433343233) (.leaf 0x312c3025302d2f28322d312c312e302d32333132313230313334323332333132)) (.fork (.leaf 0x3330322f322f312e343133303330322f34353334333432333536343534353334) (.leaf 0x323131303130302f333232313231313035363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x252424232523232227252624262425232d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x2b252a242a2529242c262b252b262a252c2b2d2a2b2a2c292d2c2c2b2c2b2b2a)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e292828272e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x2e2d2d2c2b282a272f2e2e2d2c292b282d2c2e2b2c2b2d2a2e2d2d2c2d2c2c2b))) (.fork (.fork (.leaf 0x312e302d302f2f2e322f312e3130302f32333132313230313334323332333132) (.leaf 0x302d2f2c2f2e2e2d312e302d302f2f2e3132303130312f303233313231323031)) (.fork (.leaf 0x323131303130302f333232313231313033343233323331323435333433343233) (.leaf 0x3130302f302f2f2e323131303130302f34353334333432333536343534353334))))) (.fork
(.fork (.fork (.fork (.leaf 0x262527262524262327282829262727283130302f282529243231313029282a29) (.leaf 0x3130302f32313130323131303332323132313130333232313332323134333332)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a29302f2f2e29282a273130302f2a292b2a) (.leaf 0x302f2f2e3130302f3130302f323131303130302f323131303231313033323231))) (.fork (.fork (.leaf 0x332e3227322f3126342f332e3330322f34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435)) (.fork (.leaf 0x342f332e332e322d3530342f342f332e35363435343533343637353635363435) (.leaf 0x3332323132313130343333323332323136373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x27262827262527242829292a2728282932333132313230313334323332333132) (.leaf 0x3231313033323231333232313433333233343233343333323435333435343433)) (.fork (.leaf 0x302f2f2e292828273130302f2a292b2a3132303130312f303233313231323031) (.leaf 0x3130302f32313130323131303332323132333132333232313334323334333332))) (.fork (.fork (.leaf 0x322f312c3130302d3330322f3231313033343233323331323435333433343233) (.leaf 0x3332323134333332343333323534343334353334353434333536343536353534)) (.fork (.leaf 0x3330322f322f312e343133303330322f34353334333432333536343534353334) (.leaf 0x3231313033323231333232313433333235363435343533343637353635363435))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x211b201820121f09241c231b23192207221c211b0e0d1e0a251d241c241a2308) (.leaf 0x241c231925142215251d241c26182317251d241a260e230f261f251e271e241d)) (.fork (.leaf 0x232221192221201a2523241f2422231e24242223232321222625252425242423) (.leaf 0x2523221d2622211c2624251e2723241d26252524272424232726262528252524))) (.fork (.fork (.leaf 0x2422230c232122082523241d242223062523241f242223092624251e25232405) (.leaf 0x2523241a26272526262425222728262726272526272826272728262728292728)) (.fork (.leaf 0x2523240b2422230a262425202523241f34353334333432333536343534353334) (.leaf 0x2624251e27282627272526212829272835363435343533343637353635363435)))) (.fork
(.fork (.fork (.leaf 0x2420231e231f221d2523242224222321252124202420231f2624252325232422) (.leaf 0x2523242226222321262425232723242226222521272124202725262428242523)) (.fork (.leaf 0x2521241d2420231c262425232523242226252524252424232726262526252524) (.leaf 0x2624252327232422272526242824252327262625282525242827272629262625))) (.fork (.fork (.leaf 0x2521241f2420230c262425232523242230312f302f302e2f3132303130312f30) (.leaf 0x2c2b2b2a2d2c2c2b2d2c2c2b2e2d2d2c2f302e2f2e2f2d2e30312f302f302e2f)) (.fork (.leaf 0x2622251e2521240b272526242624252333343233323331323435333433343233) (.leaf 0x2b2a2a292c2b2b2a2c2b2b2a2d2c2c2b34353334333432333536343534353334))))) (.fork
(.fork (.fork (.fork (.leaf 0x221c21192113200f231e221a221f210e333232312a272b26343333322b2a2c2b) (.leaf 0x251d241a241c231b262125222520242134333332353434333534343336353534)) (.fork (.leaf 0x25242625262327222625272627242823323131302b282c27333232312c2b2d2c) (.leaf 0x2625272627242823272628272825292433323231343333323433333235343433))) (.fork (.fork (.leaf 0x2423221a2322210c2524231e2423220d34353334333432333536343534353334) (.leaf 0x2624251b27282627272526232829272835363435363535343637353637363635)) (.fork (.leaf 0x262527262723280b272628272824292435363435343533343637353635363435) (.leaf 0x272628272829292828272928292a2a2936373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x2521241f2420231e262425232523242234333332313230313534343332333132) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a35343433363535343635353437363635)) (.fork (.leaf 0x262527262724282327262827282529243332323130312f303433333231323031) (.leaf 0x292828272a2929282a2929282b2a2a2934333332353434333534343336353534))) (.fork (.fork (.leaf 0x262225202521240d272526242624252335343433323331323635353433343233) (.leaf 0x2b2a2a292c2b2b2a2c2b2b2a2d2c2c2b36353534373636353736363538373736)) (.fork (.leaf 0x27262827282429242827292829252a2534353334333432333536343534353334) (.leaf 0x2a2929282b2a2a292b2a2a292c2b2b2a35363435363535343637353637363635)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x241a231923112210251d241c241a2311251d241c240e230f261f252025202421) (.leaf 0x2b242a232a2329222c252b242b242a232a272926292828272b282a272a292928)) (.fork (.leaf 0x2523241a2422231b262425202523241f26252524252424232726262526252524) (.leaf 0x2c252b242b242a232d262c252c252b242b282a272a2929282c292b282b2a2a29))) (.fork (.fork (.leaf 0x312c3023302d2f11322d312c312e302d32333132313230313334323332333132) (.leaf 0x302b2f242f2c2e27312c302b302d2f2c3132303130312f303233313231323031)) (.fork (.leaf 0x322b312a312c302b332c322b322d312c35363435343533343637353635363435) (.leaf 0x312a3029302b2f2a322b312a312c302b36373536353634353738363736373536)))) (.fork
(.fork (.fork (.leaf 0x2523242224222321262425232523242226222521252124202725262426242523) (.leaf 0x2a252924292628252b262a252a27292629262825282727262a27292629282827)) (.fork (.leaf 0x2624252325232422272526242624252327262625262525242827272627262625) (.leaf 0x2b262a252a2729262c272b262b282a272a272926292828272b282a272a292928))) (.fork (.fork (.leaf 0x302d2f2c2f2e2e2d312e302d302f2f2e3132303130312f303233313231323031) (.leaf 0x2f2c2e2b2e2d2d2c302d2f2c2f2e2e2d30312f302f302e2f3132303130312f30)) (.fork (.leaf 0x312c302b302d2f2c322d312c312e302d34353334333432333536343534353334) (.leaf 0x302b2f2a2f2c2e2b312c302b302d2f2c35363435343533343637353635363435))))) (.fork
(.fork (.fork (.fork (.leaf 0x251b241a241223112829292a272828293231313029132a12333232312a292b2a) (.leaf 0x2c252b242b242a232d2a2c2b2c292b2a33323231343333323433333235343433)) (.fork (.leaf 0x2625252425242623292a2a2b2829292a3130302f2a292b28323131302b2a2c2b) (.leaf 0x2d262c252c252b242e2b2d2c2d2a2c2b32313130333232313332323134333332))) (.fork (.fork (.leaf 0x322d3124312e3025332e322d322f312e35363435343533343637353635363435) (.leaf 0x312c3025302d2f28322d312c312e302d36373536353634353738363736373536)) (.fork (.leaf 0x332c3229322d312a342d332c332e322d36373536353634353738363736373536) (.leaf 0x322b3128312c3029332c322d322d312c37383637363735363839373837383637)))) (.fork
(.fork (.fork (.leaf 0x2624252325232422292a2a2b2829292a33343233323331323435333433343233) (.leaf 0x2b282a272c292b282c2b2b2c2d2a2c2b34353334353434333536343536353534)) (.fork (.leaf 0x27262625262527242a2b2b2c292a2a2b32333132313230313334323332333132) (.leaf 0x2c272b262b282a272d2c2c2d2c2b2b2c33343233343333323435333435343433))) (.fork (.fork (.leaf 0x312e302b302f2f2c322f312e3130302f34353334333432333536343534353334) (.leaf 0x302d2f2a2f2e2e2b312e302d302f2f2e35363435363535343637353637363635)) (.fork (.leaf 0x322d312a312e302b332e322d322f312e35363435343533343637353635363435) (.leaf 0x312c3029302d2f2a322d312e312e302d36373536353634353738363736373536))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_time12O (x : ℕ) : ℕ → ℕ
  | 1 => FibreLabels12_t12O_1.get x
  | 2 => FibreLabels12_t12O_2.get x
  | 3 => FibreLabels12_t12O_3.get x
  | 4 => FibreLabels12_t12O_4.get x
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_0 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_1 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_2 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 128 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_3 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 192 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_4 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_5 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 320 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_6 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 384 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_7 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 448 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_8 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 512 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_9 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 576 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_10 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 640 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_11 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 704 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_12 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 768 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_13 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 832 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_14 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 896 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_15 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 960 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_16 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1024 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_17 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1088 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_18 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1152 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_19 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1216 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_20 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1280 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_21 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1344 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_22 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1408 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_23 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1472 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_24 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1536 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_25 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1600 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_26 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1664 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_27 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1728 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_28 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1792 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_29 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1856 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_30 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1920 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_31 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 1984 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_32 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2048 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_33 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2112 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_34 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2176 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_35 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2240 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_36 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2304 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_37 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2368 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_38 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2432 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_39 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2496 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_40 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2560 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_41 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2624 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_42 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2688 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_43 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2752 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_44 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2816 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_45 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2880 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_46 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 2944 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_47 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3008 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_48 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3072 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_49 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3136 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_50 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_51 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3264 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_52 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3328 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_53 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3392 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_54 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3456 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_55 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3520 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_56 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3584 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_57 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3648 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_58 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3712 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_59 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3776 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_60 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3840 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_61 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3904 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_62 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 3968 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O_63 : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 6 4032 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12O : Hypercube.Marked.checkBlock (checkedRow 12 initial12 (fun _ => false) FibreLabels12_time12O) 12 0 = true :=
  (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_0 FibreLabels12_accept12O_1) (FibreLabels12_joinBlocks FibreLabels12_accept12O_2 FibreLabels12_accept12O_3)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_4 FibreLabels12_accept12O_5) (FibreLabels12_joinBlocks FibreLabels12_accept12O_6 FibreLabels12_accept12O_7))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_8 FibreLabels12_accept12O_9) (FibreLabels12_joinBlocks FibreLabels12_accept12O_10 FibreLabels12_accept12O_11)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_12 FibreLabels12_accept12O_13) (FibreLabels12_joinBlocks FibreLabels12_accept12O_14 FibreLabels12_accept12O_15)))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_16 FibreLabels12_accept12O_17) (FibreLabels12_joinBlocks FibreLabels12_accept12O_18 FibreLabels12_accept12O_19)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_20 FibreLabels12_accept12O_21) (FibreLabels12_joinBlocks FibreLabels12_accept12O_22 FibreLabels12_accept12O_23))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_24 FibreLabels12_accept12O_25) (FibreLabels12_joinBlocks FibreLabels12_accept12O_26 FibreLabels12_accept12O_27)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_28 FibreLabels12_accept12O_29) (FibreLabels12_joinBlocks FibreLabels12_accept12O_30 FibreLabels12_accept12O_31))))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_32 FibreLabels12_accept12O_33) (FibreLabels12_joinBlocks FibreLabels12_accept12O_34 FibreLabels12_accept12O_35)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_36 FibreLabels12_accept12O_37) (FibreLabels12_joinBlocks FibreLabels12_accept12O_38 FibreLabels12_accept12O_39))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_40 FibreLabels12_accept12O_41) (FibreLabels12_joinBlocks FibreLabels12_accept12O_42 FibreLabels12_accept12O_43)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_44 FibreLabels12_accept12O_45) (FibreLabels12_joinBlocks FibreLabels12_accept12O_46 FibreLabels12_accept12O_47)))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_48 FibreLabels12_accept12O_49) (FibreLabels12_joinBlocks FibreLabels12_accept12O_50 FibreLabels12_accept12O_51)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_52 FibreLabels12_accept12O_53) (FibreLabels12_joinBlocks FibreLabels12_accept12O_54 FibreLabels12_accept12O_55))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_56 FibreLabels12_accept12O_57) (FibreLabels12_joinBlocks FibreLabels12_accept12O_58 FibreLabels12_accept12O_59)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12O_60 FibreLabels12_accept12O_61) (FibreLabels12_joinBlocks FibreLabels12_accept12O_62 FibreLabels12_accept12O_63))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ordinary12 : ∀ a : Cube 12, Derives 12 (initial12 ∘ addressCode) (fun _ => False) a 4 := by
  simpa using checked_sound _ _ _ _ FibreLabels12_accept12O

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12P_1 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x21201819201f0d0e1c1d1b1c001e0e012c2b2b2a2722280f2d2c2c2b26232700) (.leaf 0x3f213c2040003b0f40223d2141233c22402a3d2941233c10412b3e2a42263d25)) (.fork (.leaf 0x2e2d2d2c252400112f2e2e2d262513142d2c2c2b282329102e2d2d2c27242815) (.leaf 0x402c3d2b41253c12412d3e2c42263d23412b3e2a42243d00422c3f2b43273e26))) (.fork (.fork (.leaf 0x22211700212018052322001d222119002d2c2c2b282329002e2d2d2c27242801) (.leaf 0x40223f2141424041412340224243414241424041424341424243414243444243)) (.fork (.leaf 0x2f2e2e2d2c2d2b2c302f2f2e2d2e2c2d47484647464745464849474847484647) (.leaf 0x412f402e424341424230412f434442434849474847484647494a484948494748)))) (.fork
(.fork (.fork (.leaf 0x2221011a2120000f23221c1d22210f002d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x4022002141233a2241233c2242243b23412b3c2a422a3b29422c3d2b432b3c2a)) (.fork (.leaf 0x2f2e2e2d26251314302f2f2e272600152e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x412d3c2c42263b23422e3d2d43273c24422c3d2b432b3c2a432d3e2c442c3d2b))) (.fork (.fork (.leaf 0x2322001b2221191a24231d1e23221c1d45464445444543444647454645464445) (.leaf 0x412b402a42434142422c412b4344424344454344434442434546444544454344)) (.fork (.leaf 0x302f2f2e2b2c2a2b3130302f2c2d2b2c46474546454644454748464746474546) (.leaf 0x4230412f43444243433142304445434447484647464745464849474847484647))))) (.fork
(.fork (.fork (.fork (.leaf 0x242325242320242100222423222123003130302f282529243231313029282a29) (.leaf 0x3e303d2f3f313c303f313e3040323d313f313e3040323d3140323f3141333e32)) (.fork (.leaf 0x2f2e2e2d26252722302f2f2e27262823302f2f2e29262a003130302f2a292b2a) (.leaf 0x3f2f3e2e40303d2f40303f2f41313e3040303f2f41313e304131403042323f31))) (.fork (.fork (.leaf 0x2524262524002522242325242322242347484647464745464849474847484647) (.leaf 0x3f313e304243414240323f31434442434849474847484647494a484948494748)) (.fork (.leaf 0x302f2f2e2b2c2a2b3130302f2c2d2b2c4849474847484647494a484948494748) (.leaf 0x40303f2f434442434131403044454344494a4849484947484a4b494a494a4849)))) (.fork
(.fork (.fork (.leaf 0x25242625240025222423252423222423323131302f302e2f3332323130312f30) (.leaf 0x3f313c3040323b3140323d3141333c3240323d3141333c3241333e3242343d33)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2e2f2d2e323131302f302e2f) (.leaf 0x40303d2f41313c3041313e3042323d3141313e3042323d3142323f3143333e32))) (.fork (.fork (.leaf 0x2625272625222623252426252423252446474546454644454748464746474546) (.leaf 0x40323f3143444243413340324445434447484647464745464849474847484647)) (.fork (.leaf 0x3130302f2a2b292a323131302b2c2a2b47484647464700464849474847484647) (.leaf 0x413140304445434442324131454644454849474847484647494a484948494748)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x22211f1e2320000f2300221d241f231e2b2a2a29262127222c2b2b2a25242623) (.leaf 0x40223d1f41233c0041233e0042243d2341293e2842283d27422a3f2943293e28)) (.fork (.leaf 0x2d2c2c2b262525242e2d2d2c272626252c2b2b2a270028232d2c2c2b28252724) (.leaf 0x412b3e2a42263d25422c3f2b43273e26422a3f2943293e28432b402a442a3f29))) (.fork (.fork (.leaf 0x482c4723472d4624492d482c482e472d49484847484747464a49494849484847) (.leaf 0x472b460046434542482c472b4744464348474746474646454948484748474746)) (.fork (.leaf 0x492f482e482e472d4a30492f492f482e4a494948494848474b4a4a494a494948) (.leaf 0x4830472f474446434931483048454744494a4849484947484a4b494a494a4849)))) (.fork
(.fork (.fork (.leaf 0x2322001f2421212024232320252224212c2b2b2a2b2a2a292d2c2c2b2c2b2b2a) (.leaf 0x41233c2242243b2342243d2343253c24422a3d0043293c28432b3e2a442a3d29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x422c3d2b43273c26432d3e2c44283d27432b3e2a442a3d29442c3f2b452b3e2a))) (.fork (.fork (.leaf 0x472d462c462e452d482e472d472f462e48474746474646454948484748474746) (.leaf 0x462c452b45444443472d462c4645454447464645464545444847474647464645)) (.fork (.leaf 0x4830472f472f462e493148304830472f49484847484747464a49494849484847) (.leaf 0x473146304645454448324731474646454849474847484647494a484948494748))))) (.fork
(.fork (.fork (.fork (.leaf 0x25242625242125222627272825262627302f2f2e270028233130302f00272928) (.leaf 0x3f2f3e2e40303d2f40303f2f41313e3040303f2f41313e304131403042323f31)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282729282f2e2e2d28272926302f2f2e29282a29) (.leaf 0x402e3f2d412f3e2e412f402e42303f2f412f400042303f2f4230412f43314030))) (.fork (.fork (.leaf 0x492d4826482e47254a2e492d492f482e4a494948494848474b4a4a494a494948) (.leaf 0x4830472f474446434931483048454744494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x4a2e492d492d482c4b2f4a2e4a2e492d4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49314830484547444a324931494648454a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x262527262522262327282829262727283132303130312f303233313231323031) (.leaf 0x40303d2f41313c3041313e3042323d3141333e3242323d3142343f3343333e32)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a2930312f302f302e2f3132303130312f30) (.leaf 0x412f3e2e42303d2f42303f2f43313e3042323f3143313e304333403244323f31))) (.fork (.fork (.leaf 0x482e472b472f462c492f482e4830472f49484847484747464a49494849484847) (.leaf 0x473146304645454448324731474646454849474847484647494a484948494748)) (.fork (.leaf 0x492f482e482e472d4a30492f492f482e4a494948494848474b4a4a494a494948) (.leaf 0x48324731474646454933483248474746494a4849484947484a4b494a494a4849))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x100b00060f0a0c001b161a0714130d0211001207000105041a17191817160003) (.leaf 0x3e0c3b073f090d083f173c12400026033f013c0040000e0540263d2541252524)) (.fork (.leaf 0x1d161c071e110b0a1c171b101d12120d1c1b1b1a1d12000b1b1a00191c151314) (.leaf 0x3f153c124014000b40183d1141132700401c3d1b41150f0c41273e2642262625))) (.fork (.fork (.leaf 0x17161605181317041e1d1b1c1f1e1a03201f1f1e212018051f001e1d201f1b00) (.leaf 0x3f173e0040413f4040203f214142404140413f40414200414142404142434142)) (.fork (.leaf 0x1e171d001f1818051f1e1e1d201f1b1c4849474847484647494a484948494748) (.leaf 0x40003f1341424041411f402042434142494a4849484947484a4b494a494a4849)))) (.fork
(.fork (.fork (.leaf 0xc08070e0b0d081c171b00151410032717261626182509261a251b2519241a) (.leaf 0x3f153a144016390940183b134117380040003b154117380041253c2442243723)) (.fork (.leaf 0x1e171d001f0012091d181c0f1e0f110e281c271b2719261a271b261c2600251b) (.leaf 0x40183b1341173a1041193c004218390f411d3c1c421a391b42263d2543253824))) (.fork (.fork (.leaf 0x18151514190016051f1e1c1d201f1b1c44454344434442434546444544454344) (.leaf 0x402a3f2941424041412b402a4243414243444243424341424445434443444243)) (.fork (.leaf 0x1f181e1520191700201f1f1e2120001d47484647464745464849474847484647) (.leaf 0x4129402842434142422a4129434442434849474847484647494a484948494748))))) (.fork
(.fork (.fork (.fork (.leaf 0x1512140f12110d0e1c1d1b001d1e00013231313029262a25333232312a292b2a) (.leaf 0x3d193c003e1a000f3e203d213f1f27203e323d313f3333323f333e3240343433)) (.fork (.leaf 0x242325242520262125242625261f27223130302f2a272b26323131302b2a2c2b) (.leaf 0x3e243d253f2127223f253e26400028233f313e304032323140323f3141333332))) (.fork (.fork (.leaf 0x16151514171200011f1e1c1d201f1b004849474847484647494a484948494748) (.leaf 0x183d15414240413f213e2242434142494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x25242625262127002625272627222823494a4849484947484a4b494a494a4849) (.leaf 0x3f253e264243414240263f27434442434a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x141113120010121121202221201f21203332323130312f303433333231323031) (.leaf 0x3e283b273f2938283f293c28402a37293f333c324034373340343d3341353634)) (.fork (.leaf 0x25242625261127222625272627002823323131302f302e2f3332323130312f30) (.leaf 0x3f273c264028392740283d274129382840323d314133383241333e3242343733))) (.fork (.fork (.leaf 0x1700001318111300222123222120222147484647464745464849474847484647) (.leaf 0x3f293e2842434142402a3f29434442434849474847484647494a484948494748)) (.fork (.leaf 0x262527262722282327262827282329244849474847484647494a484948494748) (.leaf 0x40283f27434442434129402844454344494a4849484947484a4b494a494a4849)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x1f00200322032102201521122314220000012108230022011f1e221f241f2320) (.leaf 0x3f213c2040223b21401a3d1341233c2240263d2541273a2641273e2642283b27)) (.fork (.leaf 0x1e1721002310220b1f1822112400230c1d1c221b24112300001d231e251e241f) (.leaf 0x40223d2141233c2241193e0042243d2341273e2642283b2742283f2743293c28))) (.fork (.fork (.leaf 0x472b4622462c4500482c472b472d462c48474746474646454948484748474746) (.leaf 0x462a452145424441472b462a4643454247464645464545444847474647464645)) (.fork (.leaf 0x482a4729472b462a492b482a482c472b494a4849484947484a4b494a494a4849) (.leaf 0x472946284643454248004729474446434a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x220d2100230e2209231622132415230a2818271727192600271f262026202521) (.leaf 0x40243b2341253a2441253c2442263b2541253c244226392542263d2543273a26)) (.fork (.leaf 0x2318220d240f230c2419231225102400291d281c281a271b281e271f271f2620) (.leaf 0x41253c2442263b2542263d2543273c2642263d2543273a2643273e2644283b27))) (.fork (.fork (.leaf 0x462c452b452d442c472d462c462e452d47464645464545444847474647464645) (.leaf 0x452b442a44434342462c452b4544444346454544454400434746464546454544)) (.fork (.leaf 0x472b462a462c452b482c472b472d462c4849474847484647494a484948494748) (.leaf 0x462a452945444443472b462a46454544494a4849484947484a4b494a494a4849))))) (.fork
(.fork (.fork (.fork (.leaf 0x201321142300220f27282829262727283130302f280129003231313029282a29) (.leaf 0x3e223d213f233c223f293e2a40283d293f313e3040323b3140323f3141333c32)) (.fork (.leaf 0x222423242125222829292a27282829302f2f2e29282a273130302f2a292b2a) (.leaf 0x3f253e2440243d23402a3f2b41293e2a40303f2f41313c304131403042323d31))) (.fork (.fork (.leaf 0x482c4723472d4624492d482c482e472d494a4849484947484a4b494a494a4849) (.leaf 0x472b460046434542482c472b474446434a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x492b4828482c47294a2c492b492d482c4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482a472747444643492b482c484547444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x23002213240f23122829292a2728282932333132313230313334323332333132) (.leaf 0x3f273c2640283b27402a3d2b41293c2a40343d3341333a3241353e3442343b33)) (.fork (.leaf 0x2423252425002623292a2a2b2829292a3132303130312f303233313231323031) (.leaf 0x40263d2541273c26412b3e2c422a3d2b41333e3242323b3142343f3343333c32))) (.fork (.fork (.leaf 0x472d462a462e452b482e472d472f462e4849474847484647494a484948494748) (.leaf 0x462c452945444443472d462c46454544494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x482c4729472d462a492d482c482e472d494a4849484947484a4b494a494a4849) (.leaf 0x472b460046454544482c472d474646454a4b494a494a48494b4c4a4b4a4b494a))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12P_2 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x2221211a2120100f2522241d242123022d2c2c2b282329102e2d2d2c27242800) (.leaf 0x40223d2141003c1641233e2242243d23412b3e2a42243d18422c3f2b43263e25)) (.fork (.leaf 0x2f2e2e2d26250022302f2f2e272624232e2d2d2c29242a232f2e2e2d28252924) (.leaf 0x412d3e2c42263d23422e3f2d43273e24422c3f2b43253e24432d402c44273f26))) (.fork (.fork (.leaf 0x25232400242223062624251e252324002e2d2d2c29242a002f2e2e2d28252902) (.leaf 0x4124402242434142422541234344424342434142434442434344424344454344)) (.fork (.leaf 0x302f2f2e2d2e2c2d3130302f2e2f2d2e4849474847484647494a484948494748) (.leaf 0x4230412f434442434331423044454344494a4849484947484a4b494a494a4849)))) (.fork
(.fork (.fork (.leaf 0x232222202221001e26232521252224002e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x41243c2342243b2342253d2443253c24422c3d2b432b3c2a432d3e2c442c3d2b)) (.fork (.leaf 0x302f2f2e272624233130302f282725242f2e2e2d2e2d2d2c302f2f2e2f2e2e2d) (.leaf 0x422e3d2d43273c24432f3e2e44283d25432d3e2c442c3d2b442e3f2d452d3e2c))) (.fork (.fork (.leaf 0x2623252125222420272426222623252146474546454644454748464746474546) (.leaf 0x422c412b43444243432d422c4445434445464445444543444647454645464445)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d47484647464745464849474847484647) (.leaf 0x433142304445434444324331454644454849474847484647494a484948494748))))) (.fork
(.fork (.fork (.fork (.leaf 0x252426252423252226232524252224003231313029262a25333232312a292b2a) (.leaf 0x3f313e3040323d3140323f3141333e3240323f3141333e324133403242343f33)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2a272b26323131302b2a2c2b) (.leaf 0x40303f2f41313e304131403042323f314131403042323f314232413143334032))) (.fork (.fork (.leaf 0x262527262524262327252625262425244849474847484647494a484948494748) (.leaf 0x40323f31434442434133403244454344494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d494a4849484947484a4b494a494a4849) (.leaf 0x413140304445434442324131454644454a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x262527262524262327252625262425243332323130312f303433333231323031) (.leaf 0x40323d3141333c3241333e3242343d3341333e3242343d3342343f3343353e34)) (.fork (.leaf 0x3130302f282729243231313029282a25323131302f302e2f3332323130312f30) (.leaf 0x41313e3042323d3142323f3143333e3242323f3143333e324333403244343f33))) (.fork (.fork (.leaf 0x2726282726252724282627262725262547484647464745464849474847484647) (.leaf 0x413340324445434442344133454644454849474847484647494a484948494748)) (.fork (.leaf 0x323131302b2c2a2b333232312c2d2b2c4849474847484647494a484948494748) (.leaf 0x42324131454644454333423246474546494a4849484947484a4b494a494a4849)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x2322221f24210010262325202522241f2c2b2b2a272428232d2c2c2b26252724) (.leaf 0x41233e2242243d0042243f2343253e24422a3f2943293e28432b402a442a3f29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b282529242e2d2d2c29262825) (.leaf 0x422c3f2b43273e26432d402c44283f27432b402a442a3f29442c412b452b402a))) (.fork (.fork (.leaf 0x492d4824482e47254a2e492d492f482e4a494948494848474b4a4a494a494948) (.leaf 0x482c472547444643492d482c4845474449484847484747464a49494849484847)) (.fork (.leaf 0x4a30492f492f482e4b314a304a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49314830484547444a324931494648454a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x252424232523232227252624262425232d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x42253d2443253c2443263e2544263d25432b3e2a442a3d29442c3f2b452b3e2a)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e292828272e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x432d3e2c44283d27442e3f2d45293e28442c3f2b452b3e2a452d402c462c3f2b))) (.fork (.fork (.leaf 0x482e472d472f462e492f482e4830472f49484847484747464a49494849484847) (.leaf 0x472d462c46454544482e472d4746464548474746474646454948484748474746)) (.fork (.leaf 0x493148304830472f4a324931493148304a494948494848474b4a4a494a494948) (.leaf 0x48324731474646454933483248474746494a4849484947484a4b494a494a4849))))) (.fork
(.fork (.fork (.fork (.leaf 0x262527262524262327282829262727283130302f282529243231313029282a29) (.leaf 0x40303f2f41313e304131403042323f314131403042323f314232413143334032)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a29302f2f2e29282a273130302f2a292b2a) (.leaf 0x412f402e42303f2f4230412f433140304230412f433140304331423044324131))) (.fork (.fork (.leaf 0x4a2e4927492f48264b2f4a2e4a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49314830484547444a324931494648454a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x4b2f4a2e4a2e492d4c304b2f4b2f4a2e4c4b4b4a4b4a4a494d4c4c4b4c4b4b4a) (.leaf 0x4a324931494648454b334a324a4749464b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x27262827262527242829292a2728282932333132313230313334323332333132) (.leaf 0x41313e3042323d3142323f3143333e3242343f3343333e324335403444343f33)) (.fork (.leaf 0x302f2f2e292828273130302f2a292b2a3132303130312f303233313231323031) (.leaf 0x42303f2f43313e304331403044323f314333403244323f314434413345334032))) (.fork (.fork (.leaf 0x492f482c4830472d4a30492f493148304a494948494848474b4a4a494a494948) (.leaf 0x48324731474646454933483248474746494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x4a30492f492f482e4b314a304a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49334832484747464a344933494848474a4b494a494a48494b4c4a4b4a4b494a))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x211b001720121c00241c231b23192203221c211b000b1d0a251d241c241a2308) (.leaf 0x3f1c3c1640132215401d3d1c41002616401d3d004100230b41263e2542252524)) (.fork (.leaf 0x2322211822211b1a2523241f2422231e24242223232300222625252425242423) (.leaf 0x40233d1d4122001b41243e1e4223270041253e244224242342273f2643262625))) (.fork (.fork (.leaf 0x24222306232122052523241d242223042523241f242223092624251e25232400) (.leaf 0x40233f0041424041412440224243414241424041424341424243414243444243)) (.fork (.leaf 0x2523240024222306262425202523241f494a4849484947484a4b494a494a4849) (.leaf 0x4124401e4243414242254121434442434a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x2420231e231e221d2523242224222321272126202620251e2624252325232422) (.leaf 0x40233b224122392141243c234223382241223c214221380042253d2443243723)) (.fork (.leaf 0x252124002400231b262425232523242228252724272426232726262526252524) (.leaf 0x41243c2342233a2242253d244324392342263d254325392443273e2644263825))) (.fork (.fork (.leaf 0x2521241f24002306262425232523242245464445444543444647454645464445) (.leaf 0x412b402a42434142422c412b4344424344454344434442434546444544454344)) (.fork (.leaf 0x2622251e2521240027252624262425234849474847484647494a484948494748) (.leaf 0x422a412943444243432b422a44454344494a4849484947484a4b494a494a4849))))) (.fork
(.fork (.fork (.fork (.leaf 0x221c211821131d0f231e2200221f0002333232312a272b26343333322b2a2c2b) (.leaf 0x3e1d3d003f1c231b3f213e22402027213f333e324034343340343f3341353534)) (.fork (.leaf 0x25242625262327222625272627242823323131302b282c27333232312c2b2d2c) (.leaf 0x3f253e264024282340263f274125292440323f31413333324133403242343433))) (.fork (.fork (.leaf 0x2423221a232200022524231e24232200494a4849484947484a4b494a494a4849) (.leaf 0x3f243e1b4243414240253f23434442434a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x262527262723280027262827282429244a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x40263f274344424341274028444543444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x2521241f2420231e262425232523242234333332313230313534343332333132) (.leaf 0x3f293c28402a3829402a3d29412b372a40343d334135373441353e3442363635)) (.fork (.leaf 0x262527262724282327262827282529243332323130312f303433333231323031) (.leaf 0x40283d274129392841293e28422a382941333e324234383342343f3343353734))) (.fork (.fork (.leaf 0x262225202521240027252624262425234849474847484647494a484948494748) (.leaf 0x402a3f2943444243412b402a44454344494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x27262827282429242827292829252a25494a4849484947484a4b494a494a4849) (.leaf 0x4129402844454344422a4129454644454a4b494a494a48494b4c4a4b4a4b494a)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x24002318230d220c251d241c241a2300251d241c2400230b261f252025202421) (.leaf 0x40243d2341233c2241253e2442243d2341273e2642283b2742283f2743293c28)) (.fork (.leaf 0x252324002422231b262425202523241f26252524252424232726262526252524) (.leaf 0x41253e2442243d2342263f2543253e2442283f2743293c2843294028442a3d29))) (.fork (.fork (.leaf 0x482c4723472d4600492d482c482e472d49484847484747464a49494849484847) (.leaf 0x472b462446434542482c472b4744464348474746474646454948484748474746)) (.fork (.leaf 0x492b482a482c472b4a2c492b492d482c4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482a472947444643492b482a484547444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x2523242224222321262425232523242228222721272126002725262426242523) (.leaf 0x41253c2442263b2542263d2543273c2642263d2543273a2643273e2644283b27)) (.fork (.leaf 0x2624252325232422272526242624252329262825282527242827272627262625) (.leaf 0x42263d2543273c2643273e2644283d2743273e2644283b2744283f2745293c28))) (.fork (.fork (.leaf 0x472d462c462e452d482e472d472f462e48474746474646454948484748474746) (.leaf 0x462c452b45444443472d462c4645454447464645464545444847474647464645)) (.fork (.leaf 0x482c472b472d462c492d482c482e472d494a4849484947484a4b494a494a4849) (.leaf 0x472b462a46454544482c472b474646454a4b494a494a48494b4c4a4b4a4b494a))))) (.fork
(.fork (.fork (.fork (.leaf 0x251b241a240023102829292a272828293231313029132a00333232312a292b2a) (.leaf 0x3f253e2440243d23402a3f2b41293e2a40323f3141333c324133403242343d33)) (.fork (.leaf 0x2625252425242623292a2a2b2829292a3130302f2a292b28323131302b2a2c2b) (.leaf 0x40263f2541253e24412b402c422a3f2b4131403042323d314232413143333e32))) (.fork (.fork (.leaf 0x492d4824482e47254a2e492d492f482e4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482c472547444643492d482c484547444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)) (.fork (.leaf 0x4a2c4929492d482a4b2d4a2c4a2e492d4b4c4a4b4a4b494a4c4d4b4c4b4c4a4b) (.leaf 0x492b4828484547444a2c492d494648454c4d4b4c4b4c4a4b4d4e4c4d4c4d4b4c)))) (.fork
(.fork (.fork (.leaf 0x2624252325232422292a2a2b2829292a33343233323331323435333433343233) (.leaf 0x40283d2741293c28412b3e2c422a3d2b41353e3442343b3342363f3543353c34)) (.fork (.leaf 0x27262625262527242a2b2b2c292a2a2b32333132313230313334323332333132) (.leaf 0x41273e2642283d27422c3f2d432b3e2c42343f3343333c324335403444343d33))) (.fork (.fork (.leaf 0x482e472b472f462c492f482e4830472f494a4849484947484a4b494a494a4849) (.leaf 0x472d462a46454544482e472d474646454a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x492d482a482e472b4a2e492d492f482e4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482c472947464645492d482e484747464b4c4a4b4a4b494a4c4d4b4c4b4c4a4b))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12P_3 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x2221211a2120200f2522241d242123062d2c2c2b282329102e2d2d2c27242800) (.leaf 0x40223d2141183c1741233e2242243d23412b3e2a42243d18422c3f2b43263e25)) (.fork (.leaf 0x2f2e2e2d26252122302f2f2e272624232e2d2d2c29242a232f2e2e2d28252924) (.leaf 0x412d3e2c42263d23422e3f2d43273e24422c3f2b43253e24432d402c44273f26))) (.fork (.fork (.leaf 0x2523240d242223072624251e252324002e2d2d2c29242a002f2e2e2d28252903) (.leaf 0x4124402242434142422541234344424342434142434442434344424344454344)) (.fork (.leaf 0x302f2f2e2d2e2c2d3130302f2e2f2d2e4849474847484647494a484948494748) (.leaf 0x4230412f434442434331423044454344494a4849484947484a4b494a494a4849)))) (.fork
(.fork (.fork (.leaf 0x232222202221211f26232521252224202e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x41243c2342243b2342253d2443253c24422c3d2b432b3c2a432d3e2c442c3d2b)) (.fork (.leaf 0x302f2f2e272624233130302f282725242f2e2e2d2e2d2d2c302f2f2e2f2e2e2d) (.leaf 0x422e3d2d43273c24432f3e2e44283d25432d3e2c442c3d2b442e3f2d452d3e2c))) (.fork (.fork (.leaf 0x2623252125222420272426222623252146474546454644454748464746474546) (.leaf 0x422c412b43444243432d422c4445434445464445444543444647454645464445)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d47484647464745464849474847484647) (.leaf 0x433142304445434444324331454644454849474847484647494a484948494748))))) (.fork
(.fork (.fork (.fork (.leaf 0x2524262524232522262325242522240f3231313029262a25333232312a292b2a) (.leaf 0x3f313e3040323d3140323f3141333e3240323f3141333e324133403242343f33)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2a272b26323131302b2a2c2b) (.leaf 0x40303f2f41313e304131403042323f314131403042323f314232413143334032))) (.fork (.fork (.leaf 0x262527262524262327252625262425244849474847484647494a484948494748) (.leaf 0x40323f31434442434133403244454344494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d494a4849484947484a4b494a494a4849) (.leaf 0x413140304445434442324131454644454a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x262527262524262327252625262425243332323130312f303433333231323031) (.leaf 0x40323d3141333c3241333e3242343d3341333e3242343d3342343f3343353e34)) (.fork (.leaf 0x3130302f282729243231313029282a25323131302f302e2f3332323130312f30) (.leaf 0x41313e3042323d3142323f3143333e3242323f3143333e324333403244343f33))) (.fork (.fork (.leaf 0x2726282726252724282627262725262547484647464745464849474847484647) (.leaf 0x413340324445434442344133454644454849474847484647494a484948494748)) (.fork (.leaf 0x323131302b2c2a2b333232312c2d2b2c4849474847484647494a484948494748) (.leaf 0x42324131454644454333423246474546494a4849484947484a4b494a494a4849)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x2322221f24212111262325202522241f2c2b2b2a272428232d2c2c2b26252724) (.leaf 0x41233e2242243d1842243f2343253e24422a3f2943293e28432b402a442a3f29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b282529242e2d2d2c29262825) (.leaf 0x422c3f2b43273e26432d402c44283f27432b402a442a3f29442c412b452b402a))) (.fork (.fork (.leaf 0x492d4824482e47254a2e492d492f482e4a494948494848474b4a4a494a494948) (.leaf 0x482c472547444643492d482c4845474449484847484747464a49494849484847)) (.fork (.leaf 0x4a30492f492f482e4b314a304a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49314830484547444a324931494648454a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x252424232523232227252624262425232d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x42253d2443253c2443263e2544263d25432b3e2a442a3d29442c3f2b452b3e2a)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e292828272e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x432d3e2c44283d27442e3f2d45293e28442c3f2b452b3e2a452d402c462c3f2b))) (.fork (.fork (.leaf 0x482e472d472f462e492f482e4830472f49484847484747464a49494849484847) (.leaf 0x472d462c46454544482e472d4746464548474746474646454948484748474746)) (.fork (.leaf 0x493148304830472f4a324931493148304a494948494848474b4a4a494a494948) (.leaf 0x48324731474646454933483248474746494a4849484947484a4b494a494a4849))))) (.fork
(.fork (.fork (.fork (.leaf 0x262527262524262327282829262727283130302f282529243231313029282a29) (.leaf 0x40303f2f41313e304131403042323f314131403042323f314232413143334032)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a29302f2f2e29282a273130302f2a292b2a) (.leaf 0x412f402e42303f2f4230412f433140304230412f433140304331423044324131))) (.fork (.fork (.leaf 0x4a2e4927492f48264b2f4a2e4a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49314830484547444a324931494648454a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x4b2f4a2e4a2e492d4c304b2f4b2f4a2e4c4b4b4a4b4a4a494d4c4c4b4c4b4b4a) (.leaf 0x4a324931494648454b334a324a4749464b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x27262827262527242829292a2728282932333132313230313334323332333132) (.leaf 0x41313e3042323d3142323f3143333e3242343f3343333e324335403444343f33)) (.fork (.leaf 0x302f2f2e292828273130302f2a292b2a3132303130312f303233313231323031) (.leaf 0x42303f2f43313e304331403044323f314333403244323f314434413345334032))) (.fork (.fork (.leaf 0x492f482c4830472d4a30492f493148304a494948494848474b4a4a494a494948) (.leaf 0x48324731474646454933483248474746494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x4a30492f492f482e4b314a304a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49334832484747464a344933494848474a4b494a494a48494b4c4a4b4a4b494a))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x211b201820121f09241c231b23192207221c211b000c1e0a251d241c241a2308) (.leaf 0x3f1c3c1940142215401d3d1c41182617401d3d1a4100230f41263e2542252524)) (.fork (.leaf 0x232221192221201a2523241f2422231e24242223232321222625252425242423) (.leaf 0x40233d1d4122211c41243e1e4223271d41253e244224242342273f2643262625))) (.fork (.fork (.leaf 0x2422230c232122082523241d242223062523241f242223092624251e25232400) (.leaf 0x40233f1a41424041412440224243414241424041424341424243414243444243)) (.fork (.leaf 0x2523240024222309262425202523241f494a4849484947484a4b494a494a4849) (.leaf 0x4124401e4243414242254121434442434a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x2420231e231f221d2523242224222321272126202620251f2624252325232422) (.leaf 0x40233b224122392141243c234223382241223c214221382042253d2443243723)) (.fork (.leaf 0x2521241d2420231c262425232523242228252724272426232726262526252524) (.leaf 0x41243c2342233a2242253d244324392342263d254325392443273e2644263825))) (.fork (.fork (.leaf 0x2521241f2420230c262425232523242245464445444543444647454645464445) (.leaf 0x412b402a42434142422c412b4344424344454344434442434546444544454344)) (.fork (.leaf 0x2622251e2521240027252624262425234849474847484647494a484948494748) (.leaf 0x422a412943444243432b422a44454344494a4849484947484a4b494a494a4849))))) (.fork
(.fork (.fork (.fork (.leaf 0x221c21192113200f231e221a221f210e333232312a272b26343333322b2a2c2b) (.leaf 0x3e1d3d1a3f1c231b3f213e22402027213f333e324034343340343f3341353534)) (.fork (.leaf 0x25242625262327222625272627242823323131302b282c27333232312c2b2d2c) (.leaf 0x3f253e264024282340263f274125292440323f31413333324133403242343433))) (.fork (.fork (.leaf 0x2423221a2322210c2524231e2423220d494a4849484947484a4b494a494a4849) (.leaf 0x3f243e1b4243414240253f23434442434a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x262527262723280027262827282429244a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x40263f274344424341274028444543444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x2521241f2420231e262425232523242234333332313230313534343332333132) (.leaf 0x3f293c28402a3829402a3d29412b372a40343d334135373441353e3442363635)) (.fork (.leaf 0x262527262724282327262827282529243332323130312f303433333231323031) (.leaf 0x40283d274129392841293e28422a382941333e324234383342343f3343353734))) (.fork (.fork (.leaf 0x262225202521240d27252624262425234849474847484647494a484948494748) (.leaf 0x402a3f2943444243412b402a44454344494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x27262827282429242827292829252a25494a4849484947484a4b494a494a4849) (.leaf 0x4129402844454344422a4129454644454a4b494a494a48494b4c4a4b4a4b494a)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x241a231923112210251d241c241a2311251d241c2400230f261f252025202421) (.leaf 0x40243d2341233c2241253e2442243d2341273e2642283b2742283f2743293c28)) (.fork (.leaf 0x2523241a2422231b262425202523241f26252524252424232726262526252524) (.leaf 0x41253e2442243d2342263f2543253e2442283f2743293c2843294028442a3d29))) (.fork (.fork (.leaf 0x482c4723472d4611492d482c482e472d49484847484747464a49494849484847) (.leaf 0x472b462446434542482c472b4744464348474746474646454948484748474746)) (.fork (.leaf 0x492b482a482c472b4a2c492b492d482c4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482a472947444643492b482a484547444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x2523242224222321262425232523242228222721272126202725262426242523) (.leaf 0x41253c2442263b2542263d2543273c2642263d2543273a2643273e2644283b27)) (.fork (.leaf 0x2624252325232422272526242624252329262825282527242827272627262625) (.leaf 0x42263d2543273c2643273e2644283d2743273e2644283b2744283f2745293c28))) (.fork (.fork (.leaf 0x472d462c462e452d482e472d472f462e48474746474646454948484748474746) (.leaf 0x462c452b45444443472d462c4645454447464645464545444847474647464645)) (.fork (.leaf 0x482c472b472d462c492d482c482e472d494a4849484947484a4b494a494a4849) (.leaf 0x472b462a46454544482c472b474646454a4b494a494a48494b4c4a4b4a4b494a))))) (.fork
(.fork (.fork (.fork (.leaf 0x251b241a241223112829292a272828293231313029132a12333232312a292b2a) (.leaf 0x3f253e2440243d23402a3f2b41293e2a40323f3141333c324133403242343d33)) (.fork (.leaf 0x2625252425242623292a2a2b2829292a3130302f2a292b28323131302b2a2c2b) (.leaf 0x40263f2541253e24412b402c422a3f2b4131403042323d314232413143333e32))) (.fork (.fork (.leaf 0x492d4824482e47254a2e492d492f482e4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482c472547444643492d482c484547444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)) (.fork (.leaf 0x4a2c4929492d482a4b2d4a2c4a2e492d4b4c4a4b4a4b494a4c4d4b4c4b4c4a4b) (.leaf 0x492b4828484547444a2c492d494648454c4d4b4c4b4c4a4b4d4e4c4d4c4d4b4c)))) (.fork
(.fork (.fork (.leaf 0x2624252325232422292a2a2b2829292a33343233323331323435333433343233) (.leaf 0x40283d2741293c28412b3e2c422a3d2b41353e3442343b3342363f3543353c34)) (.fork (.leaf 0x27262625262527242a2b2b2c292a2a2b32333132313230313334323332333132) (.leaf 0x41273e2642283d27422c3f2d432b3e2c42343f3343333c324335403444343d33))) (.fork (.fork (.leaf 0x482e472b472f462c492f482e4830472f494a4849484947484a4b494a494a4849) (.leaf 0x472d462a46454544482e472d474646454a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x492d482a482e472b4a2e492d492f482e4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482c472947464645492d482e484747464b4c4a4b4a4b494a4c4d4b4c4b4c4a4b))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_t12P_4 : Hypercube.Marked.Table :=
  (.fork
(.fork (.fork (.fork
(.fork (.fork (.fork (.leaf 0x2221211a2120200f2522241d242123062d2c2c2b282329102e2d2d2c27242800) (.leaf 0x40223d2141183c1741233e2242243d23412b3e2a42243d18422c3f2b43263e25)) (.fork (.leaf 0x2f2e2e2d26252122302f2f2e272624232e2d2d2c29242a232f2e2e2d28252924) (.leaf 0x412d3e2c42263d23422e3f2d43273e24422c3f2b43253e24432d402c44273f26))) (.fork (.fork (.leaf 0x2523240d242223072624251e252324052e2d2d2c29242a052f2e2e2d28252904) (.leaf 0x4124402242434142422541234344424342434142434442434344424344454344)) (.fork (.leaf 0x302f2f2e2d2e2c2d3130302f2e2f2d2e4849474847484647494a484948494748) (.leaf 0x4230412f434442434331423044454344494a4849484947484a4b494a494a4849)))) (.fork
(.fork (.fork (.leaf 0x232222202221211f26232521252224202e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x41243c2342243b2342253d2443253c24422c3d2b432b3c2a432d3e2c442c3d2b)) (.fork (.leaf 0x302f2f2e272624233130302f282725242f2e2e2d2e2d2d2c302f2f2e2f2e2e2d) (.leaf 0x422e3d2d43273c24432f3e2e44283d25432d3e2c442c3d2b442e3f2d452d3e2c))) (.fork (.fork (.leaf 0x2623252125222420272426222623252146474546454644454748464746474546) (.leaf 0x422c412b43444243432d422c4445434445464445444543444647454645464445)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d47484647464745464849474847484647) (.leaf 0x433142304445434444324331454644454849474847484647494a484948494748))))) (.fork
(.fork (.fork (.fork (.leaf 0x2524262524232522262325242522240f3231313029262a25333232312a292b2a) (.leaf 0x3f313e3040323d3140323f3141333e3240323f3141333e324133403242343f33)) (.fork (.leaf 0x302f2f2e272628233130302f282729243130302f2a272b26323131302b2a2c2b) (.leaf 0x40303f2f41313e304131403042323f314131403042323f314232413143334032))) (.fork (.fork (.leaf 0x262527262524262327252625262425244849474847484647494a484948494748) (.leaf 0x40323f31434442434133403244454344494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x3130302f2c2d2b2c323131302d2e2c2d494a4849484947484a4b494a494a4849) (.leaf 0x413140304445434442324131454644454a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x262527262524262327252625262425243332323130312f303433333231323031) (.leaf 0x40323d3141333c3241333e3242343d3341333e3242343d3342343f3343353e34)) (.fork (.leaf 0x3130302f282729243231313029282a25323131302f302e2f3332323130312f30) (.leaf 0x41313e3042323d3142323f3143333e3242323f3143333e324333403244343f33))) (.fork (.fork (.leaf 0x2726282726252724282627262725262547484647464745464849474847484647) (.leaf 0x413340324445434442344133454644454849474847484647494a484948494748)) (.fork (.leaf 0x323131302b2c2a2b333232312c2d2b2c4849474847484647494a484948494748) (.leaf 0x42324131454644454333423246474546494a4849484947484a4b494a494a4849)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x2322221f24212111262325202522241f2c2b2b2a272428232d2c2c2b26252724) (.leaf 0x41233e2242243d1842243f2343253e24422a3f2943293e28432b402a442a3f29)) (.fork (.leaf 0x2e2d2d2c272626252f2e2e2d282727262d2c2c2b282529242e2d2d2c29262825) (.leaf 0x422c3f2b43273e26432d402c44283f27432b402a442a3f29442c412b452b402a))) (.fork (.fork (.leaf 0x492d4824482e47254a2e492d492f482e4a494948494848474b4a4a494a494948) (.leaf 0x482c472547444643492d482c4845474449484847484747464a49494849484847)) (.fork (.leaf 0x4a30492f492f482e4b314a304a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49314830484547444a324931494648454a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x252424232523232227252624262425232d2c2c2b2c2b2b2a2e2d2d2c2d2c2c2b) (.leaf 0x42253d2443253c2443263e2544263d25432b3e2a442a3d29442c3f2b452b3e2a)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e292828272e2d2d2c2d2c2c2b2f2e2e2d2e2d2d2c) (.leaf 0x432d3e2c44283d27442e3f2d45293e28442c3f2b452b3e2a452d402c462c3f2b))) (.fork (.fork (.leaf 0x482e472d472f462e492f482e4830472f49484847484747464a49494849484847) (.leaf 0x472d462c46454544482e472d4746464548474746474646454948484748474746)) (.fork (.leaf 0x493148304830472f4a324931493148304a494948494848474b4a4a494a494948) (.leaf 0x48324731474646454933483248474746494a4849484947484a4b494a494a4849))))) (.fork
(.fork (.fork (.fork (.leaf 0x262527262524262327282829262727283130302f282529243231313029282a29) (.leaf 0x40303f2f41313e304131403042323f314131403042323f314232413143334032)) (.fork (.leaf 0x2f2e2e2d28272726302f2f2e29282a29302f2f2e29282a273130302f2a292b2a) (.leaf 0x412f402e42303f2f4230412f433140304230412f433140304331423044324131))) (.fork (.fork (.leaf 0x4a2e4927492f48264b2f4a2e4a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49314830484547444a324931494648454a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x4b2f4a2e4a2e492d4c304b2f4b2f4a2e4c4b4b4a4b4a4a494d4c4c4b4c4b4b4a) (.leaf 0x4a324931494648454b334a324a4749464b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x27262827262527242829292a2728282932333132313230313334323332333132) (.leaf 0x41313e3042323d3142323f3143333e3242343f3343333e324335403444343f33)) (.fork (.leaf 0x302f2f2e292828273130302f2a292b2a3132303130312f303233313231323031) (.leaf 0x42303f2f43313e304331403044323f314333403244323f314434413345334032))) (.fork (.fork (.leaf 0x492f482c4830472d4a30492f493148304a494948494848474b4a4a494a494948) (.leaf 0x48324731474646454933483248474746494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x4a30492f492f482e4b314a304a30492f4b4a4a494a4949484c4b4b4a4b4a4a49) (.leaf 0x49334832484747464a344933494848474a4b494a494a48494b4c4a4b4a4b494a))))))) (.fork
(.fork (.fork (.fork
(.fork (.fork (.leaf 0x211b201820121f09241c231b23192207221c211b0e0d1e0a251d241c241a2308) (.leaf 0x3f1c3c1940142215401d3d1c41182617401d3d1a410e230f41263e2542252524)) (.fork (.leaf 0x232221192221201a2523241f2422231e24242223232321222625252425242423) (.leaf 0x40233d1d4122211c41243e1e4223271d41253e244224242342273f2643262625))) (.fork (.fork (.leaf 0x2422230c232122082523241d242223062523241f242223092624251e25232405) (.leaf 0x40233f1a41424041412440224243414241424041424341424243414243444243)) (.fork (.leaf 0x2523240b2422230a262425202523241f494a4849484947484a4b494a494a4849) (.leaf 0x4124401e4243414242254121434442434a4b494a494a48494b4c4a4b4a4b494a)))) (.fork
(.fork (.fork (.leaf 0x2420231e231f221d2523242224222321272126202620251f2624252325232422) (.leaf 0x40233b224122392141243c234223382241223c214221382042253d2443243723)) (.fork (.leaf 0x2521241d2420231c262425232523242228252724272426232726262526252524) (.leaf 0x41243c2342233a2242253d244324392342263d254325392443273e2644263825))) (.fork (.fork (.leaf 0x2521241f2420230c262425232523242245464445444543444647454645464445) (.leaf 0x412b402a42434142422c412b4344424344454344434442434546444544454344)) (.fork (.leaf 0x2622251e2521240b27252624262425234849474847484647494a484948494748) (.leaf 0x422a412943444243432b422a44454344494a4849484947484a4b494a494a4849))))) (.fork
(.fork (.fork (.fork (.leaf 0x221c21192113200f231e221a221f210e333232312a272b26343333322b2a2c2b) (.leaf 0x3e1d3d1a3f1c231b3f213e22402027213f333e324034343340343f3341353534)) (.fork (.leaf 0x25242625262327222625272627242823323131302b282c27333232312c2b2d2c) (.leaf 0x3f253e264024282340263f274125292440323f31413333324133403242343433))) (.fork (.fork (.leaf 0x2423221a2322210c2524231e2423220d494a4849484947484a4b494a494a4849) (.leaf 0x3f243e1b4243414240253f23434442434a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x262527262723280b27262827282429244a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x40263f274344424341274028444543444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x2521241f2420231e262425232523242234333332313230313534343332333132) (.leaf 0x3f293c28402a3829402a3d29412b372a40343d334135373441353e3442363635)) (.fork (.leaf 0x262527262724282327262827282529243332323130312f303433333231323031) (.leaf 0x40283d274129392841293e28422a382941333e324234383342343f3343353734))) (.fork (.fork (.leaf 0x262225202521240d27252624262425234849474847484647494a484948494748) (.leaf 0x402a3f2943444243412b402a44454344494a4849484947484a4b494a494a4849)) (.fork (.leaf 0x27262827282429242827292829252a25494a4849484947484a4b494a494a4849) (.leaf 0x4129402844454344422a4129454644454a4b494a494a48494b4c4a4b4a4b494a)))))) (.fork
(.fork (.fork (.fork (.fork (.leaf 0x241a231923112210251d241c241a2311251d241c240e230f261f252025202421) (.leaf 0x40243d2341233c2241253e2442243d2341273e2642283b2742283f2743293c28)) (.fork (.leaf 0x2523241a2422231b262425202523241f26252524252424232726262526252524) (.leaf 0x41253e2442243d2342263f2543253e2442283f2743293c2843294028442a3d29))) (.fork (.fork (.leaf 0x482c4723472d4611492d482c482e472d49484847484747464a49494849484847) (.leaf 0x472b462446434542482c472b4744464348474746474646454948484748474746)) (.fork (.leaf 0x492b482a482c472b4a2c492b492d482c4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482a472947444643492b482a484547444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)))) (.fork
(.fork (.fork (.leaf 0x2523242224222321262425232523242228222721272126202725262426242523) (.leaf 0x41253c2442263b2542263d2543273c2642263d2543273a2643273e2644283b27)) (.fork (.leaf 0x2624252325232422272526242624252329262825282527242827272627262625) (.leaf 0x42263d2543273c2643273e2644283d2743273e2644283b2744283f2745293c28))) (.fork (.fork (.leaf 0x472d462c462e452d482e472d472f462e48474746474646454948484748474746) (.leaf 0x462c452b45444443472d462c4645454447464645464545444847474647464645)) (.fork (.leaf 0x482c472b472d462c492d482c482e472d494a4849484947484a4b494a494a4849) (.leaf 0x472b462a46454544482c472b474646454a4b494a494a48494b4c4a4b4a4b494a))))) (.fork
(.fork (.fork (.fork (.leaf 0x251b241a241223112829292a272828293231313029132a12333232312a292b2a) (.leaf 0x3f253e2440243d23402a3f2b41293e2a40323f3141333c324133403242343d33)) (.fork (.leaf 0x2625252425242623292a2a2b2829292a3130302f2a292b28323131302b2a2c2b) (.leaf 0x40263f2541253e24412b402c422a3f2b4131403042323d314232413143333e32))) (.fork (.fork (.leaf 0x492d4824482e47254a2e492d492f482e4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482c472547444643492d482c484547444b4c4a4b4a4b494a4c4d4b4c4b4c4a4b)) (.fork (.leaf 0x4a2c4929492d482a4b2d4a2c4a2e492d4b4c4a4b4a4b494a4c4d4b4c4b4c4a4b) (.leaf 0x492b4828484547444a2c492d494648454c4d4b4c4b4c4a4b4d4e4c4d4c4d4b4c)))) (.fork
(.fork (.fork (.leaf 0x2624252325232422292a2a2b2829292a33343233323331323435333433343233) (.leaf 0x40283d2741293c28412b3e2c422a3d2b41353e3442343b3342363f3543353c34)) (.fork (.leaf 0x27262625262527242a2b2b2c292a2a2b32333132313230313334323332333132) (.leaf 0x41273e2642283d27422c3f2d432b3e2c42343f3343333c324335403444343d33))) (.fork (.fork (.leaf 0x482e472b472f462c492f482e4830472f494a4849484947484a4b494a494a4849) (.leaf 0x472d462a46454544482e472d474646454a4b494a494a48494b4c4a4b4a4b494a)) (.fork (.leaf 0x492d482a482e472b4a2e492d492f482e4a4b494a494a48494b4c4a4b4a4b494a) (.leaf 0x482c472947464645492d482e484747464b4c4a4b4a4b494a4c4d4b4c4b4c4a4b))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def FibreLabels12_time12P (x : ℕ) : ℕ → ℕ
  | 1 => FibreLabels12_t12P_1.get x
  | 2 => FibreLabels12_t12P_2.get x
  | 3 => FibreLabels12_t12P_3.get x
  | 4 => FibreLabels12_t12P_4.get x
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_0 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_1 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_2 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 128 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_3 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 192 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_4 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_5 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 320 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_6 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 384 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_7 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 448 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_8 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 512 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_9 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 576 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_10 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 640 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_11 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 704 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_12 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 768 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_13 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 832 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_14 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 896 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_15 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 960 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_16 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1024 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_17 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1088 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_18 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1152 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_19 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1216 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_20 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1280 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_21 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1344 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_22 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1408 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_23 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1472 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_24 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1536 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_25 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1600 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_26 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1664 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_27 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1728 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_28 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1792 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_29 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1856 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_30 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1920 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_31 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 1984 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_32 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2048 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_33 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2112 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_34 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2176 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_35 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2240 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_36 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2304 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_37 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2368 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_38 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2432 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_39 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2496 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_40 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2560 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_41 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2624 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_42 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2688 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_43 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2752 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_44 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2816 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_45 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2880 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_46 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 2944 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_47 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3008 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_48 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3072 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_49 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3136 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_50 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_51 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3264 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_52 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3328 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_53 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3392 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_54 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3456 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_55 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3520 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_56 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3584 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_57 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3648 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_58 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3712 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_59 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3776 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_60 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3840 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_61 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3904 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_62 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 3968 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P_63 : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 6 4032 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem FibreLabels12_accept12P : Hypercube.Marked.checkBlock (checkedRow 12 (deletedLabel initial12 201) helpers12 FibreLabels12_time12P) 12 0 = true :=
  (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_0 FibreLabels12_accept12P_1) (FibreLabels12_joinBlocks FibreLabels12_accept12P_2 FibreLabels12_accept12P_3)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_4 FibreLabels12_accept12P_5) (FibreLabels12_joinBlocks FibreLabels12_accept12P_6 FibreLabels12_accept12P_7))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_8 FibreLabels12_accept12P_9) (FibreLabels12_joinBlocks FibreLabels12_accept12P_10 FibreLabels12_accept12P_11)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_12 FibreLabels12_accept12P_13) (FibreLabels12_joinBlocks FibreLabels12_accept12P_14 FibreLabels12_accept12P_15)))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_16 FibreLabels12_accept12P_17) (FibreLabels12_joinBlocks FibreLabels12_accept12P_18 FibreLabels12_accept12P_19)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_20 FibreLabels12_accept12P_21) (FibreLabels12_joinBlocks FibreLabels12_accept12P_22 FibreLabels12_accept12P_23))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_24 FibreLabels12_accept12P_25) (FibreLabels12_joinBlocks FibreLabels12_accept12P_26 FibreLabels12_accept12P_27)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_28 FibreLabels12_accept12P_29) (FibreLabels12_joinBlocks FibreLabels12_accept12P_30 FibreLabels12_accept12P_31))))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_32 FibreLabels12_accept12P_33) (FibreLabels12_joinBlocks FibreLabels12_accept12P_34 FibreLabels12_accept12P_35)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_36 FibreLabels12_accept12P_37) (FibreLabels12_joinBlocks FibreLabels12_accept12P_38 FibreLabels12_accept12P_39))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_40 FibreLabels12_accept12P_41) (FibreLabels12_joinBlocks FibreLabels12_accept12P_42 FibreLabels12_accept12P_43)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_44 FibreLabels12_accept12P_45) (FibreLabels12_joinBlocks FibreLabels12_accept12P_46 FibreLabels12_accept12P_47)))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_48 FibreLabels12_accept12P_49) (FibreLabels12_joinBlocks FibreLabels12_accept12P_50 FibreLabels12_accept12P_51)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_52 FibreLabels12_accept12P_53) (FibreLabels12_joinBlocks FibreLabels12_accept12P_54 FibreLabels12_accept12P_55))) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_56 FibreLabels12_accept12P_57) (FibreLabels12_joinBlocks FibreLabels12_accept12P_58 FibreLabels12_accept12P_59)) (FibreLabels12_joinBlocks (FibreLabels12_joinBlocks FibreLabels12_accept12P_60 FibreLabels12_accept12P_61) (FibreLabels12_joinBlocks FibreLabels12_accept12P_62 FibreLabels12_accept12P_63))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem punctured12 : ∀ a : Cube 12, Derives 12 (puncture (initial12 ∘ addressCode) ((addressEquiv 12) ⟨201,by decide⟩)) (fun b => helpers12 (addressCode b)) a 4 := by
  rw [← deleted_eq]
  exact checked_sound _ _ _ _ FibreLabels12_accept12P

end Hypercube.Fibres

end
section

namespace Hypercube.Fibres

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k t : ℕ}
variable (F : Frame k t G) (S : ℕ → Set (Cube t))

omit [Fintype V] in
theorem layout_root_mem (label : Cube k → ℕ) (r : Cube k) {s : Cube t}
    (one : label r = 1) (single : S 1 = {s}) :
    F.site (r,s) ∈ layout F S label :=
  ⟨r,s,by simp [one,single],rfl⟩

omit [Fintype V] in

theorem layout_puncture_singleton (label : Cube k → ℕ) (r : Cube k)
    (one : label r = 1) (empty : S 0 = ∅) (hS : (S 1).ncard = 1) :
    ∃ s, S 1 = {s} ∧ F.site (r,s) ∈ layout F S label ∧
      layout F S (puncture label r) = layout F S label \ {F.site (r,s)} := by
  obtain ⟨s,hs⟩ := Set.ncard_eq_one.mp hS
  exact ⟨s,hs,layout_root_mem F S label r one hs,puncture_layout F S empty s hs label r one⟩


theorem layout_table_ncard (label : ℕ → ℕ) :
    (layout F S (label ∘ addressCode)).ncard =
      ∑ a ∈ Finset.range (2^k), (S (label a)).ncard := by
  rw [layout_cost, ← (addressEquiv k).sum_comp]
  simpa [Function.comp_def,addressCode] using
    (Fin.sum_univ_eq_sum_range (fun a => (S (label a)).ncard) (2^k))

private theorem LayoutCost_sum_rawLabel (n : ℕ) (g₁ g₂ g₃ g₄ : List ℕ) (c : ℕ → ℕ)
    (hz : c 0 = 0)
    (valid : ∀ p ∈ [(g₁,1),(g₂,2),(g₃,3),(g₄,4)],
      ∀ a ∈ p.1, a < n ∧ rawLabel g₁ g₂ g₃ g₄ a = p.2) :
    ∑ a ∈ Finset.range n, c (rawLabel g₁ g₂ g₃ g₄ a) =
      g₁.toFinset.card * c 1 + g₂.toFinset.card * c 2 +
      g₃.toFinset.card * c 3 + g₄.toFinset.card * c 4 := by
  let L := rawLabel g₁ g₂ g₃ g₄
  have v₁ := valid (g₁,1) (by simp)
  have v₂ := valid (g₂,2) (by simp)
  have v₃ := valid (g₃,3) (by simp)
  have v₄ := valid (g₄,4) (by simp)
  have term (a : ℕ) : c (L a) =
      (if a ∈ g₁ then c 1 else 0) + (if a ∈ g₂ then c 2 else 0) +
      (if a ∈ g₃ then c 3 else 0) + (if a ∈ g₄ then c 4 else 0) := by
    have h₁ : a ∈ g₁ → L a = 1 := fun h => (v₁ a h).2
    have h₂ : a ∈ g₂ → L a = 2 := fun h => (v₂ a h).2
    have h₃ : a ∈ g₃ → L a = 3 := fun h => (v₃ a h).2
    have h₄ : a ∈ g₄ → L a = 4 := fun h => (v₄ a h).2
    by_cases e₁ : a ∈ g₁ <;> by_cases e₂ : a ∈ g₂ <;>
      by_cases e₃ : a ∈ g₃ <;> by_cases e₄ : a ∈ g₄ <;>
      simp only [e₁,e₂,e₃,e₄,if_true,if_false,zero_add,add_zero]
    all_goals try have hl₁ := h₁ e₁
    all_goals try have hl₂ := h₂ e₂
    all_goals try have hl₃ := h₃ e₃
    all_goals try have hl₄ := h₄ e₄
    all_goals first | omega | exact congrArg c (by assumption) | simp [L,rawLabel,e₁,e₂,e₃,e₄,hz]
  have sumList (g : List ℕ) (v : ℕ) (h : ∀ a ∈ g, a < n) :
      ∑ a ∈ Finset.range n, (if a ∈ g then v else 0) = g.toFinset.card * v := by
    have eq : (Finset.range n).filter (fun a => a ∈ g) = g.toFinset := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
      exact ⟨And.right,fun ha => ⟨h a ha,ha⟩⟩
    rw [← Finset.sum_filter,eq]
    simp
  change (∑ a ∈ Finset.range n, c (L a)) = _
  simp only [term, Finset.sum_add_distrib]
  rw [sumList _ _ (fun a ha => (v₁ a ha).1),sumList _ _ (fun a ha => (v₂ a ha).1),
      sumList _ _ (fun a ha => (v₃ a ha).1),sumList _ _ (fun a ha => (v₄ a ha).1)]



theorem layout4_cost (F : Frame 4 t G) (empty : S 0 = ∅) :
    (layout F S (initial4 ∘ addressCode)).ncard =
      (S 4).ncard + 3 * (S 3).ncard + 3 * (S 2).ncard + 1 * (S 1).ncard := by
  rw [layout_table_ncard]
  unfold initial4
  rw [LayoutCost_sum_rawLabel _ _ _ _ _ (fun j => (S j).ncard) (by simp [empty]) (by decide +kernel)]
  change 1 * (S 1).ncard + 3 * (S 2).ncard + 3 * (S 3).ncard + 1 * (S 4).ncard = _
  omega


theorem layout8_cost (F : Frame 8 t G) (empty : S 0 = ∅) :
    (layout F S (initial8 ∘ addressCode)).ncard =
      (S 4).ncard + 6 * (S 3).ncard + 14 * (S 2).ncard + 14 * (S 1).ncard := by
  rw [layout_table_ncard]
  unfold initial8
  rw [LayoutCost_sum_rawLabel _ _ _ _ _ (fun j => (S j).ncard) (by simp [empty]) (by decide +kernel)]
  change 14 * (S 1).ncard + 14 * (S 2).ncard + 6 * (S 3).ncard + 1 * (S 4).ncard = _
  omega


theorem layout12_cost (F : Frame 12 t G) (empty : S 0 = ∅) :
    (layout F S (initial12 ∘ addressCode)).ncard =
      (S 4).ncard + 9 * (S 3).ncard + 33 * (S 2).ncard + 55 * (S 1).ncard := by
  rw [layout_table_ncard]
  unfold initial12
  rw [LayoutCost_sum_rawLabel _ _ _ _ _ (fun j => (S j).ncard) (by simp [empty]) (by decide +kernel)]
  change 55 * (S 1).ncard + 33 * (S 2).ncard + 9 * (S 3).ncard + 1 * (S 4).ncard = _
  omega

end Hypercube.Fibres

end
section

namespace Hypercube.Marked

-- Each leaf of the proof checks at most 256 vertices. Keeping these as
-- separate kernel reductions bounds the temporary memory for the largest cube.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem MarkedSeeds_joinBlocks {p : Nat → Bool} {k a : Nat}
    (l : checkBlock p k a = true) (r : checkBlock p k (a + 2^k) = true) :
    checkBlock p (k+1) a = true := Bool.and_eq_true_iff.mpr ⟨l,r⟩




set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def paid4 : List Nat := [17, 18, 36, 72, 48, 55, 57, 58, 83, 86, 90, 92, 95, 103, 106, 108, 115, 116, 117]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def MarkedSeeds_rank4 : Table :=
(.fork
(.fork
(.leaf 0x1413001000141a1b000a0c0d01001b1c150a0c00161700180a090b0100000000)
(.leaf 0x151212111600191a0100000102011a1b16001110171818190501040000000000))
(.fork
(.leaf 0x1514000f1c1d1b1c0e0f0d0e1d1e1c1d16000d0e1b1c1a1b0b080c0000000000)
(.leaf 0x161301001b1c001b000802001c1d1b1c1710000f1a1b191a0607030100000000)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem MarkedSeeds_cert4 : checkBlock (verifyAt 7 (markedSeed 4 paid4) MarkedSeeds_rank4.get) 7 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem marked4 : MarkedBase 4 paid4 :=
  ⟨by decide, by decide, by decide, by decide, certified MarkedSeeds_cert4⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def paid6 : List Nat := [81, 114, 132, 312, 195, 197, 215, 219, 231, 240, 243, 245, 249, 250, 325, 335, 336, 342, 354, 369, 375, 379, 382, 400, 405, 410, 412, 426, 450, 474]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def MarkedSeeds_rank6 : Table :=
(.fork
(.fork
(.fork
(.fork
(.leaf 0x23220c132423001a0a13001211161017000f090e23221819030c040d00000000)
(.leaf 0x22210d1e23220e1d0b140c1300150f1607200a1f2221191e060f070e00000000))
(.fork
(.leaf 0x242317182524161913141213161715181110100f24231700080d070e00000000)
(.leaf 0x2322181f2423001e14151314151614171a21192023221a1f090e0a0f00000000)))
(.fork
(.fork
(.leaf 0x22210b002322121b09000a0d12151116010e080d2221191a000b050c00000000)
(.leaf 0x2120001d2200001c0a130b1211141015001f071e21201a1d050e060d00000000))
(.fork
(.leaf 0x232218192423191a08110010171816171211111023221a1b070c060d00000000)
(.leaf 0x2221191e23221a1d00120c11161715161b201a1f22211b1e080d090e00000000))))
(.fork
(.fork
(.fork
(.leaf 0x2423191a25241a1b0012101118191718010c080b2423191a020b000a00000000)
(.leaf 0x23221a1f24231b1e0c130f12191a18190021092023221a1f050e060d00000000))
(.fork
(.leaf 0x252418192625001a1213110017181619000b070025241819050a060700000000)
(.leaf 0x24231b2025241c1f13141213181917181b221a2124231b200a0d0b0c00000000)))
(.fork
(.fork
(.leaf 0x23221a1b24231b1c04110f10191a1819000b010023221a1b030a040900000000)
(.leaf 0x22211b1e23221c1d00120e111a1b191a0120001f22211b1e040d050c00000000))
(.fork
(.leaf 0x2423191a25241a1b00120e0f181917180100000124231b1c0409050800000000)
(.leaf 0x23221c1f24231d1e0a130d00191a18191c211b2023221c1f090c0a0b00000000)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem MarkedSeeds_cert6 : checkBlock (verifyAt 9 (markedSeed 6 paid6) MarkedSeeds_rank6.get) 9 0 = true := by
  iterate 1 all_goals apply MarkedSeeds_joinBlocks
  all_goals decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem marked6 : MarkedBase 6 paid6 :=
  ⟨by decide, by decide, by decide, by decide, certified MarkedSeeds_cert6⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def paid8 : List Nat := [369, 258, 740, 1272, 769, 781, 786, 792, 907, 912, 915, 984, 1000, 1298, 1304, 1349, 1361, 1392, 1416, 1434, 1456, 1472, 1485, 1490, 1496, 1507, 1509, 1512, 1521, 1568, 1592, 1673, 1690, 1724, 1746, 1752, 1758, 1765, 1780, 1808, 1860, 1937, 1982, 2000]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def MarkedSeeds_rank8 : Table :=
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x2d282e272e272f26001117181d1c1c1b2c292f28333434350f10121100000000)
(.leaf 0x303131322f283000111218191c1b1b1a31323233323333341011131200000000))
(.fork
(.leaf 0x12f000f103013010204030e0f131209003001343535360805090400000000)
(.leaf 0x31323233161531140200000e0f10121132333334333434350b0c0a0d00000000)))
(.fork
(.fork
(.leaf 0x2c292f282d283027010018191e1d1d1c2b2a3029343535360e0f131200000000)
(.leaf 0x2f3032312e2931280011191a1d1c1c1b00313332333434350d10141300000000))
(.fork
(.leaf 0x1083009000f311200010b00010e1211000731003536363707060a0500000000)
(.leaf 0x3031333217103200030e0e0f000f111031323433343535360c0d0d0e00000000))))
(.fork
(.fork
(.fork
(.leaf 0x3849004837383839354a344932373338494a48493839393a4a4b494a00000000)
(.leaf 0x394a3a493037393a364b354a313632374a4b494a00383a3b4b4c4a4b00000000))
(.fork
(.leaf 0x4d4c4e4d3637393a4e4d4f4e333634374e4d4f4e37383a3b4f4e504f00000000)
(.leaf 0x4c4b4d4c00363a3b4d4c4e4d323533364d4c4e4d34373b3c4e4d4f4e00000000)))
(.fork
(.fork
(.leaf 0x39483a473637393a36493548333634374849474837383a3b494a484900000000)
(.leaf 0x3a493b4835363a3b374a364932353336494a484936373b3c4a4b494a00000000))
(.fork
(.leaf 0x4c4b4d4c35363a3b4d4c4e4d343535364d4c4e4d36373b3c4e4d4f4e00000000)
(.leaf 0x4b4a4c4b34003b3c4c4b4d4c333434354c4b4d4c35363c3d4d4c4e4d00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x565757585758585955565657565757582d2a3029363737381211130000000000)
(.leaf 0x5556565756575758545555565556565754535554555456551d1e1e1f00000000))
(.fork
(.leaf 0x131230130011311400030b000d0e1413140731003536363709060a0100000000)
(.leaf 0x5453555455545655535254535453555453525453545355541e1f1f2000000000)))
(.fork
(.fork
(.leaf 0x575858595859595a56575758575858592c2b312a373838391312141300000000)
(.leaf 0x5657575857585859555656575657575853525453545355541e1f1f2000000000))
(.fork
(.leaf 0x14133114010032150b000c090c0d131215143215363737380a070b0800000000)
(.leaf 0x5352545354535554525153525352545352515352535254531f20202100000000))))
(.fork
(.fork
(.fork
(.leaf 0x575858595859595a5657575857585859504f5150393a3a3b5150525100000000)
(.leaf 0x5657575857585859555656575657575853525453545355545251535200000000))
(.fork
(.leaf 0x4e4d4f4e37383a3b4f4e504f363737384f4e504f38393b3c504f515000000000)
(.leaf 0x5352545354535554525153525352545352515352535254535150525100000000)))
(.fork
(.fork
(.leaf 0x5859595a595a5a5b575858595859595a4f4e504f38393b3c504f515000000000)
(.leaf 0x575858595859595a565757585758585952515352535254535150525100000000))
(.fork
(.leaf 0x4d4c4e4d00373b3c4e4d4f4e353636374e4d4f4e37383c3d4f4e504f00000000)
(.leaf 0x520053525352545351505251525153525150525152515352504f515000000000))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x4223432441244225151a161b2221232243224400423543361417151600000000)
(.leaf 0x4342444342414342121b171c2322242344434544434244431318141700000000))
(.fork
(.leaf 0x4300441b422343240e19001a232224234419451a433644370d180a1700000000)
(.leaf 0x4443454443424443001a011b2423252445444645444345440c19001800000000)))
(.fork
(.fork
(.leaf 0x43224423420043241e1f1f202120222144214520433644371d1c1e1d00000000)
(.leaf 0x44434544434244431f2020212221232245444645444345441e1d1f1e00000000))
(.fork
(.leaf 0x44214522432244231f20202122212322451e461f443745381e1d1f1e00000000)
(.leaf 0x4544464544434544202121222322242346454746454446451f1e201f00000000))))
(.fork
(.fork
(.fork
(.leaf 0x43484447403f413e164900482538263948494748413e423d494a484900000000)
(.leaf 0x4449454800404241004a284924372738494a4849424143424a4b494a00000000))
(.fork
(.leaf 0x4e4d4f4e4140423f4f4e504f343735384f4e504f423f433e504f515000000000)
(.leaf 0x4d4c4e4d424143424e4d4f4e333634374e4d4f4e434244434f4e504f00000000)))
(.fork
(.fork
(.leaf 0x44474546413e423d004828472637273847484600423d433c4849474800000000)
(.leaf 0x454846474241434228492948273628374849474843424443494a484900000000))
(.fork
(.leaf 0x4d4c4e4d423f433e4e4d4f4e353636374e4d4f4e433e443d4f4e504f00000000)
(.leaf 0x4c4b4d4c434244434d4c4e4d343535364d4c4e4d444345444e4d4f4e00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x575858595859595a565757585758585944234522433844391b1a1c1b00000000)
(.leaf 0x5657575857585859005656575657575855545655565557561c1d1d1e00000000))
(.fork
(.leaf 0x565757585758585955565657565757584500461b443745381a191b1a00000000)
(.leaf 0x5556565756575758545555565556565754535554555456551d1e1e1f00000000)))
(.fork
(.fork
(.leaf 0x5859595a595a5a5b575858595859595a450046214439453a1c1b1d1c00000000)
(.leaf 0x575858595859595a565757585758585954535554555456551f1e201f00000000))
(.fork
(.leaf 0x575858595859595a5657575857585859461d471e453846391d1c1e1d00000000)
(.leaf 0x565757585758585955565657565757585352545354535554201f212000000000))))
(.fork
(.fork
(.fork
(.leaf 0x5859595a595a5a5b575858595859595a51505251423f433e5251535200000000)
(.leaf 0x575858595859595a565757585758585954535554555456555352545300000000))
(.fork
(.leaf 0x575858595859595a5657575857585859504f51504340443f5150525100000000)
(.leaf 0x5657575857585859555656575657575853525453545355545251535200000000)))
(.fork
(.fork
(.leaf 0x595a5a5b5a5b5b5c5859595a595a5a5b504f5150433e443d5150525100000000)
(.leaf 0x5859595a595a5a5b575858595859595a53525453545355545251535200000000))
(.fork
(.leaf 0x5859595a595a5a5b575858595859595a4f4e504f443f453e504f515000000000)
(.leaf 0x575858595859595a565757585758585952515352535254535150525100000000)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem MarkedSeeds_cert8 : checkBlock (verifyAt 11 (markedSeed 8 paid8) MarkedSeeds_rank8.get) 11 0 = true := by
  iterate 3 all_goals apply MarkedSeeds_joinBlocks
  all_goals decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem marked8 : MarkedBase 8 paid8 :=
  ⟨by decide, by decide, by decide, by decide, certified MarkedSeeds_cert8⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def paid10 : List Nat := [1169, 1266, 2756, 4984, 3480, 3516, 3601, 3641, 3679, 3684, 3728, 3733, 3773, 3869, 3976, 3985, 3986, 3996, 4025, 4056, 5198, 5209, 5521, 5528, 5565, 5646, 5648, 5685, 5702, 5706, 5713, 5740, 5777, 5780, 5784, 5821, 5852, 5905, 5980, 6041, 6044, 6136, 6296, 6517, 6726, 6810, 6856, 6862, 6924, 6936, 6969, 7004, 7017, 7096, 7116, 7130, 7274, 7485, 7609, 7695, 7705, 7985]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def MarkedSeeds_rank10 : Table :=
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x78739d9c67669e9d79709a99706f9b9a77749e9d62639f9e7873999800000000)
(.leaf 0x79789e9d68679f9e7a799b9a71709c9b78779f9e5f60a09f79789a9900000000))
(.fork
(.leaf 0x79729c9b66659d9c7a6f99986f6e9a9978739d9c63649e9d7972989700000000)
(.leaf 0x7a799d9c67669e9d7b7a9a99706f9b9a79789e9d5e5d9f9e7a79999800000000)))
(.fork
(.fork
(.leaf 0x79729c9b6a6b9d9c7a719b9a6f6e9c9b78739d9c67669e9d79729a9900000000)
(.leaf 0x7a799d9c6b6c9e9d7b7a9c9b706f9d9c79789e9d68679f9e7a799b9a00000000))
(.fork
(.leaf 0x7a719b9a696a9c9b7b709a996e6d9b9a79729c9b66659d9c7a71999800000000)
(.leaf 0x7b7a9c9b6a6b9d9c7c7b9b9a6f6e9c9b7a799d9c67669e9d7b7a9a9900000000))))
(.fork
(.fork
(.fork
(.leaf 0x292a58595859595a0600494a575856572a2b595a5d5c5e5d0504444300000000)
(.leaf 0x2829595a595a5a5b0501084b5859575802005a5b5c5b5d5c0403070800000000))
(.fork
(.leaf 0x48475758575858593b3a4a4b56575556474658595c5b5d5c3a39434200000000)
(.leaf 0x494858595859595a3c3b4b4c575856574847595a5b5a5c5b3b3a3e3d00000000)))
(.fork
(.fork
(.leaf 0x2a2b5758575858592728484b565755562b2c58595e5d5f5e2627454400000000)
(.leaf 0x272858595859595a2627274c575856572627595a5d5c5e5d2526242500000000))
(.fork
(.leaf 0x47465657565757583c3b4b4c55565455464557585d5c5e5d3b3a444300000000)
(.leaf 0x48475758575858593d3c4c4d56575556474658595c5b5d5c3c3b3d3c00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x77749c9b62639d9c786f99986f6e9a9976759d9c61629e9d7774989700000000)
(.leaf 0x78779d9c61629e9d79789a99706f9b9a00769e9d5e5f9f9e7877999800000000))
(.fork
(.leaf 0x78739b9a63649c9b796e98976e6d999877749c9b62639d9c7873979600000000)
(.leaf 0x79789c9b5e009d9c7a7999986f6e9a9978779d9c5d5c9e9d7978989700000000)))
(.fork
(.fork
(.leaf 0x78739b9a696a9c9b79709a996e6d9b9a77749c9b68679d9c7873999800000000)
(.leaf 0x79789c9b6a6b9d9c7a799b9a6f6e9c9b78779d9c69689e9d79789a9900000000))
(.fork
(.leaf 0x79729a9968699b9a7a6f99986d6c9a9978739b9a67669c9b7972989700000000)
(.leaf 0x7a799b9a696a9c9b7b7a9a996e6d9b9a79789c9b68679d9c7a79999800000000))))
(.fork
(.fork
(.fork
(.leaf 0x2829494c00324e4d131248492c314d4c292a484d5e5d5f5e1211434200000000)
(.leaf 0x2728284b2e2f4d000100004a2d304c4b010f004c5d5c5e5d0506060900000000))
(.fork
(.leaf 0x35365657343555563435494a2f344e4d363757585d5c5e5d3536424100000000)
(.leaf 0x343557583334565733344a4b30334d4c003658595c5b5d5c34353f3e00000000)))
(.fork
(.fork
(.leaf 0x292a484d2a334f4e2627474a2b324e4d2a2b474e5f5e605f2526444300000000)
(.leaf 0x2627274c00324e4d2526264b2c314d4c2526244d5e5d5f5e2425232400000000))
(.fork
(.leaf 0x404155563f40545535364a4b00354f4e414256575e5d5f5e3637434200000000)
(.leaf 0x414256574041555600354b4c2d344e4d424357585d5c5e5d35363e3d00000000))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x79729e9d66659f9e7a6f99986f6e9a9978739f9e6162a09f7972989700000000)
(.leaf 0x7a799f9e6766a09f7b7a9a99706f9b9a7978a09f6061a1a07a79999800000000))
(.fork
(.leaf 0x7a719d9c65649e9d7b6e98976e6d999879729e9d62639f9e7a71979600000000)
(.leaf 0x7b7a9e9d66659f9e7c7b99986f6e9a997a799f9e5d00a09f7b7a989700000000)))
(.fork
(.fork
(.leaf 0x7a719d9c6b6c9e9d7b709a996e6d9b9a79729e9d66659f9e7a71999800000000)
(.leaf 0x7b7a9e9d6c6d9f9e7c7b9b9a6f6e9c9b7a799f9e6766a09f7b7a9a9900000000))
(.fork
(.leaf 0x7b709c9b6a6b9d9c7c6f99986d6c9a997a009d9c65649e9d7b70989700000000)
(.leaf 0x7c7b9d9c6b6c9e9d7d7c9a996e6d9b9a7b7a9e9d66659f9e7c7b999800000000))))
(.fork
(.fork
(.fork
(.leaf 0x2a2b5758575858591516484b565755562b2c58595c5b5d5c1415454400000000)
(.leaf 0x292a58595859595a0a00234c575856570e0f595a5b5a5c5b0908222300000000))
(.fork
(.leaf 0x47465657565757583c3b4b4c55565455464557585b5a5c5b3b3a444300000000)
(.leaf 0x48475758575858593d3c4c4d56575556474658595a595b5a3c3b3f3e00000000)))
(.fork
(.fork
(.leaf 0x2b2c5657565757582829474c555654552c2d57585d5c5e5d2526464500000000)
(.leaf 0x28295758575858592728284d56575556252658595c5b5d5c2425232400000000))
(.fork
(.leaf 0x46455556555656573d3c4c4d54555354454456575c5b5d5c3c3b454400000000)
(.leaf 0x47465657565757583e3d4d4e55565455464557585b5a5c5b3d3c3e3d00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x78739d9c00629e9d796e98976e6d999877749e9d60619f9e7873979600000000)
(.leaf 0x79789e9d60619f9e7a7999986f6e9a9978779f9e5f60a09f7978989700000000))
(.fork
(.leaf 0x79729c9b62639d9c7a6d97966d6c989778739d9c61629e9d7972969500000000)
(.leaf 0x7a799d9c00369e9d7b7a98976e6d999879789e9d5c5b9f9e7a79979600000000)))
(.fork
(.fork
(.leaf 0x79729c9b6a6b9d9c7a6f99986d6c9a9978739d9c67669e9d7972989700000000)
(.leaf 0x7a799d9c6b6c9e9d7b7a9a996e6d9b9a79789e9d68679f9e7a79999800000000))
(.fork
(.leaf 0x7a719b9a696a9c9b7b0098976c6b999879729c9b66659d9c7a71979600000000)
(.leaf 0x7b7a9c9b6a6b9d9c7c7b99986d6c9a997a799d9c67669e9d7b7a989700000000))))
(.fork
(.fork
(.fork
(.leaf 0x292a484d2a334f4e1415474a2d324e4d2a2b474e5d5c5e5d1314444300000000)
(.leaf 0x2829294c2f324e4d0001224b2e314d4c0010224d5c5b5d5c0607212200000000))
(.fork
(.leaf 0x363755560036545500344a4b2e334f4e373856575c5b5d5c3637434200000000)
(.leaf 0x353656573235555632004b4c31324e4d363757585b5a5c5b3536403f00000000)))
(.fork
(.fork
(.leaf 0x2a2b474e2f34504f2728464b2e334f4e2b2c464f5e5d5f5e2425454400000000)
(.leaf 0x2728284d30334f4e2627274c2f324e4d2425004e5d5c5e5d2324222300000000))
(.fork
(.leaf 0x414254554041535434354b4c2f34504f424355565d5c5e5d3738444300000000)
(.leaf 0x424355564142545533344c4d30334f4e434456575c5b5d5c36373f3e00000000)))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x8f7c9e9d7a799f9e9073999879729a998e8b9f9e7d7ea09f8f8c989700000000)
(.leaf 0x908f9f9e7978a09f91909a9978739b9a8f8ea09f7c7da1a0908f999800000000))
(.fork
(.leaf 0x907d9d9c79789e9d91729897787199988f8a9e9d7e7f9f9e908b979600000000)
(.leaf 0x91909e9d78779f9e9291999877729a99908f9f9e7d7ea09f9190989700000000)))
(.fork
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493999800000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a193929a9900000000))
(.fork
(.leaf 0x9d9c9e9d9e9d9f9e9c9b9b9a9d9c9c9b9e9d9f9e9f9ea09f9392989700000000)
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09291999800000000))))
(.fork
(.fork
(.fork
(.leaf 0x8e8b9f9e7b7aa09f8f8c9897787599988d8ca09f7c7da1a08e8d939200000000)
(.leaf 0x8f8ea09f7a79a1a0908f999877749a99008da1a07b7ca2a18f8e929100000000))
(.fork
(.leaf 0x8f8a9e9d7a799f9e908b9796777698978e8b9f9e7d7ea09f8f8c929100000000)
(.leaf 0x908f9f9e7978a09f91909897767599988f8ea09f7c7da1a0908f919000000000)))
(.fork
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19392949300000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29291939200000000))
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09291939200000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19190920000000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x907b9d9c79789e9d91729897787199988f8a9e9d7e7f9f9e908b979600000000)
(.leaf 0x91909e9d78779f9e9291999877729a99908f9f9e7d7ea09f9190989700000000))
(.fork
(.leaf 0x917c9c9b78779d9c920097967770989790899d9c7f809e9d918a969500000000)
(.leaf 0x92919d9c77769e9d939298977671999891909e9d7e7f9f9e9291979600000000)))
(.fork
(.fork
(.leaf 0x9d9c9e9d9e9d9f9e9c9b9b9a9d9c9c9b9e9d9f9e9f9ea09f9594989700000000)
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493999800000000))
(.fork
(.leaf 0x9c9b9d009d9c9e9d9b9a9a999c9b9b9a9d9c9e9d9e9d9f9e9493979600000000)
(.leaf 0x9d9c9e9d9e9d9f9e9c9b9b9a9d9c9c9b9e9d9f9e9f9ea09f9392989700000000))))
(.fork
(.fork
(.fork
(.leaf 0x8f8a9e9d7a799f9e908b9796777498978e8b9f9e7d7ea09f8f8c949300000000)
(.leaf 0x908f9f9e7700a09f91909897767399988f8ea09f7c7da1a0908f939200000000))
(.fork
(.leaf 0x90899d9c79789e9d918a9695767597968f8a9e9d7e7f9f9e908b939200000000)
(.leaf 0x91909e9d00759f9e9291979675749897908f9f9e7d7ea09f9190929100000000)))
(.fork
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493959400000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19392949300000000))
(.fork
(.leaf 0x9d9c9e9d9e9d9f9e9c9b9b9a9d9c9c9b9e9d9f9e9f9ea09f9392949300000000)
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09291939200000000))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x907b9f9e7b7aa09f917298977a7199988f8aa09f7e7fa1a0908b979600000000)
(.leaf 0x9190a09f7a79a1a09291999879729a99908fa1a07d7ea2a19190989700000000))
(.fork
(.leaf 0x917c9e9d7a009f9e92009796796e989790899f9e7f80a09f918a969500000000)
(.leaf 0x92919f9e7972a09f93929897787199989190a09f7e7fa1a09291979600000000)))
(.fork
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19594989700000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493999800000000))
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493979600000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19392989700000000))))
(.fork
(.fork
(.fork
(.leaf 0x8f8aa09f7a79a1a0908b9796797698978e8ba1a07d7ea2a18f8c949300000000)
(.leaf 0x908fa1a07978a2a191909897787599988f8ea2a17c7da3a2908f939200000000))
(.fork
(.leaf 0x90899f9e7978a09f918a9695787797968f8aa09f7e7fa1a0908b939200000000)
(.leaf 0x9190a09f7877a1a09291979677769897908fa1a07d7ea2a19190929100000000)))
(.fork
(.fork
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493959400000000)
(.leaf 0xa1a0a2a1a2a1a3a2a09f9f9ea1a0a09fa2a1a3a2a3a2a4a39392949300000000))
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19392949300000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29291939200000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x917a9e9d7a799f9e920097967970989790899f9e7f80a09f918a969500000000)
(.leaf 0x92919f9e7978a09f93929897787199989190a09f7e7fa1a09291979600000000))
(.fork
(.leaf 0x927b9d9c79709e9d93019600786f979691889e9d80819f9e9289959400000000)
(.leaf 0x93929e9d78009f9e949397967770989792919f9e7f80a09f9392969500000000)))
(.fork
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09695979600000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19594989700000000))
(.fork
(.leaf 0x9d9c9e9d9e9d9f9e9c9b9b9a9d9c9c9b9e9d9f9e9f9ea09f9594969500000000)
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493979600000000))))
(.fork
(.fork
(.fork
(.leaf 0x90899f9e7978a09f918a9695787597968f8aa09f7e7fa1a0908b959400000000)
(.leaf 0x9190a09f7877a1a09291979677749897908fa1a07d7ea2a19190949300000000))
(.fork
(.leaf 0x91889e9d78779f9e928995947776969590899f9e7f80a09f918a949300000000)
(.leaf 0x92919f9e7776a09f93929695767597969190a09f7e7fa1a09291939200000000)))
(.fork
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19594969500000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493959400000000))
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493959400000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19392949300000000))))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x79769e9d6c6d9f9e7a779b9a71709c9b78779f9e6b6ca09f79789a9900000000)
(.leaf 0x7a799f9e6d6ea09f7b7a9c9b72719d9c7978a09f6c6da1a07a799b9a00000000))
(.fork
(.leaf 0x7a779d9c6b6c9e9d7b789a99706f9b9a79789e9d6a6b9f9e7a79999800000000)
(.leaf 0x7b7a9e9d6c6d9f9e7c7b9b9a71709c9b7a799f9e6b6ca09f7b7a9a9900000000)))
(.fork
(.fork
(.leaf 0x7a779d9c6b6c9e9d7b789c9b706f9d9c79789e9d6a6b9f9e7a799b9a00000000)
(.leaf 0x7b7a9e9d6c6d9f9e7c7b9d9c71709e9d7a799f9e6b6ca09f7b7a9c9b00000000))
(.fork
(.leaf 0x7b789c9b6a6b9d9c7c799b9a6f6e9c9b7a799d9c696a9e9d7b7a9a9900000000)
(.leaf 0x7c7b9d9c6b6c9e9d7d7c9c9b706f9d9c7b7a9e9d6a6b9f9e7c7b9b9a00000000))))
(.fork
(.fork
(.fork
(.leaf 0x1e1f5758575858590001484956575556130058595e5d5f5e0403434200000000)
(.leaf 0x1f2058595859595a0100004a575856570001595a5d5c5e5d0302040000000000))
(.fork
(.leaf 0x49485657565757583a00494a55565455484757585d5c5e5d3938424100000000)
(.leaf 0x4a495758575858593b3a4a4b56575556494858595c5b5d5c3a393f3e00000000)))
(.fork
(.fork
(.leaf 0x1e5657565757581a1b474a55565455181957585f5e605f1716444300000000)
(.leaf 0x1e1f5758575858591b1c204b56575556191a58595e5d5f5e18171f2000000000))
(.fork
(.leaf 0x48475556555656573b3a4a4b54555354474656575e5d5f5e3a39434200000000)
(.leaf 0x49485657565757583c3b4b4c55565455484757585d5c5e5d3b3a3e3d00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x78759d9c6b6c9e9d79769a99706f9b9a77769e9d6a6b9f9e7877999800000000)
(.leaf 0x79789e9d6c6d9f9e7a799b9a71709c9b78779f9e6b6ca09f79789a9900000000))
(.fork
(.leaf 0x79769c9b6a6b9d9c7a7799986f6e9a9978779d9c696a9e9d7978989700000000)
(.leaf 0x7a799d9c6b6c9e9d7b7a9a99706f9b9a79789e9d6a6b9f9e7a79999800000000)))
(.fork
(.fork
(.leaf 0x79769c9b6a6b9d9c7a779b9a6f6e9c9b78779d9c696a9e9d79789a9900000000)
(.leaf 0x7a799d9c6b6c9e9d7b7a9c9b706f9d9c79789e9d6a6b9f9e7a799b9a00000000))
(.fork
(.leaf 0x7a779b9a006a9c9b7b789a996e6d9b9a79789c9b68699d9c7a79999800000000)
(.leaf 0x7b7a9c9b6a6b9d9c7c7b9b9a6f6e9c9b7a799d9c696a9e9d7b7a9a9900000000))))
(.fork
(.fork
(.fork
(.leaf 0x1d00484d2e334f4e121147482d324e4d120f474e5f5e605f1110424100000000)
(.leaf 0x1e1f234c2f324e4d000808492e314d4c070e224d5e5d5f5e0607070800000000))
(.fork
(.leaf 0x3c3b55563d3c54553936480038374f4e3b3a56575e5d5f5e3837414000000000)
(.leaf 0x3d3c56573e3d55563a39494a39384e4d3c3b57585d5c5e5d3938403f00000000)))
(.fork
(.fork
(.leaf 0x1c1d474e0034504f1b1c46492c334f4e1300464f605f61601211434200000000)
(.leaf 0x1d1e004d2e334f4e1c1d1d4a2d324e4d000f214e5f5e605f11101e1f00000000))
(.fork
(.leaf 0x3f4054553e3f53543a39494a3938504f404155565f5e605f3938424100000000)
(.leaf 0x404155563f4054553b3a4a4b3a394f4e414256575e5d5f5e3a393f3e00000000))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x7a759f9e6d6ea09f7b769a99706f9b9a7976a09f6c6da1a07a77999800000000)
(.leaf 0x7b7aa09f6e6fa1a07c7b9b9a71709c9b7a79a1a06d6ea2a17b7a9a9900000000))
(.fork
(.leaf 0x7b769e9d6c6d9f9e7c7799986f6e9a997a779f9e6b6ca09f7b78989700000000)
(.leaf 0x7c7b9f9e6d6ea09f7d7c9a99706f9b9a7b7aa09f6c6da1a07c7b999800000000)))
(.fork
(.fork
(.leaf 0x7b769e9d6c6d9f9e7c779b9a6f6e9c9b7a779f9e6b6ca09f7b789a9900000000)
(.leaf 0x7c7b9f9e6d6ea09f7d7c9c9b706f9d9c7b7aa09f6c6da1a07c7b9b9a00000000))
(.fork
(.leaf 0x7c779d9c6b6c9e9d7d789a996e6d9b9a7b789e9d6a6b9f9e7c79999800000000)
(.leaf 0x7d7c9e9d6c6d9f9e7e7d9b9a6f6e9c9b7c7b9f9e6b6ca09f7d7c9a9900000000))))
(.fork
(.fork
(.fork
(.leaf 0x1f205657565757581615474a55565455141557585d5c5e5d1314444300000000)
(.leaf 0x20215758575858590d0c224b565755560d0058595c5b5d5c0a09212200000000))
(.fork
(.leaf 0x48475556555656573b3a4a4b54555354474656575c5b5d5c3a39434200000000)
(.leaf 0x49485657565757583c3b4b4c55565455484757585b5a5c5b3b3a403f00000000)))
(.fork
(.fork
(.leaf 0x1e1f5556555656571900464b54555354191a56575e5d5f5e1615454400000000)
(.leaf 0x1f205657565757581817214c555654551a1b57585d5c5e5d1716202100000000))
(.fork
(.leaf 0x47465455545500563c3b4b4c53545253464555565d5c5e5d3b3a444300000000)
(.leaf 0x48475556555656573d3c4c4d54555354474656575c5b5d5c3c3b3f3e00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x79749e9d6c6d9f9e7a7599986f6e9a9978759f9e6b6ca09f7976989700000000)
(.leaf 0x7a799f9e6d6ea09f7b7a9a99706f9b9a7978a09f6c6da1a07a79999800000000))
(.fork
(.leaf 0x7a759d9c6b6c9e9d7b7698976e6d999879769e9d6a6b9f9e7a77979600000000)
(.leaf 0x7b7a9e9d6c6d9f9e7c7b99986f6e9a997a799f9e6b6ca09f7b7a989700000000)))
(.fork
(.fork
(.leaf 0x7a759d9c6b6c9e9d7b769a996e6d9b9a79769e9d6a6b9f9e7a77999800000000)
(.leaf 0x7b7a9e9d6c6d9f9e7c7b9b9a6f6e9c9b7a799f9e6b6ca09f7b7a9a9900000000))
(.fork
(.leaf 0x7b769c9b6a6b9d9c7c7799986d6c9a997a779d9c696a9e9d7b78989700000000)
(.leaf 0x7c7b9d9c6b6c9e9d7d7c9a996e6d9b9a7b7a9e9d6a6b9f9e7c7b999800000000))))
(.fork
(.fork
(.fork
(.leaf 0x1e1f474e2f34504f151646492e334f4e0014464f5e5d5f5e1213434200000000)
(.leaf 0x1f20244d30334f4e0c0b214a2f324e4d0c0d234e5d5c5e5d0b0a202100000000))
(.fork
(.leaf 0x3b3a54553c3b53543a39494a3938504f3a3955565d5c5e5d3938424100000000)
(.leaf 0x3c3b55563d3c54553b3a4a4b3a394f4e3b3a56575c5b5d5c3a39414000000000)))
(.fork
(.fork
(.leaf 0x1d1e004f303551501817454a2f34504f141545505f5e605f1314444300000000)
(.leaf 0x1e1f1f4e3134504f1300004b30334f4e1300204f5e5d5f5e120b1f2000000000))
(.fork
(.leaf 0x404153543f4052533b3a4a4b3a395150414254555e5d5f5e3a39434200000000)
(.leaf 0x41425455404153543c3b4b4c3b3a504f424355565d5c5e5d3b3a403f00000000)))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x90879f9e8786a09f91889a9988879b9a8f8aa09f8685a1a0908b999800000000)
(.leaf 0x9190a09f8887a1a092919b9a89889c9b908fa1a08786a2a191909a9900000000))
(.fork
(.leaf 0x91889e9d88879f9e9289999889889a9990899f9e8584a09f918a989700000000)
(.leaf 0x92919f9e8988a09f93929a998a899b9a9190a09f8685a1a09291999800000000)))
(.fork
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a195949a9900000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a294939b9a00000000))
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493999800000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a193929a9900000000))))
(.fork
(.fork
(.fork
(.leaf 0x8f8aa09f8887a1a0908b999889889a998e8ba1a08584a2a18f8c949300000000)
(.leaf 0x908fa1a08988a2a191909a998a899b9a8f8ea2a18685a3a2908f939200000000))
(.fork
(.leaf 0x90899f9e8988a09f918a98978a8999988f8aa09f8483a1a0908b939200000000)
(.leaf 0x9190a09f8a89a1a0929199988b8a9a99908fa1a08584a2a19190929100000000)))
(.fork
(.fork
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493959400000000)
(.leaf 0xa1a0a2a1a2a1a3a2a09f9f9ea1a0a09fa2a1a3a2a3a2a4a39392949300000000))
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19392949300000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29291939200000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x91869e9d86859f9e9287999887869a9990899f9e8584a09f918a989700000000)
(.leaf 0x92919f9e8786a09f93929a9988879b9a9190a09f8685a1a09291999800000000))
(.fork
(.leaf 0x92879d9c87869e9d938898978887999891889e9d84839f9e9289979600000000)
(.leaf 0x93929e9d88879f9e9493999889889a9992919f9e8584a09f9392989700000000)))
(.fork
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09695999800000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a195949a9900000000))
(.fork
(.leaf 0x9d9c9e9d9e9d9f9e9c9b9b9a9d9c9c9b9e9d9f9e9f9ea09f9594989700000000)
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493999800000000))))
(.fork
(.fork
(.fork
(.leaf 0x90899f9e8786a09f918a9897888799988f8aa09f8483a1a0908b959400000000)
(.leaf 0x9190a09f8887a1a09291999889889a99908fa1a08584a2a19190949300000000))
(.fork
(.leaf 0x91889e9d88879f9e928997968988989790899f9e8382a09f918a949300000000)
(.leaf 0x92919f9e8988a09f939298978a8999989190a09f8483a1a09291939200000000)))
(.fork
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19594969500000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493959400000000))
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09493959400000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19392949300000000))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x9186a09f8685a1a09287999887869a999089a1a08584a2a1918a989700000000)
(.leaf 0x9291a1a08786a2a193929a9988879b9a9190a2a18685a3a29291999800000000))
(.fork
(.leaf 0x92879f9e8786a09f93889897888799989188a09f8483a1a09289979600000000)
(.leaf 0x9392a09f8887a1a09493999889889a999291a1a08584a2a19392989700000000)))
(.fork
(.fork
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29695999800000000)
(.leaf 0xa1a0a2a1a2a1a3a2a09f9f9ea1a0a09fa2a1a3a2a3a2a4a395949a9900000000))
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19594989700000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493999800000000))))
(.fork
(.fork
(.fork
(.leaf 0x9089a1a08786a2a1918a9897888799988f8aa2a18483a3a2908b959400000000)
(.leaf 0x9190a2a18887a3a29291999889889a99908fa3a28584a4a39190949300000000))
(.fork
(.leaf 0x9188a09f8887a1a092899796898898979089a1a08382a2a1918a949300000000)
(.leaf 0x9291a1a08988a2a1939298978a8999989190a2a18483a3a29291939200000000)))
(.fork
(.fork
(.leaf 0xa1a0a2a1a2a1a3a2a09f9f9ea1a0a09fa2a1a3a2a3a2a4a39594969500000000)
(.leaf 0xa2a1a3a2a3a2a4a3a1a0a09fa2a1a1a0a3a2a4a3a4a3a5a49493959400000000))
(.fork
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493959400000000)
(.leaf 0xa1a0a2a1a2a1a3a2a09f9f9ea1a0a09fa2a1a3a2a3a2a4a39392949300000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x92009f9e8584a09f93869897868599989188a09f8483a1a09289979600000000)
(.leaf 0x9392a09f8685a1a09493999887869a999291a1a08584a2a19392989700000000))
(.fork
(.leaf 0x93869e9d86859f9e948797968786989792879f9e8382a09f9388969500000000)
(.leaf 0x94939f9e8786a09f95949897888799989392a09f8483a1a09493979600000000)))
(.fork
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19796989700000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29695999800000000))
(.fork
(.leaf 0x9e9d9f9e9f9ea09f9d9c9c9b9e9d9d9c9f9ea09fa09fa1a09695979600000000)
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19594989700000000))))
(.fork
(.fork
(.fork
(.leaf 0x9188a09f8685a1a092899796878698979089a1a08382a2a1918a969500000000)
(.leaf 0x9291a1a08786a2a193929897888799989190a2a18483a3a29291959400000000))
(.fork
(.leaf 0x92879f9e8786a09f93889695888797969100a09f8281a1a09289959400000000)
(.leaf 0x9392a09f8887a1a094939796898898979291a1a08382a2a19392949300000000)))
(.fork
(.fork
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29695979600000000)
(.leaf 0xa1a0a2a1a2a1a3a2a09f9f9ea1a0a09fa2a1a3a2a3a2a4a39594969500000000))
(.fork
(.leaf 0x9f9ea09fa09fa1a09e9d9d9c9f9e9e9da09fa1a0a1a0a2a19594969500000000)
(.leaf 0xa09fa1a0a1a0a2a19f9e9e9da09f9f9ea1a0a2a1a2a1a3a29493959400000000)))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem MarkedSeeds_cert10 : checkBlock (verifyAt 13 (markedSeed 10 paid10) MarkedSeeds_rank10.get) 13 0 = true := by
  iterate 5 all_goals apply MarkedSeeds_joinBlocks
  all_goals decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem marked10 : MarkedBase 10 paid10 :=
  ⟨by decide, by decide, by decide, by decide, certified MarkedSeeds_cert10⟩

end Hypercube.Marked

end
section
namespace Hypercube.Budget

def target (d : ℕ) := (d * (d^2 + 3*d + 14) + 23) / 24 + 1
def two (n : ℕ) := 1 + n / 2
def three (n : ℕ) := 1 + n*(n+3)/6
def marked (n : ℕ) := 1 + (16 + 9*n + 3*(n*(n-1)/2) + 3)/4

private theorem Budget_residue (q : ℕ) : ∃ a, q = 2*a ∨ q = 2*a+1 := ⟨q/2, by omega⟩


theorem labelled_cost (q : ℕ) (k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12) :
    target (6*q) + (3*k/4)*three (6*q) + (k*(k-1)/4)*two (6*q) +
      (k*(k-1)*(k-2)/24) = target (6*q+k) := by
  obtain ⟨a,rfl|rfl⟩ := Budget_residue q <;> rcases hk with rfl|rfl|rfl <;>
    simp only [target, two, three] <;> norm_num <;> ring_nf <;> omega

theorem marked_step (q : ℕ) : marked (2*q+8) = marked (2*q) + 6*(2*q)+39 := by
  cases q with
  | zero => decide
  | succ q =>
    simp only [marked, Nat.mul_succ]
    have h₁ : 2*q+2+8-1 = 2*q+9 := by omega
    have h₂ : 2*q+2-1 = 2*q+1 := by omega
    rw [h₁,h₂]
    ring_nf
    omega


theorem glue_cost (q : ℕ) : target (2*q) - 1 + marked (2*q) = target (2*q+3) := by
  obtain ⟨a,ha⟩ : ∃ a, q = 6*a ∨ q = 6*a+1 ∨ q = 6*a+2 ∨ q = 6*a+3 ∨ q = 6*a+4 ∨ q = 6*a+5 :=
    ⟨q/6, by omega⟩
  have pair (x : ℕ) : (2*x)*(2*x-1) = 2*(2*x*x-x) := by
    cases x with
    | zero => rfl
    | succ x =>
      have h : 2*(x+1)-1 = 2*x+1 := by omega
      rw [h]
      have h' : 2*(x+1)*(x+1) - (x+1) = 2*x*x+3*x+1 := by
        apply Nat.sub_eq_of_eq_add
        ring
      rw [h']; ring
  have off (x : ℕ) : 2*x*x-x+x = 2*x*x := Nat.sub_add_cancel (by nlinarith [Nat.le_mul_self x])
  have eqtri : (2*q)*(2*q-1)/2+q = 2*q*q := by rw [pair]; simpa using off q
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [target,marked,Nat.add_sub_cancel] <;> ring_nf at eqtri ⊢ <;> omega

theorem choose_frame (d : ℕ) (hd : 17 ≤ d) (ho : d % 2 = 1) :
    ∃ k t, (k = 4 ∨ k = 8 ∨ k = 12) ∧ 0 < t ∧ t % 6 = 0 ∧ d = t+k+3 := by
  by_cases h : d % 6 = 1
  · exact ⟨4,d-7,Or.inl rfl,by omega,by omega,by omega⟩
  by_cases h' : d % 6 = 5
  · exact ⟨8,d-11,Or.inr (Or.inl rfl),by omega,by omega,by omega⟩
  exact ⟨12,d-15,Or.inr (Or.inr rfl),by omega,by omega,by omega⟩

end Hypercube.Budget

end
section


namespace Hypercube.Extension



set_option maxRecDepth 8192 in
abbrev Rel (V : Type*) := V → V → Prop

set_option maxRecDepth 8192 in
def Box {A B : Type*} (a : Rel A) (b : Rel B) : Rel (A × B) :=
  fun p q => (a p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ b p.2 q.2)

set_option maxRecDepth 8192 in
def Closed {V : Type*} (r : Nat) (g : Rel V) (P : V → Prop) : Prop :=
  ∀ v (s : List V), s.Nodup → r ≤ s.length → (∀ w ∈ s, g v w ∧ P w) → P v

set_option maxRecDepth 8192 in
def Fills {V : Type*} (r : Nat) (g : Rel V) (S : V → Prop) : Prop :=
  ∀ P, Closed r g P → (∀ v, S v → P v) → ∀ v, P v

variable {A B : Type*} {a : Rel A} {b : Rel B} {P : A × B → Prop}


set_option maxRecDepth 8192 in
theorem pool {r : Nat} (closed : Closed r (Box a b) P) (u : A) (v : B)
    (s : List A) (t : List B) (hs : s.Nodup) (ht : t.Nodup)
    (h : r ≤ s.length + t.length)
    (ha : ∀ i ∈ s, i ≠ u ∧ a u i ∧ P (i,v))
    (hb : ∀ j ∈ t, b v j ∧ P (u,j)) : P (u,v) := by
  let l := s.map (fun i => (i,v))
  let m := t.map (fun j => (u,j))
  apply closed (u,v) (l ++ m)
  · apply List.nodup_append'.mpr
    refine ⟨List.Nodup.map (fun _ _ h => congrArg Prod.fst h) hs,
      List.Nodup.map (fun _ _ h => congrArg Prod.snd h) ht, ?_⟩
    intro w hw hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,_,he⟩ := List.mem_map.mp hm
    exact (ha i hi).1 (congrArg Prod.fst he).symm
  · simpa [l,m] using h
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      exact ⟨Or.inl ⟨(ha i hi).2.1,rfl⟩,(ha i hi).2.2⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact ⟨Or.inr ⟨rfl,(hb j hj).1⟩,(hb j hj).2⟩


set_option maxRecDepth 8192 in
theorem lower {r k : Nat} (closed : Closed r (Box a b) P) (u : A) (s : List A)
    (hs : s.Nodup) (h : r ≤ s.length + k)
    (ha : ∀ i ∈ s, i ≠ u ∧ a u i ∧ ∀ v, P (i,v)) :
    Closed k b (fun v => P (u,v)) := by
  intro v t ht hc hn
  exact pool closed u v s t hs ht (by omega)
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1,(ha i hi).2.2 v⟩) hn

set_option maxRecDepth 8192 in
def bits (d : Nat) : Rel (Fin (2^d)) :=
  fun u v => ∃ i : Fin d, v.val = u.val ^^^ 2^i.val

set_option maxRecDepth 8192 in
abbrev Z := Fin 8
set_option maxRecDepth 8192 in
abbrev Y := Fin 256
set_option maxRecDepth 8192 in
abbrev gz : Rel Z := bits 3
set_option maxRecDepth 8192 in
abbrev gy : Rel Y := bits 8

set_option maxRecDepth 8192 in
instance {d} (u v : Fin (2^d)) : Decidable (bits d u v) :=
  inferInstanceAs (Decidable (∃ i : Fin d, _))

set_option maxRecDepth 8192 in
def Aux {X : Type*} (origin : X) (L : X → Prop) (v : Z × X) : Prop :=
  ((v.1 = 3 ∨ v.1 = 6) ∧ L v.2) ∨ (v.1 = 5 ∧ v.2 = origin)

set_option maxRecDepth 8192 in
private theorem Extension_enum8 (p : Z → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2)
    (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) : ∀ i, p i := by
  intro i
  fin_cases i <;> assumption

set_option maxRecDepth 8192 in
theorem aux_fills {X : Type*} {g : Rel X} {o : X} {L : X → Prop}
    (ho : L o) (one : Fills 1 g (· = o)) (two : Fills 2 g L) :
    Fills 3 (Box gz g) (fun v => v.1 = 0 ∨ Aux o L v) := by
  intro P closed seeds
  have zero : ∀ x, P (0,x) := fun x => seeds _ (Or.inl rfl)
  have three : ∀ x, L x → P (3,x) :=
    fun x hx => seeds _ (Or.inr (Or.inl ⟨Or.inl rfl,hx⟩))
  have six : ∀ x, L x → P (6,x) :=
    fun x hx => seeds _ (Or.inr (Or.inl ⟨Or.inr rfl,hx⟩))
  have five : P (5,o) := seeds _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have step (z : Z) (x : X) (s : List Z) (hs : s.Nodup) (hc : 3 ≤ s.length)
      (ha : ∀ i ∈ s, i ≠ z ∧ gz z i) (hp : ∀ i ∈ s, P (i,x)) : P (z,x) :=
    pool closed z x s [] hs (by simp) (by simpa using hc)
      (fun i hi => ⟨(ha i hi).1,(ha i hi).2,hp i hi⟩) (by simp)
  have twoL (x) (hx : L x) : P (2,x) := by
    apply step 2 x [0,3,6] (by decide) (by decide) (by decide)
    simp [zero, three x hx, six x hx]
  have twoF : ∀ x, P (2,x) := by
    apply two _ (lower closed 2 [0] (by decide) (by decide) ?_) twoL
    simpa using And.intro (by decide : (0 : Z) ≠ 2) (And.intro (by decide : gz 2 0) zero)
  have byTwo (z i : Z) (hadj : i ≠ z ∧ gz z i) (full : ∀ x, P (i,x))
      (hs : ∀ x, L x → P (z,x)) : ∀ x, P (z,x) := by
    apply two _ (lower closed z [i] (by simp) (by simp) ?_) hs
    simpa using And.intro hadj.1 (And.intro hadj.2 full)
  have threeF := byTwo 3 2 (by decide) twoF three
  have sixF := byTwo 6 2 (by decide) twoF six
  have byOne (z : Z) (s : List Z) (hs : s.Nodup) (hc : 3 ≤ s.length + 1)
      (ha : ∀ i ∈ s, i ≠ z ∧ gz z i) (hp : ∀ i ∈ s, ∀ x, P (i,x))
      (base : P (z,o)) : ∀ x, P (z,x) := by
    apply one _ (lower closed z s hs hc (fun i hi => ⟨(ha i hi).1,(ha i hi).2,hp i hi⟩))
    rintro x rfl
    exact base
  have oneF : ∀ x, P (1,x) := by
    apply byOne 1 [0,3] (by decide) (by decide) (by decide) (by simp [zero,threeF])
    apply step 1 o [0,3,5] (by decide) (by decide) (by decide)
    simp [zero,threeF,five]
  have fourF : ∀ x, P (4,x) := by
    apply byOne 4 [0,6] (by decide) (by decide) (by decide) (by simp [zero,sixF])
    apply step 4 o [0,6,5] (by decide) (by decide) (by decide)
    simp [zero,sixF,five]
  have sevenF : ∀ x, P (7,x) := by
    apply byOne 7 [3,6] (by decide) (by decide) (by decide) (by simp [threeF,sixF])
    apply step 7 o [3,6,5] (by decide) (by decide) (by decide)
    simp [threeF,sixF,five]
  have fiveF (x) : P (5,x) := by
    apply step 5 x [1,4,7] (by decide) (by decide) (by decide)
    simp [oneF,fourF,sevenF]
  rintro ⟨z,x⟩
  exact Extension_enum8 (fun z => P (z,x)) (zero x) (oneF x) (twoF x) (threeF x)
    (fourF x) (fiveF x) (sixF x) (sevenF x) z



set_option maxRecDepth 8192 in
abbrev Inner (m : Nat) := Finset (Fin m × Bool)

set_option maxRecDepth 8192 in
def flipRel {C : Type*} [DecidableEq C] (s t : Finset C) : Prop :=
  (∃ i ∈ s, t = s.erase i) ∨ ∃ i ∈ t, s = t.erase i

set_option maxRecDepth 8192 in
def pairSet {m : Nat} (i : Fin m) : Inner m := {(i,false),(i,true)}

set_option maxRecDepth 8192 in
def pairSeeds (m : Nat) (s : Inner m) : Prop := s = ∅ ∨ ∃ i, s = pairSet i

set_option maxRecDepth 8192 in
theorem origin_fills {C : Type*} [DecidableEq C] : Fills 1 (flipRel (C := C)) (· = ∅) := by
  intro P hc hs s
  induction s using Finset.induction_on with
  | empty => exact hs _ rfl
  | @insert i s hi ih =>
    apply hc _ [s] (by simp) (by simp)
    intro w hw
    obtain rfl : w = s := by simpa using hw
    exact ⟨Or.inl ⟨i,Finset.mem_insert_self _ _, (Finset.erase_insert hi).symm⟩, ih⟩

set_option maxRecDepth 8192 in
theorem pairSeeds_fills (m : Nat) : Fills 2 flipRel (pairSeeds m) := by
  intro P hc hs
  have empty : P ∅ := hs _ (Or.inl rfl)
  have single (i : Fin m) (b : Bool) : P {(i,b)} := by
    have seed := hs (pairSet i) (Or.inr ⟨i,rfl⟩)
    have ne : (∅ : Inner m) ≠ pairSet i := by
      intro e
      have mem : (i,true) ∈ pairSet i := by simp [pairSet]
      rw [← e] at mem
      exact Finset.notMem_empty _ mem
    apply hc _ [∅,pairSet i] (by simp [ne]) (by simp)
    have down : flipRel {(i,b)} ∅ := Or.inl ⟨(i,b),by simp, by simp⟩
    have up : flipRel {(i,b)} (pairSet i) := by
      right
      exact ⟨(i,!b),by cases b <;> simp [pairSet],by ext ⟨j,t⟩; cases b <;> cases t <;> simp [pairSet]⟩
    simp [down,up,empty,seed]
  intro s
  refine s.strongInductionOn (p := P) ?_
  intro s ih
  by_cases h : 1 < s.card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
    have ne : s.erase a ≠ s.erase b := by
      intro he
      have mem : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab,ha⟩
      rw [← he] at mem
      exact Finset.notMem_erase _ _ mem
    apply hc _ [s.erase a,s.erase b] (by simp [ne]) (by simp)
    have all (i) (hi : i ∈ s) : flipRel s (s.erase i) ∧ P (s.erase i) :=
      ⟨Or.inl ⟨i,hi,rfl⟩,ih _ (Finset.erase_ssubset hi)⟩
    simp [all a ha, all b hb]
  · by_cases he : s = ∅
    · simpa [he] using empty
    · have : s.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
      obtain ⟨⟨i,b⟩,rfl⟩ := Finset.card_eq_one.mp this
      exact single i b

set_option maxRecDepth 8192 in
theorem closed_map {V W : Type*} {g : Rel V} {h : Rel W} {P : W → Prop}
    {r : Nat} (hc : Closed r h P) (f : V → W) (inj : Function.Injective f)
    (adj : ∀ v w, g v w → h (f v) (f w)) : Closed r g (fun v => P (f v)) := by
  intro v s hs hk ha
  apply hc (f v) (s.map f) (hs.map inj) (by simpa using hk)
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact ⟨adj _ _ (ha i hi).1,(ha i hi).2⟩

set_option maxRecDepth 8192 in
def leaves : List Y := [3,5,9,48,80,144]
set_option maxRecDepth 8192 in
def stars : List Y := [0,1,3,5,9,16,48,80,144]

set_option maxRecDepth 8192 in
def paid {X : Type*} (o : X) (L : X → Prop) (old : Z × X → Prop)
    (patch : Z × Y → Prop) (v : Y × (Z × X)) : Prop :=
  (v.1 = 0 ∧ old v.2) ∨ (v.1 ∈ leaves ∧ Aux o L v.2) ∨
    (patch (v.2.1,v.1) ∧ v.2.2 = o)

set_option maxRecDepth 8192 in
private theorem Extension_full_stars {X : Type*} {g : Rel X} {o : X} {L : X → Prop}
    {old : Z × X → Prop} {patch : Z × Y → Prop}
    (ho : L o) (one : Fills 1 g (· = o)) (two : Fills 2 g L)
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ old v))
    (P : Y × (Z × X) → Prop) (hc : Closed 4 (Box gy (Box gz g)) P)
    (hs : ∀ v, v.2.1 = 0 ∨ paid o L old patch v → P v) :
    ∀ y ∈ stars, ∀ v, P (y,v) := by
  have zero : ∀ v, P (0,v) := by
    apply base _ (lower hc 0 [] (by simp) (by decide) (by simp))
    intro v hv
    exact hs _ (hv.imp_right (fun h => Or.inl ⟨rfl,h⟩))
  have fromLeaf (y : Y) (hy : y ∈ leaves) (v : Z × X) (hv : Aux o L v) : P (y,v) :=
    hs _ (Or.inr (Or.inr (Or.inl ⟨hy,hv⟩)))
  have flood (y i : Y) (hi : i ≠ y ∧ gy y i) (full : ∀ v, P (i,v))
      (ready : ∀ v, Aux o L v → P (y,v)) : ∀ v, P (y,v) := by
    refine aux_fills ho one two _ (lower hc y [i] (by simp) (by simp) ?_) ?_
    · simpa using And.intro hi.1 (And.intro hi.2 full)
    · intro v hv
      exact hv.elim (fun h => hs _ (Or.inl h)) (ready v)
  have center (y : Y) (s : List Y) (hy : (0 : Y) ≠ y ∧ gy y 0)
      (hd : s.Nodup) (hn : 4 ≤ s.length)
      (hadj : ∀ i ∈ s, i ≠ y ∧ gy y i ∧ (i = 0 ∨ i ∈ leaves)) : ∀ v, P (y,v) := by
    apply flood y 0 hy zero
    intro v hv
    apply pool hc y v s [] hd (by simp) (by simpa using hn) ?_ (by simp)
    intro i hi
    obtain ⟨ne,ad,hl⟩ := hadj i hi
    refine ⟨ne,ad,?_⟩
    rcases hl with rfl|hl
    · exact zero v
    · exact fromLeaf _ hl _ hv
  have c1 := center 1 [0,3,5,9] (by decide) (by decide) (by decide) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro i (rfl|rfl|rfl|rfl) <;> decide)
  have c2 := center 16 [0,48,80,144] (by decide) (by decide) (by decide) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro i (rfl|rfl|rfl|rfl) <;> decide)
  have layout : ∀ y ∈ stars, y = 0 ∨ y = 1 ∨ y = 16 ∨
      (y ∈ leaves ∧ (1 ≠ y ∧ gy y 1 ∨ 16 ≠ y ∧ gy y 16)) := by
    simp only [stars,List.mem_cons,List.mem_nil_iff,or_false]
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  intro y hy
  rcases layout y hy with rfl|rfl|rfl|⟨hl,ha|ha⟩
  · exact zero
  · exact c1
  · exact c2
  · exact flood _ _ ha c1 (fromLeaf _ hl)
  · exact flood _ _ ha c2 (fromLeaf _ hl)


set_option maxRecDepth 8192 in
private def Extension_starRank (y : Y) : Nat := (0x07070606060605050606050505050402070606050605050406050504050404030606050505050404050504040404030106050504050404030504040304030302060605050505040405050404040403010605050405040403050404030403030205050404040403030404030303030200050404030403030204030302030202010606050505050404050504040404030106050504050404030504040304030302050504040404030304040303030302000504040304030302040303020302020105050404040403030404030303030200050404030403030204030302030202010404030303030202030302020202010002030102010200010102000100010000 >>> (8*y.val)) % 256

set_option maxRecDepth 8192 in
private def Extension_flipY (y : Y) (i : Fin 8) : Y :=
  ⟨y.val ^^^ 2^i.val, Nat.xor_lt_two_pow (n := 8) y.isLt
    (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

set_option maxRecDepth 8192 in
private def Extension_starParents (y : Y) : Nat := (0x0a0a13130b0b1d1c0a0a15140d0c052e010a0213010b031d010a0215010d05250a0a13130b0b1e1c0a0a16140e0c0637010a0213010b031e010a0216010e06260a0a13130b0b1d1c0a0a15140d0c052f010a0213010b031d010a0215010d05250a0a13130b0b1f1c0a0a17140f0c0700010a0213010b031f010a0217010f07270a0a13130b0b1d1c0a0a15140d0c052e010a0213010b031d010a0215010d05250a0a13130b0b1e1c0a0a16140e0c0600010a0213010b031e010a0216010e06260a0a13130b0b1d1c0a0a15140d0c0500010a0213010b031d010a0215010d05250a0a13130b0b1c1c0a0a14140c0c04000a0113020b0100030a01000200010000 >>> (8*y.val)) % 256

set_option maxRecDepth 8192 in
private def Extension_starI (y : Y) : Fin 8 := Fin.ofNat 8 (Extension_starParents y / 8)
set_option maxRecDepth 8192 in
private def Extension_starJ (y : Y) : Fin 8 := Fin.ofNat 8 (Extension_starParents y % 8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private def Extension_starCheck (y : Y) : Bool := decide (y ∈ stars ∨
    Extension_flipY y (Extension_starI y) ≠ Extension_flipY y (Extension_starJ y) ∧ Extension_starRank (Extension_flipY y (Extension_starI y)) < Extension_starRank y ∧
    Extension_starRank (Extension_flipY y (Extension_starJ y)) < Extension_starRank y)

set_option maxRecDepth 8192 in
private theorem Extension_starWitness (y : Y) : Extension_starCheck y = true := by
  have cert : (List.range 256).all (fun n => Extension_starCheck (Fin.ofNat 256 n)) = true := by rfl
  simpa using List.all_eq_true.mp cert y.val (List.mem_range.mpr y.isLt)

set_option maxRecDepth 8192 in
theorem stars_fill : Fills 2 gy (· ∈ stars) := by
  intro P hc hs y
  induction ht : Extension_starRank y using Nat.strong_induction_on generalizing y with
  | h t ih =>
    rcases of_decide_eq_true (Extension_starWitness y) with hy|⟨hij,hi,hj⟩
    · exact hs _ hy
    · have act (k : Fin 8) (hk : Extension_starRank (Extension_flipY y k) < Extension_starRank y) :
          gy y (Extension_flipY y k) ∧ P (Extension_flipY y k) :=
        ⟨⟨k,rfl⟩,ih _ (ht ▸ hk) _ rfl⟩
      apply hc y [Extension_flipY y (Extension_starI y),Extension_flipY y (Extension_starJ y)] (by simp [hij]) (by simp)
      simp [act _ hi,act _ hj]


set_option maxRecDepth 8192 in
theorem plane_three : Fills 3 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars) := by
  intro P hc hs
  have zero : ∀ y, P (0,y) := fun y => hs _ (Or.inl rfl)
  have extend (z i : Z) (h : i ≠ z ∧ gz z i) (full : ∀ y, P (i,y)) : ∀ y, P (z,y) := by
    refine stars_fill _ (lower hc z [i] (by simp) (by simp) ?_) ?_
    · simpa using And.intro h.1 (And.intro h.2 full)
    · intro y hy
      exact hs _ (Or.inr hy)
  have p1 := extend 1 0 (by decide) zero
  have p2 := extend 2 0 (by decide) zero
  have p4 := extend 4 0 (by decide) zero
  have p3 := extend 3 1 (by decide) p1
  have p5 := extend 5 1 (by decide) p1
  have p6 := extend 6 2 (by decide) p2
  have p7 := extend 7 3 (by decide) p3
  rintro ⟨z,y⟩
  exact Extension_enum8 (fun z => P (z,y)) (zero y) (p1 y) (p2 y) (p3 y) (p4 y)
    (p5 y) (p6 y) (p7 y) z

set_option maxRecDepth 8192 in
private def Extension_reorder {X : Type*} : X × (Z × Y) → Y × (Z × X) :=
  fun p => (p.2.2,p.2.1,p.1)

set_option maxRecDepth 8192 in
private theorem Extension_plane_closed {X : Type*} {g : Rel X} {P : Y × (Z × X) → Prop}
    (hc : Closed 4 (Box gy (Box gz g)) P) :
    Closed 4 (Box g (Box gz gy)) (fun v => P (Extension_reorder v)) := by
  apply closed_map hc Extension_reorder
  · rintro ⟨x,z,y⟩ ⟨x',z',y'⟩ h
    simpa [Extension_reorder, and_comm, and_left_comm, and_assoc] using h
  · rintro ⟨x,z,y⟩ ⟨x',z',y'⟩ (⟨hx,hp⟩ | ⟨rfl,⟨hz,he⟩|⟨he,hy⟩⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact Or.inr ⟨rfl, Or.inr ⟨rfl,hx⟩⟩
    · exact Or.inr ⟨he, Or.inl ⟨hz,rfl⟩⟩
    · exact Or.inl ⟨hy,Prod.ext he rfl⟩


set_option maxRecDepth 8192 in
theorem extension {X : Type*} {g : Rel X} {o : X} {L : X → Prop}
    {old : Z × X → Prop} {patch : Z × Y → Prop}
    (loopless : ∀ x, ¬g x x) (ho : L o) (one : Fills 1 g (· = o)) (two : Fills 2 g L)
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ old v))
    (patchOK : Fills 4 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars ∨ patch v)) :
    Fills 4 (Box gy (Box gz g)) (fun v => v.2.1 = 0 ∨ paid o L old patch v) := by
  intro P hc hs
  have star := Extension_full_stars ho one two base P hc hs
  have hp := Extension_plane_closed hc
  let Q : X → Prop := fun x => ∀ v : Z × Y, P (v.2,v.1,x)
  have free (x : X) (v : Z × Y) (hv : v.1 = 0 ∨ v.2 ∈ stars) : P (v.2,v.1,x) :=
    hv.elim (fun h => hs _ (Or.inl h)) (fun h => star _ h _)
  have start : Q o := by
    apply patchOK _ (lower hp o [] (by simp) (by simp) (by simp))
    intro v hv
    rcases hv with hz|hy|h
    · exact free o v (Or.inl hz)
    · exact free o v (Or.inr hy)
    · exact hs _ (Or.inr (Or.inr (Or.inr ⟨h,rfl⟩)))
  have walk : Closed 1 g Q := by
    intro x s _ hn hall
    cases s with
    | nil => simp at hn
    | cons i t =>
      obtain ⟨h,full⟩ := hall i (by simp)
      have ne : i ≠ x := fun he => loopless x (he ▸ h)
      apply plane_three _ (lower hp x [i] (by simp) (by simp) ?_) (free x)
      simpa [Q,Extension_reorder] using And.intro ne (And.intro h full)
  have all := one Q walk (fun _ he => he ▸ start)
  rintro ⟨y,z,x⟩
  exact all x (z,y)

end Hypercube.Extension

end
section

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

abbrev Cube (d : Nat) := Fin d → Bool
abbrev zeroCube {d : Nat} : Cube d := fun _ => false
abbrev adj (d : Nat) := (hypercube d).Adj

structure Family (n : Nat) where
  paid : Finset (Cube 3 × Cube n)
  cost : paid.card ≤ Budget.marked n
  fills : Extension.Fills 4 (Extension.Box (adj 3) (adj n)) (fun v => v.1 = zeroCube ∨ v ∈ paid)
  outer : Fin 4 → Cube 3
  helper : Fin 4 → Cube n
  placed : ∀ i, (outer i,helper i) ∈ paid
  single : ∀ i, adj 3 zeroCube (outer i)
  low : ∀ i j, j.val < 4 → helper i j = decide (i.val = j.val)
  zeros : ∀ i j, 12 ≤ n → n-8 ≤ j.val → helper i j = false
  only : ∀ v ∈ paid, adj 3 zeroCube v.1 → ∃ i, v = (outer i,helper i)
  outside : ∀ v ∈ paid, v.1 ≠ zeroCube

end Hypercube.MarkedFamily

end
section

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

def decode (n x : Nat) : Cube 3 × Cube n :=
  (fun i => x.testBit (n+i.val), bits n x)

theorem decode_inj {n a b : Nat} (ha : a < 2^(n+3)) (hb : b < 2^(n+3))
    (h : decode n a = decode n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
  by_cases ht : i < n+3
  · have hh := congrFun (congrArg Prod.fst h) (⟨i-n,by omega⟩ : Fin 3)
    change a.testBit (n+(i-n)) = b.testBit (n+(i-n)) at hh
    simpa [show n+(i-n)=i by omega] using hh
  · have H : 2^(n+3) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le H), Nat.testBit_lt_two_pow (hb.trans_le H)]

theorem decode_surj (n : Nat) : Function.Surjective (fun x : Fin (2^(n+3)) => decode n x.val) := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
  exact ⟨fun a b h => Fin.ext (decode_inj a.isLt b.isLt h),by simp [Fintype.card_pi_const,pow_add,Nat.mul_comm]⟩

theorem decode_adj {n x y : Nat} (h : y ∈ Marked.neighbors (n+3) x) :
    (adj 3 (decode n x).1 (decode n y).1 ∧ (decode n x).2 = (decode n y).2) ∨
    ((decode n x).1 = (decode n y).1 ∧ adj n (decode n x).2 (decode n y).2) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hb := List.mem_range.mp hi
  by_cases hn : i < n
  · right
    refine ⟨?_,bits_flip_adj n x i hn⟩
    funext j
    simp [decode,Nat.testBit_xor,Nat.testBit_two_pow,show i ≠ n+j.val by omega]
  · left
    have H : DiffOne (decode n x).1 (decode n (x ^^^ 2^i)).1 := by
      refine ⟨⟨i-n,by omega⟩, ?_, ?_⟩
      · simp [decode,Nat.testBit_xor,Nat.testBit_two_pow,show n+(i-n)=i by omega]
      · intro j hj
        have hh : i ≠ n+j.val := by
          intro e
          apply hj
          exact Fin.ext (by change j.val = i-n; omega)
        simp [decode,Nat.testBit_xor,Nat.testBit_two_pow,hh]
    refine ⟨⟨fun he => H.choose_spec.1 (congrFun he _), Or.inl H⟩,?_⟩
    funext j
    simp [decode,bits,Nat.testBit_xor,Nat.testBit_two_pow,show i ≠ j.val by omega]

theorem decode_low {n x : Nat} (h : x < 2^n) : (decode n x).1 = zeroCube := by
  funext j
  have hh : 2^n ≤ 2^(n+j.val) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.testBit_lt_two_pow (h.trans_le hh)

theorem adj_of_diffOne {d} {a b : Cube d} (h : DiffOne a b) : adj d a b :=
  ⟨fun he => h.choose_spec.1 (congrFun he _), Or.inl h⟩

theorem diffOne_of_adj {d} {a b : Cube d} (h : adj d a b) : DiffOne a b := by
  rcases h.2 with h|h
  · exact h
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi.symm,fun j hj => (h j hj).symm⟩

end Hypercube.MarkedFamily

end
section

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

instance baseDecDiff {d} (a b : Cube d) : Decidable (DiffOne a b) :=
  inferInstanceAs (Decidable (∃ i : Fin d, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j))

def basePaid (n : Nat) (l : List Nat) : Finset (Cube 3 × Cube n) :=
  (l.map (decode n)).toFinset

theorem baseFills {n l} (h : Marked.MarkedBase n l) :
    Extension.Fills 4 (Extension.Box (adj 3) (adj n)) (fun v => v.1 = zeroCube ∨ v ∈ basePaid n l) := by
  intro P hc hs v
  have claim {x} (act : Marked.Active (n+3) (Marked.markedSeed n l) x) : P (decode n x) := by
    induction act with
    | start hb hseed =>
      rcases Bool.or_eq_true_iff.mp hseed with free|paid
      · exact hs _ (Or.inl (decode_low (of_decide_eq_true free)))
      · exact hs _ (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp paid,rfl⟩)))
    | spread hx s hd hk hn _ ih =>
      apply hc _ (s.map (decode n)) (hd.map_on ?_) (by simpa using hk)
      · intro w hw
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
        exact ⟨decode_adj (hn j hj), ih j hj⟩
      · intro i hi j hj
        exact decode_inj (Marked.neighbor_bound hx (hn _ hi)) (Marked.neighbor_bound hx (hn _ hj))
  obtain ⟨x,rfl⟩ := decode_surj n v
  exact claim (h.2.2.2.2 x x.isLt)

def BaseChecks (n : Nat) (l : List Nat) (w : Fin 4 → Nat) : Prop :=
  (∀ i, w i ∈ l ∧ DiffOne zeroCube (decode n (w i)).1 ∧
    ∀ j : Fin n, j.val < 4 → (decode n (w i)).2 j = decide (i.val = j.val)) ∧
  ∀ x ∈ l, (decode n x).1 ≠ zeroCube ∧ (DiffOne zeroCube (decode n x).1 → ∃ i, x = w i)

def buildBase {n l} (h : Marked.MarkedBase n l) (hn : n < 12)
    (w : Fin 4 → Nat) (hc : BaseChecks n l w) : Family n where
  paid := basePaid n l
  cost := by
    change (l.map (decode n)).toFinset.card ≤ _
    exact (List.toFinset_card_le (l.map (decode n))).trans (by simp [h.2.1, Budget.marked])
  fills := baseFills h
  outer i := (decode n (w i)).1
  helper i := (decode n (w i)).2
  placed i := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,(hc.1 i).1,rfl⟩)
  single i := adj_of_diffOne (hc.1 i).2.1
  low i := (hc.1 i).2.2
  zeros := by intro i j hh; omega
  only v hv ha := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨i,rfl⟩ := (hc.2 _ hx).2 (diffOne_of_adj ha)
    exact ⟨i,rfl⟩
  outside v hv := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (hc.2 _ hx).1

end Hypercube.MarkedFamily

end
section

namespace Hypercube.MarkedFamily

def base4 : Family 4 := buildBase Marked.marked4 (by decide)
  ![17,18,36,72] (by unfold BaseChecks; decide +kernel)

def base6 : Family 6 := buildBase Marked.marked6 (by decide)
  ![81,114,132,312] (by unfold BaseChecks; decide +kernel)

def base8 : Family 8 := buildBase Marked.marked8 (by decide)
  ![369,258,740,1272] (by unfold BaseChecks; decide +kernel)

def base10 : Family 10 := buildBase Marked.marked10 (by decide)
  ![1169,1266,2756,4984] (by unfold BaseChecks; decide +kernel)

end Hypercube.MarkedFamily

end
section

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Extension

noncomputable def wordEquiv (d : Nat) : Fin (2^d) ≃ Cube d :=
  Equiv.ofBijective (fun x => Hypercube.bits d x.val)
    ⟨fun _ _ h => Fin.ext (bits_inj (by omega) (by omega) h), bits_surj d⟩

@[simp] theorem word_apply (d) (x : Fin (2^d)) : wordEquiv d x = Hypercube.bits d x.val := rfl
@[simp] theorem word_zero (d) : wordEquiv d 0 = zeroCube := by
  funext i
  simp [Hypercube.bits,zeroCube]

theorem word_edge {d} {x y : Fin (2^d)} (h : Extension.bits d x y) :
    adj d (wordEquiv d x) (wordEquiv d y) := by
  obtain ⟨i,hi⟩ := h
  simp only [word_apply,hi]
  exact bits_flip_adj _ _ _ i.isLt

private instance MarkedTransport_decDiff {d} (a b : Cube d) : Decidable (DiffOne a b) :=
  inferInstanceAs (Decidable (∃ i : Fin d, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j))

theorem outer_edge {x y : Z} (h : adj 3 (wordEquiv 3 x) (wordEquiv 3 y)) : gz x y := by
  have hh : ∀ a b : Z, DiffOne (Hypercube.bits 3 a.val) (Hypercube.bits 3 b.val) → gz a b := by decide
  exact hh x y (diffOne_of_adj h)

theorem outer_special {x : Z} (h : wordEquiv 3 x = zeroCube ∨ adj 3 zeroCube (wordEquiv 3 x)) :
    x ∈ ([0,1,2,4] : List Z) := by
  rcases h with h|h
  · have he := (wordEquiv 3).injective (h.trans (word_zero 3).symm)
    simp [he]
  · have HE := outer_edge (x := 0) (y := x) (by rw [word_zero]; exact h)
    exact (by decide : ∀ i : Z, gz 0 i → i ∈ ([0,1,2,4] : List Z)) _ HE

noncomputable def pairCoords (m : Nat) : Fin (2*m) ≃ Fin m × Bool :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

noncomputable def innerEquiv (m : Nat) : Inner m ≃ Cube (2*m) where
  toFun s j := decide (pairCoords m j ∈ s)
  invFun x := Finset.univ.filter (fun c => x ((pairCoords m).symm c))
  left_inv s := by ext c; simp
  right_inv x := by funext j; simp

@[simp] theorem inner_apply (m) (s : Inner m) (j : Fin (2*m)) :
    innerEquiv m s j = decide (pairCoords m j ∈ s) := rfl

theorem inner_edge {m} {s t : Inner m} : flipRel s t ↔ adj (2*m) (innerEquiv m s) (innerEquiv m t) := by
  let e := pairCoords m
  have erase_edge (a : Inner m) (c) (hc : c ∈ a) :
      adj (2*m) (innerEquiv m a) (innerEquiv m (a.erase c)) := by
    apply adj_of_diffOne
    refine ⟨e.symm c, ?_, ?_⟩
    · simp [inner_apply, e, hc]
    · intro j hj
      have hne : pairCoords m j ≠ c := fun eq => hj (e.injective (eq.trans (e.apply_symm_apply _).symm))
      simp [inner_apply,hne]
  constructor
  · rintro (⟨c,hc,rfl⟩|⟨c,hc,rfl⟩)
    · exact erase_edge _ _ hc
    · exact (erase_edge _ _ hc).symm
  · intro h
    obtain ⟨j,hj,ho⟩ := diffOne_of_adj h
    have same (c) (hc : c ≠ e j) : c ∈ s ↔ c ∈ t := by
      have hne : e.symm c ≠ j := fun eq => hc ((e.apply_symm_apply c).symm.trans (congrArg e eq))
      simpa [e] using ho (e.symm c) hne
    by_cases hs : e j ∈ s
    · have ht : e j ∉ t := by intro ht; exact hj (by simp only [inner_apply,show pairCoords m j ∈ s from hs,show pairCoords m j ∈ t from ht])
      left
      refine ⟨e j,hs,?_⟩
      ext c
      by_cases he : c = e j
      · subst c; simp [ht]
      · simp [he,same c he]
    · have ht : e j ∈ t := by by_contra hn; exact hj (by simp [inner_apply,show pairCoords m j ∉ s from hs,show pairCoords m j ∉ t from hn])
      right
      refine ⟨e j,ht,?_⟩
      ext c
      by_cases he : c = e j
      · subst c; simp [hs]
      · simp [he,same c he]

variable {k t : Nat}

theorem appendAcross {a b : Cube k} (x : Cube t) (h : (hypercube k).Adj a b) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append b x) := by
  obtain ⟨i,hi,hr⟩ := diffOne_of_adj h
  apply adj_of_diffOne
  refine ⟨Fin.castAdd t i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q hq => ?_) (fun q _ => ?_) j
  · simp only [Fin.append_left]
    exact hr q (fun e => hq (congrArg (Fin.castAdd t) e))
  · simp

theorem appendWithin (a : Cube k) {x y : Cube t} (h : (hypercube t).Adj x y) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append a y) := by
  obtain ⟨i,hi,hr⟩ := diffOne_of_adj h
  apply adj_of_diffOne
  refine ⟨Fin.natAdd k i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q _ => ?_) (fun q hq => ?_) j
  · simp
  · simp only [Fin.append_right]
    exact hr q (fun e => hq (congrArg (Fin.natAdd k) e))


end Hypercube.MarkedFamily

end
section

namespace Hypercube.MarkedFamily
open Extension

private theorem MarkedLift_mapFills {V W} {r : Nat} {g : Rel V} {h : Rel W} {S : V → Prop} {T : W → Prop}
    (e : V ≃ W) (fill : Fills r g S) (edge : ∀ a b, g a b → h (e a) (e b))
    (start : ∀ a, S a → T (e a)) : Fills r h T := by
  intro P hc hs w
  obtain ⟨v,rfl⟩ := e.surjective w
  apply fill (P ∘ e) (closed_map hc e e.injective edge) _ v
  exact fun a ha => hs _ (start a ha)

private noncomputable def MarkedLift_oldEquiv (m : Nat) :
    Z × Inner m ≃ Cube 3 × Cube (2*m) := (wordEquiv 3).prodCongr (innerEquiv m)

private def MarkedLift_rearrange {X} : Y × (Z × X) ≃ Z × (X × Y) where
  toFun p := (p.2.1,p.2.2,p.1)
  invFun p := (p.2.2,p.1,p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def MarkedLift_newEquiv (m : Nat) :
    Y × (Z × Inner m) ≃ Cube 3 × Cube (2*m+8) :=
  MarkedLift_rearrange.trans ((wordEquiv 3).prodCongr
    (((innerEquiv m).prodCongr (wordEquiv 8)).trans (Fin.appendEquiv (2*m) 8)))

private theorem MarkedLift_oldEdge {m} (v w : Z × Inner m)
    (h : Box (adj 3) (adj (2*m)) (MarkedLift_oldEquiv m v) (MarkedLift_oldEquiv m w)) : Box gz flipRel v w := by
  rcases h with ⟨hz,hx⟩|⟨hz,hx⟩
  · exact Or.inl ⟨outer_edge hz,(innerEquiv m).injective hx⟩
  · exact Or.inr ⟨(wordEquiv 3).injective hz,inner_edge.mpr hx⟩

private theorem MarkedLift_newEdge {m} (v w : Y × (Z × Inner m))
    (h : Box gy (Box gz flipRel) v w) : Box (adj 3) (adj (2*m+8)) (MarkedLift_newEquiv m v) (MarkedLift_newEquiv m w) := by
  rcases v with ⟨y,z,s⟩
  rcases w with ⟨b,c,t⟩
  rcases h with ⟨hy,hp⟩|⟨hy,⟨hz,hst⟩|⟨hz,hst⟩⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact Or.inr ⟨rfl,appendWithin _ (word_edge hy)⟩
  · dsimp at hy hz hst
    subst b; subst t
    exact Or.inl ⟨word_edge hz,rfl⟩
  · dsimp at hy hz hst
    subst b; subst c
    exact Or.inr ⟨rfl,appendAcross _ (inner_edge.mp hst)⟩

abbrev ExtensionStep (m : Nat) := ∀ old : Finset (Z × Inner m),
  Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ v ∈ old) →
    ∃ S : Finset (Y × (Z × Inner m)),
      S.card = old.card + 6*(2*m)+39 ∧
      (∀ v, v.2.1 ∈ ([0,1,2,4] : List Z) → (v ∈ S ↔ v.1 = 0 ∧ v.2 ∈ old)) ∧
      Fills 4 (Box gy (Box gz flipRel)) (fun v => v.2.1 = 0 ∨ v ∈ S)

theorem liftFamily (m : Nat) (hm : 4 ≤ 2*m) (F : Family (2*m)) (step : ExtensionStep m) :
    Nonempty (Family (2*m+8)) := by
  classical
  let e := MarkedLift_oldEquiv m
  let f := MarkedLift_newEquiv m
  let old := F.paid.map e.symm.toEmbedding
  have memOld (v) : v ∈ old ↔ e v ∈ F.paid := by simp [old]
  have base : Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ v ∈ old) := by
    apply MarkedLift_mapFills e.symm F.fills
    · intro a b h
      apply MarkedLift_oldEdge
      simpa only [← show e = MarkedLift_oldEquiv m from rfl, Equiv.apply_symm_apply] using h
    · intro a ha
      rcases ha with hz|hh
      · left
        apply (wordEquiv 3).injective
        change wordEquiv 3 ((wordEquiv 3).symm a.1) = wordEquiv 3 0
        rw [Equiv.apply_symm_apply, word_zero]
        exact hz
      · exact Or.inr ((memOld _).mpr (by simpa using hh))
  obtain ⟨S,hc,hs,hfill⟩ := step old base
  let paid := S.map f.toEmbedding
  have memNew (v) : f v ∈ paid ↔ v ∈ S := by simp [paid]
  let H (i : Fin 4) := Fin.append (F.helper i) (zeroCube : Cube 8)
  have f_apply (y z s) :
      f (y,z,s) = (wordEquiv 3 z, Fin.append (innerEquiv m s) (wordEquiv 8 y)) := rfl
  refine ⟨⟨paid, ?_, ?_, F.outer, H, ?_, F.single, ?_, ?_, ?_, ?_⟩⟩
  · rw [Budget.marked_step]
    have hc' : S.card = F.paid.card + 6*(2*m)+39 := by simpa [old] using hc
    simpa [paid,hc'] using Nat.add_le_add_right (Nat.add_le_add_right F.cost (6*(2*m))) 39
  · apply MarkedLift_mapFills f hfill MarkedLift_newEdge
    rintro ⟨y,z,s⟩ (hz|hv)
    · left; change wordEquiv 3 z = zeroCube; change z = 0 at hz; subst z; exact word_zero 3
    · exact Or.inr ((memNew _).mpr hv)
  · intro i
    let z := (wordEquiv 3).symm (F.outer i)
    let s := (innerEquiv m).symm (F.helper i)
    have hz : wordEquiv 3 z = F.outer i := Equiv.apply_symm_apply _ _
    have ht : innerEquiv m s = F.helper i := Equiv.apply_symm_apply _ _
    have hspec := outer_special (x := z) (Or.inr (by rw [hz]; exact F.single i))
    have mem : (0,z,s) ∈ S := (hs _ hspec).mpr ⟨rfl,(memOld _).mpr (by
      change (wordEquiv 3 z, innerEquiv m s) ∈ F.paid
      simpa [hz,ht] using F.placed i)⟩
    simpa only [f_apply,hz,ht,word_zero,H] using (memNew _).mpr mem
  · intro i j hj
    let q : Fin (2*m) := ⟨j.val, by omega⟩
    change Fin.append (F.helper i) zeroCube (Fin.castAdd 8 q) = _
    rw [Fin.append_left]
    exact F.low i q hj
  · intro i j _ hj
    let q : Fin 8 := ⟨j.val-(2*m),by omega⟩
    have he : j = Fin.natAdd (2*m) q := Fin.ext (by change j.val = 2*m + (j.val-2*m); omega)
    rw [he]
    exact Fin.append_right _ _ _
  · intro v hv hadj
    obtain ⟨⟨y,z,s⟩,rfl⟩ := f.surjective v
    change adj 3 zeroCube (wordEquiv 3 z) at hadj
    have hsites := (hs (y,z,s) (outer_special (Or.inr hadj))).mp ((memNew _).mp hv)
    obtain ⟨rfl,hold⟩ := hsites
    obtain ⟨i,hi⟩ := F.only _ ((memOld _).mp hold) hadj
    obtain ⟨hz,hx⟩ := Prod.mk.inj (show (wordEquiv 3 z,innerEquiv m s) = _ from hi)
    exact ⟨i,by simp only [f_apply,H,hz,hx,word_zero]⟩
  · intro v hv he
    obtain ⟨⟨y,z,s⟩,rfl⟩ := f.surjective v
    change wordEquiv 3 z = zeroCube at he
    have hold := ((hs (y,z,s) (outer_special (Or.inl he))).mp ((memNew _).mp hv)).2
    exact F.outside _ ((memOld _).mp hold) he

end Hypercube.MarkedFamily

end
section

namespace Hypercube.Marked

-- Each leaf of the proof checks at most 256 vertices. Keeping these as
-- separate kernel reductions bounds the temporary memory for the largest cube.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem MarkedPatch_joinBlocks {p : Nat → Bool} {k a : Nat}
    (l : checkBlock p k a = true) (r : checkBlock p k (a + 2^k) = true) :
    checkBlock p (k+1) a = true := Bool.and_eq_true_iff.mpr ⟨l,r⟩




set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def patch : List Nat := [813, 847, 964, 982, 995, 1314, 1325, 1326, 1331, 1333, 1348, 1376, 1379, 1410, 1546, 1566, 1591, 1675, 1686, 1716, 2044]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def star : List Nat := [0, 1, 3, 5, 9, 16, 48, 80, 144]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def patchSeed (x : Nat) : Bool :=
  decide (x < 256) || star.contains (x % 256) || patch.contains x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem patch_properties : patch.Nodup ∧ patch.length = 21 ∧
    ∀ x ∈ patch, x < 2048 ∧ x % 256 ∉ star ∧ x / 256 ∈ [3, 5, 6, 7] := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def MarkedPatch_rankPatch : Table :=
(.fork
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x47303400483135004829010049280200322f3300333034002f2a020000000000)
(.leaf 0x46413d2a47323e2b47420001482903023f403c293e313d2a4041030200000000))
(.fork
(.leaf 0x4600000047000000470000004800000031000000320000003000000000000000)
(.leaf 0x45423e0046273f00464305004726040040413d003f263e004142040000000000)))
(.fork
(.fork
(.leaf 0x4e4f4d184b444c054f504e174c454d044f503c1944433d0650513b1800000000)
(.leaf 0x4d4e4c2b4a454b2c4e4f4d164b464c0d4e4f3d2a45443e2b4f503c1700000000))
(.fork
(.leaf 0x4f504e4f4a454b2450514f504b464c1550514f5045443e255152505100000000)
(.leaf 0x4e4f4d4e49464a2d4f504e4f4a474b164f504e4f46453f2c50514f5000000000))))
(.fork
(.fork
(.fork
(.leaf 0x462f332247303421472e001348291312002e3223342f33222e2d151400000000)
(.leaf 0x45423e2946313f2a46431514472a141140413d283f303e294142161500000000))
(.fork
(.leaf 0x452c322346233322462d151447241413302b3124332432232f2c161500000000)
(.leaf 0x44433f2445004023454416154625151241423e2540253f244243171600000000)))
(.fork
(.fork
(.leaf 0x4d4e4c214a454b204e4f4d164b464c114e4f3b2245443c214f503a1700000000)
(.leaf 0x4c4d4b2a49464a2b4d4e4c154a474b104d4e3e2946453f2a4e4f3b1600000000))
(.fork
(.leaf 0x4e4f4d4e49464a234f504e4f4a474b144f504e4f46453d2450514f5000000000)
(.leaf 0x4e4c4d4847492c4e4f4d4e49484a154e4f4d4e4746402b4f504e4f00000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x4831370449323803490036014a27370233303405343135043229330200000000)
(.leaf 0x47403c2b48333d2c48413500492836033e3f3b2a3d323c2b3f40340300000000))
(.fork
(.leaf 0x47283823482739224827370c4926380b32293324332634233128320b00000000)
(.leaf 0x46413d2647283e254742360b4827370a3f403c273e273d264041330a00000000)))
(.fork
(.fork
(.leaf 0x4f504e194c434d0050514f184d444e0350513b1a43423c0551523a1900000000)
(.leaf 0x4e4f4d2c4b444c2d4f504e174c454d0e4f503c2b44433d2c50513b1800000000))
(.fork
(.leaf 0x50514f504b444c23515250514c454d145152505144433d245253515200000000)
(.leaf 0x4f504e4f4a454b2e50514f504b464c1550514f5045443e2d5152505100000000))))
(.fork
(.fork
(.fork
(.leaf 0x4730382148313920482d371649283811322f332235303421312c321700000000)
(.leaf 0x46413d2a47323e2b47423615482937103f403c293e313d2a4041331600000000))
(.fork
(.leaf 0x462b392447003a21472c381748253912002a322534253324302b311800000000)
(.leaf 0x45423e2546273f24464337164726381140413d263f263e254142321700000000)))
(.fork
(.fork
(.leaf 0x4e4f4d204b444c1f4f504e174c454d104f503a2144433b205051391800000000)
(.leaf 0x4d4e4c2b4a454b2c4e4f4d004b464c0f4e4f3d2a45443e2b4f503a1700000000))
(.fork
(.leaf 0x4f504e4f4a454b0050514f504b464c1350514f5045443c255152505100000000)
(.leaf 0x4e4f4d4e49464a2d4f504e4f4a474b144f504e4f46453f2c50514f5000000000))))))
(.fork
(.fork
(.fork
(.fork
(.fork
(.leaf 0x48433b0049423c00494438004a43390041423a0040413b004243370000000000)
(.leaf 0x47443c2948433d2a484537064944380540413b283f403c294142360500000000))
(.fork
(.leaf 0x47443c2548433d244845390a49443a0942433b2641423c254344380900000000)
(.leaf 0x46453d2647443e25474638074845390841423c2740413d264243370800000000)))
(.fork
(.fork
(.leaf 0x4f504e004c434d0050514f004d444e0050513b0043423c0051523a0000000000)
(.leaf 0x4e4f4d2a4b444c2b4f504e0b4c454d0c4f503c2944433d2a50513b0a00000000))
(.fork
(.leaf 0x50514f504b444c25515250514c454d165152505144433d265253515200000000)
(.leaf 0x4f504e4f4a454b2c50514f504b464c1750514f5045443e2b5152505100000000))))
(.fork
(.fork
(.fork
(.leaf 0x47443a0048433b004845390049443a004243390041423a004344380000000000)
(.leaf 0x46453d2847443e29474638074845390841423c2740413d284243370800000000))
(.fork
(.leaf 0x46453b2447443c2347463a0b48453b0a43443a2542433b244445390a00000000)
(.leaf 0x47463e2546453f244847390047463a0942433d2641423e254344380900000000)))
(.fork
(.fork
(.leaf 0x4e4f4d0c4b444c0d4f504e0b4c454d0c4f503a0b44433b0c5051390a00000000)
(.leaf 0x4d4e4c294a454b2a4e4f4d004b464c0d4e4f3d0045443e294f503a0900000000))
(.fork
(.leaf 0x4f504e4f4a454b2450514f504b464c1550514f5045443c255152505100000000)
(.leaf 0x4e4f4d4e49464a2b4f504e4f4a474b164f504e4f46453f2a50514f5000000000)))))
(.fork
(.fork
(.fork
(.fork
(.leaf 0x49423a004a413b004a4337004b423800404139003f403a004142360000000000)
(.leaf 0x48433b2a49423c2b494400014a43370400403a293e3f3b2a4041350400000000))
(.fork
(.leaf 0x48433b2449423c234944380b4a43390a41423a2540413b244243370a00000000)
(.leaf 0x47443c2748433d26484537004944380940413b283f403c274142360900000000)))
(.fork
(.fork
(.leaf 0x50514f1a4d004e01515250194e434f0251523a1b42413b025253391a00000000)
(.leaf 0x4f504e2b4c434d2c50514f184d444e0d50513b2a43423c2b51523a1900000000))
(.fork
(.leaf 0x515250514c434d24525351524d444e155253515243423c255354525300000000)
(.leaf 0x50514f504b444c2d515250514c454d165152505144433d2c5253515200000000))))
(.fork
(.fork
(.fork
(.leaf 0x4843391e49423a1f494438174a43390c4142381d4041391e4243371800000000)
(.leaf 0x47443c2948433d2a484537164944380b40413b283f403c294142361700000000))
(.fork
(.leaf 0x47443a2548433b224845391849443a0b4243392641423a254344381900000000)
(.leaf 0x46453d2647443e00474638174845390a41423c2740413d264243371800000000)))
(.fork
(.fork
(.leaf 0x4f504e1d4c434d1e50514f184d444e0d5051001c43423a1d5152381900000000)
(.leaf 0x4e4f4d2a4b444c2b4f504e174c454d0e4f503c2944433d2a5051391800000000))
(.fork
(.leaf 0x50514f504b444c23515250514c454d145152505144433b265253515200000000)
(.leaf 0x4f504e4f4a454b2c50514f504b464c1550514f5045443e2b5152505100000000)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem MarkedPatch_certPatch : checkBlock (verifyAt 11 patchSeed MarkedPatch_rankPatch.get) 11 0 = true := by
  iterate 3 all_goals apply MarkedPatch_joinBlocks
  all_goals decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem patch_active : ∀ x < 2^11, Active 11 patchSeed x := certified MarkedPatch_certPatch

end Hypercube.Marked

end
section


namespace Hypercube.Extension




set_option maxRecDepth 8192 in
def decode (n : Nat) : Z × Y := (Fin.ofNat 8 (n/256), Fin.ofNat 256 n)
set_option maxRecDepth 8192 in
def encode (p : Z × Y) : Nat := p.1.val * 256 + p.2.val

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_encode_decode (h : n < 2048) : encode (decode n) = n := by
  simp only [decode,encode, Fin.val_ofNat]
  omega

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_decode_encode (p : Z × Y) : decode (encode p) = p := by
  obtain ⟨⟨z,hz⟩,⟨y,hy⟩⟩ := p
  apply Prod.ext <;> apply Fin.ext <;> simp only [decode, encode, Fin.val_ofNat] <;> omega

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_decode_edge (hx : x < 2048) (hn : w ∈ Marked.neighbors 11 x) :
    Box gz gy (decode x) (decode w) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  have hib := List.mem_range.mp hi
  have hxw : x ^^^ 2^i < 2048 := Nat.xor_lt_two_pow (n := 11) hx
    (Nat.pow_lt_pow_right (by decide) hib)
  have divEq : (x ^^^ 2^i)/256 = x/256 ^^^ (2^i / 256) := Nat.xor_div_two_pow (n := 8)
  have modEq : (x ^^^ 2^i)%256 = x%256 ^^^ (2^i % 256) := Nat.xor_mod_two_pow (n := 8)
  have zd : (decode x).1.val = x/256 := by simp only [decode,Fin.val_ofNat]; omega
  have wd : (decode (x ^^^ 2^i)).1.val = (x ^^^ 2^i)/256 := by
    simp only [decode,Fin.val_ofNat]; omega
  by_cases h : i < 8
  · have hh : 2^i < 256 := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    right
    refine ⟨Fin.ext ?_,⟨⟨i,h⟩,?_⟩⟩
    · rw [zd,wd,divEq,Nat.div_eq_of_lt hh,Nat.xor_zero]
    · change (x ^^^ 2^i)%256 = x%256 ^^^ 2^i
      simpa only [Nat.mod_eq_of_lt hh] using modEq
  · have hi8 : 2^i = 2^(i-8)*256 := by
      conv_lhs => rw [show i = (i-8)+8 by omega, pow_add]
      rfl
    left
    refine ⟨⟨⟨i-8,by omega⟩,?_⟩, Fin.ext ?_⟩
    · rw [wd,zd,divEq,hi8]
      simp
    · change x%256 = (x ^^^ 2^i)%256
      rw [modEq,hi8]
      simp

set_option maxRecDepth 8192 in
def patchSites (v : Z × Y) : Prop := encode v ∈ Marked.patch

set_option maxRecDepth 8192 in
theorem concrete_patch : Fills 4 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars ∨ patchSites v) := by
  intro P hc hs v
  have claim {x} (ha : Marked.Active 11 Marked.patchSeed x) : P (decode x) := by
    induction ha with
    | start hx h =>
      apply hs
      simp only [Marked.patchSeed,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      rcases h with (h|h)|h
      · exact Or.inl (Fin.ext (by simp only [decode,Fin.val_ofNat,Fin.val_zero]; omega))
      · right; left
        simpa [decode,stars,Marked.star,Fin.ext_iff] using h
      · exact Or.inr (Or.inr (by simpa [patchSites,ExtensionMarked_encode_decode hx] using h))
    | spread hx s hd hk hn _ ih =>
      have bound {w} (hw : w ∈ s) : w < 2048 := Marked.neighbor_bound hx (hn _ hw)
      apply hc _ (s.map decode) (hd.map_on ?_) (by simpa using hk)
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
        exact ⟨ExtensionMarked_decode_edge hx (hn i hi),ih i hi⟩
      · intro i hi j hj eq
        simpa [ExtensionMarked_encode_decode (bound hi),ExtensionMarked_encode_decode (bound hj)] using congrArg encode eq
  have hv : encode v < 2048 := by have := v.1.isLt; have := v.2.isLt; unfold encode; omega
  simpa [ExtensionMarked_decode_encode] using claim (Marked.patch_active _ hv)


set_option maxRecDepth 8192 in
theorem even_extension (m : Nat) (old : Z × Inner m → Prop)
    (base : Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ old v)) :
    Fills 4 (Box gy (Box gz flipRel))
      (fun v => v.2.1 = 0 ∨ paid ∅ (pairSeeds m) old patchSites v) := by
  apply extension (L := pairSeeds m) (o := ∅) _ (Or.inl rfl) origin_fills (pairSeeds_fills m) base concrete_patch
  intro s h
  rcases h with ⟨i,hi,he⟩|⟨i,hi,he⟩ <;> exact (Finset.erase_ssubset hi).ne he.symm


set_option maxRecDepth 8192 in
def pairFin (m : Nat) : Finset (Inner m) :=
  insert ∅ (Finset.univ.image pairSet)

set_option maxRecDepth 8192 in
theorem mem_pairFin {m : Nat} {s : Inner m} : s ∈ pairFin m ↔ pairSeeds m s := by
  simp [pairFin,pairSeeds,eq_comm]

set_option maxRecDepth 8192 in
theorem card_pairFin (m : Nat) : (pairFin m).card = m + 1 := by
  have inj : Function.Injective (pairSet (m := m)) := by
    intro i j h
    have mem : (i,false) ∈ pairSet j := h ▸ Finset.mem_insert_self _ _
    simpa [pairSet] using mem
  have ne : ∅ ∉ Finset.univ.image (pairSet (m := m)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i he
    have m' : (i,false) ∈ pairSet i := Finset.mem_insert_self _ _
    rw [he] at m'
    exact Finset.notMem_empty _ m'
  simp [pairFin,Finset.card_insert_of_notMem ne,Finset.card_image_of_injective _ inj]

set_option maxRecDepth 8192 in
def auxFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) : Finset (Z × X) :=
  insert (5,o) (({3,6} : Finset Z) ×ˢ L)

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_auxFin_card {X : Type*} [DecidableEq X] (o : X) (L : Finset X) :
    (auxFin o L).card = 2*L.card+1 := by
  have hd : (5,o) ∉ ({3,6} : Finset Z) ×ˢ L := by simp [show (5:Z) ≠ 3 by decide,show (5:Z) ≠ 6 by decide]
  simp [auxFin,Finset.card_insert_of_notMem hd,Finset.card_product,show (3:Z) ≠ 6 by decide]

set_option maxRecDepth 8192 in
private def ExtensionMarked_oldEmb (X : Type*) : (Z × X) ↪ (Y × (Z × X)) :=
  ⟨fun v => (0,v),fun _ _ h => congrArg Prod.snd h⟩

set_option maxRecDepth 8192 in
private def ExtensionMarked_patchEmb {X : Type*} (o : X) : (Z × Y) ↪ (Y × (Z × X)) :=
  ⟨fun v => (v.2,v.1,o),fun _ _ h => Prod.ext (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h)⟩

set_option maxRecDepth 8192 in
def patchFin : Finset (Z × Y) := (Marked.patch.map decode).toFinset

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_patchFacts : patchFin.card = 21 ∧ ∀ v ∈ patchFin, v.2 ∉ stars ∧
    v.1 ∉ ([0,1,2,4] : List Z) := by
  refine ⟨by decide,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have := Marked.patch_properties.2.2 i hi
  obtain ⟨hb,hn,hz⟩ := this
  have hhi : i/256 < 8 := by omega
  constructor
  · simpa [decode,stars,Marked.star,Fin.ext_iff] using hn
  · simp [decode, Fin.ext_iff,Nat.mod_eq_of_lt hhi] at *
    omega

set_option maxRecDepth 8192 in
def paidFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (old : Finset (Z × X)) :
    Finset (Y × (Z × X)) :=
  (old.map (ExtensionMarked_oldEmb X) ∪ (leaves.toFinset ×ˢ auxFin o L)) ∪ patchFin.map (ExtensionMarked_patchEmb o)

set_option maxRecDepth 8192 in
theorem paidFin_card {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (old : Finset (Z × X)) :
    (paidFin o L old).card = old.card + 6*(2*L.card+1)+21 := by
  have cross : Disjoint (old.map (ExtensionMarked_oldEmb X)) (leaves.toFinset ×ˢ auxFin o L) := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact (by decide : (0:Y) ∉ leaves) (List.mem_toFinset.mp (Finset.mem_product.mp hm).1)
  have later : Disjoint (old.map (ExtensionMarked_oldEmb X) ∪ leaves.toFinset ×ˢ auxFin o L)
      (patchFin.map (ExtensionMarked_patchEmb o)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hm
    have h := (ExtensionMarked_patchFacts.2 w hw).1
    apply h
    rcases Finset.mem_union.mp hv with hold|haux
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hold
      have he : (0:Y) = w.2 := congrArg Prod.fst hj
      rw [← he]
      decide
    · have hleaf : w.2 ∈ leaves := List.mem_toFinset.mp (Finset.mem_product.mp haux).1
      exact (by decide : ∀ i ∈ leaves, i ∈ stars) _ hleaf
  rw [paidFin,Finset.card_union_of_disjoint later,Finset.card_union_of_disjoint cross]
  simp [Finset.card_product,ExtensionMarked_auxFin_card,show leaves.toFinset.card = 6 by decide,ExtensionMarked_patchFacts.1]

set_option maxRecDepth 8192 in
theorem marked_sites {X : Type*} {o : X} {L : X → Prop} {old : Z × X → Prop}
    {v : Y × (Z × X)} (hz : v.2.1 ∈ ([0,1,2,4] : List Z)) :
    paid o L old patchSites v ↔ v.1 = 0 ∧ old v.2 := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨_,ha⟩|⟨hp,_⟩)
  · exact h
  · rcases ha with ⟨h|h,_⟩|⟨h,_⟩ <;> rw [h] at hz <;> contradiction
  · have mem : (v.2.1,v.1) ∈ patchFin := by
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hp,ExtensionMarked_decode_encode _⟩)
    exact False.elim ((ExtensionMarked_patchFacts.2 _ mem).2 hz)


set_option maxRecDepth 8192 in
private theorem ExtensionMarked_patch_member (z : Z) (y : Y) : (z,y) ∈ patchFin ↔ patchSites (z,y) := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hb := (Marked.patch_properties.2.2 n hn).1
    unfold patchSites
    rw [← he,ExtensionMarked_encode_decode hb]
    exact hn
  · intro h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨encode (z,y),h,ExtensionMarked_decode_encode _⟩)

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_mem_oldEmb {X : Type*} [DecidableEq X] (old : Finset (Z × X))
    (y : Y) (v : Z × X) : (y,v) ∈ old.map (ExtensionMarked_oldEmb X) ↔ y = 0 ∧ v ∈ old := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (0,w) = (y,v) from he)
    exact ⟨rfl,hw⟩
  · rintro ⟨rfl,h⟩
    exact Finset.mem_map.mpr ⟨v,h,rfl⟩

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_mem_patchEmb {X : Type*} [DecidableEq X] (o x : X) (y : Y) (z : Z) :
    (y,z,x) ∈ patchFin.map (ExtensionMarked_patchEmb o) ↔ patchSites (z,y) ∧ x = o := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hv,he⟩ := Finset.mem_map.mp h
    obtain ⟨rfl,e⟩ := Prod.mk.inj (show (b,a,o) = (y,z,x) from he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(ExtensionMarked_patch_member _ _).mp hv,rfl⟩
  · rintro ⟨h,rfl⟩
    exact Finset.mem_map.mpr ⟨(z,y),(ExtensionMarked_patch_member z y).mpr h,rfl⟩

set_option maxRecDepth 8192 in
private theorem ExtensionMarked_mem_auxFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (z : Z) (x : X) :
    (z,x) ∈ auxFin o L ↔ Aux o (· ∈ L) (z,x) := by
  simp only [auxFin, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Prod.mk.injEq,Aux]
  exact or_comm

set_option maxRecDepth 8192 in
theorem mem_paidFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (old : Finset (Z × X))
    (v : Y × (Z × X)) : v ∈ paidFin o L old ↔ paid o (· ∈ L) (· ∈ old) patchSites v := by
  rcases v with ⟨y,z,x⟩
  simp only [paidFin, Finset.mem_union, ExtensionMarked_mem_oldEmb, ExtensionMarked_mem_patchEmb, Finset.mem_product,
    List.mem_toFinset, ExtensionMarked_mem_auxFin, paid]
  exact or_assoc


set_option maxRecDepth 8192 in
theorem lift_marked {X : Type*} [DecidableEq X] (g : Rel X) (o : X) (L : Finset X)
    (old : Finset (Z × X)) (loopless : ∀ x, ¬g x x) (ho : o ∈ L)
    (one : Fills 1 g (· = o)) (two : Fills 2 g (· ∈ L))
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ v ∈ old)) :
    ∃ S : Finset (Y × (Z × X)),
      S.card = old.card + 6*(2*L.card+1)+21 ∧
      (∀ v, v.2.1 ∈ ([0,1,2,4] : List Z) → (v ∈ S ↔ v.1 = 0 ∧ v.2 ∈ old)) ∧
      Fills 4 (Box gy (Box gz g)) (fun v => v.2.1 = 0 ∨ v ∈ S) := by
  refine ⟨paidFin o L old,paidFin_card _ _ _,?_,?_⟩
  · intro v hz
    rw [mem_paidFin, marked_sites hz]
  · have extn := extension (L := (· ∈ L)) loopless ho one two base concrete_patch
    intro P hc hs
    apply extn P hc
    intro v hv
    exact hs v (hv.imp_right ((mem_paidFin _ _ _ _).mpr))


set_option maxRecDepth 8192 in
theorem marked_extension (m : Nat) (old : Finset (Z × Inner m))
    (base : Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ v ∈ old)) :
    ∃ S : Finset (Y × (Z × Inner m)),
      S.card = old.card + 6*(2*m)+39 ∧
      (∀ v, v.2.1 ∈ ([0,1,2,4] : List Z) → (v ∈ S ↔ v.1 = 0 ∧ v.2 ∈ old)) ∧
      Fills 4 (Box gy (Box gz flipRel)) (fun v => v.2.1 = 0 ∨ v ∈ S) := by
  have ir (s : Inner m) : ¬flipRel s s := by
    rintro (⟨i,hi,he⟩|⟨i,hi,he⟩) <;> exact (Finset.erase_ssubset hi).ne he.symm
  have two : Fills 2 flipRel (· ∈ pairFin m) := by
    simpa only [mem_pairFin] using pairSeeds_fills m
  obtain ⟨S,hc,hm,hf⟩ := lift_marked flipRel ∅ (pairFin m) old ir
    (mem_pairFin.mpr (Or.inl rfl)) origin_fills two base
  rw [card_pairFin] at hc
  exact ⟨S,by omega,hm,hf⟩

end Hypercube.Extension

end
section

namespace Hypercube.MarkedFamily

theorem family (n : Nat) (hn : 4 ≤ n) (he : Even n) : Nonempty (Family n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨a,ha⟩ := he
    by_cases small : n < 12
    · have h : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
      rcases h with rfl|rfl|rfl|rfl
      · exact ⟨base4⟩
      · exact ⟨base6⟩
      · exact ⟨base8⟩
      · exact ⟨base10⟩
    · let m := a-4
      have hm : 4 ≤ 2*m := by dsimp [m]; omega
      have hn' : n = 2*m+8 := by dsimp [m]; omega
      obtain ⟨F⟩ := ih (2*m) (by omega) hm ⟨m,by omega⟩
      rw [hn']
      exact liftFamily m hm F (Extension.marked_extension m)

end Hypercube.MarkedFamily

end
section
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

namespace Hypercube.OddGlue
open Fibres (Cube Frame)
private def OddGlue_appendE (k t : ℕ) : Cube k × Cube t ≃ Cube (k+t) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd t i),fun j => v (Fin.natAdd k j))
  left_inv p := by ext <;> simp
  right_inv v := by
    funext j
    exact Fin.addCases (fun _ => by simp) (fun _ => by simp) j

private def OddGlue_frame (e : Cube (k+t) ≃ Cube (k+t))
    (back : ∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (e.symm x) (e.symm y)) :
    Frame k t (hypercube (3+(k+t))) where
  site := ⟨fun p => Fin.append (Alignment.zero 3) (e.symm (OddGlue_appendE k t p)), by
    intro p q eq
    exact (OddGlue_appendE k t).injective (e.symm.injective (Fibres.appendInj eq).2)⟩
  across h := Fibres.appendWithin _ (back (Fibres.appendAcross _ h))
  within h := Fibres.appendWithin _ (back (Fibres.appendWithin _ h))


theorem combine {k t : ℕ} (h4 : 4 ≤ k) (h12 : k ≤ 12) (hn : k = 4 ∨ 12 ≤ k+t)
    (M : MarkedFamily.Family (k+t))
    (S : ℕ → Set (Cube t)) (empty : S 0 = ∅) (s : Cube t) (single : S 1 = {s})
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ 4)
    (root : Cube k) (one : initial root = 1)
    (helpers : Cube k → Prop) (q : Fin k → Fin k) (inj : Function.Injective q)
    (shape : ∀ a, helpers a → ∃ j : Fin 4, ∀ i,
      xor (a i) (root i) = decide (j.val = (q i).val))
    (cert : ∀ a, Fibres.Derives k (Fibres.puncture initial root) helpers a 4)
    (cost : (∑ a, (S (initial a)).ncard) ≤ Budget.target (k+t)) :
    m (hypercube (3+(k+t))) 4 ≤ Budget.target (k+t) - 1 + Budget.marked (k+t) := by
  classical
  obtain ⟨e,back,hit⟩ := Alignment.chart h4 h12 hn M.helper M.low
    M.zeros q inj root helpers shape
  let F := OddGlue_frame e back
  let J := OddGlue_appendE 3 (k+t)
  let B := Fibres.layout F S (Fibres.puncture initial root)
  let A := B ∪ (J '' (M.paid : Set _))
  have fromPaid (p : Cube 3 × Cube (k+t)) (hp : p ∈ M.paid) : J p ∈ A :=
    Or.inr ⟨p,hp,rfl⟩
  have full : ∀ a, Fibres.Full (A := A) F a := by
    apply Fibres.punctured_face F S empty nested perc initial bounded root _ helpers _ cert
    · intro a ha x hx
      exact Or.inl ⟨a,x,by simpa [Fibres.puncture,ha] using hx,rfl⟩
    · intro a ha
      obtain ⟨j,u,hu⟩ := hit a ha
      have hh : e.symm (Fin.append a u) = M.helper j := by rw [← hu, e.symm_apply_apply]
      refine ⟨u,J (M.outer j,M.helper j),?_,eventually_seed (fromPaid _ (M.placed j)),?_⟩
      · change (hypercube _).Adj (Fin.append _ (e.symm (Fin.append a u))) (Fin.append _ _)
        rw [hh]
        exact Fibres.appendAcross _ (M.single j)
      · intro p he
        exact (M.single j).ne (Fibres.appendInj he).1.symm
  let P (p : Cube 3 × Cube (k+t)) := J p ∈ Eventually (hypercube _) 4 A
  have pc : Extension.Closed 4 (Extension.Box (MarkedFamily.adj 3) (MarkedFamily.adj (k+t))) P := by
    intro p ns hd hc hm
    let T := ns.toFinset.map J.toEmbedding
    apply eventually_spread T (by simpa [T,List.toFinset_card_of_nodup hd] using hc)
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨ha,hv'⟩ := hm v (List.mem_toFinset.mp hv)
    refine ⟨?_,hv'⟩
    rcases p with ⟨z,x⟩
    rcases v with ⟨b,y⟩
    rcases ha with ⟨hz,hx⟩|⟨hz,hx⟩
    · change x = y at hx
      subst y; exact Fibres.appendAcross _ hz
    · change z = b at hz
      subst b; exact Fibres.appendWithin _ hx
  have all := M.fills P pc (by
    rintro ⟨z,x⟩ (hz|hm)
    · change z = Alignment.zero 3 at hz
      subst z
      obtain ⟨⟨a,u⟩,hp⟩ := (OddGlue_appendE k t).surjective (e x)
      have hh := full a u
      change J (Alignment.zero 3,e.symm (OddGlue_appendE k t (a,u))) ∈ Eventually (hypercube (3+(k+t))) 4 A at hh
      rwa [hp,e.symm_apply_apply] at hh
    · exact eventually_seed (fromPaid _ hm))
  have works : Percolates (hypercube (3+(k+t))) 4 A := by
    intro v
    obtain ⟨p,rfl⟩ := J.surjective v
    exact all p
  apply (minimum_le works).trans
  have baseCard := Fibres.puncture_cost F S empty s single initial root one
  rw [Fibres.layout_cost F S initial] at baseCard
  have cb : B.ncard ≤ Budget.target (k+t)-1 := by dsimp [B]; omega
  have cm : (J '' (M.paid : Set _)).ncard ≤ Budget.marked (k+t) := by
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simpa using M.cost)
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add cb cm)
end Hypercube.OddGlue

end
section


namespace Hypercube.Nested
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
abbrev Cube (d : ℕ) := Fin d → Bool
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V} {r : ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private abbrev Nested_Active (G : SimpleGraph V) (r : ℕ) (A : Set V) (v : V) :=
  v ∈ Hypercube.Eventually G r A
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
structure Frame (k t : ℕ) (G : SimpleGraph V) where
  site : Cube k × Cube t ↪ V
  across : ∀ {a b x}, (hypercube k).Adj a b → G.Adj (site (a,x)) (site (b,x))
  within : ∀ {a x y}, (hypercube t).Adj x y → G.Adj (site (a,x)) (site (a,y))

variable {k t : ℕ} (F : Frame k t G)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
abbrev Full (r : ℕ) (a : Cube k) := ∀ x, Nested_Active G r A (F.site (a,x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
def Support (r : ℕ) (a : Cube k) (B : Finset (Cube k)) : Prop :=
  ∀ b ∈ B, (hypercube k).Adj a b ∧ Full (r := r) (A := A) F b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_combine (a : Cube k) (x : Cube t) (B : Finset (Cube k))
    (hB : Support (r := r) (A := A) F a B) (D : Finset (Cube t))
    (hD : ∀ y ∈ D, (hypercube t).Adj x y ∧ Nested_Active G r A (F.site (a,y)))
    (hc : r ≤ B.card + D.card) : Nested_Active G r A (F.site (a,x)) := by
  classical
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ h => congrArg Prod.fst (F.site.injective h)⟩
  let g : Cube t ↪ V := ⟨fun y => F.site (a,y), fun _ _ h => congrArg Prod.snd (F.site.injective h)⟩
  have hd : Disjoint (B.map f) (D.map g) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨y,_,he⟩ := Finset.mem_map.mp hw'
    exact (hB b hb).1.ne (congrArg Prod.fst (F.site.injective he))
  apply Hypercube.eventually_spread (B.map f ∪ D.map g)
  · simpa [Finset.card_union_of_disjoint hd] using hc
  · intro w hw
    rcases Finset.mem_union.mp hw with hb | hy
    · obtain ⟨b,hin,rfl⟩ := Finset.mem_map.mp hb
      exact ⟨F.across (hB b hin).1, (hB b hin).2 x⟩
    · obtain ⟨y,hin,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨F.within (hD y hin).1,(hD y hin).2⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem fill (a : Cube k) (S : Set (Cube t)) (j : ℕ)
    (hs : ∀ x ∈ S, Nested_Active G r A (F.site (a,x))) (hp : Percolates (hypercube t) j S)
    (B : Finset (Cube k)) (hB : Support (r := r) (A := A) F a B) (hc : r ≤ B.card + j) :
    Full (r := r) (A := A) F a := by
  classical
  have lift (n : ℕ) : ∀ x ∈ infectIter (hypercube t) j S n, Nested_Active G r A (F.site (a,x)) := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      intro x hx
      rcases hx with hx | hx
      · exact ih x hx
      · let U := (hypercube t).neighborSet x ∩ infectIter (hypercube t) j S n
        change j ≤ U.ncard at hx
        apply Nested_combine F a x B hB U.toFinset
        · intro y hy
          have hm := Set.mem_toFinset.mp hy
          exact ⟨hm.1, ih y hm.2⟩
        · rw [← Set.ncard_eq_toFinset_card']
          omega
  intro x
  obtain ⟨n,h⟩ := hp x
  exact lift n x h


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem copy (a : Cube k) (x : Cube t) (B : Finset (Cube k)) (hc : r ≤ B.card)
    (h : ∀ b ∈ B, (hypercube k).Adj a b ∧ Nested_Active G r A (F.site (b,x))) :
    Nested_Active G r A (F.site (a,x)) := by
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ e => congrArg Prod.fst (F.site.injective e)⟩
  apply Hypercube.eventually_spread (B.map f) (by simpa using hc)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
  exact ⟨F.across (h b hb).1,(h b hb).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_diffAdj {d} {u v : Cube d} (h : DiffOne u v) : (hypercube d).Adj u v := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i,hi,hh⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_adjDiff {d} {u v : Cube d} (h : (hypercube d).Adj u v) : DiffOne u v := by
  rcases h.2 with huv | ⟨i,hi,rest⟩
  · exact huv
  · exact ⟨i,Ne.symm hi,fun j hj => (rest j hj).symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_appendAcross {a b : Cube k} (x : Cube t) (h : (hypercube k).Adj a b) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append b x) := by
  obtain ⟨i,hi,hr⟩ := Nested_adjDiff h
  apply Nested_diffAdj
  refine ⟨Fin.castAdd t i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q hq => ?_) (fun q _ => ?_) j
  · simp only [Fin.append_left]
    exact hr q (fun e => hq (congrArg (Fin.castAdd t) e))
  · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_appendWithin (a : Cube k) {x y : Cube t} (h : (hypercube t).Adj x y) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append a y) := by
  obtain ⟨i,hi,hr⟩ := Nested_adjDiff h
  apply Nested_diffAdj
  refine ⟨Fin.natAdd k i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q _ => ?_) (fun q hq => ?_) j
  · simp
  · simp only [Fin.append_right]
    exact hr q (fun e => hq (congrArg (Fin.natAdd k) e))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_appendInj {u v : Cube k} {x y : Cube t} (h : Fin.append u x = Fin.append v y) :
    u = v ∧ x = y := by
  constructor
  · funext i; simpa using congrFun h (Fin.castAdd t i)
  · funext i; simpa using congrFun h (Fin.natAdd k i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_frame (t : ℕ) : Frame 6 t (hypercube (6+t)) where
  site := (Fin.appendEquiv 6 t).toEmbedding
  across := fun h => Nested_appendAcross _ h
  within := fun h => Nested_appendWithin _ h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
inductive Derives (r k : ℕ) (initial : Cube k → ℕ) :
    Cube k → ℕ → Prop
  | start (a) : Derives r k initial a (initial a)
  | lower {a i j} : j ≤ i → Derives r k initial a i → Derives r k initial a j
  | fill {a j} (B : Finset (Cube k)) : Derives r k initial a j → r ≤ B.card + j →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives r k initial b r) →
      Derives r k initial a r
  | raise {a j} (B : Finset (Cube k)) : j < r → r ≤ B.card →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives r k initial b (j+1)) →
      Derives r k initial a (j+1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
def sites (r : ℕ) (S : ℕ → Set (Cube t)) (j : ℕ) : Set (Cube t) :=
  if j < r then S j else Set.univ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem label_sound (S : ℕ → Set (Cube t))
    (nested : ∀ i j, i ≤ j → j < r → S i ⊆ S j)
    (perc : ∀ j ≤ r, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ r)
    (placed : ∀ a x, x ∈ S (initial a) → F.site (a,x) ∈ A)
    {a j} (cert : Derives r k initial a j) :
    ∀ x ∈ sites r S j, Nested_Active G r A (F.site (a,x)) := by
  classical
  induction cert with
  | start a =>
    intro x hx
    by_cases h : initial a < r
    · exact Hypercube.eventually_seed (placed a x (by simpa [sites,h] using hx))
    · have hr : initial a = r := by have := bounded a; omega
      apply fill F a (S (initial a)) (initial a) (fun y hy => Hypercube.eventually_seed (placed a y hy))
        (perc _ (bounded a)) ∅ (by simp [Support]) (by simp [hr]) x
  | @lower a i j h _ ih =>
    intro x hx
    apply ih
    by_cases hi : i < r
    · have hj : j < r := lt_of_le_of_lt h hi
      simpa [sites,hi] using nested j i h hi (by simpa [sites,hj] using hx : x ∈ S j)
    · simp [sites,hi]
  | @fill a j B _ hc hn _ ih hBs =>
    intro x _
    by_cases hj : j < r
    · apply fill F a (S j) j (by simpa [sites,hj] using ih) (perc _ (by omega)) B _ hc x
      intro b hb
      exact ⟨hn b hb,fun y => hBs b hb y (by simp [sites])⟩
    · exact ih x (by simp [sites,hj])
  | @raise a j B _ hc hn _ hBs =>
    intro x hx
    exact copy F a x B hc (fun b hb => ⟨hn b hb,hBs b hb x hx⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
noncomputable def addressEquiv (k : ℕ) : Fin (2^k) ≃ Cube k :=
  Equiv.ofBijective (fun x => Hypercube.bits k x.val)
    ⟨fun a b h => Fin.ext (Hypercube.bits_inj a.isLt b.isLt h), Hypercube.bits_surj k⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
noncomputable def addressCode (a : Cube k) : ℕ := ((addressEquiv k).symm a).val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_code_bits {x : ℕ} (h : x < 2^k) : addressCode (Hypercube.bits k x) = x := by
  exact congrArg Fin.val ((addressEquiv k).symm_apply_apply ⟨x,h⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_dirs (k x : ℕ) (p : ℕ → Bool) :=
  (List.range k).filter (fun i => p (Hypercube.Marked.flip x i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_witness {x : ℕ} (hx : x < 2^k) (p : ℕ → Bool) :
    ∃ B : Finset (Cube k), B.card = (Nested_dirs k x p).length ∧
    ∀ b ∈ B, (hypercube k).Adj (Hypercube.bits k x) b ∧
      ∃ y < 2^k, b = Hypercube.bits k y ∧ p y = true := by
  classical
  let f (i : ℕ) := Hypercube.bits k (x ^^^ 2^i)
  let L := Nested_dirs k x p
  have prop {i : ℕ} (h : i ∈ L) : i < k ∧ p (x ^^^ 2^i) = true := by
    obtain ⟨hi,hp⟩ := List.mem_filter.mp h
    exact ⟨List.mem_range.mp hi,by simpa [Hypercube.Marked.flip_eq] using hp⟩
  have bound {i : ℕ} (hi : i < k) : x ^^^ 2^i < 2^k :=
    Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hi)
  refine ⟨L.toFinset.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup]
    · exact List.nodup_range.filter _
    · intro i hi j hj he
      have eq := Hypercube.bits_inj (bound (prop (List.mem_toFinset.mp hi)).1)
        (bound (prop (List.mem_toFinset.mp hj)).1) he
      have h := congrArg (fun z => x ^^^ z) eq
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hlt,hp⟩ := prop (List.mem_toFinset.mp hi)
    exact ⟨Hypercube.bits_flip_adj k x i hlt,_,bound hlt,rfl,hp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_verifyLabel (r k : ℕ) (start : ℕ → ℕ) (rank : ℕ → ℕ → ℕ)
    (x j : ℕ) : Bool :=
  if j ≤ start x then true else
    let time := rank x j
    let full := (Nested_dirs k x (fun y => decide (rank y r < time))).length
    let needed := r-full
    decide (rank x needed < time) ||
      decide (r ≤ (Nested_dirs k x (fun y => decide (rank y j < time))).length)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_verify_sound (r : ℕ) (start : ℕ → ℕ) (rank : ℕ → ℕ → ℕ)
    (valid : ∀ x < 2^k, ∀ j ≤ r, Nested_verifyLabel r k start rank x j = true) :
    ∀ a : Cube k, Derives r k (start ∘ addressCode) a r := by
  let D := Derives r k (start ∘ addressCode)
  have go (time : ℕ) : ∀ x < 2^k, ∀ j ≤ r, rank x j = time → D (Hypercube.bits k x) j := by
    induction time using Nat.strong_induction_on with
    | h time ih =>
      intro x hx j hj ht
      by_cases base : j ≤ start x
      · apply Derives.lower _ (Derives.start _)
        simpa [Function.comp_def,Nested_code_bits hx] using base
      have hv := valid x hx j hj
      simp only [Nested_verifyLabel,if_neg base, Bool.or_eq_true,decide_eq_true_eq] at hv
      let p (y : ℕ) := decide (rank y r < rank x j)
      obtain ⟨B,hc,hB⟩ := Nested_witness hx p
      have earlier : ∀ b ∈ B, D b r := by
        intro b hb
        obtain ⟨y,hy,rfl,hp⟩ := (hB b hb).2
        exact ih _ (ht ▸ of_decide_eq_true hp) y hy r (by omega) rfl
      rcases hv with fillNow | raiseNow
      · have hk : r - B.card ≤ r := Nat.sub_le _ _
        have hh : rank x (r - B.card) < time := by simpa [hc,p,← ht] using fillNow
        exact Derives.lower hj (Derives.fill B (ih _ hh x hx _ hk rfl)
          (by omega) (fun b hb => (hB b hb).1) earlier)
      · obtain ⟨C,hcard,hC⟩ := Nested_witness hx (fun y => decide (rank y j < rank x j))
        cases j with
        | zero => omega
        | succ j =>
          apply Derives.raise C (by omega) (by rwa [hcard]) (fun b hb => (hC b hb).1)
          intro b hb
          obtain ⟨y,hy,rfl,hr⟩ := (hC b hb).2
          exact ih _ (ht ▸ of_decide_eq_true hr) y hy _ hj rfl
  intro a
  obtain ⟨x,hx⟩ := Hypercube.bits_surj k a
  exact hx ▸ go _ x x.isLt r (by omega) rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_checkedRow (r k : ℕ) (start : ℕ → ℕ)
    (rank : ℕ → ℕ → ℕ) (x : ℕ) :=
  (List.range (r+1)).all (Nested_verifyLabel r k start rank x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_checked_sound (r k : ℕ) (start : ℕ → ℕ)
    (rank : ℕ → ℕ → ℕ)
    (h : Hypercube.Marked.checkBlock (Nested_checkedRow r k start rank) k 0 = true) :
    ∀ a : Cube k, Derives r k (start ∘ addressCode) a r := by
  apply Nested_verify_sound r start rank
  intro x hx j hj
  have hr := Hypercube.Marked.block_sound h x (Nat.zero_le _) (by simpa using hx)
  exact List.all_eq_true.mp hr j (List.mem_range.mpr (by omega))



set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_label : ℕ → ℕ → ℕ
  | 1, x => if x = 0 then 1 else 0
  | 2, x => if x = 0 then 2 else if [3,12,48].contains x then 1 else 0
  | 3, x => if x = 3 then 3 else if [0,48,40,5].contains x then 2
    else if [12,26,62,45,59].contains x then 1 else 0
  | _, _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_time1 (x : ℕ) : ℕ → ℕ
  | 1 => (0x6050504050404030504040304030302050404030403030204030302030202010504040304030302040303020302020104030302030202010302020102010100 >>> (8*x)) % 256
  | _ => 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_cert1 : ∀ a : Cube 6, Derives 1 6 (Nested_label 1 ∘ addressCode) a 1 :=
  Nested_checked_sound 1 6 (Nested_label 1) Nested_time1 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_time2 (x : ℕ) : ℕ → ℕ
  | 1 => (0x6050504050404030504040304030300050404030403030204030302030202010504040304030302040303020302020104030300030202010302020100010100 >>> (8*x)) % 256
  | 2 => (0x7060605060505040605050405040403060505040504040305040403040303020605050405040403050404030403030205040403040303020403030203020200 >>> (8*x)) % 256
  | _ => 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_cert2 : ∀ a : Cube 6, Derives 2 6 (Nested_label 2 ∘ addressCode) a 2 :=
  Nested_checked_sound 2 6 (Nested_label 2) Nested_time2 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_time3 (x : ℕ) : ℕ → ℕ
  | 1 => (0x600050300010402090a060408090500090a0001080903000a0b0302090a0401070506040600050308090705070806040809010007080201090a000100090100 >>> (8*x)) % 256
  | 2 => (0xb0c08070a0b07060a0b0706090a06000a0b0706090a06000b0c06050a0b05010a0b0908090a0807090a080708090706090a0807080907060a0b0004000a0100 >>> (8*x)) % 256
  | 3 => (0xb0c08070a0b07060a0b0706090a06050a0b0706090a06050b0c06050a0b05040a0b0908090a0807090a080708090706090a0807080907060a0b0304000a0203 >>> (8*x)) % 256
  | _ => 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_cert3 : ∀ a : Cube 6, Derives 3 6 (Nested_label 3 ∘ addressCode) a 3 :=
  Nested_checked_sound 3 6 (Nested_label 3) Nested_time3 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_label_bounds : ∀ i j : Fin 4, ∀ a : Fin 64,
    i ≤ j → Nested_label i a ≤ Nested_label j a ∧ Nested_label j a ≤ j := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private noncomputable def Nested_point (S : ℕ → Set (Cube t)) (r : ℕ)
    (p : (a : Fin 64) × S (Nested_label r a.val)) : Cube (6+t) :=
  Fin.append (addressEquiv 6 p.1) p.2.val
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_layout (S : ℕ → Set (Cube t)) (r : ℕ) := Set.range (Nested_point S r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_layout_count (S : ℕ → Set (Cube t)) (r : ℕ) :
    (Nested_layout S r).ncard = ∑ a : Fin 64, (S (Nested_label r a.val)).ncard := by
  classical
  have hinj : Function.Injective (Nested_point S r) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he := Nested_appendInj h
    obtain rfl := (addressEquiv 6).injective he.1
    have : x = y := Subtype.ext he.2
    cases this; rfl
  rw [Nested_layout, Set.ncard_range_of_injective hinj,Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Set.fintypeCard_eq_ncard]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def Nested_multiplicity (r j : ℕ) := (Finset.univ.filter (fun a : Fin 64 => Nested_label r a = j)).card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_cost (S : ℕ → Set (Cube t)) {r : ℕ} (hr : r ≤ 3) :
    (Nested_layout S r).ncard = ∑ j ∈ Finset.range 4, Nested_multiplicity r j * (S j).ncard := by
  rw [Nested_layout_count]
  let lab (a : Fin 64) := Nested_label r a.val
  have hm : ∀ a ∈ (Finset.univ : Finset (Fin 64)), lab a ∈ Finset.range 4 := by
    intro a _
    have hb := (Nested_label_bounds ⟨r,by omega⟩ ⟨r,by omega⟩ a le_rfl).2
    change Nested_label r a ≤ r at hb
    exact Finset.mem_range.mpr (by change Nested_label r a < 4; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_const_nat
  intro a ha
  have he := (Finset.mem_filter.mp ha).2
  change Nested_label r a.val = j at he
  rw [he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_layout_fills (S : ℕ → Set (Cube t)) {r : ℕ} (hr : r ≤ 3)
    (nested : ∀ i j, i ≤ j → j ≤ 3 → S i ⊆ S j)
    (perc : ∀ j ≤ 3, Percolates (hypercube t) j (S j))
    (cert : ∀ a : Cube 6, Derives r 6 (Nested_label r ∘ addressCode) a r) :
    Percolates (hypercube (6+t)) r (Nested_layout S r) := by
  intro v
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 6 t).surjective v
  apply label_sound (Nested_frame t) S (fun i j hij hj => nested i j hij (by omega))
    (fun j hj => perc j (by omega)) (Nested_label r ∘ addressCode) _ _ (cert a) x (by simp [sites])
  · intro b
    exact (Nested_label_bounds ⟨r,by omega⟩ ⟨r,by omega⟩ ((addressEquiv 6).symm b) le_rfl).2
  · intro b y hy
    exact ⟨⟨(addressEquiv 6).symm b,⟨y,hy⟩⟩, by simp [Nested_point,Nested_frame,Fin.appendEquiv]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
structure Family (t : ℕ) where
  S : ℕ → Set (Cube t)
  zero : S 0 = ∅
  nested : ∀ i j, i ≤ j → j ≤ 3 → S i ⊆ S j
  percolates : ∀ j ≤ 3, Percolates (hypercube t) j (S j)
  one : (S 1).ncard = 1
  two : (S 2).ncard = 1+t/2
  three : (S 3).ncard = 1+t*(t+3)/6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_zero_fills {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) : Percolates G 0 S :=
  fun _ => ⟨1, Or.inr (Nat.zero_le _)⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
def base : Family 0 where
  S j := if j = 0 then ∅ else Set.univ
  zero := by simp
  nested i j hij _ := by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all
  percolates j _ := by
    by_cases hj : j = 0
    · subst j; exact Nested_zero_fills _ _
    · intro v; exact ⟨0, by simp [infectIter,hj]⟩
  one := by simp [Cube]
  two := by simp [Cube]
  three := by simp [Cube]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_multiplicities_one : Nested_multiplicity 1 1 = 1 ∧ Nested_multiplicity 1 2 = 0 ∧ Nested_multiplicity 1 3 = 0 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_multiplicities_two : Nested_multiplicity 2 1 = 3 ∧ Nested_multiplicity 2 2 = 1 ∧ Nested_multiplicity 2 3 = 0 := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem Nested_multiplicities_three : Nested_multiplicity 3 1 = 5 ∧ Nested_multiplicity 3 2 = 4 ∧ Nested_multiplicity 3 3 = 1 := by decide


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
noncomputable def step (q : ℕ) (D : Family (6*q)) : Family (6+6*q) where
  S := Nested_layout D.S
  zero := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨a,x,hx⟩,rfl⟩
    change x ∈ D.S 0 at hx
    simp [D.zero] at hx
  nested i j hij hj := by
    rintro _ ⟨⟨a,x,hx⟩,rfl⟩
    have h := Nested_label_bounds ⟨i,by omega⟩ ⟨j,by omega⟩ a hij
    exact ⟨⟨a,⟨x,D.nested _ _ h.1 (by exact h.2.trans hj) hx⟩⟩,rfl⟩
  percolates j hj := by
    interval_cases j
    · exact Nested_zero_fills _ _
    · exact Nested_layout_fills D.S (by decide) D.nested D.percolates Nested_cert1
    · exact Nested_layout_fills D.S (by decide) D.nested D.percolates Nested_cert2
    · exact Nested_layout_fills D.S (by decide) D.nested D.percolates Nested_cert3
  one := by
    obtain ⟨h1,h2,h3⟩ := Nested_multiplicities_one
    simp [Nested_cost D.S (r:=1) (by decide), Finset.sum_range_succ,D.zero,D.one,h1,h2,h3]
  two := by
    obtain ⟨h1,h2,h3⟩ := Nested_multiplicities_two
    simp [Nested_cost D.S (r:=2) (by decide), Finset.sum_range_succ,D.zero,D.one,D.two,h1,h2,h3]; omega
  three := by
    obtain ⟨h1,h2,h3⟩ := Nested_multiplicities_three
    simp [Nested_cost D.S (r:=3) (by decide), Finset.sum_range_succ,D.zero,D.one,D.two,D.three,h1,h2,h3]
    ring_nf
    omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
noncomputable def family (q : ℕ) : Family (6*q) := by
  induction q with
  | zero => exact base
  | succ q ih => simpa [Nat.mul_succ,Nat.add_comm] using step q ih

end Hypercube.Nested


end
section

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube

theorem encoded_eventually {d : ℕ} {seed : ℕ → Bool} {A : Set (Fin d → Bool)}
    (placed : ∀ x < 2^d, seed x = true → bits d x ∈ A)
    {x : ℕ} (h : Marked.Active d seed x) :
    bits d x ∈ Eventually (hypercube d) 4 A := by
  classical
  induction h with
  | start hb hs => exact eventually_seed (placed _ hb hs)
  | @spread x hx ns hd hc hn ha ih =>
    let T := ns.toFinset.image (bits d)
    have hcard : T.card = ns.length := by
      change (ns.toFinset.image _).card = _
      rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hd]
      intro a ha b hb he
      exact bits_inj (Marked.neighbor_bound hx (hn _ (List.mem_toFinset.mp ha)))
        (Marked.neighbor_bound hx (hn _ (List.mem_toFinset.mp hb))) he
    apply eventually_spread T (by rwa [hcard])
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    have hm := List.mem_toFinset.mp hy
    refine ⟨?_,ih y hm⟩
    obtain ⟨i,hi,he⟩ := List.mem_map.mp (hn y hm)
    rw [← he]
    exact bits_flip_adj _ _ i (List.mem_range.mp hi)

theorem encoded_upper (d : ℕ) (paid : List ℕ)
    (h : ∀ x < 2^d, Marked.Active d (fun y => paid.contains y) x) :
    m (hypercube d) 4 ≤ paid.length := by
  classical
  let T := paid.toFinset.image (bits d)
  have hp : Percolates (hypercube d) 4 (T : Set _) := by
    intro v
    obtain ⟨x,rfl⟩ := bits_surj d v
    apply encoded_eventually (seed := fun y => paid.contains y) _ (h x x.isLt)
    intro y _ hy
    exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr (List.contains_iff_mem.mp hy),rfl⟩
  apply (minimum_le hp).trans
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (List.toFinset_card_le paid)
end Hypercube

end
section
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Hypercube.Marked
namespace Hypercube
-- Initial vertices for dimensions 6 through 15 are from Noel, arXiv:2604.15534, §4.
private def Q6_seeds6 : List Nat := [33, 34, 3, 4, 39, 10, 45, 46, 48, 18, 53, 54, 23, 24, 59, 60, 29, 30]
private def Q6_times6 : Table := (.fork (.leaf 0x100020300010100000303040102000300010100010200030304000502000104) (.leaf 0x201000401000203030004050001010003000405000303040405050603040005))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem Q6_checked6 : checkBlock (verifyAt 6 (fun x => Q6_seeds6.contains x) Q6_times6.get) 6 0 = true := by
  decide +kernel

theorem upper_6 : m (hypercube 6) 4 ≤ 18 := encoded_upper _ _ (certified Q6_checked6)
end Hypercube

end
section

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube

def flip {d : ℕ} (x : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update x i (!x i)

theorem eq_flip {d : ℕ} {x y : Fin d → Bool} (h : DiffOne x y) :
    ∃ i, y = flip x i := by
  obtain ⟨i,hi,ho⟩ := h
  refine ⟨i,funext fun j => ?_⟩
  by_cases e : j = i
  · subst j
    simpa [flip] using (show y i = !x i by cases hx : x i <;> cases hy : y i <;> simp_all)
  · simp [flip,Function.update_of_ne e, (ho j e).symm]

theorem neighbor_flip {d : ℕ} {x y : Fin d → Bool} (hadj : (hypercube d).Adj x y) :
    ∃ i, y = flip x i := by
  rcases hadj.2 with h | ⟨i,h,he⟩
  · exact eq_flip h
  · exact eq_flip ⟨i,Ne.symm h,fun j hj => (he j hj).symm⟩

theorem flip_bits (d x : ℕ) (i : Fin d) : flip (bits d x) i = bits d (x ^^^ 2^i.val) := by
  funext j
  by_cases e : j = i
  · subst j; simp [flip,bits,Nat.testBit_xor]
  · have hn : i.val ≠ j.val := fun h => e (Fin.ext h.symm)
    simp [flip,bits,e, Nat.testBit_xor,Nat.testBit_two_pow,hn]

theorem cube_neighbor_bound {d : ℕ} (v : Fin d → Bool) :
    ((hypercube d).neighborSet v).ncard ≤ d := by
  classical
  have hs : (hypercube d).neighborSet v ⊆ Set.range (flip v) := by
    intro w hw
    rcases hw.2 with h | h
    · obtain ⟨i,e⟩ := eq_flip h
      exact ⟨i,e.symm⟩
    · obtain ⟨i,hi,hm⟩ := h
      obtain ⟨j,e⟩ := eq_flip (show DiffOne v w from ⟨i,Ne.symm hi,fun k h => (hm k h).symm⟩)
      exact ⟨j,e.symm⟩
  calc
    _ ≤ (Set.range (flip v)).ncard := Set.ncard_le_ncard hs
    _ ≤ Fintype.card (Fin d) := by
      rw [← Set.image_univ]
      simpa using (Set.ncard_image_le (s := Set.univ) (f := flip v))
    _ = _ := Fintype.card_fin d

theorem small_exact (d : ℕ) (hd : d < 4) : m (hypercube d) 4 = 2^d := by
  have halt (A : Set (Fin d → Bool)) (n : ℕ) : infectIter (hypercube d) 4 A n = A := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change infectStep _ _ (infectIter _ _ _ n) = _
      rw [ih]
      ext v
      refine ⟨?_, fun hv => Or.inl hv⟩
      rintro (ha | ha)
      · exact ha
      · have hb := Set.ncard_le_ncard (Set.inter_subset_left : (hypercube d).neighborSet v ∩ A ⊆ _)
        have hc := cube_neighbor_bound v
        change 4 ≤ _ at ha
        omega
  apply Nat.le_antisymm
  · simpa using minimum_le (G := hypercube d) (r := 4) (A := Set.univ) (fun v => ⟨0,Set.mem_univ v⟩)
  · apply minimum_lower
    intro A h
    have H : A = Set.univ := Set.eq_univ_of_forall (fun v => by
      obtain ⟨n,hn⟩ := h v
      rwa [halt] at hn)
    simp [H]

end Hypercube

end
section


namespace Hypercube.Even
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube Frame layout addressCode)


structure Family (t : ℕ) where
  S : ℕ → Set (Cube t)
  zero : S 0 = ∅
  one : (S 1).ncard = 1
  two : (S 2).ncard = Budget.two t
  three : (S 3).ncard = Budget.three t
  four : (S 4).ncard = Budget.target t
  nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j
  percolates : ∀ j ≤ 4, Percolates (hypercube t) j (S j)

private def Even_withFour (q : ℕ) (D : Nested.Family (6*q))
    (A : Set (Cube (6*q))) (ha : A.ncard = Budget.target (6*q))
    (hp : Percolates (hypercube (6*q)) 4 A) : Family (6*q) where
  S j := if j = 4 then A else D.S j
  zero := D.zero
  one := D.one
  two := D.two
  three := D.three
  four := ha
  nested i j hij hj := by
    simpa [show i ≠ 4 by omega,show j ≠ 4 by omega] using D.nested i j hij (by omega)
  percolates j hj := by
    by_cases h : j = 4
    · subst j; simpa using hp
    · simpa [h] using D.percolates j (by omega)

private def Even_frame (k t : ℕ) : Frame k t (hypercube (k+t)) where
  site := (Fin.appendEquiv k t).toEmbedding
  across := fun h => Fibres.appendAcross _ h
  within := fun h => Fibres.appendWithin _ h

private theorem Even_raw_bounded (a b c d : List ℕ) (x : ℕ) : Fibres.rawLabel a b c d x ≤ 4 := by
  unfold Fibres.rawLabel
  split_ifs <;> decide

private theorem Even_build {k t : ℕ} (D : Family t) (lab : ℕ → ℕ) (hb : ∀ n, lab n ≤ 4)
    (cert : ∀ a : Cube k, Fibres.Derives k (lab ∘ addressCode) (fun _ => False) a 4) :
    Percolates (hypercube (k+t)) 4 (layout (Even_frame k t) D.S (lab ∘ addressCode)) := by
  intro v
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv k t).surjective v
  exact Fibres.label_sound (A := layout (Even_frame k t) D.S (lab ∘ addressCode)) (Even_frame k t) D.S D.nested D.percolates _ (fun b => hb _)
    (fun b y hy => ⟨b,y,hy,rfl⟩) (fun _ => False) (fun _ h => h.elim)
    (cert a) x (by simp [Fibres.sites])

private theorem Even_block (q k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12) (D : Family (6*q)) :
    ∃ A : Set (Cube (k+6*q)), A.ncard = Budget.target (k+6*q) ∧
      Percolates (hypercube (k+6*q)) 4 A := by
  have hc := Budget.labelled_cost q k hk
  rcases hk with rfl|rfl|rfl
  · refine ⟨_,?_,Even_build D Fibres.initial4 (Even_raw_bounded _ _ _ _) Fibres.ordinary4⟩
    rw [Fibres.layout4_cost D.S _ D.zero,D.one,D.two,D.three,D.four,Nat.add_comm 4]
    norm_num at hc ⊢
    omega
  · refine ⟨_,?_,Even_build D Fibres.initial8 (Even_raw_bounded _ _ _ _) Fibres.ordinary8⟩
    rw [Fibres.layout8_cost D.S _ D.zero,D.one,D.two,D.three,D.four,Nat.add_comm 8]
    norm_num at hc ⊢
    omega
  · refine ⟨_,?_,Even_build D Fibres.initial12 (Even_raw_bounded _ _ _ _) Fibres.ordinary12⟩
    rw [Fibres.layout12_cost D.S _ D.zero,D.one,D.two,D.three,D.four,Nat.add_comm 12]
    norm_num at hc ⊢
    omega

private theorem Even_six : ∃ A : Set (Cube 6), A.ncard = Budget.target 6 ∧ Percolates (hypercube 6) 4 A := by
  have eq : m (hypercube 6) 4 = Budget.target 6 := le_antisymm upper_6 (rank_lower 6)
  rw [← eq]
  exact Nat.sInf_mem (s := {n | ∃ A : Set (Cube 6), A.ncard = n ∧ Percolates (hypercube 6) 4 A})
    ⟨_,Set.univ,rfl,fun x => ⟨0,Set.mem_univ x⟩⟩

private theorem Even_multiple (q : ℕ) :
    ∃ A : Set (Cube (6*q)), A.ncard = Budget.target (6*q) ∧ Percolates (hypercube (6*q)) 4 A := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    match q with
    | 0 => exact ⟨Set.univ,by simp [Budget.target,Cube],fun x => ⟨0,Set.mem_univ x⟩⟩
    | 1 => exact Even_six
    | p+2 =>
      obtain ⟨A,ha,hp⟩ := ih p (by omega)
      have step := Even_block p 12 (by simp) (Even_withFour p (Nested.family p) A ha hp)
      rwa [show 6*(p+2) = 12+6*p by omega]


noncomputable def family (q : ℕ) : Family (6*q) :=
  Even_withFour q (Nested.family q) (Even_multiple q).choose (Even_multiple q).choose_spec.1 (Even_multiple q).choose_spec.2

theorem upper (d : ℕ) (hd : 4 ≤ d) (he : d % 2 = 0) : m (hypercube d) 4 ≤ Budget.target d := by
  by_cases zero : d % 6 = 0
  · obtain ⟨q,rfl⟩ : ∃ q, d = 6*q := ⟨d/6,by omega⟩
    obtain ⟨A,hc,hp⟩ := Even_multiple q
    exact hc ▸ minimum_le hp
  · obtain ⟨k,q,hk,rfl⟩ : ∃ k q, (k = 4 ∨ k = 8 ∨ k = 12) ∧ d = k + 6*q := by
      by_cases h : d % 6 = 4
      · exact ⟨4,d/6,by simp,by omega⟩
      · exact ⟨8,(d-8)/6,by simp,by omega⟩
    obtain ⟨A,hc,hp⟩ := Even_block q k hk (family q)
    exact hc ▸ minimum_le hp


theorem exact_even (d : ℕ) (he : d % 2 = 0) :
    m (hypercube d) 4 = if d < 4 then 2^d else Budget.target d := by
  split
  · exact Hypercube.small_exact d ‹d < 4›
  · exact le_antisymm (upper d (by omega) he) (Hypercube.rank_lower d)

end Hypercube.Even

end
section


namespace Hypercube.Odd
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube addressCode addressEquiv)

private theorem Odd_raw_bounded (a b c d : List ℕ) (x : ℕ) : Fibres.rawLabel a b c d x ≤ 4 := by
  unfold Fibres.rawLabel
  split_ifs <;> decide


private theorem Odd_block (q k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12)
    (hn : k = 4 ∨ 12 ≤ k+6*q) (M : MarkedFamily.Family (k+6*q))
    (S : ℕ → Set (Cube (6*q))) (empty : S 0 = ∅)
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube (6*q)) j (S j))
    (one : (S 1).ncard = 1) (two : (S 2).ncard = Budget.two (6*q))
    (three : (S 3).ncard = Budget.three (6*q)) (four : (S 4).ncard ≤ Budget.target (6*q)) :
    m (hypercube (3+(k+6*q))) 4 ≤ Budget.target (3+(k+6*q)) := by
  obtain ⟨s,single⟩ := Set.ncard_eq_one.mp one
  have hEven : (k+6*q)%2 = 0 := by rcases hk with rfl|rfl|rfl <;> omega
  have glue := Budget.glue_cost ((k+6*q)/2)
  rw [show 2*((k+6*q)/2) = k+6*q by omega] at glue
  rw [show Budget.target (3+(k+6*q)) = Budget.target (k+6*q+3) by rw [Nat.add_comm 3], ← glue]
  rcases hk with rfl|rfl|rfl
  · let F := Fibres.cubeFrame (fun _ : Fin 0 => false) 4 (6*q)
    apply OddGlue.combine (by decide) (by decide) hn M S empty s single nested perc
      (Fibres.initial4 ∘ addressCode) (fun a => Odd_raw_bounded _ _ _ _ _)
      ((addressEquiv 4) ⟨3,by decide⟩) (by
        change Fibres.initial4 ((addressEquiv 4).symm ((addressEquiv 4) _)).val = 1
        rw [Equiv.symm_apply_apply]; exact Fibres.root4_one)
      (fun a => Fibres.helpers4 (addressCode a)) id Function.injective_id
      Alignment.shape4 Fibres.punctured4
    rw [← Fibres.layout_cost F, Fibres.layout4_cost S F empty, one, two, three]
    have h := Budget.labelled_cost q 4 (Or.inl rfl)
    norm_num at h
    rw [Nat.add_comm 4 (6*q)]
    omega
  · let F := Fibres.cubeFrame (fun _ : Fin 0 => false) 8 (6*q)
    apply OddGlue.combine (by decide) (by decide) hn M S empty s single nested perc
      (Fibres.initial8 ∘ addressCode) (fun a => Odd_raw_bounded _ _ _ _ _)
      ((addressEquiv 8) ⟨229,by decide⟩) (by
        change Fibres.initial8 ((addressEquiv 8).symm ((addressEquiv 8) _)).val = 1
        rw [Equiv.symm_apply_apply]; exact Fibres.root8_one)
      (fun a => Fibres.helpers8 (addressCode a)) id Function.injective_id
      Alignment.shape8 Fibres.punctured8
    rw [← Fibres.layout_cost F, Fibres.layout8_cost S F empty, one, two, three]
    have h := Budget.labelled_cost q 8 (Or.inr (Or.inl rfl))
    norm_num at h
    rw [Nat.add_comm 8 (6*q)]
    omega
  · let F := Fibres.cubeFrame (fun _ : Fin 0 => false) 12 (6*q)
    apply OddGlue.combine (by decide) (by decide) hn M S empty s single nested perc
      (Fibres.initial12 ∘ addressCode) (fun a => Odd_raw_bounded _ _ _ _ _)
      ((addressEquiv 12) ⟨201,by decide⟩) (by
        change Fibres.initial12 ((addressEquiv 12).symm ((addressEquiv 12) _)).val = 1
        rw [Equiv.symm_apply_apply]; exact Fibres.root12_one)
      (fun a => Fibres.helpers12 (addressCode a)) Alignment.perm12 Alignment.perm12_inj
      Alignment.shape12 Fibres.punctured12
    rw [← Fibres.layout_cost F, Fibres.layout12_cost S F empty, one, two, three]
    have h := Budget.labelled_cost q 12 (Or.inr (Or.inr rfl))
    norm_num at h
    rw [Nat.add_comm 12 (6*q)]
    omega


private theorem Odd_at_frame (q k : ℕ) (hk : k = 4 ∨ k = 8 ∨ k = 12)
    (hn : k = 4 ∨ 12 ≤ k+6*q) :
    m (hypercube (3+(k+6*q))) 4 ≤ Budget.target (3+(k+6*q)) := by
  have h4 : 4 ≤ k := by rcases hk with rfl|rfl|rfl <;> decide
  have he : _root_.Even (k+6*q) := by
    refine ⟨k/2+3*q,?_⟩
    rcases hk with rfl|rfl|rfl <;> omega
  obtain ⟨M⟩ := MarkedFamily.family (k+6*q) (by omega) he
  let D := Even.family q
  exact Odd_block q k hk hn M D.S D.zero D.nested D.percolates D.one D.two D.three D.four.le


theorem upper (d : ℕ) (hd : 17 ≤ d) (ho : d % 2 = 1) :
    m (hypercube d) 4 ≤ Budget.target d := by
  obtain ⟨k,t,hk,_,ht,hdim⟩ := Budget.choose_frame d hd ho
  let q := t/6
  have htq : t = 6*q := by dsimp [q]; omega
  have eqd : d = 3+(k+6*q) := by omega
  rw [eqd]
  exact Odd_at_frame q k hk (Or.inr (by omega))


theorem upper13 : m (hypercube 13) 4 ≤ Budget.target 13 :=
  Odd_at_frame 1 4 (Or.inl rfl) (Or.inl rfl)


theorem upper15 : m (hypercube 15) 4 ≤ Budget.target 15 :=
  Odd_at_frame 0 12 (Or.inr (Or.inr rfl)) (Or.inr (by decide))

end Hypercube.Odd


end
section
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Hypercube.Marked
namespace Hypercube
-- Initial vertices for dimensions 6 through 15 are from Noel, arXiv:2604.15534, §4.
private def Q7_seeds7 : List Nat := [2, 7, 11, 13, 21, 25, 26, 38, 42, 44, 55, 56, 59, 67, 79, 81, 82, 84, 93, 98, 100, 103, 105, 110, 115, 124]
private def Q7_times7 : Table := (.fork (.fork (.leaf 0x130d14011400150f120013121513160d001213001513161011111211161417) (.leaf 0xb0a0c07000701000e090d000f080e010c010d06010000010f000e0510010f00)) (.fork (.leaf 0x1514161514001516000901001314141516151716151616170100000500151516) (.leaf 0x809070005060001070806010007010007000003040301020601050401000001)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem Q7_checked7 : checkBlock (verifyAt 7 (fun x => Q7_seeds7.contains x) Q7_times7.get) 7 0 = true := by
  decide +kernel

theorem upper_7 : m (hypercube 7) 4 ≤ 26 := encoded_upper _ _ (certified Q7_checked7)
end Hypercube

end
section
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Hypercube.Marked
namespace Hypercube
-- Initial vertices for dimensions 6 through 15 are from Noel, arXiv:2604.15534, §4.
private def Q9_seeds9 : List Nat := [384, 3, 264, 139, 144, 275, 20, 404, 154, 284, 161, 34, 37, 424, 40, 170, 299, 300, 173, 432, 306, 179, 180, 55, 184, 313, 59, 62, 319, 192, 66, 450, 456, 73, 335, 80, 211, 469, 216, 344, 96, 360, 106, 109, 116, 246, 253]
private def Q9_times9 : Table := (.fork (.fork (.fork (.fork (.leaf 0x1b1c0e010007010014151314111212131a1b0100010600051100000110070908) (.leaf 0x1c1d0d000d000c01130000010e010b001b1c000300010104120103020f000a05)) (.fork (.leaf 0x3435353a2324003b353636392223133a1b26363b0023013c0025373a1122003b) (.leaf 0x353636392425233a36373738210000392225373a2122223b232438392021213a))) (.fork (.fork (.leaf 0x1a1b1700171616151916181500131314191a1615121313141801170011001209) (.leaf 0x1b1c1817181717161a171916111214151a1b1716110000051900180b1001110a)) (.fork (.leaf 0x353a3a3b243b3b3c3639393a233a3a3b003b3b3c133c3c3d193a3a3b123b3b3c) (.leaf 0x3639393a253a3a3b373838392239393a233a3a3b223b3b3c2439393a003a3a3b)))) (.fork (.fork (.fork (.leaf 0x30312f30313230312f2e2e2d1e1d1f1e292a28291e001f1e2a2b292a1d181e1d) (.leaf 0x31323031323331322e2d2d2c001c1e1d262727281d1a1e1d251c26001c1b1d1c)) (.fork (.leaf 0x333400393233333a34353538232434392a2b353a2122343b2b2c36391e00353a) (.leaf 0x34353538333434393536363722233538002636392000353a240037381f1c3639))) (.fork (.fork (.leaf 0x31323031323331322e2d2d2c131800192a2b002a001614152b2c2a2b12171300) (.leaf 0x32333132333432332d2c2c2b01001b1a292a28291a191b002a2b292a00181a19)) (.fork (.leaf 0x3439393a333a3a3b353838392439393a2b3a3a3b223b3b3c2c39393a003a3a3b) (.leaf 0x353838393439393a36373700003838392a39393a233a3a3b2b3838390139393a)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem Q9_checked9 : checkBlock (verifyAt 9 (fun x => Q9_seeds9.contains x) Q9_times9.get) 9 0 = true := by
  decide +kernel

theorem upper_9 : m (hypercube 9) 4 ≤ 47 := encoded_upper _ _ (certified Q9_checked9)
end Hypercube

end
section
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Hypercube.Marked
namespace Hypercube
-- Initial vertices for dimensions 6 through 15 are from Noel, arXiv:2604.15534, §4.
private def Q11_seeds11 : List Nat := [1540, 1545, 1546, 1036, 1558, 538, 1568, 1574, 1064, 1579, 1580, 1586, 564, 54, 1593, 58, 57, 1130, 107, 618, 631, 1659, 1670, 1162, 1675, 142, 655, 659, 1692, 1186, 675, 678, 1704, 170, 1712, 178, 696, 1722, 1211, 702, 1727, 1728, 194, 1737, 1738, 716, 1230, 734, 224, 747, 750, 754, 1810, 1302, 1305, 1308, 806, 1318, 1321, 306, 308, 1848, 826, 1851, 1361, 1378, 357, 1899, 1906, 1919, 903, 912, 1458, 948, 438, 1471, 1476, 994]
private def Q11_times11 : Table := (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x5c436d44001e6e1f5b426c433a396d385d446e452e2d6f2e5c436d4439386e37) (.leaf 0x5b445e45300b5f005a435d4439385e375c455d462f2e5e2f5b445c4500375d36)) (.fork (.leaf 0x713a703972277126723b7138733a72377200713a73287229733c723b74397336) (.leaf 0x721f711e73007203733a723774397336731c721d741b731c7439733675387435))) (.fork (.fork (.leaf 0x5d486e471e1d6f1c5c476d463b3a6e1d5e496f482d2c702d5d486e473a396f34) (.leaf 0x5c475f46310060015b465e453a395f005d485e47302d5f2e5c475d4639385e33)) (.fork (.leaf 0x7241713a7326722573407239743b73307342723b7429732a7441733c753a7433) (.leaf 0x7340720074017302743f733a753a74317441731e7500741d7540743b76397532)))) (.fork (.fork (.fork (.leaf 0x5b426e433e1d6f0000416d423d3a6e375c436f443f2c702d5b426e433e396f36) (.leaf 0x5a435d443f1a5e0159425c433e395d365b445c45402d5d2e5a435b443f385c35)) (.fork (.leaf 0x723b713873267225733c7237743b7336733c723b7429732a743d733c753a7435) (.leaf 0x7320721f74197312743b7336753a743574007312751a7400753a740076397534))) (.fork (.fork (.leaf 0x5c496f481f1c701b5b486e473c3b6f005d4a7049002b712c5c496f483b3a7035) (.leaf 0x5b485e4732195f005a475d463b3a5e195c495d48312c5e2d5b485c473a395d34)) (.fork (.leaf 0x7340723b74007324743f7300753c742f7441733c752a742b7540743d763b7534) (.leaf 0x743f733c75187417753e743b763b75307540743d761b751c763f753c773a7633))))) (.fork (.fork (.fork (.fork (.leaf 0x5b406e412a1f6f205a416d422b2a6e2b5c3f6f40292870295b406e4100296f2a) (.leaf 0x30172f142d0a2e053118000b2c002d0a001630150e0b2f0e321731160f0c2e0f)) (.fork (.leaf 0x5c3b6f0051267021713c702f722f712e5d3c703b50277128723d713c7330722f) (.leaf 0x4d1400054c094b007200710a730872094e134d0c000a4c0b7301720074007301))) (.fork (.fork (.leaf 0x5c496f48000170005b486e472a006f1c5d4a7049282771285c496f4829287029) (.leaf 0x494848472c052d044a4749462b0600074a4949480d0c000d4b484a4710000f0e)) (.fork (.leaf 0x5d40703b50257122723f713c7330722f5e41713c4f2672007340723d74317330) (.leaf 0x4e3f49044d004a03733e723b740773084f404e004e054d04743f733c75067400)))) (.fork (.fork (.fork (.leaf 0x5a3f6f403f00700159406e413e2b6f2c5b3e703f4029712a5a3f6f403f2a702b) (.leaf 0x57185613400b5300581957003f145413581757004100520f5918581540155314)) (.fork (.leaf 0x5b3c701352257100723d7100732e722d5c3d713c51287229733e723d742f732e) (.leaf 0x56155512511252117314720b7413731257125611501151107400730175127400))) (.fork (.fork (.leaf 0x5b4a70491c19711a5a496f480018701b5c4b714a1b1a72275b4a70492a007128) (.leaf 0x564955482d145415574856472c175518574a5649000d5316584957482b165417)) (.fork (.leaf 0x5c3f713c51247223733e723d742f732e5d40723d00257326743f733e7530742f) (.leaf 0x553e543d50135316743d733c75187419563f553e4f005217753e743d76177518)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x6b6a6c696c6b6d6a6a696b686b6a6c6966676d6667686e6765666c6566676d66) (.leaf 0x6c6b6b6a6d6c6c6b6b6a6a696c6b6b6a65666465666765666465636465666465)) (.fork (.leaf 0x70696f68716a7069716800677269716871687067726971687267716673687267) (.leaf 0x716a7069726b716a72697168736a726972677166736872677366726574677366))) (.fork (.fork (.leaf 0x5e596d58001e6e005d5a6c595a596d585f5e6e5f54536f52605f6d605b5a6e59) (.leaf 0x5d526049321f61025c515f00514e604d605f6160535260516160626152515f50)) (.fork (.leaf 0x71587057725571567259710073587257725f7160735472557360726174597358) (.leaf 0x7251714a732072007350724b744d734c73607261745373527461736275527400)))) (.fork (.fork (.fork (.leaf 0x6c6b6d6a6d6c6e6b6b6a6c696c6b6d6a67686e6768696f6866676d6667686e67) (.leaf 0x6d6c6c6b6e6d6d6c6c6b6b6a6d6c6c6b66676566676866676566006566676566)) (.fork (.leaf 0x716a7069726b716a72697168736a726972697168736a72697368726774697368) (.leaf 0x726b716a736c726b736a7269746b736a73687267746973687467736675687467))) (.fork (.fork (.leaf 0x67686e6768696f6866676d6667686e6766676f666768706765666e6566676f66) (.leaf 0x6667656667686667656664656667656665666465666765666465636465666465)) (.fork (.leaf 0x72697168736a7269736872677469736873687267746973687467736675687467) (.leaf 0x7368726774697368746773667568746774677366756874677566746576677566))))) (.fork (.fork (.fork (.fork (.leaf 0x6c6b6d6a6d6c6e6b6b6a6c696c6b6d6a5f5e6e5f5e296f5e64656d6465666e65) (.leaf 0x6d6c6c6b6e6d6d6c6c6b6b6a6d6c6c6b605f61605d005e5d6364626364656364)) (.fork (.leaf 0x6b6a6e696c6b6f6a70696f68716a7069605f6f605d00705d7166706572677166) (.leaf 0x6c6b6b6a6d6c6c6b716a7069726b716a616062615c535d5c7265716473667265))) (.fork (.fork (.leaf 0x5d5a6e5930006f015c5b6d5a5b5a6e595e5d6f5e312870315f5e6e5f5c5b6f5a) (.leaf 0x525100482f062e005150504f504f4f4e5f5e605f000d2f30605f61605150004f)) (.fork (.leaf 0x5e596f5855547055715a7059725971585f5e705f54537154725f7160735a7259) (.leaf 0x515001004e020001724f714e7300724d605f6160535252517360726174517350)))) (.fork (.fork (.fork (.leaf 0x6d6c6e6b6e6d6f6c6c6b6d6a6d6c6e6b5e006f5e5d2a705d63646e6364656f64) (.leaf 0x6e6d6d6c6f6e6e6d6d6c6c6b6e6d6d6c5f5e605f5c595d5c6263616263646263)) (.fork (.leaf 0x6c6b6f6a6d6c706b716a7069726b716a5f5e705f5c59715c7265716473667265) (.leaf 0x6d6c6c6b6e6d6d6c726b716a736c726b605f61605b5a005b7364726374657364))) (.fork (.fork (.leaf 0x5c5b6f5c5b5a705b5d5c6e5d5c5b6f5c5d5c705d5a00715a5e5d6f5e5d5c705b) (.leaf 0x5b5a5c5b5a595b5a5c5b5d5c5b5a5c5b5e5d5f5e59585a595f5e605f5a595b5a)) (.fork (.leaf 0x5d5a705b5a59715a725b715c735a725b5e5d715e59587259735e725f745b735a) (.leaf 0x565100525500545373007253741973545f5e605f56575556745f736075587457)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem Q11_checked11 : checkBlock (verifyAt 11 (fun x => Q11_seeds11.contains x) Q11_times11.get) 11 0 = true := by
  decide +kernel

theorem upper_11 : m (hypercube 11) 4 ≤ 78 := encoded_upper _ _ (certified Q11_checked11)
end Hypercube

end
section


namespace Hypercube
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube


theorem platform_statement : PlatformStatement := by
  intro d hd hne
  refine le_antisymm ?_ (rank_lower d)
  change m (hypercube d) 4 ≤ Budget.target d
  by_cases he : d % 2 = 0
  · exact Even.upper _ hd he
  by_cases hbig : 17 ≤ d
  · exact Odd.upper d hbig (by omega)
  have h : d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact upper_7
  · exact upper_9
  · exact upper_11
  · exact Odd.upper13
  · exact Odd.upper15

end Hypercube

end
theorem OMA.root : type_of% @OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.main := by exact Hypercube.platform_statement

namespace OPG_R2H2
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

private lemma mem_infectIter_mono {V : Type*} (G : SimpleGraph V) (r : ℕ) (A : Set V)
    {m n : ℕ} (h : m ≤ n) : infectIter G r A m ⊆ infectIter G r A n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem exists_ordering_of_percolates (d : ℕ) (A : Set (Fin d → Bool))
    (hP : Percolates (hypercube d) 4 A) :
    ∃ f : (Fin d → Bool) → ℕ, Function.Injective f ∧
      {v : Fin d → Bool | {w | DiffOne v w ∧ f w < f v}.ncard < 4}.ncard ≤ A.ncard := by
  classical
  let e : (Fin d → Bool) ≃ Fin (Fintype.card (Fin d → Bool)) := Fintype.equivFin (Fin d → Bool)
  let N := Fintype.card (Fin d → Bool)
  have hN : 0 < N := Fintype.card_pos
  let t : (Fin d → Bool) → ℕ := fun v => Nat.find (hP v)
  let f : (Fin d → Bool) → ℕ := fun v => t v * N + (e v).val
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hdiv : t u = t v := by
      have h1 : f u / N = t u := by
        dsimp [f]
        rw [mul_comm (t u) N, Nat.mul_add_div hN, Nat.div_eq_of_lt (e u).isLt, add_zero]
      have h2 : f v / N = t v := by
        dsimp [f]
        rw [mul_comm (t v) N, Nat.mul_add_div hN, Nat.div_eq_of_lt (e v).isLt, add_zero]
      rw [← h1, ← h2, huv]
    have hmod : (e u).val = (e v).val := by
      dsimp [f] at huv
      rw [hdiv] at huv
      omega
    exact e.injective (Fin.ext hmod)
  refine ⟨f, hf_inj, ?_⟩
  apply Set.ncard_le_ncard _ (Set.toFinite A)
  intro v hv
  change {w | DiffOne v w ∧ f w < f v}.ncard < 4 at hv
  by_contra hvA
  have ht0 : t v ≠ 0 := by
    intro h0
    have hm : v ∈ infectIter (hypercube d) 4 A 0 := h0 ▸ Nat.find_spec (hP v)
    exact hvA hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht0
  have hmem_succ : v ∈ infectIter (hypercube d) 4 A (k + 1) := by
    have hs : v ∈ infectIter (hypercube d) 4 A (t v) := Nat.find_spec (hP v)
    rwa [hk] at hs
  have hnot_k : v ∉ infectIter (hypercube d) 4 A k := Nat.find_min (hP v) (by omega : k < t v)
  rcases hmem_succ with hprev | h4
  · exact hnot_k hprev
  · have hsub : (hypercube d).neighborSet v ∩ infectIter (hypercube d) 4 A k ⊆
        {w | DiffOne v w ∧ f w < f v} := by
      intro w hw
      refine ⟨?_, ?_⟩
      · have hadj : (hypercube d).Adj v w := hw.1
        rcases hadj.2 with h1 | h2
        · exact h1
        · obtain ⟨i, hi, hrest⟩ := h2
          exact ⟨i, hi.symm, fun j hj => (hrest j hj).symm⟩
      · have htw : t w ≤ k := Nat.find_min' (hP w) hw.2
        have hlt : t w < t v := by omega
        dsimp [f]
        have hu1 : (e w).val < N := (e w).isLt
        nlinarith
    have hcard : 4 ≤ {w | DiffOne v w ∧ f w < f v}.ncard :=
      h4.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    omega

end OPG_R2H2

theorem OMA.solution : OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R2.H2 := by
  intro d hd heven
  have hd5 : d ≠ 5 := by
    rintro rfl
    rcases heven with ⟨k, hk⟩
    omega
  have hm := OMA.root d hd hd5
  have hne : {k : ℕ | ∃ A : Set (Fin d → Bool), A.ncard = k ∧
      OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.Percolates
        (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube d) 4 A}.Nonempty :=
    ⟨Set.univ.ncard, Set.univ, rfl, fun v => ⟨0, Set.mem_univ v⟩⟩
  have hmem := Nat.sInf_mem hne
  change ∃ A : Set (Fin d → Bool), A.ncard =
      OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.m
        (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube d) 4 ∧
      OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.Percolates
        (OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube.hypercube d) 4 A at hmem
  obtain ⟨A, hAcard, hAP⟩ := hmem
  obtain ⟨f, hfinj, hfle⟩ := OPG_R2H2.exists_ordering_of_percolates d A hAP
  exact ⟨f, hfinj, hfle.trans (hAcard.trans hm).le⟩
