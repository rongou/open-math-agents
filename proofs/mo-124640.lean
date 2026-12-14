import OMAStatements.S_mo_124640

/-!
# Expected hitting time for random adjacent swaps

Every arrangement of k ones can reach every other via adjacent transpositions.
The discrete minimum principle on this finite state space makes the grounded
Laplacian invertible and its Poisson solution nonnegative. That solution
bounds every truncated survival sum. The infinite sum therefore converges,
and satisfies the same first-step equation; uniqueness and Cramer's rule
give the announced determinant ratio.

Question: https://mathoverflow.net/questions/124640/random-walk-on-the-hypercube.
The derivation uses the classical Poisson equation for Markov-chain hitting times.
-/

namespace SwapWalk
open OMA.S_mo_124640
variable {n k : ℕ}

def move (p : Equiv.Perm (Fin (n+1))) (s : State n k) : State n k :=
  ⟨s.val.map p.toEmbedding, (Finset.card_map _).trans s.property⟩

theorem move_mul (p q : Equiv.Perm (Fin (n+1))) (s : State n k) :
    move (p*q) s = move p (move q s) := by
  apply Subtype.ext
  simp only [move, Finset.map_map]
  rfl

theorem transitive (s t : State n k) : ∃ p : Equiv.Perm (Fin (n+1)), move p s=t := by
  let e : {u // u ∈ s.val} ≃ {u // u ∈ t.val} :=
    Finset.equivOfCardEq (s.property.trans t.property.symm)
  have hc : Fintype.card {u // u ∉ s.val} = Fintype.card {u // u ∉ t.val} := by
    simp [Fintype.card_subtype_compl,Fintype.card_coe,s.property,t.property]
  let c := Fintype.equivOfCardEq hc
  let p := Equiv.subtypeCongr e c
  refine ⟨p, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
    change p u ∈ t.val
    have he : p u = (e ⟨u,hu⟩).val := by
      change ((Equiv.sumCompl _).symm.trans ((e.sumCongr c).trans (Equiv.sumCompl _))) u = _
      simp [Equiv.sumCompl_symm_apply_pos (⟨u,hu⟩ : {i // i ∈ s.val})]
    exact he ▸ (e ⟨u,hu⟩).property
  · simp [move,s.property,t.property]

theorem spread (P : State n k → Prop) (closed : ∀ s i, P s → P (step i s))
    {s : State n k} (hs : P s) (t : State n k) : P t := by
  obtain ⟨p,hp⟩ := transitive s t
  let M : Submonoid (Equiv.Perm (Fin (n+1))) :=
    { carrier := {q | ∀ x, P x → P (move q x)}
      one_mem' := by
        intro x h
        have eq : move 1 x = x := by
          apply Subtype.ext
          exact Finset.map_refl
        rw [eq]; exact h
      mul_mem' := by intro a b ha hb x h; rw [move_mul]; exact ha _ (hb _ h) }
  have all : Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) ≤ M := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩ x h; exact closed x i h
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at all
  exact hp ▸ (show p ∈ M from all (Submonoid.mem_top p)) s hs

end SwapWalk

namespace SwapWalk
open OMA.S_mo_124640 Matrix
variable {n k : ℕ}

theorem apply_ground (t : State n k) (f : State n k → ℝ) (s : State n k) :
    ((ground t) *ᵥ f) s =
      if s=t then f s else (n:ℝ)*f s - ∑ i : Fin n, f (step i s) := by
  classical
  by_cases h : s=t
  · simp [Matrix.mulVec,dotProduct,ground,h,ite_mul]
  · simp only [Matrix.mulVec,dotProduct,ground,Matrix.of_apply,h,if_false,sub_mul,
      Finset.sum_sub_distrib,Finset.sum_mul,ite_mul,zero_mul,one_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (State n k))) (t := (Finset.univ : Finset (Fin n)))]
    simp

/-- A nonnegative grounded Laplacian forces the potential itself to be nonnegative. -/
theorem minimum_principle (t : State n k) (f : State n k → ℝ)
    (good : ∀ x, 0 ≤ ((ground t) *ᵥ f) x) : ∀ x, 0 ≤ f x := by
  classical
  let : Nonempty (State n k) := ⟨t⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have low (x) : f u ≤ f x := hu x (Finset.mem_univ x)
  intro x
  by_contra! neg
  have negu : f u < 0 := (low x).trans_lt neg
  have atT : 0 ≤ f t := by simpa [apply_ground] using good t
  have closed : ∀ s i, f s = f u → f (step i s) = f u := by
    intro s i hs
    have ne : s ≠ t := by rintro rfl; linarith
    have H := good s
    rw [apply_ground,if_neg ne,hs] at H
    have each (j : Fin n) : 0 ≤ f (step j s)-f u := sub_nonneg.mpr (low _)
    have zer : (∑ j : Fin n, (f (step j s)-f u)) = 0 := by
      apply le_antisymm
      · rw [Finset.sum_sub_distrib]; simpa using (sub_nonpos.mpr (by linarith) :
          (∑ j : Fin n, f (step j s)) - (n:ℝ)*f u ≤ 0)
      · exact Finset.sum_nonneg fun j _ => each j
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => each j)).mp zer i (Finset.mem_univ _))
  have eq := spread (fun s => f s = f u) closed (s:=u) rfl t
  linarith

theorem nonsingular (t : State n k) : IsUnit (ground t) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g eq
  have nonneg_sub {a b : State n k → ℝ} (h : (ground t) *ᵥ a = (ground t) *ᵥ b) :=
    minimum_principle t (a-b) (by intro x; simp [Matrix.mulVec_sub,h])
  have H := nonneg_sub eq
  have H' := nonneg_sub eq.symm
  funext x
  exact le_antisymm (sub_nonneg.mp (H' x)) (sub_nonneg.mp (H x))

noncomputable def potential (t : State n k) : State n k → ℝ := (ground t)⁻¹ *ᵥ load t

theorem poisson (t : State n k) : ground t *ᵥ potential t = load t := by
  rw [potential,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (nonsingular t)),
    Matrix.one_mulVec]

theorem pos_potential (t s : State n k) : 0 ≤ potential t s := by
  apply minimum_principle t _ _ s
  intro u; rw [poisson]; unfold load; split <;> positivity

theorem cramer_value (t s : State n k) :
    potential t s = ((ground t).updateCol s (load t)).det / (ground t).det := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (nonsingular t)
  apply (eq_div_iff h.ne_zero).mpr
  have hh := congrFun ((ground t).det_smul_inv_mulVec_eq_cramer (load t) h) s
  simpa [potential,Matrix.cramer_apply,smul_eq_mul,mul_comm] using hh

end SwapWalk

namespace SwapWalk
open OMA.S_mo_124640 Matrix
variable {n k : ℕ}

theorem bound_rec (hn : 0<n) (t s : State n k) : potential t s =
    if s=t then 0 else 1 + (∑ i : Fin n, potential t (step i s)) / n := by
  have h := congrFun (poisson t) s
  rw [apply_ground] at h
  by_cases eq : s=t
  · simpa [eq,load] using h
  · simp [eq,load] at h ⊢
    have pos : (0:ℝ)<n := by exact_mod_cast hn
    field_simp; linarith

theorem survives_nonneg (t : State n k) (j : ℕ) (s : State n k) : 0 ≤ survival t j s := by
  induction j generalizing s with
  | zero => simp [survival]; split <;> norm_num
  | succ j ih =>
    simp only [survival]
    split
    · rfl
    · exact div_nonneg (Finset.sum_nonneg (fun i _ => ih _)) (Nat.cast_nonneg _)

theorem partial_bound (hn : 0<n) (t : State n k) (m : ℕ) (s : State n k) :
    (∑ j ∈ Finset.range m, survival t j s) ≤ potential t s := by
  induction m generalizing s with
  | zero => simpa using pos_potential t s
  | succ m ih =>
    rw [Finset.sum_range_succ',bound_rec hn t s]
    by_cases h : s=t
    · simp [survival,h]
    · simp only [survival,h,if_false]
      rw [← Finset.sum_div,Finset.sum_comm]
      have le := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin n) _ => ih (step i s))
      linarith [div_le_div_of_nonneg_right le (Nat.cast_nonneg n : (0:ℝ)≤n)]

theorem tail_summable (hn : 0<n) (t s : State n k) :
    Summable (fun j => survival t j s) :=
  summable_of_sum_range_le (fun j => survives_nonneg t j _) (partial_bound hn t · s)

noncomputable def hitting (t s : State n k) : ℝ := ∑' j, survival t j s

theorem first_step (hn : 0<n) (t s : State n k) : hitting t s =
    if s=t then 0 else 1 + (∑ i : Fin n, hitting t (step i s)) / n := by
  unfold hitting
  rw [(tail_summable hn t s).tsum_eq_zero_add]
  by_cases h : s=t
  · simp [survival,h]
  · simp only [survival,h,if_false]
    rw [tsum_div_const, Summable.tsum_finsetSum (fun (i : Fin n) _ => tail_summable hn t (step i s))]

theorem full (hn : 0<n) (s t : State n k) : (ground t).det ≠ 0 ∧
    HasSum (fun j => survival t j s) (((ground t).updateCol s (load t)).det / (ground t).det) := by
  have unit := nonsingular t
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero,?_⟩
  have h : ground t *ᵥ hitting t = load t := by
    funext x
    rw [apply_ground]
    by_cases hx : x=t
    · simp [hx,load,first_step hn t t]
    · simp only [hx,if_false,load]
      have e := first_step hn t x
      simp only [hx,if_false] at e
      have pos : (0:ℝ)<n := by exact_mod_cast hn
      field_simp at e
      linarith
  have same := Matrix.mulVec_injective_iff_isUnit.mpr unit (h.trans (poisson t).symm)
  rw [← cramer_value,← congrFun same s]
  exact (tail_summable hn t s).hasSum

end SwapWalk

theorem OMA.solution : type_of% @OMA.S_mo_124640.main :=
  fun _ _ hn s t => SwapWalk.full hn s t
