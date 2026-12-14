import OMAStatements.S_mo_394707
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_394707 in
theorem OMA.S394707.finSum_eq : ∀ (m : Nat) (g : Fin m → Rat), finSum m g = ∑ i : Fin m, g i
  | 0, _ => by simp [finSum]
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc, ← OMA.S394707.finSum_eq m]
    rfl

open OMA.S_mo_394707 in
theorem OMA.S394707.finSumNat_eq : ∀ (m : Nat) (g : Fin m → Nat), finSumNat m g = ∑ i : Fin m, g i
  | 0, _ => by simp [finSumNat]
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc, ← OMA.S394707.finSumNat_eq m]
    rfl

open OMA.S_mo_394707 in
theorem OMA.S394707.part1a (D : BratteliDiagram) (n : Nat) (τ : TracialState D (n + 1)) :
    (∀ j : Fin (D.rank n), 0 ≤ pullbackWeight D n τ.weight j) ∧
    finSum (D.rank n) (fun j => (blockDim D n j : Rat) * pullbackWeight D n τ.weight j) = 1 := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold pullbackWeight
    rw [OMA.S394707.finSum_eq]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (τ.nonneg i))
  · have h := τ.normalized
    simp only [OMA.S394707.finSum_eq, pullbackWeight, blockDim, OMA.S394707.finSumNat_eq] at h ⊢
    rw [← h]
    simp only [Finset.mul_sum, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring

open OMA.S_mo_394707 in
theorem OMA.S394707.affine (D : BratteliDiagram) (n : Nat) (w₁ w₂ : Fin (D.rank (n + 1)) → Rat) (t : Rat)
    (j : Fin (D.rank n)) :
    pullbackWeight D n (fun i => t * w₁ i + (1 - t) * w₂ i) j =
      t * pullbackWeight D n w₁ j + (1 - t) * pullbackWeight D n w₂ j := by
  simp only [pullbackWeight, OMA.S394707.finSum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

open OMA.S_mo_394707 in
theorem OMA.S394707.convex (D : BratteliDiagram) (σ₁ σ₂ : AFTracialState D) (t : Rat)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ σ : AFTracialState D, ∀ (n : Nat) (j : Fin (D.rank n)),
      (σ.level n).weight j = t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j := by
  refine ⟨⟨fun n => ⟨fun j => t * (σ₁.level n).weight j + (1 - t) * (σ₂.level n).weight j,
    fun j => ?_, ?_⟩, fun n j => ?_⟩, fun n j => rfl⟩
  · have := (σ₁.level n).nonneg j
    have := (σ₂.level n).nonneg j
    have : 0 ≤ 1 - t := by linarith
    positivity
  · have e1 := (σ₁.level n).normalized
    have e2 := (σ₂.level n).normalized
    simp only [OMA.S394707.finSum_eq] at e1 e2 ⊢
    have : ∑ i : Fin (D.rank n), (blockDim D n i : Rat) * (t * (σ₁.level n).weight i + (1 - t) * (σ₂.level n).weight i)
        = t * ∑ i : Fin (D.rank n), (blockDim D n i : Rat) * (σ₁.level n).weight i
          + (1 - t) * ∑ i : Fin (D.rank n), (blockDim D n i : Rat) * (σ₂.level n).weight i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this, e1, e2]; ring
  · show pullbackWeight D n (fun i => t * (σ₁.level (n+1)).weight i + (1 - t) * (σ₂.level (n+1)).weight i) j = _
    rw [OMA.S394707.affine, σ₁.compat, σ₂.compat]

open OMA.S_mo_394707 in
theorem OMA.S394707.tsext {D : BratteliDiagram} {n : Nat} (a b : TracialState D n)
    (h : a.weight = b.weight) : a = b := by
  cases a; cases b; cases h; rfl

open OMA.S_mo_394707 in
theorem OMA.S394707.afext {D : BratteliDiagram} (a b : AFTracialState D)
    (h : a.level = b.level) : a = b := by
  cases a; cases b; cases h; rfl

open OMA.S_mo_394707 in
theorem OMA.S394707.univ (D : BratteliDiagram) (X : Type)
    (f : (n : Nat) → X → TracialState D n)
    (hf : ∀ (n : Nat) (x : X) (j : Fin (D.rank n)),
      pullbackWeight D n (f (n + 1) x).weight j = (f n x).weight j) :
    ∃ u : X → AFTracialState D,
      (∀ (x : X) (n : Nat), (u x).level n = f n x) ∧
      (∀ (u' : X → AFTracialState D),
        (∀ (x : X) (n : Nat), (u' x).level n = f n x) → u' = u) := by
  refine ⟨fun x => ⟨fun n => f n x, fun n j => hf n x j⟩, fun x n => rfl, fun u' hu => ?_⟩
  funext x
  exact OMA.S394707.afext _ _ (funext fun n => hu x n)

instance OMA.S394707.subU (n : Nat) : Subsingleton (Fin (OMA.S_mo_394707.uhf2Diagram.rank n)) :=
  (inferInstance : Subsingleton (Fin 1))

theorem OMA.S394707.uhfDim : ∀ (n : Nat) (j : Fin (OMA.S_mo_394707.uhf2Diagram.rank n)),
    OMA.S_mo_394707.blockDim OMA.S_mo_394707.uhf2Diagram n j = 2 ^ n
  | 0, _ => rfl
  | n + 1, j => by
    show OMA.S_mo_394707.finSumNat (OMA.S_mo_394707.uhf2Diagram.rank n) (fun i => 2 * OMA.S_mo_394707.blockDim OMA.S_mo_394707.uhf2Diagram n i) = _
    rw [OMA.S394707.finSumNat_eq, Fintype.sum_subsingleton _ (⟨0, Nat.zero_lt_one⟩ : Fin (OMA.S_mo_394707.uhf2Diagram.rank n)), OMA.S394707.uhfDim n]
    ring

theorem OMA.S394707.twoDim : ∀ (n : Nat) (j : Fin (OMA.S_mo_394707.twoBranchDiagram.rank n)),
    OMA.S_mo_394707.blockDim OMA.S_mo_394707.twoBranchDiagram n j = 2 ^ n
  | 0, _ => rfl
  | n + 1, j => by
    show OMA.S_mo_394707.finSumNat (OMA.S_mo_394707.twoBranchDiagram.rank n) (fun i => OMA.S_mo_394707.twoBranchDiagram.mult n j i * OMA.S_mo_394707.blockDim OMA.S_mo_394707.twoBranchDiagram n i) = _
    rw [OMA.S394707.finSumNat_eq]
    simp only [OMA.S394707.twoDim n]
    change ∑ i : Fin 2, OMA.S_mo_394707.twoBranchDiagram.mult n j i * 2 ^ n = 2 ^ (n + 1)
    rw [Fin.sum_univ_two]
    have hj : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | _, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h (by simp [OMA.S_mo_394707.twoBranchDiagram])
    rcases hj with hj | hj <;> subst hj <;> simp [OMA.S_mo_394707.twoBranchDiagram] <;> ring

open OMA.S_mo_394707 in
theorem OMA.S394707.uhfWeight (n : Nat) (τ : TracialState uhf2Diagram n) (j : Fin (uhf2Diagram.rank n)) :
    τ.weight j = (1 : Rat) / ((2 ^ n : Nat) : Rat) := by
  have h := τ.normalized
  rw [OMA.S394707.finSum_eq, Fintype.sum_subsingleton _ j, OMA.S394707.uhfDim n] at h
  have hp : ((2 ^ n : Nat) : Rat) ≠ 0 := by positivity
  rw [eq_div_iff hp]
  linarith

open OMA.S_mo_394707 in
theorem OMA.S394707.part2b : ∃ σ : AFTracialState uhf2Diagram,
    (∀ n : Nat, (σ.level n).weight ⟨0, Nat.zero_lt_one⟩ = (1 : Rat) / ((2 ^ n : Nat) : Rat)) ∧
    (∀ σ' : AFTracialState uhf2Diagram, σ' = σ) := by
  have hw : ∀ n, ∃ τ : TracialState uhf2Diagram n, True := by
    intro n
    refine ⟨⟨fun _ => (1 : Rat) / ((2 ^ n : Nat) : Rat), fun _ => by positivity, ?_⟩, trivial⟩
    rw [OMA.S394707.finSum_eq, Fintype.sum_subsingleton _ ⟨0, Nat.zero_lt_one⟩, OMA.S394707.uhfDim n]
    have hp : ((2 ^ n : Nat) : Rat) ≠ 0 := by positivity
    field_simp
  have hu : ∀ n (a b : TracialState uhf2Diagram n), a = b := by
    intro n a b
    apply OMA.S394707.tsext
    funext j
    rw [OMA.S394707.uhfWeight, OMA.S394707.uhfWeight]
  let σ : AFTracialState uhf2Diagram :=
    ⟨fun n => (hw n).choose, fun n j => by
      unfold pullbackWeight
      rw [OMA.S394707.finSum_eq, Fintype.sum_subsingleton _ ⟨0, Nat.zero_lt_one⟩,
        OMA.S394707.uhfWeight, OMA.S394707.uhfWeight]
      change ((2 : Nat) : Rat) * _ = _
      push_cast
      field_simp
      ring⟩
  refine ⟨σ, fun n => OMA.S394707.uhfWeight n _ _, fun σ' => ?_⟩
  exact OMA.S394707.afext _ _ (funext fun n => hu n _ _)

open OMA.S_mo_394707 in
theorem OMA.S394707.pull2 (n : Nat) (w : Fin (twoBranchDiagram.rank (n + 1)) → Rat)
    (j : Fin (twoBranchDiagram.rank n)) :
    pullbackWeight twoBranchDiagram n w j = 2 * w j := by
  unfold pullbackWeight
  rw [OMA.S394707.finSum_eq]
  change ∑ i : Fin 2, ((twoBranchDiagram.mult n i j : Nat) : Rat) * w i = 2 * w j
  rw [Fin.sum_univ_two]
  have hj : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
    rcases j with ⟨_ | _ | _, h⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h (by simp [twoBranchDiagram])
  rcases hj with hj | hj <;> subst hj <;> simp [twoBranchDiagram]

open OMA.S_mo_394707 in
def OMA.S394707.twoW (p : Rat) (n : Nat) : Fin (twoBranchDiagram.rank n) → Rat :=
  fun j => if j.1 = 0 then p / ((2 ^ n : Nat) : Rat) else (1 - p) / ((2 ^ n : Nat) : Rat)

open OMA.S_mo_394707 in
theorem OMA.S394707.part2c (p : Rat) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ σ : AFTracialState twoBranchDiagram,
      (∀ n : Nat,
        (σ.level n).weight ⟨0, Nat.zero_lt_two⟩ = p / ((2 ^ n : Nat) : Rat) ∧
        (σ.level n).weight ⟨1, Nat.lt_succ_self 1⟩ = (1 - p) / ((2 ^ n : Nat) : Rat)) ∧
      (∀ σ' : AFTracialState twoBranchDiagram,
        (σ'.level 0).weight ⟨0, Nat.zero_lt_two⟩ = p → σ' = σ) := by
  have hpos : ∀ n : Nat, (0 : Rat) < ((2 ^ n : Nat) : Rat) := fun n => by positivity
  let τ : (n : Nat) → TracialState twoBranchDiagram n := fun n =>
    ⟨OMA.S394707.twoW p n, fun j => by
      unfold OMA.S394707.twoW
      have := hpos n
      split_ifs
      · positivity
      · have : 0 ≤ 1 - p := by linarith
        positivity, by
      rw [OMA.S394707.finSum_eq]
      simp only [OMA.S394707.twoDim]
      change ∑ i : Fin 2, ((2 ^ n : Nat) : Rat) * OMA.S394707.twoW p n i = 1
      rw [Fin.sum_univ_two]
      unfold OMA.S394707.twoW
      have := (hpos n).ne'
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false]
      push_cast at this ⊢
      field_simp
      ring⟩
  have hstep : ∀ n j, OMA.S394707.twoW p n j = 2 * OMA.S394707.twoW p (n + 1) j := by
    intro n j
    unfold OMA.S394707.twoW
    have := (hpos n).ne'
    push_cast at this ⊢
    split_ifs <;> (rw [pow_succ]; field_simp)
  let σ : AFTracialState twoBranchDiagram :=
    ⟨τ, fun n j => by
      rw [OMA.S394707.pull2]
      exact (hstep n j).symm⟩
  refine ⟨σ, fun n => ⟨?_, ?_⟩, fun σ' h0 => ?_⟩
  · simp [σ, τ, OMA.S394707.twoW]
  · simp [σ, τ, OMA.S394707.twoW]
  · apply OMA.S394707.afext
    funext n
    apply OMA.S394707.tsext
    show (σ'.level n).weight = OMA.S394707.twoW p n
    induction n with
    | zero =>
      have hn := (σ'.level 0).normalized
      rw [OMA.S394707.finSum_eq] at hn
      simp only [OMA.S394707.twoDim] at hn
      change ∑ i : Fin 2, ((2 ^ 0 : Nat) : Rat) * (σ'.level 0).weight i = 1 at hn
      rw [Fin.sum_univ_two] at hn
      funext j
      have hj : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | _, h⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h (by simp [twoBranchDiagram])
      have h0' : (σ'.level 0).weight (0 : Fin 2) = p := h0
      rcases hj with hj | hj <;> subst hj <;> simp [OMA.S394707.twoW] at hn ⊢
      · exact h0'
      · change (σ'.level 0).weight (1 : Fin 2) = 1 - p
        linarith
    | succ n ih =>
      funext j
      have hc := σ'.compat n j
      have h2 := OMA.S394707.pull2 n (σ'.level (n + 1)).weight j
      have h3 := hstep n j
      have h4 : (σ'.level n).weight j = OMA.S394707.twoW p n j := by rw [ih]
      linarith

open OMA.S_mo_394707 in
theorem OMA.S394707.fs2 (g : Fin 2 → Rat) : finSum 2 g = g 0 + g 1 := by
  rw [OMA.S394707.finSum_eq, Fin.sum_univ_two]

open OMA.S_mo_394707 in
theorem OMA.S394707.fs4 (g : Fin 4 → Rat) : finSum 4 g = g 0 + g 1 + g 2 + g 3 := by
  rw [OMA.S394707.finSum_eq, Fin.sum_univ_four]

open OMA.S_mo_394707 in
theorem OMA.S394707.pm (B : Mat4) :
    pullbackMat B 0 0 = B 0 0 + B 2 2 ∧ pullbackMat B 0 1 = B 0 1 + B 2 3 ∧
    pullbackMat B 1 0 = B 1 0 + B 3 2 ∧ pullbackMat B 1 1 = B 1 1 + B 3 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

open OMA.S_mo_394707 in
theorem OMA.S394707.part3a (B : Mat4) (hB : IsState4 B) : IsState2 (pullbackMat B) := by
  obtain ⟨hs, hp, ht⟩ := hB
  obtain ⟨e00, e01, e10, e11⟩ := OMA.S394707.pm B
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e00, e01, e10, e11] <;>
      first | rfl | (rw [hs 0 1, hs 2 3])
  · intro v
    have h1 := hp (fun k => if k = 0 then v 0 else if k = 1 then v 1 else 0)
    have h2 := hp (fun k => if k = 2 then v 0 else if k = 3 then v 1 else 0)
    simp only [OMA.S394707.fs2, OMA.S394707.fs4] at h1 h2 ⊢
    simp at h1 h2
    rw [e00, e01, e10, e11]
    linarith
  · unfold tr2 tr4 at *
    rw [OMA.S394707.fs2, e00, e11]
    rw [OMA.S394707.fs4] at ht
    linarith

open OMA.S_mo_394707 in
theorem OMA.S394707.part3b (B₁ B₂ : Mat4) (t : Rat) (i j : Fin 2) :
    pullbackMat (fun a b => t * B₁ a b + (1 - t) * B₂ a b) i j =
      t * pullbackMat B₁ i j + (1 - t) * pullbackMat B₂ i j := by
  unfold pullbackMat; ring

def OMA.S394707.rho : OMA.S_mo_394707.Mat4 :=
  fun a b => if a.1 % 3 = 0 ∧ b.1 % 3 = 0 then 1 / 2 else 0

def OMA.S394707.P1 : OMA.S_mo_394707.Mat2 :=
  fun a b => if a.1 = 0 ∧ b.1 = 0 then 1 else 0

def OMA.S394707.P2 : OMA.S_mo_394707.Mat2 :=
  fun a b => if a.1 = 1 ∧ b.1 = 1 then 1 else 0

open OMA.S_mo_394707 in
theorem OMA.S394707.part3c : ∃ (ρ₄ : Mat4) (P₁ P₂ : Mat2),
    IsPureState4 ρ₄ ∧
    ¬ IsPureState2 (pullbackMat ρ₄) ∧
    IsPureState2 P₁ ∧ IsPureState2 P₂ ∧ P₁ ≠ P₂ ∧
    ∀ i j : Fin 2, pullbackMat ρ₄ i j = (1 / 2 : Rat) * P₁ i j + (1 / 2 : Rat) * P₂ i j := by
  refine ⟨OMA.S394707.rho, OMA.S394707.P1, OMA.S394707.P2, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_,
    ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro v
    simp only [OMA.S394707.fs4, OMA.S394707.rho]
    norm_num
    nlinarith [sq_nonneg (v 0 + v 3)]
  · unfold tr4; rw [OMA.S394707.fs4]; simp [OMA.S394707.rho]; norm_num
  · funext i k
    unfold mul4
    rw [OMA.S394707.fs4]
    fin_cases i <;> fin_cases k <;> simp [OMA.S394707.rho] <;> norm_num
  · rintro ⟨_, h⟩
    have := congrFun (congrFun h 0) 0
    unfold mul2 at this
    rw [OMA.S394707.fs2] at this
    obtain ⟨e00, e01, e10, e11⟩ := OMA.S394707.pm OMA.S394707.rho
    rw [e00, e01, e10] at this
    simp [OMA.S394707.rho] at this
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro v
    simp only [OMA.S394707.fs2, OMA.S394707.P1]
    norm_num
    nlinarith [sq_nonneg (v 0)]
  · unfold tr2; rw [OMA.S394707.fs2]; simp [OMA.S394707.P1]
  · funext i k
    unfold mul2
    rw [OMA.S394707.fs2]
    fin_cases i <;> fin_cases k <;> simp [OMA.S394707.P1]
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro v
    simp only [OMA.S394707.fs2, OMA.S394707.P2]
    norm_num
    nlinarith [sq_nonneg (v 1)]
  · unfold tr2; rw [OMA.S394707.fs2]; simp [OMA.S394707.P2]
  · funext i k
    unfold mul2
    rw [OMA.S394707.fs2]
    fin_cases i <;> fin_cases k <;> simp [OMA.S394707.P2]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [OMA.S394707.P1, OMA.S394707.P2] at this
  · intro i j
    obtain ⟨e00, e01, e10, e11⟩ := OMA.S394707.pm OMA.S394707.rho
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, e00, e01, e10, e11] <;>
      simp [OMA.S394707.rho, OMA.S394707.P1, OMA.S394707.P2] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_394707.main :=
  ⟨⟨fun D n τ => OMA.S394707.part1a D n τ, OMA.S394707.affine, fun D σ₁ σ₂ t h0 h1 =>
      OMA.S394707.convex D σ₁ σ₂ t h0 h1, OMA.S394707.univ⟩,
    ⟨fun n => OMA.S394707.uhfDim n _, OMA.S394707.part2b, OMA.S394707.part2c⟩,
    ⟨OMA.S394707.part3a, OMA.S394707.part3b, OMA.S394707.part3c⟩⟩
