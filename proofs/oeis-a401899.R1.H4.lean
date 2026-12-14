import OMAReductions.R_oeis_a401899_R1



-- Credit: @manolosake

/-!
# Spectrum of the Fibonacci-weighted cycle

Scott Foltz conjectured the finite and infinite formulas in OEIS A401899.
The periodic and twisted boundary problems give the two spectral counts.
Cayley–Hamilton and the Fibonacci substitution detect all multiple eigenvalues
at the infinite family of lengths. For the remaining finite lengths an integer
certificate and a bound on the roots of a monic polynomial exclude any
additional common zero of the four transfer entries.
-/

namespace FibcycleFloquet

open Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def q1 (M : ℕ → Matrix ι ι K) : ℕ → Matrix ι ι K
  | 0 => 1
  | k+1 => M k * q1 M k

theorem q2 (M : ℕ → Matrix ι ι K) (n : ℕ) :
    q1 M n = ((List.range n).map M).reverse.prod := by
  induction n with
  | zero => rfl
  | succ n h => simp [q1,h,List.range_succ]

def q3 (z : K) {N : ℕ} (k : Fin (N+1)) : K := if k=Fin.last N then z else 1

def q4 (N : ℕ) (M : ℕ → Matrix ι ι K) (z : K) : Submodule K (Fin (N+1) → ι → K) where
  carrier := {v | ∀ k, (M k.val) *ᵥ v k = q3 z k • v (finRotate (N+1) k)}
  zero_mem' := by intro k; simp
  add_mem' := by intro a b ha hb k; simpa only [Pi.add_apply,Matrix.mulVec_add,smul_add] using congrArg₂ (·+·) (ha k) (hb k)
  smul_mem' := by
    intro t a ha k
    change (M k.val) *ᵥ (t • a k) = q3 z k • (t • a (finRotate (N+1) k))
    rw [Matrix.mulVec_smul, ha k, smul_comm]

def q5 (N : ℕ) (M : ℕ → Matrix ι ι K) (z : K) : Submodule K (ι → K) where
  carrier := {u | q1 M (N+1) *ᵥ u = z • u}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change q1 M (N+1) *ᵥ (a+b) = z • (a+b)
    simpa only [Matrix.mulVec_add,smul_add] using congrArg₂ (·+·) ha hb
  smul_mem' := by
    intro t a ha
    change q1 M (N+1) *ᵥ (t • a) = z • t • a
    rw [Matrix.mulVec_smul, show q1 M (N+1) *ᵥ a = z • a from ha, smul_comm]

theorem q6 {N : ℕ} (j : Fin N) : finRotate (N+1) j.castSucc = j.succ := finRotate_of_lt j.isLt

theorem q7 {N : ℕ} {M : ℕ → Matrix ι ι K} {z : K} (u : q4 N M z) (k : Fin (N+1)) :
    u.val k = q1 M k.val *ᵥ u.val 0 := by
  induction k using Fin.induction with
  | zero => simp [q1]
  | succ j ih =>
    have h := u.prop j.castSucc
    rw [q6, q3, if_neg (Fin.castSucc_ne_last j), one_smul] at h
    rw [← h, ih, Matrix.mulVec_mulVec]
    rfl

theorem q8 {N : ℕ} {M : ℕ → Matrix ι ι K} {z : K} (u : q4 N M z) :
    u.val 0 ∈ q5 N M z := by
  have h := u.prop (Fin.last N)
  rw [finRotate_last, q3, if_pos rfl, q7 u (Fin.last N), Matrix.mulVec_mulVec] at h
  exact h

theorem q9 {N : ℕ} {M : ℕ → Matrix ι ι K} {z : K} (u : q5 N M z) :
    (fun k : Fin (N+1) => q1 M k.val *ᵥ u.val) ∈ q4 N M z := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [finRotate_last, q3, if_pos rfl, Matrix.mulVec_mulVec]
    simpa [q1] using (show q1 M (N+1) *ᵥ u.val = z • u.val from u.prop)
  | cast j =>
    rw [q6, q3, if_neg (Fin.castSucc_ne_last j), one_smul, Matrix.mulVec_mulVec]
    rfl

/-- Evaluation at the initial vertex is a linear equivalence, including at singular spectral values. -/
def q10 (N : ℕ) (M : ℕ → Matrix ι ι K) (z : K) : q4 N M z ≃ₗ[K] q5 N M z where
  toFun u := ⟨u.val 0, q8 u⟩
  invFun u := ⟨fun k => q1 M k.val *ᵥ u.val, q9 u⟩
  left_inv u := by apply Subtype.ext; funext k; exact (q7 u k).symm
  right_inv u := by apply Subtype.ext; simp [q1]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FibcycleFloquet

namespace FibcycleOperator

open Matrix Fintype
open scoped BigOperators

variable {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]

noncomputable def q11 (ρ : Equiv.Perm ι) (φ : ι → K) (j : ι) : ι → K :=
  (Pi.single j 1 : ι → K) - star (φ j) • Pi.single (ρ j) 1

noncomputable def row (ρ : Equiv.Perm ι) (φ : ι → K) (j : ι) : ι → K :=
  (Pi.single j 1 : ι → K) - φ j • Pi.single (ρ j) 1

noncomputable def lap (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) : Matrix ι ι K :=
  ∑ j : ι, (w j : K) • vecMulVec (q11 ρ φ j) (row ρ φ j)

omit [Fintype ι] in
theorem q12 (ρ : Equiv.Perm ι) (φ : ι → K) (i j : ι) :
    star (q11 ρ φ j i) = row ρ φ j i := by
  have singleFixed (k : ι) : star ((Pi.single k 1 : ι → K) i) = (Pi.single k 1 : ι → K) i := by
    rw [Pi.single_apply]; split <;> simp
  simp only [q11,row,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,star_sub,star_mul,
    star_star,singleFixed]
  ring

theorem q13 (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) : (lap ρ φ w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [lap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,map_sum,RCLike.star_def]
  apply Finset.sum_congr rfl
  intro k _
  have h₁ := q12 ρ φ j k
  have h₂ : star (row ρ φ k i) = q11 ρ φ k i := by rw [←q12,star_star]
  have hw : star (w k : K) = (w k : K) := RCLike.conj_ofReal _
  change star ((w k : K)*(q11 ρ φ k j * row ρ φ k i)) = _
  rw [star_mul,star_mul,h₁,h₂,hw]
  ring

theorem q14 (ρ : Equiv.Perm ι) (φ : ι → K) (j : ι) (v : ι → K) :
    row ρ φ j ⬝ᵥ v = v j - φ j * v (ρ j) := by
  simp [row,sub_dotProduct,smul_dotProduct,single_dotProduct]

noncomputable def q15 (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) (v : ι → K) (j : ι) : K :=
  (w j : K)*(φ j*v (ρ j)-v j)

theorem q16 (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) (v : ι → K) (i : ι) :
    (lap ρ φ w *ᵥ v) i = star (φ (ρ.symm i))*q15 ρ φ w v (ρ.symm i) - q15 ρ φ w v i := by
  simp only [lap,Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,q14,
    Pi.smul_apply,smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
  have expand (j : ι) :
      (w j : K)*(q11 ρ φ j i*(v j-φ j*v (ρ j))) =
      (if j=ρ.symm i then star (φ j)*q15 ρ φ w v j else 0) -
        (if j=i then q15 ρ φ w v j else 0) := by
    have hi : i = ρ j ↔ j = ρ.symm i := (eq_comm.trans ρ.eq_symm_apply.symm)
    simp only [q11,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,hi,
      eq_comm (a:=i) (b:=j),q15]
    split_ifs <;> ring
  simp_rw [expand,Finset.sum_sub_distrib]
  simp

theorem q17 (n : ℕ) : lap (finRotate n) (fun _ => (1:ℝ)) (fun j => ((1+OMA.S_oeis_a401899.fibWord j.val:ℕ):ℝ)) =
    OMA.S_oeis_a401899.lap n := by
  simp [lap,q11,row,OMA.S_oeis_a401899.lap]

end FibcycleOperator

namespace FibcycleCoordinates

open Matrix FibcycleFloquet FibcycleOperator

variable {K : Type*} [RCLike K]

noncomputable def step (w : ℕ → ℝ) (r : K) (j : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  let s : K := (w j : K)⁻¹
  !![1-s*r,s;-r,1]

abbrev rot (N : ℕ) : Equiv.Perm (Fin (N+1)) := finRotate (N+1)

noncomputable def q18 (N : ℕ) (z : K) (w : ℕ → ℝ) :=
  lap (rot N) (q3 z) (fun k => w k.val)

noncomputable def q19 {N : ℕ} (z : K) (w : ℕ → ℝ) (v : Fin (N+1) → K) (k : Fin (N+1)) : K :=
  star (q3 z ((rot N).symm k)) * q15 (rot N) (q3 z) (fun i => w i.val) v ((rot N).symm k)

noncomputable def q20 {N : ℕ} (z : K) (w : ℕ → ℝ) (v : Fin (N+1) → K) (k : Fin (N+1)) : Fin 2 → K :=
  ![v k,q19 z w v k]

theorem q21 {N : ℕ} {z : K} (hz : z*star z = 1) (k : Fin (N+1)) :
    q3 z k * star (q3 z k) = 1 := by
  by_cases h : k = Fin.last N
  · simp only [q3,if_pos h,hz]
  · simp only [q3,if_neg h,star_one,mul_one]

theorem q22 {N : ℕ} {z : K} (hz : z*star z = 1) (w : ℕ → ℝ) (v : Fin (N+1) → K)
    (k : Fin (N+1)) : q3 z k*q19 z w v (rot N k) =
      q15 (rot N) (q3 z) (fun i => w i.val) v k := by
  simp only [q19,Equiv.symm_apply_apply,←mul_assoc,q21 hz,one_mul]

theorem q23 {N : ℕ} (z r : K) (w : ℕ → ℝ) (x : Fin (N+1) → Fin 2 → K) :
    x ∈ q4 N (step w r) z ↔ ∀ k : Fin (N+1),
      ((1-(w k.val : K)⁻¹*r)*x k 0+(w k.val : K)⁻¹*x k 1 = q3 z k*x (rot N k) 0) ∧
      (-r*x k 0+x k 1 = q3 z k*x (rot N k) 1) := by
  constructor
  · intro h k
    have h₀ := congrFun (h k) 0
    have h₁ := congrFun (h k) 1
    simpa [step,Matrix.mulVec, dotProduct,Fin.sum_univ_two,rot] using And.intro h₀ h₁
  · intro h k
    obtain ⟨a,b⟩ := h k
    funext i; fin_cases i
    · simpa [step,Matrix.mulVec,dotProduct,Fin.sum_univ_two,rot] using a
    · simpa [step,Matrix.mulVec,dotProduct,Fin.sum_univ_two,rot] using b

theorem q24 {N : ℕ} {z : K} (hz : z*star z = 1) {r : K} {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) {v : Fin (N+1) → K}
    (hv : v ∈ Module.End.eigenspace (q18 N z w).mulVecLin r) : q20 z w v ∈ q4 N (step w r) z := by
  rw [q23]
  intro k
  have e := congrFun (Module.End.mem_eigenspace_iff.mp hv) k
  change (lap (rot N) (q3 z) (fun i => w i.val) *ᵥ v) k = r*v k at e
  rw [FibcycleOperator.q16] at e
  change q19 z w v k - q15 (rot N) (q3 z) (fun i => w i.val) v k = r*v k at e
  have eqf : -r*v k+q19 z w v k = q15 (rot N) (q3 z) (fun i => w i.val) v k := by linear_combination e
  change (_ * v k + _ * q19 z w v k = q3 z k * v (rot N k)) ∧
    (-r * v k + q19 z w v k = q3 z k * q19 z w v (rot N k))
  refine ⟨?_,eqf.trans (q22 hz w v k).symm⟩
  dsimp only [q15] at eqf
  field_simp [hw k.val]
  linear_combination eqf

theorem q25 {N : ℕ} {z r : K} (hz : z*star z = 1) {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) {x : Fin (N+1) → Fin 2 → K} (hx : x ∈ q4 N (step w r) z) :
    (∀ k, x k 1 = q19 z w (fun j => x j 0) k) ∧
    (fun j => x j 0) ∈ Module.End.eigenspace (q18 N z w).mulVecLin r := by
  have equations := (q23 z r w x).mp hx
  let v := fun j => x j 0
  have fluxOut (k : Fin (N+1)) (hw : (w k.val : K) ≠ 0) :
      q15 (rot N) (q3 z) (fun i => w i.val) v k = -r*v k+x k 1 := by
    have a := (equations k).1
    dsimp only [q15,v]
    field_simp [hw] at a
    linear_combination -a
  have recovered (k : Fin (N+1)) : x k 1 = q19 z w v k := by
    let p := (rot N).symm k
    have e : rot N p = k := (rot N).apply_symm_apply k
    have a := (equations p).2
    have b := fluxOut p (hw p.val)
    change q15 (rot N) (q3 z) (fun i => w i.val) v p = -r*x p 0+x p 1 at b
    rw [←b,e] at a
    change x k 1 = star (q3 z p)*q15 (rot N) (q3 z) (fun i => w i.val) v p
    rw [a,←mul_assoc,mul_comm (star _) _,q21 hz,one_mul]
  refine ⟨recovered,Module.End.mem_eigenspace_iff.mpr ?_⟩
  funext k
  change (lap (rot N) (q3 z) (fun i => w i.val) *ᵥ v) k = r*v k
  rw [FibcycleOperator.q16]
  change q19 z w v k - q15 (rot N) (q3 z) (fun i => w i.val) v k = r*v k
  rw [←recovered,fluxOut _ (hw k.val)]
  ring

noncomputable def q26 {N : ℕ} {z : K} (r : K) (hz : z*star z = 1) {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) :
    Module.End.eigenspace (q18 N z w).mulVecLin r ≃ₗ[K] q4 N (step w r) z where
  toFun v := ⟨q20 z w v.val,q24 hz hw v.prop⟩
  invFun x := ⟨fun j => x.val j 0,(q25 hz hw x.prop).2⟩
  left_inv v := rfl
  right_inv x := by
    apply Subtype.ext
    funext k i
    fin_cases i
    · rfl
    · exact ((q25 hz hw x.prop).1 k).symm
  map_add' v u := by
    apply Subtype.ext
    funext k i
    fin_cases i
    · rfl
    · simp [q20,q19,q15]; ring
  map_smul' t v := by
    apply Subtype.ext
    funext k i
    fin_cases i
    · rfl
    · simp [q20,q19,q15]; ring

theorem q27 {N : ℕ} {z : K} (r : K) (hz : z*star z = 1) {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) :
    Module.finrank K (Module.End.eigenspace (q18 N z w).mulVecLin r) =
    Module.finrank K (Module.End.eigenspace (q1 (step w r) (N+1)).mulVecLin z) := by
  let iso := (q26 (N:=N) r hz hw).trans (q10 N (step w r) z)
  have e : q5 N (step w r) z = Module.End.eigenspace (q1 (step w r) (N+1)).mulVecLin z := by
    ext v
    change (q1 (step w r) (N+1) *ᵥ v = z • v) ↔ _
    exact (Module.End.mem_eigenspace_iff (f:=(q1 (step w r) (N+1)).mulVecLin) (μ:=z) (x:=v)).symm
  rw [←e]
  exact iso.finrank_eq

end FibcycleCoordinates

namespace FibcycleFixedRank

open Matrix Module

variable {K : Type*} [Field K]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

theorem q28 {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (z : K) (v : ι → K) :
    v ∈ Module.End.eigenspace M.mulVecLin z ↔ M *ᵥ v = z • v := Module.End.mem_eigenspace_iff

theorem q29 (M : Mat K) (z : K) : finrank K (Module.End.eigenspace M.mulVecLin z) ≤ 2 := by
  simpa using (Module.End.eigenspace M.mulVecLin z).finrank_le

theorem q30 (M : Mat K) (z : K) : finrank K (Module.End.eigenspace M.mulVecLin z) = 2 ↔ M = z • 1 := by
  have eqtop : Module.End.eigenspace M.mulVecLin z = ⊤ ↔ M = z • 1 := by
    constructor
    · intro ht
      ext i j
      have e : (Pi.single j 1 : Fin 2 → K) ∈ Module.End.eigenspace M.mulVecLin z := ht ▸ Submodule.mem_top
      have h := congrFun ((q28 M z _).mp e) i
      by_cases h' : i=j <;> simpa [Matrix.mulVec_single_one,Matrix.col_apply,Matrix.smul_apply,Matrix.one_apply,Pi.single_apply,h',eq_comm] using h
    · rintro rfl
      apply top_unique
      intro u _
      rw [q28,Matrix.smul_mulVec,Matrix.one_mulVec]
  constructor
  · intro h
    exact eqtop.mp (Submodule.eq_top_of_finrank_eq (by simpa using h))
  · intro h
    rw [eqtop.mpr h]; simp

theorem q31 {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (z : K) :
    (M-z • 1).det = 0 ↔ 0 < finrank K (Module.End.eigenspace M.mulVecLin z) := by
  classical
  rw [←Matrix.exists_mulVec_eq_zero_iff,Module.finrank_pos_iff]
  constructor
  · rintro ⟨v,hv,h⟩
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at h
    exact ⟨⟨⟨v,(q28 _ _ _).mpr h⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
  · intro h
    obtain ⟨v,hv⟩ := exists_ne (0 : Module.End.eigenspace M.mulVecLin z)
    refine ⟨v.val,(fun h => hv (Subtype.ext h)),?_⟩
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,(q28 _ _ _).mp v.prop,sub_self]

theorem q32 (T : Mat ℝ) (ht : T.det=1) :
    let M := T.map (algebraMap ℝ ℂ)
    finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ≤ 1 ∧
    (0 < finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ↔ T.trace=0) := by
  let M := T.map (algebraMap ℝ ℂ)
  change finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ≤ 1 ∧
    (0 < finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ↔ T.trace=0)
  have hm : M.det = 1 := by simpa [M] using ((algebraMap ℝ ℂ).map_det T).symm.trans (by rw [ht,map_one])
  constructor
  · have h := q29 M Complex.I
    have hn : M ≠ Complex.I • 1 := by
      intro he
      rw [he,Matrix.det_smul] at hm
      norm_num [Complex.I_sq] at hm
    have h' := (q30 M Complex.I).not.mpr hn
    omega
  · rw [←q31]
    have he : (M - Complex.I • 1).det = -(Complex.I * (T.trace : ℂ)) := by
      have hh := congrArg (algebraMap ℝ ℂ) ht
      simp [Matrix.det_fin_two] at hh
      simp [Matrix.det_fin_two,Matrix.trace_fin_two,M,Matrix.map_apply]
      linear_combination hh + Complex.I_sq
    rw [he,neg_eq_zero,mul_eq_zero]
    simp

end FibcycleFixedRank

namespace FibcycleSpectralCount

open Finset

theorem q33 {ι β : Type*} [Fintype ι] [DecidableEq β] (f : ι → β)
    (bound : ∀ r, (univ.filter (fun i => f i = r)).card ≤ 2) :
    (Set.range f).ncard + {r : β | (univ.filter (fun i => f i = r)).card = 2}.ncard =
      Fintype.card ι := by
  classical
  let s := univ.image f
  let cnt := fun r => (univ.filter (fun i => f i = r)).card
  have support (r : β) : r ∈ s ↔ 0 < cnt r := by
    simp [s, cnt, card_pos, Finset.Nonempty]
  have all : Set.range f = ↑s := by ext r; simp [s]
  have doubles : {r : β | cnt r = 2} = ↑(s.filter fun r => cnt r = 2) := by
    ext r; simp only [Set.mem_setOf_eq, mem_coe, mem_filter, support]
    omega
  change (Set.range f).ncard + {r : β | cnt r = 2}.ncard = Fintype.card ι
  rw [all, doubles, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have sumcnt : s.sum cnt = Fintype.card ι := by
    simpa only [card_univ] using (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := univ) (t := s) fun i hi => mem_image_of_mem f hi).symm
  have each (r : β) (hr : r ∈ s) : cnt r = 1 + (if cnt r = 2 then 1 else 0) := by
    have hp := (support r).mp hr
    have hb : cnt r ≤ 2 := bound r
    split <;> omega
  rw [← sumcnt, Finset.sum_congr rfl each, Finset.sum_add_distrib]
  simp

end FibcycleSpectralCount

namespace FibcycleEigenCount

open Matrix Module Finset

variable {K : Type*} [RCLike K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}

noncomputable def q34 (hA : A.IsHermitian) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin

noncomputable def q35 (r : K) :
    Module.End.eigenspace A.toEuclideanLin r ≃ₗ[K] Module.End.eigenspace A.mulVecLin r where
  toFun v := ⟨WithLp.ofLp v.val, Module.End.mem_eigenspace_iff.mpr
    (congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp v.prop))⟩
  invFun v := ⟨WithLp.toLp 2 v.val, Module.End.mem_eigenspace_iff.mpr
    (congrArg (WithLp.toLp 2) (Module.End.mem_eigenspace_iff.mp v.prop))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_smul' _ _ := rfl
  map_add' _ _ := rfl

theorem q36 (hA : A.IsHermitian) (r : ℝ) :
    (univ.filter (fun j => q34 hA j = r)).card =
      finrank K (Module.End.eigenspace A.mulVecLin (r:K)) := by
  classical
  have c := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    finrank_euclideanSpace_fin (r:K)
  rw [←(q35 (A:=A) (r:K)).finrank_eq]
  refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) c
  intro j _
  exact (RCLike.ofReal_inj (K:=K)).symm

theorem q37 (hA : A.IsHermitian) (r : ℝ) :
    r ∈ Set.range (q34 hA) ↔ 0 < finrank K (Module.End.eigenspace A.mulVecLin (r:K)) := by
  classical
  rw [←q36 hA,Finset.card_pos]
  simp [Finset.Nonempty,Set.mem_range]

theorem q38 (hA : A.IsHermitian) (h : ∀ r : ℝ, finrank K (Module.End.eigenspace A.mulVecLin (r:K)) ≤ 1) :
    (Set.range (q34 hA)).ncard = n := by
  classical
  apply (Set.ncard_range_of_injective ?_).trans (Nat.card_fin n)
  intro i j he
  by_contra ne
  have hi : i ∈ univ.filter (fun k => q34 hA k = q34 hA i) := by simp
  have hj : j ∈ univ.filter (fun k => q34 hA k = q34 hA i) := by simp [he]
  have b := Finset.one_lt_card.mpr ⟨i,hi,j,hj,ne⟩
  rw [q36] at b
  have a := h (q34 hA i)
  omega

end FibcycleEigenCount

namespace FibcycleSpectrum

open OMA.S_oeis_a401899 Matrix FibcycleFloquet FibcycleCoordinates Module
open FibcycleFixedRank (Mat)

theorem q39 : ∀ j : ℕ, ∀ c ∈ fibStr j, c=0 ∨ c=1 :=
  Nat.twoStepInduction (by simp [fibStr]) (by simp [fibStr]) fun j h h' c hc => by
    change c ∈ fibStr (j+1) ++ fibStr j at hc
    rcases List.mem_append.mp hc with a | a
    · exact h' c a
    · exact h c a

theorem q40 (j : ℕ) : fibWord j = 0 ∨ fibWord j = 1 := by
  unfold fibWord
  by_cases h : j < (fibStr (j+2)).length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]; simp only [Option.getD_some]; exact q39 _ _ (List.getElem_mem h)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]

def q41 (j : ℕ) : ℝ := ((1+fibWord j : ℕ):ℝ)

theorem q42 {K : Type*} [RCLike K] (j : ℕ) : (q41 j : K) ≠ 0 := by
  have p : 0 < q41 j := by unfold q41; positivity
  exact_mod_cast p.ne'

noncomputable def edge (r : ℝ) (j : ℕ) : Mat ℝ :=
  let s : ℝ := if fibWord j=0 then 1 else 1/2
  !![1-s*r,s;-r,1]

noncomputable def raw (n : ℕ) (r : ℝ) : Mat ℝ := ((List.range n).map (edge r)).reverse.prod

theorem q43 (n : ℕ) (r : ℝ) : q1 (step q41 r) n = raw n r := by
  have e : step q41 r = edge r := by
    funext j
    rcases q40 j with h | h <;> norm_num [step,edge,q41,h]
  rw [e,q2]; rfl

theorem q44 (n : ℕ) (r : ℝ) :
    q1 (step q41 (r:ℂ)) n = (raw n r).map (algebraMap ℝ ℂ) := by
  rw [←q43]
  induction n with
  | zero => simp [q1]
  | succ n ih =>
    rw [q1,q1,Matrix.map_mul,ih]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [step,Matrix.map_apply]

theorem q45 (n : ℕ) (r : ℝ) : (raw n r).det = 1 := by
  rw [←q43]
  induction n with
  | zero => simp [q1]
  | succ n ih => rw [q1,Matrix.det_mul,ih]; simp [step,Matrix.det_fin_two]

theorem q46 (N : ℕ) : q18 N (1:ℝ) q41 = OMA.S_oeis_a401899.lap (N+1) := by
  have e : (q3 (N:=N) (1:ℝ)) = (fun _ => 1) := by funext k; simp [q3]
  rw [q18,e]
  exact FibcycleOperator.q17 _

theorem q47 (N : ℕ) (r : ℝ) :
    finrank ℝ (End.eigenspace (OMA.S_oeis_a401899.lap (N+1)).mulVecLin r) =
    finrank ℝ (End.eigenspace (raw (N+1) r).mulVecLin 1) := by
  have h := q27 (N:=N) (z:=(1:ℝ)) r (by norm_num) (w:=q41) q42
  rwa [q46,q43] at h

theorem q48 (n : ℕ) (hn : 3 ≤ n) : a n + {r : ℝ | raw n r = 1}.ncard = n := by
  classical
  cases n with
  | zero => omega
  | succ N =>
    let L := OMA.S_oeis_a401899.lap (N+1)
    have hL : L.IsHermitian := by rw [show L = q18 N (1:ℝ) q41 from (q46 _).symm]; apply FibcycleOperator.q13
    let f := FibcycleEigenCount.q34 hL
    have count (r : ℝ) : (Finset.univ.filter (fun i => f i=r)).card =
        finrank ℝ (End.eigenspace (raw (N+1) r).mulVecLin 1) :=
      (FibcycleEigenCount.q36 hL r).trans (q47 N r)
    have bound (r : ℝ) : (Finset.univ.filter (fun i => f i=r)).card ≤ 2 := by
      rw [count]; apply FibcycleFixedRank.q29
    have support : {r : ℝ | (L-r • 1).det=0} = Set.range f := by
      ext r
      exact (FibcycleFixedRank.q31 L r).trans (FibcycleEigenCount.q37 hL r).symm
    have doubles : {r : ℝ | raw (N+1) r=1} = {r : ℝ | (Finset.univ.filter (fun i => f i=r)).card=2} := by
      ext r
      simp only [Set.mem_ofPred_eq,count,FibcycleFixedRank.q30,one_smul]
    change {r : ℝ | (L-r • 1).det=0}.ncard + _ = _
    rw [support,doubles]
    simpa using FibcycleSpectralCount.q33 f bound

theorem q49 (n : ℕ) (hn : 3 ≤ n) : {r : ℝ | (raw n r).trace=0}.ncard = n := by
  classical
  cases n with
  | zero => omega
  | succ N =>
    let L := q18 N Complex.I q41
    have hL : L.IsHermitian := FibcycleOperator.q13 _ _ _
    have unitI : Complex.I * star Complex.I = 1 := by simp
    have dim (r : ℝ) : finrank ℂ (End.eigenspace L.mulVecLin (r:ℂ)) =
        finrank ℂ (End.eigenspace ((raw (N+1) r).map (algebraMap ℝ ℂ)).mulVecLin Complex.I) := by
      have h := q27 (N:=N) (r:ℂ) unitI (w:=q41) q42
      rwa [q44] at h
    have small (r : ℝ) : finrank ℂ (End.eigenspace L.mulVecLin (r:ℂ)) ≤ 1 := by
      rw [dim]; exact (FibcycleFixedRank.q32 _ (q45 (N+1) r)).1
    have equal : {r : ℝ | (raw (N+1) r).trace=0} = Set.range (FibcycleEigenCount.q34 hL) := by
      ext r
      have p := (FibcycleFixedRank.q32 _ (q45 (N+1) r)).2.symm
      have q := (congrArg (fun t : ℕ => 0 < t) (dim r).symm).to_iff
      exact (p.trans q).trans (FibcycleEigenCount.q37 hL r).symm
    rw [equal]; exact FibcycleEigenCount.q38 hL small

end FibcycleSpectrum

namespace FibcycleTransfer

noncomputable section

abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def tr (g : G) : ℝ := g.val.trace

theorem q50 (g h : G) : (g*h).val = g.val*h.val := rfl
theorem q51 (g : G) : (g^2).val = g.val^2 := Matrix.SpecialLinearGroup.coe_pow g 2

theorem q52 (g h : G) : tr (g*h) = tr (h*g) :=
  Matrix.trace_mul_comm _ _

theorem q53 (g : G) : tr g⁻¹ = tr g := by
  simp [tr, Matrix.trace_fin_two, Matrix.adjugate_fin_two, add_comm]

theorem q54 (g : G) : g.val + g⁻¹.val = tr g • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tr, Matrix.trace_fin_two, Matrix.adjugate_fin_two] <;> ring

theorem q55 (g : G) : (g^2).val + 1 = tr g • g.val := by
  have h := congrArg (fun A : Mat => A * g.val) (q54 g)
  have hi : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [q51, pow_two]
  simpa only [add_mul, hi, Matrix.smul_mul, one_mul] using h

theorem q56 (g h : G) : tr ((h*g)*g) = tr (h*g) * tr g - tr h := by
  have e := congrArg (fun A : Mat => (h.val * A).trace) (q55 g)
  rw [q51, pow_two] at e
  change (h.val * (g.val * g.val + 1)).trace = (h.val * (tr g • g.val)).trace at e
  simp only [mul_add, mul_one, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul] at e
  change (h.val * g.val * g.val).trace = (h.val * g.val).trace * tr g - h.val.trace
  rw [mul_assoc]
  change (h.val * (g.val*g.val)).trace + h.val.trace = tr g * (h.val*g.val).trace at e
  linarith [mul_comm (tr g) (h.val*g.val).trace]

theorem q57 {t : ℝ} (ht : t ≠ 0) {A B : Mat} (h : t • A = t • B) : A = B := by
  ext i j
  have e := congrFun (congrFun h i) j
  exact mul_left_cancel₀ ht e

theorem q58 {g h : G} (ht : tr g = tr h) (hn : tr g ≠ 0)
    (hs : g^2 = h^2) : g = h := by
  apply Subtype.ext
  apply q57 hn
  calc tr g • g.val = (g^2).val+1 := (q55 g).symm
    _ = (h^2).val+1 := by rw [hs]
    _ = tr g • h.val := by rw [q55, ht]

theorem q59 {g h : G} (ht : tr g ≠ 0) (hs : g^2 = (h⁻¹)^2) : Commute g h := by
  have e : Commute (g^2) h := by rw [hs]; exact (Commute.refl h).inv_left.pow_left 2
  have f : (g^2).val * h.val = h.val * (g^2).val := congrArg Subtype.val e.eq
  apply Subtype.ext
  apply q57 ht
  change tr g • (g.val * h.val) = tr g • (h.val * g.val)
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← q55, add_mul, mul_add, one_mul, mul_one, f]

theorem q60 (p q : G) (hnc : ¬ Commute p q) (hnz : tr p ≠ 0 ∨ tr q ≠ 0) :
    (p*q)^2 * (q*p)^2 = 1 ↔ tr (p*q) = 0 := by
  constructor
  · intro he
    by_contra hn
    have hs : (p*q)^2 = ((q*p)⁻¹)^2 := by
      simpa only [inv_pow] using (eq_inv_of_mul_eq_one_left he)
    have eqinv := q58 ((q52 p q).trans (q53 (q*p)).symm) hn hs
    have hsq : p^2 = (q⁻¹)^2 := calc
      p^2 = p * (p*q) * q⁻¹ := by rw [pow_two]; group
      _ = p * (q*p)⁻¹ * q⁻¹ := by rw [eqinv]
      _ = (q⁻¹)^2 := by group
    rcases hnz with hp | hq
    · exact hnc (q59 hp hsq)
    · have hsq' : q^2 = (p⁻¹)^2 := by simpa using (congrArg Inv.inv hsq).symm
      exact hnc (q59 hq hsq').symm
  · intro hzero
    have hz' : tr (q*p) = 0 := (q52 q p).trans hzero
    have neg_sq (g : G) (h : tr g = 0) : (g^2).val = -1 := by
      have e := q55 g
      rw [h, zero_smul] at e
      exact eq_neg_of_add_eq_zero_left e
    apply Subtype.ext
    change ((p*q)^2).val * ((q*p)^2).val = (1 : Mat)
    rw [neg_sq _ hzero, neg_sq _ hz', neg_mul_neg, one_mul]

def edge (s r : ℝ) : G :=
  ⟨!![1-s*r, s; -r, 1], by rw [Matrix.det_fin_two_of]; ring⟩

theorem q61 (s r : ℝ) : tr (edge s r) = 2-s*r := by
  simp [tr, edge, Matrix.trace_fin_two]; ring

theorem q62 (s t r : ℝ) : tr (edge t r * edge s r) = (2-t*r)*(2-s*r)-2 := by
  rw [tr, q50, Matrix.trace_fin_two]
  simp [edge, Matrix.mul_apply, Fin.sum_univ_two]; ring

def q63 (r : ℝ) : ℕ → G × G
  | 0 => (edge 1 r, edge (1/2) r)
  | m+1 => let (x,y) := q63 r m; (y*x,x)

def q64 (x y z : ℝ) : Prop := (x ≠ 0 ∨ y ≠ 0) ∧ (y ≠ 0 ∨ z ≠ 0) ∧ (z ≠ 0 ∨ x ≠ 0)

theorem q65 {x y z : ℝ} (h : q64 x y z) : q64 z x (z*x-y) := by
  unfold q64 at *
  rcases h with ⟨h1,h2,h3⟩
  refine ⟨h3, ?_, ?_⟩
  · by_cases hx : x = 0
    · right; simpa [hx] using h1.resolve_left (not_not.mpr hx)
    · exact Or.inl hx
  · by_cases hz : z = 0
    · left; simpa [hz] using h2.resolve_right (not_not.mpr hz)
    · exact Or.inr hz

theorem q66 (r : ℝ) (m : ℕ) :
    q64 (tr (q63 r m).1) (tr (q63 r m).2) (tr ((q63 r m).2 * (q63 r m).1)) := by
  induction m with
  | zero =>
    change q64 (tr (edge 1 r)) (tr (edge (1/2) r)) (tr (edge (1/2) r * edge 1 r))
    rw [q61, q61, q62]
    unfold q64
    constructor
    · by_cases h : 2 - 1*r = 0 <;> simp_all <;> linarith
    constructor
    · by_cases h : 2 - 1/2*r = 0 <;> simp_all
    · by_cases h : 2 - 1*r = 0 <;> simp_all
  | succ m ih =>
    let x := (q63 r m).1
    let y := (q63 r m).2
    change q64 (tr (y*x)) (tr x) (tr (x*(y*x)))
    rw [q52 x (y*x), q56]
    exact q65 ih

theorem q67 {r : ℝ} (hr : r ≠ 0) (m : ℕ) : ¬ Commute (q63 r m).1 (q63 r m).2 := by
  induction m with
  | zero =>
    intro h
    have e : (edge 1 r * edge (1/2) r).val 1 1 = (edge (1/2) r * edge 1 r).val 1 1 :=
      congrArg (fun g : G => g.val 1 1) h.eq
    rw [q50, q50] at e
    simp [edge, Matrix.mul_apply, Fin.sum_univ_two] at e
    exact hr (by linarith)
  | succ m ih =>
    intro h
    apply ih
    change ((q63 r m).2 * (q63 r m).1) * (q63 r m).1 =
      (q63 r m).1 * ((q63 r m).2 * (q63 r m).1) at h
    exact (mul_right_cancel (by simpa only [← mul_assoc] using h)).symm

theorem q68 {r : ℝ} (hr : r ≠ 0) (m : ℕ) :
    let x := (q63 r m).1
    let y := (q63 r m).2
    let q := x*y
    (x*q)^2 * (q*x)^2 = 1 ↔ tr (x*q) = 0 := by
  let x := (q63 r m).1
  let y := (q63 r m).2
  apply q60
  · intro h
    apply q67 hr m
    change x * (x*y) = (x*y) * x at h
    exact mul_left_cancel (by simpa only [mul_assoc] using h)
  · have h := (q66 r m).2.2
    rw [q52 y x] at h
    exact h.symm

end
end FibcycleTransfer

namespace FibcycleWords

open OMA.S_oeis_a401899

def q69 (w : List ℕ) : List ℕ := w.flatMap fun c => if c = 0 then [0,1] else [0]

def q70 : ℕ → List ℕ → List ℕ
  | 0, w => w
  | m+1, w => q69 (q70 m w)

theorem q71 (u v : List ℕ) : q69 (u++v) = q69 u ++ q69 v :=
  List.flatMap_append

theorem q72 (m : ℕ) (u v : List ℕ) : q70 m (u++v) = q70 m u ++ q70 m v := by
  induction m with
  | zero => rfl
  | succ m h => simp only [q70, h, q71]

theorem q73 {u v : List ℕ} (h : u <+: v) (m : ℕ) : q70 m u <+: q70 m v := by
  obtain ⟨tail, rfl⟩ := h
  exact ⟨q70 m tail, (q72 m u tail).symm⟩

theorem q74 : ∀ j : ℕ, q69 (fibStr j) = fibStr (j+1) :=
  Nat.twoStepInduction (by decide) (by decide) fun j h h' => by
    change q69 (fibStr (j+1) ++ fibStr j) = fibStr (j+2) ++ fibStr (j+1)
    rw [q71, h, h']

theorem q75 (m j : ℕ) : q70 m (fibStr j) = fibStr (j+m) := by
  induction m with
  | zero => rfl
  | succ m h => simp only [q70, h, q74]; rfl

theorem q76 : ∀ j, (fibStr j).length = Nat.fib (j+2) :=
  Nat.twoStepInduction (by decide) (by decide) fun j h h' => by
    change (fibStr (j+1) ++ fibStr j).length = Nat.fib ((j+2)+2)
    rw [List.length_append, h, h', Nat.fib_add_two (n := j+2), add_comm]

theorem q77 : ∀ j, j < (fibStr j).length :=
  Nat.twoStepInduction (by decide) (by decide) fun j h h' => by
    change j+2 < (fibStr (j+1) ++ fibStr j).length
    rw [List.length_append]; omega

theorem q78 (j : ℕ) : fibStr j <+: fibStr (j+1) := by
  cases j with
  | zero => exact ⟨[1], rfl⟩
  | succ j => exact List.prefix_append _ _

theorem q79 {a b : ℕ} (h : a ≤ b) : fibStr a <+: fibStr b := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih => exact ih.trans (q78 j)

theorem q80 {w : List ℕ} {j : ℕ} (h : w <+: fibStr j) :
    (List.range w.length).map fibWord = w := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range]
  have ht : i < (fibStr (i+2)).length := by have := q77 (i+2); omega
  let b := max j (i+2)
  have h₁ : w <+: fibStr b := h.trans (q79 (le_max_left _ _))
  have h₂ : fibStr (i+2) <+: fibStr b := q79 (le_max_right _ _)
  rw [fibWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact (h₂.getElem ht).trans (h₁.getElem hi).symm

def q81 (p q : List ℕ) : List ℕ := (p++q) ++ (p++q) ++ (q++p) ++ (q++p)

theorem q82 (m : ℕ) : q81 (q70 m [0]) (q70 m [1,0]) <+: fibStr (5+m) := by
  have base : q81 [0] [1,0] <+: fibStr 5 := ⟨[1], rfl⟩
  have h := q73 base m
  simpa only [q81, q72, q75] using h

theorem q83 (m : ℕ) : ((q70 m [0]) ++ (q70 m [1,0])).length = Nat.fib (m+4) := by
  rw [← q72]
  change (q70 m (fibStr 2)).length = Nat.fib (m+4)
  rw [q75, q76]
  congr 1; omega

theorem q84 (m : ℕ) :
    (List.range (4*Nat.fib (m+4))).map fibWord = q81 (q70 m [0]) (q70 m [1,0]) := by
  have h := q80 (q82 m)
  have hl := q83 m
  have len : (q81 (q70 m [0]) (q70 m [1,0])).length = 4*Nat.fib (m+4) := by
    simp only [q81, List.length_append] at *; omega
  rwa [len] at h

end FibcycleWords

namespace FibcycleStructure

open FibcycleTransfer FibcycleWords OMA.S_oeis_a401899

noncomputable section

def q85 (x y : G) (w : List ℕ) : G := ((w.map fun c => if c=0 then x else y).reverse).prod

theorem q86 (x y : G) (u v : List ℕ) :
    q85 x y (u++v) = q85 x y v * q85 x y u := by simp [q85]

theorem q87 (x y : G) (c : ℕ) (w : List ℕ) :
    q85 x y (c::w) = q85 x y w * (if c=0 then x else y) := by simp [q85]

theorem q88 (x y : G) (w : List ℕ) : q85 x y (q69 w) = q85 (y*x) x w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change q85 x y ((if c=0 then [0,1] else [0]) ++ q69 w) = _
    rw [q86, ih, q87]
    by_cases h : c=0 <;> simp [h, q85]

theorem q89 (m : ℕ) (w : List ℕ) : q70 (m+1) w = q70 m (q69 w) := by
  induction m with
  | zero => rfl
  | succ m h => exact congrArg q69 h

theorem q90 (r : ℝ) (m : ℕ) (w : List ℕ) :
    q85 (edge 1 r) (edge (1/2) r) (q70 m w) = q85 (q63 r m).1 (q63 r m).2 w := by
  induction m generalizing w with
  | zero => rfl
  | succ m h => rw [q89, h, q88]; rfl

def raw (n : ℕ) (r : ℝ) : Mat := ((List.range n).map fun j =>
  let s : ℝ := if fibWord j = 0 then 1 else 1/2
  (!![1-s*r, s; -r, 1] : Mat)).reverse.prod

theorem q91 (n : ℕ) (r : ℝ) :
    raw n r = (q85 (edge 1 r) (edge (1/2) r) ((List.range n).map fibWord)).val := by
  have more (u : List ℕ) : (q85 (edge 1 r) (edge (1/2) r) (u.map fibWord)).val =
      (u.map fun j => let s : ℝ := if fibWord j=0 then 1 else 1/2
                      (!![1-s*r, s; -r, 1] : Mat)).reverse.prod := by
    induction u with
    | nil => rfl
    | cons c w h =>
      rw [List.map_cons, q87, q50, h]
      by_cases hc : fibWord c=0 <;> simp [hc, edge]
  exact (more (List.range n)).symm

theorem q92 (m : ℕ) : (List.range (Nat.fib (m+4))).map fibWord =
    q70 m [0] ++ q70 m [1,0] := by
  let p := q70 m [0]
  let q := q70 m [1,0]
  have h : p++q <+: q81 p q := ⟨(p++q)++(q++p)++(q++p), by simp [q81, List.append_assoc]⟩
  have e := q80 (h.trans (q82 m))
  rwa [show (p++q).length = Nat.fib (m+4) from q83 m] at e

theorem q93 (a b : ℝ) : edge a 0 * edge b 0 = edge (a+b) 0 := by
  apply Subtype.ext
  rw [q50]
  ext i j; fin_cases i <;> fin_cases j <;> simp [edge, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem q94 (w : List ℕ) : ∃ t : ℝ, 0 ≤ t ∧ (w ≠ [] → 0 < t) ∧
    q85 (edge 1 0) (edge (1/2) 0) w = edge t 0 := by
  induction w with
  | nil =>
    refine ⟨0, by norm_num, by simp, ?_⟩
    apply Subtype.ext
    change (1 : Mat) = _
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [edge]
  | cons c w ih =>
    obtain ⟨t,ht,_,e⟩ := ih
    by_cases h : c=0
    · refine ⟨t+1, by linarith, fun _ => by linarith, ?_⟩
      rw [q87, if_pos h, e, q93]
    · refine ⟨t+1/2, by linarith, fun _ => by linarith, ?_⟩
      rw [q87, if_neg h, e, q93]

theorem q95 (m : ℕ) (r : ℝ) :
    raw (4*Nat.fib (m+4)) r = 1 ↔ (raw (Nat.fib (m+4)) r).trace = 0 := by
  rw [q91, q91]
  by_cases hr : r=0
  · subst r
    obtain ⟨s,_,hs,hfull⟩ := q94 ((List.range (4*Nat.fib (m+4))).map fibWord)
    obtain ⟨t,_,_,hblock⟩ := q94 ((List.range (Nat.fib (m+4))).map fibWord)
    have hlen : 3 ≤ Nat.fib (m+4) := Nat.fib_mono (show 4 ≤ m+4 by omega)
    have hne : (List.range (4*Nat.fib (m+4))).map fibWord ≠ [] := by
      intro h; have e := congrArg List.length h; simp only [List.length_map, List.length_range, List.length_nil] at e; omega
    have hpos := hs hne
    rw [hfull, hblock]
    have hnot : (edge s 0).val ≠ (1 : Mat) := by
      intro h
      have e := congrFun (congrFun h 0) 1
      change s = 0 at e
      linarith
    apply iff_of_false hnot
    change tr (edge t 0) ≠ 0
    rw [q61]; norm_num
  · rw [q84, q92]
    let x := (q63 r m).1
    let y := (q63 r m).2
    let q := x*y
    have ep : q85 (edge 1 r) (edge (1/2) r) (q70 m [0]) = x := by rw [q90]; simp [q85,x]
    have eq : q85 (edge 1 r) (edge (1/2) r) (q70 m [1,0]) = q := by rw [q90]; simp [q85,q,x,y]
    have hel : ∀ g : G, g.val = (1 : Mat) ↔ g=1 := fun g => ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
    rw [hel]
    simp only [q81, q86, ep, eq]
    change (x*q)*((x*q)*((q*x)*(q*x)))=1 ↔ tr (q*x)=0
    rw [← mul_assoc (x*q) (x*q), ← pow_two, ← pow_two, q52 q x]
    exact q68 hr m

theorem q96 (k : ℕ) (hk : 4 ≤ k) (r : ℝ) :
    raw (4*Nat.fib k) r = 1 ↔ (raw (Nat.fib k) r).trace = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [show k=m+4 by omega]
  exact q95 m r

end
end FibcycleStructure

namespace FibcycleFiniteCertificate

open OMA.S_oeis_a401899

/-- The q81 entries of the integer transfer matrix at 2r=-1009 and its scalar normalization. -/
structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  scale : ℕ
  deriving DecidableEq

def start : State := ⟨1,0,0,1,1⟩

def advance (v : State) (letter : ℕ) : State :=
  let w := if letter=0 then 1 else 2
  ⟨(2*w+1009)*v.a+2*v.c, (2*w+1009)*v.b+2*v.d,
   1009*w*v.a+2*w*v.c, 1009*w*v.b+2*w*v.d, 2*w*v.scale⟩

def common (v : State) : ℕ :=
  Nat.gcd (Nat.gcd (Nat.dist v.a v.scale) v.b) (Nat.gcd v.c (Nat.dist v.d v.scale))

def q97 (n : ℕ) (v : State) : Bool :=
  if n < 3 || [12,20,32,52,84,136,220,356].contains n then true
  else decide (0 < common v ∧ common v ≤ 19*(if [33,53,106].contains n then 1011 else 1))

def q98 (n : ℕ) (v : State) (w : List ℕ) : Bool :=
  q97 n v && match w with
    | [] => true
    | c::cs => q98 (n+1) (advance v c) cs

theorem q99 {w : List ℕ} {n : ℕ} {v : State} (h : q98 n v w = true)
    {k : ℕ} (hk : k ≤ w.length) : q97 (n+k) ((w.take k).foldl advance v) = true := by
  induction w generalizing k n v with
  | nil =>
    have : k=0 := by simpa using hk
    simpa [this, q98] using h
  | cons c cs ih =>
    rw [q98, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have e := ih h.2 (k:=k) (by simpa using hk)
      rw [show n+(k+1)=(n+1)+k by omega]
      exact e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q100 : q98 0 start ((fibStr 13).take 400) = true := by decide +kernel

def atTwoStep (v : ℤ × ℤ × ℤ × ℤ × ℤ) (letter : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (a,b,c,d,t) := v
  let w : ℤ := if letter=0 then 1 else 2
  ((2*w-2)*a+2*c, (2*w-2)*b+2*d, -2*w*a+2*w*c, -2*w*b+2*w*d, 2*w*t)

def atTwo (n : ℕ) : Bool :=
  let (a,b,c,d,t) := ((fibStr 13).take n).foldl atTwoStep (1,0,0,1,1)
  decide (a=t ∧ b=0 ∧ c=0 ∧ d=t)

set_option maxRecDepth 12000 in
theorem q101 : atTwo 33 = true ∧ atTwo 53 = true ∧ atTwo 106 = true := by decide +kernel

end FibcycleFiniteCertificate

namespace FibcycleRootBounds

open Polynomial

/-- An q102 solution rules out all roots of the first transfer entry outside the disk. -/
theorem q102 (Y v q : ℂ) (w : ℝ) (hw : 0 < w) (hw' : w ≤ 2) (hY : 16 < ‖Y‖)
    (hv : 0 < ‖v‖) (hq : ‖q‖ ≤ 4*‖v‖) :
    let nextQ := q + Y/2*v
    let nextV := v + nextQ/(w:ℂ)
    ‖v‖ < ‖nextV‖ ∧ ‖nextQ‖ ≤ 4*‖nextV‖ := by
  let Q := q + Y/2*v
  let V := v + Q/(w:ℂ)
  have hwc : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hflux : Q = (w:ℂ)*(V-v) := by dsimp [V]; field_simp; ring
  have hforce : Y/2*v = (w:ℂ)*(V-v)-q := by rw [← hflux]; dsimp [Q]; ring
  have flux_bound : ‖Q‖ ≤ w*(‖V‖+‖v‖) := by
    calc ‖Q‖ = ‖(w:ℂ)‖ * ‖V-v‖ := by rw [hflux,norm_mul]
      _ ≤ w * (‖V‖+‖v‖) := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]; gcongr; exact norm_sub_le _ _
  have force_bound : ‖Y‖/2 * ‖v‖ ≤ ‖Q‖+‖q‖ := by
    have u := norm_sub_le Q q
    rw [← hflux] at hforce
    rw [← hforce, norm_mul, norm_div] at u
    norm_num at u ⊢
    exact u
  have grows : ‖v‖ < ‖V‖ := by
    by_contra! h
    have sub : w*(‖V‖+‖v‖) ≤ 2*(‖v‖+‖v‖) := by gcongr
    nlinarith [mul_pos (sub_pos.mpr hY) hv]
  refine ⟨grows,?_⟩
  have ub : w*(‖V‖+‖v‖) ≤ 2*(‖V‖+‖V‖) := by gcongr
  linarith

theorem q103 (s : Multiset ℂ) (z : ℂ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ b ∈ s, L ≤ ‖z-b‖) : L^s.card ≤ ‖(s.map (z-·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b bs ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h b (by simp)) (ih fun a ha => h a (by simp [ha])) (by positivity) (norm_nonneg _)

theorem q104 (P : Polynomial ℂ) (hm : P.Monic) (hz : ∀ z ∈ P.roots, ‖z‖ ≤ 16) :
    (993 : ℝ)^P.natDegree ≤ ‖P.eval (1009 : ℂ)‖ := by
  classical
  have spl := IsAlgClosed.splits P
  rw [spl.eval_eq_prod_roots_of_monic hm, spl.natDegree_eq_card_roots]
  apply q103 _ _ _ (by norm_num)
  intro z h
  have e := norm_sub_norm_le (1009 : ℂ) z
  norm_num at e
  linarith [hz z h]

end FibcycleRootBounds

namespace FibcyclePoly

open Matrix Polynomial

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def wt (c : ℕ) : ℕ := if c=0 then 1 else 2

def q105 {R : Type*} [CommRing R] (Y : R) (c : ℕ) : Mat R :=
  let w : R := (wt c : ℕ)
  !![Y+2*w, 2; w*Y, 2*w]

/-- The list is stored in reverse chronological order. -/
def tm {R : Type*} [CommRing R] (Y : R) : List ℕ → Mat R
  | [] => 1
  | c::tail => q105 Y c * tm Y tail

def den : List ℕ → ℕ
  | [] => 1
  | c::tail => 2*wt c*den tail

noncomputable def q106 (l : List ℕ) : Mat (Polynomial ℤ) := tm X l

theorem q107 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (Y : R) (l : List ℕ) :
    (tm Y l).map f = tm (f Y) l := by
  induction l with
  | nil => simp [tm]
  | cons c l h =>
    rw [tm, tm, Matrix.map_mul, h]
    congr 1
    have htwo : f 2 = 2 := by rw [show (2:R)=1+1 by norm_num,map_add,map_one]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;> simp [q105, Matrix.map_apply, htwo]

theorem q108 (Y : ℤ) (l : List ℕ) (i j : Fin 2) :
    ((q106 l) i j).eval Y = tm Y l i j := by
  have h := congrArg (fun Z : Mat ℤ => Z i j) (q107 (Polynomial.evalRingHom Y) X l)
  simpa [q106,Matrix.map_apply] using h

theorem q109 (Y : ℂ) (l : List ℕ) (i j : Fin 2) :
    aeval Y ((q106 l) i j) = tm Y l i j := by
  have h := congrArg (fun Z : Mat ℂ => Z i j) (q107 (aeval Y : Polynomial ℤ →ₐ[ℤ] ℂ).toRingHom X l)
  simpa [q106,Matrix.map_apply] using h

theorem q110 (l : List ℕ) :
    ((q106 l) 0 0).Monic ∧ ((q106 l) 0 0).natDegree = l.length ∧
      ((q106 l) 1 0).natDegree ≤ l.length := by
  induction l with
  | nil => simp [q106,tm]
  | cons c l h =>
    let A := q106 l 0 0
    let B := q106 l 1 0
    let w : ℤ := wt c
    let U : Polynomial ℤ := X+C (2*w)
    have hA : A.Monic := h.1
    have dA : A.natDegree = l.length := h.2.1
    have dB : B.natDegree ≤ l.length := h.2.2
    have eA : q106 (c::l) 0 0 = U*A + C 2*B := by
      simp [q106,tm,q105,U,A,B,w,Matrix.mul_apply,Fin.sum_univ_two]
    have eB : q106 (c::l) 1 0 = (C w*X)*A + C (2*w)*B := by
      simp [q106,tm,q105,A,B,w,Matrix.mul_apply,Fin.sum_univ_two]
    have hU : U.Monic := monic_X_add_C _
    have dU : U.natDegree = 1 := natDegree_X_add_C _
    have dUA : (U*A).natDegree = l.length+1 := by rw [natDegree_mul hU.ne_zero hA.ne_zero,dA,dU]; omega
    have low (z : ℤ) : (C z*B).natDegree ≤ l.length := by
      have q := natDegree_mul_le (p:=C z) (q:=B)
      simpa using q.trans (by simpa using dB : (C z).natDegree + B.natDegree ≤ l.length)
    have less : (C 2 * B).natDegree < (U*A).natDegree := by rw [dUA]; exact Nat.lt_succ_of_le (low 2)
    rw [eA,eB,List.length_cons]
    refine ⟨(hU.mul hA).add_of_left (degree_lt_degree less), (natDegree_add_eq_left_of_natDegree_lt less).trans dUA, ?_⟩
    apply natDegree_add_le_of_degree_le _ (by have := low (2*w); omega)
    have d1 := natDegree_mul_le (p:=C w) (q:=(X:Polynomial ℤ))
    have d2 := natDegree_mul_le (p:=C w*X) (q:=A)
    simp only [natDegree_C,natDegree_X,zero_add] at d1
    omega

theorem q111 {l : List ℕ} (hl : l ≠ []) : (q106 l 0 0 - C (den l : ℤ)).Monic := by
  obtain ⟨h,d,_⟩ := q110 l
  rw [sub_eq_add_neg, ← C_neg]
  apply h.add_of_left (degree_lt_degree ?_)
  rw [natDegree_C,d]
  exact List.length_pos_iff.mpr hl

end FibcyclePoly

namespace FibcyclePolynomialRadius

open FibcyclePoly FibcycleRootBounds Matrix Polynomial

noncomputable def q112 (Y : ℂ) : List ℕ → ℂ × ℂ
  | [] => (1,0)
  | c::l => let (v,q) := q112 Y l
            let Q := q+Y/2*v
            (v+Q/(wt c : ℂ),Q)

theorem q113 (Y : ℂ) (l : List ℕ) :
    tm Y l 0 0 = (den l : ℂ)*(q112 Y l).1 ∧ tm Y l 1 0 = (den l : ℂ)*(q112 Y l).2 := by
  induction l with
  | nil => simp [tm,den,q112]
  | cons c l h =>
    obtain ⟨a,b⟩ := h
    by_cases hc : c=0 <;> constructor <;>
      simp [tm,den,q112,FibcyclePoly.q105,Matrix.mul_apply,Fin.sum_univ_two,wt,hc,a,b] <;> ring

theorem q114 (l : List ℕ) : 0 < den l := by
  induction l with
  | nil => decide
  | cons c l h => by_cases hc : c=0 <;> simp [den,wt,hc] <;> omega

theorem q115 (Y : ℂ) (hY : 16 < ‖Y‖) (l : List ℕ) :
    1 ≤ ‖(q112 Y l).1‖ ∧ ‖(q112 Y l).2‖ ≤ 4*‖(q112 Y l).1‖ ∧ (l ≠ [] → 1 < ‖(q112 Y l).1‖) := by
  induction l with
  | nil => norm_num [q112]
  | cons c l h =>
    have hw : (0:ℝ) < wt c := by by_cases hc : c=0 <;> simp [wt,hc]
    have hw' : (wt c : ℝ) ≤ 2 := by by_cases hc : c=0 <;> simp [wt,hc]
    have e := q102 Y (q112 Y l).1 (q112 Y l).2 (wt c : ℝ) hw hw' hY (lt_of_lt_of_le (by norm_num) h.1) h.2.1
    have first : ‖(q112 Y l).1‖ < ‖(q112 Y (c::l)).1‖ := by simpa [q112] using e.1
    have second : ‖(q112 Y (c::l)).2‖ ≤ 4*‖(q112 Y (c::l)).1‖ := by simpa [q112] using e.2
    exact ⟨h.1.trans first.le,second,fun _ => h.1.trans_lt first⟩

theorem q116 {l : List ℕ} (hl : l ≠ []) (z : ℂ)
    (hz : aeval z (q106 l 0 0 - Polynomial.C (den l : ℤ)) = 0) : ‖z‖ ≤ 16 := by
  by_contra! h
  have hpos := (q115 z h l).2.2 hl
  rw [map_sub, q109, aeval_C, sub_eq_zero] at hz
  have q113₁ := (q113 z l).1
  have d : (den l : ℂ) ≠ 0 := by exact_mod_cast (q114 l).ne'
  have he : (den l : ℂ)*(q112 z l).1 = (den l : ℂ)*1 := by simpa [← q113₁] using hz
  have e := mul_left_cancel₀ d he
  rw [e,norm_one] at hpos
  exact (lt_irrefl _ hpos)

end FibcyclePolynomialRadius

namespace FibcycleFactorCheck

open Polynomial FibcycleRootBounds

def common (A B C D : Polynomial ℤ) : ℕ :=
  Nat.gcd (Nat.gcd (A.eval 1009).natAbs (B.eval 1009).natAbs)
    (Nat.gcd (C.eval 1009).natAbs (D.eval 1009).natAbs)

theorem q117 {A H : Polynomial ℤ} (hm : H.Monic) (hdeg : 0 < H.natDegree)
    (hdiv : H ∣ A) (hroots : ∀ z : ℂ, aeval z A = 0 → ‖z‖ ≤ 16) :
    993 ≤ (H.eval 1009).natAbs := by
  classical
  let f := Int.castRingHom ℂ
  let P := H.map f
  have pm : P.Monic := hm.map f
  have pb : ∀ z ∈ P.roots, ‖z‖ ≤ 16 := by
    intro z hz
    apply hroots z
    have hzero : P.eval z = 0 := (Polynomial.mem_roots pm.ne_zero).mp hz
    have hA : (A.map f).eval z = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd f hdiv) hzero
    simpa [Polynomial.eval_map,Polynomial.aeval_def,f] using hA
  have b := q104 P pm pb
  have pdeg : P.natDegree = H.natDegree := hm.natDegree_map f
  have low : (993:ℝ)^1 ≤ (993:ℝ)^P.natDegree := pow_le_pow_right₀ (by norm_num) (by omega)
  let e : ℤ := Polynomial.eval (1009:ℤ) H
  have hev : P.eval (1009:ℂ) = f e := by simpa [P,e,f] using (Polynomial.eval_map_apply (f:=f) (p:=H) (1009:ℤ))
  rw [hev] at b
  have q : (993:ℝ) ≤ ((H.eval (1009:ℤ)).natAbs : ℝ) := by
    simpa [f,e,Complex.norm_intCast,Nat.cast_natAbs] using low.trans b
  exact_mod_cast q

theorem q118 {F A B C D : Polynomial ℤ} (ha : F ∣ A) (hb : F ∣ B)
    (hc : F ∣ C) (hd : F ∣ D) : (F.eval 1009).natAbs ∣ common A B C D := by
  have h (P : Polynomial ℤ) (hp : F ∣ P) : (F.eval 1009).natAbs ∣ (P.eval 1009).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Polynomial.eval_dvd hp)
  exact Nat.dvd_gcd (Nat.dvd_gcd (h A ha) (h B hb)) (Nat.dvd_gcd (h C hc) (h D hd))

theorem q119 {A B C D : Polynomial ℤ} (hm : A.Monic)
    (hroots : ∀ z : ℂ, aeval z A = 0 → ‖z‖ ≤ 16)
    (hpos : 0 < common A B C D) (hsmall : common A B C D < 993)
    {y : ℝ} (ha : aeval y A = 0) (hb : aeval y B = 0) (hc : aeval y C = 0) (hd : aeval y D = 0) : False := by
  have hi : IsIntegral ℤ y := ⟨A,hm,ha⟩
  have ea := minpoly.isIntegrallyClosed_dvd hi ha
  have low := q117 (minpoly.monic hi) (minpoly.natDegree_pos hi) ea hroots
  have high := Nat.le_of_dvd hpos (q118 ea (minpoly.isIntegrallyClosed_dvd hi hb)
    (minpoly.isIntegrallyClosed_dvd hi hc) (minpoly.isIntegrallyClosed_dvd hi hd))
  omega

theorem q120 {A B C D : Polynomial ℤ} (hm : A.Monic)
    (hroots : ∀ z : ℂ, aeval z A = 0 → ‖z‖ ≤ 16)
    (hpos : 0 < common A B C D) (hsmall : common A B C D ≤ 19*1011)
    (a₂ : A.eval (-2) = 0) (b₂ : B.eval (-2) = 0) (c₂ : C.eval (-2) = 0) (d₂ : D.eval (-2) = 0)
    {y : ℝ} (ha : aeval y A = 0) (hb : aeval y B = 0) (hc : aeval y C = 0) (hd : aeval y D = 0) :
    y = -2 := by
  by_contra hneq
  have hi : IsIntegral ℤ y := ⟨A,hm,ha⟩
  let H := minpoly ℤ y
  let L : Polynomial ℤ := X-Polynomial.C (-2)
  have both (P : Polynomial ℤ) (h₂ : P.eval (-2) = 0) (hy : aeval y P = 0) : L*H ∣ P := by
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr h₂
    change P = L*Q at hQ
    rw [hQ,map_mul] at hy
    have nz : aeval y L ≠ 0 := by
      change aeval y (X-Polynomial.C (-2:ℤ)) ≠ 0
      rw [map_sub,aeval_X,aeval_C]
      exact sub_ne_zero.mpr (by simpa using hneq)
    have hQy := (mul_eq_zero.mp hy).resolve_left nz
    rw [hQ]
    obtain ⟨R,hr⟩ := minpoly.isIntegrallyClosed_dvd hi hQy
    exact ⟨R, by rw [hr,mul_assoc]⟩
  have low := q117 (minpoly.monic hi) (minpoly.natDegree_pos hi)
    (minpoly.isIntegrallyClosed_dvd hi ha) hroots
  have high := Nat.le_of_dvd hpos (q118 (both A a₂ ha) (both B b₂ hb) (both C c₂ hc) (both D d₂ hd))
  have e : (L*H).eval 1009 = 1011*H.eval 1009 := by rw [Polynomial.eval_mul]; norm_num [L]
  rw [e,Int.natAbs_mul] at high
  change 1011*(H.eval 1009).natAbs ≤ _ at high
  change 993 ≤ (H.eval 1009).natAbs at low
  omega

end FibcycleFactorCheck

namespace FibcycleNumericBridge

open FibcycleFiniteCertificate FibcyclePoly Matrix Polynomial

def q121 (v : State) : Mat ℤ := !![(v.a:ℤ),v.b;v.c,v.d]

theorem step (v : State) (c : ℕ) :
    q121 (advance v c) = FibcyclePoly.q105 (1009:ℤ) c * q121 v ∧
    (advance v c).scale = 2*wt c*v.scale := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> by_cases hc : c=0 <;>
      simp [q121,advance,FibcyclePoly.q105,wt,hc,Matrix.mul_apply,Fin.sum_univ_two]
  · by_cases hc : c=0 <;> simp [advance,wt,hc]

theorem q122 (w : List ℕ) :
    q121 (w.foldl advance start) = tm (1009:ℤ) w.reverse ∧
    (w.foldl advance start).scale = den w.reverse := by
  induction w using List.reverseRecOn with
  | nil =>
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · rfl
  | append_singleton w c ih =>
    simpa [List.foldl_append,tm,den,ih.1,ih.2] using step (w.foldl advance start) c

abbrev q123 := ℤ × ℤ × ℤ × ℤ × ℤ

def q124 (v : q123) : Mat ℤ := !![v.1,v.2.1;v.2.2.1,v.2.2.2.1]

def q125 (v : q123) : ℤ := v.2.2.2.2

theorem q126 (v : q123) (c : ℕ) :
    q124 (atTwoStep v c) = FibcyclePoly.q105 (-2:ℤ) c * q124 v ∧
    q125 (atTwoStep v c) = 2*(wt c : ℤ)*q125 v := by
  rcases v with ⟨a,b,q,d,t⟩
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> by_cases hc : c=0 <;>
      simp [q124,atTwoStep,FibcyclePoly.q105,wt,hc,Matrix.mul_apply,Fin.sum_univ_two]
  · by_cases hc : c=0 <;> simp [q125,atTwoStep,wt,hc]

theorem q127 (w : List ℕ) :
    q124 (w.foldl atTwoStep (1,0,0,1,1)) = tm (-2:ℤ) w.reverse ∧
    q125 (w.foldl atTwoStep (1,0,0,1,1)) = (den w.reverse : ℤ) := by
  induction w using List.reverseRecOn with
  | nil =>
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · rfl
  | append_singleton w c ih =>
    simpa [List.foldl_append,tm,den,ih.1,ih.2] using q126 (w.foldl atTwoStep (1,0,0,1,1)) c

theorem q128 (a t : ℕ) : ((a:ℤ)-t).natAbs = Nat.dist a t := by
  by_cases h : t ≤ a
  · rw [←Int.natCast_sub h,Int.natAbs_natCast]
    simp [Nat.dist,Nat.sub_eq_zero_of_le h]
  · have h' : a ≤ t := by omega
    rw [←Int.natAbs_neg,neg_sub,←Int.natCast_sub h',Int.natAbs_natCast]
    simp [Nat.dist,Nat.sub_eq_zero_of_le h']

end FibcycleNumericBridge

namespace FibcycleRawBridge

open Matrix Polynomial FibcyclePoly FibcycleWords OMA.S_oeis_a401899

noncomputable def edge (r : ℝ) (c : ℕ) : Mat ℝ :=
  let s : ℝ := if c=0 then 1 else 1/2
  !![1-s*r,s;-r,1]

noncomputable def q129 (r : ℝ) (l : List ℕ) : Mat ℝ := (l.map (edge r)).prod

noncomputable def raw (n : ℕ) (r : ℝ) : Mat ℝ :=
  ((List.range n).map (fun j => edge r (fibWord j))).reverse.prod

theorem q130 (r : ℝ) (c : ℕ) :
    FibcyclePoly.q105 (-2*r) c = ((2*wt c : ℕ):ℝ) • edge r c := by
  ext i j; fin_cases i <;> fin_cases j <;> by_cases h : c=0 <;>
    norm_num [edge,FibcyclePoly.q105,wt,h,Matrix.smul_apply] <;> ring

theorem q131 (r : ℝ) (l : List ℕ) :
    tm (-2*r) l = (den l : ℝ) • q129 r l := by
  induction l with
  | nil => simp [tm,q129,den]
  | cons c l ih =>
    rw [tm,q130,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp [den,q129]

theorem q132 (Y : ℝ) (l : List ℕ) (i j : Fin 2) :
    aeval Y ((q106 l) i j) = tm Y l i j := by
  have h := congrArg (fun Z : Mat ℝ => Z i j) (q107 (aeval Y : Polynomial ℤ →ₐ[ℤ] ℝ).toRingHom X l)
  simpa [q106,Matrix.map_apply] using h

def q133 (n : ℕ) : List ℕ := (fibStr 13).take n

theorem q134 {n : ℕ} (hn : n ≤ 400) : (q133 n).length = n := by
  have k : 400 ≤ (fibStr 13).length := by rw [q76]; decide
  exact List.length_take_of_le (hn.trans k)

theorem q135 {n : ℕ} (hn : n ≤ 400) (r : ℝ) :
    raw n r = q129 r (q133 n).reverse := by
  have h := q80 (List.take_prefix n (fibStr 13))
  change (List.range (q133 n).length).map fibWord = q133 n at h
  rw [q134 hn] at h
  simp only [raw,q129,List.map_reverse,←h,List.map_map,Function.comp_def]

noncomputable def A (l : List ℕ) : Polynomial ℤ := q106 l 0 0 - Polynomial.C (den l : ℤ)
noncomputable def B (l : List ℕ) : Polynomial ℤ := q106 l 0 1
noncomputable def Cc (l : List ℕ) : Polynomial ℤ := q106 l 1 0
noncomputable def D (l : List ℕ) : Polynomial ℤ := q106 l 1 1 - Polynomial.C (den l : ℤ)

theorem q136 (l : List ℕ) (r : ℝ) :
    q129 r l = 1 ↔ aeval (-2*r) (A l) = 0 ∧ aeval (-2*r) (B l) = 0 ∧
      aeval (-2*r) (Cc l) = 0 ∧ aeval (-2*r) (D l) = 0 := by
  have hd : (den l : ℝ) ≠ 0 := by exact_mod_cast (FibcyclePolynomialRadius.q114 l).ne'
  simp only [A,B,Cc,D,map_sub,aeval_C,q132,q131,Matrix.smul_apply,smul_eq_mul] 
  constructor
  · intro h
    simp [h]
  · rintro ⟨a,b,c,d⟩
    have ha : q129 r l 0 0 = 1 := by apply mul_left_cancel₀ hd; simpa using sub_eq_zero.mp a
    have hb := (mul_eq_zero.mp b).resolve_left hd
    have hc := (mul_eq_zero.mp c).resolve_left hd
    have hd' : q129 r l 1 1 = 1 := by apply mul_left_cancel₀ hd; simpa using sub_eq_zero.mp d
    ext i j; fin_cases i <;> fin_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using hd'

end FibcycleRawBridge

namespace FibcycleResidual

open OMA.S_oeis_a401899 FibcyclePoly FibcycleRawBridge FibcycleNumericBridge Polynomial
open FibcycleFiniteCertificate (State start advance atTwo atTwoStep)

noncomputable def q137 (l : List ℕ) : ℕ :=
  FibcycleFactorCheck.common (A l) (B l) (Cc l) (D l)

theorem q138 (w : List ℕ) :
    q137 w.reverse = FibcycleFiniteCertificate.common (w.foldl advance start) := by
  obtain ⟨hm,hs⟩ := q122 w
  simp [q137,FibcycleFactorCheck.common,A,B,Cc,D,q108,←hm,←hs,q121,
    q128,FibcycleFiniteCertificate.common]

theorem q139 {n : ℕ} (hn : 3 ≤ n) (hN : n ≤ 400)
    (he : n ∉ [12,20,32,52,84,136,220,356]) :
    0 < q137 (q133 n).reverse ∧ q137 (q133 n).reverse ≤ 19*(if n ∈ [33,53,106] then 1011 else 1) := by
  let W := (fibStr 13).take 400
  have hw : W.length = 400 := q134 (n:=400) (by decide)
  have h := FibcycleFiniteCertificate.q99 FibcycleFiniteCertificate.q100 (k:=n)
    (by change n ≤ W.length; omega)
  have sub : ((fibStr 13).take 400).take n = q133 n := by simp [q133,List.take_take,min_eq_left hN]
  rw [Nat.zero_add,sub,FibcycleFiniteCertificate.q97] at h
  simpa [q138,show ¬n<3 by omega,he] using h

def q140 (l : List ℕ) : Prop :=
  (A l).eval (-2) = 0 ∧ (B l).eval (-2) = 0 ∧ (Cc l).eval (-2) = 0 ∧ (D l).eval (-2) = 0

theorem q141 {n : ℕ} (h : atTwo n = true) : q140 (q133 n).reverse := by
  let v := (q133 n).foldl atTwoStep (1,0,0,1,1)
  have hv : v.1 = q125 v ∧ v.2.1 = 0 ∧ v.2.2.1 = 0 ∧ v.2.2.2.1 = q125 v := by
    simpa [atTwo,v,q133,q125] using h
  obtain ⟨hm,hs⟩ := q127 (q133 n)
  change q124 v = _ at hm
  change q125 v = _ at hs
  simpa [q140,A,B,Cc,D,q108,←hm,←hs,q124,sub_eq_zero] using hv

theorem q142 (P : Polynomial ℤ) (h : P.eval (-2) = 0) : aeval (-2:ℝ) P = 0 := by
  have e := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A:=ℝ) (-2:ℤ) P
  simpa [h] using e

theorem q143 (n : ℕ) (hn : 3 ≤ n) (hN : n ≤ 400)
    (he : n ∉ [12,20,32,52,84,136,220,356]) :
    {r : ℝ | raw n r = 1} = if n ∈ [33,53,106] then ({1} : Set ℝ) else ∅ := by
  let l := (q133 n).reverse
  have hl : l ≠ [] := by
    apply List.length_pos_iff.mp
    simp [l,q134 hN]; omega
  have hm : (A l).Monic := q111 hl
  have hr := FibcyclePolynomialRadius.q116 hl
  have sb := q139 hn hN he
  change 0 < q137 l ∧ _ at sb
  ext r
  by_cases hn' : n ∈ [33,53,106]
  · rw [if_pos hn',Set.mem_singleton_iff]
    change raw n r = 1 ↔ r=1
    have iz : q140 l := by
      apply q141
      have h := FibcycleFiniteCertificate.q101
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn'
      rcases hn' with rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    obtain ⟨a₂,b₂,c₂,d₂⟩ := iz
    rw [q135 hN,q136]
    constructor
    · rintro ⟨ha,hb,hc,hd⟩
      have b : q137 l ≤ 19*1011 := by simpa [hn',l] using sb.2
      have e := FibcycleFactorCheck.q120 hm hr sb.1 b a₂ b₂ c₂ d₂ ha hb hc hd
      linarith
    · rintro rfl
      rw [mul_one]
      exact ⟨q142 _ a₂,q142 _ b₂,q142 _ c₂,q142 _ d₂⟩
  · rw [if_neg hn']
    change raw n r = 1 ↔ False
    rw [q135 hN,q136]
    constructor
    · rintro ⟨ha,hb,hc,hd⟩
      have b : q137 l ≤ 19 := by simpa [hn',l] using sb.2
      exact FibcycleFactorCheck.q119 hm hr sb.1 (lt_of_le_of_lt b (by decide)) ha hb hc hd
    · exact False.elim

end FibcycleResidual

namespace FibcycleAssembly
open OMA.S_oeis_a401899

theorem q144 (D : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (q17 : ∀ n : ℕ, 3 ≤ n → a n + {r : ℝ | D n r = 1}.ncard = n)
    (twisted : ∀ n : ℕ, 3 ≤ n → {r : ℝ | (D n r).trace = 0}.ncard = n)
    (blocks : ∀ k : ℕ, 4 ≤ k → ∀ r : ℝ, D (4*Nat.fib k) r = 1 ↔ (D (Nat.fib k) r).trace = 0)
    (finiteCases : ∀ n : ℕ, 3 ≤ n → n ≤ 400 → n ∉ [12,20,32,52,84,136,220,356] →
      {r : ℝ | D n r = 1} = if n ∈ [33,53,106] then ({1} : Set ℝ) else ∅) :
    type_of% @OMA.S_oeis_a401899.main := by
  have fam (k : ℕ) (hk : 4 ≤ k) : a (4*Nat.fib k) = 3*Nat.fib k := by
    have hL : 3 ≤ Nat.fib k := Nat.fib_mono hk
    have hp := q17 (4*Nat.fib k) (by omega)
    have hs : {r : ℝ | D (4*Nat.fib k) r = 1} = {r : ℝ | (D (Nat.fib k) r).trace = 0} :=
      Set.ext (blocks k hk)
    rw [hs, twisted _ hL] at hp
    omega
  have remn (n : ℕ) (hn : 3 ≤ n) (hN : n ≤ 400) (he : n ∉ [12,20,32,52,84,136,220,356]) :
      a n + (if n ∈ [33,53,106] then 1 else 0) = n := by
    have h := q17 n hn
    rw [finiteCases n hn hN he] at h
    split <;> rename_i hc <;> simpa [hc] using h
  refine ⟨?_, fam⟩
  intro n hn hN
  constructor
  · intro p hp he
    have f4 : a 12 = 9 := fam 4 (by decide)
    have f5 : a 20 = 15 := fam 5 (by decide)
    have f6 : a 32 = 24 := fam 6 (by decide)
    have f7 : a 52 = 39 := fam 7 (by decide)
    have f8 : a 84 = 63 := fam 8 (by decide)
    have f9 : a 136 = 102 := fam 9 (by decide)
    have f10 : a 220 = 165 := fam 10 (by decide)
    have f11 : a 356 = 267 := fam 11 (by decide)
    have s1 : a 33 + 1 = 33 := remn 33 (by decide) (by decide) (by decide)
    have s2 : a 53 + 1 = 53 := remn 53 (by decide) (by decide) (by decide)
    have s3 : a 106 + 1 = 106 := remn 106 (by decide) (by decide) (by decide)
    simp only [exc, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      subst n <;> dsimp <;> omega
  · intro h
    have he : n ∉ [12,20,32,52,84,136,220,356] := by
      intro hm
      apply h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hi : n ∉ [33,53,106] := by
      intro hm
      apply h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> decide
    simpa [hi] using remn n hn hN he
end FibcycleAssembly


theorem OMA.solution : OMA.R_oeis_a401899_R1.H4 :=
  FibcycleResidual.q143
