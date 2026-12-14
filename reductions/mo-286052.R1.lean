import OMAStatements.S_mo_286052

/-! Common rectangular cores for sums of binary permanents. Deleting any one
row of a tall core gives a cofactor. Adjoining one row and column can append
any subset sum of those cofactors while preserving all of them. -/

namespace OMA.R_mo_286052_R1

open OMA.S_mo_286052 Matrix Equiv

private theorem expand {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) :
    M.permanent = ∑ i, M i 0 * (M.submatrix i.succAbove Fin.succ).permanent := by
  classical
  conv_lhs => rw [Matrix.permanent,Finset.univ_perm_fin_succ,← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ,← Finset.mul_sum]
  congr 1
  induction i using Fin.cases with
  | zero => simp [Matrix.permanent,Matrix.submatrix]
  | succ k =>
    have h := Matrix.permanent_permute_cols k.cycleRange (M.submatrix k.succ.succAbove Fin.succ)
    rw [← h]
    simp [Matrix.permanent,Matrix.submatrix,Fin.succAbove_cycleRange]

private abbrev Core (n : ℕ) := Fin (n+1) → Fin n → Bool

private def bit (b : Bool) : ℕ := if b then 1 else 0
private def cof {n : ℕ} (B : Core n) (i : Fin (n+1)) : ℕ :=
  (Matrix.of fun r c => bit (B (i.succAbove r) c)).permanent
private def finish {n : ℕ} (B : Core n) (x : Fin (n+1) → Bool) : Fin (n+1) → Fin (n+1) → Bool :=
  fun i => Fin.cons (x i) (B i)
private def pick {n : ℕ} (v : Fin n → ℕ) (x : Fin n → Bool) := ∑ i, bit (x i)*v i

private theorem eval_finish {n : ℕ} (B : Core n) (x : Fin (n+1) → Bool) :
    perm01 (finish B x) = pick (cof B) x := by
  apply (expand _).trans
  simp only [pick,cof,finish,bit,Matrix.submatrix,Fin.cons_zero,Fin.cons_succ]

private theorem corner {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ)
    (h0 : M 0 0=1) (hs : ∀ j : Fin n, M 0 j.succ=0) :
    M.permanent = (M.submatrix Fin.succ Fin.succ).permanent := by
  rw [← Matrix.permanent_transpose M,expand,Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply,h0,hs,one_mul,zero_mul,Finset.sum_const_zero,add_zero,
    Fin.succAbove_zero]
  exact Matrix.permanent_transpose _

private def appendCore {n : ℕ} (B : Core n) (x : Fin (n+1) → Bool) : Core (n+1) :=
  Fin.cons (Fin.cons true (fun _ => false)) (finish B x)

private theorem append_zero {n : ℕ} (B : Core n) (x : Fin (n+1) → Bool) :
    cof (appendCore B x) 0 = pick (cof B) x := by
  rw [← eval_finish]
  simp only [cof,appendCore,Fin.succAbove_zero,Fin.cons_succ]
  rfl

private theorem append_succ {n : ℕ} (B : Core n) (x : Fin (n+1) → Bool) (i : Fin (n+1)) :
    cof (appendCore B x) i.succ = cof B i := by
  unfold cof
  apply (corner _ ?_ ?_).trans
  · congr 1
    ext a b
    simp [Matrix.submatrix,appendCore,finish]
  · simp [appendCore,bit]
  · intro j; simp [appendCore,bit]

private theorem pick_cons {n : ℕ} (v : Fin (n+1) → ℕ) (b : Bool) (x : Fin n → Bool) :
    pick v (Fin.cons b x) = bit b*v 0 + pick (fun i => v i.succ) x := by
  simp [pick, Fin.sum_univ_succ]

private theorem common_sum {n : ℕ} (B : Core n) (x y : Fin (n+1) → Bool) :
    pick (cof B) x + pick (cof B) y ∈ R (n+2) := by
  apply Finset.mem_image.mpr
  refine ⟨finish (appendCore B x) (Fin.cons true y),Finset.mem_univ _,?_⟩
  rw [eval_finish, pick_cons,append_zero]
  simp [append_succ,bit]

private theorem split_matrix {n : ℕ} {a : ℕ} (h : a ∈ R (n+1)) :
    ∃ B : Core n, ∃ x, pick (cof B) x=a := by
  obtain ⟨M,_,rfl⟩ := Finset.mem_image.mp h
  let B : Core n := fun i j => M i j.succ
  let x := fun i => M i 0
  refine ⟨B,x,?_⟩
  rw [← eval_finish]
  congr 1
  funext i j
  induction j using Fin.cases <;> simp [finish,B,x]

private theorem keep_pick {n : ℕ} (B : Core n) (x y : Fin (n+1) → Bool) (b : Bool) :
    pick (cof (appendCore B x)) (Fin.cons b y) =
      bit b * pick (cof B) x + pick (cof B) y := by
  rw [pick_cons,append_zero]
  simp only [append_succ]

/-- A single enlarged core realizes every old subset sum translated by any of
the first 2^k multiples of the selected sum. -/
private theorem affine {n : ℕ} (B : Core n) (x : Fin (n+1) → Bool) (k : ℕ) :
    ∃ C : Core (n+k), ∀ q < 2^k, ∀ y, ∃ z, pick (cof C) z =
      q * pick (cof B) x + pick (cof B) y := by
  induction k with
  | zero =>
    refine ⟨B,fun q hq y => ⟨y,?_⟩⟩
    have h : q=0 := by simp only [pow_zero] at hq; omega
    simp [h]
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    have pos : 0 < 2^k := pow_pos (by decide) _
    obtain ⟨w,hw⟩ := hC (2^k-1) (by omega) x
    have hmax : pick (cof C) w = 2^k * pick (cof B) x := by
      rw [hw,← Nat.succ_mul]
      congr 1
      omega
    refine ⟨appendCore C w,fun q hq y => ?_⟩
    rw [pow_succ] at hq
    by_cases h : q < 2^k
    · obtain ⟨z,hz⟩ := hC q h y
      exact ⟨Fin.cons false z, by simp [keep_pick,bit,hz]⟩
    · obtain ⟨z,hz⟩ := hC (q-2^k) (by omega) y
      refine ⟨Fin.cons true z,?_⟩
      rw [keep_pick,hmax,hz]
      simp only [bit,if_true,one_mul,← add_assoc,← Nat.add_mul]
      have : 2^k+(q-2^k)=q := by omega
      rw [this]

/-- Every arithmetic progression with base value and difference on the same
rectangular core can be realized using k extra rows and columns. -/
theorem affine_values {r k q : ℕ} (B : Fin (r+1) → Fin r → Bool)
    (x y : Fin (r+1) → Bool) (hq : q<2^k) :
    q * perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))
      ∈ R (r+1+k) := by
  obtain ⟨C,hC⟩ := affine B x k
  obtain ⟨z,hz⟩ := hC q hq y
  rw [Nat.succ_add]
  change q * perm01 (finish B x) + perm01 (finish B y) ∈ _
  rw [eval_finish,eval_finish]
  exact Finset.mem_image.mpr ⟨finish C z,Finset.mem_univ _,(eval_finish C z).trans hz⟩

/-- Independently of the rectangular core realizing a, all multiples through
2^k a are present after k extensions. -/
theorem bounded_multiples {r a : ℕ} (hr : 0<r) (ha : a ∈ R r) (k q : ℕ)
    (hq : q≤2^k) : q*a ∈ R (r+k) := by
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨B,x,hx⟩ := split_matrix ha
    by_cases h : q=0
    · have hpos : 0<2^k := pow_pos (by decide) _
      have hzero := affine_values B x (fun _ => false) hpos
      change 0*perm01 (finish B x)+perm01 (finish B (fun _ => false)) ∈ _ at hzero
      simpa [eval_finish,pick,bit,h] using hzero
    · have pred : q-1 < 2^k := by omega
      have hmem := affine_values B x x pred
      change (q-1)*perm01 (finish B x)+perm01 (finish B x) ∈ _ at hmem
      rw [eval_finish,hx,← Nat.succ_mul, show (q-1).succ=q by omega] at hmem
      exact hmem

open scoped Classical

private def certified (n : ℕ) := (R2 (n+1)).filter fun t =>
  ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
    t = perm01 (fun i => Fin.cons (x i) (B i)) + perm01 (fun i => Fin.cons (y i) (B i))

private theorem certified_sub (n : ℕ) : certified n ⊆ R2' (n+1) := by
  intro t ht
  obtain ⟨ht,B,x,y,rfl⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_inter.mpr ⟨ht,by
    change perm01 (finish B x)+perm01 (finish B y) ∈ _
    rw [eval_finish,eval_finish]
    exact common_sum B x y⟩

private abbrev c (n : ℕ) : ℝ := (certified n).card
private abbrev u (n : ℕ) : ℝ := (R2 (n+1) \ certified n).card
private abbrev j (n : ℕ) : ℝ := ((R2 (n+1) \ certified n) ∩ R (n+2)).card

private theorem counts (n : ℕ) :
    ((R2 (n+1)).card : ℝ) = c n + u n ∧ ((R2' (n+1)).card : ℝ) = c n + j n := by
  have h : certified n ⊆ R2 (n+1) := Finset.filter_subset _ _
  have e : (R2 (n+1) \ certified n) ∩ R (n+2) = R2' (n+1) \ certified n := by
    ext t
    simp only [R2',Finset.mem_inter,Finset.mem_sdiff]
    tauto
  constructor
  · exact_mod_cast (Finset.card_sdiff_add_card_eq_card h).symm.trans (Nat.add_comm _ _)
  · unfold c j
    rw [e]
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card (certified_sub n)).symm.trans (Nat.add_comm _ _)

private theorem c_pos (n : ℕ) : 0 < c n := by
  let B : Core n := fun _ _ => false
  let x : Fin (n+1) → Bool := fun _ => false
  let a := perm01 (finish B x)
  have ha : a ∈ R (n+1) := Finset.mem_image.mpr ⟨finish B x,Finset.mem_univ _,rfl⟩
  have hs : a+a ∈ R2 (n+1) := Finset.mem_image.mpr ⟨(a,a),Finset.mem_product.mpr ⟨ha,ha⟩,rfl⟩
  have hc : a+a ∈ certified n := Finset.mem_filter.mpr ⟨hs,B,x,x,rfl⟩
  exact_mod_cast Finset.card_pos.mpr ⟨_,hc⟩

/-- Near balance, only the part of the desired margin left after the certificate surplus needs further hits. -/
def H1 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N < n →
    let S := OMA.S_mo_286052.R2 (n+1)
    let C := S.filter fun t => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = OMA.S_mo_286052.perm01 (fun i => Fin.cons (x i) (B i)) +
          OMA.S_mo_286052.perm01 (fun i => Fin.cons (y i) (B i))
    let c : ℝ := C.card
    let u : ℝ := (S \ C).card
    let j : ℝ := ((S \ C) ∩ OMA.S_mo_286052.R (n+2)).card
    c < 2*u → u ≤ c → η*c < (c-u)+(2-η)*j

/-- When certificates are a minority, additional hits must also pay for their deficit. -/
def H2 : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N < n →
    let S := OMA.S_mo_286052.R2 (n+1)
    let C := S.filter fun t => ∃ (B : Fin (n+1) → Fin n → Bool) (x y : Fin (n+1) → Bool),
      t = OMA.S_mo_286052.perm01 (fun i => Fin.cons (x i) (B i)) +
          OMA.S_mo_286052.perm01 (fun i => Fin.cons (y i) (B i))
    let c : ℝ := C.card
    let u : ℝ := (S \ C).card
    let j : ℝ := ((S \ C) ∩ OMA.S_mo_286052.R (n+2)).card
    c < u → (u-c)+η*c < (2-η)*j

section

private theorem monotone_margin {a b : ℝ} (n : ℕ) (hab : a ≤ b) :
    (2-b)*(c n+j n) ≤ (2-a)*(c n+j n) := by
  apply mul_le_mul_of_nonneg_right (by linarith)
  exact add_nonneg (c_pos n).le (Nat.cast_nonneg _)

end

/-- Both remaining tests are necessary. -/
theorem necessary (h : type_of% @OMA.S_mo_286052.main) : H1 ∧ H2 := by
  obtain ⟨η,hη,N,hN⟩ := h
  have hh (n : ℕ) (hn : N<n) : c n + u n < (2-η)*(c n+j n) := by
    obtain ⟨hs,ht⟩ := counts n
    simpa only [← hs,← ht] using hN (n+1) (by omega)
  constructor
  · refine ⟨η,hη,N,fun n hn _ _ => ?_⟩
    change η*c n < (c n-u n)+(2-η)*j n
    nlinarith only [hh n hn]
  · refine ⟨η,hη,N,fun n hn _ => ?_⟩
    change (u n-c n)+η*c n < (2-η)*j n
    nlinarith only [hh n hn]

theorem main : H1 → H2 → type_of% @OMA.S_mo_286052.main := by
  rintro ⟨a,ha,A,hA⟩ ⟨b,hb,B,hB⟩
  let e : ℝ := min (1/4) (min a b)
  have he : 0<e := lt_min (by norm_num) (lt_min ha hb)
  refine ⟨e,he,max A B+1,?_⟩
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  obtain ⟨hs,ht⟩ := counts n
  rw [ht,hs]
  by_cases easy : 2*u n ≤ c n
  · have ee : e ≤ 1/4 := min_le_left _ _
    have hj : 0 ≤ j n := Nat.cast_nonneg _
    apply lt_of_lt_of_le _ (monotone_margin n ee)
    linarith [c_pos n]
  · by_cases near : u n ≤ c n
    · have h := hA n (by omega) (lt_of_not_ge easy) near
      change a*c n < (c n-u n)+(2-a)*j n at h
      apply lt_of_lt_of_le _ (monotone_margin n ((min_le_right _ _).trans (min_le_left a b)))
      nlinarith only [h]
    · have h := hB n (by omega) (lt_of_not_ge near)
      change (u n-c n)+b*c n < (2-b)*j n at h
      apply lt_of_lt_of_le _ (monotone_margin n ((min_le_right _ _).trans (min_le_right a b)))
      nlinarith only [h]

end OMA.R_mo_286052_R1
