import OMAReductions.R_mo_347272_R1

/-!
# Coding binary rectangles by characteristic polynomials

The construction has a root, a chain of `r` row vertices, and `s` layers of
two column vertices each. All simple cycles pass through the root. The free
edges select a rectangle of `r*s` bits. Evaluating the characteristic
polynomial at a dyadic rational recovers every bit. The statement formalizing
Richard Stanley's question is by Sudharsan Rajendiran.
-/

namespace BinarySpectra

open Finset Matrix

private abbrev Bits (r s : ℕ) := Fin r → Finset (Fin s)
private def base (s : ℕ) := 2^(s+1)
private def digit (s j : ℕ) := 2^j * base s^(j+1)
private def weight (s k i j : ℕ) := 2^j * base s^(k-i+j+1)
private def code {r s : ℕ} (E : Bits r s) (k : ℕ) :=
  ∑ i : Fin r, ∑ j ∈ E i, if i.val < k then weight s k i j else 0

private theorem code_zero {r s : ℕ} (E : Bits r s) : code E 0 = 0 := by simp [code]

private theorem code_step {r s : ℕ} (E : Bits r s) (u : Fin r) :
    code E (u.val+1) = base s * (code E u.val + ∑ j ∈ E u, digit s j) := by
  have corner (i : Fin r) (j : Fin s) :
      (if i.val < u.val+1 then weight s (u.val+1) i j else 0) =
      base s*(if i.val < u.val then weight s u.val i j else 0) +
      (if i=u then base s*digit s j else 0) := by
    rcases lt_trichotomy i.val u.val with lt | eq | gt
    · have ne : i ≠ u := fun h => lt.ne (congrArg Fin.val h)
      simp only [if_pos lt,if_pos (show i.val<u.val+1 by omega),if_neg ne,add_zero,weight]
      rw [show u.val+1-i.val+j.val+1 = (u.val-i.val+j.val+1)+1 by omega,pow_succ]
      ring
    · have same := Fin.ext eq
      subst i
      simp [weight,digit,show 1+j.val+1=(j.val+1)+1 by omega,pow_succ]
      ring
    · have ne : i ≠ u := fun h => gt.ne' (congrArg Fin.val h)
      simp [show ¬i.val < u.val+1 by omega,show ¬i.val<u.val by omega,ne]
  simp only [code,corner,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  simp

private def exponent {r s : ℕ} (p : (_i : Fin r) × Fin s) :=
  (s+1)*(r-p.1.val+p.2.val+1)+p.2.val

private theorem exponent_inj {r s : ℕ} : Function.Injective (@exponent r s) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ eq
  have mods := congrArg (· % (s+1)) eq
  have jj : j.val = v.val := by
    simpa [exponent, Nat.mul_add_mod, Nat.mod_eq_of_lt (show j.val < s+1 by omega),
      Nat.mod_eq_of_lt (show v.val < s+1 by omega)] using mods
  have eqj := Fin.ext jj
  subst v
  have e : (s+1)*(r-i.val+j.val+1) = (s+1)*(r-u.val+j.val+1) := by
    exact Nat.add_right_cancel eq
  have e' := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) e
  have ii : i.val = u.val := by omega
  cases Fin.ext ii
  rfl

private def positions {r s : ℕ} (E : Bits r s) := (univ.sigma E).image exponent

private theorem code_positions {r s : ℕ} (E : Bits r s) :
    code E r = ∑ n ∈ positions E, 2^n := by
  unfold positions
  rw [sum_image (fun _ _ _ _ h => exponent_inj h),sum_sigma]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [weight,base,exponent,i.isLt,pow_add,pow_mul,Nat.mul_comm]

private theorem code_injective {r s : ℕ} : Function.Injective (fun E : Bits r s => code E r) := by
  intro E F eq
  change code E r = code F r at eq
  rw [code_positions,code_positions] at eq
  have same := congrArg (fun n : ℕ => n.bitIndices.toFinset) eq
  simp only [Finset.toFinset_bitIndices_sum_two_pow] at same
  funext i
  ext j
  have membership (A : Bits r s) : exponent ⟨i,j⟩ ∈ positions A ↔ j ∈ A i := by
    rw [positions,mem_image]
    constructor
    · rintro ⟨p,hp,e⟩
      cases exponent_inj e
      exact (mem_sigma.mp hp).2
    · exact fun h => ⟨⟨i,j⟩,mem_sigma.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [← membership E,← membership F,same]


private abbrev Vertex (r s : ℕ) := Unit ⊕ Fin r ⊕ (Fin s × Fin 2)
private abbrev root {r s : ℕ} : Vertex r s := Sum.inl ()
private abbrev row {r s : ℕ} (i : Fin r) : Vertex r s := Sum.inr (Sum.inl i)
private abbrev col {r s : ℕ} (j : Fin s) (b : Fin 2) : Vertex r s := Sum.inr (Sum.inr (j,b))

private def index {r s : ℕ} : Vertex r s → ℕ
  | .inl _ => 2*s+r
  | .inr (.inl i) => 2*s+i.val
  | .inr (.inr (j,b)) => 2*j.val+b.val

private theorem index_injective {r s : ℕ} : Function.Injective (@index r s) := by
  rintro (⟨⟩ | (i | ⟨j,b⟩)) (⟨⟩ | (i' | ⟨j',b'⟩)) h <;> simp only [index] at h <;> try simp only [Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq]
  all_goals first | rfl | (exfalso; omega) | (apply Fin.ext; omega) | (constructor <;> apply Fin.ext <;> omega)

private def targets {r s : ℕ} (E : Bits r s) : Vertex r s → Finset (Vertex r s)
  | .inl _ => if h : 0 < r then {row ⟨r-1,by omega⟩} else ∅
  | .inr (.inl i) =>
    let choices := (E i).image (fun j => col j 0)
    if h : 0 < i.val then insert (row ⟨i.val-1,by omega⟩) choices else choices
  | .inr (.inr (j,_)) => if h : 0 < j.val then
      {col ⟨j.val-1,by omega⟩ 0, col ⟨j.val-1,by omega⟩ 1} else {root}

private def adjacency {r s : ℕ} (E : Bits r s) : Matrix (Vertex r s) (Vertex r s) ℂ :=
  Matrix.of (fun i j => if j ∈ targets E i then 1 else 0)

private theorem descent {r s : ℕ} (E : Bits r s) (u v : Vertex r s) (hv : v ∈ targets E u) :
    v = root ∨ index v < index u := by
  rcases u with ⟨⟩ | (i | ⟨j,b⟩)
  · simp only [targets] at hv
    split_ifs at hv with h
    · obtain rfl := mem_singleton.mp hv
      right; change 2*s+(r-1) < 2*s+r; omega
    · simp at hv
  · simp only [targets] at hv
    split_ifs at hv with h
    · rcases mem_insert.mp hv with h' | h'
      · subst v; right; change 2*s+(i.val-1) < 2*s+i.val; omega
      · obtain ⟨q,_,rfl⟩ := mem_image.mp h'; right; change 2*q.val+0 < 2*s+i.val; omega
    · obtain ⟨q,_,rfl⟩ := mem_image.mp hv; right; change 2*q.val+0 < 2*s+i.val; omega
  · simp only [targets] at hv
    split_ifs at hv with h
    · simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl <;> right <;> dsimp [index] <;> omega
    · exact Or.inl (mem_singleton.mp hv)

private def coeffs {r s : ℕ} (E : Bits r s) : Vertex r s → ℂ
  | .inl _ => 1
  | .inr (.inl i) => code E (i.val+1)
  | .inr (.inr (j,_)) => digit s j.val

private theorem row_transform {r s : ℕ} (E : Bits r s) (i : Vertex r s) :
    (adjacency E *ᵥ coeffs E) i = ∑ j ∈ targets E i, coeffs E j := by
  classical
  simp [adjacency,Matrix.mulVec,dotProduct,ite_mul]

private theorem sum_choices {r s : ℕ} (E : Bits r s) (i : Fin r) :
    (∑ j ∈ (E i).image (fun j => (col j 0 : Vertex r s)), coeffs E j) = ∑ j ∈ E i, ((digit s j.val : ℕ) : ℂ) := by
  rw [sum_image (by intro x hx y hy e; simpa using e)]
  rfl

private theorem q_nonzero (s : ℕ) : (base s : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero (s+1) (by decide : (2:ℕ) ≠ 0))

private theorem root_transform {r s : ℕ} (E : Bits r s) (hr : 0 < r) :
    (adjacency E *ᵥ coeffs E) root = code E r := by
  rw [row_transform]; simp [targets,hr,coeffs,show r-1+1=r by omega]

private theorem other_transform {r s : ℕ} (E : Bits r s) (u : Vertex r s) (ne : u ≠ root) :
    (adjacency E *ᵥ coeffs E) u = (base s : ℂ)⁻¹ * coeffs E u := by
  rw [row_transform]
  rcases u with ⟨⟩ | (i | ⟨j,b⟩)
  · exact (ne rfl).elim
  · change _ = _ * (code E (i.val+1) : ℂ)
    rw [code_step]; push_cast
    rw [← mul_assoc,inv_mul_cancel₀ (q_nonzero s),one_mul]
    by_cases h : 0 < i.val
    · rw [targets,dif_pos h,sum_insert]
      · rw [sum_choices]; simp [coeffs,show i.val-1+1=i.val by omega]
      · simp
    · rw [targets,dif_neg h,sum_choices,show i.val=0 by omega,code_zero]; simp
  · by_cases h : 0 < j.val
    · rw [targets,dif_pos h,sum_insert]
      · simp only [Finset.sum_singleton,coeffs]
        obtain ⟨a,ht⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        simp [ht,digit,pow_succ]
        field_simp [q_nonzero s]
        ring
      · simp
    · simp [targets,coeffs,show j.val = 0 by omega,digit,inv_mul_cancel₀ (q_nonzero s)]

private theorem no_loop {r s : ℕ} (E : Bits r s) (i : Vertex r s) : i ∉ targets E i := by
  intro h
  have same := (descent E i i h).resolve_right (lt_irrefl _)
  subst i
  simp only [targets] at h
  split_ifs at h <;> simp at h

private noncomputable def shifted {r s : ℕ} (E : Bits r s) : Matrix (Vertex r s) (Vertex r s) ℂ :=
  (base s : ℂ)⁻¹ • 1 - adjacency E

/-- At the root only, multiplication by the shifted matrix reads the selected bits. -/
private theorem det_fingerprint {r s : ℕ} (E : Bits r s) (hr : 0 < r) :
    (shifted E).det = ((base s : ℂ)⁻¹ - code E r) *
      (base s : ℂ)⁻¹ ^ ((univ : Finset (Vertex r s)).erase root).card := by
  classical
  let ordV : LinearOrder (Vertex r s) := LinearOrder.lift' index index_injective
  let _ : LT (Vertex r s) := ⟨fun i j => index i < index j⟩
  let T : ℂ := (base s : ℂ)⁻¹
  let D := shifted E
  let w := coeffs E
  let B := D.updateCol root (D *ᵥ w)
  have keep : B.det = D.det := by
    have H := Matrix.det_updateCol_sum D root w
    have vec : (fun k => ∑ i, w i • D k i) = D *ᵥ w := by
      funext a
      simp only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
    rw [vec] at H
    exact H.trans (one_mul _)
  have result (i : Vertex r s) : (D *ᵥ w) i = T*w i - (adjacency E *ᵥ w) i := by
    simp [D,shifted,T,Matrix.sub_mulVec,Matrix.smul_mulVec]
  have corner : B root root = T-code E r := by
    rw [show B root root = (D *ᵥ w) root from Matrix.updateCol_self,result]
    simp [w,coeffs,root_transform E hr]
  have diag (i : Vertex r s) (h : i ≠ root) : B i i = T := by
    rw [show B i i = D i i from Matrix.updateCol_ne h]
    simp [D,shifted,T,adjacency,no_loop E i]
  have tri : B.IsLowerTriangular := by
    intro i j ord
    change index i < index j at ord
    have ne : i ≠ j := fun e => lt_irrefl (index j) (by simpa only [e] using ord)
    by_cases isRoot : j = root
    · subst j
      rw [show B i root = (D *ᵥ w) i from Matrix.updateCol_self,result]
      simp only [w,other_transform E i ne,T,sub_self]
    · have off : j ∉ targets E i := fun mem => (descent E i j mem).elim isRoot (not_lt_of_ge ord.le)
      rw [show B i j = D i j from Matrix.updateCol_ne isRoot]
      simp [D,shifted,adjacency,Matrix.one_apply_ne ne,off]
  change D.det = _
  rw [← keep,Matrix.det_of_isLowerTriangular _ tri,
      ← Finset.mul_prod_erase (univ : Finset (Vertex r s)) (fun i => B i i) (mem_univ root),corner]
  congr 1
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => diag i (Finset.ne_of_mem_erase hi)

private noncomputable def invariant {n : ℕ} (t : ℂ) : Quot (OMA.S_mo_347272.Similar n) → ℂ :=
  Quot.lift (fun A => (t • (1 : Matrix (Fin n) (Fin n) ℂ) - A.1).det) (by
    rintro A B ⟨P,hP⟩
    rw [hP,← Matrix.det_units_conj P (t • 1 - B.val)]
    congr 1
    simp [mul_sub,sub_mul,mul_assoc])

private noncomputable def toBits {n : ℕ} (A : OMA.S_mo_347272.ZeroOneMat n) : Fin n → Fin n → Bool :=
  fun i j => decide (A.1 i j = 1)

private theorem toBits_inj {n : ℕ} : Function.Injective (@toBits n) := by
  intro A B eq
  apply Subtype.ext
  ext i j
  have e := congrFun (congrFun eq i) j
  rcases A.prop i j with ha|ha <;> rcases B.prop i j with hb|hb <;> simp_all [toBits]

private theorem finite_matrices (n : ℕ) : Finite (OMA.S_mo_347272.ZeroOneMat n) :=
  Finite.of_injective _ toBits_inj

private theorem dim_card (r s : ℕ) : Fintype.card (Vertex r s) = 1+r+2*s := by
  simp [Vertex,Nat.mul_comm,Nat.add_assoc]

/-- A binary rectangle of free entries yields pairwise nonsimilar matrices. -/
theorem quadratic_lower (r s : ℕ) (hr : 0 < r) :
    2^(r*s) ≤ OMA.S_mo_347272.f (1+r+2*s) := by
  classical
  let n := 1+r+2*s
  let iso : Vertex r s ≃ Fin n := Fintype.equivFinOfCardEq (dim_card r s)
  let A (E : Bits r s) : OMA.S_mo_347272.ZeroOneMat n := ⟨Matrix.reindex iso iso (adjacency E),by
    intro i j
    change (if iso.symm j ∈ targets E (iso.symm i) then (1:ℂ) else 0) = 0 ∨ _
    by_cases h : iso.symm j ∈ targets E (iso.symm i)
    · right; change (if _ then _ else _) = (1:ℂ); simp [h]
    · left; simp [h]⟩
  let classOf (E : Bits r s) := Quot.mk (OMA.S_mo_347272.Similar n) (A E)
  let T := (base s : ℂ)⁻¹
  have detEq (E : Bits r s) : invariant T (classOf E) = (shifted E).det := by
    change (T • 1 - (A E).val).det = _
    rw [← Matrix.det_reindex_self iso (shifted E)]
    congr 1
    ext i j
    simp [T,A,shifted,Matrix.reindex_apply,Matrix.one_apply]
  have injective : Function.Injective classOf := by
    intro E F eq
    have e := congrArg (invariant T) eq
    rw [detEq,detEq, det_fingerprint E hr,det_fingerprint F hr] at e
    have factor := pow_ne_zero ((univ : Finset (Vertex r s)).erase root).card (inv_ne_zero (q_nonzero s))
    have et := mul_right_cancel₀ factor e
    exact code_injective (by exact_mod_cast sub_right_inj.mp et)
  let _ : Finite (OMA.S_mo_347272.ZeroOneMat n) := finite_matrices n
  calc
    2^(r*s) = Nat.card (Bits r s) := by simp [Nat.card_eq_fintype_card,Bits,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.card_le_card_of_injective classOf injective

/-- There are only `2^(n^2)` labelled binary matrices to begin with. -/
theorem quadratic_upper (n : ℕ) : OMA.S_mo_347272.f n ≤ 2^(n^2) := by
  let _ : Finite (OMA.S_mo_347272.ZeroOneMat n) := finite_matrices n
  calc
    OMA.S_mo_347272.f n ≤ Nat.card (OMA.S_mo_347272.ZeroOneMat n) :=
      Nat.card_le_card_of_surjective (Quot.mk _) Quot.mk_surjective
    _ ≤ Nat.card (Fin n → Fin n → Bool) := Nat.card_le_card_of_injective toBits toBits_inj
    _ = _ := by simp [Nat.card_eq_fintype_card, ← pow_mul, pow_two]

/-- Thus the logarithm of the number of similarity classes grows quadratically.
The coefficient in the lower exponent comes from balancing the two chains. -/
theorem quadratic_bounds (n : ℕ) (hn : 4 ≤ n) :
    2^((n-1)^2/8) ≤ OMA.S_mo_347272.f n ∧ OMA.S_mo_347272.f n ≤ 2^(n^2) := by
  refine ⟨?_, quadratic_upper n⟩
  let q := (n-4)/4
  let d := (n-4)%4
  have hd : d < 4 := by dsimp [d]; omega
  have split : n = 1+(2*q+1+d)+2*(q+1) := by dsimp [q,d]; omega
  have rounding (q d : ℕ) (hd : d < 4) : (4*q+3+d)^2/8 = (2*q+1+d)*(q+1) := by
    interval_cases d <;> ring_nf <;> omega
  have e : (n-1)^2/8=(2*q+1+d)*(q+1) := by
    rw [show n-1=4*q+3+d by omega,rounding q d hd]
  rw [e]
  simpa only [← split] using quadratic_lower (2*q+1+d) (q+1) (by omega)

end BinarySpectra

open OMA.S_mo_347272 in
theorem OMA.solution : OMA.R_mo_347272_R1.H2 := by
  intro n
  by_cases large : 4 ≤ n
  · exact BinarySpectra.quadratic_bounds n large
  · let _ : Finite (ZeroOneMat n) := BinarySpectra.finite_matrices n
    let _ : Nonempty (Quot (Similar n)) := ⟨Quot.mk _ ⟨0,fun _ _ => Or.inl rfl⟩⟩
    have power : (n-1)^2/8 = 0 := by interval_cases n <;> decide
    exact ⟨by rw [power,pow_zero]; exact Nat.card_pos,BinarySpectra.quadratic_upper n⟩
