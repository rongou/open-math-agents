import OMAStatements.S_oeis_a263511
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! We use xor2k's side-17 counterexample from PR #49923.
A degree-85 annihilator suffices. The list of coefficients is in ascending
order, with an implicit leading coefficient 1. -/
namespace A263511
open OMA.S_oeis_a263511 Polynomial

abbrev Vertex := Fin 171
private def A : Matrix Vertex Vertex ℚ := adj 17
/-- Coordinates in the same row, the row above, and the row below.
The guards exclude the boundary before converting indices back to vertices. -/
private def neighbors (i : Vertex) : List Vertex :=
  let r := row i.val
  let c := col i.val
  let left := if c > 0 then [i.val - 1, i.val - r - 1] else []
  let right := if c < r then [i.val + 1, i.val - r] else []
  let below := if r < 17 then [i.val + r + 1, i.val + r + 2] else []
  (left ++ right ++ below).map (Fin.ofNat 171)

private def coeffs : List ℤ := [
  73277250781184, 4631891870547968, 55218047495188480, -347680572343590912, -7981220249337637888,
  -21367437428893966336, 248770222483299987712, 1725949456402903569920, 732019683899868045632, -28634565457883126064512,
  -102406787231020270432784, 11115060567891258665248, 888548559228200332101040, 1897339669494427638717488, -1323162408943602256874748,
  -11598684382857366563103816, -13391378281794372418310708, 21995287832385214722214020, 72401247718196020698838367, 29951209288193619215942938,
  -143858254953672584564782430, -221516271132651079868480139, 60692847184644940885745975, 449913102798233592131733756, 297527379321711333221069029,
  -408886332578262690961110557, -707914593544478651034210066, -19983894391329415287749385, 765772807460433848032038239, 510803215632927045791911856,
  -401411192351857751725735254, -664436909602434510066148971, -41329631584926346885944825, 461976912633723748412850204, 249489265736334698491192676,
  -174675287735835817694857847, -219215850232862353687472737, 4785179884256617743475850, 111325963850145193373326728, 38277148675260456929050657,
  -35043925824869419052005567, -26887376935566730116262990, 4914235176874897961512315, 10900676411895985508155045, 1395451909400126846503585,
  -2987438931147622240898977, -1139519494144307519270974, 537814800205694418252395, 405575703424964395196666, -42374824592512607548206,
  -97831986347361140506915, -9334464565631594424872, 17305076581574884350065, 4522594671934137528693, -2239867110871147971388,
  -1040392582746346324633, 192366494761590780953, 168712252023193714150, -5168086925219400267, -21026319344010903183,
  -1543936560684527337, 2076308902510770305, 331114000933716360, -164055269749192495, -40079252948063560,
  10345823504813144, 3553292239826478, -513353644760780, -246920315246637, 19425083259512,
  13796798684603, -525142755005, -625368713130, 8650002265, 22957981485,
  -46741804, -674350858, 399255, 15420822, -121762,
  -260075, 5756, 2895, -119, -16
]

private noncomputable def poly : List ℤ → ℚ[X]
  | [] => 1
  | c :: cs => X * poly cs + C (c : ℚ)

private lemma poly_monic (cs : List ℤ) : (poly cs).Monic ∧ (poly cs).natDegree = cs.length := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    have nz : poly cs ≠ 0 := ih.1.ne_zero
    have deg := natDegree_X_mul nz
    have pos : 0 < (X * poly cs).natDegree := by omega
    have less : (C (c : ℚ)).degree < (X * poly cs).degree := by
      exact degree_C_le.trans_lt ((natDegree_pos_iff_degree_pos).mp pos)
    rw [poly]
    constructor
    · exact (monic_X.mul ih.1).add_of_left less
    · rw [natDegree_add_eq_left_of_degree_lt less, deg, ih.2, List.length_cons]

/-- A word holds one integer per vertex. The offset represents negative values. -/
private def digit (w i : ℕ) : ℤ := ((w >>> (96 * i)) % 2^96 : ℕ) - (2^95 : ℤ)

private def pack : List ℤ → Option ℕ
  | [] => some 0
  | x :: xs => match pack xs with
    | none => none
    | some rest =>
      let v := x + 2^95
      if 0 ≤ v ∧ v < 2^96 then some ((rest <<< 96) + v.toNat) else none

private def rowValues (v : ℕ) (c : ℤ) (t : Vertex) : List ℤ :=
  List.ofFn fun i : Vertex =>
    ((neighbors i).map (fun j => digit v j.val)).sum + if i = t then c else 0

/-- Integer Horner evaluation on the unit vector at vertex t. Packing checks
that every coordinate fits in its 96-bit slot at every step. -/
private def column (t : Vertex) : List ℤ → Option ℕ
  | [] => pack (List.ofFn fun i : Vertex => if i = t then 1 else 0)
  | c :: cs => match column t cs with
    | none => none
    | some v => pack (rowValues v c t)

private def zeroWord := pack (List.replicate 171 0)
private theorem digit_pack {xs : List ℤ} {w : ℕ} (hw : pack xs = some w)
    (i : ℕ) (hi : i < xs.length) : digit w i = xs[i] := by
  induction xs generalizing w i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ht : pack xs with
    | none => rw [pack,ht] at hw; contradiction
    | some tail =>
      by_cases h : 0 ≤ x + 2^95 ∧ x + 2^95 < 2^96
      · rw [pack,ht] at hw
        change (if 0 ≤ x + 2^95 ∧ x + 2^95 < 2^96 then
          some ((tail <<< 96) + (x + 2^95).toNat) else none) = some w at hw
        rw [if_pos h, Option.some.injEq] at hw
        subst w
        have low : (x + 2^95).toNat < 2^96 := by omega
        cases i with
        | zero =>
          simp [digit, Nat.shiftLeft_eq, Nat.add_mod]
          omega
        | succ i =>
          rw [List.getElem_cons_succ, ← ih ht i (by simpa using hi)]
          unfold digit
          congr 2
          simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
          rw [show 96 * (i + 1) = 96*i + 96 by omega, pow_add]
          rw [Nat.mul_comm (2^(96*i)) (2^96), ← Nat.div_div_eq_div_mul,
              Nat.add_comm, Nat.mul_comm tail (2^96),
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt low, zero_add]
      · rw [pack, ht] at hw
        change (if 0 ≤ x + 2^95 ∧ x + 2^95 < 2^96 then
          some ((tail <<< 96) + (x + 2^95).toNat) else none) = some w at hw
        rw [if_neg h] at hw
        contradiction

set_option maxRecDepth 4096 in
private theorem neighbor_facts : ∀ i : Vertex, (neighbors i).Nodup ∧
    ∀ j : Vertex, adjacent i.val j.val = decide (j ∈ neighbors i) := by decide +kernel

private theorem mul_row (M : Matrix Vertex Vertex ℚ) (i t : Vertex) :
    (A * M) i t = ((neighbors i).map (fun j => M j t)).sum := by
  change (∑ j : Vertex, (if adjacent i.val j.val then (1 : ℚ) else 0) * M j t) = _
  rw [← List.sum_toFinset _ (neighbor_facts i).1]
  rw [← Finset.sum_subset (Finset.subset_univ (neighbors i).toFinset)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [List.mem_toFinset] at hj
    simp [(neighbor_facts i).2, hj]
  · intro j _ hj
    rw [List.mem_toFinset] at hj
    simp [(neighbor_facts i).2, hj]

private theorem column_spec (t : Vertex) (cs : List ℤ) {w : ℕ} (hw : column t cs = some w)
    (i : Vertex) : (digit w i.val : ℚ) = (aeval A (poly cs)) i t := by
  induction cs generalizing w i with
  | nil =>
    rw [column] at hw
    have h := digit_pack hw i.val (by rw [List.length_ofFn]; exact i.isLt)
    simp only [List.getElem_ofFn, Fin.eta] at h
    rw [poly, map_one, Matrix.one_apply, h]
    split <;> norm_num
  | cons c cs ih =>
    cases hv : column t cs with
    | none => rw [column, hv] at hw; contradiction
    | some v =>
      rw [column, hv] at hw
      have h := digit_pack (xs := rowValues v c t) hw i.val
        (by rw [rowValues, List.length_ofFn]; exact i.isLt)
      simp only [rowValues, List.getElem_ofFn, Fin.eta] at h
      rw [poly, map_add, map_mul, aeval_X, aeval_C, Matrix.add_apply, mul_row, h]
      push_cast
      simp only [List.map_map, Function.comp_def, ih hv, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
      by_cases eq : i = t <;> simp [eq]

private theorem symmetric : ∀ i j : Vertex, adjacent i.val j.val = adjacent j.val i.val := by
  intro i j
  apply Bool.eq_iff_iff.mpr
  simp only [adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  omega
private theorem force_order : ∀ t : Fin 153, ∃ u : Vertex, t.val < u.val ∧
    (⟨t.val, by omega⟩ : Vertex) ∈ neighbors u ∧
    ∀ j ∈ neighbors u, j.val = t.val ∨ t.val < j.val := by
  let pivot (t : Fin 153) : Vertex := Fin.ofNat 171 (t.val + row t.val + 2)
  have links : ∀ t : Fin 153, t.val < (pivot t).val ∧
      (⟨t.val, by omega⟩ : Vertex) ∈ neighbors (pivot t) ∧
      ∀ j ∈ neighbors (pivot t), j.val = t.val ∨ t.val < j.val := by decide +kernel
  exact fun t => ⟨pivot t, links t⟩
private theorem onCount_nine : onCount 9 = 87 := by decide +kernel
private theorem symmetry : A.transpose = A := by
  ext i j
  change (if adjacent j.val i.val then (1 : ℚ) else 0) = if adjacent i.val j.val then 1 else 0
  rw [symmetric]

private theorem right_row (M : Matrix Vertex Vertex ℚ) (i t : Vertex) :
    (M * A) i t = ((neighbors t).map (fun j => M i j)).sum := by
  have h := mul_row M.transpose t i
  rw [← symmetry, ← Matrix.transpose_mul] at h
  exact h

/-- For a vertex just inside the boundary, the adjacent row below contains
a vertex whose other neighbors all have larger indices. Descending induction
therefore propagates zero columns all the way to the top of the triangle. -/
private theorem boundary_generates (M : Matrix Vertex Vertex ℚ) (hc : A * M = M * A)
    (hb : ∀ t : Vertex, 153 ≤ t.val → ∀ i, M i t = 0) : M = 0 := by
  have all_cols (m : ℕ) : ∀ t : Vertex, 171 - t.val = m → ∀ i, M i t = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro t ht
      by_cases atEdge : 153 ≤ t.val
      · exact hb t atEdge
      · obtain ⟨u, hu, hmem, hrest⟩ := force_order ⟨t.val, by omega⟩
        have after (v : Vertex) (hv : t.val < v.val) : ∀ i, M i v = 0 :=
          ih (171 - v.val) (by omega) v rfl
        intro i
        have hz : (A * M) i u = 0 := by
          rw [Matrix.mul_apply]
          simp [after u hu]
        rw [hc, right_row, ← List.sum_toFinset _ (neighbor_facts u).1] at hz
        rw [Finset.sum_eq_single t] at hz
        · exact hz
        · intro v hv hne
          have alt := hrest v (List.mem_toFinset.mp hv)
          exact after v (by rcases alt with h|h; exact False.elim (hne (Fin.ext h)); exact h) i
        · intro contra
          exact False.elim (contra (List.mem_toFinset.mpr hmem))
  ext i t
  exact all_cols _ t rfl i

private def mirror (i : Vertex) : Vertex :=
  let r := row i.val
  Fin.ofNat 171 (r * (r+1) / 2 + (r - col i.val))

private theorem mirror_inv : ∀ i : Vertex, mirror (mirror i) = i := by decide +kernel

private theorem mirror_adj : ∀ i j : Vertex, adjacent (mirror i).val j.val =
    adjacent i.val (mirror j).val := by decide +kernel

private theorem mirror_edge : ∀ t : Vertex, 162 ≤ t.val →
    153 ≤ (mirror t).val ∧ (mirror t).val < 162 := by decide +kernel

private def S : Matrix Vertex Vertex ℚ := fun i j => if mirror i = j then 1 else 0

private theorem mirror_left (M : Matrix Vertex Vertex ℚ) (i j : Vertex) :
    (S * M) i j = M (mirror i) j := by
  simp [S, Matrix.mul_apply, ite_mul]

private theorem mirror_right (M : Matrix Vertex Vertex ℚ) (i j : Vertex) :
    (M * S) i j = M i (mirror j) := by
  have inv (k : Vertex) : mirror k = j ↔ k = mirror j :=
    ⟨fun e => by simpa only [mirror_inv] using congrArg mirror e,
     fun e => by rw [e, mirror_inv]⟩
  simp [S, Matrix.mul_apply, mul_ite, inv]

private theorem mirror_commute (cs : List ℤ) : Commute (aeval A (poly cs)) S := by
  have hA : Commute A S := by
    ext i j
    rw [mirror_left, mirror_right]
    change (if adjacent i.val (mirror j).val then (1 : ℚ) else 0) =
      (if adjacent (mirror i).val j.val then 1 else 0)
    rw [mirror_adj]
  induction cs with
  | nil => simp [poly, Commute.one_left]
  | cons c cs ih =>
    rw [poly, map_add, map_mul, aeval_X, aeval_C]
    exact (hA.mul_left ih).add_left (Algebra.commutes _ S)

private theorem mirror_columns (cs : List ℤ) (i t : Vertex) :
    aeval A (poly cs) i t = aeval A (poly cs) (mirror i) (mirror t) := by
  have h := congrFun (congrFun (mirror_commute cs).eq i) (mirror t)
  simpa only [mirror_left, mirror_right, mirror_inv] using h


private def zeroPacked : ℕ := zeroWord.getD 0
private theorem zero_ok : pack (List.replicate 171 0) = some zeroPacked := by decide +kernel
set_option maxRecDepth 8192 in
private def edge153 : PLift (column 153 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge154 : PLift (column 154 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge155 : PLift (column 155 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge156 : PLift (column 156 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge157 : PLift (column 157 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge158 : PLift (column 158 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge159 : PLift (column 159 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge160 : PLift (column 160 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
set_option maxRecDepth 8192 in
private def edge161 : PLift (column 161 coeffs = some zeroPacked) := ⟨by decide +kernel⟩
private theorem certificate (t : Vertex) (ht : 153 ≤ t.val) (hr : t.val < 162) :
    column t coeffs = some zeroPacked := by
  have choices : t.val = 153 ∨ t.val = 154 ∨ t.val = 155 ∨ t.val = 156 ∨ t.val = 157 ∨ t.val = 158 ∨ t.val = 159 ∨ t.val = 160 ∨ t.val = 161 := by omega
  rcases choices with val | val | val | val | val | val | val | val | val
  · rw [show t = 153 from Fin.ext val]; exact edge153.down
  · rw [show t = 154 from Fin.ext val]; exact edge154.down
  · rw [show t = 155 from Fin.ext val]; exact edge155.down
  · rw [show t = 156 from Fin.ext val]; exact edge156.down
  · rw [show t = 157 from Fin.ext val]; exact edge157.down
  · rw [show t = 158 from Fin.ext val]; exact edge158.down
  · rw [show t = 159 from Fin.ext val]; exact edge159.down
  · rw [show t = 160 from Fin.ext val]; exact edge160.down
  · rw [show t = 161 from Fin.ext val]; exact edge161.down

private theorem bound : spectralCount 17 ≤ 85 := by
  let M := aeval A (poly coeffs)
  have comm : A * M = M * A := by
    change A * aeval A (poly coeffs) = aeval A (poly coeffs) * A
    simpa only [map_mul, aeval_X] using congrArg (aeval A) (X_mul (p := poly coeffs))
  have ann : M = 0 := by
    apply boundary_generates M comm
    intro t ht i
    have half (u : Vertex) (lo : 153 ≤ u.val) (hi : u.val < 162) (j : Vertex) : M j u = 0 := by
      have h := column_spec u coeffs (certificate u lo hi) j
      have z := digit_pack zero_ok j.val (by simpa only [List.length_replicate] using j.isLt)
      rw [List.getElem_replicate] at z
      rw [z, Int.cast_zero] at h
      exact h.symm
    by_cases lo : t.val < 162
    · exact half t ht lo i
    · exact (mirror_columns coeffs i t).trans (half (mirror t)
        (mirror_edge t (by omega)).1 (mirror_edge t (by omega)).2 (mirror i))
  have hdvd := minpoly.dvd ℚ A (show aeval A (poly coeffs) = 0 from ann)
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd (poly_monic coeffs).1.ne_zero
  rw [(poly_monic coeffs).2] at hdeg
  exact hdeg

end A263511

open OMA.S_oeis_a263511 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263511.main) := by
  intro h
  have bad : spectralCount 17 = onCount 9 := h 9 (by decide)
  rw [A263511.onCount_nine] at bad
  have := A263511.bound
  omega
