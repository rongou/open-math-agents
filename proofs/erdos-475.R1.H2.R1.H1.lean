import OMAReductions.R_erdos_475_R1_H2_R1
import Mathlib

/-!
# Graham orderings for thirteen residues

We prove the stronger statement for any set of thirteen nonzero residues
in a prime field. A failure would make the prime divide both coefficients
below. Their gcd is 24, which gives a contradiction.

We use the polynomial method of Costa and Pellegrini, Section 4,
https://arxiv.org/abs/2003.05939, in two positions. The polynomial for the
first position also underlies the proof through size twelve. The
calculation here uses a balanced recurrence for the determinant expansion.
The kernel verifies all the entries, and bounds on the signed recurrence
allow recovery of the exact integers from residues modulo 2^1024.

Statement by @Ciphore. The size split is by @kaitsbox37-pixel.
The size-13 reduction and this proof are by @lastguru-net.
-/

namespace Graham
open OMA.S_erdos_475
variable {p : ℕ}

def Good (A : Finset (ZMod p)) : Prop :=
  ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

def Path (l : List (ZMod p)) : Prop :=
  ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
    (l.take i).sum = (l.take j).sum → i = j

theorem prepend {l : List (ZMod p)} (hl : Path l) (x : ZMod p) :
    IsValidOrdering (x :: l) := OMA.R_erdos_475_R1_H2_R1.Graham.prepend hl x

end Graham

namespace Graham.Calc
open MvPolynomial Finset

abbrev Pol (m : ℕ) := MvPolynomial (Fin (m+1)) ℤ

def slot (m i : ℕ) : Fin (m+1) := ⟨min i m,by omega⟩
noncomputable def w (m i : ℕ) : Pol m := X (slot m i)
noncomputable def pref (m k : ℕ) : Pol m := ∑ i ∈ range k, w m i
noncomputable def z (m i : ℕ) := pref m (i+1)
noncomputable def box (m k : ℕ) : Fin (m+1) →₀ ℕ := ∑ i ∈ range k, Finsupp.single (slot m i) (m+1)
def vdm {R : Type*} [CommRing R] (k : ℕ) (f : ℕ → R) :=
  ∏ j ∈ range k, ∏ i ∈ range j, (f j - f i)
noncomputable def core (m : ℕ) := vdm m (w m) * vdm m (z m) * ∏ i ∈ range m, z m i ^ 2
noncomputable def intervals (m : ℕ) := ∏ j ∈ range m, ∏ i ∈ range j, (z m j - pref m i)
noncomputable def testPoly (m : ℕ) := vdm m (w m) * intervals m *
  ∏ i ∈ range m, (w m i - w m m) * (z m i + w m m)

def D (m : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℤ
  | 0, _, _, u => if u = 0 then 1 else 0
  | k+1, s, t, u =>
    ∑ i ∈ range s.length, ∑ j ∈ range t.length,
      if s[i]! ≤ m+1 ∧ m+1 ≤ s[i]! + (t[j]!+2+u) then
        (-1 : ℤ)^(s.length-1-i) * (-1 : ℤ)^(t.length-1-j) *
        (Nat.choose (t[j]!+2+u) (m+1-s[i]!) : ℤ) *
        D m k (s.eraseIdx i) (t.eraseIdx j) (s[i]! + (t[j]!+2+u) - (m+1))
      else 0
end Graham.Calc

namespace Graham.Calc
open Finset

/-- Order a set using one unused step, followed by a distinguished step and
a prescribed tail. The conditions on the tail give a simple path after the
distinguished step is added. The unused step then translates the path. -/
theorem good_of_steps {p m : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = m+2) (t : ZMod p) (w : ℕ → ZMod p)
    (ht : t ∈ A) (ht0 : t ≠ 0) (hw : ∀ i < m, w i ∈ A)
    (hd : ∀ i < m, w i ≠ t)
    (hdw : ∀ j < m, ∀ i < j, w j ≠ w i)
    (hz : ∀ i < m, (∑ j ∈ Finset.range (i+1), w j) ≠ 0)
    (htz : ∀ i < m, (∑ j ∈ Finset.range (i+1), w j) + t ≠ 0)
    (hdz : ∀ j < m, ∀ i < j, (∑ a ∈ Finset.range (j+1), w a) ≠
      ∑ a ∈ Finset.range (i+1), w a) : Good A := by
  let l := (List.range m).map w
  have hlen : l.length = m := by simp [l]
  have hnodup : l.Nodup := by
    refine List.nodup_range.map_on ?_
    intro i hi j hj e
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hdw j (List.mem_range.mp hj) i hij e.symm).elim
    · exact hij
    · exact (hdw i (List.mem_range.mp hi) j hij e).elim
  have ht' : t ∉ l := by
    intro h
    obtain ⟨i,hi,he⟩ := List.mem_map.mp h
    exact hd i (List.mem_range.mp hi) he
  have hsum (i : ℕ) (hi : i ≤ l.length) :
      (l.take i).sum = ∑ j ∈ Finset.range i, w j := by
    rw [hlen] at hi
    unfold l
    rw [← List.map_take,List.take_range,min_eq_left hi,
      ← List.sum_toFinset w List.nodup_range,List.toFinset_range]
  have hpath : Path l := by
    intro i j hi hj e
    rw [hsum i hi,hsum j hj] at e
    rcases i with _|i <;> rcases j with _|j
    · rfl
    · exact (hz j (by omega) (by simpa using e.symm)).elim
    · exact (hz i (by omega) (by simpa using e)).elim
    · rcases lt_trichotomy i j with hij|hij|hij
      · exact (hdz j (by omega) i hij e.symm).elim
      · exact congrArg Nat.succ hij
      · exact (hdz i (by omega) j hij e).elim
  have hne (i : ℕ) (hi : i ≤ l.length) : t + (l.take i).sum ≠ 0 := by
    rw [hsum i hi,add_comm]
    cases i with
    | zero => simpa using ht0
    | succ k => exact htz k (by omega)
  have hp : Path (t :: l) := by
    rintro (_|i) (_|j) hi hj e
    · rfl
    · exact (hne j (by simpa using hj) (by simpa using e.symm)).elim
    · exact (hne i (by simpa using hi) (by simpa using e)).elim
    · exact prepend hpath t _ _ (by omega) hi (by omega) hj e
  have hnd := List.nodup_cons.mpr ⟨ht',hnodup⟩
  have hsub : (t :: l).toFinset ⊆ A := by
    rw [List.toFinset_cons]
    refine insert_subset ht ?_
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact hw i (List.mem_range.mp hi)
  have hcard : (t :: l).toFinset.card = m+1 := by
    rw [List.toFinset_card_of_nodup hnd,List.length_cons,hlen]
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (t :: l).toFinset.card < A.card by omega)
  refine ⟨x :: t :: l, List.nodup_cons.mpr ⟨?_,hnd⟩, ?_, prepend hp x⟩
  · exact fun h => hx' (List.mem_toFinset.mpr h)
  · rw [List.toFinset_cons]
    apply eq_of_subset_of_card_le (insert_subset hx hsub)
    rw [card_insert_of_notMem hx',hcard,hc]

end Graham.Calc

/-! Degree bounds and the missing adjacent factors of the interval product. -/
namespace Graham.Calc
open MvPolynomial Finset

private theorem lin_w (m i : ℕ) : (w m i).totalDegree ≤ 1 := by
  simp [w]

private theorem lin_pref (m i : ℕ) : (pref m i).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => lin_w m j

private theorem lin_tri (m : ℕ) (f : ℕ → ℕ → Pol m)
    (hf : ∀ i j, (f j i).totalDegree ≤ 1) :
    (∏ j ∈ range m, ∏ i ∈ range j, f j i).totalDegree ≤ ∑ j ∈ range m, j := by
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum ?_)
  intro j _
  apply (totalDegree_finsetProd _ _).trans
  simpa using sum_le_sum (s := range j) (f := fun i => (f j i).totalDegree) (g := fun _ => 1)
    (fun i _ => hf i j)

theorem test_degree (m : ℕ) : (testPoly m).totalDegree ≤ m*(m+1) := by
  have hw : (vdm m (w m)).totalDegree ≤ ∑ j ∈ range m, j :=
    lin_tri m (fun j i => w m j - w m i) (fun i j =>
      (totalDegree_sub _ _).trans (max_le (lin_w _ _) (lin_w _ _)))
  have hz : (intervals m).totalDegree ≤ ∑ j ∈ range m, j :=
    lin_tri m (fun j i => z m j - pref m i) (fun i j =>
      (totalDegree_sub _ _).trans (max_le (lin_pref _ _) (lin_pref _ _)))
  have ht : (∏ i ∈ range m, (w m i - w m m) * (z m i + w m m)).totalDegree ≤ m*2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have h (i : ℕ) : ((w m i - w m m) * (z m i + w m m)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_sub _ _).trans (max_le (lin_w _ _) (lin_w _ _)))
        ((totalDegree_add _ _).trans (max_le (lin_pref _ _) (lin_w _ _))))
    simpa using sum_le_sum (s := range m) (g := fun _ => 2) (fun i _ => h i)
  have he : (∑ j ∈ range m, j) + (∑ j ∈ range m, j) + m * 2 = m * (m+1) := by
    clear hw hz ht
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      nlinarith
  unfold testPoly
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add hw hz)) ht).trans_eq he)

theorem box_degree (m : ℕ) : (box m m).degree = m*(m+1) := by
  simp [box, map_sum, Finsupp.degree_single]

theorem box_le (m : ℕ) (i : Fin (m+1)) : box m m i ≤ m+1 := by
  rw [box,Finsupp.finsetSum_apply]
  by_cases hi : i.val < m
  · rw [sum_eq_single_of_mem i.val (mem_range.mpr hi)]
    · simp [slot, min_eq_left hi.le]
    · intro j hj hji
      have h := mem_range.mp hj
      simp [slot,Fin.ext_iff,min_eq_left h.le,hji]
  · suffices (∑ j ∈ range m, (Finsupp.single (slot m j) (m+1)) i) = 0 by omega
    apply sum_eq_zero
    intro j hj
    have h := mem_range.mp hj
    have hji : j ≠ i.val := by omega
    simp [slot,Fin.ext_iff,min_eq_left h.le,hji]

theorem complete_intervals (m : ℕ) :
    intervals m * (∏ i ∈ range m, w m i) = vdm m (z m) * ∏ i ∈ range m, z m i := by
  unfold intervals vdm
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hx : z m j - pref m j = w m j := by simp [z,pref,sum_range_succ]
  calc
    _ = ∏ i ∈ range (j+1), (z m j - pref m i) := by rw [prod_range_succ,hx]
    _ = _ := by
      rw [prod_range_succ']
      have h : pref m 0 = 0 := by simp [pref]
      rw [h,sub_zero]
      rfl

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem vdm_ne {p m : ℕ} [Fact p.Prime] (f : Pol m →+* ZMod p)
    (u : ℕ → Pol m) (h : f (vdm m u) ≠ 0) :
    ∀ j < m, ∀ i < j, f (u j) ≠ f (u i) := by
  intro j hj i hi
  rw [vdm, map_prod] at h
  have hj' := prod_ne_zero_iff.mp h j (mem_range.mpr hj)
  rw [map_prod] at hj'
  have hi' := prod_ne_zero_iff.mp hj' i (mem_range.mpr hi)
  rwa [map_sub, sub_ne_zero] at hi'

/-- Apply the combinatorial Nullstellensatz over the given residue field, then
read the step and partial sum conditions from the nonvanishing factors. -/
theorem good_of_coeff {p m : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = m+2) (h0 : 0 ∉ A)
    (hn : ¬ (p : ℤ) ∣ (testPoly m).coeff (box m m)) : Good A := by
  let ρ := Int.castRingHom (ZMod p)
  let P := MvPolynomial.map ρ (testPoly m)
  have ht : P.coeff (box m m) ≠ 0 := by
    unfold P
    rw [coeff_map]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hdeg : P.totalDegree = (box m m).degree := by
    apply le_antisymm
    · rw [box_degree]
      exact le_trans (Finset.sup_mono (support_map_subset ρ (testPoly m))) (test_degree m)
    · exact le_totalDegree (mem_support_iff.mpr ht)
  obtain ⟨s, hs, hval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    P (box m m) ht hdeg (fun _ => A) (by
      intro i
      rw [hc]
      exact Nat.lt_succ_of_le (box_le m i))
  let f : Pol m →+* ZMod p := (eval s).comp (MvPolynomial.map ρ)
  have hw (i : ℕ) : f (w m i) ∈ A := by
    simpa [f, w] using hs (slot m i)
  have hw0 (i : ℕ) : f (w m i) ≠ 0 := by
    intro he
    exact h0 (he ▸ hw i)
  have hf : f (testPoly m) ≠ 0 := hval
  rw [testPoly, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
    prod_ne_zero_iff] at hf
  obtain ⟨⟨hdw, hint⟩, ht⟩ := hf
  have hcross (i : ℕ) (hi : i < m) :
      f (w m i) ≠ f (w m m) ∧ f (z m i) + f (w m m) ≠ 0 := by
    have h := ht i (mem_range.mpr hi)
    rwa [map_mul, map_sub, map_add, mul_ne_zero_iff, sub_ne_zero] at h
  have hfull : f (intervals m * (∏ i ∈ range m, w m i)) ≠ 0 := by
    rw [map_mul, map_prod]
    exact mul_ne_zero hint (prod_ne_zero_iff.mpr fun i _ => hw0 i)
  rw [complete_intervals, map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hfull
  obtain ⟨hdz, hz⟩ := hfull
  refine good_of_steps hc (f (w m m)) (fun i => f (w m i)) (hw m) (hw0 m)
    (fun i _ => hw i) (fun i hi => (hcross i hi).1) (vdm_ne f (w m) hdw) ?_ ?_ ?_
  · intro i hi
    simpa only [z, pref, map_sum] using hz i (mem_range.mpr hi)
  · intro i hi
    simpa only [z, pref, map_sum] using (hcross i hi).2
  · intro j hj i hi
    simpa only [z, pref, map_sum] using vdm_ne f (z m) hdz j hj i hi

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem product_modulo {R : Type*} [CommRing R] (x : R) (u v : ℕ → R)
    (s : Finset ℕ) :
    x ∣ (∏ i ∈ s, (u i - x) * (v i + x)) - ∏ i ∈ s, u i * v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    obtain ⟨q,hq⟩ := ih
    refine ⟨(u i - x) * (v i + x) * q + (u i - v i - x) * ∏ j ∈ s, u j * v j, ?_⟩
    linear_combination ((u i - x) * (v i + x)) * hq

private theorem zero_last (m : ℕ) : slot m m ∉ (box m m).support := by
  rw [Finsupp.notMem_support_iff,box,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun i hi => Finsupp.single_eq_of_ne ?_
  rw [mem_range] at hi
  intro he
  have h := congrArg Fin.val he
  simp only [slot,min_self,min_eq_left hi.le] at h
  omega

/-- The box has exponent zero in the last variable, so all terms involving
that variable disappear when its coefficient is taken. -/
theorem specialize (m : ℕ) :
    (testPoly m).coeff (box m m) = (core m).coeff (box m m) := by
  have he : core m = vdm m (w m) * intervals m * (∏ i ∈ range m, w m i * z m i) := by
    rw [core,prod_mul_distrib,prod_pow,← mul_assoc, mul_assoc (vdm m (w m)) (intervals m),
      complete_intervals m]
    ring
  have hd : w m m ∣ testPoly m - core m := by
    rw [he,testPoly,← mul_sub]
    exact dvd_mul_of_dvd_right (product_modulo (w m m) (w m) (z m) (range m)) _
  obtain ⟨q,hq⟩ := hd
  apply sub_eq_zero.mp
  rw [← MvPolynomial.coeff_sub,hq,w,coeff_X_mul',if_neg (zero_last m)]

end Graham.Calc

namespace Graham.Calc

variable {R : Type*} [CommRing R]

def minor (w : ℕ → R) : ℕ → List ℕ → R
  | 0, _ => 1
  | k+1, s => ∑ i ∈ Finset.range s.length,
      (-1 : R)^(s.length-1-i) * (w k)^s[i]! * minor w k (s.eraseIdx i)

private theorem cofactor_sign {n i : ℕ} (h : i ≤ n) :
    (-1 : R)^(n-i) = (-1 : R)^(n+i) := by
  conv_rhs => rw [show n+i = (n-i) + 2*i by omega,pow_add,pow_mul]
  simp

private theorem erase_index {k : ℕ} {s : List ℕ} (hs : s.length = k+1)
    (i : Fin (k+1)) (j : Fin k) :
    (s.eraseIdx i.val)[j.val]! = s[(i.succAbove j).val]! := by
  have hi : i.val < s.length := hs.symm ▸ i.isLt
  have hj : j.val < (s.eraseIdx i.val).length := by
    rw [List.length_eraseIdx_of_lt hi,hs]
    exact j.isLt
  have hij : (i.succAbove j).val < s.length := hs.symm ▸ (i.succAbove j).isLt
  rw [getElem!_pos (s.eraseIdx i.val) j.val hj,getElem!_pos s (i.succAbove j).val hij]
  by_cases h : j.val < i.val
  · rw [List.getElem_eraseIdx_of_lt hj h]
    congr 1
    rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < i from h)]
    rfl
  · have h' := Nat.le_of_not_gt h
    rw [List.getElem_eraseIdx_of_ge hj h']
    congr 1
    rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ j.castSucc from h')]
    rfl

/-- Laplace expansion along the last row, allowing an arbitrary list of exponents. -/
theorem minor_det (w : ℕ → R) (k : ℕ) (s : List ℕ) (hs : s.length = k) :
    minor w k s = (Matrix.of fun i j : Fin k => (w i.val)^s[j.val]!).det := by
  induction k generalizing s with
  | zero => rw [minor,Matrix.det_fin_zero]
  | succ k ih =>
    rw [minor,hs,Finset.sum_range, Matrix.det_succ_row _ (Fin.last k)]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hi : i.val < s.length := hs.symm ▸ i.isLt
    have hu : (s.eraseIdx i.val).length = k := by
      rw [List.length_eraseIdx_of_lt hi,hs,Nat.add_sub_cancel]
    rw [Fin.val_last,Matrix.of_apply,Fin.val_last,Nat.add_sub_cancel,
      cofactor_sign (show i.val ≤ k by omega),ih _ hu]
    congr 2
    ext a b
    rw [Matrix.submatrix_apply,Matrix.of_apply,Matrix.of_apply,Fin.succAbove_last,
      Fin.val_castSucc,erase_index hs]

theorem minor_range (w : ℕ → R) (m : ℕ) :
    minor w m (List.range m) =
      ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (w j - w i) := by
  have he : (Matrix.of fun i j : Fin m => (w i.val)^(List.range m)[j.val]!) =
      Matrix.vandermonde (fun i : Fin m => w i.val) := by
    ext i j
    rw [Matrix.of_apply,Matrix.vandermonde_apply,
      getElem!_pos (List.range m) j.val (by simp),List.getElem_range]
  rw [minor_det _ _ _ List.length_range,he,Matrix.det_vandermonde]
  simp only [← Finset.filter_lt_eq_Ioi,Finset.prod_filter]
  rw [Finset.prod_comm,Finset.prod_range]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.lt_def]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < j.val then w j.val - w i else 1),
    ← Finset.prod_filter]
  have h : (Finset.range m).filter (fun i => i < j.val) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [h]

end Graham.Calc

/-! Extract the final coordinate of the two-minor product, retaining just a
power of the preceding partial sum. -/
namespace Graham.Calc
open MvPolynomial Finset

theorem slot_lt_ne {m k i : ℕ} (hk : k < m) (hi : i < k) : slot m i ≠ slot m k := by
  intro e
  have he : min i m = min k m := congrArg Fin.val e
  omega

theorem pref_notMem {m k : ℕ} (hk : k < m) : slot m k ∉ (pref m k).vars := by
  intro hi
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (vars_sum_subset (range k) (w m) hi)
  rw [w, vars_X, mem_singleton] at he
  exact slot_lt_ne hk (mem_range.mp hi) he.symm

private theorem peel_power {m k : ℕ} (hk : k < m) (n : ℕ) (F : Pol m)
    (hf : slot m k ∉ F.vars) :
    (F * w m k ^ n).coeff (box m (k+1)) =
      if n = m+1 then F.coeff (box m k) else 0 := by
  have hb : box m (k+1) = box m k + Finsupp.single (slot m k) (m+1) :=
    sum_range_succ _ _
  have hbox : box m k (slot m k) = 0 := by
    rw [box, Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro i hi
    exact Finsupp.single_eq_of_ne (slot_lt_ne hk (mem_range.mp hi)).symm
  rw [w, X_pow_eq_monomial, hb]
  by_cases hn : n = m+1
  · subst n
    rw [if_pos rfl, coeff_mul_monomial, mul_one]
  rw [if_neg hn, coeff_mul_monomial']
  split
  · next h =>
      rw [mul_one]
      by_contra he
      have he' := mem_support_notMem_vars_zero (mem_support_iff.mpr he) hf
      have hle := h (slot m k)
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, hbox] at he' hle
      omega
  · rfl

theorem peel {m k : ℕ} (hk : k < m) (a b : ℕ) (F : Pol m) (hf : slot m k ∉ F.vars) :
    (w m k ^ a * z m k ^ b * F).coeff (box m (k+1)) =
      if a ≤ m+1 ∧ m+1 ≤ a+b then
        (Nat.choose b (m+1-a) : ℤ) * (pref m k ^ (a+b-(m+1)) * F).coeff (box m k)
      else 0 := by
  have hz : z m k = w m k + pref m k := by
    unfold z pref
    rw [sum_range_succ,add_comm]
  have hfree (r : ℕ) : slot m k ∉ (pref m k ^ r * F).vars := by
    intro hm
    rcases mem_union.mp (vars_mul _ _ hm) with h|h
    · exact pref_notMem hk (vars_pow _ _ h)
    exact hf h
  have he (i : ℕ) :
      (w m k ^ a * (w m k ^ i * pref m k ^ (b-i) * (b.choose i : Pol m)) * F).coeff
        (box m (k+1)) =
      if a+i = m+1 then (b.choose i : ℤ) * (pref m k ^ (b-i) * F).coeff (box m k)
      else 0 := by
    have hpoly :
        w m k ^ a * (w m k ^ i * pref m k ^ (b-i) * (b.choose i : Pol m)) * F =
        C (b.choose i : ℤ) * (pref m k ^ (b-i) * F * w m k ^ (a+i)) := by
      rw [map_natCast, pow_add]
      ac_rfl
    rw [hpoly, coeff_C_mul, peel_power hk _ _ (hfree _), mul_ite, mul_zero]
  rw [hz, add_pow, Finset.mul_sum, Finset.sum_mul, coeff_sum]
  simp_rw [he]
  split
  · next h =>
      rw [sum_eq_single_of_mem (m+1-a) (mem_range.mpr (by omega))]
      · rw [if_pos (by omega), show b-(m+1-a) = a+b-(m+1) by omega]
      · intro i _ hi
        rw [if_neg (by omega)]
  · next h =>
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      rw [if_neg (by omega)]

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem absent_mul {m : ℕ} {a : Fin (m+1)} {f g : Pol m}
    (hf : a ∉ f.vars) (hg : a ∉ g.vars) : a ∉ (f*g).vars :=
  fun h => (mem_union.mp (vars_mul f g h)).elim hf hg

private theorem absent_minor {m : ℕ} {a : Fin (m+1)} {f : ℕ → Pol m}
    (k : ℕ) (s : List ℕ) (hf : ∀ i < k, a ∉ (f i).vars) :
    a ∉ (minor f k s).vars := by
  induction k generalizing s with
  | zero => simp [minor]
  | succ k ih =>
    rw [minor]
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (vars_sum_subset _ _ h)
    refine absent_mul (absent_mul ?_ ?_) (ih (s.eraseIdx i) (fun j hj => hf j (by omega))) hi
    · intro he
      have hh := vars_pow _ _ he
      simp [vars_neg] at hh
    · exact fun he => hf k (by omega) (vars_pow _ _ he)

noncomputable def tensor (m k : ℕ) (s t : List ℕ) :=
  minor (w m) k s * minor (z m) k t * ∏ i ∈ range k, z m i ^ 2

private theorem no_x {m k : ℕ} (hk : k < m) (i : ℕ) (hi : i < k) :
    slot m k ∉ (w m i).vars := by
  simp [w,slot,Fin.ext_iff]
  omega

theorem absent_tensor {m k : ℕ} (hk : k < m) (s t : List ℕ) :
    slot m k ∉ (tensor m k s t).vars := by
  have hz (i : ℕ) (hi : i < k) : slot m k ∉ (z m i).vars := by
    intro h
    obtain ⟨j,hj,hmem⟩ := mem_biUnion.mp (vars_sum_subset _ _ h)
    exact no_x hk j (lt_of_lt_of_le (mem_range.mp hj) hi) hmem
  apply absent_mul (absent_mul (absent_minor k s (no_x hk)) (absent_minor k t hz))
  intro h
  obtain ⟨i,hi,hmem⟩ := mem_biUnion.mp (vars_prod _ h)
  exact hz i (mem_range.mp hi) (vars_pow _ _ hmem)

theorem tensor_succ (m k : ℕ) (s t : List ℕ) (u : ℕ) :
    tensor m (k+1) s t * pref m (k+1)^u =
    ∑ i ∈ range s.length, ∑ j ∈ range t.length,
      C ((-1 : ℤ)^(s.length-1-i) * (-1 : ℤ)^(t.length-1-j)) *
      (w m k ^ s[i]! * z m k ^ (t[j]!+2+u) *
        tensor m k (s.eraseIdx i) (t.eraseIdx j)) := by
  unfold tensor
  rw [minor,minor,prod_range_succ,sum_mul,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_mul,map_pow,map_pow,map_neg,map_one, pow_add, pow_add]
  unfold z
  ring

theorem tensor_coeff {m k : ℕ} (hk : k ≤ m) (s t : List ℕ) (u : ℕ) :
    (tensor m k s t * pref m k ^ u).coeff (box m k) = D m k s t u := by
  induction k generalizing s t u with
  | zero =>
    cases u with
    | zero => simp [tensor,minor,box,D]
    | succ u => simp [tensor,minor,box,D,pref]
  | succ k ih =>
    rw [tensor_succ,D,coeff_sum]
    apply sum_congr rfl
    intro i _
    rw [coeff_sum]
    apply sum_congr rfl
    intro j _
    rw [coeff_C_mul,peel hk _ _ _ (absent_tensor hk _ _)]
    split
    · rw [mul_comm (pref m k ^ _) (tensor ..), ih (by omega)]
      ring
    simp

theorem core_eq (m : ℕ) :
    (core m).coeff (box m m) = D m m (List.range m) (List.range m) 0 := by
  have h := tensor_coeff (m := m) (le_refl m) (List.range m) (List.range m) 0
  rw [pow_zero,mul_one,tensor,minor_range,minor_range] at h
  exact h

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

noncomputable def intervalsK (k : ℕ) :=
  ∏ j ∈ range k, ∏ i ∈ range j, (z (k+1) j - pref (k+1) i)
noncomputable def secondTest (k : ℕ) :=
  let m := k+1
  vdm m (w m) * intervalsK k * (w m k - w m m) * (w m k + w m m) *
  ∏ i ∈ range k, (w m i - w m m) * (z m i + w m m) * (z m i + w m m + w m k)
noncomputable def arm (k i : ℕ) :=
  if i < k then z (k+1) i else -w (k+1) k
noncomputable def secondCore (k : ℕ) :=
  vdm (k+1) (w (k+1)) * vdm (k+1) (arm k) * ∏ i ∈ range (k+1), arm k i ^ 2

end Graham.Calc

/-! Degree bound for a separated step and completion of the shorter interval product. -/
namespace Graham.Calc
open MvPolynomial Finset

private theorem lin_w2 (m i : ℕ) : (w m i).totalDegree ≤ 1 := by
  simp [w]

private theorem lin_pref2 (m i : ℕ) : (pref m i).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => lin_w2 m j

private theorem lin_tri2 {m : ℕ} (k : ℕ) (f : ℕ → ℕ → Pol m)
    (hf : ∀ i j, (f j i).totalDegree ≤ 1) :
    (∏ j ∈ range k, ∏ i ∈ range j, f j i).totalDegree ≤ ∑ j ∈ range k, j := by
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum ?_)
  intro j _
  apply (totalDegree_finsetProd _ _).trans
  simpa using sum_le_sum (s := range j) (f := fun i => (f j i).totalDegree) (g := fun _ => 1)
    (fun i _ => hf i j)

private theorem degree_total (k : ℕ) :
    (∑ j ∈ range (k+1), j) + (∑ j ∈ range k, j) + 1 + 1 + k*3 = (k+1)*(k+1+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (fun j => j) (k+1)]
    rw [sum_range_succ (fun j => j) k] at ih ⊢
    nlinarith

theorem second_degree (k : ℕ) : (secondTest k).totalDegree ≤ (k+1)*(k+1+1) := by
  let m := k+1
  have hw : (vdm m (w m)).totalDegree ≤ ∑ j ∈ range m, j :=
    lin_tri2 m (fun j i => w m j - w m i) (fun i j =>
      (totalDegree_sub _ _).trans (max_le (lin_w2 _ _) (lin_w2 _ _)))
  have hz : (intervalsK k).totalDegree ≤ ∑ j ∈ range k, j :=
    lin_tri2 k (fun j i => z m j - pref m i) (fun i j =>
      (totalDegree_sub _ _).trans (max_le (lin_pref2 _ _) (lin_pref2 _ _)))
  have hd (i : ℕ) : (w m i - w m m).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (lin_w2 _ _) (lin_w2 _ _))
  have ha : (w m k + w m m).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (lin_w2 _ _) (lin_w2 _ _))
  have hb (i : ℕ) : (z m i + w m m).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (lin_pref2 _ _) (lin_w2 _ _))
  have hc (i : ℕ) : (z m i + w m m + w m k).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (hb i) (lin_w2 _ _))
  have ht : (∏ i ∈ range k, (w m i - w m m) * (z m i + w m m) *
      (z m i + w m m + w m k)).totalDegree ≤ k*3 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have h (i : ℕ) : ((w m i - w m m) * (z m i + w m m) *
        (z m i + w m m + w m k)).totalDegree ≤ 3 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add (hd i) (hb i))) (hc i))
    simpa using sum_le_sum (s := range k) (g := fun _ => 3) (fun i _ => h i)
  unfold secondTest
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add hw hz)) (hd k))) ha)) ht).trans_eq
          (degree_total k))

theorem intervalsK_complete (k : ℕ) :
    intervalsK k * (∏ i ∈ range k, w (k+1) i) =
      vdm k (z (k+1)) * ∏ i ∈ range k, z (k+1) i := by
  unfold intervalsK vdm
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hx : z (k+1) j - pref (k+1) j = w (k+1) j := by simp [z,pref,sum_range_succ]
  calc
    _ = ∏ i ∈ range (j+1), (z (k+1) j - pref (k+1) i) := by rw [prod_range_succ,hx]
    _ = _ := by
      rw [prod_range_succ']
      have h : pref (k+1) 0 = 0 := by simp [pref]
      rw [h,sub_zero]
      rfl

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem mul_congr_mod {R : Type*} [CommRing R] {x a b c d : R}
    (hac : x ∣ a - c) (hbd : x ∣ b - d) : x ∣ a*b - c*d := by
  rw [show a*b - c*d = (a-c)*b + c*(b-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hac _) (dvd_mul_of_dvd_right hbd _)

private theorem prod_congr_mod {R : Type*} [CommRing R] {x : R} {u v : ℕ → R}
    (s : Finset ℕ) (h : ∀ i, x ∣ u i - v i) :
    x ∣ (∏ i ∈ s, u i) - ∏ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul_congr_mod (h i) ih

private theorem arm_vdm (k : ℕ) :
    C ((-1 : ℤ)^k) * vdm (k+1) (arm k) = vdm k (z (k+1)) *
      ∏ i ∈ range k, (z (k+1) i + w (k+1) k) := by
  have hc : (C ((-1 : ℤ)^k) : Pol (k+1)) = ∏ _i ∈ range k, (-1 : Pol (k+1)) := by
    simp
  rw [hc,vdm,prod_range_succ,mul_left_comm, ← prod_mul_distrib,vdm]
  congr 1
  · apply prod_congr rfl
    intro j hj
    apply prod_congr rfl
    intro i hi
    simp [arm, mem_range.mp hj, lt_trans (mem_range.mp hi) (mem_range.mp hj)]
  · apply prod_congr rfl
    intro i hi
    simp [arm,mem_range.mp hi]

private theorem arm_square (k : ℕ) :
    ∏ i ∈ range (k+1), arm k i ^ 2 = (∏ i ∈ range k, z (k+1) i)^2 * w (k+1) k ^ 2 := by
  have eq : ∏ i ∈ range k, arm k i = ∏ i ∈ range k, z (k+1) i := by
    refine prod_congr rfl fun i hi => ?_
    simp [arm,mem_range.mp hi]
  rw [prod_range_succ, prod_pow, eq]
  simp [arm]

private theorem arm_product (k : ℕ) :
    C ((-1 : ℤ)^k) * secondCore k =
      vdm (k+1) (w (k+1)) * intervalsK k * w (k+1) k * w (k+1) k *
        ∏ i ∈ range k, w (k+1) i * z (k+1) i * (z (k+1) i + w (k+1) k) := by
  rw [secondCore, ← mul_assoc, mul_left_comm (C _) (vdm _ _), arm_vdm, arm_square,
    prod_mul_distrib,prod_mul_distrib]
  linear_combination -(vdm (k+1) (w (k+1)) * w (k+1) k ^ 2 *
    (∏ i ∈ range k, z (k+1) i) * (∏ i ∈ range k, (z (k+1) i + w (k+1) k))) * (intervalsK_complete k)

private theorem zero_last_second (m : ℕ) : slot m m ∉ (box m m).support := by
  rw [Finsupp.notMem_support_iff,box,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun i hi => Finsupp.single_eq_of_ne ?_
  rw [mem_range] at hi
  intro he
  have h := congrArg Fin.val he
  simp only [slot,min_self,min_eq_left hi.le] at h
  omega

theorem second_spec (k : ℕ) :
    (secondTest k).coeff (box (k+1) (k+1)) =
    (-1 : ℤ)^k * (secondCore k).coeff (box (k+1) (k+1)) := by
  have hd : w (k+1) (k+1) ∣ secondTest k - C ((-1 : ℤ)^k) * secondCore k := by
    rw [arm_product k]
    unfold secondTest
    dsimp only
    apply mul_congr_mod
    · apply mul_congr_mod
      · apply mul_congr_mod
        · simp
        · simp
      · simp
    · apply prod_congr_mod
      intro i
      apply mul_congr_mod
      · apply mul_congr_mod <;> simp
      · simp
  obtain ⟨q,hq⟩ := hd
  apply sub_eq_zero.mp
  rw [← coeff_C_mul,← MvPolynomial.coeff_sub,hq,w,coeff_X_mul',if_neg (zero_last_second _)]

end Graham.Calc

namespace Graham.Calc
open MvPolynomial Finset

private theorem vdm_ne_aux {p m n : ℕ} [Fact p.Prime] (f : Pol m →+* ZMod p)
    (u : ℕ → Pol m) (h : f (vdm n u) ≠ 0) :
    ∀ j < n, ∀ i < j, f (u j) ≠ f (u i) := by
  intro j hj i hi
  rw [vdm, map_prod] at h
  have hj' := prod_ne_zero_iff.mp h j (mem_range.mpr hj)
  rw [map_prod] at hj'
  have hi' := prod_ne_zero_iff.mp hj' i (mem_range.mpr hi)
  rwa [map_sub, sub_ne_zero] at hi'

/-- Move the last of the ordinary variables before the distinguished variable.
The resulting partial sums provide a second coefficient criterion. -/
theorem good_second {p k : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = (k+1)+2) (h0 : 0 ∉ A)
    (hn : ¬ (p : ℤ) ∣ (secondTest k).coeff (box (k+1) (k+1))) : Good A := by
  let m := k+1
  let ρ := Int.castRingHom (ZMod p)
  let P := MvPolynomial.map ρ (secondTest k)
  have ht : P.coeff (box m m) ≠ 0 := by
    unfold P
    rw [coeff_map]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hdeg : P.totalDegree = (box m m).degree := by
    apply le_antisymm
    · rw [box_degree]
      exact le_trans (Finset.sup_mono (support_map_subset ρ (secondTest k))) (second_degree k)
    · exact le_totalDegree (mem_support_iff.mpr ht)
  obtain ⟨s, hs, hval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    P (box m m) ht hdeg (fun _ => A) (by
      intro i
      rw [hc]
      exact Nat.lt_succ_of_le (box_le m i))
  let f : Pol m →+* ZMod p := (eval s).comp (MvPolynomial.map ρ)
  have hw (i : ℕ) : f (w m i) ∈ A := by
    simpa [f, w, m] using hs (slot m i)
  have hw0 (i : ℕ) : f (w m i) ≠ 0 := by
    intro he
    exact h0 (he ▸ hw i)
  have hf : f (secondTest k) ≠ 0 := hval
  simp only [secondTest, map_mul, map_prod, map_add, map_sub, mul_ne_zero_iff,
    sub_ne_zero, prod_ne_zero_iff] at hf
  obtain ⟨⟨⟨⟨hdw, hint⟩, hdiff⟩, hadd⟩, hcross⟩ := hf
  have hfull : f (intervalsK k * (∏ i ∈ range k, w (k+1) i)) ≠ 0 := by
    rw [map_mul, map_prod]
    exact mul_ne_zero hint (prod_ne_zero_iff.mpr fun i _ => hw0 i)
  rw [intervalsK_complete, map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hfull
  obtain ⟨hdz, hz⟩ := hfull
  let b := f (w m m)
  let tail : ℕ → ZMod p := fun i => Nat.casesOn i b (fun j => f (w m j))
  have hzero : (∑ j ∈ range (0+1), tail j) = b := by
    rw [sum_range_one]
    rfl
  have hsucc (i : ℕ) : (∑ j ∈ range (i+1+1), tail j) = f (z m i) + b := by
    rw [sum_range_succ', z, pref, map_sum]
    rfl
  refine good_of_steps hc (f (w m k)) tail (hw k) (hw0 k) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _
    cases i with
    | zero => exact hw m
    | succ i => exact hw i
  · intro i hi
    cases i with
    | zero => exact hdiff.symm
    | succ i => exact (vdm_ne_aux f (w m) hdw k (by omega) i (by omega)).symm
  · intro j hj i hi
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact (hcross j (mem_range.mpr (by omega))).1.1
      | succ i => exact vdm_ne_aux f (w m) hdw j (by omega) i (by omega)
  · intro i hi
    cases i with
    | zero => rw [hzero]; exact hw0 m
    | succ i => rw [hsucc]; exact (hcross i (mem_range.mpr (by omega))).1.2
  · intro i hi
    cases i with
    | zero => rw [hzero, add_comm]; exact hadd
    | succ i => rw [hsucc]; exact (hcross i (mem_range.mpr (by omega))).2
  · intro j hj i hi
    cases j with
    | zero => omega
    | succ j =>
      rw [hsucc]
      cases i with
      | zero =>
        rw [hzero, ne_eq, add_eq_right]
        exact hz j (mem_range.mpr (by omega))
      | succ i =>
        rw [hsucc, ne_eq, add_left_inj]
        exact vdm_ne_aux f (z m) hdz j (by omega) i (by omega)

end Graham.Calc

/-!
A second coefficient. Place the distinguished step between a singleton
and a tail of length k. The last row of the second determinant is then
formed from the negative of that singleton, without a prefix sum. Only
pairs of complementary powers survive the extraction of its coefficient.
-/
namespace Graham.Calc
open MvPolynomial Finset

def secondD (k : ℕ) :=
  let s := List.range (k+1)
  ∑ i ∈ range s.length, ∑ j ∈ range s.length,
    if s[i]! + (s[j]!+2) = k+1+1 then
      (-1 : ℤ)^(s.length-1-i) * (-1 : ℤ)^(s.length-1-j) * (-1 : ℤ)^s[j]! *
      D (k+1) k (s.eraseIdx i) (s.eraseIdx j) 0
    else 0

private theorem minor_agree {R : Type*} [CommRing R] (f g : ℕ → R) (k : ℕ) (s : List ℕ)
    (h : ∀ i < k, f i = g i) : minor f k s = minor g k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [minor,minor]
    apply sum_congr rfl
    intro i _
    rw [h k (Nat.lt_succ_self _),ih (s.eraseIdx i) (fun j hj => h j (by omega))]

private theorem arm_expand (k : ℕ) (s t : List ℕ) :
    minor (w (k+1)) (k+1) s * minor (arm k) (k+1) t *
      (∏ i ∈ range (k+1), arm k i ^ 2) =
    ∑ i ∈ range s.length, ∑ j ∈ range t.length,
      C ((-1 : ℤ)^(s.length-1-i) * (-1 : ℤ)^(t.length-1-j) * (-1 : ℤ)^t[j]!) *
      (w (k+1) k ^ (s[i]! + (t[j]!+2)) *
        tensor (k+1) k (s.eraseIdx i) (t.eraseIdx j)) := by
  have ha (i : ℕ) (hi : i < k) : arm k i = z (k+1) i := if_pos hi
  have hb : (∏ i ∈ range k, arm k i ^ 2) = ∏ i ∈ range k, z (k+1) i ^ 2 := by
    refine prod_congr rfl fun i hi => ?_
    rw [ha i (mem_range.mp hi)]
  have he : arm k k = -w (k+1) k := if_neg (by omega)
  rw [minor,minor,prod_range_succ,hb,he,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [minor_agree _ _ k (t.eraseIdx j) ha]
  simp only [map_mul,map_pow,map_neg,map_one, pow_add,tensor]
  rw [neg_pow (w (k+1) k) t[j]!]
  ring

private theorem pure_power (k a : ℕ) (s t : List ℕ) :
    (w (k+1) k ^ a * tensor (k+1) k s t).coeff (box (k+1) (k+1)) =
      if a = k+1+1 then D (k+1) k s t 0 else 0 := by
  have h := peel (Nat.lt_succ_self k) a 0 _ (absent_tensor (Nat.lt_succ_self k) s t)
  rw [pow_zero,mul_one] at h
  rw [h]
  split
  · next ha =>
      have he : a = k+1+1 := by omega
      rw [if_pos he,show a+0-(k+1+1) = 0 by omega,pow_zero,one_mul,
        show k+1+1-a=0 by omega,show Nat.choose 0 0 = 1 from rfl,Nat.cast_one,one_mul]
      simpa only [pow_zero,mul_one] using tensor_coeff (Nat.le_succ k) s t 0
  · rw [if_neg (by omega)]

theorem second_core_eq (k : ℕ) :
    (secondCore k).coeff (box (k+1) (k+1)) = secondD k := by
  unfold secondCore vdm
  rw [← minor_range,← minor_range,arm_expand,coeff_sum]
  unfold secondD
  apply sum_congr rfl
  intro i _
  rw [coeff_sum]
  apply sum_congr rfl
  intro j _
  rw [coeff_C_mul,pure_power]
  split <;> simp

end Graham.Calc

namespace Graham.Calc
open Finset OMA.S_erdos_475

/-- Here the cardinality is k+3. This arithmetic expression has no polynomial
or field operations. The two integers are given by signed finite recurrences. -/
def firstD (k : ℕ) := D (k+1) (k+1) (List.range (k+1)) (List.range (k+1)) 0

def joint (k : ℕ) := Int.gcd (firstD k) (secondD k)

theorem bad_joint {p k : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = k+3) (h0 : 0 ∉ A) (hb : ¬ Good A) : p ∣ joint k := by
  apply Int.dvd_gcd
  · have hh : (p : ℤ) ∣ (testPoly (k+1)).coeff (box (k+1) (k+1)) := by
      by_contra hn
      exact hb (good_of_coeff hc h0 hn)
    rwa [specialize,core_eq] at hh
  · have hh : (p : ℤ) ∣ (secondTest k).coeff (box (k+1) (k+1)) := by
      by_contra hn
      exact hb (good_second hc h0 hn)
    rw [second_spec,second_core_eq] at hh
    have hu : IsUnit ((-1 : ℤ)^k) := isUnit_one.neg.pow k
    exact (hu.dvd_mul_left).mp hh

end Graham.Calc

namespace Graham.Calc

def modulus : Nat := Nat.pow 16 256
def subr (a b : Nat) := Nat.mod (Nat.sub (Nat.add a modulus) b) modulus

def choose : Nat → Nat → Nat
 | 0, _ => 1
 | k+1, n => Nat.div (Nat.mul (Nat.sub n k) (choose k n)) (k+1)

theorem mod_pos : 0 < modulus := by
  decide +kernel

theorem subr_lt (a b : ℕ) : subr a b < modulus := Nat.mod_lt _ mod_pos

private theorem cast_sub_mod_aux (a b M : ℕ) (hb : b < M) :
    (((a + M - b) % M : ℕ) : ZMod M) = (a : ZMod M) - b := by
  rw [ZMod.natCast_mod, Nat.cast_sub (hb.le.trans (Nat.le_add_left _ _)),
    Nat.cast_add, ZMod.natCast_self, add_zero]

theorem subr_cast (a b : ℕ) (hb : b < modulus) :
    (subr a b : ZMod modulus) = (a : ZMod modulus) - b :=
  cast_sub_mod_aux a b modulus hb

theorem choose_eq (k n : ℕ) : choose k n = Nat.choose n k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    change ((n - k) * choose k n) / (k + 1) = Nat.choose n (k + 1)
    rw [ih, Nat.mul_comm, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

end Graham.Calc

namespace Graham.Calc
open Finset

/-- Only complementary indices contribute to the second coefficient at size 13. -/
theorem second_diagonal : secondD 10 = ∑ j ∈ Finset.range 11, (-1 : ℤ)^j *
    D 11 10 ((List.range 11).eraseIdx (10-j)) ((List.range 11).eraseIdx j) 0 := by
  have hget (i : ℕ) (hi : i < 11) : (List.range 11)[i]! = i := by
    rw [getElem!_pos (List.range 11) i (by simpa using hi), List.getElem_range]
  simp only [secondD, List.length_range, show 10 + 1 = 11 from rfl, show 11 - 1 = 10 from rfl]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [sum_eq_single_of_mem (10-j) (mem_range.mpr (by omega))]
  · rw [hget j hj', hget (10-j) (by omega), if_pos (by omega), ← pow_add,
      show 10 - (10-j) + (10-j) = 10 by omega, show (-1 : ℤ)^10 = 1 by decide, one_mul]
  · intro i hi hne
    have hi' := mem_range.mp hi
    rw [hget j hj', hget i hi', if_neg (by omega)]

end Graham.Calc

/-!
A uniform bound on the signed coefficient recurrence. At most eleven terms
remain on either side of the double sum. Removing one from each side
increases the carried exponent by at most ten.
-/
namespace Graham.Calc
open Finset

private theorem abs_eleven_sum {n : ℕ} (hn : n ≤ 11) (f : ℕ → ℤ)
    {B : ℤ} (hb : 0 ≤ B) (hf : ∀ i < n, |f i| ≤ B) :
    |∑ i ∈ range n, f i| ≤ 11 * B := by
  refine (abs_sum_le_sum_abs f _).trans ?_
  have h := sum_le_card_nsmul (range n) (fun i => |f i|) B
    (fun i hi => hf i (mem_range.mp hi))
  rw [card_range, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb)

private theorem eleven_sum_aux (m : ℕ) (hm : m ≤ 11) (k : ℕ) (s t : List ℕ)
    (hs : s ⊆ List.range m) (ht : t ⊆ List.range m)
    (hsl : s.length ≤ 11) (htl : t.length ≤ 11)
    (u : ℕ) (hu : u + 10*k ≤ 110) :
    |D m k s t u| ≤ (2 : ℤ)^(91*k) := by
  induction k generalizing s t u with
  | zero =>
    rw [D]
    split <;> simp
  | succ k ih =>
    rw [D]
    let B : ℤ := 2^84 * 2^(91*k)
    have hB : 0 ≤ B := by unfold B; positivity
    have hcap : 11 * (11 * B) ≤ (2 : ℤ)^(91*(k+1)) := by
      rw [show 91*(k+1) = 7+(84+91*k) by omega, pow_add, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by decide : (11:ℤ)*11 ≤ 2^7) hB
    refine le_trans (abs_eleven_sum hsl _ (by positivity : 0 ≤ 11*B) ?_) hcap
    intro i hi
    apply abs_eleven_sum htl _ hB
    intro j hj
    have hsi : s[i]! < m := by
      rw [getElem!_pos s i hi]
      exact List.mem_range.mp (hs (List.getElem_mem hi))
    have htj : t[j]! < m := by
      rw [getElem!_pos t j hj]
      exact List.mem_range.mp (ht (List.getElem_mem hj))
    split
    · have hrec := ih (s.eraseIdx i) (t.eraseIdx j)
        (fun _ hx => hs (List.mem_of_mem_eraseIdx hx))
        (fun _ hx => ht (List.mem_of_mem_eraseIdx hx))
        (by rw [List.length_eraseIdx,if_pos hi]; omega)
        (by rw [List.length_eraseIdx,if_pos hj]; omega)
        (s[i]! + (t[j]!+2+u) - (m+1)) (by omega)
      have hch : (t[j]!+2+u).choose (m+1-s[i]!) ≤ 2^84 := by
        calc
          _ ≤ (t[j]!+2+u+1-(m+1-s[i]!))^(m+1-s[i]!) := Nat.choose_le_sub_pow _ _
          _ ≤ (128:ℕ)^(m+1-s[i]!) := Nat.pow_le_pow_left (by omega) _
          _ ≤ (128:ℕ)^12 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2^84 := by decide
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast hch) hrec (abs_nonneg _) (by positivity)
    · simpa only [abs_zero] using hB

theorem D_small_11 {m k : ℕ} (hm : m ≤ 11) (hk : k ≤ m)
    (s t : List ℕ) (hs : s ⊆ List.range m) (ht : t ⊆ List.range m)
    (hsl : s.length = k) (htl : t.length = k) :
    |D m k s t 0| < (2:ℤ)^1022 := by
  have h := eleven_sum_aux m hm k s t hs ht (by omega) (by omega) 0 (by omega)
  exact lt_of_le_of_lt h (pow_lt_pow_right₀ (by decide) (by omega))

end Graham.Calc

namespace Graham.Calc

def alt : Nat → (Nat → Nat) → Nat
 | 0, _ => 0
 | k+1, f => subr (f k) (alt k f)

def entry (a v b : Nat) : Nat :=
  match Nat.ble (Nat.sub 12 a) v with
  | false => 0
  | true => Nat.mul (choose (Nat.sub 12 a) v) b

def row (k : Nat) (f : List Nat → List Nat → Nat) (s t : List Nat) : Nat :=
  let v := 10*k + 2 - (s.sum + t.sum)
  alt k (fun i => entry s[i]! v (f (s.eraseIdx i) t))

def tab : Nat → List Nat → List Nat → Nat
 | 0, _, _ => 1
 | k+1, s, t => alt (k+1) (fun j => row (k+1) (tab k) s (t.eraseIdx j))

end Graham.Calc

namespace Graham.Calc
open Finset

theorem alt_lt (k : Nat) (f : Nat → Nat) : alt k f < modulus := by
  cases k with
  | zero => exact mod_pos
  | succ k => rw [alt]; exact subr_lt _ _

theorem alt_eq (k : Nat) (f : Nat → Nat) :
    (alt k f : ZMod modulus) =
      ∑ i ∈ Finset.range k, (-1 : ZMod modulus)^(k-1-i) * (f i : ZMod modulus) := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt, subr_cast _ _ (alt_lt k f), ih, sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_mul, sub_eq_neg_add, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show k-i = k-1-i+1 by omega, pow_succ]
    ring

private theorem tab_entry_eq (a v b : Nat) :
    entry a v b = Nat.choose v (11+1-a) * b := by
  unfold entry
  simp only [Nat.sub_eq]
  by_cases h : 12-a ≤ v
  · rw [Nat.ble_eq_true_of_le h]
    exact congrArg (fun x => x * b) (choose_eq (12-a) v)
  · have hble : (12-a).ble v = false := by simp [← Bool.not_eq_true,Nat.ble_eq,h]
    rw [hble, Nat.choose_eq_zero_of_lt (by omega : v < 11+1-a), zero_mul]

private theorem tab_erase_sum {l : List Nat} {i : Nat} (hi : i < l.length) :
    (l.eraseIdx i).sum + l[i]! = l.sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [Nat.add_comm]
    | succ i =>
      rw [List.eraseIdx_cons_succ,List.getElem!_cons_succ,List.sum_cons,
        Nat.add_assoc,ih (Nat.lt_of_succ_lt_succ hi),List.sum_cons]

/-- At every balanced state the carry is determined by the two lists. -/
theorem tab_eq (k : ℕ) (s t : List ℕ) (hs : s ⊆ List.range 11) (ht : t ⊆ List.range 11)
    (hsl : s.length = k) (htl : t.length = k) (u : ℕ)
    (hbal : u + s.sum + t.sum = 10*k) :
    (tab k s t : ZMod modulus) = (D 11 k s t u : ZMod modulus) := by
  induction k generalizing s t u with
  | zero =>
    have hu : u = 0 := by omega
    simp [tab,D,hu]
  | succ k ih =>
    rw [tab,D,alt_eq,hsl,htl,Int.cast_sum]
    simp_rw [Int.cast_sum]
    rw [sum_comm (s := range (k+1)) (t := range (k+1))]
    apply sum_congr rfl
    intro j hj
    have hj' : j < t.length := by simpa [htl] using hj
    have hts := tab_erase_sum hj'
    have hv : 10*(k+1)+2-(s.sum+(t.eraseIdx j).sum) = t[j]!+2+u := by omega
    unfold row
    dsimp only
    rw [hv,alt_eq,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i < s.length := by simpa [hsl] using hi
    have hss := tab_erase_sum hi'
    have hsi : s[i]! < 11 := by
      rw [getElem!_pos s i hi']
      exact List.mem_range.mp (hs (List.getElem_mem hi'))
    rw [tab_entry_eq,Nat.cast_mul]
    split
    · rw [ih (s.eraseIdx i) (t.eraseIdx j)
        (fun _ hx => hs (List.mem_of_mem_eraseIdx hx))
        (fun _ hx => ht (List.mem_of_mem_eraseIdx hx))
        (by rw [List.length_eraseIdx,if_pos hi']; omega)
        (by rw [List.length_eraseIdx,if_pos hj']; omega)
        (s[i]! + (t[j]!+2+u) - (11+1)) (by omega)]
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
      ac_rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega : t[j]!+2+u < 11+1-s[i]!)]
      simp

end Graham.Calc

namespace Graham.Calc
namespace Rows
/-!
We specialize the recurrence at each length. Pass the exponents individually
so identical minors have identical arguments during kernel reduction. The
running degree is determined by the two lists. At each row we take only
one alternating difference after adding terms of like sign.
-/

theorem residue_eq {a b : Nat} (ha : a < modulus) (hb : b < modulus)
    (e : (a : ZMod modulus) = (b : ZMod modulus)) : a = b := by
  rwa [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at e

theorem collect (a b : Nat) :
    (subr a (Nat.mod b modulus) : ZMod modulus) = (a : ZMod modulus) - b := by
  change (subr a (b % modulus) : ZMod modulus) = _
  rw [subr_cast _ _ (Nat.mod_lt _ mod_pos), ZMod.natCast_mod]

theorem peel_alt (k : Nat) (f : Nat → Nat) :
    (alt (k+1) f : ZMod modulus) = (f k : ZMod modulus) - (alt k f : ZMod modulus) := by
  rw [alt, subr_cast _ _ (alt_lt k f)]

theorem entry_eq (a v b : Nat) : entry a v b =
    Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 a) v) b)
      (Nat.ble (Nat.sub 12 a) v) := by
  unfold entry
  cases Nat.ble (Nat.sub 12 a) v <;> rfl

noncomputable def b0 : Nat := 1

theorem eq_b0 : tab 0 [] [] = b0 := by rw [tab]; rfl

theorem alt1 (f : Nat → Nat) : alt 1 f =
    subr (f 0)
    (Nat.mod 0 modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, show alt 0 f = 0 from rfl]


noncomputable def c1 (s0 v : Nat) : Nat :=
  subr (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) b0) (Nat.ble (Nat.sub 12 s0) v))
    (Nat.mod 0 modulus)

noncomputable def a1 (s0 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c1 s0 y) (Nat.add (Nat.sub 12 (Nat.add s0 0)) 1))

noncomputable def b1 (s0 _t0 : Nat) : Nat :=
  subr (a1 s0)
    (Nat.mod 0 modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a1 (s0 : Nat) :
    row 1 (tab 0) [s0] [] = a1 s0 := by
  simp only [row, alt1, List.eraseIdx_cons_zero,
    List.getElem!_cons_zero, entry_eq, eq_b0,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b1 (s0 t0 : Nat) :
    tab 1 [s0] [t0] = b1 s0 t0 := by
  rw [tab]
  change alt 1 (fun j => row 1 (tab 0) [s0] ([t0].eraseIdx j)) = _
  rw [alt1]
  simp only [List.eraseIdx_cons_zero, eq_a1]
  rfl

theorem alt2 (f : Nat → Nat) : alt 2 f =
    subr (f 1)
    (Nat.mod (f 0) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.cast_zero]
  abel

noncomputable def c2 (s0 s1 t0 v : Nat) : Nat :=
  subr (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b1 s0 t0)) (Nat.ble (Nat.sub 12 s1) v))
    (Nat.mod (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b1 s1 t0)) (Nat.ble (Nat.sub 12 s0) v)) modulus)

noncomputable def a2 (s0 s1 t0 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c2 s0 s1 t0 y) (Nat.add (Nat.sub 22 (Nat.add (Nat.add s0 s1) t0)) 1))

noncomputable def b2 (s0 s1 t0 t1 : Nat) : Nat :=
  subr (a2 s0 s1 t0)
    (Nat.mod (a2 s0 s1 t1) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a2 (s0 s1 t0 : Nat) :
    row 2 (tab 1) [s0,s1] [t0] = a2 s0 s1 t0 := by
  simp only [row, alt2, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b1,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b2 (s0 s1 t0 t1 : Nat) :
    tab 2 [s0,s1] [t0,t1] = b2 s0 s1 t0 t1 := by
  rw [tab]
  change alt 2 (fun j => row 2 (tab 1) [s0,s1] ([t0,t1].eraseIdx j)) = _
  rw [alt2]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a2]
  rfl

theorem alt3 (f : Nat → Nat) : alt 3 f =
    subr (Nat.add (f 2) (f 0))
    (Nat.mod (f 1) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c3 (s0 s1 s2 t0 t1 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b2 s0 s1 t0 t1)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b2 s1 s2 t0 t1)) (Nat.ble (Nat.sub 12 s0) v)))
    (Nat.mod (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b2 s0 s2 t0 t1)) (Nat.ble (Nat.sub 12 s1) v)) modulus)

noncomputable def a3 (s0 s1 s2 t0 t1 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c3 s0 s1 s2 t0 t1 y) (Nat.add (Nat.sub 32 (Nat.add (Nat.add s0 (Nat.add s1 s2)) (Nat.add t0 t1))) 1))

noncomputable def b3 (s0 s1 s2 t0 t1 t2 : Nat) : Nat :=
  subr (Nat.add (a3 s0 s1 s2 t0 t1) (a3 s0 s1 s2 t1 t2))
    (Nat.mod (a3 s0 s1 s2 t0 t2) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a3 (s0 s1 s2 t0 t1 : Nat) :
    row 3 (tab 2) [s0,s1,s2] [t0,t1] = a3 s0 s1 s2 t0 t1 := by
  simp only [row, alt3, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b2,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b3 (s0 s1 s2 t0 t1 t2 : Nat) :
    tab 3 [s0,s1,s2] [t0,t1,t2] = b3 s0 s1 s2 t0 t1 t2 := by
  rw [tab]
  change alt 3 (fun j => row 3 (tab 2) [s0,s1,s2] ([t0,t1,t2].eraseIdx j)) = _
  rw [alt3]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a3]
  rfl

theorem alt4 (f : Nat → Nat) : alt 4 f =
    subr (Nat.add (f 3) (f 1))
    (Nat.mod (Nat.add (f 2) (f 0)) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c4 (s0 s1 s2 s3 t0 t1 t2 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b3 s0 s1 s2 t0 t1 t2)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b3 s0 s2 s3 t0 t1 t2)) (Nat.ble (Nat.sub 12 s1) v)))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b3 s0 s1 s3 t0 t1 t2)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b3 s1 s2 s3 t0 t1 t2)) (Nat.ble (Nat.sub 12 s0) v))) modulus)

noncomputable def a4 (s0 s1 s2 s3 t0 t1 t2 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c4 s0 s1 s2 s3 t0 t1 t2 y) (Nat.add (Nat.sub 42 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 s3))) (Nat.add t0 (Nat.add t1 t2)))) 1))

noncomputable def b4 (s0 s1 s2 s3 t0 t1 t2 t3 : Nat) : Nat :=
  subr (Nat.add (a4 s0 s1 s2 s3 t0 t1 t2) (a4 s0 s1 s2 s3 t0 t2 t3))
    (Nat.mod (Nat.add (a4 s0 s1 s2 s3 t0 t1 t3) (a4 s0 s1 s2 s3 t1 t2 t3)) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a4 (s0 s1 s2 s3 t0 t1 t2 : Nat) :
    row 4 (tab 3) [s0,s1,s2,s3] [t0,t1,t2] = a4 s0 s1 s2 s3 t0 t1 t2 := by
  simp only [row, alt4, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b3,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b4 (s0 s1 s2 s3 t0 t1 t2 t3 : Nat) :
    tab 4 [s0,s1,s2,s3] [t0,t1,t2,t3] = b4 s0 s1 s2 s3 t0 t1 t2 t3 := by
  rw [tab]
  change alt 4 (fun j => row 4 (tab 3) [s0,s1,s2,s3] ([t0,t1,t2,t3].eraseIdx j)) = _
  rw [alt4]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a4]
  rfl

theorem alt5 (f : Nat → Nat) : alt 5 f =
    subr (Nat.add (f 4) (Nat.add (f 2) (f 0)))
    (Nat.mod (Nat.add (f 3) (f 1)) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c5 (s0 s1 s2 s3 s4 t0 t1 t2 t3 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s4) v) (b4 s0 s1 s2 s3 t0 t1 t2 t3)) (Nat.ble (Nat.sub 12 s4) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b4 s0 s1 s3 s4 t0 t1 t2 t3)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b4 s1 s2 s3 s4 t0 t1 t2 t3)) (Nat.ble (Nat.sub 12 s0) v))))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b4 s0 s1 s2 s4 t0 t1 t2 t3)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b4 s0 s2 s3 s4 t0 t1 t2 t3)) (Nat.ble (Nat.sub 12 s1) v))) modulus)

noncomputable def a5 (s0 s1 s2 s3 s4 t0 t1 t2 t3 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c5 s0 s1 s2 s3 s4 t0 t1 t2 t3 y) (Nat.add (Nat.sub 52 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 (Nat.add s3 s4)))) (Nat.add t0 (Nat.add t1 (Nat.add t2 t3))))) 1))

noncomputable def b5 (s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 : Nat) : Nat :=
  subr (Nat.add (a5 s0 s1 s2 s3 s4 t0 t1 t2 t3) (Nat.add (a5 s0 s1 s2 s3 s4 t0 t1 t3 t4) (a5 s0 s1 s2 s3 s4 t1 t2 t3 t4)))
    (Nat.mod (Nat.add (a5 s0 s1 s2 s3 s4 t0 t1 t2 t4) (a5 s0 s1 s2 s3 s4 t0 t2 t3 t4)) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a5 (s0 s1 s2 s3 s4 t0 t1 t2 t3 : Nat) :
    row 5 (tab 4) [s0,s1,s2,s3,s4] [t0,t1,t2,t3] = a5 s0 s1 s2 s3 s4 t0 t1 t2 t3 := by
  simp only [row, alt5, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b4,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b5 (s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 : Nat) :
    tab 5 [s0,s1,s2,s3,s4] [t0,t1,t2,t3,t4] = b5 s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 := by
  rw [tab]
  change alt 5 (fun j => row 5 (tab 4) [s0,s1,s2,s3,s4] ([t0,t1,t2,t3,t4].eraseIdx j)) = _
  rw [alt5]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a5]
  rfl

theorem alt6 (f : Nat → Nat) : alt 6 f =
    subr (Nat.add (f 5) (Nat.add (f 3) (f 1)))
    (Nat.mod (Nat.add (f 4) (Nat.add (f 2) (f 0))) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c6 (s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s5) v) (b5 s0 s1 s2 s3 s4 t0 t1 t2 t3 t4)) (Nat.ble (Nat.sub 12 s5) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b5 s0 s1 s2 s4 s5 t0 t1 t2 t3 t4)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b5 s0 s2 s3 s4 s5 t0 t1 t2 t3 t4)) (Nat.ble (Nat.sub 12 s1) v))))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s4) v) (b5 s0 s1 s2 s3 s5 t0 t1 t2 t3 t4)) (Nat.ble (Nat.sub 12 s4) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b5 s0 s1 s3 s4 s5 t0 t1 t2 t3 t4)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b5 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4)) (Nat.ble (Nat.sub 12 s0) v)))) modulus)

noncomputable def a6 (s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c6 s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 y) (Nat.add (Nat.sub 62 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 (Nat.add s3 (Nat.add s4 s5))))) (Nat.add t0 (Nat.add t1 (Nat.add t2 (Nat.add t3 t4)))))) 1))

noncomputable def b6 (s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5 : Nat) : Nat :=
  subr (Nat.add (a6 s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4) (Nat.add (a6 s0 s1 s2 s3 s4 s5 t0 t1 t2 t4 t5) (a6 s0 s1 s2 s3 s4 s5 t0 t2 t3 t4 t5)))
    (Nat.mod (Nat.add (a6 s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t5) (Nat.add (a6 s0 s1 s2 s3 s4 s5 t0 t1 t3 t4 t5) (a6 s0 s1 s2 s3 s4 s5 t1 t2 t3 t4 t5))) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a6 (s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 : Nat) :
    row 6 (tab 5) [s0,s1,s2,s3,s4,s5] [t0,t1,t2,t3,t4] = a6 s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 := by
  simp only [row, alt6, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b5,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b6 (s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5 : Nat) :
    tab 6 [s0,s1,s2,s3,s4,s5] [t0,t1,t2,t3,t4,t5] = b6 s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5 := by
  rw [tab]
  change alt 6 (fun j => row 6 (tab 5) [s0,s1,s2,s3,s4,s5] ([t0,t1,t2,t3,t4,t5].eraseIdx j)) = _
  rw [alt6]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a6]
  rfl

theorem alt7 (f : Nat → Nat) : alt 7 f =
    subr (Nat.add (f 6) (Nat.add (f 4) (Nat.add (f 2) (f 0))))
    (Nat.mod (Nat.add (f 5) (Nat.add (f 3) (f 1))) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c7 (s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s6) v) (b6 s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5)) (Nat.ble (Nat.sub 12 s6) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s4) v) (b6 s0 s1 s2 s3 s5 s6 t0 t1 t2 t3 t4 t5)) (Nat.ble (Nat.sub 12 s4) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b6 s0 s1 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b6 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5)) (Nat.ble (Nat.sub 12 s0) v)))))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s5) v) (b6 s0 s1 s2 s3 s4 s6 t0 t1 t2 t3 t4 t5)) (Nat.ble (Nat.sub 12 s5) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b6 s0 s1 s2 s4 s5 s6 t0 t1 t2 t3 t4 t5)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b6 s0 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5)) (Nat.ble (Nat.sub 12 s1) v)))) modulus)

noncomputable def a7 (s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 y) (Nat.add (Nat.sub 72 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 (Nat.add s3 (Nat.add s4 (Nat.add s5 s6)))))) (Nat.add t0 (Nat.add t1 (Nat.add t2 (Nat.add t3 (Nat.add t4 t5))))))) 1))

noncomputable def b7 (s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 : Nat) : Nat :=
  subr (Nat.add (a7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5) (Nat.add (a7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t5 t6) (Nat.add (a7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t3 t4 t5 t6) (a7 s0 s1 s2 s3 s4 s5 s6 t1 t2 t3 t4 t5 t6))))
    (Nat.mod (Nat.add (a7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t6) (Nat.add (a7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t4 t5 t6) (a7 s0 s1 s2 s3 s4 s5 s6 t0 t2 t3 t4 t5 t6))) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a7 (s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 : Nat) :
    row 7 (tab 6) [s0,s1,s2,s3,s4,s5,s6] [t0,t1,t2,t3,t4,t5] = a7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 := by
  simp only [row, alt7, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b6,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b7 (s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 : Nat) :
    tab 7 [s0,s1,s2,s3,s4,s5,s6] [t0,t1,t2,t3,t4,t5,t6] = b7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6 := by
  rw [tab]
  change alt 7 (fun j => row 7 (tab 6) [s0,s1,s2,s3,s4,s5,s6] ([t0,t1,t2,t3,t4,t5,t6].eraseIdx j)) = _
  rw [alt7]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a7]
  rfl

theorem alt8 (f : Nat → Nat) : alt 8 f =
    subr (Nat.add (f 7) (Nat.add (f 5) (Nat.add (f 3) (f 1))))
    (Nat.mod (Nat.add (f 6) (Nat.add (f 4) (Nat.add (f 2) (f 0)))) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c8 (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s7) v) (b7 s0 s1 s2 s3 s4 s5 s6 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s7) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s5) v) (b7 s0 s1 s2 s3 s4 s6 s7 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s5) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b7 s0 s1 s2 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b7 s0 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s1) v)))))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s6) v) (b7 s0 s1 s2 s3 s4 s5 s7 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s6) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s4) v) (b7 s0 s1 s2 s3 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s4) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b7 s0 s1 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b7 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6)) (Nat.ble (Nat.sub 12 s0) v))))) modulus)

noncomputable def a8 (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 y) (Nat.add (Nat.sub 82 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 (Nat.add s3 (Nat.add s4 (Nat.add s5 (Nat.add s6 s7))))))) (Nat.add t0 (Nat.add t1 (Nat.add t2 (Nat.add t3 (Nat.add t4 (Nat.add t5 t6)))))))) 1))

noncomputable def b8 (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 : Nat) : Nat :=
  subr (Nat.add (a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6) (Nat.add (a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t6 t7) (Nat.add (a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t4 t5 t6 t7) (a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t2 t3 t4 t5 t6 t7))))
    (Nat.mod (Nat.add (a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t7) (Nat.add (a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t5 t6 t7) (Nat.add (a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t3 t4 t5 t6 t7) (a8 s0 s1 s2 s3 s4 s5 s6 s7 t1 t2 t3 t4 t5 t6 t7)))) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a8 (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 : Nat) :
    row 8 (tab 7) [s0,s1,s2,s3,s4,s5,s6,s7] [t0,t1,t2,t3,t4,t5,t6] = a8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 := by
  simp only [row, alt8, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b7,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b8 (s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 : Nat) :
    tab 8 [s0,s1,s2,s3,s4,s5,s6,s7] [t0,t1,t2,t3,t4,t5,t6,t7] = b8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 := by
  rw [tab]
  change alt 8 (fun j => row 8 (tab 7) [s0,s1,s2,s3,s4,s5,s6,s7] ([t0,t1,t2,t3,t4,t5,t6,t7].eraseIdx j)) = _
  rw [alt8]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a8]
  rfl

theorem alt9 (f : Nat → Nat) : alt 9 f =
    subr (Nat.add (f 8) (Nat.add (f 6) (Nat.add (f 4) (Nat.add (f 2) (f 0)))))
    (Nat.mod (Nat.add (f 7) (Nat.add (f 5) (Nat.add (f 3) (f 1)))) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s8) v) (b8 s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s8) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s6) v) (b8 s0 s1 s2 s3 s4 s5 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s6) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s4) v) (b8 s0 s1 s2 s3 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s4) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b8 s0 s1 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b8 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s0) v))))))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s7) v) (b8 s0 s1 s2 s3 s4 s5 s6 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s7) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s5) v) (b8 s0 s1 s2 s3 s4 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s5) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b8 s0 s1 s2 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b8 s0 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7)) (Nat.ble (Nat.sub 12 s1) v))))) modulus)

noncomputable def a9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 y) (Nat.add (Nat.sub 92 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 (Nat.add s3 (Nat.add s4 (Nat.add s5 (Nat.add s6 (Nat.add s7 s8)))))))) (Nat.add t0 (Nat.add t1 (Nat.add t2 (Nat.add t3 (Nat.add t4 (Nat.add t5 (Nat.add t6 t7))))))))) 1))

noncomputable def b9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 t8 : Nat) : Nat :=
  subr (Nat.add (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7) (Nat.add (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t7 t8) (Nat.add (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t5 t6 t7 t8) (Nat.add (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t3 t4 t5 t6 t7 t8) (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t1 t2 t3 t4 t5 t6 t7 t8)))))
    (Nat.mod (Nat.add (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t8) (Nat.add (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t6 t7 t8) (Nat.add (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t4 t5 t6 t7 t8) (a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t2 t3 t4 t5 t6 t7 t8)))) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 : Nat) :
    row 9 (tab 8) [s0,s1,s2,s3,s4,s5,s6,s7,s8] [t0,t1,t2,t3,t4,t5,t6,t7] = a9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 := by
  simp only [row, alt9, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b8,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 t8 : Nat) :
    tab 9 [s0,s1,s2,s3,s4,s5,s6,s7,s8] [t0,t1,t2,t3,t4,t5,t6,t7,t8] = b9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 t8 := by
  rw [tab]
  change alt 9 (fun j => row 9 (tab 8) [s0,s1,s2,s3,s4,s5,s6,s7,s8] ([t0,t1,t2,t3,t4,t5,t6,t7,t8].eraseIdx j)) = _
  rw [alt9]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a9]
  rfl

theorem alt10 (f : Nat → Nat) : alt 10 f =
    subr (Nat.add (f 9) (Nat.add (f 7) (Nat.add (f 5) (Nat.add (f 3) (f 1)))))
    (Nat.mod (Nat.add (f 8) (Nat.add (f 6) (Nat.add (f 4) (Nat.add (f 2) (f 0))))) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s9) v) (b9 s0 s1 s2 s3 s4 s5 s6 s7 s8 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s9) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s7) v) (b9 s0 s1 s2 s3 s4 s5 s6 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s7) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s5) v) (b9 s0 s1 s2 s3 s4 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s5) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b9 s0 s1 s2 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b9 s0 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s1) v))))))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s8) v) (b9 s0 s1 s2 s3 s4 s5 s6 s7 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s8) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s6) v) (b9 s0 s1 s2 s3 s4 s5 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s6) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s4) v) (b9 s0 s1 s2 s3 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s4) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b9 s0 s1 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b9 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8)) (Nat.ble (Nat.sub 12 s0) v)))))) modulus)

noncomputable def a10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 y) (Nat.add (Nat.sub 102 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 (Nat.add s3 (Nat.add s4 (Nat.add s5 (Nat.add s6 (Nat.add s7 (Nat.add s8 s9))))))))) (Nat.add t0 (Nat.add t1 (Nat.add t2 (Nat.add t3 (Nat.add t4 (Nat.add t5 (Nat.add t6 (Nat.add t7 t8)))))))))) 1))

noncomputable def b10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) : Nat :=
  subr (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8) (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t8 t9) (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t6 t7 t8 t9) (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t4 t5 t6 t7 t8 t9) (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t2 t3 t4 t5 t6 t7 t8 t9)))))
    (Nat.mod (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t9) (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t7 t8 t9) (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t5 t6 t7 t8 t9) (Nat.add (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t3 t4 t5 t6 t7 t8 t9) (a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t1 t2 t3 t4 t5 t6 t7 t8 t9))))) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 : Nat) :
    row 10 (tab 9) [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9] [t0,t1,t2,t3,t4,t5,t6,t7,t8] = a10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 := by
  simp only [row, alt10, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b9,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b10 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) :
    tab 10 [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9] [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9] = b10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 := by
  rw [tab]
  change alt 10 (fun j => row 10 (tab 9) [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9] ([t0,t1,t2,t3,t4,t5,t6,t7,t8,t9].eraseIdx j)) = _
  rw [alt10]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a10]
  rfl

theorem alt11 (f : Nat → Nat) : alt 11 f =
    subr (Nat.add (f 10) (Nat.add (f 8) (Nat.add (f 6) (Nat.add (f 4) (Nat.add (f 2) (f 0))))))
    (Nat.mod (Nat.add (f 9) (Nat.add (f 7) (Nat.add (f 5) (Nat.add (f 3) (f 1))))) modulus) := by
  apply residue_eq (alt_lt _ _) (subr_lt _ _)
  rw [collect]
  rw [peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, peel_alt, show alt 0 f = 0 from rfl]
  simp only [Nat.add_eq, Nat.cast_add, Nat.cast_zero]
  abel

noncomputable def c11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 v : Nat) : Nat :=
  subr (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s10) v) (b10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s10) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s8) v) (b10 s0 s1 s2 s3 s4 s5 s6 s7 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s8) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s6) v) (b10 s0 s1 s2 s3 s4 s5 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s6) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s4) v) (b10 s0 s1 s2 s3 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s4) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s2) v) (b10 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s2) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s0) v) (b10 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s0) v)))))))
    (Nat.mod (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s9) v) (b10 s0 s1 s2 s3 s4 s5 s6 s7 s8 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s9) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s7) v) (b10 s0 s1 s2 s3 s4 s5 s6 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s7) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s5) v) (b10 s0 s1 s2 s3 s4 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s5) v)) (Nat.add (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s3) v) (b10 s0 s1 s2 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s3) v)) (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (choose (Nat.sub 12 s1) v) (b10 s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9)) (Nat.ble (Nat.sub 12 s1) v)))))) modulus)

noncomputable def a11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0 (fun y _ => c11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 y) (Nat.add (Nat.sub 112 (Nat.add (Nat.add s0 (Nat.add s1 (Nat.add s2 (Nat.add s3 (Nat.add s4 (Nat.add s5 (Nat.add s6 (Nat.add s7 (Nat.add s8 (Nat.add s9 s10)))))))))) (Nat.add t0 (Nat.add t1 (Nat.add t2 (Nat.add t3 (Nat.add t4 (Nat.add t5 (Nat.add t6 (Nat.add t7 (Nat.add t8 t9))))))))))) 1))

noncomputable def b11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : Nat) : Nat :=
  subr (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9) (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t9 t10) (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t7 t8 t9 t10) (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t5 t6 t7 t8 t9 t10) (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t3 t4 t5 t6 t7 t8 t9 t10) (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10))))))
    (Nat.mod (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t10) (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t8 t9 t10) (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t6 t7 t8 t9 t10) (Nat.add (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t4 t5 t6 t7 t8 t9 t10) (a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t2 t3 t4 t5 t6 t7 t8 t9 t10))))) modulus)

set_option maxHeartbeats 1500000 in
theorem eq_a11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat) :
    row 11 (tab 10) [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10] [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9] = a11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 := by
  simp only [row, alt11, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, entry_eq, eq_b10,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

set_option maxHeartbeats 1500000 in
theorem eq_b11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : Nat) :
    tab 11 [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10] [t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10] = b11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 := by
  rw [tab]
  change alt 11 (fun j => row 11 (tab 10) [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10] ([t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10].eraseIdx j)) = _
  rw [alt11]
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, eq_a11]
  rfl

end Rows
end Graham.Calc

namespace Graham.Calc
open Finset Rows

private theorem recover_11 {k : ℕ} (hk : k ≤ 11)
    (s t : List ℕ) (hs : s ⊆ List.range 11) (ht : t ⊆ List.range 11)
    (hsl : s.length = k) (htl : t.length = k)
    (hbal : 0 + s.sum + t.sum = 10*k)
    {c : ℤ} (hc : |c| < (2:ℤ)^1022)
    (hv : (tab k s t : ZMod modulus) = (c : ZMod modulus)) :
    D 11 k s t 0 = c := by
  rw [tab_eq k s t hs ht hsl htl 0 hbal] at hv
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (m := (modulus : ℤ))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hv, sub_self]
  · have hb := D_small_11 (by decide) hk s t hs ht hsl htl
    have hm : (2:ℤ)^1022 + 2^1022 < (modulus : ℤ) := by decide +kernel
    exact lt_trans (lt_of_le_of_lt (abs_sub _ _) (add_lt_add hb hc)) hm

private def diagonalValue : ℕ → ℤ
  | 0 => -11956686789519408558560
  | 1 => -27079105732326119988504
  | 2 => 99561593573984862141320
  | 3 => 143030515885429874356412
  | 4 => 8380737727907729461132
  | 5 => -44106207697188109653480
  | 6 => -15016972391276721557240
  | 7 => -658323364032034764828
  | 8 => 168374809289560693412
  | 9 => 8738695254459049296
  | 10 => 18128730243333160
  | _ => 0

private theorem diagonal_entry (j : ℕ) {s t : List ℕ} {r : ℕ} (h : tab 10 s t = r)
    (hj : j < 11)
    (hs : (List.range 11).eraseIdx (10-j) = s)
    (ht : (List.range 11).eraseIdx j = t)
    (hbal : 0 + s.sum + t.sum = 10*10)
    (hc : |diagonalValue j| < (2 : ℤ)^1022)
    (hr : (r : ZMod modulus) = (diagonalValue j : ZMod modulus)) :
    D 11 10 ((List.range 11).eraseIdx (10-j)) ((List.range 11).eraseIdx j) 0 =
      diagonalValue j := by
  refine recover_11 (by decide) _ _ (fun _ hx => List.mem_of_mem_eraseIdx hx)
    (fun _ hx => List.mem_of_mem_eraseIdx hx) ?_ ?_ ?_ hc ?_
  · rw [List.length_eraseIdx, List.length_range, if_pos (by omega)]
  · rw [List.length_eraseIdx, List.length_range, if_pos hj]
  · rwa [hs, ht]
  · rw [hs, ht, h, hr]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem joint_10
    (q0 : a11 0 1 2 3 4 5 6 7 8 9 10 1 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 11956686789519408558560) ∧
      b10 0 1 2 3 4 5 6 7 8 9 1 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 11956686789519408558560))
    (q1 : a11 0 1 2 3 4 5 6 7 8 9 10 0 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 54158211464652239977008) ∧
      b10 0 1 2 3 4 5 6 7 8 10 0 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 27079105732326119988504))
    (q2 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 3 4 5 6 7 8 9 10 = 386980400402688611185320 ∧
      b10 0 1 2 3 4 5 6 7 9 10 0 1 3 4 5 6 7 8 9 10 = 99561593573984862141320)
    (q3 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 4 5 6 7 8 9 10 = 931700506533611481186648 ∧
      b10 0 1 2 3 4 5 6 8 9 10 0 1 2 4 5 6 7 8 9 10 = 143030515885429874356412)
    (q4 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 5 6 7 8 9 10 = (Nat.sub modulus 247579576045663571037896) ∧
      b10 0 1 2 3 4 5 7 8 9 10 0 1 2 3 5 6 7 8 9 10 = 8380737727907729461132)
    (q5 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 6 7 8 9 10 = (Nat.sub modulus 1526869074086360369254800) ∧
      b10 0 1 2 3 4 6 7 8 9 10 0 1 2 3 4 6 7 8 9 10 = (Nat.sub modulus 44106207697188109653480))
    (q6 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 7 8 9 10 = (Nat.sub modulus 814750594483047111931824) ∧
      b10 0 1 2 3 5 6 7 8 9 10 0 1 2 3 4 5 7 8 9 10 = (Nat.sub modulus 15016972391276721557240))
    (q7 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 8 9 10 = 114285187233288915696744 ∧
      b10 0 1 2 4 5 6 7 8 9 10 0 1 2 3 4 5 6 8 9 10 = (Nat.sub modulus 658323364032034764828))
    (q8 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 9 10 = 160577159618859206406040 ∧
      b10 0 1 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 9 10 = 168374809289560693412)
    (q9 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 10 = 26329188225363522316896 ∧
      b10 0 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 10 = 8738695254459049296)
    (q10 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 9 = (Nat.sub modulus 13789736147690168952) ∧
      b10 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 9 = 18128730243333160)
    : joint 10 = 24 := by
  have hfirst : firstD 10 = -18030683474081274074352 := by
    change D 11 11 (List.range 11) (List.range 11) 0 = _
    refine recover_11 (by decide) _ _ (fun _ h => h) (fun _ h => h)
      List.length_range List.length_range (by decide) (by decide +kernel) ?_
    rw [show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] from rfl, eq_b11]
    unfold b11
    rw [q0.1, q1.1, q2.1, q3.1, q4.1, q5.1, q6.1, q7.1, q8.1, q9.1, q10.1]
    decide +kernel
  have hd : ∀ j ∈ range 11,
      D 11 10 ((List.range 11).eraseIdx (10-j)) ((List.range 11).eraseIdx j) 0 =
        diagonalValue j := by
    intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact diagonal_entry 0 ((eq_b10 0 1 2 3 4 5 6 7 8 9 1 2 3 4 5 6 7 8 9 10).trans q0.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 1 ((eq_b10 0 1 2 3 4 5 6 7 8 10 0 2 3 4 5 6 7 8 9 10).trans q1.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 2 ((eq_b10 0 1 2 3 4 5 6 7 9 10 0 1 3 4 5 6 7 8 9 10).trans q2.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 3 ((eq_b10 0 1 2 3 4 5 6 8 9 10 0 1 2 4 5 6 7 8 9 10).trans q3.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 4 ((eq_b10 0 1 2 3 4 5 7 8 9 10 0 1 2 3 5 6 7 8 9 10).trans q4.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 5 ((eq_b10 0 1 2 3 4 6 7 8 9 10 0 1 2 3 4 6 7 8 9 10).trans q5.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 6 ((eq_b10 0 1 2 3 5 6 7 8 9 10 0 1 2 3 4 5 7 8 9 10).trans q6.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 7 ((eq_b10 0 1 2 4 5 6 7 8 9 10 0 1 2 3 4 5 6 8 9 10).trans q7.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 8 ((eq_b10 0 1 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 9 10).trans q8.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 9 ((eq_b10 0 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 10).trans q9.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    · exact diagonal_entry 10 ((eq_b10 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 9).trans q10.2)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hsecond : secondD 10 = 9941447271978196514328 := by
    rw [second_diagonal]
    refine Eq.trans (sum_congr rfl fun j hj =>
      congrArg (fun x : ℤ => (-1:ℤ)^j*x) (hd j hj)) ?_
    simp only [sum_range_succ, sum_range_zero]
    decide +kernel
  rw [joint, hfirst, hsecond]
  decide +kernel

end Graham.Calc

namespace Graham.Calc
open Rows

/-! Each independent pair of entries is checked by reduction in the kernel. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verified_gcd : joint 10 = 24 := by
  have q0 : a11 0 1 2 3 4 5 6 7 8 9 10 1 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 11956686789519408558560) ∧
      b10 0 1 2 3 4 5 6 7 8 9 1 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 11956686789519408558560) := by decide +kernel
  have q1 : a11 0 1 2 3 4 5 6 7 8 9 10 0 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 54158211464652239977008) ∧
      b10 0 1 2 3 4 5 6 7 8 10 0 2 3 4 5 6 7 8 9 10 = (Nat.sub modulus 27079105732326119988504) := by decide +kernel
  have q2 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 3 4 5 6 7 8 9 10 = 386980400402688611185320 ∧
      b10 0 1 2 3 4 5 6 7 9 10 0 1 3 4 5 6 7 8 9 10 = 99561593573984862141320 := by decide +kernel
  have q3 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 4 5 6 7 8 9 10 = 931700506533611481186648 ∧
      b10 0 1 2 3 4 5 6 8 9 10 0 1 2 4 5 6 7 8 9 10 = 143030515885429874356412 := by decide +kernel
  have q4 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 5 6 7 8 9 10 = (Nat.sub modulus 247579576045663571037896) ∧
      b10 0 1 2 3 4 5 7 8 9 10 0 1 2 3 5 6 7 8 9 10 = 8380737727907729461132 := by decide +kernel
  have q5 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 6 7 8 9 10 = (Nat.sub modulus 1526869074086360369254800) ∧
      b10 0 1 2 3 4 6 7 8 9 10 0 1 2 3 4 6 7 8 9 10 = (Nat.sub modulus 44106207697188109653480) := by decide +kernel
  have q6 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 7 8 9 10 = (Nat.sub modulus 814750594483047111931824) ∧
      b10 0 1 2 3 5 6 7 8 9 10 0 1 2 3 4 5 7 8 9 10 = (Nat.sub modulus 15016972391276721557240) := by decide +kernel
  have q7 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 8 9 10 = 114285187233288915696744 ∧
      b10 0 1 2 4 5 6 7 8 9 10 0 1 2 3 4 5 6 8 9 10 = (Nat.sub modulus 658323364032034764828) := by decide +kernel
  have q8 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 9 10 = 160577159618859206406040 ∧
      b10 0 1 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 9 10 = 168374809289560693412 := by decide +kernel
  have q9 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 10 = 26329188225363522316896 ∧
      b10 0 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 10 = 8738695254459049296 := by decide +kernel
  have q10 : a11 0 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 9 = (Nat.sub modulus 13789736147690168952) ∧
      b10 1 2 3 4 5 6 7 8 9 10 0 1 2 3 4 5 6 7 8 9 = 18128730243333160 := by decide +kernel
  exact joint_10 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10

end Graham.Calc

theorem Graham.Calc.thirteen {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hc : A.card = 13) (h0 : 0 ∉ A) : Graham.Good A := by
  by_contra hb
  have hd := Graham.Calc.bad_joint (k := 10) hc h0 hb
  rw [Graham.Calc.verified_gcd] at hd
  have hp := Fact.out (p := p.Prime)
  have he : p ≤ 4 := (hp.dvd_factorial (n := 4)).mp hd
  have hcard := Finset.card_le_univ A
  rw [ZMod.card, hc] at hcard
  omega

theorem OMA.solution : OMA.R_erdos_475_R1_H2_R1.H1 := by
  intro p hp A k hc _ h0 _ _ _ _ _ _ _ _ _
  exact Graham.Calc.thirteen hc h0
