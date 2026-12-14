import OMAReductions.R_mo_209236_R1

-- Credit: @alan008
/-!
We do not need a density theorem. A finite sequence of two-point averages
extracts the constant term of any given trigonometric polynomial. Apply
this to the wave times a product of nonnegative Fejer kernels, each centered
at a minimum of the corresponding summand.
-/
namespace PlaneMean
open Real Finset
noncomputable section

abbrev P := ℝ × ℝ
variable {N : ℕ} {θ : Fin N → ℝ}

def phase (θ : Fin N → ℝ) (z : Fin N → ℤ) (x : P) : ℝ :=
  (∑ i, (z i : ℝ) * cos (θ i)) * x.1 + (∑ i, (z i : ℝ) * sin (θ i)) * x.2

-- The set s records the coordinates allowed in the spectrum.
inductive Trig (θ : Fin N → ℝ) (s : Finset (Fin N)) : (P → ℝ) → ℝ → Prop
  | const (a : ℝ) : Trig θ s (fun _ => a) a
  | mode (z : Fin N → ℤ) (hz : z ≠ 0) (hs : ∀ i, i ∉ s → z i = 0) (b : ℝ) :
      Trig θ s (fun x => cos (phase θ z x + b)) 0
  | plus {f g a b} : Trig θ s f a → Trig θ s g b → Trig θ s (fun x => f x + g x) (a + b)
  | scale (r : ℝ) {f a} : Trig θ s f a → Trig θ s (fun x => r * f x) (r * a)

def avg : List P → (P → ℝ) → P → ℝ
  | [], f, x => f x
  | y :: l, f, x => (avg l f x + avg l f (x + y)) / 2

lemma avg_append (l k : List P) (f : P → ℝ) :
    avg (l ++ k) f = avg l (avg k f) := by
  induction l with
  | nil => rfl
  | cons y l ih => funext x; simp only [List.cons_append, avg, ih]

lemma avg_shift (l : List P) (f : P → ℝ) (y x : P) :
    avg l (fun t => f (t + y)) x = avg l f (x + y) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [avg, ih, add_right_comm x a y]

lemma avg_const (l : List P) (c : ℝ) (x : P) : avg l (fun _ => c) x = c := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [avg, ih, ih]; ring

lemma avg_add (l : List P) (f g : P → ℝ) (x : P) :
    avg l (fun t => f t + g t) x = avg l f x + avg l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [avg, ih]; ring

lemma avg_scale (l : List P) (r : ℝ) (f : P → ℝ) (x : P) :
    avg l (fun t => r * f t) x = r * avg l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [avg, ih]; ring

lemma avg_comm (l k : List P) (f : P → ℝ) (x : P) :
    avg l (avg k f) x = avg k (avg l f) x := by
  induction k generalizing x with
  | nil => rfl
  | cons y k ih =>
    change avg l (fun t => (avg k f t + avg k f (t + y)) / 2) x = _
    simp only [div_eq_inv_mul, avg_scale, avg_add, avg_shift, ih, avg]

variable {s : Finset (Fin N)} {f g : P → ℝ} {a b : ℝ}

def Indep (θ : Fin N → ℝ) : Prop :=
  ¬ ∃ z : Fin N → ℤ, z ≠ 0 ∧
    (∑ i, (z i : ℝ) * cos (θ i)) = 0 ∧ (∑ i, (z i : ℝ) * sin (θ i)) = 0

lemma Trig.extract (h : Trig θ s f a) (hi : Indep θ) :
    ∃ l : List P, ∀ x, avg l f x = a := by
  induction h with
  | const c => exact ⟨[], fun _ => rfl⟩
  | mode z hz _ b =>
    let u := ∑ i, (z i : ℝ) * cos (θ i)
    let v := ∑ i, (z i : ℝ) * sin (θ i)
    have shift : ∃ y : P, u * y.1 + v * y.2 = π := by
      by_cases hu : u = 0
      · have hv : v ≠ 0 := fun hv => hi ⟨z, hz, hu, hv⟩
        exact ⟨(0, π / v), by simp [mul_div_cancel₀ _ hv]⟩
      · exact ⟨(π / u, 0), by simp [mul_div_cancel₀ _ hu]⟩
    obtain ⟨y, hy⟩ := shift
    refine ⟨[y], fun x => ?_⟩
    have e : phase θ z (x + y) + b = phase θ z x + b + π := by
      change u * (x.1 + y.1) + v * (x.2 + y.2) + b = u * x.1 + v * x.2 + b + π
      rw [← hy]; ring
    simp [avg, e, Real.cos_add_pi]
  | plus hf hg ih ig =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨k, hk⟩ := ig
    refine ⟨l ++ k, fun x => ?_⟩
    rw [avg_add, avg_append, avg_append, avg_comm l k, funext hl, funext hk,
      avg_const, avg_const]
  | scale r hf ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l, fun x => by rw [avg_scale, hl]⟩

lemma Trig.nonneg (h : Trig θ s f a) (hi : Indep θ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ a := by
  obtain ⟨l, hl⟩ := h.extract hi
  suffices hh : ∀ k : List P, ∀ x, 0 ≤ avg k f x by rw [← hl 0]; exact hh _ _
  intro k
  induction k with
  | nil => exact hf
  | cons y k ih => exact fun x => div_nonneg (add_nonneg (ih x) (ih (x + y))) (by norm_num)

lemma Trig.mono {t : Finset (Fin N)} (h : Trig θ s f a) (hst : s ⊆ t) : Trig θ t f a := by
  induction h with
  | const c => exact .const c
  | mode z hz hs b => exact .mode z hz (fun i hi => hs i (mt (@hst i) hi)) b
  | plus _ _ ih ig => exact .plus ih ig
  | scale r _ ih => exact .scale r ih

lemma Trig.twist {t : Finset (Fin N)} (h : Trig θ s f a)
    (hd : Disjoint s t) (w : Fin N → ℤ) (hw : w ≠ 0) (ht : ∀ i, i ∉ t → w i = 0)
    (p : ℝ) : Trig θ (s ∪ t) (fun x => f x * cos (phase θ w x + p)) 0 := by
  induction h with
  | const c =>
    simpa only [mul_zero] using Trig.scale c (Trig.mode (θ := θ) (s := t) w hw ht p
      |>.mono (subset_union_right (s₁ := s)))
  | plus hf hg ih ig => simpa only [add_mul, add_zero] using ih.plus ig
  | scale r hf ih => simpa only [mul_assoc, mul_zero] using ih.scale r
  | mode z hz hs b =>
    have nz : ∀ v : Fin N → ℤ, (∀ i, i ∈ s → v i = z i) → v ≠ 0 := by
      intro v hv h0
      apply hz
      ext i
      by_cases h : i ∈ s
      · rw [← hv i h, h0]
      · exact hs i h
    have hu : ∀ i, i ∉ s ∪ t → z i = 0 ∧ w i = 0 :=
      fun i hi => ⟨hs i (fun h => hi (mem_union_left _ h)),
        ht i (fun h => hi (mem_union_right _ h))⟩
    have h0 : ∀ i ∈ s, w i = 0 := fun i h => ht i (fun k => disjoint_left.mp hd h k)
    have plus := Trig.mode (θ := θ) (s := s ∪ t) (z + w)
      (nz _ (fun i h => by simp [h0 i h]))
      (fun i h => by simp [(hu i h).1, (hu i h).2]) (b + p)
    have minus := Trig.mode (θ := θ) (s := s ∪ t) (z - w)
      (nz _ (fun i h => by simp [h0 i h]))
      (fun i h => by simp [(hu i h).1, (hu i h).2]) (b - p)
    have eq : (fun x => cos (phase θ z x + b) * cos (phase θ w x + p)) =
        fun x => (1 / 2 : ℝ) * (cos (phase θ (z + w) x + (b + p)) +
          cos (phase θ (z - w) x + (b - p))) := by
      funext x
      have ep : phase θ (z + w) x + (b + p) = (phase θ z x + b) + (phase θ w x + p) := by
        simp only [phase, Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib]; ring
      have em : phase θ (z - w) x + (b - p) = (phase θ z x + b) - (phase θ w x + p) := by
        simp only [phase, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]; ring
      rw [ep, em, cos_add (phase θ z x + b), cos_sub]; ring
    rw [eq]
    simpa only [add_zero, mul_zero] using (plus.plus minus).scale (1 / 2)

lemma Trig.mul {t : Finset (Fin N)} (hf : Trig θ s f a) (hg : Trig θ t g b)
    (hd : Disjoint s t) : Trig θ (s ∪ t) (fun x => f x * g x) (a * b) := by
  induction hg with
  | const c =>
    simpa only [mul_comm c] using (hf.mono (show s ⊆ s ∪ t from subset_union_left)).scale c
  | mode z hz hs p => rw [mul_zero]; exact hf.twist hd z hz hs p
  | plus _ _ ih ig => simpa only [mul_add] using ih.plus ig
  | scale r _ ih => simpa only [mul_left_comm r] using ih.scale r

def dirichlet (j : ℕ) (u : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ range j, cos (((k : ℝ) + 1) * u)

def kernel (n : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range n, dirichlet j u

lemma dirichlet_gap (j : ℕ) (u : ℝ) :
    (1 - cos u) * dirichlet j u = cos (j * u) - cos (((j : ℝ) + 1) * u) := by
  induction j with
  | zero => simp [dirichlet]
  | succ j ih =>
    have h : dirichlet (j+1) u = dirichlet j u + 2 * cos (((j : ℝ) + 1) * u) := by
      unfold dirichlet
      rw [sum_range_succ]; ring
    rw [h, mul_add, ih, Nat.cast_succ]
    have e : cos ((j : ℝ) * u) + cos (((j : ℝ) + 1 + 1) * u) =
        2 * cos (((j : ℝ) + 1) * u) * cos u := by
      conv_lhs =>
        lhs
        rw [show (j : ℝ) * u = ((j : ℝ) + 1) * u - u by ring]
      rw [show ((j : ℝ) + 1 + 1) * u = ((j : ℝ) + 1) * u + u by ring, cos_sub, cos_add]
      ring
    linarith

lemma kernel_gap (n : ℕ) (u : ℝ) :
    (1 - cos u) * kernel n u = 1 - cos (n * u) := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    unfold kernel at *
    rw [sum_range_succ, mul_add, ih, dirichlet_gap, Nat.cast_succ]; ring

lemma kernel_nonneg (n : ℕ) (u : ℝ) : 0 ≤ kernel n u := by
  rcases (cos_le_one u).eq_or_lt with h | h
  · have hs : sin u = 0 := by nlinarith [sin_sq_add_cos_sq u]
    have hu : ∀ k : ℕ, cos (k * u) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, cos_add, ih, h, hs]; ring
    apply sum_nonneg
    intro j _
    apply add_nonneg zero_le_one
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro k _
    rw [← Nat.cast_succ, hu]; exact zero_le_one
  · exact nonneg_of_mul_nonneg_right (by rw [kernel_gap]; exact sub_nonneg.mpr (cos_le_one _))
      (sub_pos.mpr h)

def arg (θ ψ : Fin N → ℝ) (i : Fin N) (x : P) : ℝ :=
  cos (θ i) * x.1 + sin (θ i) * x.2 + ψ i

lemma single_mode (θ ψ : Fin N → ℝ) (i : Fin N) (m : ℕ) (hm : 0 < m) :
    Trig θ {i} (fun x => cos (m * arg θ ψ i x)) 0 := by
  let z : Fin N → ℤ := fun j => if i = j then m else 0
  have hn : z ≠ 0 := by
    intro e
    have := congrFun e i
    simp [z, hm.ne'] at this
  have hs : ∀ j, j ∉ ({i} : Finset (Fin N)) → z j = 0 := by
    intro j hj
    simp only [mem_singleton] at hj
    simp [z, Ne.symm hj]
  have e : (fun x => cos (m * arg θ ψ i x)) =
      (fun x => cos (phase θ z x + m * ψ i)) := by
    funext x
    congr 1
    simp [phase, z, arg, ite_mul]
    ring
  rw [e]
  exact .mode z hn hs _

lemma sum_trig {ι : Type} (t : Finset ι) (F : ι → P → ℝ) (A : ι → ℝ)
    (h : ∀ i, Trig θ s (F i) (A i)) :
    Trig θ s (fun x => ∑ i ∈ t, F i x) (∑ i ∈ t, A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (Trig.const (θ := θ) (s := s) 0)
  | @insert i t hi ih => simp only [sum_insert hi]; exact (h i).plus ih

lemma single_kernel (θ ψ : Fin N → ℝ) (i : Fin N) (n : ℕ) :
    Trig θ {i} (fun x => kernel n (arg θ ψ i x)) n := by
  have aux (j : ℕ) : Trig θ {i} (fun x => dirichlet j (arg θ ψ i x)) 1 := by
    have h := sum_trig (range j) _ _ (fun k => single_mode θ ψ i (k+1) (Nat.succ_pos k))
    simpa [dirichlet] using (Trig.const 1).plus (h.scale 2)
  simpa [kernel] using sum_trig (range n) _ _ aux

def weight (θ ψ : Fin N → ℝ) (s : Finset (Fin N)) (n : ℕ) (x : P) : ℝ :=
  ∏ i ∈ s, kernel n (arg θ ψ i x)

def gap (θ ψ w : Fin N → ℝ) (s : Finset (Fin N)) (x : P) : ℝ :=
  ∑ i ∈ s, w i * (1 - cos (arg θ ψ i x))

-- The first mean is the mass. Multiplying the weighted gap by n avoids
-- dividing by this mass, including for the empty product.
lemma product_mean (θ ψ w : Fin N → ℝ) (n : ℕ) (hn : 0 < n) (s : Finset (Fin N)) :
    Trig θ s (weight θ ψ s n) ((n : ℝ) ^ s.card) ∧
    Trig θ s (fun x => n * gap θ ψ w s x * weight θ ψ s n x)
      ((∑ i ∈ s, w i) * (n : ℝ) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · have hw : weight θ ψ ∅ n = fun _ => 1 := by funext x; simp [weight]
      rw [hw, card_empty, pow_zero]
      exact .const 1
    · simpa [gap] using (Trig.const (θ := θ) (s := ∅) 0)
  | @insert i s hi ih =>
    have hd : Disjoint ({i} : Finset (Fin N)) s := disjoint_singleton_left.mpr hi
    have hk := single_kernel θ ψ i n
    have he : Trig θ {i} (fun x => 1 - cos (n * arg θ ψ i x)) 1 := by
      simpa only [neg_one_mul, mul_zero, add_zero, sub_eq_add_neg] using
        (Trig.const 1).plus ((single_mode θ ψ i n hn).scale (-1))
    have hw : weight θ ψ (insert i s) n =
        fun x => kernel n (arg θ ψ i x) * weight θ ψ s n x := by
      funext x
      exact prod_insert hi
    rw [hw, card_insert_of_notMem hi, pow_succ', sum_insert hi]
    constructor
    · simpa only [singleton_union] using hk.mul ih.1 hd
    · have h := (((he.scale ((n : ℝ) * w i)).mul ih.1 hd).plus (hk.mul ih.2 hd))
      rw [singleton_union] at h
      have e : (fun x => (n : ℝ) * gap θ ψ w (insert i s) x *
            (kernel n (arg θ ψ i x) * weight θ ψ s n x)) =
          fun x => (n * w i * (1 - cos (n * arg θ ψ i x))) * weight θ ψ s n x +
            kernel n (arg θ ψ i x) * (n * gap θ ψ w s x * weight θ ψ s n x) := by
        funext x
        unfold gap
        rw [sum_insert hi, ← kernel_gap]
        ring
      rw [e]
      convert h using 1
      ring

-- Every uniform lower bound d on the gap satisfies n*d ≤ ∑ w for all n > 0.
lemma force_gap (θ ψ w : Fin N → ℝ) (hi : Indep θ) (d : ℝ)
    (hd : ∀ x, d ≤ gap θ ψ w univ x) : d ≤ 0 := by
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt ((∑ i, w i) / d)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have strict : (∑ i, w i) < (n : ℝ) * d := by
    apply (div_lt_iff₀ h).mp
    exact hm.trans (by exact_mod_cast Nat.lt_succ_self m)
  obtain ⟨hk, hg⟩ := product_mean θ ψ w n hn univ
  have he := hg.plus (hk.scale (-(n * d)))
  have hb := he.nonneg hi (by
    intro x
    have hw : 0 ≤ weight θ ψ univ n x := prod_nonneg fun _ _ => kernel_nonneg _ _
    have hh := mul_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr (hd x))) hw
    linarith)
  have hc := mul_neg_of_neg_of_pos (sub_neg.mpr strict)
    (pow_pos hn' (univ : Finset (Fin N)).card)
  linarith

end
end PlaneMean

open PlaneMean OMA.S_mo_209236 Real Finset

theorem OMA.solution : OMA.R_mo_209236_R1.H1 := by
  intro N a θ φ hi
  let ψ := fun i => if a i < 0 then φ i else φ i + π
  let w := fun i => |a i|
  have eq (x : P) : wave a θ φ x + (∑ i, w i) = gap θ ψ w univ x := by
    unfold wave gap
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [w, arg, ψ]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h), ← add_assoc, Real.cos_add_pi]; ring
  have lower : -(∑ i, w i) ∈ lowerBounds (Set.range (wave a θ φ)) := by
    rintro _ ⟨x, rfl⟩
    have hg : 0 ≤ gap θ ψ w univ x :=
      sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (cos_le_one _))
    linarith [eq x]
  apply le_antisymm
  · have h := force_gap θ ψ w hi (bottom a θ φ + ∑ i, w i) (by
      intro x
      rw [← eq x]
      exact add_le_add_left (csInf_le ⟨_, lower⟩ (Set.mem_range_self x)) _)
    change bottom a θ φ ≤ -(∑ i, w i)
    linarith
  · exact le_csInf (Set.range_nonempty _) lower
