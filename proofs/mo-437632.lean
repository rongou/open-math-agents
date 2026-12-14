import OMAStatements.S_mo_437632

open scoped NNReal
open CategoryTheory CategoryTheory.Limits

namespace OMA.Helper
open OMA.S_mo_437632

lemma dist_le_iff {d : ℕ} (x y : Orthant d) (R : ℝ) (hR : 0 ≤ R) :
    dist x y ≤ R ↔ ∀ i, |(x i : ℝ) - y i| ≤ R := by
  rw [dist_pi_le_iff hR]; simp [NNReal.dist_eq]

lemma floor_diff {a b : ℝ≥0} {N : ℕ} (h : |(a : ℝ) - b| ≤ N) :
    ((⌊(a:ℝ)⌋₊ : ℤ) - ⌊(b:ℝ)⌋₊) ∈ Finset.Icc (-(N+1 : ℤ)) (N+1) := by
  have h1 := Nat.floor_le a.coe_nonneg
  have h2 := Nat.lt_floor_add_one (a:ℝ)
  have h3 := Nat.floor_le b.coe_nonneg
  have h4 := Nat.lt_floor_add_one (b:ℝ)
  rw [abs_le] at h
  rw [Finset.mem_Icc]
  constructor
  · have : ((-(N+1:ℤ) : ℤ) : ℝ) < (((⌊(a:ℝ)⌋₊ : ℤ) - ⌊(b:ℝ)⌋₊ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le
  · have : (((⌊(a:ℝ)⌋₊ : ℤ) - ⌊(b:ℝ)⌋₊ : ℤ) : ℝ) < ((N+1:ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le

lemma packing_bound {d : ℕ} (S : Orthant d → Prop) (x : Orthant d) (N : ℕ)
    (hS : ∀ y, S y → dist y x ≤ N) (k : ℕ) (hk : Packing S k) : k ≤ (2*N+3)^d := by
  obtain ⟨a, ha, hne⟩ := hk
  let T : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N+1 : ℤ)) (N+1))
  let φ : Fin k → (Fin d → ℤ) := fun j i => (cell (a j) i : ℤ) - cell x i
  have hT : T.card = (2*N+3)^d := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    omega
  have hφ : ∀ j ∈ (Finset.univ : Finset (Fin k)), φ j ∈ T := by
    intro j _
    simp only [T, Fintype.mem_piFinset]
    intro i
    exact floor_diff ((dist_le_iff _ _ _ (by positivity)).1 (hS _ (ha j)) i)
  have hinj : Set.InjOn φ (Finset.univ : Finset (Fin k)) := by
    intro i _ j _ hij
    by_contra hne'
    apply hne i j hne'
    funext l
    have := congrFun hij l
    simp only [φ] at this
    exact_mod_cast (sub_left_inj.1 this)
  have := Finset.card_le_card_of_injOn φ hφ hinj
  simpa [hT] using this

lemma gauge_dist {d : ℕ} (x y : Orthant d) (h : gauge x y) : dist x y ≤ 1 := by
  rw [dist_le_iff _ _ _ (by norm_num)]
  intro i
  have := congrFun h i
  simp only [cell] at this
  have h1 := Nat.floor_le (x i).coe_nonneg
  have h2 := Nat.lt_floor_add_one ((x i):ℝ)
  have h3 := Nat.floor_le (y i).coe_nonneg
  have h4 := Nat.lt_floor_add_one ((y i):ℝ)
  rw [this] at h1 h2
  rw [abs_le]; constructor <;> linarith

lemma uniformGauge (d : ℕ) : UniformGauge d := by
  refine ⟨⟨1, fun x y h => by simpa using gauge_dist x y h⟩, fun F ⟨R, hR⟩ =>
    ⟨(2*(⌈(R:ℝ)⌉₊ + 1)+3)^d, fun x k => ⟨fun hk => ?_, fun hk => ?_⟩⟩⟩
  · apply packing_bound _ x _ _ k hk
    rintro y ⟨z, hxz, hzy⟩
    have h1 := gauge_dist x z hxz
    have h2 := hR z y hzy
    have h3 := Nat.le_ceil (R:ℝ)
    have := dist_triangle y z x
    rw [dist_comm y z, dist_comm z x] at this
    push_cast
    linarith
  · apply packing_bound _ x _ _ k hk
    rintro y ⟨z, hxz, hzy⟩
    have h1 := gauge_dist x z hxz
    have h2 := hR y z hzy
    have h3 := Nat.le_ceil (R:ℝ)
    have := dist_triangle y z x
    rw [dist_comm z x] at this
    push_cast
    linarith

lemma walk_dist {X : Type*} [PseudoMetricSpace X] (F : X → X → Prop) (R : ℝ≥0)
    (hF : ∀ x y, F x y → dist x y ≤ R) (x : X) : ∀ n y, Walk F n x y → dist y x ≤ n * R
  | 0, y, h => by simp only [Walk] at h; simp [h]
  | n+1, y, h => by
    obtain ⟨z, hz, hzy⟩ := h
    have h1 := walk_dist F R hF x n z hz
    have h2 := hF z y hzy
    have h3 := dist_triangle y z x
    rw [dist_comm y z] at h3
    push_cast
    linarith

def F1 (d : ℕ) : Orthant d → Orthant d → Prop := fun a b => dist a b ≤ 1

lemma walk_cube (d : ℕ) : ∀ n (y : Orthant d), Walk (F1 d) n 0 y ↔ ∀ i, y i ≤ n
  | 0, y => by simp [Walk, funext_iff]
  | n+1, y => by
    constructor
    · rintro ⟨z, hz, hzy⟩ i
      have h1 := (walk_cube d n z).1 hz i
      have h2 := (dist_le_iff _ _ _ (by norm_num)).1 (show dist z y ≤ ((1:ℝ≥0):ℝ) by
        simpa [F1] using hzy) i
      rw [abs_le] at h2
      have h1' : ((z i : ℝ)) ≤ n := by exact_mod_cast h1
      have : (y i : ℝ) ≤ (n:ℝ) + 1 := by push_cast at h2; linarith
      exact_mod_cast this
    · intro hy
      refine ⟨fun i => y i - 1, (walk_cube d n _).2 fun i => ?_, ?_⟩
      · rw [tsub_le_iff_right]; exact_mod_cast hy i
      · show dist _ _ ≤ 1
        rw [dist_le_iff _ _ _ (by norm_num)]
        intro i
        simp only [NNReal.coe_sub_def, NNReal.coe_one]
        have := (y i).coe_nonneg
        rw [abs_le]; constructor
        · have := le_max_left ((y i : ℝ) - 1) 0; linarith
        · have : max ((y i : ℝ) - 1) 0 ≤ y i + 1 := max_le (by linarith) (by linarith)
          linarith

lemma packing_zero {d : ℕ} (S : Orthant d → Prop) : Packing S 0 :=
  ⟨Fin.elim0, fun j => j.elim0, fun i => i.elim0⟩

lemma cap_cube (d n : ℕ) : Capacity (fun y : Orthant d => ∀ i, y i ≤ (n:ℝ≥0)) ((n+1)^d) := by
  constructor
  · refine ⟨fun j i => ((finFunctionFinEquiv.symm j i : ℕ) : ℝ≥0), fun j i => ?_, fun i j hij h => ?_⟩
    · show ((finFunctionFinEquiv.symm j i : ℕ) : ℝ≥0) ≤ n
      exact_mod_cast Nat.lt_succ_iff.mp (Fin.is_lt _)
    · apply hij
      apply finFunctionFinEquiv.symm.injective
      funext l
      have := congrFun h l
      simp [cell] at this
      exact Fin.ext this
  · rintro k ⟨a, ha, hne⟩
    let T : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ => Finset.range (n+1))
    have hφ : ∀ j ∈ (Finset.univ : Finset (Fin k)), cell (a j) ∈ T := by
      intro j _
      simp only [T, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have : ⌊((a j i : ℝ))⌋₊ ≤ n := Nat.floor_le_of_le (by exact_mod_cast ha j i)
      simp only [cell]; omega
    have hinj : Set.InjOn (fun j => cell (a j)) (Finset.univ : Finset (Fin k)) := by
      intro i _ j _ hij
      by_contra hne'
      exact hne i j hne' hij
    have := Finset.card_le_card_of_injOn _ hφ hinj
    simpa [T] using this

lemma cap_exists {d : ℕ} (S : Orthant d → Prop) (x : Orthant d) (N : ℕ)
    (hS : ∀ y, S y → dist y x ≤ N) : ∃ m, Capacity S m ∧ m ≤ (2*N+3)^d := by
  have hb : BddAbove {k | Packing S k} := ⟨_, fun k hk => packing_bound S x N hS k hk⟩
  have hmem := Nat.sSup_mem ⟨0, packing_zero S⟩ hb
  exact ⟨_, ⟨hmem, fun k hk => le_csSup hb hk⟩, packing_bound S x N hS _ hmem⟩

lemma growth (d : ℕ) : GrowthType d (fun n => (n+1)^d) := by
  constructor
  · refine ⟨F1 d, ⟨1, fun x y h => by simpa [F1] using h⟩, 0, fun n => ?_⟩
    have : Walk (F1 d) n 0 = fun y => ∀ i, y i ≤ (n:ℝ≥0) :=
      funext fun y => propext (walk_cube d n y)
    rw [this]; exact cap_cube d n
  · rintro F ⟨R, hR⟩ x
    have key : ∀ n, ∃ m, Capacity (Walk F n x) m ∧ m ≤ (2*(n*⌈(R:ℝ)⌉₊)+3)^d := by
      intro n
      apply cap_exists _ x
      intro y hy
      have := walk_dist F R hR x n y hy
      have h3 := Nat.le_ceil (R:ℝ)
      push_cast
      calc dist y x ≤ n * R := this
        _ ≤ n * ⌈(R:ℝ)⌉₊ := by gcongr
    choose f hf1 hf2 using key
    refine ⟨f, hf1, 2*⌈(R:ℝ)⌉₊+3, by omega, fun n => ?_⟩
    calc f n ≤ (2*(n*⌈(R:ℝ)⌉₊)+3)^d := hf2 n
      _ ≤ ((2*⌈(R:ℝ)⌉₊+3)*n + (2*⌈(R:ℝ)⌉₊+3) + 1)^d := by
          apply Nat.pow_le_pow_left; nlinarith
      _ ≤ (2*⌈(R:ℝ)⌉₊+3) * ((2*⌈(R:ℝ)⌉₊+3)*n + (2*⌈(R:ℝ)⌉₊+3) + 1)^d := by
          apply Nat.le_mul_of_pos_left; omega
      _ ≤ _ := Nat.le_add_right _ _

lemma iter_shift {d : ℕ} (x : Orthant d) (n : ℕ) :
    (fun y : Orthant d => fun i => y i + 1)^[n] x = fun i => x i + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; funext i; push_cast; ring

lemma shift_dist {d : ℕ} (c : ℝ≥0) (a b : Orthant d) :
    dist (fun i => a i + c) (fun i => b i + c) ≤ dist a b := by
  rw [dist_le_iff _ _ _ dist_nonneg]
  intro i
  have := (dist_le_iff a b _ dist_nonneg).1 le_rfl i
  push_cast
  simpa using this

lemma flasque (d : ℕ) (hd : 0 < d) : Flasque (0 : Orthant d) := by
  refine ⟨fun y i => y i + 1, ⟨fun R => ⟨R, fun x y h => (shift_dist 1 x y).trans h⟩,
    fun R => ⟨R, fun x h => ?_⟩⟩, ⟨1, fun x => ?_⟩, fun F ⟨R, hR⟩ => ⟨R, ?_⟩, ?_⟩
  · rw [dist_le_iff _ _ _ R.coe_nonneg] at h ⊢
    intro i
    have := h i
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.coe_add, NNReal.coe_one] at this ⊢
    rw [abs_of_nonneg (by positivity)] at this ⊢
    linarith
  · rw [dist_le_iff _ _ _ (by norm_num)]
    intro i
    simp
  · rintro x y ⟨n, a, b, hab, rfl, rfl⟩
    rw [iter_shift, iter_shift]
    exact (shift_dist _ a b).trans (hR a b hab)
  · rintro B ⟨R, hR⟩
    refine ⟨⌈(R:ℝ)⌉₊ + 1, fun x hx => ?_⟩
    have h1 := hR _ hx
    rw [iter_shift, dist_le_iff _ _ _ R.coe_nonneg] at h1
    have h2 := h1 ⟨0, hd⟩
    have h3 := Nat.le_ceil (R:ℝ)
    have h4 := (x ⟨0, hd⟩).coe_nonneg
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.coe_add, NNReal.coe_natCast] at h2
    rw [abs_of_nonneg (by positivity)] at h2
    push_cast at h2
    linarith

lemma motive_zero {C D T : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} T]
    [HasZeroMorphisms T] (P : MotivicPresentation C D T) (X : Type) [MetricSpace X] (o : X)
    (hX : Flasque o) : IsZero (motive P X) := by
  rw [IsZero.iff_id_eq_zero]
  apply (P.stableAdj.homEquiv _ _).injective
  apply (P.reflectAdj.homEquiv _ _).injective
  apply (P.localAt X o hX _).injective
  exact P.emptyInitial.hom_ext _ _

lemma not_dom : ¬ Dominated (fun n => (n + 1)^2) (fun n => n + 1) := by
  rintro ⟨C, hC, h⟩
  have := h ((C+1)^2)
  simp only at this
  nlinarith

lemma dom_self : Dominated (fun n => n + 1) (fun n => n + 1) :=
  ⟨1, le_rfl, fun n => by simp only; omega⟩

lemma coe_sub_min (a b : ℝ≥0) : ((a - min b a : ℝ≥0) : ℝ) = a - min (b:ℝ) a := by
  rw [NNReal.coe_sub (min_le_right _ _), NNReal.coe_min]

lemma sq_le {u v r : ℝ} (_hu : 0 ≤ u) (_hv : 0 ≤ v) (hr : 0 ≤ r) (h : u^2 + v^2 = r^2) :
    u ≤ r ∧ v ≤ r := by
  constructor <;> nlinarith

lemma cyl_dist {X : Type*} [PseudoMetricSpace X] (p : X → ℝ≥0) (z w : Cylinder p) :
    dist z w = max (dist z.1.1 w.1.1) (dist z.1.2 w.1.2) := rfl

lemma homotopy1 : Homotopy (0 : ℝ≥0) 0 id (projection ∘ includeRay) id := by
  refine ⟨fun z => z.1.1, ⟨fun R => ⟨R, fun z w h => ?_⟩, fun R => ⟨R, fun z h => ?_⟩⟩,
    fun x => by simp [firstEnd, projection, includeRay], fun x => rfl⟩
  · rw [cyl_dist] at h
    exact le_trans (le_max_left _ _) h
  · rw [cyl_dist]
    obtain ⟨⟨r, w⟩, hz⟩ := z
    have hz' : (w 0:ℝ)^2 + (w 1)^2 = (r:ℝ)^2 := hz
    have h' : dist r 0 ≤ R := h
    rw [NNReal.dist_eq] at h'
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg r.coe_nonneg] at h'
    have hh := sq_le (w 0).coe_nonneg (w 1).coe_nonneg r.coe_nonneg hz'
    apply max_le
    · simp only [firstEnd]; rw [NNReal.dist_eq]; simpa [abs_of_nonneg r.coe_nonneg] using h'
    · simp only [firstEnd, id]
      rw [dist_le_iff _ _ _ R.coe_nonneg, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_zero, sub_zero]
      rw [abs_of_nonneg (w 0).coe_nonneg, abs_of_nonneg (w 1).coe_nonneg]
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

lemma coarse_proj : Coarse (0 : Orthant 2) 0 projection := by
  refine ⟨fun R => ⟨2*R, fun x y h => ?_⟩, fun R => ⟨R, fun x h => ?_⟩⟩
  · rw [dist_le_iff _ _ _ R.coe_nonneg] at h
    have h0 := abs_le.1 (h 0)
    have h1 := abs_le.1 (h 1)
    rw [NNReal.dist_eq, abs_le]
    simp only [projection, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · rw [NNReal.dist_eq] at h
    simp only [projection, NNReal.coe_add, NNReal.coe_zero, sub_zero] at h
    rw [abs_of_nonneg (by positivity)] at h
    rw [dist_le_iff _ _ _ R.coe_nonneg, Fin.forall_fin_two]
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [abs_of_nonneg (x 0).coe_nonneg, abs_of_nonneg (x 1).coe_nonneg]
    have := (x 0).coe_nonneg
    have := (x 1).coe_nonneg
    constructor <;> linarith

lemma coarse_incl : Coarse (0 : ℝ≥0) 0 includeRay := by
  refine ⟨fun R => ⟨R, fun x y h => ?_⟩, fun R => ⟨R, fun x h => ?_⟩⟩
  · rw [dist_le_iff _ _ _ R.coe_nonneg, Fin.forall_fin_two]
    simp only [includeRay, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [NNReal.dist_eq] at h
    exact ⟨h, by simp⟩
  · have := (dist_le_iff _ _ _ R.coe_nonneg).1 h 0
    rw [NNReal.dist_eq]
    simpa [includeRay] using this

lemma homotopy2 : ∃ H : Cylinder projection → Orthant 2,
      Coarse (firstEnd projection 0) 0 H ∧
      (∀ x, H (firstEnd projection x) = x) ∧
      (∀ x, H (lastEnd projection x) = includeRay (projection x)) ∧
      (∀ (r u v : ℝ≥0) (h : (u : ℝ)^2 + (v : ℝ)^2 = (projection (includeRay r) : ℝ)^2),
        H ⟨(includeRay r, ![u, v]), by simpa using h⟩ = includeRay r) ∧
      (∀ z, projection (H z) = projection z.1.1) := by
  refine ⟨fun z => ![z.1.1 0 + min (z.1.2 1) (z.1.1 1), z.1.1 1 - min (z.1.2 1) (z.1.1 1)],
    ⟨fun R => ⟨2*R, fun z w h => ?_⟩, fun R => ⟨2*R, fun z h => ?_⟩⟩, fun x => ?_, fun x => ?_,
    fun r u v h => ?_, fun z => ?_⟩
  · rw [cyl_dist, max_le_iff, dist_le_iff _ _ _ R.coe_nonneg,
      dist_le_iff _ _ _ R.coe_nonneg] at h
    obtain ⟨⟨x, u⟩, hz⟩ := z
    obtain ⟨⟨x', u'⟩, hw⟩ := w
    obtain ⟨h1, h2⟩ := h
    have hm := (abs_min_sub_min_le_max (u 1:ℝ) (x 1) (u' 1) (x' 1)).trans (max_le (h2 1) (h1 1))
    have a0 := abs_le.1 (h1 0)
    have a1 := abs_le.1 (h1 1)
    have am := abs_le.1 hm
    rw [dist_le_iff _ _ _ (by positivity), Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coe_sub_min, NNReal.coe_add,
      NNReal.coe_min, NNReal.coe_mul, NNReal.coe_ofNat]
    constructor <;> rw [abs_le] <;> constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, am.1, am.2]
  · rw [cyl_dist]
    obtain ⟨⟨x, u⟩, hz⟩ := z
    have hz' : (u 0:ℝ)^2 + (u 1)^2 = ((x 0 + x 1 : ℝ≥0):ℝ)^2 := hz
    rw [dist_le_iff _ _ _ R.coe_nonneg, Fin.forall_fin_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coe_sub_min, NNReal.coe_add,
      NNReal.coe_min, Pi.zero_apply, NNReal.coe_zero, sub_zero] at h
    have hx0 := (x 0).coe_nonneg
    have hx1 := (x 1).coe_nonneg
    have hu1 := (u 1).coe_nonneg
    have hm1 := min_le_right (u 1 : ℝ) (x 1)
    have hm0 : 0 ≤ min (u 1 : ℝ) (x 1) := le_min hu1 hx1
    have b0 := (abs_le.1 h.1).2
    have b1 := (abs_le.1 h.2).2
    have hh := sq_le (u 0).coe_nonneg (u 1).coe_nonneg (x 0 + x 1).coe_nonneg hz'
    push_cast at hh
    apply max_le
    · rw [dist_le_iff _ _ _ (by positivity), Fin.forall_fin_two]
      simp only [firstEnd, Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.coe_mul,
        NNReal.coe_ofNat]
      rw [abs_of_nonneg hx0, abs_of_nonneg hx1]
      constructor <;> linarith
    · rw [dist_le_iff _ _ _ (by positivity), Fin.forall_fin_two]
      simp only [firstEnd, projection, Pi.zero_apply, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, NNReal.coe_zero, sub_zero, NNReal.coe_mul, NNReal.coe_ofNat]
      rw [abs_of_nonneg (u 0).coe_nonneg, abs_of_nonneg hu1]
      constructor <;> linarith [hh.1, hh.2]
  · funext i
    fin_cases i <;> simp [firstEnd]
  · funext i
    fin_cases i <;> simp [lastEnd, includeRay, projection]
  · funext i
    fin_cases i <;> simp [includeRay]
  · simp only [projection, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_assoc, add_tsub_cancel_of_le (min_le_right _ _)]

lemma sqrt_iff (u v r : ℝ≥0) : ((u : ℝ)^2 + (v : ℝ)^2 = (r : ℝ)^2) ↔
    Real.sqrt ((u : ℝ)^2 + (v : ℝ)^2) = (r : ℝ) := by
  constructor
  · intro h; rw [h, Real.sqrt_sq r.coe_nonneg]
  · intro h; rw [← h, Real.sq_sqrt (by positivity)]

end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_437632.main := by
  have g1 : OMA.S_mo_437632.GrowthType 1 (fun n => n + 1) := by simpa using growth 1
  refine ⟨uniformGauge 1, uniformGauge 2, g1, growth 2, not_dom,
    coarse_proj, coarse_incl, sqrt_iff, homotopy1, homotopy2, flasque 1 one_pos, flasque 2 two_pos,
    ⟨IsometryEquiv.funUnique (Fin 1) ℝ≥0, rfl⟩, ?_⟩
  intro C D T _ _ _ _ P
  have h1 := motive_zero P (OMA.S_mo_437632.Orthant 1) 0 (flasque 1 one_pos)
  have h2 := motive_zero P (OMA.S_mo_437632.Orthant 2) 0 (flasque 2 two_pos)
  refine ⟨h1, h2, ⟨h1.iso h2⟩, ?_⟩
  rintro ⟨test, hinv, htest⟩
  have a := htest 1 one_pos _ g1
  have b := htest 2 two_pos _ (growth 2)
  have c := hinv _ _ (h1.iso h2)
  exact not_dom (b.1 (c.1 (a.2 dom_self)))
