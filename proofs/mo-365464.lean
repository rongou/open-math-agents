import OMAStatements.S_mo_365464

namespace InteractiveColoringProof

open OMA.S_mo_365464
open scoped BigOperators Classical

universe u

private noncomputable def q0 {A : Type*} [Fintype A] (μ f : A → ℝ) : ℝ :=
  ∑ i, μ i * f i

private theorem q1 {A : Type*} [Fintype A] {μ : A → ℝ}
    (hμ : μ ∈ stdSimplex ℝ A) (r : ℝ) : q0 μ (fun _ => r) = r := by
  unfold q0
  rw [← Finset.sum_mul, hμ.2, one_mul]

private theorem q2 {A : Type*} [Fintype A] {μ f g : A → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (h : ∀ i, f i ≤ g i) : q0 μ f ≤ q0 μ g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hμ i)

private theorem q3 {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℝ) (b : B → ℝ) (M : A → B → ℝ) :
    q0 a (fun i => q0 b (M i)) = q0 b (fun j => q0 a (fun i => M i j)) := by
  simp only [q0, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def q4 {A : Type*} (i : A) : A → ℝ :=
  fun j => if i = j then 1 else 0

private theorem q5 {A : Type*} [Fintype A] (i : A) :
    q4 i ∈ stdSimplex ℝ A := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold q4
    split <;> norm_num
  · exact Fintype.sum_ite_eq i (fun _ => (1 : ℝ))

private theorem q6 {A : Type*} [Fintype A] (i : A) (f : A → ℝ) :
    q0 (q4 i) f = f i := by
  simpa only [q0, q4, ite_mul, one_mul, zero_mul] using Fintype.sum_ite_eq i f

private noncomputable def q7 {A B : Type*} [Fintype A] (f : A → B) (a : A → ℝ) :
    B → ℝ :=
  fun j => q0 a (fun i => q4 (f i) j)

private theorem q8 {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (a : A → ℝ) (g : B → ℝ) :
    q0 (q7 f a) g = q0 a (fun i => g (f i)) := by
  unfold q0 q7
  simp only [q0, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_assoc, q4, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] using
    (Fintype.sum_ite_eq (f i) (fun j => a i * g j))

private theorem q9 {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) {a : A → ℝ} (ha : a ∈ stdSimplex ℝ A) :
    q7 f a ∈ stdSimplex ℝ B := by
  refine ⟨fun j => Finset.sum_nonneg (fun i _ => mul_nonneg (ha.1 i) ((q5 (f i)).1 j)), ?_⟩
  have h := (q8 f a (fun _ => 1)).trans (q1 ha 1)
  simpa only [q0, mul_one] using h

private noncomputable def q10 (A : Type*) [Fintype A] : A → ℝ :=
  fun _ => 1 / (Fintype.card A : ℝ)

private theorem q11 (A : Type*) [Fintype A] [Nonempty A] :
    q10 A ∈ stdSimplex ℝ A := by
  have h : (Fintype.card A : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (Fintype.card_pos (α := A)))
  refine ⟨fun _ => by unfold q10; positivity, ?_⟩
  change (∑ _ : A, 1 / (Fintype.card A : ℝ)) = 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [h] <;> ring

private theorem q12 {A : Type*} [Fintype A] (f : A → ℝ) :
    q0 (q10 A) f = (∑ i, f i) / (Fintype.card A : ℝ) := by
  unfold q0 q10
  rw [← Finset.mul_sum]
  ring

private noncomputable def q13 {V : Type*} {n : ℕ} (c : V → Fin n) (x y : V) : ℝ :=
  if c x ≠ c y then 1 else 0

private theorem q14 {V : Type*} {n : ℕ} (c : V → Fin n) (x y : V) :
    0 ≤ q13 c x y := by
  unfold q13
  split <;> norm_num

private theorem q15 {V : Type*} {n : ℕ} (c : V → Fin n) (x y : V) :
    q13 c x y ≤ 1 := by
  unfold q13
  split <;> norm_num

private theorem q16 {V : Type*} {n : ℕ} (c : V → Fin n) (x y : V) :
    q13 c x y = q13 c y x := by
  by_cases h : c x = c y
  · simp [q13, h]
  · have hyx : ¬ c y = c x := fun he => h he.symm
    simp [q13, h, hyx]

private theorem q17 {V : Type*} {n : ℕ} (c : V → Fin n) (x y : V) :
    q13 c x y = 1 - (if c x = c y then (1 : ℝ) else 0) := by
  by_cases h : c x = c y <;> simp [q13, h]

private theorem q18 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (p : ℝ) :
    IsInteractivelyColorable G n p ↔
      ∃ μ ∈ stdSimplex ℝ (V → Fin n),
        ∀ x y, G.Adj x y → p ≤ q0 μ (fun c => q13 c x y) := by
  simp only [IsInteractivelyColorable, q0, q13, mul_ite, mul_one, mul_zero]

private theorem q19 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {p : ℝ} (hc : G.Colorable n) (hp : p ≤ 1) :
    IsInteractivelyColorable G n p := by
  obtain ⟨c⟩ := hc
  refine (q18 G n p).2 ⟨q4 (fun x => c x), q5 _, ?_⟩
  intro x y hxy
  rw [q6]
  simpa only [q13, if_pos (c.valid hxy)] using hp

private theorem q20 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) : IsInteractivelyColorable G n 1 ↔ G.Colorable n := by
  refine ⟨?_, fun h => q19 h le_rfl⟩
  intro hi
  obtain ⟨μ, hμ, h⟩ := (q18 G n 1).1 hi
  have hpos : ∃ c, 0 < μ c := by
    by_contra hn
    have hz : ∀ c, μ c = 0 := fun c =>
      le_antisymm (le_of_not_gt (fun hc => hn ⟨c, hc⟩)) (hμ.1 c)
    have hs : (0 : ℝ) = 1 := by simpa only [hz, Finset.sum_const_zero] using hμ.2
    exact zero_ne_one hs
  obtain ⟨c, hc⟩ := hpos
  refine ⟨SimpleGraph.Coloring.mk c (fun {x y} hxy => ?_)⟩
  intro he
  have hsum : (∑ d, μ d * (1 - q13 d x y)) = 1 - q0 μ (fun d => q13 d x y) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hμ.2, q0]
  have hterm : μ c * (1 - q13 c x y) ≤ ∑ d, μ d * (1 - q13 d x y) :=
    Finset.single_le_sum
      (fun d _ => mul_nonneg (hμ.1 d) (sub_nonneg.mpr (q15 d x y)))
      (Finset.mem_univ c)
  rw [hsum] at hterm
  have hz : q13 c x y = 0 := by simp [q13, he]
  simp only [hz, sub_zero, mul_one] at hterm
  linarith only [hterm, h x y hxy, hc]

private theorem q21 {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∀ n : ℕ, IsInteractivelyColorable G n 1 ↔ G.Colorable n) ∧
      (interactiveChromaticNumber G 1 : ℕ∞) = G.chromaticNumber := by
  refine ⟨q20 G, ?_⟩
  have he : {n : ℕ | IsInteractivelyColorable G n 1} = {n : ℕ | G.Colorable n} :=
    Set.ext (fun n => q20 G n)
  rw [G.colorable_of_fintype.chromaticNumber_eq_sInf, interactiveChromaticNumber, he]

private theorem q22 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) : IsInteractivelyColorable G n 0 := by
  let c : V → Fin n := fun _ => ⟨0, by omega⟩
  refine (q18 G n 0).2 ⟨q4 c, q5 c, ?_⟩
  intro x y _
  rw [q6]
  exact q14 c x y

private theorem q23 {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : interactiveChromaticNumber G 0 = 1 := by
  let S : Set ℕ := {n | IsInteractivelyColorable G n 0}
  have h1 : (1 : ℕ) ∈ S := q22 G le_rfl
  have h0 : (0 : ℕ) ∉ S := by
    intro h
    obtain ⟨μ, hμ, _⟩ := h
    letI : IsEmpty (V → Fin 0) := ⟨fun c => (c (Classical.arbitrary V)).elim0⟩
    exact zero_ne_one ((Fintype.sum_empty μ).symm.trans hμ.2)
  change sInf S = 1
  have hm := Nat.sInf_mem (show S.Nonempty from ⟨1, h1⟩)
  have hn : sInf S ≠ 0 := fun he => h0 (he ▸ hm)
  exact le_antisymm (Nat.sInf_le h1) (by omega)

private theorem q24 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n m : ℕ} {p : ℝ} (hnm : n ≤ m)
    (h : IsInteractivelyColorable G n p) : IsInteractivelyColorable G m p := by
  obtain ⟨μ, hμ, h⟩ := (q18 G n p).1 h
  let f (c : V → Fin n) : V → Fin m := fun x => Fin.castLE hnm (c x)
  refine (q18 G m p).2 ⟨q7 f μ, q9 f hμ, ?_⟩
  intro x y hxy
  rw [q8]
  have he (c : V → Fin n) : q13 (f c) x y = q13 c x y := by
    have hh : f c x ≠ f c y ↔ c x ≠ c y := ⟨fun he hc => he (congrArg (Fin.castLE hnm) hc),
      fun he hc => he (Fin.castLE_injective hnm hc)⟩
    simp only [q13, hh]
  simpa only [he] using h x y hxy

private theorem q25 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) {p : ℝ} (hp : p ≤ 1) :
    interactiveChromaticNumber G p ≤ n ↔ IsInteractivelyColorable G n p := by
  let S : Set ℕ := {m | IsInteractivelyColorable G m p}
  have hs : S.Nonempty := ⟨_, q19 G.colorable_of_fintype hp⟩
  change sInf S ≤ n ↔ n ∈ S
  exact ⟨fun hn => q24 hn (Nat.sInf_mem hs), Nat.sInf_le⟩

private theorem q26 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) :
    BddAbove {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsInteractivelyColorable G n p} :=
  ⟨1, fun _ hp => hp.2.1⟩

private theorem q27 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : IsInteractivelyColorable G n p) : p ≤ maxThreshold G n :=
  le_csSup (q26 G n) ⟨h0, h1, h⟩

private noncomputable def q28 {A : Type*} [Fintype A] (f : A → ℝ) :
    (A → ℝ) →ₗ[ℝ] ℝ where
  toFun μ := q0 μ f
  map_add' μ ν := by simp only [q0, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r μ := by
    simp only [q0, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private theorem q29 {A : Type*} [Fintype A] (f : A → ℝ) :
    Continuous (fun μ : A → ℝ => q0 μ f) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private theorem q30 {A B : Type*} [Fintype A] [Fintype B] (i₀ : A) (j₀ : B)
    (M : A → B → ℝ) :
    ∃ a ∈ stdSimplex ℝ A, ∃ b ∈ stdSimplex ℝ B,
      (∀ i, q0 a (fun e => q0 b (M e)) ≤ q0 b (M i)) ∧
      (∀ j, q0 a (fun e => M e j) ≤ q0 a (fun e => q0 b (M e))) := by
  let f (a : A → ℝ) (b : B → ℝ) := q0 a (fun i => q0 b (M i))
  have hr (a : A → ℝ) :
      f a = fun b => q0 b (fun j => q0 a (fun i => M i j)) :=
    funext fun b => q3 a b M
  obtain ⟨a, ha, b, hb, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    (ne_X := show (stdSimplex ℝ A).Nonempty from ⟨q4 i₀, q5 i₀⟩)
    (cX := convex_stdSimplex ℝ A) (kX := isCompact_stdSimplex ℝ A)
    (hfy := fun b _ =>
      (q29 (fun i => q0 b (M i))).continuousOn.lowerSemicontinuousOn)
    (hfy' := fun b _ => ((q28 (fun i => q0 b (M i))).convexOn
      (convex_stdSimplex ℝ A)).quasiconvexOn)
    (cY := convex_stdSimplex ℝ B)
    (ne_Y := show (stdSimplex ℝ B).Nonempty from ⟨q4 j₀, q5 j₀⟩)
    (kY := isCompact_stdSimplex ℝ B)
    (hfx := fun a _ => by
      change UpperSemicontinuousOn (f a) (stdSimplex ℝ B)
      rw [hr a]
      exact (q29 _).continuousOn.upperSemicontinuousOn)
    (hfx' := fun a _ => by
      change QuasiconcaveOn ℝ (stdSimplex ℝ B) (f a)
      rw [hr a]
      exact ((q28 _).concaveOn (convex_stdSimplex ℝ B)).quasiconcaveOn)
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro i
    have h := hs (q4 i) (q5 i) b hb
    simpa only [f, q6] using h
  · intro j
    have h := hs a ha (q4 j) (q5 j)
    simpa only [f, q6] using h

private theorem q31 {V : Type u} [Fintype V] {n : ℕ}
    (w : V → V → ℝ) (c : V → Fin n) :
    cutWeight w c = q0 (fun z : V × V => w z.1 z.2) (fun z => q13 c z.1 z.2) := by
  simp only [q0, Fintype.sum_prod_type, cutWeight, q13, mul_ite, mul_one, mul_zero]

private theorem q32 {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {p : ℝ} {w : V → V → ℝ}
    (hw : IsEdgeDist G w) (hp : IsInteractivelyColorable G n p) :
    p ≤ maxCutWeight w n := by
  obtain ⟨μ, hμ, hp⟩ := (q18 G n p).1 hp
  let a : V × V → ℝ := fun z => w z.1 z.2
  have ha : a ∈ stdSimplex ℝ (V × V) := ⟨fun z => hw.1 z.1 z.2, by
    simpa only [a, Fintype.sum_prod_type] using hw.2.2⟩
  have hcuts (c : V → Fin n) : cutWeight w c ≤ maxCutWeight w n :=
    le_csSup (Set.finite_range (cutWeight (n := n) w)).bddAbove ⟨c, rfl⟩
  calc
    p = q0 a (fun _ => p) := (q1 ha p).symm
    _ ≤ q0 a (fun z => q0 μ (fun c => q13 c z.1 z.2)) := by
      simp only [q0]
      apply Finset.sum_le_sum
      intro z _
      by_cases h : G.Adj z.1 z.2
      · exact mul_le_mul_of_nonneg_left (hp z.1 z.2 h) (ha.1 z)
      · have hz : a z = 0 := hw.2.1 z.1 z.2 h
        simp only [hz, zero_mul, le_refl]
    _ = q0 μ (fun c => q0 a (fun z => q13 c z.1 z.2)) :=
      q3 a μ (fun z c => q13 c z.1 z.2)
    _ = q0 μ (cutWeight w) :=
      congrArg (q0 μ) (funext fun c => (q31 w c).symm)
    _ ≤ q0 μ (fun _ => maxCutWeight w n) := q2 hμ.1 hcuts
    _ = maxCutWeight w n := q1 hμ _

private theorem q33 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hE : ∃ x y, G.Adj x y) (hn : 1 ≤ n) :
    IsInteractivelyColorable G n (maxThreshold G n) ∧
      ∃ w : V → V → ℝ, IsEdgeDist G w ∧ maxCutWeight w n = maxThreshold G n := by
  let E := {z : V × V // G.Adj z.1 z.2}
  letI : Fintype E := inferInstanceAs (Fintype {z : V × V // G.Adj z.1 z.2})
  obtain ⟨x, y, hxy⟩ := hE
  let e₀ : E := ⟨(x, y), hxy⟩
  let c₀ : V → Fin n := fun _ => ⟨0, by omega⟩
  let M (e : E) (c : V → Fin n) := q13 c e.val.1 e.val.2
  obtain ⟨a, ha, b, hb, hedge, hcolor⟩ := q30 e₀ c₀ M
  let v := q0 a (fun e => q0 b (M e))
  have hv0 : 0 ≤ v := by
    exact Finset.sum_nonneg fun e _ =>
      mul_nonneg (ha.1 e) (Finset.sum_nonneg fun c _ =>
        mul_nonneg (hb.1 c) (q14 c e.val.1 e.val.2))
  have hv1 : v ≤ 1 := by
    calc
      v ≤ q0 b (M e₀) := hedge e₀
      _ ≤ q0 b (fun _ => 1) := q2 hb.1 (fun c => q15 c x y)
      _ = 1 := q1 hb 1
  have hv : IsInteractivelyColorable G n v :=
    (q18 G n v).2 ⟨b, hb, fun x y hxy => hedge ⟨(x, y), hxy⟩⟩
  let a' : V × V → ℝ := q7 (fun e : E => e.val) a
  have ha' : a' ∈ stdSimplex ℝ (V × V) := q9 _ ha
  let w (x y : V) := a' (x, y)
  have hw : IsEdgeDist G w := by
    refine ⟨fun x y => ha'.1 (x, y), ?_, ?_⟩
    · intro x y hnxy
      change q7 (fun e : E => e.val) a (x, y) = 0
      unfold q7 q0
      apply Finset.sum_eq_zero
      intro e _
      have he : e.val ≠ (x, y) := by
        intro he
        have hadj : G.Adj e.val.1 e.val.2 := e.property
        rw [he] at hadj
        exact hnxy hadj
      simp [q4, he]
    · simpa only [w, Fintype.sum_prod_type] using ha'.2
  have hcut (c : V → Fin n) : cutWeight w c ≤ v := by
    rw [q31]
    change q0 (q7 (fun e : E => e.val) a) (fun z => q13 c z.1 z.2) ≤ v
    rw [q8]
    exact hcolor c
  have hmax : maxCutWeight w n ≤ v := by
    unfold maxCutWeight
    refine csSup_le ?_ ?_
    · exact ⟨cutWeight w c₀, ⟨c₀, rfl⟩⟩
    · rintro _ ⟨c, rfl⟩
      exact hcut c
  have hupper : maxThreshold G n ≤ maxCutWeight w n := by
    unfold maxThreshold
    refine csSup_le ?_ ?_
    · exact ⟨v, hv0, hv1, hv⟩
    · intro p hp
      exact q32 hw hp.2.2
  have hvalue : maxThreshold G n = v :=
    le_antisymm (hupper.trans hmax) (q27 hv0 hv1 hv)
  refine ⟨?_, w, hw, ?_⟩
  · rw [hvalue]
    exact hv
  · exact le_antisymm (hmax.trans hvalue.symm.le) hupper

private theorem q34 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) :
    IsInteractivelyColorable G n (maxThreshold G n) := by
  by_cases h : ∃ x y, G.Adj x y
  · exact (q33 G n h hn).1
  · let c : V → Fin n := fun _ => ⟨0, by omega⟩
    have h1 : IsInteractivelyColorable G n 1 :=
      (q18 G n 1).2 ⟨q4 c, q5 c, fun x y hxy => (h ⟨x, y, hxy⟩).elim⟩
    have hm : maxThreshold G n = 1 := by
      apply le_antisymm
      · unfold maxThreshold
        refine csSup_le ?_ (fun _ hp => hp.2.1)
        exact ⟨1, zero_le_one, le_rfl, h1⟩
      · exact q27 zero_le_one le_rfl h1
    rw [hm]
    exact h1

private theorem q35 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) :
    IsInteractivelyColorable G n (maxThreshold G n) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (IsInteractivelyColorable G n p ↔ p ≤ maxThreshold G n)) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (interactiveChromaticNumber G p ≤ n ↔ p ≤ maxThreshold G n)) := by
  have hm := q34 G n hn
  have h (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
      IsInteractivelyColorable G n p ↔ p ≤ maxThreshold G n := by
    refine ⟨q27 h0 h1, fun hp => ?_⟩
    obtain ⟨μ, hμ, hμ'⟩ := hm
    exact ⟨μ, hμ, fun x y hxy => hp.trans (hμ' x y hxy)⟩
  exact ⟨hm, h, fun p h0 h1 => (q25 G n h1).trans (h p h0 h1)⟩

private theorem q36 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hE : ∃ x y, G.Adj x y) (hn : 1 ≤ n) :
    IsLeast {t : ℝ | ∃ w : V → V → ℝ, IsEdgeDist G w ∧ t = maxCutWeight w n}
      (maxThreshold G n) := by
  obtain ⟨h, w, hw, he⟩ := q33 G n hE hn
  refine ⟨⟨w, hw, he.symm⟩, ?_⟩
  rintro t ⟨w', hw', rfl⟩
  exact q32 hw' h

private theorem q37 {V : Type u} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : 1 ≤ n) (x y : V) (hxy : x ≠ y) :
    q0 (q10 (V → Fin n)) (fun c => q13 c x y) = 1 - 1 / (n : ℝ) := by
  let R := {v : V // v ≠ y} → Fin n
  let e : (V → Fin n) ≃ Fin n × R := Equiv.funSplitAt y (Fin n)
  let D := Fintype.card R
  have hcard : Fintype.card (V → Fin n) = n * D := by
    simpa only [Fintype.card_prod, Fintype.card_fin, D] using Fintype.card_congr e
  have hone : (∑ c : V → Fin n, if c x = c y then (1 : ℝ) else 0) = (D : ℝ) := by
    calc
      (∑ c : V → Fin n, if c x = c y then (1 : ℝ) else 0) =
          ∑ z : Fin n × R, if z.2 ⟨x, hxy⟩ = z.1 then (1 : ℝ) else 0 := by
        apply Fintype.sum_equiv e
        intro c
        rfl
      _ = (D : ℝ) := by
        rw [Fintype.sum_prod_type_right]
        simp only [Fintype.sum_ite_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, D]
  have hsum : (∑ c : V → Fin n, q13 c x y) = (Fintype.card (V → Fin n) : ℝ) - D := by
    simp only [q17, Finset.sum_sub_distrib, hone, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  letI : Nonempty R := ⟨fun _ => ⟨0, by omega⟩⟩
  have hD : (D : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (Fintype.card_pos (α := R)))
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < n by omega))
  rw [q12, hsum, hcard, Nat.cast_mul]
  field_simp [hD, hn'] <;> ring

private theorem q38 {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (n : ℕ) (hn : 1 ≤ n) : 1 - 1 / (n : ℝ) ≤ maxThreshold G n := by
  letI : Nonempty (V → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  apply q27 (sub_nonneg.mpr ((div_le_one hnp).2 hn'))
    (sub_le_self _ (div_nonneg zero_le_one hnp.le))
  refine (q18 G n _).2 ⟨q10 _, q11 _, ?_⟩
  intro x y hxy
  exact (q37 hn x y hxy.ne).symm.le

private theorem q39 {A R : Type*} [Fintype A] [AddCommMonoid R]
    (P : A → Prop) [DecidablePred P] [Fintype (Subtype P)] (f : A → R) :
    (∑ x, if P x then f x else 0) = ∑ x : Subtype P, f x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f

private theorem q40 {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type*} [Fintype I] {G : SimpleGraph V} {n : ℕ} {p B : ℝ}
    (x y : I → V) (hE : ∀ i, G.Adj (x i) (y i))
    (hp : IsInteractivelyColorable G n p)
    (hB : ∀ c : V → Fin n, (∑ i, q13 c (x i) (y i)) ≤ B) :
    p * (Fintype.card I : ℝ) ≤ B := by
  obtain ⟨μ, hμ, hp⟩ := (q18 G n p).1 hp
  calc
    p * (Fintype.card I : ℝ) = ∑ _ : I, p := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∑ i, q0 μ (fun c => q13 c (x i) (y i)) :=
      Finset.sum_le_sum fun i _ => hp (x i) (y i) (hE i)
    _ = q0 μ (fun c => ∑ i, q13 c (x i) (y i)) := by
      unfold q0
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ q0 μ (fun _ => B) := q2 hμ.1 hB
    _ = B := q1 hμ B

private abbrev q41 (V : Type*) := {z : V × V // z.1 ≠ z.2}

private theorem q42 (m : ℕ) : Fintype.card (q41 (Fin m)) = m * (m - 1) := by
  let e : {z : Fin m × Fin m // z.1 = z.2} ≃ Fin m :=
    { toFun := fun z => z.val.1
      invFun := fun x => ⟨(x, x), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl z.property)
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  change Fintype.card {z : Fin m × Fin m // ¬ z.1 = z.2} = _
  rw [Fintype.card_subtype_compl (fun z : Fin m × Fin m => z.1 = z.2), he,
    Fintype.card_prod, Fintype.card_fin]
  rw [Nat.mul_sub_left_distrib, mul_one]

private noncomputable def q43 {m n : ℕ} (c : Fin m → Fin n) (j : Fin n) : ℕ :=
  Fintype.card {x // c x = j}

private theorem q44 {m n : ℕ} (c : Fin m → Fin n) :
    (∑ j, q43 c j) = m := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, q43] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv c)

private noncomputable def q45 {m n : ℕ} (c : Fin m → Fin n) : ℝ :=
  ∑ z : q41 (Fin m), q13 c z.val.1 z.val.2

private theorem q46 {m n : ℕ} (c : Fin m → Fin n) :
    q45 c = (m : ℝ)^2 - ∑ j, (q43 c j : ℝ)^2 := by
  have hrow (x : Fin m) :
      (∑ y, if c y = c x then (1 : ℝ) else 0) = (q43 c (c x) : ℝ) := by
    rw [q39 (fun y => c y = c x) (fun _ => (1 : ℝ))]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, q43]
  have hs : (∑ x, (q43 c (c x) : ℝ)) = ∑ j, (q43 c j : ℝ)^2 := by
    let e := Equiv.sigmaFiberEquiv c
    calc
      (∑ x, (q43 c (c x) : ℝ)) =
          ∑ z : Σ j : Fin n, {x : Fin m // c x = j}, (q43 c (c z.2.val) : ℝ) :=
        (e.sum_comp (fun x => (q43 c (c x) : ℝ))).symm
      _ = ∑ j, (q43 c j : ℝ)^2 := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro j _
        have hj (x : {x : Fin m // c x = j}) : c x.val = j := x.property
        simp only [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, q43, pow_two]
  have hmark (x y : Fin m) :
      q13 c x y = 1 - (if c y = c x then (1 : ℝ) else 0) :=
    (q16 c x y).trans (q17 c y x)
  calc
    q45 c = ∑ z : Fin m × Fin m, q13 c z.1 z.2 := by
      unfold q45
      rw [← q39 (fun z : Fin m × Fin m => z.1 ≠ z.2)
        (fun z => q13 c z.1 z.2)]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z.1 = z.2 <;> simp [q13, hz]
    _ = (m : ℝ)^2 - ∑ j, (q43 c j : ℝ)^2 := by
      simp only [Fintype.sum_prod_type, hmark, Finset.sum_sub_distrib, hrow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        mul_one, hs, pow_two]

private def q47 (m n : ℕ) : ℕ :=
  m * (m / n) + (m % n) * (m / n + 1)

private theorem q48 {m n : ℕ} (s : Fin n → ℕ) (hs : ∑ j, s j = m) :
    (∑ j, ((s j : ℝ) - (m / n : ℕ)) * ((s j : ℝ) - (m / n : ℕ) - 1)) =
      (∑ j, (s j : ℝ)^2) - (q47 m n : ℝ) := by
  let q : ℝ := (m / n : ℕ)
  let r : ℝ := (m % n : ℕ)
  have hr : r + (n : ℝ) * q = m := by
    simpa only [q, r, Nat.cast_add, Nat.cast_mul] using
      congrArg (fun a : ℕ => (a : ℝ)) (Nat.mod_add_div m n)
  have hs' : (∑ j, (s j : ℝ)) = (m : ℝ) := by exact_mod_cast hs
  have hcost : (q47 m n : ℝ) = (2 * q + 1) * (m : ℝ) - (n : ℝ) * (q * (q + 1)) := by
    have hr' : r = (m : ℝ) - (n : ℝ) * q := by linarith
    change ((m * (m / n) + (m % n) * (m / n + 1) : ℕ) : ℝ) = _
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    change (m : ℝ) * q + r * (q + 1) = _
    rw [hr']
    ring
  change (∑ j, ((s j : ℝ) - q) * ((s j : ℝ) - q - 1)) = _
  calc
    (∑ j, ((s j : ℝ) - q) * ((s j : ℝ) - q - 1)) =
        ∑ j, ((s j : ℝ)^2 - (2 * q + 1) * s j + q * (q + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j, (s j : ℝ)^2) - (q47 m n : ℝ) := by
      rw [hcost]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hs', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem q49 {m n : ℕ} (c : Fin m → Fin n) :
    (q47 m n : ℝ) ≤ ∑ j, (q43 c j : ℝ)^2 := by
  have h := q48 (q43 c) (q44 c)
  rw [← sub_nonneg]
  rw [← h]
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : q43 c j ≤ m / n
  · have h' : (q43 c j : ℝ) ≤ ((m / n : ℕ) : ℝ) := by exact_mod_cast hj
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hj' : m / n + 1 ≤ q43 c j := by omega
    have h' : ((m / n : ℕ) : ℝ) + 1 ≤ (q43 c j : ℝ) := by exact_mod_cast hj'
    exact mul_nonneg (by linarith) (by linarith)

private theorem q50 (m n : ℕ) (hn : 1 ≤ n) :
    ∃ c : Fin m → Fin n, (∑ j, (q43 c j : ℝ)^2) = (q47 m n : ℝ) := by
  let q := m / n
  let r := m % n
  let s (j : Fin n) := q + if j.val < r then 1 else 0
  have hr : r < n := Nat.mod_lt m (by omega)
  have hs : (∑ j, s j) = m := by
    have hsmall : (∑ j : Fin n, if j.val < r then (1 : ℕ) else 0) = r := by
      rw [← Finset.sum_filter]
      simpa only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Nat.min_eq_right hr.le] using
        (Fin.card_filter_val_lt (n := n) (m := r))
    simp only [s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul, hsmall]
    rw [add_comm]
    exact Nat.mod_add_div m n
  let e : Fin m ≃ Σ j : Fin n, Fin (s j) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sigma, hs])
  let c (x : Fin m) : Fin n := (e x).1
  have he (j : Fin n) : q43 c j = s j := by
    let ef : {x : Fin m // c x = j} ≃ {z : Σ i : Fin n, Fin (s i) // z.1 = j} :=
      e.subtypeEquiv (fun _ => Iff.rfl)
    let eg : {z : Σ i : Fin n, Fin (s i) // z.1 = j} ≃ Fin (s j) :=
      { toFun := fun z => z.property ▸ z.val.2
        invFun := fun x => ⟨⟨j, x⟩, rfl⟩
        left_inv := by rintro ⟨⟨i, x⟩, h⟩; cases h; rfl
        right_inv := fun _ => rfl }
    simpa only [q43, Fintype.card_fin] using Fintype.card_congr (ef.trans eg)
  refine ⟨c, ?_⟩
  apply sub_eq_zero.mp
  rw [← q48 (q43 c) (q44 c)]
  apply Finset.sum_eq_zero
  intro j _
  rw [he]
  by_cases h : j.val < r
  · simp only [s, if_pos h, Nat.cast_add, Nat.cast_one, q]
    ring
  · simp only [s, if_neg h, add_zero, sub_self, zero_mul, q]

private def q51 {V : Type*} (σ : Equiv.Perm V) : q41 V ≃ q41 V :=
  (Equiv.prodCongr σ σ).subtypeEquiv fun z =>
    ⟨fun h he => h (σ.injective he), fun h he => h (congrArg σ he)⟩

private theorem q52 {m n : ℕ} (c : Fin m → Fin n) :
    ∃ μ ∈ stdSimplex ℝ (Fin m → Fin n), ∀ z : q41 (Fin m),
      q0 μ (fun d => q13 d z.val.1 z.val.2) =
        q45 c / (Fintype.card (q41 (Fin m)) : ℝ) := by
  let P := Equiv.Perm (Fin m)
  let T := q41 (Fin m)
  let col (σ : P) (i : Fin m) := c (σ i)
  let F (z : T) := ∑ σ : P, q13 (col σ) z.val.1 z.val.2
  letI : Nonempty P := ⟨Equiv.refl _⟩
  refine ⟨q7 col (q10 P), q9 col (q11 P), ?_⟩
  intro z
  have hconst (z' : T) : F z' = F z := by
    obtain ⟨τ, h₁, h₂⟩ :=
      (MulAction.is_two_pretransitive_iff.mp (Equiv.Perm.isMultiplyPretransitive (Fin m) 2))
        z.property z'.property
    change τ z.val.1 = z'.val.1 at h₁
    change τ z.val.2 = z'.val.2 at h₂
    calc
      F z' = ∑ σ : P, q13 (col (σ * τ)) z.val.1 z.val.2 := by
        unfold F
        apply Finset.sum_congr rfl
        intro σ _
        change q13 c (σ z'.val.1) (σ z'.val.2) =
          q13 c (σ (τ z.val.1)) (σ (τ z.val.2))
        rw [h₁, h₂]
      _ = F z := Equiv.sum_comp (Equiv.mulRight τ) (fun σ : P => q13 (col σ) z.val.1 z.val.2)
  have hperm (σ : P) :
      (∑ z' : T, q13 (col σ) z'.val.1 z'.val.2) = q45 c :=
    (q51 σ).sum_comp (fun z' : T => q13 c z'.val.1 z'.val.2)
  have hsum : (Fintype.card T : ℝ) * F z = (Fintype.card P : ℝ) * q45 c := by
    calc
      (Fintype.card T : ℝ) * F z = ∑ z' : T, F z' := by
        simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card P : ℝ) * q45 c := by
        unfold F
        rw [Finset.sum_comm]
        simp only [hperm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  letI : Nonempty T := ⟨z⟩
  have hT : (Fintype.card T : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (Fintype.card_pos (α := T)))
  have hP : (Fintype.card P : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (Fintype.card_pos (α := P)))
  rw [q8, q12]
  change F z / (Fintype.card P : ℝ) = q45 c / (Fintype.card T : ℝ)
  apply (div_eq_div_iff hP hT).2
  calc
    F z * (Fintype.card T : ℝ) = (Fintype.card T : ℝ) * F z := mul_comm _ _
    _ = (Fintype.card P : ℝ) * q45 c := hsum
    _ = q45 c * (Fintype.card P : ℝ) := mul_comm _ _

private theorem q53 (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    maxThreshold (⊤ : SimpleGraph (Fin m)) n =
      ((m ^ 2 - (m * (m / n) + (m % n) * (m / n + 1)) : ℕ) : ℝ) /
        ((m * (m - 1) : ℕ) : ℝ) := by
  let K : ℝ := (m : ℝ)^2 - (q47 m n : ℝ)
  let D : ℝ := (m * (m - 1) : ℕ)
  have hD : 0 < D := by
    have hp : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    change 0 < ((m * (m - 1) : ℕ) : ℝ)
    exact_mod_cast hp
  obtain ⟨c, hc⟩ := q50 m n hn
  have htotal : q45 c = K := by rw [q46, hc]
  have hK : 0 ≤ K := by
    rw [← htotal]
    exact Finset.sum_nonneg (fun z _ => q14 c z.val.1 z.val.2)
  have hKD : K ≤ D := by
    rw [← htotal]
    calc
      q45 c ≤ ∑ _ : q41 (Fin m), (1 : ℝ) :=
        Finset.sum_le_sum fun z _ => q15 c z.val.1 z.val.2
      _ = D := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, q42, D]
  have hcost : q47 m n ≤ m^2 := by
    have h := sub_nonneg.mp (show 0 ≤ (m : ℝ)^2 - (q47 m n : ℝ) from hK)
    exact_mod_cast h
  change maxThreshold (⊤ : SimpleGraph (Fin m)) n =
    ((m^2 - q47 m n : ℕ) : ℝ) / D
  rw [show ((m^2 - q47 m n : ℕ) : ℝ) = K by
    simp only [Nat.cast_sub hcost, Nat.cast_pow, K]]
  apply le_antisymm
  · apply (le_div_iff₀ hD).2
    have h := q40
      (G := (⊤ : SimpleGraph (Fin m))) (B := K)
      (fun z : q41 (Fin m) => z.val.1) (fun z => z.val.2)
      (fun z => (SimpleGraph.top_adj _ _).2 z.property)
      (q34 (⊤ : SimpleGraph (Fin m)) n hn)
      (fun d => by
        change q45 d ≤ K
        rw [q46]
        exact sub_le_sub_left (q49 d) _)
    simpa only [q42, D] using h
  · apply q27 (div_nonneg hK hD.le) ((div_le_one hD).2 hKD)
    obtain ⟨μ, hμ, h⟩ := q52 c
    refine (q18 _ n _).2 ⟨μ, hμ, ?_⟩
    intro x y hxy
    have hh := h ⟨(x, y), (SimpleGraph.top_adj x y).1 hxy⟩
    rw [htotal, q42] at hh
    exact hh.symm.le

private theorem q54 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (x y : Fin k) :
    (SimpleGraph.cycleGraph k).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  have h1 : (1 : Fin k).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
  have h (a b : Fin k) : (a - b).val = 1 ↔ a = b + 1 := by
    calc
      (a - b).val = 1 ↔ (a - b).val = (1 : Fin k).val := by rw [h1]
      _ ↔ a - b = (1 : Fin k) := ⟨Fin.ext, fun he => congrArg Fin.val he⟩
      _ ↔ a = b + 1 := sub_eq_iff_eq_add'
  rw [SimpleGraph.cycleGraph_adj', h x y, h y x, or_comm]

private theorem q55 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (ho : Odd k)
    (c : Fin k → Fin 2) :
    (∑ i : Fin k, q13 c i (i + 1)) ≤ (k : ℝ) - 1 := by
  have hb : ∃ i : Fin k, c i = c (i + 1) := by
    by_contra hn
    have hneq (i : Fin k) : c i ≠ c (i + 1) := fun h => hn ⟨i, h⟩
    have hc : (SimpleGraph.cycleGraph k).Colorable 2 := by
      refine ⟨SimpleGraph.Coloring.mk c (fun {x y} hxy => ?_)⟩
      rcases (q54 hk x y).1 hxy with h | h
      · subst y
        exact hneq x
      · subst x
        exact (hneq y).symm
    have hcn : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by
      simpa only [SimpleGraph.chromaticNumber_cycleGraph_of_odd k (by omega) ho, Nat.cast_ofNat] using
        hc.chromaticNumber_le
    have hbad : (3 : ℕ) ≤ 2 := ENat.natCast_le_natCast.mp hcn
    omega
  obtain ⟨i₀, hi₀⟩ := hb
  have hz : q13 c i₀ (i₀ + 1) = 0 := by simp [q13, hi₀]
  calc
    (∑ i : Fin k, q13 c i (i + 1)) ≤ ∑ i : Fin k, (1 - q4 i₀ i) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i₀ = i
      · subst i
        simp [q4, hz]
      · simpa [q4, hi] using q15 c i (i + 1)
    _ = (k : ℝ) - 1 := by
      have hs : (∑ i : Fin k, q4 i₀ i) = 1 := (q5 i₀).2
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hs]

private def q56 {k : ℕ} (i : Fin k) : Fin 2 :=
  ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem q57 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (ho : Odd k) :
    (∑ i : Fin k, q13 q56 i (i + 1)) = (k : ℝ) - 1 := by
  let last : Fin k := ⟨k - 1, by omega⟩
  have h1 : (1 : Fin k).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
  have hval (i : Fin k) : (i + 1).val = (i.val + 1) % k := by
    rw [Fin.val_add, h1]
  have hpar (i : Fin k) : q56 i = q56 (i + 1) ↔ i = last := by
    simp only [q56, Fin.mk_eq_mk, hval]
    by_cases hi : i = last
    · have hv : i.val + 1 = k := by
        have he : i.val = k - 1 := congrArg Fin.val hi
        omega
      have hm : k % 2 = 1 := Nat.odd_iff.mp ho
      rw [hv, Nat.mod_self, Nat.zero_mod]
      exact iff_of_true (by omega) hi
    · have hv : i.val + 1 < k := by
        have hle := i.isLt
        by_contra hh
        apply hi
        apply Fin.ext
        change i.val = k - 1
        omega
      rw [Nat.mod_eq_of_lt hv]
      exact iff_of_false (by omega) hi
  simp only [q17, hpar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Fintype.sum_ite_eq']

private theorem q58 {k : ℕ} [NeZero k] (hk : 3 ≤ k) (ho : Odd k) :
    IsInteractivelyColorable (SimpleGraph.cycleGraph k) 2 (1 - 1 / (k : ℝ)) := by
  letI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let col (j i : Fin k) := q56 (i + j)
  let μ := q7 col (q10 (Fin k))
  have hsucc (i : Fin k) :
      q0 μ (fun c => q13 c i (i + 1)) = 1 - 1 / (k : ℝ) := by
    have hsum : (∑ j : Fin k, q13 (col j) i (i + 1)) = (k : ℝ) - 1 := by
      calc
        (∑ j : Fin k, q13 (col j) i (i + 1)) =
            ∑ j : Fin k, q13 q56 (i + j) ((i + j) + 1) := by
          apply Finset.sum_congr rfl
          intro j _
          have he : (i + 1) + j = (i + j) + 1 := by
            rw [add_assoc i, add_comm (1 : Fin k) j, ← add_assoc i]
          change q13 q56 (i + j) ((i + 1) + j) =
            q13 q56 (i + j) ((i + j) + 1)
          rw [he]
        _ = ∑ j : Fin k, q13 q56 j (j + 1) :=
          Equiv.sum_comp (Equiv.addLeft i) (fun j => q13 q56 j (j + 1))
        _ = (k : ℝ) - 1 := q57 hk ho
    have hk' : (k : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (show 0 < k by omega))
    rw [show μ = q7 col (q10 (Fin k)) from rfl, q8, q12, hsum, Fintype.card_fin]
    field_simp [hk'] <;> ring
  refine (q18 _ 2 _).2 ⟨μ, q9 col (q11 _), ?_⟩
  intro x y hxy
  rcases (q54 hk x y).1 hxy with h | h
  · subst y
    exact (hsucc x).symm.le
  · subst x
    have he (d : Fin k → Fin 2) : q13 d (y + 1) y = q13 d y (y + 1) :=
      q16 d _ _
    rw [show (fun d : Fin k → Fin 2 => q13 d (y + 1) y) =
      (fun d => q13 d y (y + 1)) from funext he]
    exact (hsucc y).symm.le

private theorem q59 (k : ℕ) (hk : 3 ≤ k) (ho : Odd k) :
    maxThreshold (SimpleGraph.cycleGraph k) 2 = 1 - 1 / (k : ℝ) := by
  letI : NeZero k := ⟨by omega⟩
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk₀ : (0 : ℝ) < k := by linarith
  have hp0 : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk₀).2 hk₁)
  have hp1 : 1 - 1 / (k : ℝ) ≤ 1 := sub_le_self _ (div_nonneg zero_le_one hk₀.le)
  refine le_antisymm ?_ (q27 hp0 hp1 (q58 hk ho))
  have h := q40 (G := SimpleGraph.cycleGraph k)
    (fun i : Fin k => i) (fun i => i + 1) (fun i => (q54 hk i (i + 1)).2 (Or.inl rfl))
    (q34 (SimpleGraph.cycleGraph k) 2 (by decide)) (q55 hk ho)
  rw [Fintype.card_fin] at h
  have hq : ((k : ℝ) - 1) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
    field_simp [hk₀.ne'] <;> ring
  rw [← hq]
  exact (le_div_iff₀ hk₀).2 h

theorem q60 :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ n : ℕ, IsInteractivelyColorable G n 1 ↔ G.Colorable n) ∧
      (interactiveChromaticNumber G 1 : ℕ∞) = G.chromaticNumber) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
      interactiveChromaticNumber G 0 = 1) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ), 1 ≤ n →
      IsInteractivelyColorable G n (maxThreshold G n) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (IsInteractivelyColorable G n p ↔ p ≤ maxThreshold G n)) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (interactiveChromaticNumber G p ≤ n ↔ p ≤ maxThreshold G n))) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ),
      (∃ x y : V, G.Adj x y) → 1 ≤ n →
      IsLeast {t : ℝ | ∃ w : V → V → ℝ, IsEdgeDist G w ∧ t = maxCutWeight w n}
        (maxThreshold G n)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ), 1 ≤ n →
      1 - 1 / (n : ℝ) ≤ maxThreshold G n) ∧
    (∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
      maxThreshold (⊤ : SimpleGraph (Fin m)) n =
        ((m ^ 2 - (m * (m / n) + (m % n) * (m / n + 1)) : ℕ) : ℝ) /
          ((m * (m - 1) : ℕ) : ℝ)) ∧
    (∀ k : ℕ, 3 ≤ k → Odd k →
      maxThreshold (SimpleGraph.cycleGraph k) 2 = 1 - 1 / (k : ℝ)) := by
  exact ⟨@q21, @q23, @q35, @q36, @q38, q53, q59⟩

end InteractiveColoringProof

theorem OMA.solution : type_of% @OMA.S_mo_365464.main := InteractiveColoringProof.q60
