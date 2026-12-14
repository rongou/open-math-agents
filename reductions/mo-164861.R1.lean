import OMAStatements.S_mo_164861

/-!
# Circle distance spectra in three and four points

The sorted three-point spectrum is homeomorphic to the gap triangle.
For the four-point spectrum, two local families through the exceptional point
force a contradiction with three-dimensional invariance of domain.

Sources include Mémoli, *Some Properties of Gromov–Hausdorff Distances*,
Example 5.2, and the Left to Solve notes by @strickvl (529404, 529540).
The four-point families use the classical homometric pair in Mandereau et al.,
*Z-relation and homometry in musical distributions*.
-/

namespace OMA.R_mo_164861_R1

open OMA.S_mo_164861 Set

/-- The rational polyhedral description in arbitrary dimension. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ cells : Finset (Finset (Fin (n.choose 2) → ℚ)),
    spectra n = ⋃ s ∈ cells, convexHull ℝ
      ((fun v : Fin (n.choose 2) → ℚ => fun i => (v i : ℝ)) '' (s : Set _))

/-- Three-dimensional invariance of domain for maps on open subspaces. -/
def H2 : Prop :=
  ∀ (T : Set (Fin 3 → ℝ)) (f : T → Fin 3 → ℝ),
    IsOpen T → Continuous f → Function.Injective f → IsOpen (range f)

section

private theorem arc_symm (x y : ℝ) : arc x y = arc y x := by
  simp only [arc, abs_sub_comm x y]

private theorem arc_bounds {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ arc x y ∧ arc x y ≤ 1/2 := by
  have h : |x-y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  rw [arc, min_def]
  split <;> constructor <;> linarith [abs_nonneg (x-y)]

private theorem orderedArcRelation {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hx : 0 ≤ x) (hz : z ≤ 1) :
    let a := arc x y
    let b := arc x z
    let c := arc y z
    a + b + c = 1 ∨ a + b + c = 2*a ∨ a + b + c = 2*b ∨ a + b + c = 2*c := by
  dsimp only
  simp only [arc, abs_of_nonpos (sub_nonpos.mpr hxy),
    abs_of_nonpos (sub_nonpos.mpr hyz), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyz)),
    neg_sub, min_def]
  split <;> split <;> split <;>
    (first
    | exact Or.inl (by linarith)
    | exact Or.inr (Or.inl (by linarith))
    | exact Or.inr (Or.inr (Or.inl (by linarith)))
    | exact Or.inr (Or.inr (Or.inr (by linarith))))

private theorem arcRelation (x y z : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    let a := arc x y
    let b := arc x z
    let c := arc y z
    a + b + c = 1 ∨ a + b + c = 2*a ∨ a + b + c = 2*b ∨ a + b + c = 2*c := by
  dsimp only
  rcases le_total x y with hxy | hyx <;> rcases le_total x z with hxz | hzx <;>
    rcases le_total y z with hyz | hzy
  all_goals
    first
    | have h := orderedArcRelation hxy hyz hx.1 hz.2
    | have h := orderedArcRelation hxz hzy hx.1 hy.2
    | have h := orderedArcRelation hyx hxz hy.1 hz.2
    | have h := orderedArcRelation hyz hzx hy.1 hx.2
    | have h := orderedArcRelation hzx hxy hz.1 hy.2
    | have h := orderedArcRelation hzy hyx hz.1 hx.2
  all_goals
    dsimp only at h
    try simp only [arc_symm y x, arc_symm z x, arc_symm z y] at h
    rcases h with h | h | h | h <;>
      (first
      | exact Or.inl (by linarith)
      | exact Or.inr (Or.inl (by linarith))
      | exact Or.inr (Or.inr (Or.inl (by linarith)))
      | exact Or.inr (Or.inr (Or.inr (by linarith))))

private theorem distancesThree (x : Fin 3 → ℝ) :
    distances x = {arc (x 0) (x 1), arc (x 0) (x 2), arc (x 1) (x 2)} := by
  have h : Finset.univ.filter (fun ij : Fin 3 × Fin 3 => ij.1 < ij.2) =
      ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by decide
  rw [distances, h]
  rfl

private theorem vectorThree (x : Fin 3 → ℝ) :
    (Finset.univ : Finset (Fin 3)).val.map x = {x 0, x 1, x 2} := by
  have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h]
  rfl

private theorem triangleForward {d : Fin 3 → ℝ} (hd : d ∈ spectra 3) :
    0 ≤ d 0 ∧ d 0 ≤ d 1 ∧ d 1 ≤ d 2 ∧ d 2 ≤ 1/2 ∧
      (d 2 = d 0 + d 1 ∨ d 0 + d 1 + d 2 = 1) := by
  obtain ⟨hmono, x, hx, hm⟩ := hd
  change distances x = (Finset.univ : Finset (Fin 3)).val.map d at hm
  rw [distancesThree, vectorThree] at hm
  have h01 : d 0 ≤ d 1 := hmono (by decide)
  have h12 : d 1 ≤ d 2 := hmono (by decide)
  have bounds (i : Fin 3) : 0 ≤ d i ∧ d i ≤ 1/2 := by
    have hi : d i ∈ ({d 0, d 1, d 2} : Multiset ℝ) := by
      fin_cases i <;> simp
    rw [← hm] at hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    rcases hi with hi | hi | hi
    · rw [hi]; exact arc_bounds (hx 0) (hx 1)
    · rw [hi]; exact arc_bounds (hx 0) (hx 2)
    · rw [hi]; exact arc_bounds (hx 1) (hx 2)
  refine ⟨(bounds 0).1, h01, h12, (bounds 2).2, ?_⟩
  have hs := congrArg Multiset.sum hm
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
  have rel := arcRelation (x 0) (x 1) (x 2) (hx 0) (hx 1) (hx 2)
  dsimp only at rel
  rcases rel with rel | rel | rel | rel
  · right; linarith
  all_goals
    left
    have hmem (a : ℝ) (ha :
        a ∈ ({arc (x 0) (x 1), arc (x 0) (x 2), arc (x 1) (x 2)} : Multiset ℝ)) :
        a = d 0 ∨ a = d 1 ∨ a = d 2 := by
      rw [hm] at ha
      simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using ha
    first
    | have h := hmem _ (Multiset.mem_cons_self _ _)
      rcases h with h | h | h <;> linarith [(bounds 0).1]
    | have h := hmem (arc (x 0) (x 2)) (by simp)
      rcases h with h | h | h <;> linarith [(bounds 0).1]
    | have h := hmem (arc (x 1) (x 2)) (by simp)
      rcases h with h | h | h <;> linarith [(bounds 0).1]

private theorem triangleBackward {a b : ℝ} (h : (a,b) ∈ gapTriangle) :
    ![a,b,min (a+b) (1-a-b)] ∈ spectra 3 := by
  obtain ⟨ha, hab, hs⟩ := h
  change 0 ≤ a at ha
  change a ≤ b at hab
  change a+2*b ≤ 1 at hs
  let d : Fin 3 → ℝ := ![a,b,min (a+b) (1-a-b)]
  let x : Fin 3 → ℝ := ![0,a,a+b]
  have hb : 0 ≤ b := ha.trans hab
  refine ⟨?_, x, ?_, ?_⟩
  · have hbmin : b ≤ min (a+b) (1-a-b) := le_min (by linarith) (by linarith)
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact le_rfl
      | exact hab
      | exact hbmin
      | exact hab.trans hbmin
      | exact False.elim ((by decide : ¬ _ ) hij)
  · intro i
    fin_cases i <;> simp [x, Set.mem_Icc] <;> constructor <;> linarith
  · change distances x = (Finset.univ : Finset (Fin 3)).val.map d
    rw [distancesThree, vectorThree]
    change ({arc 0 a, arc 0 (a+b), arc a (a+b)} : Multiset ℝ) =
      {a, b, min (a+b) (1-a-b)}
    have h₁ : arc 0 a = a := by
      rw [arc, zero_sub, abs_neg, abs_of_nonneg ha, min_eq_left]
      linarith
    have h₂ : arc 0 (a+b) = min (a+b) (1-a-b) := by
      simp only [arc, zero_sub, abs_neg, abs_of_nonneg (add_nonneg ha hb)]
      congr 1
      ring
    have h₃ : arc a (a+b) = b := by
      have hsub : a-(a+b) = -b := by ring
      rw [arc, hsub, abs_neg, abs_of_nonneg hb, min_eq_left]
      linarith
    rw [h₁, h₂, h₃]
    exact congrArg (Multiset.cons a) (Multiset.cons_swap _ _ _)

private theorem spectraThreeHomeomorph : Nonempty (spectra 3 ≃ₜ gapTriangle) := by
  let f : spectra 3 → gapTriangle := fun d => ⟨(d.val (0 : Fin 3), d.val (1 : Fin 3)), by
    obtain ⟨ha, hab, hbc, hc, hr⟩ := triangleForward d.property
    exact ⟨ha, hab, by rcases hr with hr | hr <;> linarith⟩⟩
  let g : gapTriangle → spectra 3 := fun t =>
    ⟨![t.val.1, t.val.2, min (t.val.1+t.val.2) (1-t.val.1-t.val.2)],
      triangleBackward t.property⟩
  refine ⟨
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · intro d
    obtain ⟨ha, hab, hbc, hc, hr⟩ := triangleForward d.property
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · change min (d.val (0 : Fin 3) + d.val (1 : Fin 3)) (1-d.val (0 : Fin 3)-d.val (1 : Fin 3)) = d.val (2 : Fin 3)
      rcases hr with hr | hr
      · rw [min_eq_left (by linarith)]
        linarith
      · rw [min_eq_right (by linarith)]
        linarith
  · intro t
    rfl
  · apply Continuous.subtype_mk
    have hv : Continuous (fun d : spectra 3 => d.val) := continuous_subtype_val
    exact ((continuous_apply (0 : Fin 3)).comp hv).prodMk
      ((continuous_apply (1 : Fin 3)).comp hv)
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Fin 3 at i
    fin_cases i
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_snd.comp continuous_subtype_val
    · change Continuous (fun t : gapTriangle =>
        min (t.val.1+t.val.2) (1-t.val.1-t.val.2))
      fun_prop


private abbrev E := Fin 3 → ℝ
private abbrev F := Fin 6 → ℝ

private def cfg (p : E) : Fin 4 → ℝ := ![0, p 0, p 1, p 2]

private def A (p : E) : F :=
  ![arc 0 (p 0), arc (p 1) (p 2), arc (p 0) (p 1),
    arc 0 (p 1), arc (p 0) (p 2), arc 0 (p 2)]

private noncomputable def B (t : ℝ) : F :=
  let x : ℝ := 1/12
  let y : ℝ := 3/12
  let z : ℝ := 7/12+t
  ![arc 0 x, arc x y, arc 0 y, arc y z, arc 0 z, arc x z]

private noncomputable def a₀ : E := ![1/12, 4/12, 6/12]

private theorem continuous_arc : Continuous (fun p : ℝ × ℝ => arc p.1 p.2) := by
  unfold arc
  fun_prop

private theorem cont_arc {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => arc (f x) (g x)) :=
  continuous_arc.comp (hf.prodMk hg)

private theorem continuous_A : Continuous A := by
  apply continuous_pi
  intro i
  fin_cases i
  all_goals
    first
    | exact cont_arc continuous_const (continuous_apply _)
    | exact cont_arc (continuous_apply _) (continuous_apply _)

private theorem continuous_B : Continuous B := by
  apply continuous_pi
  intro i
  fin_cases i
  all_goals
    first
    | exact continuous_const
    | exact cont_arc continuous_const (continuous_const.add continuous_id)

private theorem strictMono_open {X : Type*} [TopologicalSpace X] {d : X → F}
    (hc : Continuous d) : IsOpen {x | StrictMono (d x)} := by
  have he : {x | StrictMono (d x)} = ⋂ i : Fin 5, {x | d x i.castSucc < d x i.succ} := by
    ext x
    rw [Set.mem_iInter]
    exact Fin.strictMono_iff_lt_succ
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    ((continuous_apply i.castSucc).comp hc) ((continuous_apply i.succ).comp hc)

private theorem arc_eq_sub {x y : ℝ} (h : x ≤ y) (h' : y-x ≤ 1/2) :
    arc x y = y-x := by
  simp only [arc, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  exact min_eq_left (by linarith)

private theorem distancesFour (x : Fin 4 → ℝ) :
    distances x = {arc (x 0) (x 1), arc (x 0) (x 2), arc (x 0) (x 3),
      arc (x 1) (x 2), arc (x 1) (x 3), arc (x 2) (x 3)} := by
  have h : Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 < ij.2) =
      ({(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)} : Finset (Fin 4 × Fin 4)) := by decide
  rw [distances, h]
  rfl

private theorem vectorSix (x : F) :
    (Finset.univ : Finset (Fin 6)).val.map x = {x 0, x 1, x 2, x 3, x 4, x 5} := by
  have h : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [h]
  rfl

private theorem cfg_bounds {p : E} (h0 : 0 ≤ p 0) (h01 : p 0 ≤ p 1)
    (h12 : p 1 ≤ p 2) (h2 : p 2 ≤ 1) : ∀ i, cfg p i ∈ Set.Icc 0 1 := by
  intro i
  fin_cases i
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨h0, h01.trans (h12.trans h2)⟩
  · exact ⟨h0.trans h01, h12.trans h2⟩
  · exact ⟨h0.trans (h01.trans h12), h2⟩

private def OA : Set E :=
  {p | StrictMono (A p) ∧ 0 < p 0 ∧ p 0 < p 1 ∧ p 1 < p 2 ∧
    p 2 < 1 ∧ p 1 < 1/2 ∧ p 2-p 1 < 1/2}

private def OB : Set ℝ := {t | StrictMono (B t) ∧ -(1/12) < t ∧ t < 1/12}

private theorem isOpen_OA : IsOpen OA := by
  refine (strictMono_open continuous_A).inter ((isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
    ((isOpen_lt (continuous_apply 1) (continuous_apply 2)).inter
    ((isOpen_lt (continuous_apply 2) continuous_const).inter
    ((isOpen_lt (continuous_apply 1) continuous_const).inter
      (isOpen_lt ((continuous_apply 2).sub (continuous_apply 1)) continuous_const))))))

private theorem isOpen_OB : IsOpen OB :=
  (strictMono_open continuous_B).inter (isOpen_lt continuous_const continuous_id |>.inter
    (isOpen_lt continuous_id continuous_const))

private theorem strictExceptional : StrictMono (fun i : Fin 6 => (((i.val : ℝ)+1)/12)) := by
  intro i j hij
  have hh : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  dsimp only
  linarith

private theorem A_at_zero : A a₀ = exceptional := by
  funext i
  change Fin 6 at i
  fin_cases i <;> norm_num [A, a₀, exceptional, arc, min_def, Matrix.cons_val_two]

private theorem B_at_zero : B 0 = exceptional := by
  funext i
  change Fin 6 at i
  fin_cases i <;> norm_num [B, exceptional, arc, min_def]

private theorem a₀_mem : a₀ ∈ OA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [A_at_zero]
    exact strictExceptional
  all_goals norm_num [a₀, Matrix.cons_val_two]

private theorem zero_mem_OB : 0 ∈ OB := by
  refine ⟨?_, ?_, ?_⟩
  · rw [B_at_zero]
    exact strictExceptional
  all_goals norm_num

private theorem A_mem {p : E} (hp : p ∈ OA) : A p ∈ spectra 4 := by
  obtain ⟨hm, h0, h01, h12, h2, _, _⟩ := hp
  refine ⟨hm.monotone, cfg p, cfg_bounds h0.le h01.le h12.le h2.le, ?_⟩
  change distances (cfg p) = (Finset.univ : Finset (Fin 6)).val.map (A p)
  rw [distancesFour, vectorSix]
  change ({arc 0 (p 0), arc 0 (p 1), arc 0 (p 2), arc (p 0) (p 1),
    arc (p 0) (p 2), arc (p 1) (p 2)} : Multiset ℝ) =
      {arc 0 (p 0), arc (p 1) (p 2), arc (p 0) (p 1),
        arc 0 (p 1), arc (p 0) (p 2), arc 0 (p 2)}
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  ac_rfl

private theorem B_mem {t : ℝ} (ht : t ∈ OB) : B t ∈ spectra 4 := by
  obtain ⟨hm, hlo, hhi⟩ := ht
  let x : ℝ := 1/12
  let y : ℝ := 3/12
  let z : ℝ := 7/12+t
  let p : E := ![x,y,z]
  refine ⟨hm.monotone, cfg p, ?_, ?_⟩
  · apply cfg_bounds
    · change 0 ≤ x; norm_num [x]
    · change x ≤ y; norm_num [x,y]
    · change y ≤ z; dsimp [y,z]; linarith
    · change z ≤ 1; dsimp [z]; linarith
  · change distances (cfg p) = (Finset.univ : Finset (Fin 6)).val.map (B t)
    rw [distancesFour, vectorSix]
    change ({arc 0 x, arc 0 y, arc 0 z, arc x y, arc x z, arc y z} : Multiset ℝ) =
      {arc 0 x, arc x y, arc 0 y, arc y z, arc 0 z, arc x z}
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl

private theorem A_coords {p : E} (hp : p ∈ OA) :
    A p 0 = p 0 ∧ A p 1 = p 2-p 1 ∧ A p 2 = p 1-p 0 ∧ A p 3 = p 1 := by
  obtain ⟨_, h0, h01, h12, _, h1, h21⟩ := hp
  exact ⟨arc_eq_sub h0.le (by linarith) |>.trans (sub_zero _),
    arc_eq_sub h12.le h21.le, arc_eq_sub h01.le (by linarith),
    arc_eq_sub (h0.le.trans h01.le) (by linarith) |>.trans (sub_zero _)⟩

private theorem B_coords {t : ℝ} (ht : t ∈ OB) :
    B t 0 = 1/12 ∧ B t 2 = 3/12 ∧ B t 3 = 4/12+t := by
  obtain ⟨_, hlo, hhi⟩ := ht
  change arc 0 (1/12 : ℝ) = 1/12 ∧ arc 0 (3/12 : ℝ) = 3/12 ∧
    arc (3/12) (7/12+t) = 4/12+t
  refine ⟨by norm_num [arc], by norm_num [arc], ?_⟩
  rw [arc_eq_sub (by linarith) (by linarith)]
  ring

private theorem A_injective : Function.Injective (fun p : OA => A p.val) := by
  intro p q h
  obtain ⟨hp0, hp1, _, hp3⟩ := A_coords p.property
  obtain ⟨hq0, hq1, _, hq3⟩ := A_coords q.property
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hp0.symm.trans (congrFun h 0) |>.trans hq0
  · exact hp3.symm.trans (congrFun h 3) |>.trans hq3
  · have e1 := congrFun h 1
    have e3 := congrFun h 3
    change A p.val 1 = A q.val 1 at e1
    change A p.val 3 = A q.val 3 at e3
    rw [hp1, hq1] at e1
    rw [hp3, hq3] at e3
    change p.val 2 = q.val 2
    linarith

private theorem exceptional_noChart (inv : H2) :
    ∃ h : exceptional ∈ spectra 4,
      ¬ ∃ (U : TopologicalSpace.Opens (spectra 4))
          (W : TopologicalSpace.Opens {v : E | 0 ≤ v 0}),
        (⟨exceptional, h⟩ : spectra 4) ∈ U ∧ Nonempty (U ≃ₜ W) := by
  let f : OA → spectra 4 := fun p => ⟨A p.val, A_mem p.property⟩
  let g : OB → spectra 4 := fun t => ⟨B t.val, B_mem t.property⟩
  have hf : Continuous f :=
    (continuous_A.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g :=
    (continuous_B.comp continuous_subtype_val).subtype_mk _
  have hₐ : exceptional ∈ spectra 4 := A_at_zero ▸ A_mem a₀_mem
  have ha : f ⟨a₀, a₀_mem⟩ = ⟨exceptional, hₐ⟩ := Subtype.ext A_at_zero
  have hb : g ⟨0, zero_mem_OB⟩ = ⟨exceptional, hₐ⟩ := Subtype.ext B_at_zero
  refine ⟨hₐ, ?_⟩
  rintro ⟨U, W, hU, ⟨e⟩⟩
  let L : Set OA := f ⁻¹' (U : Set (spectra 4))
  let T : Set E := Subtype.val '' L
  have hT : IsOpen T := isOpen_OA.isOpenMap_subtype_val _ (U.isOpen.preimage hf)
  let lift : T → OA := fun p => ⟨p.val, by
    obtain ⟨q, _, hq⟩ := p.property
    exact hq ▸ q.property⟩
  have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hlift_mem (p : T) : f (lift p) ∈ U := by
    obtain ⟨q, hq, hpq⟩ := p.property
    have he : lift p = q := Subtype.ext hpq.symm
    rw [he]
    exact hq
  let F₁ : T → U := fun p => ⟨f (lift p), hlift_mem p⟩
  have hF₁ : Continuous F₁ := (hf.comp hlift).subtype_mk _
  have hiF₁ : Function.Injective F₁ := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z : OA => z.val) (A_injective (congrArg (fun u : U => u.val.val) hpq))
  let K : U → E := fun u => (e u).val.val
  have hK : Continuous K :=
    continuous_subtype_val.comp (continuous_subtype_val.comp e.continuous)
  have hiK : Function.Injective K :=
    Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)
  have openImage : IsOpen (range (K ∘ F₁)) :=
    inv T _ hT (hK.comp hF₁) (hiK.comp hiF₁)
  have eqPreimage : range F₁ = K ⁻¹' range (K ∘ F₁) := by
    ext u
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, hiK ht⟩
  have openRange : IsOpen (range F₁) := eqPreimage ▸ openImage.preimage hK
  let P : Set (spectra 4) := Subtype.val '' range F₁
  have hP : IsOpen P := U.isOpen.isOpenMap_subtype_val _ openRange
  have haT : a₀ ∈ T := by
    refine ⟨⟨a₀, a₀_mem⟩, ?_, rfl⟩
    change f ⟨a₀, a₀_mem⟩ ∈ U
    rw [ha]
    exact hU
  have heP : (⟨exceptional, hₐ⟩ : spectra 4) ∈ P := by
    refine ⟨F₁ ⟨a₀, haT⟩, ⟨_, rfl⟩, ?_⟩
    exact ha
  let V : Set ℝ := Subtype.val '' (g ⁻¹' P)
  have hV : IsOpen V := isOpen_OB.isOpenMap_subtype_val _ (hP.preimage hg)
  have hv₀ : 0 ∈ V := by
    refine ⟨⟨0, zero_mem_OB⟩, ?_, rfl⟩
    change g ⟨0, zero_mem_OB⟩ ∈ P
    rw [hb]
    exact heP
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hv₀)
  have hz : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨t, ht, htval⟩ := hball hz
  obtain ⟨y, ⟨q, rfl⟩, hq⟩ := ht
  have hcurve : A (lift q).val = B t.val := congrArg Subtype.val hq
  obtain ⟨a0, _, a2, a3⟩ := A_coords (lift q).property
  obtain ⟨b0, b2, b3⟩ := B_coords t.property
  have e0 := congrFun hcurve 0
  have e2 := congrFun hcurve 2
  have e3 := congrFun hcurve 3
  linarith


end

theorem main : H1 → H2 → type_of% @OMA.S_mo_164861.main := by
  intro h₁ h₂
  exact ⟨h₁, spectraThreeHomeomorph, exceptional_noChart h₂⟩

end OMA.R_mo_164861_R1
