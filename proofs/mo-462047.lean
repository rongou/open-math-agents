import OMAStatements.S_mo_462047
import Mathlib

open scoped ContDiff Manifold
open Manifold Set Filter Topology
namespace M462047

abbrev V := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev I := modelWithCornersSelf ℝ V
def vec (t a b : ℝ) : V := WithLp.toLp 2 ![t,a,b]
@[simp] theorem vec0 (t a b : ℝ) : vec t a b 0 = t := rfl
@[simp] theorem vec1 (t a b : ℝ) : vec t a b 1 = a := rfl
@[simp] theorem vec2 (t a b : ℝ) : vec t a b 2 = b := rfl

theorem vec_eta (v : V) : vec (v 0) (v 1) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

noncomputable def gm (u v : V) : V := vec (u 0 + v 0)
  (u 1 + Real.exp (u 0) * v 1) (u 2 + Real.exp (-u 0) * v 2)
noncomputable def gi (u : V) : V := vec (-u 0) (-Real.exp (-u 0) * u 1) (-Real.exp (u 0) * u 2)

noncomputable instance : Group V where
  mul := gm
  one := vec 0 0 0
  inv := gi
  mul_assoc u v w := by
    change gm (gm u v) w = gm u (gm v w)
    simp [gm, Real.exp_add, neg_add_rev]
    congr 1 <;> ring
  one_mul u := by
    change gm (vec 0 0 0) u = u
    simpa [gm] using vec_eta u
  mul_one u := by
    change gm u (vec 0 0 0) = u
    simpa [gm] using vec_eta u
  inv_mul_cancel u := by
    change gm (gi u) u = vec 0 0 0
    simp [gm, gi]

@[simp] theorem mul0 (u v : V) : (u * v) 0 = u 0 + v 0 := rfl
@[simp] theorem mul1 (u v : V) : (u * v) 1 = u 1 + Real.exp (u 0) * v 1 := rfl
@[simp] theorem mul2 (u v : V) : (u * v) 2 = u 2 + Real.exp (-u 0) * v 2 := rfl
@[simp] theorem inv0 (u : V) : (u⁻¹) 0 = -u 0 := rfl
@[simp] theorem inv1 (u : V) : (u⁻¹) 1 = -Real.exp (-u 0) * u 1 := rfl
@[simp] theorem inv2 (u : V) : (u⁻¹) 2 = -Real.exp (u 0) * u 2 := rfl
@[simp] theorem one0 : (1 : V) 0 = 0 := rfl
@[simp] theorem one1 : (1 : V) 1 = 0 := rfl
@[simp] theorem one2 : (1 : V) 2 = 0 := rfl

theorem smooth_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t a b : E → ℝ}
    (ht : ContDiff ℝ ∞ t) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun u => vec (t u) (a u) (b u)) := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact ht
  · exact ha
  · exact hb

theorem smooth_gm : ContDiff ℝ ∞ (fun p : V × V => gm p.1 p.2) := by
  unfold gm
  apply smooth_vec <;> fun_prop

theorem smooth_gi : ContDiff ℝ ∞ gi := by
  unfold gi
  apply smooth_vec <;> fun_prop

instance : LieGroup I ∞ V where
  contMDiff_mul := smooth_gm.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  contMDiff_inv := smooth_gi.contMDiff

instance : IsTopologicalGroup V := topologicalGroup_of_lieGroup I ∞

abbrev axis (a b : ℝ) := vec 0 a b
abbrev line (t : ℝ) := vec t 0 0

@[simp] theorem conj_axis (g : V) (a b : ℝ) :
    g * axis a b * g⁻¹ = axis (Real.exp (g 0) * a) (Real.exp (-g 0) * b) := by
  have he (t : ℝ) : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  rw [← vec_eta (g * axis a b * g⁻¹)]
  simp
  congr 1
  · linear_combination -g 1 * he (g 0)
  · have he' := he (-g 0)
    rw [neg_neg] at he'
    linear_combination -g 2 * he'

@[simp] theorem axis_mul (a b c d : ℝ) : axis a b * axis c d = axis (a+c) (b+d) := by
  change gm _ _ = _
  simp [gm]

@[simp] theorem axis_inv (a b : ℝ) : (axis a b)⁻¹ = axis (-a) (-b) := by
  change gi _ = _
  simp [gi]

@[simp] theorem line_mul (s t : ℝ) : line s * line t = line (s+t) := by
  change gm _ _ = _
  simp [gm]

@[simp] theorem line_inv (t : ℝ) : (line t)⁻¹ = line (-t) := by
  change gi _ = _
  simp [gi]

noncomputable def c : ℝ := Real.log 2
@[simp] theorem ec : Real.exp c = 2 := Real.exp_log (by norm_num)
@[simp] theorem enc : Real.exp (-c) = 2⁻¹ := by rw [Real.exp_neg, ec]

noncomputable def coord : V →* Multiplicative ℝ where
  toFun v := Multiplicative.ofAdd (v 0)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem comm_mem {A : Type*} [Group A] (a b : A) : a*b*a⁻¹*b⁻¹ ∈ commutator A :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

theorem comm_coord {A : Type*} [Group A] {B : Type*} [CommGroup B] (g : A →* B) :
    commutator A ≤ g.ker := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a,b,rfl⟩
  simp [commutatorElement_def]

theorem axis_comm (a b : ℝ) :
    line c * axis a (-2*b) * (line c)⁻¹ * (axis a (-2*b))⁻¹ = axis a b := by
  rw [conj_axis, axis_inv, axis_mul]
  simp
  congr 1 <;> ring

theorem map_axis0 (F : V →* V) (a b : ℝ) : F (axis a b) 0 = 0 := by
  rw [← axis_comm a b, map_mul, map_mul, map_mul, map_inv, map_inv]
  exact comm_coord coord (comm_mem _ _)

theorem map_axis_eta (F : V →* V) (a b : ℝ) :
    F (axis a b) = axis (F (axis a b) 1) (F (axis a b) 2) := by
  simpa only [map_axis0] using (vec_eta (F (axis a b))).symm

theorem eig (F : V →* V) (a : ℝ) :
    (Real.exp (F (line c) 0) - 2) * F (axis a 0) 1 = 0 ∧
    (Real.exp (-F (line c) 0) - 2) * F (axis a 0) 2 = 0 := by
  have h : line c * axis a 0 * (line c)⁻¹ = axis a 0 * axis a 0 := by
    rw [conj_axis, axis_mul]
    simp [two_mul]
  have hh := congrArg (fun x => F x) h
  simp only [map_mul, map_inv] at hh
  rw [map_axis_eta F a 0, conj_axis, axis_mul] at hh
  constructor
  · have h1 := congrArg (fun v : V => v 1) hh
    simp only [vec1] at h1
    linarith
  · have h2 := congrArg (fun v : V => v 2) hh
    simp only [vec2] at h2
    linarith

theorem sign_cases (F : V →* V) (hF : Function.Injective F) :
    F (line c) 0 = c ∨ F (line c) 0 = -c := by
  obtain ⟨h1,h2⟩ := eig F 1
  rcases mul_eq_zero.mp h1 with h | h
  · exact Or.inl (Real.exp_injective (by rw [ec]; linarith))
  rcases mul_eq_zero.mp h2 with h' | h'
  · have hh : -F (line c) 0 = c := Real.exp_injective (by rw [ec]; linarith)
    exact Or.inr (by linarith)
  · have he : F (axis 1 0) = F 1 := by
      rw [map_axis_eta F 1 0, h, h', map_one]
      rfl
    have hc := congrArg (fun v : V => v 1) (hF he)
    norm_num at hc

theorem fixed_axis (F : V →* V) (hF : F (line c) 0 = c) (a : ℝ) :
    F (axis a 0) = axis (F (axis a 0) 1) 0 := by
  have hh := (eig F a).2
  rw [hF, enc] at hh
  have hz : F (axis a 0) 2 = 0 := (mul_eq_zero.mp hh).resolve_left (by norm_num)
  simpa only [hz] using map_axis_eta F a 0

noncomputable def reflV (v : V) : V := vec (-v 0) (v 2) (v 1)

@[simp] theorem reflV_sq (v : V) : reflV (reflV v) = v := by
  simpa only [reflV, vec0, vec1, vec2, neg_neg] using vec_eta v

noncomputable def flip : V ≃* V where
  toFun := reflV
  invFun := reflV
  left_inv := reflV_sq
  right_inv := reflV_sq
  map_mul' u v := by
    change reflV (gm u v) = gm (reflV u) (reflV v)
    simp [gm, reflV, neg_add_rev, add_comm]

@[simp] theorem flip_sq (v : V) : flip (flip v) = v := reflV_sq v
@[simp] theorem flip_line (t : ℝ) : flip (line t) = line (-t) := rfl

theorem smooth_flip : ContMDiff I I ∞ flip := by
  apply ContDiff.contMDiff
  change ContDiff ℝ ∞ reflV
  unfold reflV
  apply smooth_vec <;> fun_prop

abbrev W := V ⊕ V

def wi (e : Bool) (v : V) : W := if e then Sum.inr v else Sum.inl v
def tag (x : W) : Bool := x.elim (fun _ => false) (fun _ => true)
def pr (x : W) : V := x.elim id id

@[simp] theorem pr_wi (e : Bool) (v : V) : pr (wi e v) = v := by cases e <;> rfl
@[simp] theorem tag_wi (e : Bool) (v : V) : tag (wi e v) = e := by cases e <;> rfl
@[simp] theorem wi_eta (x : W) : wi (tag x) (pr x) = x := by cases x <;> rfl

theorem cases_w {p : W → Prop} (h : ∀ (e : Bool) (v : V), p (wi e v)) (x : W) : p x := by
  simpa only [wi_eta] using h (tag x) (pr x)

noncomputable def twist (e : Bool) (v : V) : V := if e then flip v else v

@[simp] theorem twist_false (v : V) : twist false v = v := rfl
@[simp] theorem twist_true (v : V) : twist true v = flip v := rfl
@[simp] theorem twist_one (e : Bool) : twist e 1 = 1 := by cases e <;> simp

noncomputable def wm (x y : W) : W := wi (xor (tag x) (tag y)) (pr x * twist (tag x) (pr y))
noncomputable def wn (x : W) : W := wi (tag x) (twist (tag x) (pr x)⁻¹)

@[simp] theorem wm_wi (e f : Bool) (u v : V) : wm (wi e u) (wi f v) = wi (xor e f) (u * twist e v) := by
  simp [wm]
@[simp] theorem wn_wi (e : Bool) (u : V) : wn (wi e u) = wi e (twist e u⁻¹) := by simp [wn]

noncomputable instance : Group W where
  mul := wm
  one := wi false 1
  inv := wn
  mul_assoc := by
    intro x y z
    induction x using cases_w with | h e x =>
      induction y using cases_w with | h f y =>
        induction z using cases_w with | h g z =>
          change wm (wm (wi e x) (wi f y)) (wi g z) = wm (wi e x) (wm (wi f y) (wi g z))
          cases e <;> cases f <;> cases g <;> simp [mul_assoc]
  one_mul := by
    intro x
    induction x using cases_w with | h e x =>
      change wm (wi false 1) (wi e x) = wi e x
      cases e <;> simp
  mul_one := by
    intro x
    induction x using cases_w with | h e x =>
      change wm (wi e x) (wi false 1) = wi e x
      cases e <;> simp
  inv_mul_cancel := by
    intro x
    induction x using cases_w with | h e x =>
      change wm (wn (wi e x)) (wi e x) = wi false 1
      cases e <;> simp

theorem smooth_wi (e : Bool) : ContMDiff I I ∞ (wi e) := by
  cases e
  · exact ContMDiff.inl
  · exact ContMDiff.inr

theorem smooth_pr : ContMDiff I I ∞ pr := contMDiff_id.sumElim contMDiff_id

theorem cont_tag : Continuous tag := continuous_const.sumElim continuous_const

theorem tag_freq (x : W) : ∀ᶠ y in 𝓝 x, tag y = tag x :=
  cont_tag.continuousAt ((isOpen_discrete ({tag x} : Set Bool)).mem_nhds (by simp))

theorem smooth_twist (e : Bool) : ContMDiff I I ∞ (twist e) := by
  cases e
  · exact contMDiff_id
  · exact smooth_flip

instance : LieGroup I ∞ W where
  contMDiff_mul := by
    intro p
    have hs : ContMDiff (I.prod I) I ∞ (fun z : W × W =>
        wi (xor (tag p.1) (tag p.2)) (pr z.1 * twist (tag p.1) (pr z.2))) :=
      (smooth_wi _).comp ((smooth_pr.comp contMDiff_fst).mul ((smooth_twist _).comp (smooth_pr.comp contMDiff_snd)))
    apply hs.contMDiffAt.congr_of_eventuallyEq
    have h₁ : ∀ᶠ q : W × W in 𝓝 p, tag q.1 = tag p.1 := continuous_fst.continuousAt (tag_freq p.1)
    have h₂ : ∀ᶠ q : W × W in 𝓝 p, tag q.2 = tag p.2 := continuous_snd.continuousAt (tag_freq p.2)
    filter_upwards [h₁,h₂] with q hq hq'
    change wi (xor (tag q.1) (tag q.2)) (pr q.1 * twist (tag q.1) (pr q.2)) = _
    rw [hq,hq']
  contMDiff_inv := by
    intro p
    have hs : ContMDiff I I ∞ (fun z : W => wi (tag p) (twist (tag p) (pr z)⁻¹)) :=
      (smooth_wi _).comp ((smooth_twist _).comp smooth_pr.inv)
    apply hs.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [tag_freq p] with q hq
    change wi (tag q) (twist (tag q) (pr q)⁻¹) = _
    rw [hq]

noncomputable def inc : V →* W where
  toFun := wi false
  map_one' := rfl
  map_mul' _ _ := rfl

theorem tag_mul (x y : W) : tag (x*y) = xor (tag x) (tag y) := by change tag (wm x y) = _; simp [wm]
theorem tag_inv (x : W) : tag x⁻¹ = tag x := by change tag (wn x) = _; simp [wn]

theorem inc_range : inc.range = commutator W := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have hl (t : ℝ) : inc (line t) ∈ commutator W := by
      have h := comm_mem (wi true 1) (inc (line (-t/2)))
      change wm (wm (wm (wi true 1) (wi false (line (-t/2)))) (wn (wi true 1)))
          (wn (wi false (line (-t/2)))) ∈ _ at h
      have he : -(-t/2) + -(-t/2) = t := by ring
      change wi false (line t) ∈ commutator W
      simpa [he] using h
    have ha (a b : ℝ) : inc (axis a b) ∈ commutator W := by
      rw [← axis_comm a b, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact comm_mem _ _
    have hv : v = axis (v 1) (v 2) * line (v 0) := by
      change v = gm _ _
      simpa [gm] using (vec_eta v).symm
    rw [hv, map_mul]
    exact Subgroup.mul_mem _ (ha _ _) (hl _)
  · rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x,y,rfl⟩
    have h : tag (x*y*x⁻¹*y⁻¹) = false := by
      simp only [tag_mul, tag_inv]
      cases tag x <;> cases tag y <;> rfl
    refine ⟨pr (x*y*x⁻¹*y⁻¹), ?_⟩
    change wi false (pr (x*y*x⁻¹*y⁻¹)) = _
    rw [← h, wi_eta, commutatorElement_def]

theorem lift_some {X Y Z : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    {f : Y → Z} (hf : Continuous f) (hi : Function.Injective f)
    {g : X → Y} (hg : Continuous (f ∘ g)) : ∃ x, ContinuousAt g x := by
  let s (n : ℕ) := (f ∘ g) ⁻¹' (f '' compactCovering Y n)
  have hc (n : ℕ) : IsClosed (s n) := ((isCompact_compactCovering Y n).image hf).isClosed.preimage hg
  have hu : ⋃ n, s n = univ := by
    apply eq_univ_of_forall
    intro x
    have h : g x ∈ ⋃ n, compactCovering Y n := by rw [iUnion_compactCovering]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n, g x, hn, rfl⟩
  obtain ⟨x, hx⟩ := (dense_iUnion_interior_of_closed hc hu).nonempty
  obtain ⟨n, hx⟩ := mem_iUnion.mp hx
  have hs : ∀ y ∈ s n, g y ∈ compactCovering Y n := by
    rintro y ⟨z, hz, he⟩
    exact (hi he) ▸ hz
  let : CompactSpace (compactCovering Y n) := isCompact_iff_compactSpace.mp (isCompact_compactCovering Y n)
  let q : compactCovering Y n → Z := fun y => f y
  have hq : IsEmbedding q := ((hf.comp continuous_subtype_val).isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding
  have hc' : ContinuousOn g (s n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g' : s n → compactCovering Y n := fun y => ⟨g y, hs y y.property⟩
    exact continuous_subtype_val.comp (hq.continuous_iff.mpr (hg.comp continuous_subtype_val) : Continuous g')
  exact ⟨x, hc'.continuousAt (mem_interior_iff_mem_nhds.mp hx)⟩

theorem cont_hom_some {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (f : A →* B)
    {a : A} (ha : ContinuousAt f a) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh : ContinuousAt (fun z => a * x⁻¹ * z) x := by fun_prop
  have hx : a * x⁻¹ * x = a := by group
  have h := ha.comp_of_eq hh hx
  have hh' : ContinuousAt (fun z => (f (a * x⁻¹))⁻¹ * f (a * x⁻¹ * z)) x := continuousAt_const.mul h
  simpa only [map_mul, inv_mul_cancel_left] using hh'

section
variable {K : Type*} [Group K] (f : V →* K) [f.range.Normal]

noncomputable def ca (k : K) (x : V) : V :=
  ((inferInstance : f.range.Normal).conj_mem (f x) ⟨x,rfl⟩ k).choose

@[simp] theorem ca_eq (k : K) (x : V) : f (ca f k x) = k * f x * k⁻¹ :=
  ((inferInstance : f.range.Normal).conj_mem (f x) ⟨x,rfl⟩ k).choose_spec

theorem ca_mul_act (hi : Function.Injective f) (k l : K) (x : V) : ca f (k*l) x = ca f k (ca f l x) := by
  apply hi
  simp only [ca_eq]
  group

@[simp] theorem ca_one_act (hi : Function.Injective f) (x : V) : ca f 1 x = x := by
  apply hi
  simp

noncomputable def caHom (hi : Function.Injective f) (k : K) : V →* V where
  toFun := ca f k
  map_one' := hi (by simp)
  map_mul' x y := hi (by simp only [map_mul, ca_eq]; group)

theorem ca_inj (hi : Function.Injective f) (k : K) : Function.Injective (ca f k) := by
  intro x y h
  have h' := congrArg (ca f k⁻¹) h
  rw [← ca_mul_act f hi, ← ca_mul_act f hi, inv_mul_cancel, ca_one_act f hi, ca_one_act f hi] at h'
  exact h'

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]

theorem ca_cont (hi : Function.Injective f) (hf : Continuous f) (k : K) : Continuous (ca f k) := by
  have h : Continuous (f ∘ ca f k) := by
    simp only [Function.comp_def, ca_eq]
    exact (continuous_const.mul hf).mul continuous_const
  obtain ⟨x, hx⟩ := lift_some hf hi h
  exact cont_hom_some (caHom f hi k) hx

theorem ca_orbit [BaireSpace K] (hi : Function.Injective f) (hf : Continuous f) (g : V) : Continuous (fun k => ca f k g) := by
  have h : Continuous (f ∘ (fun k => ca f k g)) := by simp only [Function.comp_def, ca_eq]; fun_prop
  obtain ⟨a, ha⟩ := lift_some hf hi h
  apply continuous_iff_continuousAt.mpr
  intro k
  let l := k * a⁻¹
  have hla : l⁻¹ * k = a := by dsimp [l]; group
  have hc : ContinuousAt (fun z : K => l⁻¹ * z) k := by fun_prop
  have hall := (ca_cont f hi hf l).continuousAt.comp (ha.comp_of_eq hc hla)
  change ContinuousAt (fun z => ca f l (ca f (l⁻¹ * z) g)) k at hall
  simpa only [← ca_mul_act f hi, mul_inv_cancel_left] using hall

theorem ca_sign [BaireSpace K] [ConnectedSpace K] (hi : Function.Injective f) (hf : Continuous f) (k : K) :
    ca f k (line c) 0 = c := by
  let φ : K → ℝ := fun l => ca f l (line c) 0
  have hφ : Continuous φ := (PiLp.continuous_apply 2 _ 0).comp (ca_orbit f hi hf _)
  have hcases (l : K) : φ l = c ∨ φ l = -c := sign_cases (caHom f hi l) (ca_inj f hi l)
  have hc : 0 < c := Real.log_pos (by norm_num)
  let s := { l : K | φ l = c }
  have hsc : IsClosed s := isClosed_eq hφ continuous_const
  have hn : sᶜ = { l : K | φ l = -c } := by
    ext l
    change (¬ φ l = c) ↔ φ l = -c
    rcases hcases l with h | h <;> rw [h] <;> constructor <;> intro hh <;> first | rfl | linarith | contradiction
  have hso : IsOpen s := by
    rw [← isClosed_compl_iff, hn]
    exact isClosed_eq hφ continuous_const
  have h1 : (1 : K) ∈ s := by change ca f 1 (line c) 0 = c; rw [ca_one_act f hi]; rfl
  change k ∈ s
  rw [IsClopen.eq_univ ⟨hsc,hso⟩ ⟨1,h1⟩]
  exact mem_univ k

theorem ca_scale [BaireSpace K] [ConnectedSpace K] (hi : Function.Injective f) (hf : Continuous f) (k : K) (a : ℝ) :
    ca f k (axis a 0) = axis (a * ca f k (axis 1 0) 1) 0 := by
  let F := caHom f hi k
  have hF : F (line c) 0 = c := ca_sign f hi hf k
  let A : ℝ →+ ℝ := {
    toFun := fun r => F (axis r 0) 1
    map_zero' := by change F 1 1 = 0; rw [map_one]; rfl
    map_add' := by
      intro r s
      change F (axis (r+s) 0) 1 = _
      have haa : axis (r+s) 0 = axis r 0 * axis s 0 := by simp
      rw [haa, map_mul, mul1, map_axis0, Real.exp_zero, one_mul] }
  have hA : Continuous A := by
    have hm : Continuous (fun r : ℝ => axis r 0) := (smooth_vec contDiff_const contDiff_id contDiff_const).continuous
    exact (PiLp.continuous_apply 2 _ 1).comp ((ca_cont f hi hf k).comp hm)
  have h := map_real_smul A hA a (1 : ℝ)
  change F (axis (a * 1) 0) 1 = a * F (axis 1 0) 1 at h
  rw [mul_one] at h
  change F (axis a 0) = axis (a * F (axis 1 0) 1) 0
  rw [fixed_axis F hF a, h]

theorem no_connected_integral [BaireSpace K] [ConnectedSpace K] (hi : Function.Injective f) (hf : Continuous f)
    (hr : f.range = commutator K) : False := by
  let r : K → ℝ := fun k => ca f k (axis 1 0) 1
  have hr1 : r 1 = 1 := by change ca f 1 (axis 1 0) 1 = 1; rw [ca_one_act f hi]; rfl
  have hscale (k : K) (a : ℝ) : ca f k (axis a 0) = axis (a * r k) 0 := ca_scale f hi hf k a
  have hmul (k l : K) : r (k*l) = r k * r l := by
    change ca f (k*l) (axis 1 0) 1 = _
    rw [ca_mul_act f hi, hscale l, hscale k, vec1, one_mul, mul_comm]
  have hne (k : K) : r k ≠ 0 := by
    intro h
    have hh := hmul k k⁻¹
    rw [mul_inv_cancel, hr1, h, zero_mul] at hh
    exact one_ne_zero hh
  let χ : K →* ℝˣ := {
    toFun := fun k => Units.mk0 (r k) (hne k)
    map_one' := Units.ext hr1
    map_mul' := fun k l => Units.ext (hmul k l) }
  have hker : χ (f (line c)) = 1 := comm_coord χ (hr ▸ ⟨line c,rfl⟩)
  have he : ca f (f (line c)) (axis 1 0) = axis 2 0 := by
    apply hi
    rw [ca_eq, ← map_inv, ← map_mul, ← map_mul, conj_axis]
    simp
  have hval := congrArg (fun x : ℝˣ => (x : ℝ)) hker
  change ca f (f (line c)) (axis 1 0) 1 = 1 at hval
  rw [he, vec1] at hval
  norm_num at hval

end
end M462047

open M462047 OMA.S_mo_462047

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462047.main) := by
  intro h
  have hw : AdmitsIntegral (d := 3) V false := by
    refine ⟨3, W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ?_, inc, Sum.inl_injective, inc_range, smooth_wi false⟩
    intro hb
    cases hb
  obtain ⟨Kdim, K, gK, tK, cK, t2, sc, lg, conn, f, hi, hr, hf⟩ := h 3 V inferInstance hw
  letI := gK
  letI := tK
  letI := cK
  letI := t2
  letI := sc
  letI := lg
  letI := conn rfl
  let : LocallyCompactSpace K := ChartedSpace.locallyCompactSpace (Euclidean Kdim) K
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup (model Kdim) ∞
  let : f.range.Normal := hr.symm ▸ inferInstanceAs (commutator K).Normal
  exact no_connected_integral f hi hf.continuous hr