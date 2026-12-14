import OMAStatements.S_mo_122221

open CategoryTheory Opposite

namespace MO122221
noncomputable section

/-! ## Part 1: The monoid M, free group G = FreeGroup (Fin 5), injection, and group completion -/

abbrev Sym := Fin 5

def sb0 : Sym := 0
def sb1 : Sym := 1
def sc0 : Sym := 2
def sc1 : Sym := 3
def st  : Sym := 4

def wb0 : FreeMonoid Sym := FreeMonoid.ofList [sb0]
def wb1 : FreeMonoid Sym := FreeMonoid.ofList [sb1]
def wc0 : FreeMonoid Sym := FreeMonoid.ofList [sc0]
def wc1 : FreeMonoid Sym := FreeMonoid.ofList [sc1]
def wa0 : FreeMonoid Sym := FreeMonoid.ofList [sb0, st]
def wa1 : FreeMonoid Sym := FreeMonoid.ofList [sb1, st]
def wd0 : FreeMonoid Sym := FreeMonoid.ofList [st, sc0]
def wd1 : FreeMonoid Sym := FreeMonoid.ofList [st, sc1]

def MSub : Submonoid (FreeMonoid Sym) :=
  Submonoid.closure {wb0, wb1, wc0, wc1, wa0, wa1, wd0, wd1}

abbrev M : Type := MSub
abbrev G : Type := FreeGroup Sym

def mb0 : M := ⟨wb0, Submonoid.subset_closure (by simp)⟩
def mb1 : M := ⟨wb1, Submonoid.subset_closure (by simp)⟩
def mc0 : M := ⟨wc0, Submonoid.subset_closure (by simp)⟩
def mc1 : M := ⟨wc1, Submonoid.subset_closure (by simp)⟩
def ma0 : M := ⟨wa0, Submonoid.subset_closure (by simp)⟩
def ma1 : M := ⟨wa1, Submonoid.subset_closure (by simp)⟩
def md0 : M := ⟨wd0, Submonoid.subset_closure (by simp)⟩
def md1 : M := ⟨wd1, Submonoid.subset_closure (by simp)⟩

lemma ma0_mul_mc0 : ma0 * mc0 = mb0 * md0 := rfl
lemma ma0_mul_mc1 : ma0 * mc1 = mb0 * md1 := rfl
lemma ma1_mul_mc0 : ma1 * mc0 = mb1 * md0 := rfl
lemma ma1_mul_mc1 : ma1 * mc1 = mb1 * md1 := rfl

/-- Canonical monoid homomorphism from FreeMonoid Sym to FreeGroup Sym. -/
def freeMonoidToFreeGroup : FreeMonoid Sym →* G :=
  FreeMonoid.lift FreeGroup.of

lemma freeMonoidToFreeGroup_ofList (L : List Sym) :
    freeMonoidToFreeGroup (FreeMonoid.ofList L) = FreeGroup.mk (L.map (fun x => (x, true))) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have hcons : FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t := rfl
    rw [hcons, map_mul, ih]
    simp [freeMonoidToFreeGroup, FreeGroup.of, FreeGroup.mul_mk]

lemma freeGroup_isReduced_pos (L : List Sym) :
    FreeGroup.IsReduced (L.map (fun x => (x, true))) := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a t ih =>
    cases t with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b t' =>
      rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
      exact ⟨fun _ => rfl, ih⟩

lemma freeGroup_reduce_pos (L : List Sym) :
    FreeGroup.reduce (L.map (fun x => (x, true))) = L.map (fun x => (x, true)) :=
  (freeGroup_isReduced_pos L).reduce_eq

lemma freeMonoidToFreeGroup_injective : Function.Injective freeMonoidToFreeGroup := by
  intro x y h
  have hx := freeMonoidToFreeGroup_ofList (FreeMonoid.toList x)
  have hy := freeMonoidToFreeGroup_ofList (FreeMonoid.toList y)
  simp only [FreeMonoid.ofList_toList] at hx hy
  rw [hx, hy] at h
  have hw := congr_arg FreeGroup.toWord h
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, freeGroup_reduce_pos, freeGroup_reduce_pos] at hw
  have hL : FreeMonoid.toList x = FreeMonoid.toList y :=
    List.map_injective_iff.mpr (fun _ _ h' => (Prod.mk.inj h').1) hw
  exact FreeMonoid.toList.injective hL

/-- The embedding ι : M →* G. -/
def ι : M →* G := freeMonoidToFreeGroup.comp MSub.subtype

lemma ι_injective : Function.Injective ι :=
  freeMonoidToFreeGroup_injective.comp Subtype.val_injective

lemma ι_mb0 : ι mb0 = FreeGroup.of sb0 := by
  simp [ι, mb0, wb0, freeMonoidToFreeGroup, FreeGroup.of]

lemma ι_mb1 : ι mb1 = FreeGroup.of sb1 := by
  simp [ι, mb1, wb1, freeMonoidToFreeGroup, FreeGroup.of]

lemma ι_mc0 : ι mc0 = FreeGroup.of sc0 := by
  simp [ι, mc0, wc0, freeMonoidToFreeGroup, FreeGroup.of]

lemma ι_mc1 : ι mc1 = FreeGroup.of sc1 := by
  simp [ι, mc1, wc1, freeMonoidToFreeGroup, FreeGroup.of]

lemma ι_ma0 : ι ma0 = FreeGroup.of sb0 * FreeGroup.of st := by
  simp [ι, ma0, wa0, freeMonoidToFreeGroup, FreeGroup.of, FreeGroup.mul_mk]

lemma ι_ma1 : ι ma1 = FreeGroup.of sb1 * FreeGroup.of st := by
  simp [ι, ma1, wa1, freeMonoidToFreeGroup, FreeGroup.of, FreeGroup.mul_mk]

lemma ι_md0 : ι md0 = FreeGroup.of st * FreeGroup.of sc0 := by
  simp [ι, md0, wd0, freeMonoidToFreeGroup, FreeGroup.of, FreeGroup.mul_mk]

lemma ι_md1 : ι md1 = FreeGroup.of st * FreeGroup.of sc1 := by
  simp [ι, md1, wd1, freeMonoidToFreeGroup, FreeGroup.of, FreeGroup.mul_mk]

lemma isGroupCompletion_ι : OMA.S_mo_122221.IsGroupCompletion ι := by
  intro H _ f
  let genMap : Sym → H := ![f mb0, f mb1, f mc0, f mc1, (f mb0)⁻¹ * f ma0]
  have e : ∀ {x y z w : H}, x * y = z * w → z⁻¹ * x * y = w := fun h => by
    rw [mul_assoc, h, inv_mul_cancel_left]
  have h00 := e (by rw [← map_mul, ← map_mul, ma0_mul_mc0] : f ma0 * f mc0 = f mb0 * f md0)
  have h01 := e (by rw [← map_mul, ← map_mul, ma0_mul_mc1] : f ma0 * f mc1 = f mb0 * f md1)
  have h10 : f mb1 * ((f mb0)⁻¹ * f ma0) = f ma1 := mul_right_cancel (b := f mc0) (by
    rw [mul_assoc, h00, ← map_mul, ← map_mul, ma1_mul_mc0])
  let P : M → Prop := fun m => FreeGroup.lift genMap (ι m) = f m
  have hg : P mb0 ∧ P mb1 ∧ P mc0 ∧ P mc1 ∧ P ma0 ∧ P ma1 ∧ P md0 ∧ P md1 := by
    simp only [P, ι_mb0, ι_mb1,
      ι_mc0, ι_mc1, ι_ma0, ι_ma1, ι_md0, ι_md1, map_mul, FreeGroup.lift_apply_of]
    exact ⟨rfl, rfl, rfl, rfl, mul_inv_cancel_left _ _, h10, h00, h01⟩
  refine ⟨FreeGroup.lift genMap, ?_, fun g hg' => FreeGroup.ext_hom _ _ fun s => ?_⟩
  · ext ⟨x, hx⟩
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h1, h2, h3, h4, h5, h6, h7, h8]
    | one => exact map_one _ |>.trans (map_one f).symm
    | mul x y hx hy ihx ihy =>
      have hmul : (⟨x * y, MSub.mul_mem hx hy⟩ : M) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [hmul, map_mul, map_mul, ihx, ihy]
  · have hval := fun m => DFunLike.congr_fun hg' m
    simp only [MonoidHom.coe_comp, Function.comp_apply] at hval
    fin_cases s
    · simpa [sb0, ι_mb0, genMap] using hval mb0
    · simpa [sb1, ι_mb1, genMap] using hval mb1
    · simpa [sc0, ι_mc0, genMap] using hval mc0
    · simpa [sc1, ι_mc1, genMap] using hval mc1
    · rw [FreeGroup.lift_apply_of]
      show g (FreeGroup.of st) = (f mb0)⁻¹ * f ma0
      rw [← hval mb0, ← hval ma0, ι_mb0, ι_ma0, map_mul, inv_mul_cancel_left]

/-- Word properties of M: every element is a list of Fin 5, never equal to [st]. -/
lemma M_toList_ne_st (x : M) : FreeMonoid.toList x.1 ≠ [st] := by
  rcases x with ⟨w, hw⟩
  induction hw using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | one => decide
  | mul u v hu hv ihu ihv =>
    intro h
    change FreeMonoid.toList u ++ FreeMonoid.toList v = [st] at h
    rcases List.append_eq_singleton_iff.mp h with ⟨_, hv1⟩ | ⟨hu1, _⟩
    · exact ihv hv1
    · exact ihu hu1

lemma M_mul_eq_one_iff (x y : M) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    have hL : FreeMonoid.toList x.1 ++ FreeMonoid.toList y.1 = [] :=
      congr_arg (fun z : M => FreeMonoid.toList z.1) h
    rcases List.append_eq_nil_iff.mp hL with ⟨hx, hy⟩
    exact ⟨Subtype.ext (FreeMonoid.toList.injective hx),
      Subtype.ext (FreeMonoid.toList.injective hy)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Predicate: word starts with sc0 (= 2). -/
def startsWithC0 (x : M) : Prop :=
  (FreeMonoid.toList x.1).head? = some sc0

instance (x : M) : Decidable (startsWithC0 x) :=
  inferInstanceAs (Decidable ((FreeMonoid.toList x.1).head? = some sc0))

/-- Predicate: word ends with [sb0, st] (= [0, 4]). -/
def endsWithA0 (x : M) : Prop :=
  (FreeMonoid.toList x.1).reverse.take 2 = [st, sb0]

instance (x : M) : Decidable (endsWithA0 x) :=
  inferInstanceAs (Decidable ((FreeMonoid.toList x.1).reverse.take 2 = [st, sb0]))

lemma startsWithC0_mul (x y : M) (hx : x ≠ 1) :
    startsWithC0 (x * y) ↔ startsWithC0 x := by
  have hxnil : FreeMonoid.toList x.1 ≠ [] := fun h =>
    hx (Subtype.ext (FreeMonoid.toList.injective h))
  unfold startsWithC0
  change (FreeMonoid.toList x.1 ++ FreeMonoid.toList y.1).head? = some sc0 ↔
    (FreeMonoid.toList x.1).head? = some sc0
  cases h : FreeMonoid.toList x.1 with
  | nil => exact absurd h hxnil
  | cons a t => simp

lemma endsWithA0_mul (x y : M) (hy : y ≠ 1) :
    endsWithA0 (x * y) ↔ endsWithA0 y := by
  have hynil : FreeMonoid.toList y.1 ≠ [] := fun h =>
    hy (Subtype.ext (FreeMonoid.toList.injective h))
  have hyst : FreeMonoid.toList y.1 ≠ [st] := M_toList_ne_st y
  unfold endsWithA0
  change (FreeMonoid.toList x.1 ++ FreeMonoid.toList y.1).reverse.take 2 = [st, sb0] ↔
    (FreeMonoid.toList y.1).reverse.take 2 = [st, sb0]
  rw [List.reverse_append]
  cases hr : (FreeMonoid.toList y.1).reverse with
  | nil =>
    exact absurd (List.reverse_eq_nil_iff.mp hr) hynil
  | cons a t =>
    cases t with
    | nil =>
      have hy1 : FreeMonoid.toList y.1 = [a] := by
        simpa using congr_arg List.reverse hr
      have ha : a ≠ st := fun h => hyst (by rw [hy1, h])
      cases hx : (FreeMonoid.toList x.1).reverse with
      | nil => simp
      | cons b s =>
        simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
        constructor
        · intro h; exact absurd (List.cons.inj h).1 ha
        · intro h; exact absurd (List.cons.inj h).1 ha
    | cons b s =>
      simp

/-! ## Part 2: The octahedron Oct, its boundary OctBd, the degree-1 map qMap, and gMap ~ id -/

abbrev Vec3 := Fin 3 → ℝ

def norm1 (v : Vec3) : ℝ := |v 0| + |v 1| + |v 2|

lemma norm1_nonneg (v : Vec3) : 0 ≤ norm1 v := by
  unfold norm1
  positivity

lemma norm1_eq_zero_iff (v : Vec3) : norm1 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold norm1 at h
    have h0 : |v 0| = 0 := by linarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    have h1 : |v 1| = 0 := by linarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    have h2 : |v 2| = 0 := by linarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    ext i
    fin_cases i
    · exact abs_eq_zero.mp h0
    · exact abs_eq_zero.mp h1
    · exact abs_eq_zero.mp h2
  · rintro rfl
    simp [norm1]

lemma norm1_pos_of_ne_zero {v : Vec3} (hv : v ≠ 0) : 0 < norm1 v :=
  lt_of_le_of_ne (norm1_nonneg v) (fun h => hv ((norm1_eq_zero_iff v).mp h.symm))

lemma norm1_smul (c : ℝ) (v : Vec3) : norm1 (c • v) = |c| * norm1 v := by
  simp only [norm1, Pi.smul_apply, smul_eq_mul, abs_mul]
  ring

lemma norm1_neg (v : Vec3) : norm1 (-v) = norm1 v := by
  simp [norm1]

lemma continuous_norm1 : Continuous norm1 := by
  unfold norm1
  fun_prop

abbrev Oct := { v : Vec3 // norm1 v ≤ 1 }
abbrev OctBd := { v : Vec3 // norm1 v = 1 }

def octBdIncl : C(OctBd, Oct) :=
  ⟨fun v => ⟨v.1, le_of_eq v.2⟩, by fun_prop⟩

def pStar : Vec3 := ![1 / 4, 1 / 4, 1 / 2]
def pZero : Vec3 := -pStar

lemma norm1_pStar : norm1 pStar = 1 := by
  simp [norm1, pStar]
  norm_num

lemma norm1_pZero : norm1 pZero = 1 := by
  rw [pZero, norm1_neg, norm1_pStar]

def pZeroBd : OctBd := ⟨pZero, norm1_pZero⟩

def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

lemma clamp01_of_le_zero {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01
  have h1 : min 1 x = x := min_eq_right (by linarith)
  rw [h1, max_eq_left h]

lemma clamp01_of_ge_one {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01
  rw [min_eq_left h, max_eq_right (by norm_num)]

lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01
  fun_prop

def dVec (ξ η : ℝ) : Vec3 := ![ξ, η, -(ξ + η)]

def wVec (u v : ℝ) : Vec3 :=
  let ξ := 2 * clamp01 u - 1
  let η := 2 * clamp01 v - 1
  let r := max |ξ| |η|
  (1 - 2 * r) • pStar + (1 - r) • dVec ξ η

lemma continuous_wVec : Continuous (fun p : ℝ × ℝ => wVec p.1 p.2) := by
  unfold wVec dVec
  have hc1 : Continuous (fun p : ℝ × ℝ => 2 * clamp01 p.1 - 1) :=
    (continuous_const.mul (continuous_clamp01.comp continuous_fst)).sub continuous_const
  have hc2 : Continuous (fun p : ℝ × ℝ => 2 * clamp01 p.2 - 1) :=
    (continuous_const.mul (continuous_clamp01.comp continuous_snd)).sub continuous_const
  have hr : Continuous (fun p : ℝ × ℝ => max |2 * clamp01 p.1 - 1| |2 * clamp01 p.2 - 1|) :=
    hc1.abs.max hc2.abs
  have hd : Continuous (fun p : ℝ × ℝ =>
      (![2 * clamp01 p.1 - 1, 2 * clamp01 p.2 - 1,
        -(2 * clamp01 p.1 - 1 + (2 * clamp01 p.2 - 1))] : Vec3)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact hc1
    · exact hc2
    · exact (hc1.add hc2).neg
  exact ((continuous_const.sub (continuous_const.mul hr)).smul continuous_const).add
    ((continuous_const.sub hr).smul hd)

lemma wVec_sum (u v : ℝ) :
    wVec u v 0 + wVec u v 1 + wVec u v 2 =
      1 - 2 * max |2 * clamp01 u - 1| |2 * clamp01 v - 1| := by
  simp only [wVec, dVec, pStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma wVec_ne_zero (u v : ℝ) : wVec u v ≠ 0 := by
  intro h
  set ξ := 2 * clamp01 u - 1
  set η := 2 * clamp01 v - 1
  set r := max |ξ| |η|
  have hsum := wVec_sum u v
  rw [h] at hsum
  simp only [Pi.zero_apply, add_zero] at hsum
  have hr : r = 1 / 2 := by linarith
  have h0 : wVec u v 0 = 0 := congr_fun h 0
  have h1 : wVec u v 1 = 0 := congr_fun h 1
  simp only [wVec, dVec, pStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  change (1 - 2 * r) * (1 / 4) + (1 - r) * ξ = 0 at h0
  change (1 - 2 * r) * (1 / 4) + (1 - r) * η = 0 at h1
  rw [hr] at h0 h1
  have hξ : ξ = 0 := by linarith
  have hη : η = 0 := by linarith
  have hr0 : r = 0 := by simp [r, hξ, hη]
  linarith

lemma wVec_boundary {u v : ℝ} (h : u ≤ 0 ∨ 1 ≤ u ∨ v ≤ 0 ∨ 1 ≤ v) :
    wVec u v = pZero := by
  set ξ := 2 * clamp01 u - 1
  set η := 2 * clamp01 v - 1
  have hξ_le : |ξ| ≤ 1 := by
    rcases clamp01_mem u with ⟨hu0, hu1⟩
    rw [abs_le]; constructor <;> linarith
  have hη_le : |η| ≤ 1 := by
    rcases clamp01_mem v with ⟨hv0, hv1⟩
    rw [abs_le]; constructor <;> linarith
  have hr1 : max |ξ| |η| = 1 := by
    have hmax_le : max |ξ| |η| ≤ 1 := max_le hξ_le hη_le
    have hmax_ge : 1 ≤ max |ξ| |η| := by
      rcases h with hu0 | hu1 | hv0 | hv1
      · have : clamp01 u = 0 := clamp01_of_le_zero hu0
        have : |ξ| = 1 := by simp [ξ, this]
        linarith [le_max_left |ξ| |η|]
      · have : clamp01 u = 1 := clamp01_of_ge_one hu1
        have : |ξ| = 1 := by rw [show ξ = 1 by rw [show ξ = 2 * clamp01 u - 1 from rfl, this]; norm_num]; norm_num
        linarith [le_max_left |ξ| |η|]
      · have : clamp01 v = 0 := clamp01_of_le_zero hv0
        have : |η| = 1 := by simp [η, this]
        linarith [le_max_right |ξ| |η|]
      · have : clamp01 v = 1 := clamp01_of_ge_one hv1
        have : |η| = 1 := by rw [show η = 1 by rw [show η = 2 * clamp01 v - 1 from rfl, this]; norm_num]; norm_num
        linarith [le_max_right |ξ| |η|]
    linarith
  change (1 - 2 * max |ξ| |η|) • pStar + (1 - max |ξ| |η|) • dVec ξ η = pZero
  rw [hr1]
  ext i
  simp [pZero]
  ring

def qMap (u v : ℝ) : OctBd :=
  ⟨(norm1 (wVec u v))⁻¹ • wVec u v, by
    rw [norm1_smul, abs_of_pos (inv_pos.mpr (norm1_pos_of_ne_zero (wVec_ne_zero u v)))]
    exact inv_mul_cancel₀ (ne_of_gt (norm1_pos_of_ne_zero (wVec_ne_zero u v)))⟩

lemma continuous_qMap : Continuous (fun p : ℝ × ℝ => qMap p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hinv : Continuous (fun p : ℝ × ℝ => (norm1 (wVec p.1 p.2))⁻¹) :=
    (continuous_norm1.comp continuous_wVec).inv₀
      (fun p => ne_of_gt (norm1_pos_of_ne_zero (wVec_ne_zero p.1 p.2)))
  exact hinv.smul continuous_wVec

lemma continuous_qMap_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => qMap (f x) (g x)) := by
  have h1 : Continuous (fun x => (f x, g x)) := hf.prodMk hg
  exact Continuous.comp (g := fun p : ℝ × ℝ => qMap p.1 p.2) (f := fun x => (f x, g x))
    continuous_qMap h1

lemma qMap_boundary {u v : ℝ} (h : u ≤ 0 ∨ 1 ≤ u ∨ v ≤ 0 ∨ 1 ≤ v) :
    qMap u v = pZeroBd := by
  apply Subtype.ext
  change (norm1 (wVec u v))⁻¹ • wVec u v = pZero
  rw [wVec_boundary h, norm1_pZero, inv_one, one_smul]

lemma qMap_eq_pZeroBd_of_z_zero {v : OctBd} (hz : v.1 2 = 0) :
    qMap (2 * v.1 0) (2 * v.1 1) = pZeroBd := by
  apply qMap_boundary
  have h1 : |v.1 0| + |v.1 1| = 1 := by
    have := v.2
    unfold norm1 at this
    rw [hz, abs_zero, add_zero] at this
    exact this
  by_cases hx : v.1 0 ≤ 0
  · left; linarith
  · push Not at hx
    by_cases hy : v.1 1 ≤ 0
    · right; right; left; linarith
    · push Not at hy
      rw [abs_of_pos hx, abs_of_pos hy] at h1
      by_cases hx2 : 1 ≤ 2 * v.1 0
      · right; left; exact hx2
      · right; right; right; linarith

def gMapFun (v : OctBd) : OctBd :=
  if 0 ≤ v.1 2 then qMap (2 * v.1 0) (2 * v.1 1) else pZeroBd

lemma continuous_gMapFun : Continuous gMapFun := by
  have hc0 : Continuous (fun v : OctBd => v.1 0) :=
    (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
  have hc1 : Continuous (fun v : OctBd => v.1 1) :=
    (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
  have hc2 : Continuous (fun v : OctBd => v.1 2) :=
    (continuous_apply (2 : Fin 3)).comp continuous_subtype_val
  have h1 : ContinuousOn gMapFun {v : OctBd | 0 ≤ v.1 2} := by
    have hq : Continuous (fun v : OctBd => qMap (2 * v.1 0) (2 * v.1 1)) :=
      continuous_qMap_comp (continuous_const.mul hc0) (continuous_const.mul hc1)
    exact ContinuousOn.congr hq.continuousOn (fun v hv => if_pos hv)
  have h2 : ContinuousOn gMapFun {v : OctBd | v.1 2 ≤ 0} := by
    refine ContinuousOn.congr (f := fun _ : OctBd => pZeroBd) continuous_const.continuousOn (fun v hv => ?_)
    unfold gMapFun
    split_ifs with hge
    · exact qMap_eq_pZeroBd_of_z_zero (le_antisymm hv hge)
    · rfl
  have hcl1 : IsClosed {v : OctBd | 0 ≤ v.1 2} := isClosed_le continuous_const hc2
  have hcl2 : IsClosed {v : OctBd | v.1 2 ≤ 0} := isClosed_le hc2 continuous_const
  have hunion : {v : OctBd | 0 ≤ v.1 2} ∪ {v : OctBd | v.1 2 ≤ 0} = Set.univ := by
    ext v; simp [le_total]
  rw [← continuousOn_univ, ← hunion]
  exact h1.union_of_isClosed h2 hcl1 hcl2

def gMap : C(OctBd, OctBd) := ⟨gMapFun, continuous_gMapFun⟩

lemma gMap_ne_neg (v : OctBd) : (gMap v).1 ≠ -v.1 := by
  intro heq
  change (gMapFun v).1 = -v.1 at heq
  by_cases hQ : 0 < v.1 0 ∧ v.1 0 < 1 / 2 ∧ 0 < v.1 1 ∧ v.1 1 < 1 / 2 ∧ 0 ≤ v.1 2
  · rcases hQ with ⟨hx0, hx1, hy0, hy1, hz0⟩
    have hnorm : v.1 0 + v.1 1 + v.1 2 = 1 := by
      have := v.2
      unfold norm1 at this
      rwa [abs_of_pos hx0, abs_of_pos hy0, abs_of_nonneg hz0] at this
    have hu : clamp01 (2 * v.1 0) = 2 * v.1 0 := clamp01_of_mem (by linarith) (by linarith)
    have hv : clamp01 (2 * v.1 1) = 2 * v.1 1 := clamp01_of_mem (by linarith) (by linarith)
    set ξ := 4 * v.1 0 - 1
    set η := 4 * v.1 1 - 1
    set r := max |ξ| |η|
    have hξ_eq : 2 * clamp01 (2 * v.1 0) - 1 = ξ := by rw [hu]; ring
    have hη_eq : 2 * clamp01 (2 * v.1 1) - 1 = η := by rw [hv]; ring
    have hr_le : r ≤ 1 := by
      refine max_le ?_ ?_ <;> (rw [abs_le]; constructor <;> linarith)
    have hg : (gMapFun v).1 = (norm1 (wVec (2 * v.1 0) (2 * v.1 1)))⁻¹ • wVec (2 * v.1 0) (2 * v.1 1) := by
      simp [gMapFun, hz0, qMap]
    set lam := norm1 (wVec (2 * v.1 0) (2 * v.1 1))
    have hlam_pos : 0 < lam := norm1_pos_of_ne_zero (wVec_ne_zero _ _)
    rw [hg] at heq
    have hW : wVec (2 * v.1 0) (2 * v.1 1) = (-lam) • v.1 := by
      have h1 := congr_arg (fun w : Vec3 => lam • w) heq
      simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt hlam_pos), one_smul, smul_neg] at h1
      rw [h1, neg_smul]
    have hsumW := wVec_sum (2 * v.1 0) (2 * v.1 1)
    rw [hξ_eq, hη_eq] at hsumW
    have hsumR : wVec (2 * v.1 0) (2 * v.1 1) 0 + wVec (2 * v.1 0) (2 * v.1 1) 1 +
        wVec (2 * v.1 0) (2 * v.1 1) 2 = -lam := by
      rw [hW]
      simp only [Pi.smul_apply, smul_eq_mul]
      calc -lam * v.1 0 + -lam * v.1 1 + -lam * v.1 2
          = -lam * (v.1 0 + v.1 1 + v.1 2) := by ring
        _ = -lam := by rw [hnorm, mul_one]
    have hlam_eq : lam = 2 * r - 1 := by linarith
    have hr_gt : 1 / 2 < r := by linarith
    have hW0 : wVec (2 * v.1 0) (2 * v.1 1) 0 = (-lam) * v.1 0 := congr_fun hW 0
    have hW1 : wVec (2 * v.1 0) (2 * v.1 1) 1 = (-lam) * v.1 1 := congr_fun hW 1
    simp only [wVec, dVec, pStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hξ_eq, hη_eq] at hW0 hW1
    have hv0 : v.1 0 = (1 + ξ) / 4 := by linarith
    have hv1 : v.1 1 = (1 + η) / 4 := by linarith
    rw [hlam_eq, hv0] at hW0
    rw [hlam_eq, hv1] at hW1
    have hξ0 : (3 - 2 * r) * ξ = 0 := by linarith
    have hη0 : (3 - 2 * r) * η = 0 := by linarith
    have hcoeff : 3 - 2 * r ≠ 0 := by linarith
    have hξz : ξ = 0 := (mul_eq_zero.mp hξ0).resolve_left hcoeff
    have hηz : η = 0 := (mul_eq_zero.mp hη0).resolve_left hcoeff
    have hr0 : r = 0 := by simp [r, hξz, hηz]
    linarith
  · have hg : gMapFun v = pZeroBd := by
      unfold gMapFun
      split_ifs with hz0
      · apply qMap_boundary
        by_contra hnot
        push Not at hnot
        exact hQ ⟨by linarith, by linarith, by linarith, by linarith, hz0⟩
      · rfl
    rw [hg] at heq
    have hv_eq : v.1 = pStar := by
      change -pStar = -v.1 at heq
      exact neg_injective heq.symm
    apply hQ
    rw [hv_eq]
    simp only [pStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

lemma gMap_homotopic_id : gMap.Homotopic (ContinuousMap.id OctBd) := by
  have hne : ∀ (t : unitInterval) (v : OctBd),
      ((1 : ℝ) - (t : ℝ)) • (gMap v).1 + (t : ℝ) • v.1 ≠ 0 := by
    intro t v hzero
    have h1 : ((1 : ℝ) - (t : ℝ)) • (gMap v).1 = -((t : ℝ) • v.1) := eq_neg_of_add_eq_zero_left hzero
    have hn := congr_arg norm1 h1
    rw [norm1_neg, norm1_smul, norm1_smul, (gMap v).2, v.2, mul_one, mul_one,
      abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1] at hn
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at hzero
    have h2 : (1 / 2 : ℝ) • ((gMap v).1 + v.1) = 0 := by
      rw [smul_add]; convert hzero using 2; norm_num
    have h3 : (gMap v).1 + v.1 = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    exact gMap_ne_neg v (eq_neg_of_add_eq_zero_left h3)
  refine ⟨{
    toFun := fun p =>
      let w := ((1 : ℝ) - (p.1 : ℝ)) • (gMap p.2).1 + (p.1 : ℝ) • p.2.1
      ⟨(norm1 w)⁻¹ • w, by
        rw [norm1_smul, abs_of_pos (inv_pos.mpr (norm1_pos_of_ne_zero (hne p.1 p.2)))]
        exact inv_mul_cancel₀ (ne_of_gt (norm1_pos_of_ne_zero (hne p.1 p.2)))⟩
    continuous_toFun := by
      have hw : Continuous (fun p : unitInterval × OctBd =>
          ((1 : ℝ) - (p.1 : ℝ)) • (gMap p.2).1 + (p.1 : ℝ) • p.2.1) := by
        refine Continuous.add ?_ ?_
        · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (gMap.continuous.comp continuous_snd))
        · exact (continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp continuous_snd)
      refine Continuous.subtype_mk ?_ _
      exact (Continuous.inv₀ (continuous_norm1.comp hw)
        (fun p => ne_of_gt (norm1_pos_of_ne_zero (hne p.1 p.2)))).smul hw
    map_zero_left := fun v => by
      apply Subtype.ext
      simp [(gMap v).2]
    map_one_left := fun v => by
      apply Subtype.ext
      simp [v.2]
  }⟩

/-! ## Part 3: Simplicial map psi : nerve (SingleObj M) -> Sing(OctBd) and continuous map phi -/

section SimplicialPsi
open scoped Classical

abbrev OctBdTop : TopCat.{0} := TopCat.of OctBd

def edgeM {n : ℕ} (w : ComposableArrows (SingleObj M) n) {i j : Fin (n + 1)} (h : i ≤ j) : M :=
  w.map (homOfLE h)

lemma edgeM_refl {n : ℕ} (w : ComposableArrows (SingleObj M) n) (i : Fin (n + 1)) :
    edgeM w (le_refl i) = 1 := by
  change w.map (𝟙 i) = 𝟙 (w.obj i)
  exact w.map_id i

lemma edgeM_trans {n : ℕ} (w : ComposableArrows (SingleObj M) n) {i j k : Fin (n + 1)}
    (h1 : i ≤ j) (h2 : j ≤ k) :
    edgeM w (le_trans h1 h2) = edgeM w h2 * edgeM w h1 := by
  unfold edgeM
  have hcomp : homOfLE (le_trans h1 h2) = homOfLE h1 ≫ homOfLE h2 := rfl
  rw [hcomp, w.map_comp]
  rfl

def sameClass {n : ℕ} (w : ComposableArrows (SingleObj M) n) (i j : Fin (n + 1)) : Prop :=
  if h : i ≤ j then edgeM w h = 1 else edgeM w (le_of_not_ge h) = 1

lemma sameClass_of_le {n : ℕ} (w : ComposableArrows (SingleObj M) n) {i j : Fin (n + 1)}
    (h : i ≤ j) : sameClass w i j ↔ edgeM w h = 1 := by
  simp [sameClass, h]

lemma sameClass_refl {n : ℕ} (w : ComposableArrows (SingleObj M) n) (i : Fin (n + 1)) :
    sameClass w i i := by
  rw [sameClass_of_le w (le_refl i)]
  exact edgeM_refl w i

lemma sameClass_symm {n : ℕ} (w : ComposableArrows (SingleObj M) n) {i j : Fin (n + 1)}
    (h : sameClass w i j) : sameClass w j i := by
  unfold sameClass at h ⊢
  split_ifs at h ⊢ with h1 h2 h2
  · have : i = j := le_antisymm h2 h1
    subst this; exact edgeM_refl w i
  · exact h
  · exact h
  · exact absurd (le_of_not_ge h2) h1

lemma sameClass_convex {n : ℕ} (w : ComposableArrows (SingleObj M) n) {i j k : Fin (n + 1)}
    (h1 : i ≤ j) (h2 : j ≤ k) (h : sameClass w i k) :
    sameClass w i j ∧ sameClass w j k := by
  rw [sameClass_of_le w (le_trans h1 h2), edgeM_trans w h1 h2, M_mul_eq_one_iff] at h
  exact ⟨(sameClass_of_le w h1).mpr h.2, (sameClass_of_le w h2).mpr h.1⟩

lemma sameClass_trans {n : ℕ} (w : ComposableArrows (SingleObj M) n) {i j k : Fin (n + 1)}
    (h1 : sameClass w i j) (h2 : sameClass w j k) : sameClass w i k := by
  rcases le_total i j with hij | hji <;> rcases le_total j k with hjk | hkj
  · rw [sameClass_of_le w (le_trans hij hjk), edgeM_trans w hij hjk,
      (sameClass_of_le w hij).mp h1, (sameClass_of_le w hjk).mp h2, one_mul]
  · rcases le_total i k with hik | hki
    · exact (sameClass_convex w hik hkj h1).1
    · exact sameClass_symm w (sameClass_convex w hki hij (sameClass_symm w h2)).1
  · rcases le_total i k with hik | hki
    · exact (sameClass_convex w hji hik h2).2
    · exact sameClass_symm w (sameClass_convex w hjk hki (sameClass_symm w h1)).2
  · exact sameClass_symm w (by
      rw [sameClass_of_le w (le_trans hkj hji), edgeM_trans w hkj hji,
        (sameClass_of_le w hkj).mp (sameClass_symm w h2),
        (sameClass_of_le w hji).mp (sameClass_symm w h1), one_mul])

def mapArrow {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (w : ComposableArrows (SingleObj M) n) : ComposableArrows (SingleObj M) m :=
  (nerve (SingleObj M)).map f.op w

lemma edgeM_mapArrow {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (w : ComposableArrows (SingleObj M) n) {i j : Fin (m + 1)} (h : i ≤ j) :
    edgeM (mapArrow f w) h = edgeM w (f.toOrderHom.monotone h) :=
  rfl

lemma sameClass_mapArrow {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (w : ComposableArrows (SingleObj M) n) (i j : Fin (m + 1)) :
    sameClass (mapArrow f w) i j ↔
      sameClass w (f.toOrderHom i) (f.toOrderHom j) := by
  rcases le_total i j with h | h
  · rw [sameClass_of_le (mapArrow f w) h, sameClass_of_le w (f.toOrderHom.monotone h)]
    rfl
  · constructor
    · intro h1
      have h2 : sameClass (mapArrow f w) j i := sameClass_symm (mapArrow f w) h1
      rw [sameClass_of_le (mapArrow f w) h] at h2
      exact sameClass_symm w ((sameClass_of_le w (f.toOrderHom.monotone h)).mpr h2)
    · intro h1
      have h2 : sameClass w (f.toOrderHom j) (f.toOrderHom i) := sameClass_symm w h1
      rw [sameClass_of_le w (f.toOrderHom.monotone h)] at h2
      exact sameClass_symm (mapArrow f w) ((sameClass_of_le (mapArrow f w) h).mpr h2)

def isRep {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1)) : Prop :=
  ∀ i : Fin (n + 1), i < r → ¬ sameClass w i r

lemma exists_unique_rep {n : ℕ} (w : ComposableArrows (SingleObj M) n) (j : Fin (n + 1)) :
    ∃! r : Fin (n + 1), isRep w r ∧ sameClass w r j := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => sameClass w i j)
  have hne : S.Nonempty := ⟨j, by simp [S, sameClass_refl]⟩
  let r := S.min' hne
  have hr_mem : r ∈ S := Finset.min'_mem S hne
  have hr_sc : sameClass w r j := (Finset.mem_filter.mp hr_mem).2
  have hr_rep : isRep w r := by
    intro i hir hisc
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, sameClass_trans w hisc hr_sc⟩
    exact not_le_of_gt hir (Finset.min'_le S i hi_mem)
  refine ⟨r, ⟨hr_rep, hr_sc⟩, ?_⟩
  rintro r' ⟨hr'_rep, hr'_sc⟩
  have hrr' : sameClass w r r' := sameClass_trans w hr_sc (sameClass_symm w hr'_sc)
  rcases lt_trichotomy r' r with hlt | heq | hgt
  · exact absurd hrr' (fun h => hr_rep r' hlt (sameClass_symm w h))
  · exact heq
  · exact absurd hrr' (hr'_rep r hgt)

def isBefore {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r i : Fin (n + 1)) : Prop :=
  i < r ∧ ¬ sameClass w i r

def isAfter {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r i : Fin (n + 1)) : Prop :=
  r < i ∧ ¬ sameClass w r i

lemma isBefore_of_sameClass {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {r₁ r₂ i : Fin (n + 1)} (h : sameClass w r₁ r₂) :
    isBefore w r₁ i ↔ isBefore w r₂ i := by
  constructor
  · rintro ⟨hi1, hns⟩
    refine ⟨?_, fun h2 => hns (sameClass_trans w h2 (sameClass_symm w h))⟩
    by_contra hge
    push Not at hge
    have : sameClass w r₂ i := by
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact (sameClass_convex w (le_of_lt hlt) (le_of_lt hi1) (sameClass_symm w h)).1
      · rw [heq]; exact sameClass_refl w i
    exact hns (sameClass_trans w (sameClass_symm w this) (sameClass_symm w h))
  · rintro ⟨hi2, hns⟩
    refine ⟨?_, fun h1 => hns (sameClass_trans w h1 h)⟩
    by_contra hge
    push Not at hge
    have : sameClass w r₁ i := by
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact (sameClass_convex w (le_of_lt hlt) (le_of_lt hi2) h).1
      · rw [heq]; exact sameClass_refl w i
    exact hns (sameClass_trans w (sameClass_symm w this) h)

lemma isAfter_of_sameClass {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {r₁ r₂ i : Fin (n + 1)} (h : sameClass w r₁ r₂) :
    isAfter w r₁ i ↔ isAfter w r₂ i := by
  constructor
  · rintro ⟨h1i, hns⟩
    refine ⟨?_, fun h2 => hns (sameClass_trans w h h2)⟩
    by_contra hle
    push Not at hle
    have : sameClass w r₁ i := (sameClass_convex w (le_of_lt h1i) hle h).1
    exact hns this
  · rintro ⟨h2i, hns⟩
    refine ⟨?_, fun h1 => hns (sameClass_trans w (sameClass_symm w h) h1)⟩
    by_contra hle
    push Not at hle
    have : sameClass w r₂ i := (sameClass_convex w (le_of_lt h2i) hle (sameClass_symm w h)).1
    exact hns this

lemma edgeM_eq_of_sameClass_right {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {i r₁ r₂ : Fin (n + 1)} (h1 : i ≤ r₁) (h2 : i ≤ r₂) (hs : sameClass w r₁ r₂) :
    edgeM w h1 = edgeM w h2 := by
  rcases le_total r₁ r₂ with hle | hle
  · rw [edgeM_trans w h1 hle, (sameClass_of_le w hle).mp hs, one_mul]
  · rw [edgeM_trans w h2 hle, (sameClass_of_le w hle).mp (sameClass_symm w hs), one_mul]

lemma edgeM_eq_of_sameClass_left {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {r₁ r₂ k : Fin (n + 1)} (h1 : r₁ ≤ k) (h2 : r₂ ≤ k) (hs : sameClass w r₁ r₂) :
    edgeM w h1 = edgeM w h2 := by
  rcases le_total r₁ r₂ with hle | hle
  · rw [edgeM_trans w hle h2, (sameClass_of_le w hle).mp hs, mul_one]
  · rw [edgeM_trans w hle h1, (sameClass_of_le w hle).mp (sameClass_symm w hs), mul_one]

lemma startsWithC0_edgeM_iff {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {i₁ i₂ r : Fin (n + 1)} (h1 : i₁ ≤ r) (h2 : i₂ ≤ r)
    (hne1 : edgeM w h1 ≠ 1) (hne2 : edgeM w h2 ≠ 1) :
    startsWithC0 (edgeM w h1) ↔ startsWithC0 (edgeM w h2) := by
  rcases le_total i₁ i₂ with hle | hle
  · rw [edgeM_trans w hle h2]
    exact startsWithC0_mul (edgeM w h2) (edgeM w hle) hne2
  · rw [edgeM_trans w hle h1]
    exact (startsWithC0_mul (edgeM w h1) (edgeM w hle) hne1).symm

lemma endsWithA0_edgeM_iff {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {r k₁ k₂ : Fin (n + 1)} (h1 : r ≤ k₁) (h2 : r ≤ k₂)
    (hne1 : edgeM w h1 ≠ 1) (hne2 : edgeM w h2 ≠ 1) :
    endsWithA0 (edgeM w h1) ↔ endsWithA0 (edgeM w h2) := by
  rcases le_total k₁ k₂ with hle | hle
  · rw [edgeM_trans w h1 hle]
    exact (endsWithA0_mul (edgeM w hle) (edgeM w h1) hne1).symm
  · rw [edgeM_trans w h2 hle]
    exact endsWithA0_mul (edgeM w hle) (edgeM w h2) hne2

def isSpecial {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1)) : Prop :=
  isRep w r ∧
    (∃ i : Fin (n + 1), ∃ h : i ≤ r, edgeM w h ≠ 1 ∧ startsWithC0 (edgeM w h)) ∧
    (∃ k : Fin (n + 1), ∃ h : r ≤ k, edgeM w h ≠ 1 ∧ endsWithA0 (edgeM w h))

def leftWeight {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1))
    (t : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  ∑ i ∈ Finset.univ.filter (isBefore w r), t.1 i

def rightWeight {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1))
    (t : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  ∑ i ∈ Finset.univ.filter (isAfter w r), t.1 i

lemma continuous_leftWeight {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1)) :
    Continuous (leftWeight w r) := by
  unfold leftWeight
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)

lemma continuous_rightWeight {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1)) :
    Continuous (rightWeight w r) := by
  unfold rightWeight
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

lemma one_le_rightWeight_add_leftWeight {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {r₁ r₂ : Fin (n + 1)} (hr₂ : isRep w r₂) (hlt : r₁ < r₂)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    1 ≤ rightWeight w r₁ t + leftWeight w r₂ t := by
  have hns : ¬ sameClass w r₁ r₂ := hr₂ r₁ hlt
  have hcov : ∀ i : Fin (n + 1), isAfter w r₁ i ∨ isBefore w r₂ i := by
    intro i
    by_cases h1 : isAfter w r₁ i
    · exact Or.inl h1
    · right
      unfold isAfter at h1
      by_cases hi1 : r₁ < i
      · have hsc : sameClass w r₁ i := by
          by_contra hc; exact h1 ⟨hi1, hc⟩
        refine ⟨?_, fun h2 => hns (sameClass_trans w hsc h2)⟩
        by_contra hge
        push Not at hge
        exact hns (sameClass_convex w (le_of_lt hlt) hge hsc).1
      · push Not at hi1
        refine ⟨lt_of_le_of_lt hi1 hlt, fun h2 => ?_⟩
        exact hns (sameClass_convex w hi1 (le_of_lt hlt) h2).2
  have hsub : Finset.univ ⊆
      Finset.univ.filter (isAfter w r₁) ∪ Finset.univ.filter (isBefore w r₂) := by
    intro i _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcov i
  have hsum1 : 1 = ∑ i : Fin (n + 1), t.1 i := t.2.2.symm
  rw [hsum1]
  calc ∑ i : Fin (n + 1), t.1 i
      ≤ ∑ i ∈ Finset.univ.filter (isAfter w r₁) ∪ Finset.univ.filter (isBefore w r₂), t.1 i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => t.2.1 i)
    _ ≤ (∑ i ∈ Finset.univ.filter (isAfter w r₁), t.1 i) +
          (∑ i ∈ Finset.univ.filter (isBefore w r₂), t.1 i) :=
        sum_union_le_of_nonneg (fun i => t.2.1 i)

def psiTerm {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1))
    (t : stdSimplex ℝ (Fin (n + 1))) : Vec3 :=
  (qMap (2 * rightWeight w r t) (2 * leftWeight w r t)).1 - pZero

lemma psiTerm_ne_zero_imp {n : ℕ} (w : ComposableArrows (SingleObj M) n) (r : Fin (n + 1))
    (t : stdSimplex ℝ (Fin (n + 1))) (h : psiTerm w r t ≠ 0) :
    0 < rightWeight w r t ∧ rightWeight w r t < 1 / 2 ∧
    0 < leftWeight w r t ∧ leftWeight w r t < 1 / 2 := by
  by_contra hnot
  apply h
  unfold psiTerm
  have hbd : 2 * rightWeight w r t ≤ 0 ∨ 1 ≤ 2 * rightWeight w r t ∨
      2 * leftWeight w r t ≤ 0 ∨ 1 ≤ 2 * leftWeight w r t := by
    by_contra hc
    push Not at hc
    exact hnot ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [qMap_boundary hbd]
  exact sub_self pZero

lemma psiTerm_unique {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    {r₁ r₂ : Fin (n + 1)} (hr₁ : isRep w r₁) (hr₂ : isRep w r₂)
    (t : stdSimplex ℝ (Fin (n + 1)))
    (h1 : psiTerm w r₁ t ≠ 0) (h2 : psiTerm w r₂ t ≠ 0) : r₁ = r₂ := by
  rcases psiTerm_ne_zero_imp w r₁ t h1 with ⟨_, hR1, _, hL1⟩
  rcases psiTerm_ne_zero_imp w r₂ t h2 with ⟨_, hR2, _, hL2⟩
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · linarith [one_le_rightWeight_add_leftWeight w hr₂ hlt t]
  · exact heq
  · linarith [one_le_rightWeight_add_leftWeight w hr₁ hgt t]

def psiVec {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    (t : stdSimplex ℝ (Fin (n + 1))) : Vec3 :=
  pZero + ∑ r ∈ Finset.univ.filter (isSpecial w), psiTerm w r t

lemma norm1_psiVec {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    (t : stdSimplex ℝ (Fin (n + 1))) : norm1 (psiVec w t) = 1 := by
  unfold psiVec
  by_cases hex : ∃ r ∈ Finset.univ.filter (isSpecial w), psiTerm w r t ≠ 0
  · rcases hex with ⟨r₀, hr₀, hne₀⟩
    have hsum : ∑ r ∈ Finset.univ.filter (isSpecial w), psiTerm w r t = psiTerm w r₀ t := by
      refine Finset.sum_eq_single r₀ ?_ (fun h => absurd hr₀ h)
      intro r hr hrne
      by_contra hne
      have hr_rep : isRep w r := (Finset.mem_filter.mp hr).2.1
      have hr₀_rep : isRep w r₀ := (Finset.mem_filter.mp hr₀).2.1
      exact hrne (psiTerm_unique w hr_rep hr₀_rep t hne hne₀)
    rw [hsum, psiTerm, add_sub_cancel]
    exact (qMap _ _).2
  · push Not at hex
    rw [Finset.sum_eq_zero hex, add_zero]
    exact norm1_pZero

def psiSimplex {n : ℕ} (w : ComposableArrows (SingleObj M) n) :
    C(stdSimplex ℝ (Fin (n + 1)), OctBd) where
  toFun t := ⟨psiVec w t, norm1_psiVec w t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold psiVec
    refine continuous_const.add (continuous_finsetSum _ (fun r _ => ?_))
    unfold psiTerm
    have hq : Continuous (fun t : stdSimplex ℝ (Fin (n + 1)) =>
        (qMap (2 * rightWeight w r t) (2 * leftWeight w r t)).1) :=
      continuous_subtype_val.comp (continuous_qMap_comp
        (continuous_const.mul (continuous_rightWeight w r))
        (continuous_const.mul (continuous_leftWeight w r)))
    exact hq.sub continuous_const

lemma stdSimplex_map_sum_filter {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (t : stdSimplex ℝ (Fin (m + 1))) (P : Fin (n + 1) → Prop) :
    ∑ i ∈ Finset.univ.filter (fun i => P (f i)), t.1 i =
      ∑ j ∈ Finset.univ.filter P, (stdSimplex.map f t).1 j := by
  have h1 : ∀ j : Fin (n + 1), (stdSimplex.map f t).1 j =
      ∑ i ∈ Finset.univ.filter (fun i => f i = j), t.1 i := by
    intro j
    change (FunOnFinite.linearMap ℝ ℝ f t.1) j = _
    rw [FunOnFinite.linearMap_apply_apply]
  have h2 : ∑ j ∈ Finset.univ.filter P, (stdSimplex.map f t).1 j =
      ∑ j ∈ Finset.univ.filter P, ∑ i ∈ Finset.univ.filter (fun i => f i = j), t.1 i :=
    Finset.sum_congr rfl (fun j _ => h1 j)
  rw [h2, ← Finset.sum_fiberwise_of_maps_to (g := f) (s := Finset.univ.filter (fun i => P (f i)))
    (t := Finset.univ.filter P)]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; subst h; exact ⟨(Finset.mem_filter.mp hj).2, rfl⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi

lemma psiVec_natural {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (w : ComposableArrows (SingleObj M) n) (t : stdSimplex ℝ (Fin (m + 1))) :
    psiVec (mapArrow f w) t = psiVec w (stdSimplex.map f.toOrderHom t) := by
  set w' : ComposableArrows (SingleObj M) m := mapArrow f w
  set t' : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.map f.toOrderHom t
  unfold psiVec
  congr 1
  have hweight_L : ∀ (r' : Fin (m + 1)) (r : Fin (n + 1)), sameClass w r (f.toOrderHom r') →
      leftWeight w' r' t = leftWeight w r t' := by
    intro r' r hsc
    unfold leftWeight
    have hfilt : ∀ i : Fin (m + 1), isBefore w' r' i ↔ isBefore w r (f.toOrderHom i) := by
      intro i
      rw [isBefore_of_sameClass w hsc]
      constructor
      · rintro ⟨hi, hns⟩
        have hns' : ¬ sameClass w (f.toOrderHom i) (f.toOrderHom r') :=
          fun h => hns ((sameClass_mapArrow f w i r').mpr h)
        have hlt : f.toOrderHom i < f.toOrderHom r' := by
          rcases lt_or_eq_of_le (f.toOrderHom.monotone (le_of_lt hi)) with h | h
          · exact h
          · exact absurd (h ▸ sameClass_refl w (f.toOrderHom r')) hns'
        exact ⟨hlt, hns'⟩
      · rintro ⟨hi, hns⟩
        have hns' : ¬ sameClass w' i r' := fun h => hns ((sameClass_mapArrow f w i r').mp h)
        have hlt : i < r' := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (f.toOrderHom.monotone hge) hi
        exact ⟨hlt, hns'⟩
    have hcongr : Finset.univ.filter (isBefore w' r') =
        Finset.univ.filter (fun i => isBefore w r (f.toOrderHom i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hfilt i
    rw [hcongr]
    exact stdSimplex_map_sum_filter f.toOrderHom t (isBefore w r)
  have hweight_R : ∀ (r' : Fin (m + 1)) (r : Fin (n + 1)), sameClass w r (f.toOrderHom r') →
      rightWeight w' r' t = rightWeight w r t' := by
    intro r' r hsc
    unfold rightWeight
    have hfilt : ∀ i : Fin (m + 1), isAfter w' r' i ↔ isAfter w r (f.toOrderHom i) := by
      intro i
      rw [isAfter_of_sameClass w hsc]
      constructor
      · rintro ⟨hi, hns⟩
        have hns' : ¬ sameClass w (f.toOrderHom r') (f.toOrderHom i) :=
          fun h => hns ((sameClass_mapArrow f w r' i).mpr h)
        have hlt : f.toOrderHom r' < f.toOrderHom i := by
          rcases lt_or_eq_of_le (f.toOrderHom.monotone (le_of_lt hi)) with h | h
          · exact h
          · exact absurd (h ▸ sameClass_refl w (f.toOrderHom i)) hns'
        exact ⟨hlt, hns'⟩
      · rintro ⟨hi, hns⟩
        have hns' : ¬ sameClass w' r' i := fun h => hns ((sameClass_mapArrow f w r' i).mp h)
        have hlt : r' < i := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (f.toOrderHom.monotone hge) hi
        exact ⟨hlt, hns'⟩
    have hcongr : Finset.univ.filter (isAfter w' r') =
        Finset.univ.filter (fun i => isAfter w r (f.toOrderHom i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hfilt i
    rw [hcongr]
    exact stdSimplex_map_sum_filter f.toOrderHom t (isAfter w r)
  have hspec_iff : ∀ (r' : Fin (m + 1)) (r : Fin (n + 1)),
      isRep w' r' → isRep w r → sameClass w r (f.toOrderHom r') →
      0 < leftWeight w' r' t → 0 < rightWeight w' r' t →
      (isSpecial w' r' ↔ isSpecial w r) := by
    intro r' r hr' hr hsc hLpos hRpos
    have hexL : ∃ i₀ : Fin (m + 1), isBefore w' r' i₀ := by
      by_contra hno
      push Not at hno
      have h0 : leftWeight w' r' t = 0 := by
        unfold leftWeight
        rw [Finset.filter_eq_empty_iff.mpr (fun i _ => hno i), Finset.sum_empty]
      linarith
    have hexR : ∃ i₁ : Fin (m + 1), isAfter w' r' i₁ := by
      by_contra hno
      push Not at hno
      have h0 : rightWeight w' r' t = 0 := by
        unfold rightWeight
        rw [Finset.filter_eq_empty_iff.mpr (fun i _ => hno i), Finset.sum_empty]
      linarith
    rcases hexL with ⟨i₀, hi₀_lt, hi₀_ns⟩
    rcases hexR with ⟨i₁, hi₁_lt, hi₁_ns⟩
    have hi₀_le : i₀ ≤ r' := le_of_lt hi₀_lt
    have hi₁_le : r' ≤ i₁ := le_of_lt hi₁_lt
    have hneL' : edgeM w' hi₀_le ≠ 1 := fun h => hi₀_ns ((sameClass_of_le w' hi₀_le).mpr h)
    have hneR' : edgeM w' hi₁_le ≠ 1 := fun h => hi₁_ns ((sameClass_of_le w' hi₁_le).mpr h)
    have hfi₀_bef : isBefore w r (f.toOrderHom i₀) := by
      rw [isBefore_of_sameClass w hsc]
      have hns : ¬ sameClass w (f.toOrderHom i₀) (f.toOrderHom r') :=
        fun h => hi₀_ns ((sameClass_mapArrow f w i₀ r').mpr h)
      refine ⟨lt_of_le_of_ne (f.toOrderHom.monotone hi₀_le) (fun h => hns (h ▸ sameClass_refl w _)), hns⟩
    have hfi₁_aft : isAfter w r (f.toOrderHom i₁) := by
      rw [isAfter_of_sameClass w hsc]
      have hns : ¬ sameClass w (f.toOrderHom r') (f.toOrderHom i₁) :=
        fun h => hi₁_ns ((sameClass_mapArrow f w r' i₁).mpr h)
      refine ⟨lt_of_le_of_ne (f.toOrderHom.monotone hi₁_le) (fun h => hns (h ▸ sameClass_refl w _)), hns⟩
    have hL_eq : edgeM w (le_of_lt hfi₀_bef.1) = edgeM w' hi₀_le :=
      edgeM_eq_of_sameClass_right w (le_of_lt hfi₀_bef.1) (f.toOrderHom.monotone hi₀_le) hsc
    have hR_eq : edgeM w (le_of_lt hfi₁_aft.1) = edgeM w' hi₁_le :=
      edgeM_eq_of_sameClass_left w (le_of_lt hfi₁_aft.1) (f.toOrderHom.monotone hi₁_le) hsc
    unfold isSpecial
    constructor
    · rintro ⟨_, ⟨j₀, hj₀, hj₀_ne, hj₀_c0⟩, ⟨j₁, hj₁, hj₁_ne, hj₁_a0⟩⟩
      refine ⟨hr, ?_, ?_⟩
      · refine ⟨f.toOrderHom i₀, le_of_lt hfi₀_bef.1, hL_eq.symm ▸ hneL', ?_⟩
        rw [hL_eq]
        exact (startsWithC0_edgeM_iff w' hj₀ hi₀_le hj₀_ne hneL').mp hj₀_c0
      · refine ⟨f.toOrderHom i₁, le_of_lt hfi₁_aft.1, hR_eq.symm ▸ hneR', ?_⟩
        rw [hR_eq]
        exact (endsWithA0_edgeM_iff w' hj₁ hi₁_le hj₁_ne hneR').mp hj₁_a0
    · rintro ⟨_, ⟨j₀, hj₀, hj₀_ne, hj₀_c0⟩, ⟨j₁, hj₁, hj₁_ne, hj₁_a0⟩⟩
      refine ⟨hr', ?_, ?_⟩
      · refine ⟨i₀, hi₀_le, hneL', ?_⟩
        rw [← hL_eq]
        exact (startsWithC0_edgeM_iff w hj₀ (le_of_lt hfi₀_bef.1) hj₀_ne (hL_eq.symm ▸ hneL')).mp hj₀_c0
      · refine ⟨i₁, hi₁_le, hneR', ?_⟩
        rw [← hR_eq]
        exact (endsWithA0_edgeM_iff w hj₁ (le_of_lt hfi₁_aft.1) hj₁_ne (hR_eq.symm ▸ hneR')).mp hj₁_a0
  by_cases hex' : ∃ r' ∈ Finset.univ.filter (isSpecial w'), psiTerm w' r' t ≠ 0
  · rcases hex' with ⟨r₀', hr₀', hne₀'⟩
    have hr₀'_spec : isSpecial w' r₀' := (Finset.mem_filter.mp hr₀').2
    rcases exists_unique_rep w (f.toOrderHom r₀') with ⟨r₀, ⟨hr₀_rep, hr₀_sc⟩, _⟩
    rcases psiTerm_ne_zero_imp w' r₀' t hne₀' with ⟨hR0', _, hL0', _⟩
    have hr₀_spec : isSpecial w r₀ :=
      (hspec_iff r₀' r₀ hr₀'_spec.1 hr₀_rep hr₀_sc hL0' hR0').mp hr₀'_spec
    have hterm_eq : psiTerm w' r₀' t = psiTerm w r₀ t' := by
      unfold psiTerm
      rw [hweight_L r₀' r₀ hr₀_sc, hweight_R r₀' r₀ hr₀_sc]
    have hne₀ : psiTerm w r₀ t' ≠ 0 := hterm_eq ▸ hne₀'
    have hsum1 : ∑ r' ∈ Finset.univ.filter (isSpecial w'), psiTerm w' r' t = psiTerm w' r₀' t := by
      refine Finset.sum_eq_single r₀' ?_ (fun h => absurd hr₀' h)
      intro r' hr' hne
      by_contra hz
      exact hne (psiTerm_unique w' (Finset.mem_filter.mp hr').2.1 hr₀'_spec.1 t hz hne₀')
    have hr₀_mem : r₀ ∈ Finset.univ.filter (isSpecial w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_spec⟩
    have hsum2 : ∑ r ∈ Finset.univ.filter (isSpecial w), psiTerm w r t' = psiTerm w r₀ t' := by
      refine Finset.sum_eq_single r₀ ?_ (fun h => absurd hr₀_mem h)
      intro r hr hne
      by_contra hz
      exact hne (psiTerm_unique w (Finset.mem_filter.mp hr).2.1 hr₀_rep t' hz hne₀)
    rw [hsum1, hsum2, hterm_eq]
  · push Not at hex'
    rw [Finset.sum_eq_zero hex']
    symm
    refine Finset.sum_eq_zero (fun r hr => ?_)
    by_contra hne
    have hr_spec : isSpecial w r := (Finset.mem_filter.mp hr).2
    rcases psiTerm_ne_zero_imp w r t' hne with ⟨hR_pos, hR_lt, hL_pos, hL_lt⟩
    have hex_i : ∃ i : Fin (m + 1), sameClass w r (f.toOrderHom i) := by
      by_contra hno
      push Not at hno
      have hcov : ∀ i : Fin (m + 1), isBefore w r (f.toOrderHom i) ∨ isAfter w r (f.toOrderHom i) := by
        intro i
        have hns : ¬ sameClass w r (f.toOrderHom i) := hno i
        rcases lt_trichotomy (f.toOrderHom i) r with hlt | heq | hgt
        · exact Or.inl ⟨hlt, fun h => hns (sameClass_symm w h)⟩
        · exact absurd (heq ▸ sameClass_refl w r) hns
        · exact Or.inr ⟨hgt, hns⟩
      have hL' : leftWeight w r t' = ∑ i ∈ Finset.univ.filter (fun i => isBefore w r (f.toOrderHom i)), t.1 i :=
        (stdSimplex_map_sum_filter f.toOrderHom t (isBefore w r)).symm
      have hR' : rightWeight w r t' = ∑ i ∈ Finset.univ.filter (fun i => isAfter w r (f.toOrderHom i)), t.1 i :=
        (stdSimplex_map_sum_filter f.toOrderHom t (isAfter w r)).symm
      have h1 : 1 ≤ leftWeight w r t' + rightWeight w r t' := by
        rw [hL', hR', ← t.2.2]
        have hsub : Finset.univ ⊆
            Finset.univ.filter (fun i => isBefore w r (f.toOrderHom i)) ∪
            Finset.univ.filter (fun i => isAfter w r (f.toOrderHom i)) := by
          intro i _
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcov i
        calc ∑ i : Fin (m + 1), t.1 i
            ≤ ∑ i ∈ Finset.univ.filter (fun i => isBefore w r (f.toOrderHom i)) ∪
                Finset.univ.filter (fun i => isAfter w r (f.toOrderHom i)), t.1 i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => t.2.1 i)
          _ ≤ _ := sum_union_le_of_nonneg (fun i => t.2.1 i)
      linarith
    rcases hex_i with ⟨i, hi_sc⟩
    rcases exists_unique_rep w' i with ⟨r', ⟨hr'_rep, hr'_sc⟩, _⟩
    have hsc' : sameClass w r (f.toOrderHom r') :=
      sameClass_trans w hi_sc ((sameClass_mapArrow f w i r').mp (sameClass_symm w' hr'_sc))
    have hL_eq : leftWeight w' r' t = leftWeight w r t' := hweight_L r' r hsc'
    have hR_eq : rightWeight w' r' t = rightWeight w r t' := hweight_R r' r hsc'
    have hr'_spec : isSpecial w' r' :=
      (hspec_iff r' r hr'_rep hr_spec.1 hsc' (hL_eq ▸ hL_pos) (hR_eq ▸ hR_pos)).mpr hr_spec
    have hterm_eq : psiTerm w' r' t = psiTerm w r t' := by
      unfold psiTerm; rw [hL_eq, hR_eq]
    have hz : psiTerm w' r' t = 0 := hex' r' (Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr'_spec⟩)
    exact hne (hterm_eq ▸ hz)

def psi : nerve (SingleObj M) ⟶ TopCat.toSSet.obj OctBdTop where
  app Δ := TypeCat.ofHom fun w =>
    (TopCat.toSSetObjEquiv OctBdTop Δ).symm (psiSimplex w)
  naturality Δ₁ Δ₂ f := by
    obtain ⟨⟨m⟩⟩ := Δ₁
    obtain ⟨⟨n⟩⟩ := Δ₂
    ext w
    apply (TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n))).injective
    ext t
    let w₀ : ComposableArrows (SingleObj M) m := w
    have h1 : (TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n))
        ((TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n))).symm
          (psiSimplex (mapArrow f.unop w₀))) t).1 =
        (psiSimplex (mapArrow f.unop w₀) t).1 := by
      rw [Equiv.apply_symm_apply]
    have h2 : (TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n))
        ((TopCat.toSSet.obj OctBdTop).map f.unop.op
          ((TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk m))).symm (psiSimplex w₀))) t).1 =
        (psiSimplex w₀ (stdSimplex.map f.unop.toOrderHom t)).1 := by
      rw [TopCat.toSSetObjEquiv_naturality_apply]
      have he := Equiv.apply_symm_apply
        (TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk m))) (psiSimplex w₀)
      exact congr_arg (fun c : C(stdSimplex ℝ (Fin (m + 1)), OctBd) => (c _).1) he
    exact congr_fun (h1.trans ((psiVec_natural f.unop w₀ t).trans h2.symm)) _

/-- The continuous map phi : classifyingSpace M -> OctBd induced by psi via adjunction. -/
def phiHom : SSet.toTop.obj (nerve (SingleObj M)) ⟶ OctBdTop :=
  (sSetTopAdj.homEquiv (nerve (SingleObj M)) OctBdTop).symm psi

def phi : C(OMA.S_mo_122221.classifyingSpace M, OctBd) := phiHom.hom

/-- Realization of an n-simplex of any simplicial set X as a continuous map Δ^n -> |X|. -/
def realizeSimplex {X : SSet.{0}} {n : ℕ} (σ : X.obj (op (SimplexCategory.mk n))) :
    C(stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj X) :=
  TopCat.toSSetObjEquiv (SSet.toTop.obj X) (op (SimplexCategory.mk n))
    ((sSetTopAdj.unit.app X).app (op (SimplexCategory.mk n)) σ)

lemma realizeSimplex_map {X : SSet.{0}} {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (σ : X.obj (op (SimplexCategory.mk n))) (s : stdSimplex ℝ (Fin (m + 1))) :
    realizeSimplex (X.map f.op σ) s = realizeSimplex σ (stdSimplex.map f.toOrderHom s) := by
  unfold realizeSimplex
  have hnat := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) σ
  dsimp at hnat
  rw [hnat, TopCat.toSSetObjEquiv_naturality_apply]
  rfl

lemma toTop_map_realizeSimplex {X Y : SSet.{0}} (F : X ⟶ Y) {n : ℕ}
    (σ : X.obj (op (SimplexCategory.mk n))) (s : stdSimplex ℝ (Fin (n + 1))) :
    (SSet.toTop.map F).hom (realizeSimplex σ s) =
      realizeSimplex (F.app (op (SimplexCategory.mk n)) σ) s := by
  unfold realizeSimplex
  have hnat := ConcreteCategory.congr_hom
    (congr_app (sSetTopAdj.unit.naturality F) (op (SimplexCategory.mk n))) σ
  dsimp at hnat
  rw [hnat]
  rfl

lemma phi_realizeSimplex {n : ℕ} (w : ComposableArrows (SingleObj M) n)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    phi (realizeSimplex (X := nerve (SingleObj M)) w s) = psiSimplex w s := by
  have hpsi : sSetTopAdj.homEquiv (nerve (SingleObj M)) OctBdTop phiHom = psi :=
    Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at hpsi
  let w' : (nerve (SingleObj M)).obj (op (SimplexCategory.mk n)) := w
  have happ := ConcreteCategory.congr_hom (congr_app hpsi (op (SimplexCategory.mk n))) w'
  have heq := congr_arg (fun x => TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n)) x s) happ
  have hrhs : TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n))
      ((psi.app (op (SimplexCategory.mk n))) w') s = psiSimplex w s := by
    change TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n))
      ((TopCat.toSSetObjEquiv OctBdTop (op (SimplexCategory.mk n))).symm (psiSimplex w)) s = _
    rw [Equiv.apply_symm_apply]
  exact heq.trans hrhs

end SimplicialPsi

/-! ## Part 4: Maps alpha : OctBd -> BM, beta : Oct -> BG, radial gluing, and retraction on Δ^3 -/

section AlphaBetaRetraction
open scoped Classical

lemma continuous_if_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → ℝ) (hp : Continuous p) (f g : X → Y) (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x, p x = 0 → f x = g x) :
    Continuous (fun x => if 0 ≤ p x then f x else g x) :=
  Continuous.if_le hf hg continuous_const hp fun x h => heq x h.symm

lemma continuous_if2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (P : Bool → Bool → X → Y) (hP : ∀ i j, Continuous (P i j))
    (hy : ∀ i v, b v = 0 → P i true v = P i false v) (hx : ∀ j v, a v = 0 → P true j v = P false j v) :
    Continuous fun v => if 0 ≤ a v then (if 0 ≤ b v then P true true v else P true false v)
      else (if 0 ≤ b v then P false true v else P false false v) :=
  continuous_if_le _ ha _ _ (continuous_if_le _ hb _ _ (hP _ _) (hP _ _) (hy _))
    (continuous_if_le _ hb _ _ (hP _ _) (hP _ _) (hy _)) fun v h => by split_ifs <;> exact hx _ v h

def mkArrow1 {N : Type} [Monoid N] (x : N) : ComposableArrows (SingleObj N) 1 where
  obj _ := SingleObj.star N
  map {i j} _ :=
    match i.val, j.val with
    | 0, 1 => x
    | _, _ => 1
  map_id i := by fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide)
            | simp [SingleObj.comp_as_mul]

def mkArrow2 {N : Type} [Monoid N] (x y : N) : ComposableArrows (SingleObj N) 2 where
  obj _ := SingleObj.star N
  map {i j} _ :=
    match i.val, j.val with
    | 0, 1 => x
    | 1, 2 => y
    | 0, 2 => y * x
    | _, _ => 1
  map_id i := by fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide)
            | simp [SingleObj.comp_as_mul]

def mkArrow3 {N : Type} [Monoid N] (x y z : N) : ComposableArrows (SingleObj N) 3 where
  obj _ := SingleObj.star N
  map {i j} _ :=
    match i.val, j.val with
    | 0, 1 => x
    | 1, 2 => y
    | 2, 3 => z
    | 0, 2 => y * x
    | 1, 3 => z * y
    | 0, 3 => z * y * x
    | _, _ => 1
  map_id i := by fin_cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd hij (by decide) | exact absurd hjk (by decide)
            | simp [SingleObj.comp_as_mul, mul_assoc]

lemma functor_ext_singleObj {N : Type} [Monoid N] {n : ℕ}
    {F₁ F₂ : ComposableArrows (SingleObj N) n}
    (h : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), F₁.map (homOfLE hij) = F₂.map (homOfLE hij)) :
    F₁ = F₂ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  rw [hf]
  simpa using h i j (leOfHom f)

lemma nerve_δ0_mkArrow3 {N : Type} [Monoid N] (x y z : N) :
    (nerve (SingleObj N)).map (SimplexCategory.δ (0 : Fin 4)).op (mkArrow3 x y z) =
      mkArrow2 y z := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl

lemma nerve_δ1_mkArrow3 {N : Type} [Monoid N] (x y z : N) :
    (nerve (SingleObj N)).map (SimplexCategory.δ (1 : Fin 4)).op (mkArrow3 x y z) =
      mkArrow2 (y * x) z := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl | exact mul_assoc z y x

lemma nerve_δ2_mkArrow3 {N : Type} [Monoid N] (x y z : N) :
    (nerve (SingleObj N)).map (SimplexCategory.δ (2 : Fin 4)).op (mkArrow3 x y z) =
      mkArrow2 x (z * y) := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl

lemma nerve_δ3_mkArrow3 {N : Type} [Monoid N] (x y z : N) :
    (nerve (SingleObj N)).map (SimplexCategory.δ (3 : Fin 4)).op (mkArrow3 x y z) =
      mkArrow2 x y := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl

lemma nerve_δ0_mkArrow2 {N : Type} [Monoid N] (x y : N) :
    (nerve (SingleObj N)).map (SimplexCategory.δ (0 : Fin 3)).op (mkArrow2 x y) =
      mkArrow1 y := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl

lemma nerve_δ1_mkArrow2 {N : Type} [Monoid N] (x y : N) :
    (nerve (SingleObj N)).map (SimplexCategory.δ (1 : Fin 3)).op (mkArrow2 x y) =
      mkArrow1 (y * x) := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl

lemma nerve_δ2_mkArrow2 {N : Type} [Monoid N] (x y : N) :
    (nerve (SingleObj N)).map (SimplexCategory.δ (2 : Fin 3)).op (mkArrow2 x y) =
      mkArrow1 x := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | rfl

lemma nerveMap_mkArrow2 (x y : M) :
    (nerveMap (SingleObj.mapHom M G ι)).app (op (SimplexCategory.mk 2)) (mkArrow2 x y) =
      mkArrow2 (ι x) (ι y) := by
  apply functor_ext_singleObj
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact map_one ι
    | rfl
    | exact map_mul ι y x

def realizeNerve {N : Type} [Monoid N] {n : ℕ} (σ : ComposableArrows (SingleObj N) n) :
    C(stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj (nerve (SingleObj N))) :=
  realizeSimplex (X := nerve (SingleObj N)) σ

lemma realizeNerve_map {N : Type} [Monoid N] {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (σ : ComposableArrows (SingleObj N) n) (s : stdSimplex ℝ (Fin (m + 1))) :
    realizeNerve ((nerve (SingleObj N)).map f.op σ) s =
      realizeNerve σ (stdSimplex.map f.toOrderHom s) :=
  realizeSimplex_map (X := nerve (SingleObj N)) f σ s

lemma classifyingMap_realizeNerve {n : ℕ} (σ : ComposableArrows (SingleObj M) n)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    (OMA.S_mo_122221.classifyingMap ι) (realizeNerve σ s) =
      realizeNerve ((nerveMap (SingleObj.mapHom M G ι)).app (op (SimplexCategory.mk n)) σ) s :=
  toTop_map_realizeSimplex (nerveMap (SingleObj.mapHom M G ι)) σ s

/-- Barycentric 3-simplex coordinates on Oct. -/
def octToDelta3 (v : Oct) : stdSimplex ℝ (Fin 4) :=
  ⟨![|v.1 1|, (1 - |v.1 0| - |v.1 1| + v.1 2) / 2, (1 - |v.1 0| - |v.1 1| - v.1 2) / 2, |v.1 0|],
   by
    have hv : |v.1 0| + |v.1 1| + |v.1 2| ≤ 1 := v.2
    have hz1 : -|v.1 2| ≤ v.1 2 := neg_abs_le _
    have hz2 : v.1 2 ≤ |v.1 2| := le_abs_self _
    constructor
    · intro i
      fin_cases i
      · simp [abs_nonneg]
      · simp; linarith
      · simp; linarith
      · simp [abs_nonneg]
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring⟩

lemma continuous_octToDelta3 : Continuous octToDelta3 := by
  refine Continuous.subtype_mk ?_ _
  have hc0 : Continuous (fun v : Oct => v.1 0) :=
    (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
  have hc1 : Continuous (fun v : Oct => v.1 1) :=
    (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
  have hc2 : Continuous (fun v : Oct => v.1 2) :=
    (continuous_apply (2 : Fin 3)).comp continuous_subtype_val
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact hc1.abs
  · exact (((continuous_const.sub hc0.abs).sub hc1.abs).add hc2).div_const 2
  · exact (((continuous_const.sub hc0.abs).sub hc1.abs).sub hc2).div_const 2
  · exact hc0.abs

/-- Barycentric 2-simplex coordinates on OctBd. -/
def octBdToDelta2 (v : OctBd) : stdSimplex ℝ (Fin 3) :=
  ⟨![|v.1 1|, |v.1 2|, |v.1 0|],
   by
    constructor
    · intro i
      fin_cases i <;> simp [abs_nonneg]
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hv : |v.1 0| + |v.1 1| + |v.1 2| = 1 := v.2
      linarith⟩

lemma continuous_octBdToDelta2 : Continuous octBdToDelta2 := by
  refine Continuous.subtype_mk ?_ _
  have hc0 : Continuous (fun v : OctBd => v.1 0) :=
    (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
  have hc1 : Continuous (fun v : OctBd => v.1 1) :=
    (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
  have hc2 : Continuous (fun v : OctBd => v.1 2) :=
    (continuous_apply (2 : Fin 3)).comp continuous_subtype_val
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact hc1.abs
  · exact hc2.abs
  · exact hc0.abs

lemma stdSimplex_map_δ0_3 (s : stdSimplex ℝ (Fin 3)) :
    (stdSimplex.map (SimplexCategory.δ (0 : Fin 4)).toOrderHom s).1 =
      ![0, s.1 0, s.1 1, s.1 2] := by
  ext j
  change (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (0 : Fin 4)) s.1) j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [Fin.succAbove]

lemma stdSimplex_map_δ1_3 (s : stdSimplex ℝ (Fin 3)) :
    (stdSimplex.map (SimplexCategory.δ (1 : Fin 4)).toOrderHom s).1 =
      ![s.1 0, 0, s.1 1, s.1 2] := by
  ext j
  change (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (1 : Fin 4)) s.1) j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [Fin.succAbove]

lemma stdSimplex_map_δ2_3 (s : stdSimplex ℝ (Fin 3)) :
    (stdSimplex.map (SimplexCategory.δ (2 : Fin 4)).toOrderHom s).1 =
      ![s.1 0, s.1 1, 0, s.1 2] := by
  ext j
  change (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (2 : Fin 4)) s.1) j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [Fin.succAbove]

lemma stdSimplex_map_δ3_3 (s : stdSimplex ℝ (Fin 3)) :
    (stdSimplex.map (SimplexCategory.δ (3 : Fin 4)).toOrderHom s).1 =
      ![s.1 0, s.1 1, s.1 2, 0] := by
  ext j
  change (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (3 : Fin 4)) s.1) j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j <;> simp [Fin.succAbove]

lemma stdSimplex_map_δ0_2 (s : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom s).1 =
      ![0, s.1 0, s.1 1] := by
  ext j
  change (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (0 : Fin 3)) s.1) j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> simp [Fin.succAbove]

lemma stdSimplex_map_δ1_2 (s : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)).toOrderHom s).1 =
      ![s.1 0, 0, s.1 1] := by
  ext j
  change (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (1 : Fin 3)) s.1) j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> simp [Fin.succAbove]

lemma stdSimplex_map_δ2_2 (s : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom s).1 =
      ![s.1 0, s.1 1, 0] := by
  ext j
  change (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (2 : Fin 3)) s.1) j = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases j <;> simp [Fin.succAbove]

def gb (i : Bool) : G := if i then FreeGroup.of sb0 else FreeGroup.of sb1
def gc (j : Bool) : G := if j then FreeGroup.of sc0 else FreeGroup.of sc1
def gt : G := FreeGroup.of st

def mb (i : Bool) : M := if i then mb0 else mb1
def mc (j : Bool) : M := if j then mc0 else mc1
def ma (i : Bool) : M := if i then ma0 else ma1
def md (j : Bool) : M := if j then md0 else md1

lemma ι_mb (i : Bool) : ι (mb i) = gb i := by cases i <;> simp [mb, gb, ι_mb0, ι_mb1]
lemma ι_mc (j : Bool) : ι (mc j) = gc j := by cases j <;> simp [mc, gc, ι_mc0, ι_mc1]
lemma ι_ma (i : Bool) : ι (ma i) = gb i * gt := by cases i <;> simp [ma, gb, gt, ι_ma0, ι_ma1]
lemma ι_md (j : Bool) : ι (md j) = gt * gc j := by cases j <;> simp [md, gc, gt, ι_md0, ι_md1]
lemma ma_mul_mc (i j : Bool) : ma i * mc j = mb i * md j := by
  cases i <;> cases j <;> rfl

def tetraG (i j : Bool) : ComposableArrows (SingleObj G) 3 :=
  mkArrow3 (gc j) gt (gb i)

def triUpM (i j : Bool) : ComposableArrows (SingleObj M) 2 :=
  mkArrow2 (mc j) (ma i)

def triDnM (i j : Bool) : ComposableArrows (SingleObj M) 2 :=
  mkArrow2 (md j) (mb i)

def betaPiece (i j : Bool) (v : Oct) : OMA.S_mo_122221.classifyingSpace G :=
  realizeNerve (tetraG i j) (octToDelta3 v)

lemma continuous_betaPiece (i j : Bool) : Continuous (betaPiece i j) :=
  (realizeNerve (tetraG i j)).continuous.comp continuous_octToDelta3

lemma betaPiece_eq_y0 (i : Bool) (v : Oct) (hy : v.1 1 = 0) :
    betaPiece i true v = betaPiece i false v := by
  let s : stdSimplex ℝ (Fin 3) :=
    ⟨![(1 - |v.1 0| + v.1 2) / 2, (1 - |v.1 0| - v.1 2) / 2, |v.1 0|], by
      have hv : |v.1 0| + |v.1 2| ≤ 1 := by
        have := v.2; unfold norm1 at this; rw [hy, abs_zero, add_zero] at this; exact this
      have hz1 : -|v.1 2| ≤ v.1 2 := neg_abs_le _
      have hz2 : v.1 2 ≤ |v.1 2| := le_abs_self _
      constructor
      · intro k; fin_cases k <;> simp [abs_nonneg] <;> linarith
      · rw [Fin.sum_univ_three]; simp; ring⟩
  have hs : octToDelta3 v = stdSimplex.map (SimplexCategory.δ (0 : Fin 4)).toOrderHom s := by
    apply Subtype.ext
    rw [stdSimplex_map_δ0_3]
    ext k; fin_cases k <;> simp [octToDelta3, s, hy]
  unfold betaPiece
  rw [hs, ← realizeNerve_map, ← realizeNerve_map]
  simp only [tetraG, nerve_δ0_mkArrow3]
  rfl

lemma betaPiece_eq_x0 (j : Bool) (v : Oct) (hx : v.1 0 = 0) :
    betaPiece true j v = betaPiece false j v := by
  let s : stdSimplex ℝ (Fin 3) :=
    ⟨![|v.1 1|, (1 - |v.1 1| + v.1 2) / 2, (1 - |v.1 1| - v.1 2) / 2], by
      have hv : |v.1 1| + |v.1 2| ≤ 1 := by
        have := v.2; unfold norm1 at this; rw [hx, abs_zero, zero_add] at this; exact this
      have hz1 : -|v.1 2| ≤ v.1 2 := neg_abs_le _
      have hz2 : v.1 2 ≤ |v.1 2| := le_abs_self _
      constructor
      · intro k; fin_cases k <;> simp [abs_nonneg] <;> linarith
      · rw [Fin.sum_univ_three]; simp; ring⟩
  have hs : octToDelta3 v = stdSimplex.map (SimplexCategory.δ (3 : Fin 4)).toOrderHom s := by
    apply Subtype.ext
    rw [stdSimplex_map_δ3_3]
    ext k; fin_cases k <;> simp [octToDelta3, s, hx]
  unfold betaPiece
  rw [hs, ← realizeNerve_map, ← realizeNerve_map]
  simp only [tetraG, nerve_δ3_mkArrow3]
  rfl

def betaFun (v : Oct) : OMA.S_mo_122221.classifyingSpace G :=
  if 0 ≤ v.1 0 then
    if 0 ≤ v.1 1 then betaPiece true true v else betaPiece true false v
  else
    if 0 ≤ v.1 1 then betaPiece false true v else betaPiece false false v

lemma continuous_betaFun : Continuous betaFun :=
  continuous_if2 ((continuous_apply 0).comp continuous_subtype_val)
    ((continuous_apply 1).comp continuous_subtype_val) _ continuous_betaPiece betaPiece_eq_y0
    betaPiece_eq_x0

def betaMap : C(Oct, OMA.S_mo_122221.classifyingSpace G) := ⟨betaFun, continuous_betaFun⟩

def alphaUpPiece (i j : Bool) (v : OctBd) : OMA.S_mo_122221.classifyingSpace M :=
  realizeNerve (triUpM i j) (octBdToDelta2 v)

def alphaDnPiece (i j : Bool) (v : OctBd) : OMA.S_mo_122221.classifyingSpace M :=
  realizeNerve (triDnM i j) (octBdToDelta2 v)

lemma continuous_alphaUpPiece (i j : Bool) : Continuous (alphaUpPiece i j) :=
  (realizeNerve (triUpM i j)).continuous.comp continuous_octBdToDelta2

lemma continuous_alphaDnPiece (i j : Bool) : Continuous (alphaDnPiece i j) :=
  (realizeNerve (triDnM i j)).continuous.comp continuous_octBdToDelta2

lemma alphaUpPiece_eq_y0 (i : Bool) (v : OctBd) (hy : v.1 1 = 0) :
    alphaUpPiece i true v = alphaUpPiece i false v := by
  let s : stdSimplex ℝ (Fin 2) :=
    ⟨![|v.1 2|, |v.1 0|], by
      constructor
      · intro k; fin_cases k <;> simp [abs_nonneg]
      · rw [Fin.sum_univ_two]; simp; have := v.2; unfold norm1 at this; rw [hy, abs_zero] at this; linarith⟩
  have hs : octBdToDelta2 v = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom s := by
    apply Subtype.ext; rw [stdSimplex_map_δ0_2]; ext k; fin_cases k <;> simp [octBdToDelta2, s, hy]
  unfold alphaUpPiece; rw [hs, ← realizeNerve_map, ← realizeNerve_map]
  simp only [triUpM, nerve_δ0_mkArrow2]
  rfl

lemma alphaUpPiece_eq_x0 (j : Bool) (v : OctBd) (hx : v.1 0 = 0) :
    alphaUpPiece true j v = alphaUpPiece false j v := by
  let s : stdSimplex ℝ (Fin 2) :=
    ⟨![|v.1 1|, |v.1 2|], by
      constructor
      · intro k; fin_cases k <;> simp [abs_nonneg]
      · rw [Fin.sum_univ_two]; simp; have := v.2; unfold norm1 at this; rw [hx, abs_zero] at this; linarith⟩
  have hs : octBdToDelta2 v = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom s := by
    apply Subtype.ext; rw [stdSimplex_map_δ2_2]; ext k; fin_cases k <;> simp [octBdToDelta2, s, hx]
  unfold alphaUpPiece; rw [hs, ← realizeNerve_map, ← realizeNerve_map]
  simp only [triUpM, nerve_δ2_mkArrow2]
  rfl

lemma alphaDnPiece_eq_y0 (i : Bool) (v : OctBd) (hy : v.1 1 = 0) :
    alphaDnPiece i true v = alphaDnPiece i false v := by
  let s : stdSimplex ℝ (Fin 2) :=
    ⟨![|v.1 2|, |v.1 0|], by
      constructor
      · intro k; fin_cases k <;> simp [abs_nonneg]
      · rw [Fin.sum_univ_two]; simp; have := v.2; unfold norm1 at this; rw [hy, abs_zero] at this; linarith⟩
  have hs : octBdToDelta2 v = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom s := by
    apply Subtype.ext; rw [stdSimplex_map_δ0_2]; ext k; fin_cases k <;> simp [octBdToDelta2, s, hy]
  unfold alphaDnPiece; rw [hs, ← realizeNerve_map, ← realizeNerve_map]
  simp only [triDnM, nerve_δ0_mkArrow2]
  rfl

lemma alphaDnPiece_eq_x0 (j : Bool) (v : OctBd) (hx : v.1 0 = 0) :
    alphaDnPiece true j v = alphaDnPiece false j v := by
  let s : stdSimplex ℝ (Fin 2) :=
    ⟨![|v.1 1|, |v.1 2|], by
      constructor
      · intro k; fin_cases k <;> simp [abs_nonneg]
      · rw [Fin.sum_univ_two]; simp; have := v.2; unfold norm1 at this; rw [hx, abs_zero] at this; linarith⟩
  have hs : octBdToDelta2 v = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom s := by
    apply Subtype.ext; rw [stdSimplex_map_δ2_2]; ext k; fin_cases k <;> simp [octBdToDelta2, s, hx]
  unfold alphaDnPiece; rw [hs, ← realizeNerve_map, ← realizeNerve_map]
  simp only [triDnM, nerve_δ2_mkArrow2]
  rfl

lemma alphaUp_eq_Dn_z0 (i j : Bool) (v : OctBd) (hz : v.1 2 = 0) :
    alphaUpPiece i j v = alphaDnPiece i j v := by
  let s : stdSimplex ℝ (Fin 2) :=
    ⟨![|v.1 1|, |v.1 0|], by
      constructor
      · intro k; fin_cases k <;> simp [abs_nonneg]
      · rw [Fin.sum_univ_two]; simp; have := v.2; unfold norm1 at this; rw [hz, abs_zero] at this; linarith⟩
  have hs : octBdToDelta2 v = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)).toOrderHom s := by
    apply Subtype.ext; rw [stdSimplex_map_δ1_2]; ext k; fin_cases k <;> simp [octBdToDelta2, s, hz]
  unfold alphaUpPiece alphaDnPiece
  rw [hs, ← realizeNerve_map, ← realizeNerve_map]
  simp only [triUpM, triDnM, nerve_δ1_mkArrow2, ma_mul_mc]
  rfl

def alphaFun (v : OctBd) : OMA.S_mo_122221.classifyingSpace M :=
  if 0 ≤ v.1 2 then
    if 0 ≤ v.1 0 then
      if 0 ≤ v.1 1 then alphaUpPiece true true v else alphaUpPiece true false v
    else
      if 0 ≤ v.1 1 then alphaUpPiece false true v else alphaUpPiece false false v
  else
    if 0 ≤ v.1 0 then
      if 0 ≤ v.1 1 then alphaDnPiece true true v else alphaDnPiece true false v
    else
      if 0 ≤ v.1 1 then alphaDnPiece false true v else alphaDnPiece false false v

lemma continuous_alphaFun : Continuous alphaFun := by
  have h := fun i => (continuous_apply i).comp (continuous_subtype_val (p := fun v : Vec3 => norm1 v = 1))
  refine continuous_if_le _ (h 2) _ _ (continuous_if2 (h 0) (h 1) _ continuous_alphaUpPiece
    alphaUpPiece_eq_y0 alphaUpPiece_eq_x0) (continuous_if2 (h 0) (h 1) _ continuous_alphaDnPiece
    alphaDnPiece_eq_y0 alphaDnPiece_eq_x0) fun v hz => ?_
  split_ifs <;> exact alphaUp_eq_Dn_z0 _ _ v hz

def alphaMap : C(OctBd, OMA.S_mo_122221.classifyingSpace M) := ⟨alphaFun, continuous_alphaFun⟩

lemma beta_comp_octBdIncl :
    betaMap.comp octBdIncl = (OMA.S_mo_122221.classifyingMap ι).comp alphaMap := by
  ext v
  change betaFun (octBdIncl v) = (OMA.S_mo_122221.classifyingMap ι) (alphaFun v)
  have hv : |v.1 0| + |v.1 1| + |v.1 2| = 1 := v.2
  have hUp : ∀ (i j : Bool), 0 ≤ v.1 2 →
      betaPiece i j (octBdIncl v) = (OMA.S_mo_122221.classifyingMap ι) (alphaUpPiece i j v) := by
    intro i j hz
    have hcoord : octToDelta3 (octBdIncl v) =
        stdSimplex.map (SimplexCategory.δ (2 : Fin 4)).toOrderHom (octBdToDelta2 v) := by
      apply Subtype.ext
      rw [stdSimplex_map_δ2_3]
      ext k; fin_cases k <;> simp [octToDelta3, octBdToDelta2, octBdIncl, abs_of_nonneg hz] <;>
        linarith [abs_of_nonneg hz]
    unfold betaPiece alphaUpPiece
    rw [hcoord, ← realizeNerve_map, classifyingMap_realizeNerve]
    simp only [tetraG, triUpM, nerve_δ2_mkArrow3, nerveMap_mkArrow2, ι_mc, ι_ma]
    rfl
  have hDn : ∀ (i j : Bool), v.1 2 ≤ 0 →
      betaPiece i j (octBdIncl v) = (OMA.S_mo_122221.classifyingMap ι) (alphaDnPiece i j v) := by
    intro i j hz
    have hcoord : octToDelta3 (octBdIncl v) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 4)).toOrderHom (octBdToDelta2 v) := by
      apply Subtype.ext
      rw [stdSimplex_map_δ1_3]
      ext k; fin_cases k <;> simp [octToDelta3, octBdToDelta2, octBdIncl, abs_of_nonpos hz] <;>
        linarith [abs_of_nonpos hz]
    unfold betaPiece alphaDnPiece
    rw [hcoord, ← realizeNerve_map, classifyingMap_realizeNerve]
    simp only [tetraG, triDnM, nerve_δ1_mkArrow3, nerveMap_mkArrow2, ι_md, ι_mb]
    rfl
  unfold betaFun alphaFun
  change (if 0 ≤ v.1 0 then
      if 0 ≤ v.1 1 then betaPiece true true (octBdIncl v) else betaPiece true false (octBdIncl v)
    else
      if 0 ≤ v.1 1 then betaPiece false true (octBdIncl v) else betaPiece false false (octBdIncl v)) = _
  by_cases hz : 0 ≤ v.1 2
  · rw [if_pos hz]
    by_cases hx : 0 ≤ v.1 0 <;> by_cases hy : 0 ≤ v.1 1 <;>
      simp only [hx, hy, ↓reduceIte] <;> exact hUp _ _ hz
  · rw [if_neg hz]
    have hz' : v.1 2 ≤ 0 := le_of_not_ge hz
    by_cases hx : 0 ≤ v.1 0 <;> by_cases hy : 0 ≤ v.1 1 <;>
      simp only [hx, hy, ↓reduceIte] <;> exact hDn _ _ hz'

lemma psiSimplex_mkArrow2_nonSpecial {x y : M}
    (hnot : ¬ (startsWithC0 x ∧ endsWithA0 y)) (s : stdSimplex ℝ (Fin 3)) :
    psiSimplex (mkArrow2 x y) s = pZeroBd := by
  apply Subtype.ext
  change psiVec (mkArrow2 x y) s = pZero
  unfold psiVec
  have hemp : Finset.univ.filter (isSpecial (mkArrow2 x y)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _
    rintro ⟨_, ⟨i, hir, hneL, hc0⟩, ⟨k, hrk, hneR, ha0⟩⟩
    fin_cases r
    · have hi0 : i = 0 := Fin.le_zero_iff.mp hir
      subst hi0; exact hneL (edgeM_refl _ 0)
    · have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact absurd (edgeM_refl _ 1) hneL
        · exact absurd hir (by decide)
      have hk2 : k = 2 := by
        fin_cases k
        · exact absurd hrk (by decide)
        · exact absurd (edgeM_refl _ 1) hneR
        · rfl
      subst hi0; subst hk2
      exact hnot ⟨hc0, ha0⟩
    · have hk2 : k = 2 := by
        fin_cases k
        · exact absurd hrk (by decide)
        · exact absurd hrk (by decide)
        · rfl
      subst hk2; exact hneR (edgeM_refl _ 2)
  rw [hemp, Finset.sum_empty, add_zero]

lemma psiSimplex_triUpM_tt (s : stdSimplex ℝ (Fin 3)) :
    psiSimplex (triUpM true true) s = qMap (2 * s.1 2) (2 * s.1 0) := by
  apply Subtype.ext
  change psiVec (triUpM true true) s = (qMap (2 * s.1 2) (2 * s.1 0)).1
  unfold psiVec
  have hmc0 : mc0 ≠ 1 := by intro h; have := congr_arg (fun z : M => FreeMonoid.toList z.1) h; simp [mc0, wc0] at this
  have hma0 : ma0 ≠ 1 := by intro h; have := congr_arg (fun z : M => FreeMonoid.toList z.1) h; simp [ma0, wa0] at this
  have hprod : ma0 * mc0 ≠ 1 := fun h => hma0 (M_mul_eq_one_iff ma0 mc0 |>.mp h).1
  have hspec1 : isSpecial (triUpM true true) 1 := by
    refine ⟨?_, ⟨0, by decide, hmc0, by decide⟩, ⟨2, by decide, hma0, by decide⟩⟩
    intro i hi
    have hi0 : i = 0 := by fin_cases i <;> first | rfl | exact absurd hi (by decide)
    subst hi0
    rw [sameClass_of_le _ (by decide)]
    exact hmc0
  have hfilt : Finset.univ.filter (isSpecial (triUpM true true)) = {1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨i, hir, hneL, _⟩, ⟨k, hrk, hneR, _⟩⟩
      fin_cases r
      · have hi0 : i = 0 := Fin.le_zero_iff.mp hir; subst hi0; exact absurd (edgeM_refl _ 0) hneL
      · rfl
      · have hk2 : k = 2 := by fin_cases k <;> first | rfl | exact absurd hrk (by decide)
        subst hk2; exact absurd (edgeM_refl _ 2) hneR
    · rintro rfl; exact hspec1
  rw [hfilt, Finset.sum_singleton]
  have hL : leftWeight (triUpM true true) 1 s = s.1 0 := by
    unfold leftWeight
    have hf : Finset.univ.filter (isBefore (triUpM true true) 1) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · simp [isBefore, sameClass_of_le _ (by decide : (0 : Fin 3) ≤ 1), edgeM, triUpM, mkArrow2, mc]
        exact hmc0
      · simp [isBefore]
      · simp [isBefore]
    rw [hf, Finset.sum_singleton]
  have hR : rightWeight (triUpM true true) 1 s = s.1 2 := by
    unfold rightWeight
    have hf : Finset.univ.filter (isAfter (triUpM true true) 1) = {2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · simp [isAfter]
      · simp [isAfter]
      · simp [isAfter, sameClass_of_le _ (by decide : (1 : Fin 3) ≤ 2), edgeM, triUpM, mkArrow2, ma]
        exact hma0
    rw [hf, Finset.sum_singleton]
  unfold psiTerm
  rw [hL, hR, add_sub_cancel]

lemma phi_comp_alpha : phi.comp alphaMap = gMap := by
  ext1 v
  change phi (alphaFun v) = gMapFun v
  unfold alphaFun gMapFun
  by_cases hz : 0 ≤ v.1 2
  · rw [if_pos hz, if_pos hz]
    by_cases hx : 0 ≤ v.1 0
    · rw [if_pos hx]
      by_cases hy : 0 ≤ v.1 1
      · rw [if_pos hy]
        unfold alphaUpPiece realizeNerve
        rw [phi_realizeSimplex, psiSimplex_triUpM_tt]
        simp [octBdToDelta2, abs_of_nonneg hx, abs_of_nonneg hy]
      · rw [if_neg hy]
        unfold alphaUpPiece realizeNerve triUpM
        rw [phi_realizeSimplex, psiSimplex_mkArrow2_nonSpecial (by decide)]
        rw [qMap_boundary (Or.inr (Or.inr (Or.inl (by linarith))))]
    · rw [if_neg hx]
      rw [qMap_boundary (Or.inl (by linarith))]
      split_ifs
      · unfold alphaUpPiece realizeNerve triUpM
        rw [phi_realizeSimplex, psiSimplex_mkArrow2_nonSpecial (by decide)]
      · unfold alphaUpPiece realizeNerve triUpM
        rw [phi_realizeSimplex, psiSimplex_mkArrow2_nonSpecial (by decide)]
  · rw [if_neg hz, if_neg hz]
    split_ifs <;>
      (unfold alphaDnPiece realizeNerve triDnM; rw [phi_realizeSimplex];
       rw [psiSimplex_mkArrow2_nonSpecial (by decide)])

/-- Radial gluing: a continuous map F : Oct -> OctBd whose boundary restriction is homotopic
to id yields a strict continuous retraction R : Oct -> OctBd. -/
lemma exists_oct_retraction_of_homotopic
    (F : C(Oct, OctBd)) (hH : (F.comp octBdIncl).Homotopic (ContinuousMap.id OctBd)) :
    ∃ R : C(Oct, OctBd), ∀ v : OctBd, R (octBdIncl v) = v := by
  obtain ⟨H⟩ := hH
  have hnorm_pos : ∀ x : Oct, 1 / 2 ≤ norm1 x.1 → 0 < norm1 x.1 := fun x hx => by linarith
  let S1 : Set Oct := {x : Oct | norm1 x.1 ≤ 1 / 2}
  let S2 : Set Oct := {x : Oct | 1 / 2 ≤ norm1 x.1}
  let Rfun : Oct → OctBd := fun x =>
    if h1 : norm1 x.1 ≤ 1 / 2 then
      F ⟨(2 : ℝ) • x.1, by rw [norm1_smul]; norm_num; linarith⟩
    else
      H (⟨clamp01 (2 * norm1 x.1 - 1), clamp01_mem _⟩,
         ⟨(norm1 x.1)⁻¹ • x.1, by
           have hp : 0 < norm1 x.1 := by linarith
           rw [norm1_smul, abs_of_pos (inv_pos.mpr hp)]
           exact inv_mul_cancel₀ (ne_of_gt hp)⟩)
  have hc_norm : Continuous (fun x : Oct => norm1 x.1) :=
    continuous_norm1.comp continuous_subtype_val
  have h1 : ContinuousOn Rfun S1 := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hinner : Continuous (fun y : S1 =>
        F ⟨(2 : ℝ) • y.1.1, by
          have hy : norm1 y.1.1 ≤ 1 / 2 := y.2
          rw [norm1_smul]; norm_num; linarith⟩) := by
      refine F.continuous.comp (Continuous.subtype_mk ?_ _)
      have hv : Continuous (fun y : S1 => y.1.1) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (continuous_const (y := (2 : ℝ))).smul hv
    refine hinner.congr (fun y => ?_)
    have hy : norm1 y.1.1 ≤ 1 / 2 := y.2
    change F _ = Rfun y.1
    dsimp only [Rfun]
    rw [dif_pos hy]
  have h2 : ContinuousOn Rfun S2 := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hnorm2 : Continuous (fun y : S2 => norm1 y.1.1) :=
      hc_norm.comp continuous_subtype_val
    have hI : Continuous (fun y : S2 => (⟨clamp01 (2 * norm1 y.1.1 - 1), clamp01_mem _⟩ : unitInterval)) :=
      Continuous.subtype_mk
        (continuous_clamp01.comp ((continuous_const.mul hnorm2).sub continuous_const)) _
    have hBd : Continuous (fun y : S2 =>
        (⟨(norm1 y.1.1)⁻¹ • y.1.1, by
          have hp : 0 < norm1 y.1.1 := hnorm_pos y.1 y.2
          rw [norm1_smul, abs_of_pos (inv_pos.mpr hp)]
          exact inv_mul_cancel₀ (ne_of_gt hp)⟩ : OctBd)) := by
      refine Continuous.subtype_mk ?_ _
      exact (hnorm2.inv₀ (fun y => ne_of_gt (hnorm_pos y.1 y.2))).smul
        (continuous_subtype_val.comp continuous_subtype_val)
    have houter : Continuous (fun y : S2 =>
        H (⟨clamp01 (2 * norm1 y.1.1 - 1), clamp01_mem _⟩,
           ⟨(norm1 y.1.1)⁻¹ • y.1.1, by
             have hp : 0 < norm1 y.1.1 := hnorm_pos y.1 y.2
             rw [norm1_smul, abs_of_pos (inv_pos.mpr hp)]
             exact inv_mul_cancel₀ (ne_of_gt hp)⟩)) :=
      H.continuous.comp (hI.prodMk hBd)
    refine houter.congr (fun y => ?_)
    change H _ = Rfun y.1
    dsimp only [Rfun]
    split_ifs with hle
    · have hy2 : 1 / 2 ≤ norm1 y.1.1 := y.2
      have heq : norm1 y.1.1 = 1 / 2 := le_antisymm hle hy2
      have h0 : (⟨clamp01 (2 * norm1 y.1.1 - 1), clamp01_mem _⟩ : unitInterval) = 0 := by
        apply Subtype.ext; simp [heq, clamp01]
      rw [h0, H.apply_zero]
      change F (octBdIncl _) = F _
      congr 1; apply Subtype.ext
      change (norm1 y.1.1)⁻¹ • y.1.1 = (2 : ℝ) • y.1.1
      rw [heq]; norm_num
    · rfl
  have hcl1 : IsClosed S1 := isClosed_le hc_norm continuous_const
  have hcl2 : IsClosed S2 := isClosed_le continuous_const hc_norm
  have hunion : S1 ∪ S2 = Set.univ := by ext x; simp [S1, S2, le_total]
  have hRcont : Continuous Rfun := by
    rw [← continuousOn_univ, ← hunion]
    exact h1.union_of_isClosed h2 hcl1 hcl2
  refine ⟨⟨Rfun, hRcont⟩, fun v => ?_⟩
  change Rfun (octBdIncl v) = v
  dsimp only [Rfun]
  have hnot : ¬ norm1 (octBdIncl v).1 ≤ 1 / 2 := by
    change ¬ norm1 v.1 ≤ 1 / 2; rw [v.2]; norm_num
  rw [dif_neg hnot]
  have h1I : (⟨clamp01 (2 * norm1 (octBdIncl v).1 - 1), clamp01_mem _⟩ : unitInterval) = 1 := by
    apply Subtype.ext; change clamp01 (2 * norm1 v.1 - 1) = 1
    rw [v.2]; norm_num [clamp01]
  have hbd : (⟨(norm1 (octBdIncl v).1)⁻¹ • (octBdIncl v).1, by
      have hp : 0 < norm1 (octBdIncl v).1 := by change 0 < norm1 v.1; rw [v.2]; norm_num
      rw [norm1_smul, abs_of_pos (inv_pos.mpr hp)]; exact inv_mul_cancel₀ (ne_of_gt hp)⟩ : OctBd) = v := by
    apply Subtype.ext; change (norm1 v.1)⁻¹ • v.1 = v.1
    rw [v.2, inv_one, one_smul]
  rw [h1I, hbd, H.apply_one]
  rfl

/-- Minkowski gauge of the centered 3-simplex in ℝ^3. -/
def rho (v : Vec3) : ℝ :=
  max (max (-4 * v 0) (-4 * v 1)) (max (-4 * v 2) (4 * (v 0 + v 1 + v 2)))

lemma continuous_rho : Continuous rho := by
  unfold rho
  have h0 : Continuous (fun v : Vec3 => v 0) := continuous_apply (0 : Fin 3)
  have h1 : Continuous (fun v : Vec3 => v 1) := continuous_apply (1 : Fin 3)
  have h2 : Continuous (fun v : Vec3 => v 2) := continuous_apply (2 : Fin 3)
  exact ((continuous_const.mul h0).max (continuous_const.mul h1)).max
    ((continuous_const.mul h2).max (continuous_const.mul ((h0.add h1).add h2)))

lemma rho_ge_0 (v : Vec3) : -4 * v 0 ≤ rho v :=
  le_trans (le_max_left _ _) (le_max_left _ _)
lemma rho_ge_1 (v : Vec3) : -4 * v 1 ≤ rho v :=
  le_trans (le_max_right _ _) (le_max_left _ _)
lemma rho_ge_2 (v : Vec3) : -4 * v 2 ≤ rho v :=
  le_trans (le_max_left _ _) (le_max_right _ _)
lemma rho_ge_3 (v : Vec3) : 4 * (v 0 + v 1 + v 2) ≤ rho v :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma norm1_le_two_rho (v : Vec3) : norm1 v ≤ 2 * rho v := by
  have h0 := rho_ge_0 v
  have h1 := rho_ge_1 v
  have h2 := rho_ge_2 v
  have h3 := rho_ge_3 v
  unfold norm1
  rcases le_total 0 (v 0) with s0 | s0 <;>
  rcases le_total 0 (v 1) with s1 | s1 <;>
  rcases le_total 0 (v 2) with s2 | s2
  · rw [abs_of_nonneg s0, abs_of_nonneg s1, abs_of_nonneg s2]; linarith
  · rw [abs_of_nonneg s0, abs_of_nonneg s1, abs_of_nonpos s2]; linarith
  · rw [abs_of_nonneg s0, abs_of_nonpos s1, abs_of_nonneg s2]; linarith
  · rw [abs_of_nonneg s0, abs_of_nonpos s1, abs_of_nonpos s2]; linarith
  · rw [abs_of_nonpos s0, abs_of_nonneg s1, abs_of_nonneg s2]; linarith
  · rw [abs_of_nonpos s0, abs_of_nonneg s1, abs_of_nonpos s2]; linarith
  · rw [abs_of_nonpos s0, abs_of_nonpos s1, abs_of_nonneg s2]; linarith
  · rw [abs_of_nonpos s0, abs_of_nonpos s1, abs_of_nonpos s2]; linarith

lemma rho_le_four_norm1 (v : Vec3) : rho v ≤ 4 * norm1 v := by
  unfold rho norm1
  have h0 : -v 0 ≤ |v 0| := neg_le_abs _
  have h1 : -v 1 ≤ |v 1| := neg_le_abs _
  have h2 : -v 2 ≤ |v 2| := neg_le_abs _
  have g0 : v 0 ≤ |v 0| := le_abs_self _
  have g1 : v 1 ≤ |v 1| := le_abs_self _
  have g2 : v 2 ≤ |v 2| := le_abs_self _
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith

lemma rho_nonneg (v : Vec3) : 0 ≤ rho v := by
  linarith [norm1_nonneg v, norm1_le_two_rho v]

lemma rho_pos_of_ne_zero {v : Vec3} (hv : v ≠ 0) : 0 < rho v := by
  linarith [norm1_pos_of_ne_zero hv, norm1_le_two_rho v]

lemma rho_smul {c : ℝ} (hc : 0 ≤ c) (v : Vec3) : rho (c • v) = c * rho v := by
  unfold rho
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
  congr 1 <;> congr 1 <;> ring

def toOctVec (v : Vec3) : Vec3 :=
  if v = 0 then 0 else (rho v / norm1 v) • v

lemma norm1_toOctVec (v : Vec3) : norm1 (toOctVec v) = rho v := by
  unfold toOctVec
  split_ifs with hv
  · subst hv; simp [norm1, rho]
  · have hn : 0 < norm1 v := norm1_pos_of_ne_zero hv
    have hr : 0 ≤ rho v := rho_nonneg v
    rw [norm1_smul, abs_of_nonneg (div_nonneg hr (le_of_lt hn)), div_mul_cancel₀ _ (ne_of_gt hn)]

lemma continuous_toOctVec : Continuous toOctVec := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 13, by linarith, fun u hu => ?_⟩
    rw [dist_zero_right] at hu
    have hto0 : toOctVec 0 = 0 := by simp [toOctVec]
    rw [hto0, dist_zero_right]
    have hle1 : ‖toOctVec u‖ ≤ norm1 (toOctVec u) := by
      rw [pi_norm_le_iff_of_nonneg (norm1_nonneg _)]
      intro i
      fin_cases i
      · change |toOctVec u 0| ≤ |toOctVec u 0| + |toOctVec u 1| + |toOctVec u 2|
        linarith [abs_nonneg (toOctVec u 1), abs_nonneg (toOctVec u 2)]
      · change |toOctVec u 1| ≤ |toOctVec u 0| + |toOctVec u 1| + |toOctVec u 2|
        linarith [abs_nonneg (toOctVec u 0), abs_nonneg (toOctVec u 2)]
      · change |toOctVec u 2| ≤ |toOctVec u 0| + |toOctVec u 1| + |toOctVec u 2|
        linarith [abs_nonneg (toOctVec u 0), abs_nonneg (toOctVec u 1)]
    have hle2 : norm1 u ≤ 3 * ‖u‖ := by
      unfold norm1
      have a0 : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 0
      have a1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
      have a2 : |u 2| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 2
      linarith
    have hle3 : norm1 (toOctVec u) ≤ 12 * ‖u‖ := by
      rw [norm1_toOctVec]
      linarith [rho_le_four_norm1 u]
    linarith
  · have hopen : IsOpen {u : Vec3 | u ≠ 0} := isOpen_ne
    have hcont : ContinuousAt (fun u : Vec3 => (rho u / norm1 u) • u) v :=
      ((continuous_rho.continuousAt.div continuous_norm1.continuousAt
        (ne_of_gt (norm1_pos_of_ne_zero hv))).smul continuousAt_id)
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hv] with u hu
    simp [toOctVec, hu]

def simplexCenter (w : stdSimplex ℝ (Fin 4)) : Vec3 :=
  ![w.1 0 - 1 / 4, w.1 1 - 1 / 4, w.1 2 - 1 / 4]

lemma continuous_simplexCenter : Continuous simplexCenter := by
  unfold simplexCenter
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact ((continuous_apply (0 : Fin 4)).comp continuous_subtype_val).sub continuous_const
  · exact ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val).sub continuous_const
  · exact ((continuous_apply (2 : Fin 4)).comp continuous_subtype_val).sub continuous_const

lemma rho_simplexCenter (w : stdSimplex ℝ (Fin 4)) :
    rho (simplexCenter w) =
      max (max (1 - 4 * w.1 0) (1 - 4 * w.1 1))
          (max (1 - 4 * w.1 2) (1 - 4 * w.1 3)) := by
  have hsum : w.1 0 + w.1 1 + w.1 2 + w.1 3 = 1 := by
    have := w.2.2; rw [Fin.sum_univ_four] at this; exact this
  unfold rho simplexCenter
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  · congr 1 <;> ring
  · congr 1 <;> linarith

lemma rho_simplexCenter_le_one (w : stdSimplex ℝ (Fin 4)) : rho (simplexCenter w) ≤ 1 := by
  rw [rho_simplexCenter]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith [w.2.1 0, w.2.1 1, w.2.1 2, w.2.1 3]

lemma rho_simplexCenter_eq_one {w : stdSimplex ℝ (Fin 4)} (h : ∃ i : Fin 4, w.1 i = 0) :
    rho (simplexCenter w) = 1 := by
  apply le_antisymm (rho_simplexCenter_le_one w)
  rw [rho_simplexCenter]
  rcases h with ⟨i, hi⟩
  fin_cases i
  · have h0 : w.1 0 = 0 := hi
    exact le_trans (by linarith : (1 : ℝ) ≤ 1 - 4 * w.1 0) (le_trans (le_max_left _ _) (le_max_left _ _))
  · have h1 : w.1 1 = 0 := hi
    exact le_trans (by linarith : (1 : ℝ) ≤ 1 - 4 * w.1 1) (le_trans (le_max_right _ _) (le_max_left _ _))
  · have h2 : w.1 2 = 0 := hi
    exact le_trans (by linarith : (1 : ℝ) ≤ 1 - 4 * w.1 2) (le_trans (le_max_left _ _) (le_max_right _ _))
  · have h3 : w.1 3 = 0 := hi
    exact le_trans (by linarith : (1 : ℝ) ≤ 1 - 4 * w.1 3) (le_trans (le_max_right _ _) (le_max_right _ _))

def simplexToOct (w : stdSimplex ℝ (Fin 4)) : Oct :=
  ⟨toOctVec (simplexCenter w), by rw [norm1_toOctVec]; exact rho_simplexCenter_le_one w⟩

lemma continuous_simplexToOct : Continuous simplexToOct :=
  Continuous.subtype_mk (continuous_toOctVec.comp continuous_simplexCenter) _

def octBdToSimplex (y : OctBd) : stdSimplex ℝ (Fin 4) :=
  let u := (rho y.1)⁻¹ • y.1
  ⟨![1 / 4 + u 0, 1 / 4 + u 1, 1 / 4 + u 2, 1 / 4 - (u 0 + u 1 + u 2)], by
    have hyne : y.1 ≠ 0 := by intro h; have := y.2; simp [h, norm1] at this
    have hpos : 0 < rho y.1 := rho_pos_of_ne_zero hyne
    have hru : rho u = 1 := by
      dsimp only [u]; rw [rho_smul (le_of_lt (inv_pos.mpr hpos)), inv_mul_cancel₀ (ne_of_gt hpos)]
    constructor
    · intro i
      fin_cases i
      · simp; linarith [rho_ge_0 u]
      · simp; linarith [rho_ge_1 u]
      · simp; linarith [rho_ge_2 u]
      · simp; linarith [rho_ge_3 u]
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring⟩

lemma continuous_octBdToSimplex : Continuous octBdToSimplex := by
  have hyne : ∀ y : OctBd, y.1 ≠ 0 := fun y h => by have := y.2; simp [h, norm1] at this
  have hrho : Continuous (fun y : OctBd => rho y.1) :=
    continuous_rho.comp continuous_subtype_val
  have hu : Continuous (fun y : OctBd => (rho y.1)⁻¹ • y.1) :=
    (hrho.inv₀ (fun y => ne_of_gt (rho_pos_of_ne_zero (hyne y)))).smul continuous_subtype_val
  have hu0 : Continuous (fun y : OctBd => ((rho y.1)⁻¹ • y.1) 0) := (continuous_apply (0 : Fin 3)).comp hu
  have hu1 : Continuous (fun y : OctBd => ((rho y.1)⁻¹ • y.1) 1) := (continuous_apply (1 : Fin 3)).comp hu
  have hu2 : Continuous (fun y : OctBd => ((rho y.1)⁻¹ • y.1) 2) := (continuous_apply (2 : Fin 3)).comp hu
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_const.add hu0
  · exact continuous_const.add hu1
  · exact continuous_const.add hu2
  · exact continuous_const.sub ((hu0.add hu1).add hu2)

lemma octBdToSimplex_mem_boundary (y : OctBd) : ∃ i : Fin 4, (octBdToSimplex y).1 i = 0 := by
  set u := (rho y.1)⁻¹ • y.1
  have hyne : y.1 ≠ 0 := fun h => by have := y.2; simp [h, norm1] at this
  have hpos : 0 < rho y.1 := rho_pos_of_ne_zero hyne
  have hru : rho u = 1 := by
    dsimp only [u]; rw [rho_smul (le_of_lt (inv_pos.mpr hpos)), inv_mul_cancel₀ (ne_of_gt hpos)]
  unfold rho at hru
  rcases max_choice (max (-4 * u 0) (-4 * u 1)) (max (-4 * u 2) (4 * (u 0 + u 1 + u 2))) with hL | hR
  · rw [hL] at hru
    rcases max_choice (-4 * u 0) (-4 * u 1) with h0 | h1
    · rw [h0] at hru; exact ⟨0, by change 1 / 4 + u 0 = 0; linarith⟩
    · rw [h1] at hru; exact ⟨1, by change 1 / 4 + u 1 = 0; linarith⟩
  · rw [hR] at hru
    rcases max_choice (-4 * u 2) (4 * (u 0 + u 1 + u 2)) with h2 | h3
    · rw [h2] at hru; exact ⟨2, by change 1 / 4 + u 2 = 0; linarith⟩
    · rw [h3] at hru; exact ⟨3, by change 1 / 4 - (u 0 + u 1 + u 2) = 0; linarith⟩

/-- Transport a retraction R : Oct -> OctBd to a retraction r : Δ^3 -> ∂Δ^3. -/
lemma exists_simplex_retraction_of_oct (R : C(Oct, OctBd)) (hR : ∀ v : OctBd, R (octBdIncl v) = v) :
    ∃ r : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      Continuous r ∧
      (∀ x, ∃ i : Fin 4, (r x).1 i = 0) ∧
      (∀ x, (∃ i : Fin 4, x.1 i = 0) → r x = x) := by
  let r : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun w => octBdToSimplex (R (simplexToOct w))
  refine ⟨r, continuous_octBdToSimplex.comp (R.continuous.comp continuous_simplexToOct),
    fun x => octBdToSimplex_mem_boundary _, fun w hw => ?_⟩
  have hrho1 : rho (simplexCenter w) = 1 := rho_simplexCenter_eq_one hw
  have hvne : simplexCenter w ≠ 0 := by
    intro h; rw [h] at hrho1; simp [rho] at hrho1
  have hn_pos : 0 < norm1 (simplexCenter w) := norm1_pos_of_ne_zero hvne
  let y : OctBd := ⟨(simplexToOct w).1, by
    change norm1 (toOctVec (simplexCenter w)) = 1
    rw [norm1_toOctVec, hrho1]⟩
  have hRy : R (simplexToOct w) = y := hR y
  dsimp only [r]
  rw [hRy]
  have hy_val : y.1 = (norm1 (simplexCenter w))⁻¹ • simplexCenter w := by
    change toOctVec (simplexCenter w) = _
    unfold toOctVec
    rw [if_neg hvne, hrho1, one_div]
  have hrhoy : rho y.1 = (norm1 (simplexCenter w))⁻¹ := by
    rw [hy_val, rho_smul (le_of_lt (inv_pos.mpr hn_pos)), hrho1, mul_one]
  have hu : (rho y.1)⁻¹ • y.1 = simplexCenter w := by
    rw [hrhoy, hy_val, inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt hn_pos), one_smul]
  have hsum : w.1 0 + w.1 1 + w.1 2 + w.1 3 = 1 := by
    have := w.2.2; rw [Fin.sum_univ_four] at this; exact this
  apply Subtype.ext
  ext i
  unfold octBdToSimplex
  dsimp only
  rw [hu]
  unfold simplexCenter
  fin_cases i
  · change 1 / 4 + (w.1 0 - 1 / 4) = w.1 0; linarith
  · change 1 / 4 + (w.1 1 - 1 / 4) = w.1 1; linarith
  · change 1 / 4 + (w.1 2 - 1 / 4) = w.1 2; linarith
  · change 1 / 4 - ((w.1 0 - 1 / 4) + (w.1 1 - 1 / 4) + (w.1 2 - 1 / 4)) = w.1 3; linarith

end AlphaBetaRetraction

/-! ## Part 5: Sperner's lemma via Kuhn triangulation and No-Retraction on Δ^3 -/

lemma goodFacets_parity {n : ℕ} (g : Fin (n + 2) → Fin (n + 2)) :
    ((Finset.univ.filter (fun k : Fin (n + 2) =>
      ∀ j : Fin (n + 1), ∃ m : Fin (n + 2), m ≠ k ∧ g m = j.castSucc)).card : ZMod 2) =
    if Function.Surjective g then 1 else 0 := by
  by_cases hA : ∀ j : Fin (n + 1), ∃ m, g m = j.castSucc
  swap
  · push Not at hA
    obtain ⟨j, hj⟩ := hA
    rw [Finset.filter_false_of_mem fun k _ h => ?_, if_neg fun h => ?_]
    · rfl
    · obtain ⟨m, hm⟩ := h j.castSucc; exact hj m hm
    · obtain ⟨m, -, hm⟩ := h j; exact hj m hm
  by_cases hs : Function.Surjective g
  · obtain ⟨k0, hk0⟩ := hs (Fin.last _)
    rw [if_pos hs, Finset.card_eq_one.mpr ⟨k0, Finset.ext fun k => ?_⟩, Nat.cast_one]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => by_contra fun hk => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr fun e => hk ((Finite.injective_iff_surjective.mpr hs) (e.trans hk0.symm))
      obtain ⟨m, hmk, hm⟩ := h j
      exact hmk ((Finite.injective_iff_surjective.mpr hs) (hm.trans hj))
    · rintro rfl j
      obtain ⟨m, hm⟩ := hA j
      exact ⟨m, fun e => by subst e; exact Fin.castSucc_ne_last j (hm.symm.trans hk0), hm⟩
  have hl : ∀ m, g m ≠ Fin.last _ := fun m hm => hs fun y => by
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last y
    exacts [hA j, ⟨m, hm⟩]
  obtain ⟨m1, m2, h12, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m => (g m).castPred (hl m)) (by simp)
  rw [if_neg hs, Finset.card_eq_two.mpr ⟨m1, m2, h12, Finset.ext fun k => ?_⟩]
  · rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have he' : g m1 = g m2 := by simpa using congr_arg Fin.castSucc he
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have hsub : (Finset.univ.image Fin.castSucc : Finset (Fin (n + 2))) ⊆ (Finset.univ.erase k).image g := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨m, hmk, hm⟩ := h j
      exact Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ _⟩, hm⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _)] at hc
    have hinj := Finset.injOn_of_card_image_eq (s := Finset.univ.erase k) (le_antisymm Finset.card_image_le (by simpa using hc))
    exact h12 (hinj (by simpa using hk.1.symm) (by simpa using hk.2.symm) he')
  · rintro (rfl | rfl) j
    · by_cases hj : g m2 = j.castSucc
      · exact ⟨m2, h12.symm, hj⟩
      obtain ⟨m, hm⟩ := hA j
      exact ⟨m, fun e => hj (by rw [← he', ← e, hm]), hm⟩
    · by_cases hj : g m1 = j.castSucc
      · exact ⟨m1, h12, hj⟩
      obtain ⟨m, hm⟩ := hA j
      exact ⟨m, fun e => hj (by rw [he', ← e, hm]), hm⟩

section SpernerAndNoRetraction
open scoped Classical
/-- Extended cumulative coordinates for a grid point a : Fin d -> Nat in Δ^d_N. -/
def extCum (d N : ℕ) (a : Fin d → ℕ) (k : ℕ) : ℕ :=
  if h0 : k = 0 then 0 else if h : k ≤ d then a ⟨k - 1, by omega⟩ else N

def baryNat (d N : ℕ) (a : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  extCum d N a (i.val + 1) - extCum d N a i.val

lemma extCum_mono {d N : ℕ} {a : Fin d → ℕ}
    (hmono : ∀ i j : Fin d, i ≤ j → a i ≤ a j) (hle : ∀ i : Fin d, a i ≤ N)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : extCum d N a k₁ ≤ extCum d N a k₂ := by
  unfold extCum
  split_ifs with h1 h2 h3 h4 h5
  all_goals try omega
  · exact hmono ⟨k₁ - 1, by omega⟩ ⟨k₂ - 1, by omega⟩ (by show k₁ - 1 ≤ k₂ - 1; omega)
  · exact hle ⟨k₁ - 1, by omega⟩

lemma sum_baryNat {d N : ℕ} {a : Fin d → ℕ}
    (hmono : ∀ i j : Fin d, i ≤ j → a i ≤ a j) (hle : ∀ i : Fin d, a i ≤ N) :
    ∑ i : Fin (d + 1), baryNat d N a i = N := by
  unfold baryNat
  rw [Fin.sum_univ_eq_sum_range (fun i => extCum d N a (i + 1) - extCum d N a i),
    Finset.sum_range_tsub fun _ _ h => extCum_mono hmono hle h]
  simp [extCum]

lemma cycleLeft_apply_lt {n : ℕ} (i : Fin (n + 1)) (h : i.val + 1 < n + 1) :
    (finRotate (n + 1) i).val = i.val + 1 :=
  coe_finRotate_of_ne_last fun e => by simp [e] at h

lemma cycleLeft_symm_apply_zero (n : ℕ) : (finRotate (n + 1)).symm 0 = Fin.last n := by
  rw [Equiv.symm_apply_eq, finRotate_last]

lemma cycleLeft_symm_apply_pos {n : ℕ} (i : Fin (n + 1)) (h : 0 < i.val) :
    ((finRotate (n + 1)).symm i).val = i.val - 1 :=
  coe_finRotate_symm_of_ne_zero fun e => by simp [e] at h

/-- A Kuhn d-simplex inside the monotone grid Δ^d_N. -/
structure KuhnSimplex (d N : ℕ) where
  p : Fin d → Fin N
  π : Equiv.Perm (Fin d)
  hp_mono : ∀ i j : Fin d, i ≤ j → (p i).val ≤ (p j).val
  htie : ∀ (i : Fin d) (hi : i.val + 1 < d),
    (p i).val = (p ⟨i.val + 1, hi⟩).val →
      (π.symm ⟨i.val + 1, hi⟩).val < (π.symm i).val

lemma KuhnSimplex.ext {d N : ℕ} {σ₁ σ₂ : KuhnSimplex d N}
    (hp : σ₁.p = σ₂.p) (hπ : σ₁.π = σ₂.π) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; simp only at hp hπ; subst hp; subst hπ; rfl

instance (d N : ℕ) : Fintype (KuhnSimplex d N) :=
  Fintype.ofEquiv
    { x : (Fin d → Fin N) × Equiv.Perm (Fin d) //
      (∀ i j : Fin d, i ≤ j → (x.1 i).val ≤ (x.1 j).val) ∧
      (∀ (i : Fin d) (hi : i.val + 1 < d),
        (x.1 i).val = (x.1 ⟨i.val + 1, hi⟩).val →
          (x.2.symm ⟨i.val + 1, hi⟩).val < (x.2.symm i).val) }
    { toFun := fun ⟨⟨p, π⟩, h1, h2⟩ => ⟨p, π, h1, h2⟩
      invFun := fun σ => ⟨⟨σ.p, σ.π⟩, σ.hp_mono, σ.htie⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

def kuhnVertex {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) : ℕ :=
  (σ.p i).val + if (σ.π.symm i).val < k.val then 1 else 0

lemma kuhnVertex_le {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) :
    kuhnVertex σ k i ≤ N := by
  unfold kuhnVertex
  have hlt := (σ.p i).isLt
  split_ifs <;> omega

lemma kuhnVertex_mono_step {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (i : Fin d) (hi : i.val + 1 < d) :
    kuhnVertex σ k i ≤ kuhnVertex σ k ⟨i.val + 1, hi⟩ := by
  unfold kuhnVertex
  have hle : (σ.p i).val ≤ (σ.p ⟨i.val + 1, hi⟩).val :=
    σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
  rcases lt_or_eq_of_le hle with hlt | heq
  · split_ifs <;> omega
  · have ht := σ.htie i hi heq
    split_ifs <;> omega

lemma kuhnVertex_mono {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (i j : Fin d) (hij : i ≤ j) : kuhnVertex σ k i ≤ kuhnVertex σ k j := by
  have h : ∀ t : ℕ, ∀ (a : Fin d) (ha : a.val + t < d),
      kuhnVertex σ k a ≤ kuhnVertex σ k ⟨a.val + t, ha⟩ := by
    intro t
    induction t with
    | zero => intro a _; exact le_refl _
    | succ t ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := kuhnVertex_mono_step σ k ⟨a.val + t, by omega⟩ (by simpa [Nat.add_assoc] using ha)
      exact le_trans h1 h2
  have hij' : i.val ≤ j.val := hij
  have hstep := h (j.val - i.val) i (by omega)
  convert hstep using 2
  ext; simp; omega

def IsSperner (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1)) : Prop :=
  ∀ (v : Fin (d + 1) → ℕ), (∑ i, v i = N) → ∀ i : Fin (d + 1), v i = 0 → c v ≠ i

def vColor (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) (k : Fin (d + 1)) : Fin (d + 1) :=
  c (baryNat d N (kuhnVertex σ k))

def IsPanchromatic (d N : ℕ) (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (σ : KuhnSimplex d N) : Prop :=
  Function.Surjective (vColor d N c σ)

def IsGoodFacet (n N : ℕ) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2)) : Prop :=
  ∀ j : Fin (n + 1), ∃ m : Fin (n + 2), m ≠ k ∧ vColor (n + 1) N c σ m = j.castSucc

def IsTopBoundary {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2)) : Prop :=
  k = 0 ∧ σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N

lemma goodFacet_not_botBoundary {n N : ℕ} {c : (Fin (n + 2) → ℕ) → Fin (n + 2)}
    (hc : IsSperner (n + 1) N c) {σ : KuhnSimplex (n + 1) N} {k : Fin (n + 2)}
    (hg : IsGoodFacet n N c σ k) (hk : k = Fin.last (n + 1))
    (hπ : σ.π (Fin.last n) = 0) (hp : (σ.p 0).val = 0) : False := by
  obtain ⟨m, hmk, hcm⟩ := hg 0
  have hmlt : m.val < n + 1 := by
    have := m.isLt
    have hne : m.val ≠ n + 1 := fun h => hmk (by rw [hk]; exact Fin.ext h)
    omega
  have hsymm : (σ.π.symm 0).val = n := by
    rw [← hπ, Equiv.symm_apply_apply]; rfl
  have hvm0 : kuhnVertex σ m 0 = 0 := by
    unfold kuhnVertex
    rw [hp, hsymm, if_neg (by omega)]
  have hb0 : baryNat (n + 1) N (kuhnVertex σ m) 0 = 0 := by
    simp [baryNat, extCum, hvm0]
  have hsum := sum_baryNat (kuhnVertex_mono σ m) (kuhnVertex_le σ m)
  exact hc _ hsum 0 hb0 hcm

lemma goodFacet_not_midBoundary {n N : ℕ} {c : (Fin (n + 2) → ℕ) → Fin (n + 2)}
    (hc : IsSperner (n + 1) N c) {σ : KuhnSimplex (n + 1) N} {k : Fin (n + 2)}
    (hg : IsGoodFacet n N c σ k) (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (hidx : (σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1)
    (hp : (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val) : False := by
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, by omega⟩
  let ia := σ.π a
  let ib := σ.π b
  have hidx' : ia.val = ib.val + 1 := hidx
  obtain ⟨m, hmk, hcm⟩ := hg ia
  have hmne : m.val ≠ k.val := fun h => hmk (Fin.ext h)
  have hsymm_a : (σ.π.symm ia).val = k.val - 1 := by simp [ia, a]
  have hsymm_b : (σ.π.symm ib).val = k.val := by simp [ib, b]
  have hveq : kuhnVertex σ m ia = kuhnVertex σ m ib := by
    unfold kuhnVertex
    rw [hsymm_a, hsymm_b]
    have hp' : (σ.p ia).val = (σ.p ib).val := hp.symm
    rw [hp']
    by_cases hlt : m.val < k.val
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_pos (by omega), if_pos (by omega)]
  have hbia : baryNat (n + 1) N (kuhnVertex σ m) ia.castSucc = 0 := by
    change extCum (n + 1) N (kuhnVertex σ m) (ia.val + 1) -
      extCum (n + 1) N (kuhnVertex σ m) ia.val = 0
    have hia_pos : 0 < ia.val := by omega
    have hia_lt : ia.val < n + 1 := ia.isLt
    have h1 : ia.val + 1 ≤ n + 1 := by omega
    have h2 : ia.val ≤ n + 1 := by omega
    unfold extCum
    rw [dif_neg (Nat.succ_ne_zero _), dif_pos h1, dif_neg (Nat.ne_of_gt hia_pos), dif_pos h2]
    have hprev : (⟨ia.val - 1, by omega⟩ : Fin (n + 1)) = ib := by
      ext; change ia.val - 1 = ib.val; omega
    have hcur : (⟨ia.val + 1 - 1, by omega⟩ : Fin (n + 1)) = ia := by ext; simp
    rw [hprev, hcur, hveq, Nat.sub_self]
  have hsum := sum_baryNat (kuhnVertex_mono σ m) (kuhnVertex_le σ m)
  exact hc _ hsum ia.castSucc hbia hcm

/-- Neighbor construction for Case 1: k = 0, not on top boundary. -/
def stepZero {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N)) :
    KuhnSimplex (n + 1) N :=
  let i0 := σ.π 0
  have hi0_lt : (σ.p i0).val + 1 < N := by
    by_cases hlast : i0 = Fin.last n
    · have h1 : (σ.p (Fin.last n)).val + 1 ≠ N := fun heq => hnot ⟨hlast, heq⟩
      have h2 := (σ.p (Fin.last n)).isLt
      rw [hlast]; omega
    · have hlt_n : i0.val + 1 < n + 1 := by
        have := i0.isLt
        have : i0.val ≠ n := fun h => hlast (Fin.ext h)
        omega
      have hmono := σ.hp_mono i0 ⟨i0.val + 1, hlt_n⟩ (by show i0.val ≤ i0.val + 1; omega)
      have hne : (σ.p i0).val ≠ (σ.p ⟨i0.val + 1, hlt_n⟩).val := by
        intro heq
        have ht := σ.htie i0 hlt_n heq
        have hs : (σ.π.symm i0).val = 0 := by simp [i0]
        omega
      have h2 := (σ.p ⟨i0.val + 1, hlt_n⟩).isLt
      omega
  { p := fun i => if i = i0 then ⟨(σ.p i0).val + 1, hi0_lt⟩ else σ.p i
    π := σ.π * finRotate (n + 1)
    hp_mono := by
      have hstep : ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
          (if i = i0 then (σ.p i0).val + 1 else (σ.p i).val) ≤
          (if (⟨i.val + 1, hi⟩ : Fin (n + 1)) = i0 then (σ.p i0).val + 1 else (σ.p ⟨i.val + 1, hi⟩).val) := by
        intro i hi
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        split_ifs with h1 h2 h2
        · omega
        · have hne : (σ.p i).val ≠ (σ.p ⟨i.val + 1, hi⟩).val := by
            intro heq
            have ht := σ.htie i hi heq
            have hs : (σ.π.symm i).val = 0 := by rw [h1]; simp [i0]
            omega
          rw [← h1]; omega
        · rw [← h2]; omega
        · exact hm
      intro i j hij
      have hind : ∀ t : ℕ, ∀ (a : Fin (n + 1)) (ha : a.val + t < n + 1),
          (if a = i0 then (σ.p i0).val + 1 else (σ.p a).val) ≤
          (if (⟨a.val + t, ha⟩ : Fin (n + 1)) = i0 then (σ.p i0).val + 1 else (σ.p ⟨a.val + t, ha⟩).val) := by
        intro t
        induction t with
        | zero => intro a _; exact le_refl _
        | succ t ih =>
          intro a ha
          exact le_trans (ih a (by omega)) (hstep ⟨a.val + t, by omega⟩ (by simpa [Nat.add_assoc] using ha))
      have hval := hind (j.val - i.val) i (by omega)
      have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j := by
        ext; simp; exact Nat.add_sub_of_le hij
      rw [hj] at hval
      simpa only [apply_ite Fin.val] using hval
    htie := by
      intro i hi heq
      have hsymm_eq : ∀ x : Fin (n + 1),
          ((σ.π * finRotate (n + 1)).symm x).val =
            if x = i0 then n else (σ.π.symm x).val - 1 := by
        intro x
        change ((finRotate (n + 1)).symm (σ.π.symm x)).val = _
        by_cases hx : x = i0
        · subst hx; simp [i0]
        · rw [if_neg hx]
          have hpos : 0 < (σ.π.symm x).val := by
            by_contra h0
            have hz : σ.π.symm x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
            exact hx (by rw [← σ.π.apply_symm_apply x, hz])
          exact cycleLeft_symm_apply_pos _ hpos
      rw [hsymm_eq ⟨i.val + 1, hi⟩, hsymm_eq i]
      simp only [apply_ite Fin.val] at heq
      split_ifs at heq with h1 h2 h2
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · rw [if_neg h2, if_pos h1]
        have hlt := (σ.π.symm ⟨i.val + 1, hi⟩).isLt
        have hpos : 0 < (σ.π.symm ⟨i.val + 1, hi⟩).val := by
          by_contra h0
          have hz : σ.π.symm ⟨i.val + 1, hi⟩ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          exact h2 (by rw [← σ.π.apply_symm_apply ⟨i.val + 1, hi⟩, hz])
        omega
      · exfalso
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        rw [h2] at hm; omega
      · rw [if_neg h2, if_neg h1]
        have ht := σ.htie i hi heq
        have hpos : 0 < (σ.π.symm ⟨i.val + 1, hi⟩).val := by
          by_contra h0
          have hz : σ.π.symm ⟨i.val + 1, hi⟩ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          exact h2 (by rw [← σ.π.apply_symm_apply ⟨i.val + 1, hi⟩, hz])
        omega }

lemma stepLast_pos {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0)) :
    0 < (σ.p (σ.π (Fin.last n))).val := by
  by_cases hzero : σ.π (Fin.last n) = 0
  · have hne : (σ.p 0).val ≠ 0 := fun h => hnot ⟨hzero, h⟩
    rw [hzero]; omega
  · have hpi0 : 0 < (σ.π (Fin.last n)).val := by
      have : (σ.π (Fin.last n)).val ≠ 0 := fun h => hzero (Fin.ext h); omega
    let prev : Fin (n + 1) := ⟨(σ.π (Fin.last n)).val - 1, by omega⟩
    have hm := σ.hp_mono prev (σ.π (Fin.last n)) (by show prev.val ≤ _; simp [prev])
    have hne : (σ.p prev).val ≠ (σ.p (σ.π (Fin.last n))).val := by
      intro heq
      have hprev_lt : prev.val + 1 < n + 1 := by
        have := (σ.π (Fin.last n)).isLt; change (σ.π (Fin.last n)).val - 1 + 1 < n + 1; omega
      have hps : (⟨prev.val + 1, hprev_lt⟩ : Fin (n + 1)) = σ.π (Fin.last n) := by ext; simp [prev]; omega
      have ht := σ.htie prev hprev_lt (by simpa [hps] using heq)
      rw [hps] at ht; simp at ht; have := (σ.π.symm prev).isLt; omega
    omega

/-- Neighbor construction for Case 2: k = n + 1, not on bottom boundary. -/
def stepLast {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0)) :
    KuhnSimplex (n + 1) N :=
  let i1 := σ.π (Fin.last n)
  have hi1_pos : 0 < (σ.p i1).val := stepLast_pos σ hnot
  { p := fun i => if i = i1 then ⟨(σ.p i1).val - 1, by have := (σ.p i1).isLt; omega⟩ else σ.p i
    π := σ.π * (finRotate (n + 1)).symm
    hp_mono := by
      have hstep : ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
          (if i = i1 then (σ.p i1).val - 1 else (σ.p i).val) ≤
          (if (⟨i.val + 1, hi⟩ : Fin (n + 1)) = i1 then (σ.p i1).val - 1 else (σ.p ⟨i.val + 1, hi⟩).val) := by
        intro i hi
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        split_ifs with h1 h2 h2
        · omega
        · rw [← h1]; omega
        · have hne : (σ.p i).val ≠ (σ.p ⟨i.val + 1, hi⟩).val := by
            intro heq
            have ht := σ.htie i hi heq
            rw [h2] at ht
            have hs : (σ.π.symm i1).val = n := by simp [i1]
            have hlt := (σ.π.symm i).isLt
            omega
          rw [← h2]; omega
        · exact hm
      intro i j hij
      have hind : ∀ t : ℕ, ∀ (a : Fin (n + 1)) (ha : a.val + t < n + 1),
          (if a = i1 then (σ.p i1).val - 1 else (σ.p a).val) ≤
          (if (⟨a.val + t, ha⟩ : Fin (n + 1)) = i1 then (σ.p i1).val - 1 else (σ.p ⟨a.val + t, ha⟩).val) := by
        intro t
        induction t with
        | zero => intro a _; exact le_refl _
        | succ t ih =>
          intro a ha
          exact le_trans (ih a (by omega)) (hstep ⟨a.val + t, by omega⟩ (by simpa [Nat.add_assoc] using ha))
      have hval := hind (j.val - i.val) i (by omega)
      have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j := by
        ext; simp; exact Nat.add_sub_of_le hij
      rw [hj] at hval
      simpa only [apply_ite Fin.val] using hval
    htie := by
      intro i hi heq
      have hsymm_eq : ∀ x : Fin (n + 1),
          ((σ.π * (finRotate (n + 1)).symm).symm x).val =
            if x = i1 then 0 else (σ.π.symm x).val + 1 := by
        intro x
        change (finRotate (n + 1) (σ.π.symm x)).val = _
        by_cases hx : x = i1
        · subst hx; simp [i1]
        · rw [if_neg hx]
          have hlt : (σ.π.symm x).val + 1 < n + 1 := by
            have := (σ.π.symm x).isLt
            have hne : σ.π.symm x ≠ Fin.last n := fun hz =>
              hx (by rw [← σ.π.apply_symm_apply x, hz])
            have : (σ.π.symm x).val ≠ n := fun h => hne (Fin.ext h)
            omega
          exact cycleLeft_apply_lt _ hlt
      rw [hsymm_eq ⟨i.val + 1, hi⟩, hsymm_eq i]
      simp only [apply_ite Fin.val] at heq
      split_ifs at heq with h1 h2 h2
      · exfalso; have := congr_arg Fin.val (h1.trans h2.symm); simp at this
      · exfalso
        have hm := σ.hp_mono i ⟨i.val + 1, hi⟩ (by show i.val ≤ i.val + 1; omega)
        have hpi : (σ.p i).val = (σ.p i1).val := congr_arg (fun x => (σ.p x).val) h1
        omega
      · rw [if_pos h2, if_neg h1]; omega
      · rw [if_neg h2, if_neg h1]
        have ht := σ.htie i hi heq
        omega }

/-- Neighbor construction for Case 3: 0 < k < n + 1, not on middle boundary. -/
def stepMid {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2))
    (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (hnot : ¬ ((σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1 ∧
      (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val)) :
    KuhnSimplex (n + 1) N :=
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, by omega⟩
  { p := σ.p
    π := σ.π * Equiv.swap a b
    hp_mono := σ.hp_mono
    htie := by
      intro i hi heq
      have hsymm : ∀ x : Fin (n + 1),
          (σ.π * Equiv.swap a b).symm x = Equiv.swap a b (σ.π.symm x) := by
        intro x; rfl
      rw [hsymm ⟨i.val + 1, hi⟩, hsymm i]
      have ht := σ.htie i hi heq
      set u := σ.π.symm ⟨i.val + 1, hi⟩
      set v := σ.π.symm i
      have huv : u.val < v.val := ht
      by_cases hua : u = a
      · by_cases hvb : v = b
        · exfalso
          apply hnot
          have hia : σ.π a = ⟨i.val + 1, hi⟩ := by rw [← hua]; exact σ.π.apply_symm_apply _
          have hib : σ.π b = i := by rw [← hvb]; exact σ.π.apply_symm_apply _
          exact ⟨by rw [hia, hib], by rw [hia, hib]; exact heq⟩
        · have hva : v ≠ a := fun h => by rw [hua, h] at huv; omega
          rw [hua, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb]
          have hvb_ne : v.val ≠ k.val := fun h => hvb (Fin.ext h)
          rw [hua] at huv
          change k.val < v.val
          change k.val - 1 < v.val at huv
          omega
      · by_cases hub : u = b
        · have hva : v ≠ a := fun h => by rw [hub, h] at huv; simp [a, b] at huv; omega
          have hvb : v ≠ b := fun h => by rw [hub, h] at huv; omega
          rw [hub, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb]
          rw [hub] at huv
          change k.val - 1 < v.val
          change k.val < v.val at huv
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
          by_cases hva : v = a
          · rw [hva, Equiv.swap_apply_left]
            rw [hva] at huv
            change u.val < k.val
            change u.val < k.val - 1 at huv
            omega
          · by_cases hvb : v = b
            · rw [hvb, Equiv.swap_apply_right]
              have hua_ne : u.val ≠ k.val - 1 := fun h => hua (Fin.ext h)
              rw [hvb] at huv
              change u.val < k.val - 1
              change u.val < k.val at huv
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact huv }

lemma stepZero_vertices {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N)) (r : Fin (n + 1)) :
    kuhnVertex (stepZero σ hnot) r.castSucc = kuhnVertex σ r.succ := by
  ext i
  unfold kuhnVertex stepZero
  dsimp only
  by_cases hi : i = σ.π 0
  · subst hi
    have h1 : (((σ.π * finRotate (n + 1)).symm (σ.π 0)).val) = n := by
      change ((finRotate (n + 1)).symm (σ.π.symm (σ.π 0))).val = n
      simp
    have h2 : (σ.π.symm (σ.π 0)).val = 0 := by simp
    have hrlt : r.castSucc.val < n + 1 := r.isLt
    rw [if_pos rfl, h1, h2, if_neg (by omega), if_pos (by simp)]
  · rw [if_neg hi]
    have hpos : 0 < (σ.π.symm i).val := by
      by_contra h0
      exact hi (by rw [← σ.π.apply_symm_apply i]; congr 1; exact Fin.ext (by rw [Fin.val_zero]; omega))
    have h1 : (((σ.π * finRotate (n + 1)).symm i).val) = (σ.π.symm i).val - 1 := by
      change ((finRotate (n + 1)).symm (σ.π.symm i)).val = _
      exact cycleLeft_symm_apply_pos _ hpos
    rw [h1]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

lemma stepLast_vertices {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (hnot : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0)) (r : Fin (n + 1)) :
    kuhnVertex (stepLast σ hnot) r.succ = kuhnVertex σ r.castSucc := by
  ext i
  unfold kuhnVertex stepLast
  dsimp only
  by_cases hi : i = σ.π (Fin.last n)
  · subst hi
    have hpos := stepLast_pos σ hnot
    have h1 : (((σ.π * (finRotate (n + 1)).symm).symm (σ.π (Fin.last n))).val) = 0 := by
      change (finRotate (n + 1) (σ.π.symm (σ.π (Fin.last n)))).val = 0
      simp
    have h2 : (σ.π.symm (σ.π (Fin.last n))).val = n := by simp
    have hrlt : r.castSucc.val < n + 1 := r.isLt
    rw [if_pos rfl, h1, h2, if_pos (by simp), if_neg (by omega)]
    change (σ.p (σ.π (Fin.last n))).val - 1 + 1 = (σ.p (σ.π (Fin.last n))).val + 0
    omega
  · rw [if_neg hi]
    have hlt : (σ.π.symm i).val + 1 < n + 1 := by
      have := (σ.π.symm i).isLt
      have hne : σ.π.symm i ≠ Fin.last n := fun h => hi (by rw [← σ.π.apply_symm_apply i, h])
      have : (σ.π.symm i).val ≠ n := fun h => hne (Fin.ext h)
      omega
    have h1 : (((σ.π * (finRotate (n + 1)).symm).symm i).val) = (σ.π.symm i).val + 1 := by
      change (finRotate (n + 1) (σ.π.symm i)).val = _
      exact cycleLeft_apply_lt _ hlt
    rw [h1]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

lemma stepMid_vertices {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2))
    (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (hnot : ¬ ((σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1 ∧
      (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val))
    {m : Fin (n + 2)} (hmk : m ≠ k) :
    kuhnVertex (stepMid σ k hk0 hkl hnot) m = kuhnVertex σ m := by
  ext i
  unfold kuhnVertex stepMid
  dsimp only
  have hmne : m.val ≠ k.val := fun h => hmk (Fin.ext h)
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, by omega⟩
  change (σ.p i).val + (if (Equiv.swap a b (σ.π.symm i)).val < m.val then 1 else 0) =
    (σ.p i).val + (if (σ.π.symm i).val < m.val then 1 else 0)
  by_cases ha : σ.π.symm i = a
  · rw [ha, Equiv.swap_apply_left]
    change (σ.p i).val + (if k.val < m.val then 1 else 0) =
      (σ.p i).val + (if k.val - 1 < m.val then 1 else 0)
    split_ifs <;> omega
  · by_cases hb : σ.π.symm i = b
    · rw [hb, Equiv.swap_apply_right]
      change (σ.p i).val + (if k.val - 1 < m.val then 1 else 0) =
        (σ.p i).val + (if k.val < m.val then 1 else 0)
      split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

lemma stepLast_stepZero {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (h1 : ¬ (σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N))
    (h2 : ¬ ((stepZero σ h1).π (Fin.last n) = 0 ∧ ((stepZero σ h1).p 0).val = 0)) :
    stepLast (stepZero σ h1) h2 = σ := by
  have hpi : (stepZero σ h1).π (Fin.last n) = σ.π 0 := by
    change σ.π (finRotate (n + 1) (Fin.last n)) = σ.π 0
    rw [finRotate_last]
  apply KuhnSimplex.ext
  · ext i
    unfold stepLast
    dsimp only
    by_cases hi : i = σ.π 0
    · rw [if_pos (hi.trans hpi.symm)]
      have hp0 : ((stepZero σ h1).p (σ.π 0)).val = (σ.p (σ.π 0)).val + 1 := by
        unfold stepZero; dsimp only; rw [if_pos rfl]
      change ((stepZero σ h1).p ((stepZero σ h1).π (Fin.last n))).val - 1 = (σ.p i).val
      rw [hpi, hp0, hi, Nat.add_sub_cancel]
    · rw [if_neg (fun h => hi (h.trans hpi))]
      simp only [stepZero, if_neg hi]
  · change (σ.π * finRotate (n + 1)) * (finRotate (n + 1))⁻¹ = σ.π
    simp [mul_assoc]

lemma stepZero_stepLast {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (h1 : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0))
    (h2 : ¬ ((stepLast σ h1).π 0 = Fin.last n ∧ ((stepLast σ h1).p (Fin.last n)).val + 1 = N)) :
    stepZero (stepLast σ h1) h2 = σ := by
  have hpi : (stepLast σ h1).π 0 = σ.π (Fin.last n) := by
    change σ.π ((finRotate (n + 1)).symm 0) = σ.π (Fin.last n)
    rw [cycleLeft_symm_apply_zero]
  have hpos : 0 < (σ.p (σ.π (Fin.last n))).val := stepLast_pos σ h1
  apply KuhnSimplex.ext
  · ext i
    unfold stepZero
    dsimp only
    by_cases hi : i = σ.π (Fin.last n)
    · rw [if_pos (hi.trans hpi.symm)]
      have hpL : ((stepLast σ h1).p (σ.π (Fin.last n))).val = (σ.p (σ.π (Fin.last n))).val - 1 := by
        unfold stepLast; dsimp only; rw [if_pos rfl]
      change ((stepLast σ h1).p ((stepLast σ h1).π 0)).val + 1 = (σ.p i).val
      rw [hpi, hpL, hi]
      omega
    · rw [if_neg (fun h => hi (h.trans hpi))]
      simp only [stepLast, if_neg hi]
  · change (σ.π * (finRotate (n + 1))⁻¹) * finRotate (n + 1) = σ.π
    simp [mul_assoc]

lemma stepMid_stepMid {n N : ℕ} (σ : KuhnSimplex (n + 1) N) (k : Fin (n + 2))
    (hk0 : 0 < k.val) (hkl : k.val < n + 1)
    (h1 : ¬ ((σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1 ∧
      (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val))
    (h2 : ¬ (((stepMid σ k hk0 hkl h1).π ⟨k.val - 1, by omega⟩).val =
        ((stepMid σ k hk0 hkl h1).π ⟨k.val, by omega⟩).val + 1 ∧
      ((stepMid σ k hk0 hkl h1).p ((stepMid σ k hk0 hkl h1).π ⟨k.val, by omega⟩)).val =
        ((stepMid σ k hk0 hkl h1).p ((stepMid σ k hk0 hkl h1).π ⟨k.val - 1, by omega⟩)).val)) :
    stepMid (stepMid σ k hk0 hkl h1) k hk0 hkl h2 = σ := by
  apply KuhnSimplex.ext
  · rfl
  · change (σ.π * Equiv.swap _ _) * Equiv.swap _ _ = σ.π
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Restricted Sperner coloring on the top face {x_{n+1} = 0} ≅ Δ^n. -/
def restrictColor (n N : ℕ) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : IsSperner (n + 1) N c) (v : Fin (n + 1) → ℕ) : Fin (n + 1) :=
  let v' : Fin (n + 2) → ℕ := Fin.snoc (α := fun _ => ℕ) v 0
  if h : ∑ i, v i = N then
    ⟨(c v').val, by
      have hsum : ∑ i, v' i = N := by
        rw [Fin.sum_univ_castSucc]
        simp [v', h]
      have hne : c v' ≠ Fin.last (n + 1) := hc v' hsum (Fin.last (n + 1)) (by simp [v'])
      have hlt := (c v').isLt
      have hval : (c v').val ≠ n + 1 := fun heq => hne (Fin.ext heq)
      omega⟩
  else 0

lemma isSperner_restrictColor (n N : ℕ) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : IsSperner (n + 1) N c) : IsSperner n N (restrictColor n N c hc) := by
  intro v hv i hvi heq
  let v' : Fin (n + 2) → ℕ := Fin.snoc (α := fun _ => ℕ) v 0
  have hsum : ∑ j, v' j = N := by rw [Fin.sum_univ_castSucc]; simp [v', hv]
  have h0 : v' i.castSucc = 0 := by simp [v', hvi]
  have hval : (c v').val = i.val := by
    have := congr_arg Fin.val heq
    simpa [restrictColor, v', hv] using this
  exact hc v' hsum i.castSucc h0 (Fin.ext hval)

/-- Bijection between top-boundary simplices of Δ^{n+1}_N and KuhnSimplex n N. -/
def liftTopSimplex {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) : KuhnSimplex (n + 1) N where
  p := Fin.snoc (α := fun _ => Fin N) τ.p ⟨N - 1, by omega⟩
  π :=
    { toFun := fun i =>
        if h : i.val = 0 then Fin.last n else (τ.π ⟨i.val - 1, by omega⟩).castSucc
      invFun := fun i =>
        if h : i.val = n then 0 else (τ.π.symm ⟨i.val, by omega⟩).succ
      left_inv := fun i => by
        ext; dsimp only
        split_ifs with h1 h2 h2
        · simp [h1]
        · exfalso; simp [Fin.val_last] at h2
        · exfalso
          have hlt := (τ.π ⟨i.val - 1, by omega⟩).isLt
          have hcast : ((τ.π ⟨i.val - 1, by omega⟩).castSucc).val = (τ.π ⟨i.val - 1, by omega⟩).val := rfl
          omega
        · simp; omega
      right_inv := fun i => by
        ext; dsimp only
        split_ifs with h1 h2 h2
        · simp [Fin.val_last, h1]
        · exfalso; simp at h2
        · simp at h2
        · simp }
  hp_mono := by
    intro i j hij
    by_cases hj : j = Fin.last n
    · subst hj
      by_cases hi : i = Fin.last n
      · subst hi; exact le_refl _
      · have hilt : i.val < n := by have := i.isLt; have : i.val ≠ n := fun h => hi (Fin.ext h); omega
        have hi_eq : i = (⟨i.val, hilt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_last]
        have hlt := (τ.p ⟨i.val, hilt⟩).isLt
        change (τ.p ⟨i.val, hilt⟩).val ≤ N - 1
        omega
    · have hjlt : j.val < n := by have := j.isLt; have : j.val ≠ n := fun h => hj (Fin.ext h); omega
      have hilt : i.val < n := lt_of_le_of_lt hij hjlt
      have hi_eq : i = (⟨i.val, hilt⟩ : Fin n).castSucc := Fin.ext rfl
      have hj_eq : j = (⟨j.val, hjlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact τ.hp_mono ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hij
  htie := by
    intro i hi heq
    by_cases hi1 : i.val + 1 = n
    · have h1 : (⟨i.val + 1, hi⟩ : Fin (n + 1)).val = n := hi1
      have h2 : i.val ≠ n := by omega
      change (if h : (⟨i.val + 1, hi⟩ : Fin (n + 1)).val = n then (0 : Fin (n + 1)) else _).val <
        (if h : i.val = n then (0 : Fin (n + 1)) else (τ.π.symm ⟨i.val, by omega⟩).succ).val
      rw [dif_pos h1, dif_neg h2]
      simp
    · have hi1_lt : i.val + 1 < n := by omega
      have hi_lt : i.val < n := by omega
      have hsnoc : ∀ (j : Fin (n + 1)) (hj : j.val < n),
          Fin.snoc (α := fun _ => Fin N) τ.p ⟨N - 1, by omega⟩ j = τ.p ⟨j.val, hj⟩ := by
        intro j hj
        have h : Fin.snoc (α := fun _ => Fin N) τ.p ⟨N - 1, by omega⟩ (⟨j.val, hj⟩ : Fin n).castSucc =
            τ.p ⟨j.val, hj⟩ := Fin.snoc_castSucc _ _ _
        have hj_eq : (⟨j.val, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
        rwa [hj_eq] at h
      rw [hsnoc i hi_lt, hsnoc ⟨i.val + 1, hi⟩ hi1_lt] at heq
      have ht := τ.htie ⟨i.val, hi_lt⟩ hi1_lt heq
      change (if h : (⟨i.val + 1, hi⟩ : Fin (n + 1)).val = n then (0 : Fin (n + 1))
          else (τ.π.symm ⟨i.val + 1, by omega⟩).succ).val <
        (if h : i.val = n then (0 : Fin (n + 1))
          else (τ.π.symm ⟨i.val, by omega⟩).succ).val
      rw [dif_neg hi1, dif_neg (by omega)]
      simpa using ht

lemma liftTopSimplex_isTop {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) :
    IsTopBoundary (liftTopSimplex hN τ) 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · ext; simp [liftTopSimplex]
  · simp [liftTopSimplex]; omega

lemma liftTopSimplex_bary {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) (r : Fin (n + 1)) :
    baryNat (n + 1) N (kuhnVertex (liftTopSimplex hN τ) r.succ) =
      Fin.snoc (α := fun _ => ℕ) (baryNat n N (kuhnVertex τ r)) 0 := by
  have hv_cast : ∀ j : Fin n, kuhnVertex (liftTopSimplex hN τ) r.succ j.castSucc = kuhnVertex τ r j := by
    intro j
    unfold kuhnVertex liftTopSimplex
    dsimp only
    rw [Fin.snoc_castSucc]
    have hne : j.castSucc.val ≠ n := ne_of_lt j.isLt
    change (τ.p j).val +
        (if (if h : j.castSucc.val = n then (0 : Fin (n + 1))
          else (τ.π.symm ⟨j.castSucc.val, by omega⟩).succ).val < r.succ.val then 1 else 0) =
      (τ.p j).val + (if (τ.π.symm j).val < r.val then 1 else 0)
    rw [dif_neg hne]
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
    rfl
  have hv_last : kuhnVertex (liftTopSimplex hN τ) r.succ (Fin.last n) = N := by
    unfold kuhnVertex liftTopSimplex
    dsimp only
    rw [Fin.snoc_last]
    have heq : (Fin.last n).val = n := rfl
    change N - 1 + (if (if h : (Fin.last n).val = n then (0 : Fin (n + 1)) else _).val < r.succ.val then 1 else 0) = N
    rw [dif_pos heq]
    simp; omega
  ext i
  by_cases hil : i = Fin.last (n + 1)
  · subst hil
    simp only [Fin.snoc_last, baryNat, extCum, Fin.val_last]
    have hne1 : n + 1 + 1 ≠ 0 := by omega
    have hne2 : n + 1 ≠ 0 := by omega
    have hle1 : ¬ (n + 1 + 1 ≤ n + 1) := by omega
    have hle2 : n + 1 ≤ n + 1 := le_refl _
    rw [dif_neg hne1, dif_neg hle1, dif_neg hne2, dif_pos hle2]
    have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [hlast, hv_last, Nat.sub_self]
  · have hilt : i.val < n + 1 := by have := i.isLt; have : i.val ≠ n + 1 := fun h => hil (Fin.ext h); omega
    let i' : Fin (n + 1) := ⟨i.val, hilt⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    rw [hi_eq, Fin.snoc_castSucc]
    have hext : ∀ k : ℕ, k ≤ n + 1 →
        extCum (n + 1) N (kuhnVertex (liftTopSimplex hN τ) r.succ) k =
          extCum n N (kuhnVertex τ r) k := by
      intro k hk
      unfold extCum
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [dif_neg hk0, dif_neg hk0, dif_pos hk]
        by_cases hkn : k ≤ n
        · rw [dif_pos hkn]
          have hcast : (⟨k - 1, by omega⟩ : Fin (n + 1)) = (⟨k - 1, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, hv_cast]
        · rw [dif_neg hkn]
          have hlast : (⟨k - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
          rw [hlast, hv_last]
    unfold baryNat
    simp only [Fin.val_castSucc]
    rw [hext (i'.val + 1) (by omega), hext i'.val (by omega)]

lemma liftTopSimplex_vColor {n N : ℕ} (hN : 0 < N) (c : (Fin (n + 2) → ℕ) → Fin (n + 2))
    (hc : IsSperner (n + 1) N c) (τ : KuhnSimplex n N) (r : Fin (n + 1)) :
    vColor (n + 1) N c (liftTopSimplex hN τ) r.succ =
      (vColor n N (restrictColor n N c hc) τ r).castSucc := by
  unfold vColor
  rw [liftTopSimplex_bary hN τ r]
  have hsum := sum_baryNat (kuhnVertex_mono τ r) (kuhnVertex_le τ r)
  ext
  simp [restrictColor, hsum]

def dropTopSimplex {n N : ℕ} (σ : KuhnSimplex (n + 1) N)
    (htop : IsTopBoundary σ 0) : KuhnSimplex n N where
  p := fun j => σ.p j.castSucc
  π :=
    { toFun := fun r => ⟨(σ.π r.succ).val, by
        have hne : σ.π r.succ ≠ Fin.last n := by
          rw [← htop.2.1]; intro heq
          have := σ.π.injective heq
          exact Fin.succ_ne_zero r this
        have hlt := (σ.π r.succ).isLt
        have : (σ.π r.succ).val ≠ n := fun h => hne (Fin.ext h)
        omega⟩
      invFun := fun j => ⟨(σ.π.symm j.castSucc).val - 1, by
        have hne : σ.π.symm j.castSucc ≠ 0 := by
          intro h
          have heq : j.castSucc = σ.π 0 := by rw [← h, σ.π.apply_symm_apply]
          rw [htop.2.1] at heq
          have := congr_arg Fin.val heq; simp at this; omega
        have hlt := (σ.π.symm j.castSucc).isLt
        have : (σ.π.symm j.castSucc).val ≠ 0 := fun h => hne (Fin.ext h)
        omega⟩
      left_inv := fun r => by
        ext; dsimp only
        have hcast : (⟨(σ.π r.succ).val, by
            have hne : σ.π r.succ ≠ Fin.last n := by
              rw [← htop.2.1]; intro heq; exact Fin.succ_ne_zero r (σ.π.injective heq)
            have hlt := (σ.π r.succ).isLt; have : (σ.π r.succ).val ≠ n := fun h => hne (Fin.ext h); omega⟩ : Fin n).castSucc =
            σ.π r.succ := Fin.ext rfl
        rw [hcast, Equiv.symm_apply_apply]; simp
      right_inv := fun j => by
        ext; dsimp only
        have hpos : 0 < (σ.π.symm j.castSucc).val := by
          by_contra h0
          have hz : σ.π.symm j.castSucc = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          have heq : j.castSucc = σ.π 0 := by rw [← hz, σ.π.apply_symm_apply]
          rw [htop.2.1] at heq; have := congr_arg Fin.val heq; simp at this; omega
        have hsucc : (⟨(σ.π.symm j.castSucc).val - 1, by have := (σ.π.symm j.castSucc).isLt; omega⟩ : Fin n).succ =
            σ.π.symm j.castSucc := by ext; simp; omega
        rw [hsucc, Equiv.apply_symm_apply]; rfl }
  hp_mono := fun i j hij => σ.hp_mono i.castSucc j.castSucc hij
  htie := by
    intro i hi heq
    have hhi : i.castSucc.val + 1 < n + 1 := by change i.val + 1 < n + 1; omega
    have hsucc_eq : (⟨i.castSucc.val + 1, hhi⟩ : Fin (n + 1)) = (⟨i.val + 1, hi⟩ : Fin n).castSucc := Fin.ext rfl
    have ht := σ.htie i.castSucc hhi (by rw [hsucc_eq]; exact heq)
    rw [hsucc_eq] at ht
    have hpos : 0 < (σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc).val := by
      by_contra h0
      have hz : σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have heq' : (⟨i.val + 1, hi⟩ : Fin n).castSucc = σ.π 0 := by rw [← hz, σ.π.apply_symm_apply]
      rw [htop.2.1] at heq'; have := congr_arg Fin.val heq'; simp at this; omega
    change (σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc).val - 1 <
      (σ.π.symm i.castSucc).val - 1
    have ht' : (σ.π.symm (⟨i.val + 1, hi⟩ : Fin n).castSucc).val < (σ.π.symm i.castSucc).val := ht
    omega

lemma dropTopSimplex_lift {n N : ℕ} (hN : 0 < N) (τ : KuhnSimplex n N) :
    dropTopSimplex (liftTopSimplex hN τ) (liftTopSimplex_isTop hN τ) = τ := by
  apply KuhnSimplex.ext
  · ext j; simp [dropTopSimplex, liftTopSimplex]
  · ext r; simp [dropTopSimplex, liftTopSimplex]

lemma liftTopSimplex_drop {n N : ℕ} (hN : 0 < N) (σ : KuhnSimplex (n + 1) N)
    (htop : IsTopBoundary σ 0) :
    liftTopSimplex hN (dropTopSimplex σ htop) = σ := by
  apply KuhnSimplex.ext
  · ext i
    by_cases hil : i = Fin.last n
    · subst hil; simp [liftTopSimplex]; have := htop.2.2; omega
    · have hilt : i.val < n := by have := i.isLt; have : i.val ≠ n := fun h => hil (Fin.ext h); omega
      have hi_eq : i = (⟨i.val, hilt⟩ : Fin n).castSucc := Fin.ext rfl
      conv_lhs => rw [hi_eq]
      change (Fin.snoc (α := fun _ => Fin N) (fun j : Fin n => σ.p j.castSucc) ⟨N - 1, by omega⟩
        (⟨i.val, hilt⟩ : Fin n).castSucc).val = (σ.p i).val
      rw [Fin.snoc_castSucc, ← hi_eq]
  · ext r
    by_cases hr0 : r = 0
    · subst hr0; simp [liftTopSimplex, htop.2.1]
    · have hrpos : 0 < r.val := by have : r.val ≠ 0 := fun h => hr0 (Fin.ext h); omega
      simp only [liftTopSimplex, dropTopSimplex, Equiv.coe_fn_mk,
        Nat.ne_of_gt hrpos, ↓reduceDIte, Fin.val_castSucc]
      have hsucc : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin n).succ = r := by ext; simp; omega
      rw [hsucc]

/-- Sperner's lemma for Kuhn triangulation in arbitrary dimension d. -/
lemma sperner_kuhn_odd (d N : ℕ) (hN : 0 < N) (c : (Fin (d + 1) → ℕ) → Fin (d + 1))
    (hc : IsSperner d N c) :
    ((Finset.univ.filter (IsPanchromatic d N c)).card : ZMod 2) = 1 := by
  induction d with
  | zero =>
    rw [Finset.card_eq_one.mpr ⟨⟨Fin.elim0, 1, fun i => i.elim0, fun i => i.elim0⟩,
      Finset.ext fun σ => ?_⟩, Nat.cast_one]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => KuhnSimplex.ext (funext (·.elim0)) (Equiv.ext (·.elim0)),
      fun _ _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  | succ n ih =>
    let Good := Finset.univ.filter
      (fun x : KuhnSimplex (n + 1) N × Fin (n + 2) => IsGoodFacet n N c x.1 x.2)
    have hparity1 : (Good.card : ZMod 2) = (Finset.univ.filter (IsPanchromatic (n + 1) N c)).card := by
      simp only [Good, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Nat.cast_sum, ← Finset.card_filter]
      convert goodFacets_parity (vColor (n + 1) N c σ) using 1
      · unfold IsGoodFacet; congr
      · unfold IsPanchromatic; split_ifs <;> simp
    let inv : KuhnSimplex (n + 1) N × Fin (n + 2) → KuhnSimplex (n + 1) N × Fin (n + 2) := fun x =>
      if hk0 : x.2 = 0 then
        if hnot : ¬ (x.1.π 0 = Fin.last n ∧ (x.1.p (Fin.last n)).val + 1 = N) then
          (stepZero x.1 hnot, Fin.last (n + 1))
        else x
      else if hkl : x.2 = Fin.last (n + 1) then
        if hnot : ¬ (x.1.π (Fin.last n) = 0 ∧ (x.1.p 0).val = 0) then
          (stepLast x.1 hnot, 0)
        else x
      else
        have hpos : 0 < x.2.val := Nat.pos_of_ne_zero fun h => hk0 (Fin.ext h)
        have hlt : x.2.val < n + 1 := Fin.val_lt_last hkl
        if hnot : ¬ ((x.1.π ⟨x.2.val - 1, by omega⟩).val = (x.1.π ⟨x.2.val, by omega⟩).val + 1 ∧
            (x.1.p (x.1.π ⟨x.2.val, by omega⟩)).val = (x.1.p (x.1.π ⟨x.2.val - 1, by omega⟩)).val) then
          (stepMid x.1 x.2 hpos hlt hnot, x.2)
        else x
    have key : ∀ x ∈ Good.filter (fun x => ¬ IsTopBoundary x.1 x.2),
        inv x ∈ Good.filter (fun x => ¬ IsTopBoundary x.1 x.2) ∧ inv (inv x) = x ∧ inv x ≠ x := by
      rintro ⟨σ, k⟩ hx
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨hxG, hxNT⟩ := hx
      by_cases hk0 : k = 0
      · subst hk0
        have hnot : ¬ (σ.π 0 = Fin.last n ∧ (σ.p (Fin.last n)).val + 1 = N) := fun h => hxNT ⟨rfl, h⟩
        have hG : IsGoodFacet n N c (stepZero σ hnot) (Fin.last (n + 1)) := fun j => by
          obtain ⟨m, hmk, hcm⟩ := hxG j
          obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hmk
          exact ⟨r.castSucc, Fin.castSucc_ne_last r, by simp only [vColor, stepZero_vertices]; exact hcm⟩
        have hnot2 : ¬ ((stepZero σ hnot).π (Fin.last n) = 0 ∧ ((stepZero σ hnot).p 0).val = 0) :=
          fun h => goodFacet_not_botBoundary hc hG rfl h.1 h.2
        have h1 : inv (σ, 0) = (stepZero σ hnot, Fin.last (n + 1)) := by
          dsimp only [inv]; rw [dif_pos rfl, dif_pos hnot]
        rw [h1]
        refine ⟨⟨hG, fun h => absurd h.1 (by simp)⟩, ?_, fun h => absurd (congr_arg Prod.snd h) (by simp)⟩
        dsimp only [inv]
        rw [dif_neg (show Fin.last (n + 1) ≠ 0 by simp), dif_pos rfl, dif_pos hnot2]
        exact Prod.ext (stepLast_stepZero σ hnot hnot2) rfl
      by_cases hkl : k = Fin.last (n + 1)
      · subst hkl
        have hnot : ¬ (σ.π (Fin.last n) = 0 ∧ (σ.p 0).val = 0) := fun h =>
          goodFacet_not_botBoundary hc hxG rfl h.1 h.2
        have hT : ¬ IsTopBoundary (stepLast σ hnot) 0 := by
          rintro ⟨_, hpi, hpN⟩
          have hpi' : (stepLast σ hnot).π 0 = σ.π (Fin.last n) := by
            change σ.π ((finRotate (n + 1)).symm 0) = _; rw [cycleLeft_symm_apply_zero]
          rw [hpi'] at hpi
          have hp_val : ((stepLast σ hnot).p (Fin.last n)).val = (σ.p (Fin.last n)).val - 1 := by
            unfold stepLast
            dsimp only
            rw [if_pos hpi.symm]
            simp only [hpi]
          have hpos : 0 < (σ.p (Fin.last n)).val := by
            rw [← hpi]; exact stepLast_pos σ hnot
          have hlt := (σ.p (Fin.last n)).isLt
          omega
        have hnot2 : ¬ ((stepLast σ hnot).π 0 = Fin.last n ∧
            ((stepLast σ hnot).p (Fin.last n)).val + 1 = N) := fun h => hT ⟨rfl, h⟩
        have h1 : inv (σ, Fin.last (n + 1)) = (stepLast σ hnot, 0) := by
          dsimp only [inv]; rw [dif_neg hk0, dif_pos rfl, dif_pos hnot]
        rw [h1]
        refine ⟨⟨fun j => ?_, hT⟩, ?_, fun h => hk0 (congr_arg Prod.snd h).symm⟩
        · obtain ⟨m, hmk, hcm⟩ := hxG j
          obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hmk
          exact ⟨r.succ, Fin.succ_ne_zero r, by simp only [vColor, stepLast_vertices]; exact hcm⟩
        · dsimp only [inv]
          rw [dif_pos rfl, dif_pos hnot2]
          exact Prod.ext (stepZero_stepLast σ hnot hnot2) rfl
      have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk0 (Fin.ext h)
      have hlt : k.val < n + 1 := Fin.val_lt_last hkl
      have hnot : ¬ ((σ.π ⟨k.val - 1, by omega⟩).val = (σ.π ⟨k.val, by omega⟩).val + 1 ∧
          (σ.p (σ.π ⟨k.val, by omega⟩)).val = (σ.p (σ.π ⟨k.val - 1, by omega⟩)).val) :=
        fun h => goodFacet_not_midBoundary hc hxG hpos hlt h.1 h.2
      have hG : IsGoodFacet n N c (stepMid σ k hpos hlt hnot) k := fun j => by
        obtain ⟨m, hmk, hcm⟩ := hxG j
        exact ⟨m, hmk, by simp only [vColor, stepMid_vertices σ k hpos hlt hnot hmk]; exact hcm⟩
      have h1 : inv (σ, k) = (stepMid σ k hpos hlt hnot, k) := by
        dsimp only [inv]; rw [dif_neg hk0, dif_neg hkl, dif_pos hnot]
      rw [h1]
      refine ⟨⟨hG, fun h => hk0 h.1⟩, ?_, fun heq => ?_⟩
      · dsimp only [inv]
        have hnot2 := fun h : _ ∧ _ => goodFacet_not_midBoundary hc hG hpos hlt h.1 h.2
        rw [dif_neg hk0, dif_neg hkl, dif_pos hnot2]
        exact Prod.ext (stepMid_stepMid σ k hpos hlt hnot hnot2) rfl
      · have happ := congr_arg (fun x => x.1.π ⟨k.val - 1, by omega⟩) heq
        change σ.π (Equiv.swap _ _ _) = _ at happ
        rw [Equiv.swap_apply_left] at happ
        have := congr_arg Fin.val (σ.π.injective happ)
        simp at this; omega
    have heven : ((Good.filter (fun x => ¬ IsTopBoundary x.1 x.2)).card : ZMod 2) = 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_involution (fun x _ => inv x) (fun _ _ => by decide)
        (fun x hx _ => (key x hx).2.2) (fun x hx => (key x hx).1) (fun x hx => (key x hx).2.1)
    let c' := restrictColor n N c hc
    have hcard_top : (Good.filter (fun x => IsTopBoundary x.1 x.2)).card =
        (Finset.univ.filter (IsPanchromatic n N c')).card := by
      symm
      refine Finset.card_bij (fun τ _ => (liftTopSimplex hN τ, (0 : Fin (n + 2)))) ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j => ?_, liftTopSimplex_isTop hN τ⟩
        obtain ⟨r, hr⟩ := hτ j
        refine ⟨r.succ, Fin.succ_ne_zero r, ?_⟩
        rw [liftTopSimplex_vColor hN c hc τ r, hr]
      · intro τ₁ _ τ₂ _ heq
        rw [← dropTopSimplex_lift hN τ₁, ← dropTopSimplex_lift hN τ₂]
        congr 1
        exact congr_arg Prod.fst heq
      · rintro ⟨σ, k⟩ hx
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨hgood, rfl, htop⟩ := hx
        have htop0 : IsTopBoundary σ 0 := ⟨rfl, htop⟩
        refine ⟨dropTopSimplex σ htop0, ?_, Prod.ext (liftTopSimplex_drop hN σ _) rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        obtain ⟨m, hmk, hcm⟩ := hgood j
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hmk
        refine ⟨r, Fin.castSucc_injective _ ?_⟩
        rw [← liftTopSimplex_vColor hN c hc, liftTopSimplex_drop, hcm]
    rw [← hparity1, ← Finset.card_filter_add_card_filter_not (s := Good)
      (p := fun x => IsTopBoundary x.1 x.2), Nat.cast_add, heven, hcard_top, add_zero]
    exact ih c' (isSperner_restrictColor n N c hc)

/-- Existence of a panchromatic Kuhn 3-simplex for any Sperner coloring at mesh N > 0. -/
lemma exists_panchromatic_kuhn3 (N : ℕ) (hN : 0 < N) (c : (Fin 4 → ℕ) → Fin 4)
    (hc : IsSperner 3 N c) : ∃ σ : KuhnSimplex 3 N, IsPanchromatic 3 N c σ := by
  have h := sperner_kuhn_odd 3 N hN c hc
  obtain ⟨σ, hσ⟩ : (Finset.univ.filter (IsPanchromatic 3 N c)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-- Cyclic shift on Δ^3 has no fixed point on ∂Δ^3. -/
def shift4 (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => y.1 (i + 1), by
    constructor
    · intro i; exact y.2.1 (i + 1)
    · have hsum := y.2.2
      rw [Fin.sum_univ_four] at hsum ⊢
      change y.1 1 + y.1 2 + y.1 3 + y.1 0 = 1
      linarith⟩

lemma continuous_shift4 : Continuous shift4 := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  exact (continuous_apply (i + 1)).comp continuous_subtype_val

lemma shift4_mem_boundary {y : stdSimplex ℝ (Fin 4)} (hy : ∃ i : Fin 4, y.1 i = 0) :
    ∃ i : Fin 4, (shift4 y).1 i = 0 := by
  rcases hy with ⟨i, hi⟩
  exact ⟨i - 1, by change y.1 (i - 1 + 1) = 0; simp [hi]⟩

lemma shift4_ne_self_of_boundary {y : stdSimplex ℝ (Fin 4)} (hy : ∃ i : Fin 4, y.1 i = 0) :
    shift4 y ≠ y := by
  intro heq
  have h0 : y.1 1 = y.1 0 := congr_fun (congr_arg Subtype.val heq) 0
  have h1 : y.1 2 = y.1 1 := congr_fun (congr_arg Subtype.val heq) 1
  have h2 : y.1 3 = y.1 2 := congr_fun (congr_arg Subtype.val heq) 2
  have hsum := y.2.2
  rw [Fin.sum_univ_four] at hsum
  rcases hy with ⟨i, hi⟩
  fin_cases i
  · have : y.1 0 = 0 := hi; linarith
  · have : y.1 1 = 0 := hi; linarith
  · have : y.1 2 = 0 := hi; linarith
  · have : y.1 3 = 0 := hi; linarith

/-- No continuous retraction exists from Δ^3 to ∂Δ^3. -/
lemma no_simplex3_retraction
    (r : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4))
    (hr_cont : Continuous r)
    (hr_bd : ∀ x, ∃ i : Fin 4, (r x).1 i = 0)
    (hr_fix : ∀ x, (∃ i : Fin 4, x.1 i = 0) → r x = x) : False := by
  let g : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun x => shift4 (r x)
  have hg_cont : Continuous g := continuous_shift4.comp hr_cont
  have hg_nofix : ∀ x : stdSimplex ℝ (Fin 4), g x ≠ x := by
    intro x hgx
    have hxbd : ∃ i : Fin 4, x.1 i = 0 := by
      rw [← hgx]; exact shift4_mem_boundary (hr_bd x)
    have hrx : r x = x := hr_fix x hxbd
    have hsx : shift4 x = x := by
      calc shift4 x = shift4 (r x) := by rw [hrx]
        _ = x := hgx
    exact shift4_ne_self_of_boundary hxbd hsx
  have hex_lt : ∀ x : stdSimplex ℝ (Fin 4), ∃ i : Fin 4, (g x).1 i < x.1 i := by
    intro x
    by_contra hno
    push Not at hno
    have heq : ∀ i : Fin 4, (g x).1 i = x.1 i := by
      have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; have h3 := hno 3
      have hs1 := (g x).2.2; have hs2 := x.2.2
      rw [Fin.sum_univ_four] at hs1 hs2
      intro i
      fin_cases i
      · change (g x).1 0 = x.1 0; linarith
      · change (g x).1 1 = x.1 1; linarith
      · change (g x).1 2 = x.1 2; linarith
      · change (g x).1 3 = x.1 3; linarith
    exact hg_nofix x (Subtype.ext (funext heq))
  let toPt : (N : ℕ) → 0 < N → (v : Fin 4 → ℕ) → (∑ i, v i = N) → stdSimplex ℝ (Fin 4) :=
    fun N hN v hv =>
      ⟨fun i => (v i : ℝ) / (N : ℝ), by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        constructor
        · intro i; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
        · rw [← Finset.sum_div, ← Nat.cast_sum, hv, div_self (ne_of_gt hNpos)]⟩
  have hpan : ∀ m : ℕ, ∃ σ : KuhnSimplex 3 (m + 1),
      ∀ i : Fin 4, ∃ k : Fin 4,
        let pt := toPt (m + 1) (Nat.succ_pos m) (baryNat 3 (m + 1) (kuhnVertex σ k))
          (sum_baryNat (kuhnVertex_mono σ k) (kuhnVertex_le σ k))
        (g pt).1 i < pt.1 i := by
    intro m
    let N := m + 1
    let c : (Fin 4 → ℕ) → Fin 4 := fun v =>
      if h : ∑ i, v i = N then Classical.choose (hex_lt (toPt N (Nat.succ_pos m) v h)) else 0
    have hc : IsSperner 3 N c := by
      intro v hv i hvi heq
      have hlt : (g (toPt N (Nat.succ_pos m) v hv)).1 (c v) <
          (toPt N (Nat.succ_pos m) v hv).1 (c v) := by
        simpa only [c, dif_pos hv] using Classical.choose_spec (hex_lt (toPt N (Nat.succ_pos m) v hv))
      rw [heq] at hlt
      have h0 : (toPt N (Nat.succ_pos m) v hv).1 i = 0 := by
        simp [toPt, hvi]
      linarith [(g (toPt N (Nat.succ_pos m) v hv)).2.1 i]
    obtain ⟨σ, hσ⟩ := exists_panchromatic_kuhn3 N (Nat.succ_pos m) c hc
    refine ⟨σ, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hσ i
    refine ⟨k, ?_⟩
    have hsum := sum_baryNat (kuhnVertex_mono σ k) (kuhnVertex_le σ k)
    have hlt := Classical.choose_spec (hex_lt (toPt N (Nat.succ_pos m) (baryNat 3 N (kuhnVertex σ k)) hsum))
    have hck : Classical.choose (hex_lt (toPt N (Nat.succ_pos m) (baryNat 3 N (kuhnVertex σ k)) hsum)) = i := by
      simpa only [vColor, c, dif_pos hsum] using hk
    rw [hck] at hlt
    exact hlt
  choose σseq hσseq using hpan
  let ptOf (m : ℕ) (k : Fin 4) : stdSimplex ℝ (Fin 4) :=
    toPt (m + 1) (Nat.succ_pos m) (baryNat 3 (m + 1) (kuhnVertex (σseq m) k))
      (sum_baryNat (kuhnVertex_mono (σseq m) k) (kuhnVertex_le (σseq m) k))
  have hcomp : IsCompact (stdSimplex ℝ (Fin 4)) := isCompact_stdSimplex ℝ (Fin 4)
  have hmem : ∀ m : ℕ, (ptOf m 0).1 ∈ stdSimplex ℝ (Fin 4) := fun m => (ptOf m 0).2
  obtain ⟨xStarVal, hxStar_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  let xStar : stdSimplex ℝ (Fin 4) := ⟨xStarVal, hxStar_mem⟩
  have hle_all : ∀ i : Fin 4, (g xStar).1 i ≤ xStar.1 i := by
    intro i
    choose kseq hkseq using fun m => hσseq m i
    let yseq : ℕ → stdSimplex ℝ (Fin 4) := fun n => ptOf (φ n) (kseq (φ n))
    have hdiff : ∀ (m : ℕ) (k : Fin 4) (j : Fin 4),
        |(ptOf m k).1 j - (ptOf m 0).1 j| ≤ 1 / ((m : ℝ) + 1) := by
      intro m k j
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hext_diff : ∀ t : ℕ,
          extCum 3 (m + 1) (kuhnVertex (σseq m) 0) t ≤ extCum 3 (m + 1) (kuhnVertex (σseq m) k) t ∧
          extCum 3 (m + 1) (kuhnVertex (σseq m) k) t ≤ extCum 3 (m + 1) (kuhnVertex (σseq m) 0) t + 1 := by
        intro t
        unfold extCum
        split_ifs with h1 h2
        · omega
        · unfold kuhnVertex
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
          split_ifs <;> omega
        · omega
      obtain ⟨a1, a2⟩ := hext_diff (j.val + 1)
      obtain ⟨b1, b2⟩ := hext_diff j.val
      have hm1 := extCum_mono (kuhnVertex_mono (σseq m) k) (kuhnVertex_le (σseq m) k) (Nat.le_succ j.val)
      have hm0 := extCum_mono (kuhnVertex_mono (σseq m) 0) (kuhnVertex_le (σseq m) 0) (Nat.le_succ j.val)
      simp only [ptOf, toPt, baryNat, Nat.cast_sub hm1, Nat.cast_sub hm0, ← sub_div, abs_div]
      rw [Nat.cast_succ, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos, abs_le]
      rify at a1 a2 b1 b2
      constructor <;> linarith
    have hy_tend_val : Filter.Tendsto (fun n => (yseq n).1) Filter.atTop (nhds xStar.1) := by
      rw [tendsto_pi_nhds]
      intro j
      have h0j : Filter.Tendsto (fun n => (ptOf (φ n) 0).1 j) Filter.atTop (nhds (xStar.1 j)) :=
        (tendsto_pi_nhds.mp hφ_tend) j
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact h1.comp hφ_mono.tendsto_atTop
      have hdiff_tend : Filter.Tendsto (fun n => (yseq n).1 j - (ptOf (φ n) 0).1 j) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _)
          (fun n => by simpa [Real.norm_eq_abs] using hdiff (φ n) (kseq (φ n)) j) hinv
      have hsum := hdiff_tend.add h0j
      simpa [sub_add_cancel, zero_add] using hsum
    have hy_tend : Filter.Tendsto yseq Filter.atTop (nhds xStar) :=
      tendsto_subtype_rng.mpr hy_tend_val
    have hgy_tend : Filter.Tendsto (fun n => (g (yseq n)).1 i) Filter.atTop (nhds ((g xStar).1 i)) :=
      ((continuous_apply i).comp (continuous_subtype_val.comp hg_cont)).continuousAt.tendsto.comp hy_tend
    have hyi_tend : Filter.Tendsto (fun n => (yseq n).1 i) Filter.atTop (nhds (xStar.1 i)) :=
      (tendsto_pi_nhds.mp hy_tend_val) i
    exact le_of_tendsto_of_tendsto hgy_tend hyi_tend
      (Filter.Eventually.of_forall (fun n => le_of_lt (hkseq (φ n))))
  have heq : ∀ i : Fin 4, (g xStar).1 i = xStar.1 i := by
    have h0 := hle_all 0; have h1 := hle_all 1; have h2 := hle_all 2; have h3 := hle_all 3
    have hs1 := (g xStar).2.2; have hs2 := xStar.2.2
    rw [Fin.sum_univ_four] at hs1 hs2
    intro i
    fin_cases i
    · change (g xStar).1 0 = xStar.1 0; linarith
    · change (g xStar).1 1 = xStar.1 1; linarith
    · change (g xStar).1 2 = xStar.1 2; linarith
    · change (g xStar).1 3 = xStar.1 3; linarith
  exact hg_nofix xStar (Subtype.ext (funext heq))

end SpernerAndNoRetraction

/-! ## Part 6: Putting everything together -/

lemma no_homotopy_inverse :
    ¬ ∃ h : ContinuousMap (OMA.S_mo_122221.classifyingSpace G) (OMA.S_mo_122221.classifyingSpace M),
      ((h.comp (OMA.S_mo_122221.classifyingMap ι)).Homotopic
        (ContinuousMap.id (OMA.S_mo_122221.classifyingSpace M))) ∧
      (((OMA.S_mo_122221.classifyingMap ι).comp h).Homotopic
        (ContinuousMap.id (OMA.S_mo_122221.classifyingSpace G))) := by
  rintro ⟨h, hleft, _⟩
  let F : C(Oct, OctBd) := phi.comp (h.comp betaMap)
  have hcomp_eq : F.comp octBdIncl =
      (phi.comp (h.comp (OMA.S_mo_122221.classifyingMap ι))).comp alphaMap := by
    ext1 v
    change phi (h (betaMap (octBdIncl v))) =
      phi (h ((OMA.S_mo_122221.classifyingMap ι) (alphaMap v)))
    have hb := congr_arg (fun c : C(OctBd, OMA.S_mo_122221.classifyingSpace G) => c v)
      beta_comp_octBdIncl
    exact congr_arg (fun x => phi (h x)) hb
  have h1 : (F.comp octBdIncl).Homotopic gMap := by
    obtain ⟨Hleft⟩ := hleft
    rw [hcomp_eq, ← phi_comp_alpha]
    refine ⟨{
      toFun := fun p => phi (Hleft (p.1, alphaMap p.2))
      continuous_toFun :=
        phi.continuous.comp (Hleft.continuous.comp
          (continuous_fst.prodMk (alphaMap.continuous.comp continuous_snd)))
      map_zero_left := fun v => by
        change phi (Hleft (0, alphaMap v)) = _
        rw [Hleft.apply_zero]; rfl
      map_one_left := fun v => by
        change phi (Hleft (1, alphaMap v)) = _
        rw [Hleft.apply_one]; rfl
    }⟩
  have hF_id : (F.comp octBdIncl).Homotopic (ContinuousMap.id OctBd) :=
    h1.trans gMap_homotopic_id
  obtain ⟨R, hR⟩ := exists_oct_retraction_of_homotopic F hF_id
  obtain ⟨r, hr_cont, hr_bd, hr_fix⟩ := exists_simplex_retraction_of_oct R hR
  exact no_simplex3_retraction r hr_cont hr_bd hr_fix

end
end MO122221

theorem OMA.solution : type_of% @OMA.S_mo_122221.main :=
  ⟨MO122221.M, MO122221.G, inferInstance, inferInstance,
    MO122221.ι, MO122221.ι_injective, MO122221.isGroupCompletion_ι, MO122221.no_homotopy_inverse⟩

