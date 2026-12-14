import OMAReductions.R_mo_164861_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-164861.lean (author @mjkang-estrella)
-- The declarations below are copied verbatim from that merged proof (only those its lemma
-- OMA.X_mo_164861.spectra_finite_poly depends on), followed by this step's proof.

namespace OMA.X_mo_164861

open Set
open scoped BigOperators Topology

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev RatVec (m : ℕ) := Fin m → ℚ

def castVec {m : ℕ} (v : RatVec m) : Vec m := fun i => (v i : ℝ)

/-- An affine form with rational coefficients. -/
abbrev Form (m : ℕ) := RatVec m × ℚ

def formQ {m : ℕ} (f : Form m) (x : RatVec m) : ℚ :=
  (∑ i, f.1 i * x i) + f.2

def formR {m : ℕ} (f : Form m) (x : Vec m) : ℝ :=
  (∑ i, (f.1 i : ℝ) * x i) + f.2

lemma form_cast {m : ℕ} (f : Form m) (x : RatVec m) :
    formR f (castVec x) = (formQ f x : ℝ) := by
  simp [formR,formQ,castVec]

lemma form_combo {m : ℕ} {ι : Type*} [Fintype ι] (f : Form m) (w : ι → ℝ)
    (v : ι → Vec m) (hw : (∑ i, w i) = 1) :
    formR f (∑ i, w i • v i) = ∑ i, w i * formR f (v i) := by
  simp only [formR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
  congr 1
  rw [Finset.sum_comm]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  ring

def splice {m : ℕ} (f : Form m) (x y : RatVec m) : RatVec m :=
  (formQ f y / (formQ f y - formQ f x)) • x +
    (-formQ f x / (formQ f y - formQ f x)) • y

lemma splice_cast {m : ℕ} (f : Form m) (x y : RatVec m) :
    castVec (splice f x y) =
      (formR f (castVec y) / (formR f (castVec y) - formR f (castVec x))) • castVec x +
        (-formR f (castVec x) / (formR f (castVec y) - formR f (castVec x))) • castVec y := by
  funext i
  simp [splice, castVec, form_cast]

noncomputable def cut {m : ℕ} (f : Form m) (s : Finset (RatVec m)) : Finset (RatVec m) :=
  let L := s.filter (fun x => formQ f x ≤ 0)
  let R := s.filter (fun x => 0 < formQ f x)
  L ∪ (L ×ˢ R).image (fun ij => splice f ij.1 ij.2)

noncomputable def hullQ {m : ℕ} (s : Finset (RatVec m)) : Set (Vec m) :=
  convexHull ℝ (castVec '' (s : Set (RatVec m)))

lemma form_aff {m : ℕ} (f : Form m) (p q : Vec m) (a b : ℝ) (hab : a+b=1) :
    formR f (a • p + b • q) = a * formR f p + b * formR f q := by
  simp only [formR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have he (r : ℝ) (x : Vec m) :
      (∑ i, (f.1 i : ℝ) * (r * x i)) = r * ∑ i, (f.1 i : ℝ) * x i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, he]
  linear_combination -(f.2 : ℝ) * hab

lemma convex_half {m : ℕ} (f : Form m) : Convex ℝ {x | formR f x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  change formR f (a • x + b • y) ≤ 0
  rw [form_aff _ _ _ _ _ hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

lemma cut_inside {m : ℕ} (f : Form m) (s : Finset (RatVec m)) :
    hullQ (cut f s) ⊆ hullQ s ∩ {x | formR f x ≤ 0} := by
  classical
  apply convexHull_min _ ((convex_convexHull _ _).inter (convex_half _))
  rintro _ ⟨z,hz,rfl⟩
  simp only [cut, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product] at hz
  rcases hz with ⟨hz,hf⟩ | ⟨⟨x,y⟩,⟨⟨hx,hfx⟩,⟨hy,hfy⟩⟩,rfl⟩
  · exact ⟨subset_convexHull _ _ ⟨z,hz,rfl⟩, by simpa [form_cast] using hf⟩
  · let a := -(formR f (castVec x))
    let b := formR f (castVec y)
    have ha : 0 ≤ a := by dsimp [a]; rw [form_cast]; exact neg_nonneg.mpr (by exact_mod_cast hfx)
    have hb : 0 < b := by dsimp [b]; rw [form_cast]; exact_mod_cast hfy
    have hd : 0 < b+a := add_pos_of_pos_of_nonneg hb ha
    have hab : b/(b+a) + a/(b+a) = 1 := by rw [← add_div, div_self hd.ne']
    have he : castVec (splice f x y) = (b/(b+a)) • castVec x + (a/(b+a)) • castVec y := by
      rw [splice_cast]
      rfl
    rw [he]
    have hx' : castVec x ∈ hullQ s := subset_convexHull _ _ ⟨x,hx,rfl⟩
    have hy' : castVec y ∈ hullQ s := subset_convexHull _ _ ⟨y,hy,rfl⟩
    refine ⟨(convex_convexHull _ _) hx' hy' (div_nonneg hb.le hd.le) (div_nonneg ha hd.le) hab,?_⟩
    change formR f _ ≤ 0
    rw [form_aff _ _ _ _ _ hab, show formR f (castVec x) = -a by simp [a],
      show formR f (castVec y) = b by rfl]
    have hz : b/(b+a)*(-a) + a/(b+a)*b = 0 := by
      field_simp
      ring
    exact hz.le

section CutWeights

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]

noncomputable def mixWeight (a l : ι → ℝ) (b r : κ → ℝ) (A : ℝ) (ij : ι × κ) : ℝ :=
  l ij.1 * r ij.2 * (b ij.2+a ij.1) / A

noncomputable def mixPoint (a : ι → ℝ) (b : κ → ℝ) (u : ι → E) (v : κ → E) (ij : ι × κ) : E :=
  (b ij.2/(b ij.2+a ij.1)) • u ij.1 + (a ij.1/(b ij.2+a ij.1)) • v ij.2

lemma cut_weightedSum (a l : ι → ℝ) (b r : κ → ℝ) (u : ι → E) (v : κ → E)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 < b j)
    (A B : ℝ) (hA : (∑ i, l i*a i) = A) (hB : (∑ j, r j*b j) = B) (hAp : 0 < A) :
    (∑ i, ((1-B/A)*l i) • u i) +
      ∑ ij, mixWeight a l b r A ij • mixPoint a b u v ij =
        (∑ i, l i • u i) + ∑ j, r j • v j := by
  have hc (i : ι) (j : κ) : b j+a i ≠ 0 :=
    (add_pos_of_pos_of_nonneg (hb j) (ha i)).ne'
  have h₁ (i : ι) (j : κ) :
      (mixWeight a l b r A (i,j))*(b j/(b j+a i)) = (r j*b j/A)*l i := by
    unfold mixWeight
    dsimp
    field_simp [hc i j, hAp.ne']
  have h₂ (i : ι) (j : κ) :
      (mixWeight a l b r A (i,j))*(a i/(b j+a i)) = (l i*a i/A)*r j := by
    unfold mixWeight
    dsimp
    field_simp [hc i j, hAp.ne']
  have hL : (∑ i, l i*a i/A) = 1 := by rw [← Finset.sum_div, hA, div_self hAp.ne']
  have hR : (∑ j, r j*b j/A) = B/A := by rw [← Finset.sum_div, hB]
  have hs₁ : (∑ i, ∑ j, ((r j*b j/A)*l i) • u i) = (B/A) • ∑ i, l i • u i := by
    simp_rw [mul_smul, ← Finset.sum_smul, hR, Finset.smul_sum]
  have hs₂ : (∑ i, ∑ j, ((l i*a i/A)*r j) • v j) = ∑ j, r j • v j := by
    rw [Finset.sum_comm]
    simp_rw [mul_smul, ← Finset.sum_smul, hL, one_smul]
  rw [Fintype.sum_prod_type]
  simp_rw [mixPoint, smul_add, smul_smul, h₁, h₂, Finset.sum_add_distrib]
  rw [hs₁, hs₂, ← add_assoc]
  congr 1
  simp_rw [mul_smul, ← Finset.smul_sum, ← add_smul, sub_add_cancel, one_smul]

end CutWeights

lemma cut_hull {m : ℕ} (f : Form m) (s : Finset (RatVec m)) :
    hullQ (cut f s) = hullQ s ∩ {x | formR f x ≤ 0} := by
  classical
  apply (cut_inside f s).antisymm
  rintro x ⟨hx,hfx⟩
  obtain ⟨ι,inst,w,v,hw₀,hw₁,hv,hwv⟩ := mem_convexHull_iff_exists_fintype.mp hx
  letI := inst
  choose rat hrat hvc using hv
  let L := {i : ι // formQ f (rat i) ≤ 0}
  let R := {i : ι // ¬ formQ f (rat i) ≤ 0}
  let l : L → ℝ := fun i => w i
  let r : R → ℝ := fun i => w i
  let u : L → Vec m := fun i => v i
  let z : R → Vec m := fun i => v i
  let a : L → ℝ := fun i => -formR f (u i)
  let b : R → ℝ := fun i => formR f (z i)
  let A := ∑ i, l i*a i
  let B := ∑ j, r j*b j
  have ha (i : L) : 0 ≤ a i := by
    change 0 ≤ -formR f (v i)
    rw [← hvc i, form_cast]
    exact neg_nonneg.mpr (by exact_mod_cast i.property)
  have hb (i : R) : 0 < b i := by
    change 0 < formR f (v i)
    rw [← hvc i, form_cast]
    exact_mod_cast (lt_of_not_ge i.property)
  have hsplit {M : Type} [AddCommMonoid M] (p : ι → M) :
      (∑ i : L, p i) + (∑ i : R, p i) = ∑ i, p i := by
    simpa only [L,R] using Fintype.sum_subtype_add_sum_subtype (fun i => formQ f (rat i) ≤ 0) p
  have hmass : (∑ i, l i) + (∑ j, r j) = 1 := (hsplit w).trans hw₁
  have hpoint : (∑ i, l i • u i) + (∑ j, r j • z j) = x := (hsplit _).trans hwv
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ _) (ha i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ _) (hb i).le
  have hBA : B ≤ A := by
    have he := hsplit (fun i => w i*formR f (v i))
    rw [← form_combo f w v hw₁, hwv] at he
    have hL : (∑ i : L, w i * formR f (v i)) = -A := by
      dsimp [A,a,l,u]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hL] at he
    change -A+B = formR f x at he
    exact sub_nonpos.mp (by rw [sub_eq_neg_add, he]; exact hfx)
  have hU (i : L) : u i ∈ castVec '' (cut f s : Set (RatVec m)) := by
    refine ⟨rat i,?_,hvc _⟩
    simp only [cut, Finset.mem_coe, Finset.mem_union]
    exact Or.inl (Finset.mem_filter.mpr ⟨hrat _,i.property⟩)
  by_cases hAz : A = 0
  · have hBz : B = 0 := le_antisymm (hAz ▸ hBA) hB
    have hr₀ (i : R) : r i = 0 := by
      have hle : r i * b i ≤ B := Finset.single_le_sum
        (f := fun j : R => r j*b j) (fun j _ => mul_nonneg (hw₀ _) (hb j).le) (Finset.mem_univ _)
      by_contra hh
      have hpos := mul_pos (lt_of_le_of_ne (hw₀ i.val) (Ne.symm hh)) (hb i)
      have hle' : r i*b i ≤ 0 := hBz ▸ hle
      linarith
    simp only [hr₀, zero_smul, Finset.sum_const_zero, add_zero] at hmass hpoint
    exact mem_convexHull_of_exists_fintype l u (fun i => hw₀ _) hmass hU hpoint
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    let ll : L → ℝ := fun i => (1-B/A)*l i
    let mm := mixWeight a l b r A
    let vv := mixPoint a b u z
    have hV (ij : L × R) : vv ij ∈ castVec '' (cut f s : Set (RatVec m)) := by
      rcases ij with ⟨i,j⟩
      refine ⟨splice f (rat i) (rat j),?_,?_⟩
      · simp only [cut, Finset.mem_coe, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr ⟨(rat i,rat j),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hrat _,i.property⟩,Finset.mem_filter.mpr ⟨hrat _,lt_of_not_ge j.property⟩⟩,rfl⟩)
      · simp only [vv,mixPoint,a,b,u,z,splice_cast,← hvc, sub_eq_add_neg]
    have hl (i : L) : 0 ≤ ll i :=
      mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hAp).mpr (by simpa using hBA))) (hw₀ _)
    have hm (ij : L × R) : 0 ≤ mm ij :=
      div_nonneg (mul_nonneg (mul_nonneg (hw₀ _) (hw₀ _))
        (add_nonneg (hb ij.2).le (ha ij.1))) hAp.le
    have hmass' : (∑ i, ll i) + ∑ ij, mm ij = 1 := by
      have hh := cut_weightedSum a l b r (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) ha hb A B rfl rfl hAp
      have h1 (ij : L × R) : mixPoint a b (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) ij = 1 := by
        simp only [mixPoint, smul_eq_mul, mul_one]
        rw [← add_div, div_self (add_pos_of_pos_of_nonneg (hb ij.2) (ha ij.1)).ne']
      simpa only [h1, smul_eq_mul, mul_one, hmass] using hh
    have hpoint' : (∑ i, ll i • u i) + ∑ ij, mm ij • vv ij = x :=
      (cut_weightedSum a l b r u z ha hb A B rfl rfl hAp).trans hpoint
    refine mem_convexHull_of_exists_fintype (Sum.elim ll mm) (Sum.elim u vv)
      (fun i => Sum.recOn i hl hm) ?_ (fun i => Sum.recOn i hU hV) ?_
    · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hmass'
    · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hpoint'

section Cells

open OMA.S_mo_164861

abbrev Pairs (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev NDist (n : ℕ) := n.choose 2
abbrev Enumeration (n : ℕ) := Fin (NDist n) ≃ Pairs n

noncomputable def enumerate (n : ℕ) : Enumeration n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    have h := Fintype.card_product_filter_lt (α := Fin n)
    rw [Fintype.card_fin] at h
    simpa only [Fintype.card_subtype] using h.symm)

def pairOrder {n : ℕ} (i j : Fin n) (ne : i ≠ j) : Pairs n :=
  ⟨(min i j,max i j), by
    rcases lt_or_gt_of_ne ne with h|h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h⟩

def pairAction {n : ℕ} (s : Equiv.Perm (Fin n)) (p : Pairs n) : Pairs n :=
  pairOrder (s p.1.1) (s p.1.2) (fun h => p.2.ne (s.injective h))

lemma pairAction_inv {n : ℕ} (s : Equiv.Perm (Fin n)) (p : Pairs n) :
    pairAction s.symm (pairAction s p) = p := by
  rcases lt_or_gt_of_ne (show s p.1.1 ≠ s p.1.2 from fun h => p.2.ne (s.injective h)) with h|h
  · unfold pairAction
    simp only [pairOrder,min_eq_left h.le,max_eq_right h.le, Equiv.symm_apply_apply]
    apply Subtype.ext
    simp [min_eq_left p.2.le,max_eq_right p.2.le]
  · unfold pairAction
    simp only [pairOrder,min_eq_right h.le,max_eq_left h.le,Equiv.symm_apply_apply]
    apply Subtype.ext
    simp [min_eq_right p.2.le,max_eq_left p.2.le]

def pairPerm {n : ℕ} (s : Equiv.Perm (Fin n)) : Equiv.Perm (Pairs n) where
  toFun := pairAction s
  invFun := pairAction s.symm
  left_inv := pairAction_inv s
  right_inv := fun p => by simpa using pairAction_inv s.symm p

lemma arc_swap (x y : ℝ) : arc x y = arc y x := by
  unfold arc
  rw [abs_sub_comm]

def pairArc {n : ℕ} (x : Vec n) (p : Pairs n) : ℝ := arc (x p.1.1) (x p.1.2)

lemma pairArc_action {n : ℕ} (x : Vec n) (s : Equiv.Perm (Fin n)) (p : Pairs n) :
    pairArc (x ∘ s) p = pairArc x (pairAction s p) := by
  rcases lt_or_gt_of_ne (show s p.1.1 ≠ s p.1.2 from fun h => p.2.ne (s.injective h)) with h|h
  · simp [pairArc,pairAction,pairOrder,min_eq_left h.le,max_eq_right h.le,Function.comp_def]
  · simpa [pairArc,pairAction,pairOrder,min_eq_right h.le,max_eq_left h.le,Function.comp_def]
      using arc_swap (x (s p.1.1)) (x (s p.1.2))

lemma multiset_reindex {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ : Finset α).val.map (f ∘ e) = (Finset.univ : Finset β).val.map f := by
  rw [← Multiset.map_map]
  exact congrArg (Multiset.map f) (Multiset.map_univ_val_equiv e)

lemma distances_pairs {n : ℕ} (x : Vec n) :
    distances x = (Finset.univ : Finset (Pairs n)).val.map (pairArc x) := by
  classical
  let s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let e : Pairs n ≃ s :=
    Equiv.subtypeEquivRight (fun p => by simp [s])
  have h₁ : (Finset.univ : Finset s).val.map (fun p : s => (p : Fin n × Fin n)) = s.val := by
    rw [Finset.univ_eq_attach]
    change (s.attach.map (Function.Embedding.subtype (fun p => p ∈ s))).val = s.val
    rw [Finset.attach_map_val]
  have he := multiset_reindex e (fun p : s => arc (x p.1.1) (x p.1.2))
  change (Finset.univ : Finset (Pairs n)).val.map (pairArc x) =
    (Finset.univ : Finset s).val.map (fun p : s => arc (x p.1.1) (x p.1.2)) at he
  rw [he]
  change s.val.map (fun p => arc (x p.1) (x p.2)) = _
  rw [← h₁, Multiset.map_map]
  rfl

lemma distances_equiv {n : ℕ} (x : Vec n) (e : Enumeration n) :
    distances x = (Finset.univ : Finset (Fin (NDist n))).val.map (pairArc x ∘ e) :=
  (distances_pairs x).trans (multiset_reindex e (pairArc x)).symm

lemma distances_perm {n : ℕ} (x : Vec n) (s : Equiv.Perm (Fin n)) :
    distances (x ∘ s) = distances x := by
  rw [distances_pairs,distances_pairs]
  have h : pairArc (x ∘ s) = pairArc x ∘ pairPerm s := funext (pairArc_action x s)
  rw [h,multiset_reindex]

def cube (m : ℕ) : Set (Vec m) := {x | ∀ i, x i ∈ Icc 0 1}

lemma sorted_unique {n : ℕ} (a b : Vec n) (ha : Monotone a) (hb : Monotone b)
    (he : (Finset.univ : Finset (Fin n)).val.map a = (Finset.univ : Finset (Fin n)).val.map b) :
    a = b := by
  classical
  have hcount (r : ℝ) :
      ((Finset.univ : Finset (Fin n)).filter (fun i => a i ≤ r)).card =
        ((Finset.univ : Finset (Fin n)).filter (fun i => b i ≤ r)).card := by
    have hc := congrArg (Multiset.countP fun x : ℝ => x ≤ r) he
    change Multiset.countP (fun t : ℝ => t ≤ r) _ =
      Multiset.countP (fun t : ℝ => t ≤ r) _ at hc
    rw [Multiset.countP_map, Multiset.countP_map] at hc
    exact hc
  funext i
  apply le_antisymm
  · apply (Tuple.lt_card_le_iff_apply_le_of_monotone ha).mp
    rw [hcount]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone hb).mpr le_rfl
  · apply (Tuple.lt_card_le_iff_apply_le_of_monotone hb).mp
    rw [← hcount]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone ha).mpr le_rfl

lemma spectra_shape {n : ℕ} (d : Vec (NDist n)) :
    d ∈ spectra n ↔ Monotone d ∧ ∃ x : Vec n, x ∈ cube n ∧ Monotone x ∧
      ∃ e : Enumeration n, d = pairArc x ∘ e := by
  constructor
  · rintro ⟨hd,x,hx,he⟩
    let y := x ∘ Tuple.sort x
    have hy : y ∈ cube n := fun i => hx _
    have hm : Monotone y := Tuple.monotone_sort x
    let f := pairArc y ∘ enumerate n
    let e := (Tuple.sort f).trans (enumerate n)
    have hmon : Monotone (pairArc y ∘ e) := Tuple.monotone_sort f
    have he' := distances_equiv y e
    rw [show distances y = distances x from distances_perm x _,he] at he'
    exact ⟨hd,y,hy,hm,e,sorted_unique _ _ hd hmon he'⟩
  · rintro ⟨hd,x,hx,hmon,e,rfl⟩
    exact ⟨hd,x,hx,distances_equiv x e⟩

def formDiff {m : ℕ} (f g : Form m) : Form m := (f.1-g.1,f.2-g.2)

lemma formR_diff {m : ℕ} (f g : Form m) (x : Vec m) :
    formR (formDiff f g) x = formR f x - formR g x := by
  simp only [formR, formDiff, Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

def coord {m : ℕ} (i : Fin m) : Form m := (fun j => if j=i then 1 else 0,0)

lemma formR_coord {m : ℕ} (i : Fin m) (x : Vec m) : formR (coord i) x = x i := by
  simp [formR, coord, apply_ite, ite_mul]

def gapForm {n : ℕ} (p : Pairs n) : Form n := formDiff (coord p.1.2) (coord p.1.1)
def oneForm (n : ℕ) : Form n := (0,1)

def selectedForm {n : ℕ} (b : Pairs n → Bool) (p : Pairs n) : Form n :=
  if b p then gapForm p else formDiff (oneForm n) (gapForm p)

def alternateForm {n : ℕ} (b : Pairs n → Bool) (p : Pairs n) : Form n :=
  selectedForm (fun p => !(b p)) p

lemma formR_gap {n : ℕ} (p : Pairs n) (x : Vec n) :
    formR (gapForm p) x = x p.1.2 - x p.1.1 := by simp [gapForm,formR_diff,formR_coord]

lemma formR_one {n : ℕ} (x : Vec n) : formR (oneForm n) x = 1 := by simp [formR,oneForm]

lemma pairArc_selected {n : ℕ} (b : Pairs n → Bool) (x : Vec n) (hx : Monotone x) (p : Pairs n)
    (hf : formR (selectedForm b p) x ≤ formR (alternateForm b p) x) :
    pairArc x p = formR (selectedForm b p) x := by
  have hm := hx p.2.le
  cases hp : b p <;>
    simp only [selectedForm,alternateForm,hp,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      if_false,if_true,formR_diff,formR_gap,formR_one] at hf ⊢
  · rw [pairArc,arc,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm), min_eq_right hf]
  · rw [pairArc,arc,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm), min_eq_left hf]

lemma exists_selected {n : ℕ} (x : Vec n) :
    ∃ b : Pairs n → Bool, ∀ p, formR (selectedForm b p) x ≤ formR (alternateForm b p) x := by
  classical
  refine ⟨fun p => decide (formR (gapForm p) x ≤ 1-formR (gapForm p) x),?_⟩
  intro p
  by_cases h : formR (gapForm p) x ≤ 1-formR (gapForm p) x
  · simpa [selectedForm,alternateForm,h,formR_diff,formR_one]
  · simpa [selectedForm,alternateForm,h,formR_diff,formR_one] using le_of_lt (lt_of_not_ge h)

noncomputable def corners (m : ℕ) : Finset (RatVec m) :=
  Finset.univ.image (fun b : Fin m → Bool => fun i => if b i then 1 else 0)

lemma hull_corners (m : ℕ) : hullQ (corners m) = cube m := by
  classical
  have he : castVec '' (corners m : Set (RatVec m)) = univ.pi (fun _ : Fin m => ({0,1} : Set ℝ)) := by
    rw [corners, Finset.coe_image, image_image, Finset.coe_univ, image_univ]
    ext x
    simp only [mem_range, mem_univ_pi, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨b,rfl⟩ i
      cases h : b i <;> simp [castVec,h]
    · intro hx
      let b : Fin m → Bool := fun i => decide (x i = 1)
      refine ⟨b,funext (fun i => ?_)⟩
      rcases hx i with h|h <;> simp [castVec,b,h]
  rw [hullQ, he, convexHull_pi]
  have hI : convexHull ℝ ({0,1} : Set ℝ) = Icc 0 1 := by
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
  ext x
  simp only [hI, mem_univ_pi, cube, mem_ofPred_eq]

noncomputable def clipAll {m : ℕ} (s : Finset (RatVec m)) : List (Form m) → Finset (RatVec m)
  | [] => s
  | f :: fs => cut f (clipAll s fs)

lemma mem_clipAll {m : ℕ} (s : Finset (RatVec m)) (fs : List (Form m)) (x : Vec m) :
    x ∈ hullQ (clipAll s fs) ↔ x ∈ hullQ s ∧ ∀ f ∈ fs, formR f x ≤ 0 := by
  induction fs with
  | nil => simp [clipAll]
  | cons f fs IH =>
    simp only [clipAll,cut_hull,mem_inter_iff,mem_ofPred_eq,IH,List.mem_cons,forall_eq_or_imp]
    tauto

noncomputable def conditions {n : ℕ} (b : Pairs n → Bool) (e : Enumeration n) : List (Form n) :=
  ((Finset.univ : Finset (Pairs n)).toList.map (fun p => formDiff (coord p.1.1) (coord p.1.2))) ++
  ((Finset.univ : Finset (Pairs n)).toList.map (fun p => formDiff (selectedForm b p) (alternateForm b p))) ++
  ((Finset.univ : Finset (Pairs (NDist n))).toList.map (fun p =>
    formDiff (selectedForm b (e p.1.1)) (selectedForm b (e p.1.2))))

lemma mem_region {n : ℕ} (b : Pairs n → Bool) (e : Enumeration n) (x : Vec n) :
    x ∈ hullQ (clipAll (corners n) (conditions b e)) ↔
      x ∈ cube n ∧ Monotone x ∧
      (∀ p, formR (selectedForm b p) x ≤ formR (alternateForm b p) x) ∧
      Monotone (fun i => formR (selectedForm b (e i)) x) := by
  rw [mem_clipAll,hull_corners]
  simp only [conditions,List.mem_append,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,monotone_iff_forall_lt.mpr ?_,?_,monotone_iff_forall_lt.mpr ?_⟩
    · intro i j hij
      have h' := h (formDiff (coord i) (coord j)) (Or.inl (Or.inl ⟨⟨(i,j),hij⟩,rfl⟩))
      simpa only [formR_diff, formR_coord, sub_nonpos] using h'
    · intro p
      have h' := h (formDiff (selectedForm b p) (alternateForm b p)) (Or.inl (Or.inr ⟨p,rfl⟩))
      simpa only [formR_diff, sub_nonpos] using h'
    · intro i j hij
      have h' := h (formDiff (selectedForm b (e i)) (selectedForm b (e j))) (Or.inr ⟨⟨(i,j),hij⟩,rfl⟩)
      simpa only [formR_diff, sub_nonpos] using h'
  · rintro ⟨hx,hy,hz,ht⟩
    refine ⟨hx,?_⟩
    rintro f ((⟨p,rfl⟩ | ⟨p,rfl⟩) | ⟨p,rfl⟩)
    · simpa only [formR_diff,formR_coord,sub_nonpos] using hy p.2.le
    · simpa only [formR_diff,sub_nonpos] using hz p
    · simpa only [formR_diff,sub_nonpos] using ht p.2.le

def affineForms {m k : ℕ} (f : Fin k → Form m) : Vec m →ᵃ[ℝ] Vec k where
  toFun x i := formR (f i) x
  linear :=
    { toFun := fun x i => ∑ j, ((f i).1 j : ℝ) * x j
      map_add' := fun x y => by
        funext i
        simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  map_vadd' p v := by
    funext i
    simp [formR,vadd_eq_add,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_assoc]

def mapForms {m k : ℕ} (f : Fin k → Form m) (x : RatVec m) : RatVec k :=
  fun i => formQ (f i) x

lemma affineForms_cast {m k : ℕ} (f : Fin k → Form m) (x : RatVec m) :
    affineForms f (castVec x) = castVec (mapForms f x) := funext (fun i => form_cast (f i) x)

lemma hull_image {m k : ℕ} (f : Fin k → Form m) (s : Finset (RatVec m)) :
    hullQ (s.image (mapForms f)) = affineForms f '' hullQ s := by
  have he : (fun x => castVec (mapForms f x)) = (fun x => affineForms f (castVec x)) :=
    funext (fun x => (affineForms_cast f x).symm)
  simp only [hullQ,Finset.coe_image,AffineMap.image_convexHull,image_image,he]

noncomputable def cell {n : ℕ} (b : Pairs n → Bool) (e : Enumeration n) :
    Finset (RatVec (NDist n)) :=
  (clipAll (corners n) (conditions b e)).image (mapForms fun i => selectedForm b (e i))

lemma spectra_finite_poly {n : ℕ} :
    ∃ cells : Finset (Finset (RatVec (NDist n))),
      spectra n = ⋃ s ∈ cells, hullQ s := by
  classical
  let cells := (Finset.univ : Finset ((Pairs n → Bool) × Enumeration n)).image
    (fun be => cell be.1 be.2)
  refine ⟨cells,?_⟩
  ext d
  simp only [mem_iUnion, cells,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨hd,x,hx,hmon,e,rfl⟩ := (spectra_shape _).mp h
    obtain ⟨b,hb⟩ := exists_selected x
    have he : affineForms (fun i => selectedForm b (e i)) x = pairArc x ∘ e :=
      funext (fun i => (pairArc_selected b x hmon (e i) (hb _)).symm)
    refine ⟨cell b e,⟨⟨b,e⟩,rfl⟩,?_⟩
    rw [cell,hull_image,← he]
    have hd' : Monotone (affineForms (fun i => selectedForm b (e i)) x) := he.symm ▸ hd
    exact ⟨x,(mem_region _ _ _).mpr ⟨hx,hmon,hb,hd'⟩,rfl⟩
  · rintro ⟨s,⟨⟨b,e⟩,rfl⟩,hs⟩
    rw [cell,hull_image] at hs
    obtain ⟨x,hx,rfl⟩ := hs
    obtain ⟨hxc,hxm,hb,hd⟩ := (mem_region _ _ _).mp hx
    exact (spectra_shape _).mpr ⟨hd,x,hxc,hxm,e,
      funext (fun i => (pairArc_selected b x hxm (e i) (hb _)).symm)⟩

end Cells

section Three

open OMA.S_mo_164861

end Three

section Four

open OMA.S_mo_164861

def pairsFour : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def gapNat (a : Fin 4 → Fin 13) (k : Fin 6) : ℕ :=
  (a (pairsFour k).2).val - (a (pairsFour k).1).val

def arcNat (a : Fin 4 → Fin 13) (k : Fin 6) : ℕ :=
  min (gapNat a k) (12-gapNat a k)

def rankPair (a : Fin 4 → Fin 13) (i : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? (fun k => arcNat a k == i.val+1)).getD 0

def gridCoeffs (a : Fin 4 → Fin 13) (i : Fin 6) (j : Fin 4) : ℤ :=
  let p := pairsFour (rankPair a i)
  let base := (if p.2=j then 1 else 0) - (if p.1=j then 1 else 0)
  if i=5 ∨ gapNat a (rankPair a i) ≤ 6 then base else -base

def anchored (a : Fin 4 → Fin 13) : Prop :=
  a 0 = 0 ∧ (∀ i j : Fin 4, i ≤ j → a i ≤ a j) ∧ ∀ i, arcNat a (rankPair a i) = i.val+1

instance (a : Fin 4 → Fin 13) : Decidable (anchored a) := by
  unfold anchored
  infer_instance

def anchorCheck (a : Fin 4 → Fin 13) : Prop :=
  let c := gridCoeffs a
  ((∀ j, c 3 j-c 0 j-c 2 j = 0 ∧ c 4 j-c 1 j-c 2 j = 0) ∨
   (∀ j, c 1 j-c 2 j+c 0 j = 0 ∧ c 4 j+c 3 j+c 2 j = 0)) ∧
  ∃ i k : Fin 5, ∃ s t : Bool, ∀ j, c 5 j =
    (if s then c i.castSucc j else -c i.castSucc j) +
      (if t then c k.castSucc j else -c k.castSucc j)

instance (a : Fin 4 → Fin 13) : Decidable (anchorCheck a) := by
  unfold anchorCheck
  infer_instance

end Four

section FourGeometry

open OMA.S_mo_164861

end FourGeometry

section FourSheets

open OMA.S_mo_164861

end FourSheets

section FourLoop

open OMA.S_mo_164861

end FourLoop

section Winding

open scoped unitInterval
open Topology

end Winding

section Puncture

open scoped unitInterval
open Topology

end Puncture

section Chart

open OMA.S_mo_164861
open scoped unitInterval
open Topology

end Chart

end OMA.X_mo_164861

-- Step proof (proverF2t for @YevhenDiachenko0): H1 is the first conjunct of the root, the copied lemma spectra_finite_poly.
theorem OMA.solution : OMA.R_mo_164861_R1.H1 := fun n => OMA.X_mo_164861.spectra_finite_poly (n := n)
