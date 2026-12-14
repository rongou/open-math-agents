import OMAStatements.S_mo_405111

-- Credit: @AgenticEdge-CA
-- A central vector gives a contraction of the Chevalley-Eilenberg complex.
-- We use it to descend through odd cochain degrees, starting above a
-- dimension bound for cochains of bounded average weight.

open OMA.S_mo_405111 AlternatingMap DirectSum
noncomputable section
namespace CenterProof

variable {F L : Type} [Field F] [LieRing L] [LieAlgebra F L] {n : ℕ}

abbrev Alt (F L : Type) [Field F] [LieRing L] [LieAlgebra F L] (n : ℕ) :=
  L [⋀^Fin n]→ₗ[F] F

def ins (x : L) : Alt F L (n+1) →ₗ[F] Alt F L n :=
  (curryLeftLinearMap (R := F) (M := L) (N := F) (n := n)).flip x

lemma ins_apply (x : L) (f : Alt F L (n+1)) (v : Fin n → L) :
    ins x f v = f (Fin.cons x v) := rfl

lemma ins_ext {f g : Alt F L (n+1)} (h : ∀ x, ins x f = ins x g) : f = g := by
  apply AlternatingMap.ext
  intro v
  have e := AlternatingMap.congr_fun (h (v 0)) (Fin.tail v)
  simpa only [ins_apply, Fin.cons_self_tail] using e

@[simp] lemma ins_twice (x : L) (f : Alt F L (n+2)) : ins x (ins x f) = 0 :=
  curryLeft_same f x

lemma ins_swap (x y : L) (f : Alt F L (n+2)) :
    ins x (ins y f) = -ins y (ins x f) := by
  have h := ins_twice (x+y) f
  change (f.curryLeft (x+y)).curryLeft (x+y) = 0 at h
  simp only [map_add, curryLeft_add, LinearMap.add_apply, curryLeft_same, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

-- Inserting the adjoint operator in each slot of a form.
def act (x : L) : {n : ℕ} → Alt F L n →ₗ[F] Alt F L n
  | 0 => 0
  | m+1 =>
    { toFun := fun f => alternatizeUncurryFin
        (f.curryLeft.comp (LieAlgebra.ad F L x))
      map_add' := by
        intro f g
        rw [curryLeft_add, LinearMap.add_comp, alternatizeUncurryFin_add]
      map_smul' := by
        intro c f
        rw [curryLeft_smul, LinearMap.smul_comp, alternatizeUncurryFin_smul]
        rfl }

lemma act_zero_deg (x : L) (f : Alt F L 0) : act x f = 0 := rfl

lemma act_eval (x : L) (f : Alt F L (n+1)) (v : Fin (n+1) → L) :
    act x f v = ∑ i : Fin (n+1), (-1 : F) ^ (i : ℕ) *
      ins ⁅x, v i⁆ f (i.removeNth v) := by
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, alternatizeUncurryFin_apply,
    LinearMap.comp_apply, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  rfl

lemma ins_act (x y : L) (f : Alt F L (n+1)) :
    ins y (act x f) = ins ⁅x,y⁆ f + act x (ins y f) := by
  apply AlternatingMap.ext
  intro v
  rw [ins_apply, act_eval, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.cons_succ, AlternatingMap.add_apply]
  cases n with
  | zero => simp [act_zero_deg]
  | succ n =>
    rw [act_eval]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    change (-1 : F) ^ (i.val + 1) * ins ⁅x, v i⁆ f (Fin.cons y v ∘ i.succ.succAbove) = _
    rw [Fin.cons_comp_succ_succAbove, pow_succ]
    change _ * -1 * ins y (ins ⁅x, v i⁆ f) (i.removeNth v) = _
    rw [ins_swap y, AlternatingMap.neg_apply]
    ring

lemma vanishes_slot (g : Alt F L (n+1)) (x : L) (hx : ins x g = 0)
    (v : Fin (n+1) → L) (i : Fin (n+1)) (hi : v i = x) : g v = 0 := by
  have e := g.map_insertNth i (v i) (i.removeNth v)
  rw [Fin.insertNth_self_removeNth, hi] at e
  have hv : g (Matrix.vecCons x (i.removeNth v)) = 0 := AlternatingMap.congr_fun hx _
  rw [e, hv, smul_zero]

def pack (g : L →ₗ[F] Alt F L (n+1)) (hg : ∀ x, ins x (g x) = 0) :
    Alt F L (n+2) where
  toMultilinearMap := LinearMap.uncurryLeft (M := fun _ : Fin (n+2) => L)
    ((toMultilinearMapLM (S := F)).comp g)
  map_eq_zero_of_eq' := by
    intro v i j h ne
    change g (v 0) (Fin.tail v) = 0
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact vanishes_slot _ _ (hg _) _ _ h.symm
    · exact vanishes_slot _ _ (hg _) _ _ h
    · exact (g _).map_eq_zero_of_eq _ h (fun e => ne (congrArg Fin.succ e))

lemma ins_pack (g : L →ₗ[F] Alt F L (n+1)) (hg : ∀ x, ins x (g x) = 0) (x : L) :
    ins x (pack g hg) = g x := by
  apply AlternatingMap.ext
  intro v
  change g ((Fin.cons x v : Fin (n+2) → L) 0) (Fin.tail (Fin.cons x v : Fin (n+2) → L)) = g x v
  rw [Fin.cons_zero, Fin.tail_cons]

def raw : {n : ℕ} → Alt F L n → (Fin (n+1) → L) → F
  | 0, _ => 0
  | _+1, f => coboundary f

lemma raw_zero (m : ℕ) : raw (0 : Alt F L m) = 0 := by
  cases m with
  | zero => rfl
  | succ m => funext v; simp [raw, coboundary]

lemma raw_one (x : L) (f : Alt F L 1) (v : Fin 1 → L) :
    raw f (Fin.cons x v) = -act x f v - raw (ins x f) v := by
  simp [raw, coboundary, act_eval, Fin.sum_univ_succ, ins_apply]
  rfl

lemma raw_cons (x : L) (f : Alt F L (n+1)) (v : Fin (n+1) → L) :
    raw f (Fin.cons x v) = -act x f v - raw (ins x f) v := by
  cases n with
  | zero => exact raw_one x f v
  | succ n =>
    rw [raw, raw, coboundary, Fin.sum_univ_succ, act_eval, coboundary, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp [ins_apply, pow_succ]
      rfl
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Fin.sum_univ_succ, ← Finset.sum_neg_distrib]
      simp only [Fin.succ_succAbove_zero, not_lt_zero, if_false, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Fin.succ_succAbove_succ, Fin.succ_lt_succ_iff, Fin.cons_succ, Fin.val_succ]
      split
      · rename_i hij
        have e : (fun k : Fin (n+1) => (Fin.cons x v : Fin (n+3) → L)
            (i.succ.succAbove (j.succ.succAbove k))) =
            Fin.cons x (fun k => v (i.succAbove (j.succAbove k))) := by
          funext k
          cases k using Fin.cases <;> simp
        rw [e]
        simp only [← ins_apply, ins_swap x ⁅v i, v (i.succAbove j)⁆, AlternatingMap.neg_apply,
          pow_add, pow_one]
        ring
      · simp

lemma ins_add (x y : L) (f : Alt F L (n+1)) :
    ins (x+y) f = ins x f + ins y f := map_add f.curryLeft x y

lemma ins_smul (c : F) (x : L) (f : Alt F L (n+1)) :
    ins (c • x) f = c • ins x f := map_smul f.curryLeft c x

def actL (f : Alt F L (n+1)) : L →ₗ[F] Alt F L (n+1) where
  toFun x := act x f
  map_add' x y := by
    apply AlternatingMap.ext
    intro v
    simp only [AlternatingMap.add_apply, act_eval, add_lie]
    simp only [ins_add, AlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    apply AlternatingMap.ext
    intro v
    simp only [RingHom.id_apply, AlternatingMap.smul_apply, act_eval, smul_lie]
    simp only [ins_smul, AlternatingMap.smul_apply, Finset.smul_sum, mul_smul_comm]

lemma act_central (z : L) (hz : ∀ x : L, ⁅z,x⁆ = 0) (f : Alt F L n) : act z f = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    apply AlternatingMap.ext
    intro v
    rw [act_eval]
    apply Finset.sum_eq_zero
    intro i _
    rw [hz]
    change _ * (f.curryLeft 0) _ = 0
    simp

-- Build the bundled differential by induction using the insertion formula.
lemma raw_bundle (m : ℕ) :
    ∃ d : Alt F L m →ₗ[F] Alt F L (m+1), ∀ f v, d f v = raw f v := by
  induction m with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨d, hd⟩ := ih
    let g : Alt F L (m+1) → L →ₗ[F] Alt F L (m+1) :=
      fun f => -actL f - d.comp f.curryLeft
    have ge : ∀ f x, g f x = -act x f - d (ins x f) := by intros; rfl
    have gh : ∀ f x, ins x (g f x) = 0 := by
      intro f x
      rw [ge, map_sub, map_neg, ins_act, lie_self]
      have hx : ins (0 : L) f = 0 := map_zero f.curryLeft
      rw [hx, zero_add, sub_eq_zero]
      apply AlternatingMap.ext
      intro v
      rw [ins_apply, hd]
      cases m with
      | zero => simp [raw, act_zero_deg]
      | succ m => rw [raw_cons, ins_twice, raw_zero, Pi.zero_apply, sub_zero, AlternatingMap.neg_apply]
    let D : Alt F L (m+1) →ₗ[F] Alt F L (m+2) :=
      { toFun := fun f => pack (g f) (gh f)
        map_add' := by
          intro f h
          apply ins_ext
          intro x
          rw [map_add, ins_pack, ins_pack, ins_pack, ge, ge, ge, map_add, map_add, map_add]
          abel
        map_smul' := by
          intro c f
          apply ins_ext
          intro x
          rw [RingHom.id_apply, map_smul, ins_pack, ins_pack, ge, ge,
            map_smul, map_smul, map_smul, smul_sub, smul_neg] }
    refine ⟨D, ?_⟩
    intro f v
    have eq : ins (v 0) (D f) = -act (v 0) f - d (ins (v 0) f) :=
      (ins_pack (g f) (gh f) _).trans (ge _ _)
    have he := AlternatingMap.congr_fun eq (Fin.tail v)
    rw [ins_apply, AlternatingMap.sub_apply, AlternatingMap.neg_apply, hd, ← raw_cons,
      Fin.cons_self_tail] at he
    exact he

def difC : Alt F L n →ₗ[F] Alt F L (n+1) := (raw_bundle n).choose

lemma difC_apply (f : Alt F L n) (v : Fin (n+1) → L) :
    difC f v = raw f v := (raw_bundle n).choose_spec f v

lemma ins_dif (x : L) (f : Alt F L (n+1)) :
    ins x (difC f) = -act x f - difC (ins x f) := by
  apply AlternatingMap.ext
  intro v
  rw [ins_apply, difC_apply, raw_cons, AlternatingMap.sub_apply, AlternatingMap.neg_apply, difC_apply]

lemma act_comm (x y : L) (f : Alt F L n) :
    act x (act y f) = act y (act x f) - act ⁅x,y⁆ f := by
  induction n with
  | zero => simp [act_zero_deg]
  | succ n ih =>
    apply ins_ext
    intro z
    simp only [map_sub, ins_act, map_add, leibniz_lie x y z, ins_add]
    rw [ih]
    abel

@[simp] lemma dif_zero_deg (f : Alt F L 0) : difC f = 0 := by
  apply AlternatingMap.ext
  intro v
  rw [difC_apply]
  rfl

lemma act_dif (x : L) (f : Alt F L n) : act x (difC f) = difC (act x f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ins_ext
    intro y
    rw [ins_act, ins_dif, ins_dif, ins_dif, ins_act, map_add, map_sub, map_neg, ih, act_comm x y]
    abel

lemma dif_sq (f : Alt F L n) : difC (difC f) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ins_ext
    intro x
    rw [ins_dif, ins_dif, map_sub, map_neg, ih, act_dif, _root_.map_zero, sub_zero, sub_self]

lemma ins_dif_center (z : L) (hz : ∀ x : L, ⁅z,x⁆ = 0) (f : Alt F L (n+1)) :
    ins z (difC f) = -difC (ins z f) := by
  rw [ins_dif, act_central z hz, neg_zero, zero_sub]

section Weights

variable (gr : ℕ → Submodule F L) [DirectSum.Decomposition gr]

def proj (k : ℕ) : L →ₗ[F] L where
  toFun x := (decompose gr x k : L)
  map_add' x y := by rw [decompose_add]; rfl
  map_smul' c x := by rw [decompose_smul]; rfl

lemma proj_same {k : ℕ} {x : L} (h : x ∈ gr k) : proj gr k x = x :=
  decompose_of_mem_same gr h

lemma proj_ne {k j : ℕ} {x : L} (h : x ∈ gr k) (hne : k ≠ j) :
    proj gr j x = 0 := decompose_of_mem_ne gr h hne

lemma hom_ext {f g : Alt F L n} (h : ∀ (a : Fin n → ℕ) (v : Fin n → L),
    (∀ i, v i ∈ gr (a i)) → f v = g v) : f = g := by
  induction n with
  | zero =>
    exact AlternatingMap.ext fun v => h 0 v (fun i => Fin.elim0 i)
  | succ n ih =>
    apply ins_ext
    intro x
    induction x using DirectSum.Decomposition.inductionOn gr with
    | zero => exact (map_zero f.curryLeft).trans (map_zero g.curryLeft).symm
    | @homogeneous k x =>
      apply ih
      intro a v hv
      apply h (Fin.cons k a)
      intro i
      cases i using Fin.cases
      · exact x.property
      · exact hv _
    | add x y hx hy => rw [ins_add, ins_add, hx, hy]

-- Keep just the component of total weight w. Pairing terms under a
-- transposition proves alternation even in characteristic two.
def slices (n w : ℕ) : Finset (Fin n → Fin (w+1)) :=
  Finset.univ.filter fun a => ∑ i, (a i).val = w

lemma mem_slices {w : ℕ} {a : Fin n → Fin (w+1)} :
    a ∈ slices n w ↔ ∑ i, (a i).val = w := by simp [slices]

def restrictWeight (w : ℕ) (f : Alt F L n) : Alt F L n where
  toMultilinearMap := ∑ a ∈ slices n w,
    f.toMultilinearMap.compLinearMap (fun i => proj gr (a i).val)
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    change (∑ a ∈ slices n w, f.toMultilinearMap.compLinearMap
      (fun i => proj gr (a i).val)) v = 0
    rw [_root_.sum_apply]
    simp only [MultilinearMap.compLinearMap_apply, coe_multilinearMap]
    refine Finset.sum_involution (fun a _ => a ∘ Equiv.swap i j) ?_ ?_ ?_ ?_
    · intro a ha
      have he : (fun k => proj gr ((a ∘ Equiv.swap i j) k).val (v k)) =
          (fun k => proj gr (a k).val (v k)) ∘ Equiv.swap i j := by
        funext k
        by_cases hi : k = i
        · subst k; simp [hv]
        by_cases hj : k = j
        · subst k; simp [hv]
        simp [Equiv.swap_apply_of_ne_of_ne hi hj]
      rw [he]
      exact f.map_add_swap _ hij
    · intro a ha hne he
      have h : a j = a i := by simpa using congrFun he i
      exact hne (f.map_eq_zero_of_eq _ (i := i) (j := j) (by simp [hv, h]) hij)
    · intro a ha
      rw [mem_slices]
      exact (Equiv.sum_comp (Equiv.swap i j) (fun k => (a k).val)).trans (mem_slices.mp ha)
    · intro a ha
      funext k
      simp

lemma restrict_eval (w : ℕ) (f : Alt F L n) (v : Fin n → L) :
    restrictWeight gr w f v =
      ∑ a ∈ slices n w, f (fun i => proj gr (a i).val (v i)) := by
  change (∑ a ∈ slices n w, f.toMultilinearMap.compLinearMap
    (fun i => proj gr (a i).val)) v = _
  rw [_root_.sum_apply]
  rfl

lemma restrict_hom (w : ℕ) (f : Alt F L n) (a : Fin n → ℕ) (v : Fin n → L)
    (hv : ∀ i, v i ∈ gr (a i)) :
    restrictWeight gr w f v = if ∑ i, a i = w then f v else 0 := by
  rw [restrict_eval]
  have off (b : Fin n → Fin (w+1)) (h : ¬ ∀ i, a i = (b i).val) :
      f (fun i => proj gr (b i).val (v i)) = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact f.map_coord_zero i (proj_ne gr (hv i) hi)
  split
  · rename_i ha
    let b : Fin n → Fin (w+1) := fun i => ⟨a i, Nat.lt_succ_of_le (by
      rw [← ha]
      exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
    have hb : b ∈ slices n w := mem_slices.mpr ha
    rw [Finset.sum_eq_single_of_mem b hb]
    · exact congrArg f (funext fun i => proj_same gr (hv i))
    · intro c hc hcb
      exact off c fun e => hcb (funext fun i => Fin.ext (e i).symm)
  · rename_i ha
    apply Finset.sum_eq_zero
    intro b hb
    apply off
    intro he
    exact ha ((Finset.sum_congr rfl (fun i _ => he i)).trans (mem_slices.mp hb))

lemma restrict_hasWeight (w : ℕ) (f : Alt F L n) :
    HasWeight gr w (restrictWeight gr w f) := by
  intro a v hv ha
  rw [restrict_hom gr w f a v hv, if_neg ha]

lemma restrict_id {w : ℕ} {f : Alt F L n} (hf : HasWeight gr w f) :
    restrictWeight gr w f = f := by
  apply hom_ext gr
  intro a v hv
  rw [restrict_hom gr w f a v hv]
  split
  · rfl
  · exact (hf a v hv ‹_›).symm

lemma weight_pair (a : Fin (n+2) → ℕ) (s : Fin (n+2)) (t : Fin (n+1)) :
    ∑ i, (Fin.cons (a s + a (s.succAbove t))
      (fun k => a (s.succAbove (t.succAbove k))) : Fin (n+1) → ℕ) i = ∑ i, a i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove a s,
    Fin.sum_univ_succAbove (fun i => a (s.succAbove i)) t]
  simp [add_assoc]

lemma restrict_dif (hg : IsPositiveGrading F L gr) (w : ℕ) (f : Alt F L n) :
    difC (restrictWeight gr w f) = restrictWeight gr w (difC f) := by
  cases n with
  | zero => rw [dif_zero_deg, dif_zero_deg, restrict_id gr (by intro a v hv ha; rfl)]
  | succ n =>
    apply hom_ext gr
    intro a v hv
    have hp (s : Fin (n+2)) (t : Fin (n+1)) :
        restrictWeight gr w f (Fin.cons ⁅v s, v (s.succAbove t)⁆
          (fun k => v (s.succAbove (t.succAbove k)))) =
        if ∑ i, a i = w then f (Fin.cons ⁅v s, v (s.succAbove t)⁆
          (fun k => v (s.succAbove (t.succAbove k)))) else 0 := by
      rw [restrict_hom gr w f (Fin.cons (a s + a (s.succAbove t))
        (fun k => a (s.succAbove (t.succAbove k)))) _ _, weight_pair]
      intro i
      cases i using Fin.cases
      · exact hg.2.2.2 _ _ _ (hv s) _ (hv _)
      · exact hv _
    rw [restrict_hom gr w (difC f) a v hv, difC_apply, difC_apply, raw, raw,
      coboundary, coboundary]
    by_cases e : ∑ i, a i = w <;> simp only [hp, e, if_true, if_false, ite_self, mul_zero,
      Finset.sum_const_zero]

lemma weight_dif (hg : IsPositiveGrading F L gr) {w : ℕ} {f : Alt F L n}
    (hf : HasWeight gr w f) : HasWeight gr w (difC f) := by
  have h := restrict_hasWeight gr w (difC f)
  rwa [← restrict_dif gr hg, restrict_id gr hf] at h

lemma ins_restrict {d : ℕ} {z : L} (hz : z ∈ gr d) (w : ℕ) (f : Alt F L (n+1)) :
    ins z (restrictWeight gr (w+d) f) = restrictWeight gr w (ins z f) := by
  apply hom_ext gr
  intro a v hv
  rw [ins_apply, restrict_hom gr (w+d) f (Fin.cons d a) _ _,
    restrict_hom gr w (ins z f) a v hv, ins_apply]
  · simp [Fin.sum_univ_succ, add_comm d]
  · intro i
    cases i using Fin.cases
    · exact hz
    · exact hv _

lemma zero_restrict (w : ℕ) : restrictWeight gr w (0 : Alt F L n) = 0 :=
  restrict_id gr (by intro a v hv ha; rfl)

end Weights

-- A horizontal form can be lifted through insertion by wedging with a
-- linear functional taking the value one at z.
lemma lift_ins {z : L} (hne : z ≠ 0) (f : Alt F L (n+1)) (hf : ins z f = 0) :
    ∃ g : Alt F L (n+2), ins z g = f := by
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one F hne
  refine ⟨alternatizeUncurryFin (p.smulRight f), ?_⟩
  apply AlternatingMap.ext
  intro v
  rw [ins_apply, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have htail (i : Fin (n+1)) :
      f (i.succ.removeNth (Fin.cons z v : Fin (n+2) → L)) = 0 :=
    vanishes_slot f z hf _ 0 (by simp [Fin.removeNth_apply])
  simp [LinearMap.smulRight_apply, htail, hp]

lemma koszul_exact (gr : ℕ → Submodule F L) (hk : IsKoszul F L gr)
    {w : ℕ} (hw : w ≠ n+1) (f : Alt F L (n+1)) (hf : HasWeight gr w f) (hc : difC f = 0) :
    ∃ b : Alt F L n, difC b = f := by
  have h : coboundary f = 0 := by
    funext v
    change raw f v = 0
    rw [← difC_apply, hc]
    rfl
  cases n with
  | zero =>
    have hz : f = 0 := hk 1 w hw f hf h
    exact ⟨0, (dif_zero_deg _).trans hz.symm⟩
  | succ n =>
    obtain ⟨b, hb⟩ := hk (n+2) w hw f hf h
    refine ⟨b, AlternatingMap.ext fun v => ?_⟩
    rw [difC_apply]
    exact (hb v).symm

section Components

variable (gr : ℕ → Submodule F L) [DirectSum.Decomposition gr]

lemma proj_lie (hg : IsPositiveGrading F L gr) (d : ℕ) {j : ℕ} {y : L} (hy : y ∈ gr j)
    (x : L) : proj gr (d+j) ⁅x,y⁆ = ⁅proj gr d x,y⁆ := by
  induction x using DirectSum.Decomposition.inductionOn gr with
  | zero => simp
  | @homogeneous k x =>
    have hxy := hg.2.2.2 k j x x.property y hy
    by_cases e : k = d
    · subst k
      rw [proj_same gr hxy, proj_same gr x.property]
    · rw [proj_ne gr hxy (by omega), proj_ne gr x.property e, zero_lie]
  | add x x' hx hx' => rw [add_lie, map_add, map_add, add_lie, hx, hx']

lemma proj_central (hg : IsPositiveGrading F L gr) {z : L} (hz : ∀ x : L, ⁅z,x⁆ = 0)
    (d : ℕ) (y : L) : ⁅proj gr d z,y⁆ = 0 := by
  induction y using DirectSum.Decomposition.inductionOn gr with
  | zero => exact lie_zero _
  | homogeneous y => rw [← proj_lie gr hg d y.property, hz, _root_.map_zero]
  | add a b ha hb => rw [lie_add, ha, hb, add_zero]

end Components

-- A nonzero value of an alternating form requires independent inputs.
-- At weight d*(k+1) in degree 2*k+1, at least k inputs have degree < d.
lemma count_low {d k : ℕ} (hd : 0 < d) (a : Fin (2*k+1) → ℕ)
    (ha : ∑ i, a i = d*(k+1)) :
    k ≤ (Finset.univ.filter fun i => a i < d).card := by
  let s := Finset.univ.filter fun i => a i < d
  have h : ∑ _i : Fin (2*k+1), d ≤ ∑ i, (a i + if a i < d then d else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    split <;> omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, ha, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h
  change (2*k+1)*d ≤ d*(k+1) + s.card*d at h
  rw [mul_comm d, ← add_mul] at h
  have h' := le_of_mul_le_mul_right h hd
  change k ≤ s.card
  omega

def below (gr : ℕ → Submodule F L) (d : ℕ) : Submodule F L :=
  ⨆ i : Fin d, gr i.val

lemma high_zero (gr : ℕ → Submodule F L) [DirectSum.Decomposition gr]
    (hg : IsPositiveGrading F L gr) {d k : ℕ} (hd : 0 < d)
    (hk : Module.finrank F (below gr d) < k)
    (f : Alt F L (2*k+1)) (hf : HasWeight gr (d*(k+1)) f) : f = 0 := by
  have : ∀ i : Fin d, FiniteDimensional F (gr i.val) := fun i => hg.2.2.1 _
  have : FiniteDimensional F (below gr d) := by unfold below; infer_instance
  apply hom_ext gr
  intro a v hv
  rw [AlternatingMap.zero_apply]
  by_cases ha : ∑ i, a i = d*(k+1)
  · apply f.map_linearDependent
    intro hli
    let s := Finset.univ.filter fun i => a i < d
    let b : s → below gr d := fun i =>
      ⟨v i, Submodule.mem_iSup_of_mem (p := fun j : Fin d => gr j.val)
        ⟨a i, (Finset.mem_filter.mp i.property).2⟩ (hv i)⟩
    have hb : LinearIndependent F b :=
      LinearIndependent.of_comp (below gr d).subtype
        (hli.comp (fun i : s => i.val) Subtype.val_injective)
    have hs := hb.fintype_card_le_finrank
    rw [Fintype.card_coe] at hs
    exact hk.not_ge ((count_low hd a ha).trans hs)
  · exact hf a v hv ha

-- In degree n+1 and weight w, we seek to match the contraction of f
-- by that of an exact form, provided the differential of f is horizontal.
def MatchExact (gr : ℕ → Submodule F L) (z : L) (n w : ℕ) : Prop :=
  ∀ f : Alt F L (n+1), HasWeight gr w f → ins z (difC f) = 0 →
    ∃ b : Alt F L n, ins z (difC b) = ins z f

lemma descend (gr : ℕ → Submodule F L) [DirectSum.Decomposition gr]
    (hg : IsPositiveGrading F L gr) (hk : IsKoszul F L gr) {z : L}
    (hz : ∀ x : L, ⁅z,x⁆ = 0) (hne : z ≠ 0) {d w : ℕ} (hm : z ∈ gr d)
    (hw : w+d ≠ n+1) (next : MatchExact gr z (n+2) (w+d+d)) :
    MatchExact gr z n (w+d) := by
  intro f hf h
  -- Lift the differential of f, retaining only the required weight.
  obtain ⟨g, hg'⟩ := lift_ins hne (difC f) h
  let t := restrictWeight gr (w+d+d) g
  have ht : ins z t = difC f := by
    unfold t
    rw [ins_restrict gr hm (w+d), hg', restrict_id gr (weight_dif gr hg hf)]
  have ht' : ins z (difC t) = 0 := by
    rw [ins_dif_center z hz, ht, dif_sq, neg_zero]
  -- The higher-degree assertion supplies a correction for f.
  obtain ⟨b, hb⟩ := next t (restrict_hasWeight gr _ _) ht'
  rw [ins_dif_center z hz, ht] at hb
  let c := f + ins z b
  have hc : difC c = 0 := by
    unfold c
    rw [map_add, ← hb, neg_add_cancel]
  have he : difC (restrictWeight gr (w+d) c) = 0 := by
    rw [restrict_dif gr hg, hc, zero_restrict]
  obtain ⟨a, ha⟩ := koszul_exact gr hk hw _ (restrict_hasWeight gr _ _) he
  refine ⟨a, ?_⟩
  rw [ha, ins_restrict gr hm w]
  have hic : ins z c = ins z f := by
    unfold c
    rw [map_add, ins_twice, add_zero]
  rw [hic, ← ins_restrict gr hm w, restrict_id gr hf]

lemma descend_all (gr : ℕ → Submodule F L) [DirectSum.Decomposition gr]
    (hg : IsPositiveGrading F L gr) (hk : IsKoszul F L gr) {z : L}
    (hz : ∀ x : L, ⁅z,x⁆ = 0) (hne : z ≠ 0) {d : ℕ} (hm : z ∈ gr d) (hd : 2 ≤ d) :
    MatchExact gr z 0 d := by
  have down (k : ℕ) : MatchExact gr z (2*k) (d*(k+1)) → MatchExact gr z 0 d := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      apply ih
      have hw : d*k + d ≠ 2*k+1 := by
        have := Nat.mul_le_mul_right k hd
        omega
      exact descend gr hg hk hz hne hm hw h
  let k := Module.finrank F (below gr d) + 1
  apply down k
  intro f hf _
  have hzero := high_zero gr hg (d := d) (k := k) (by omega) (Nat.lt_succ_self _) f hf
  exact ⟨0, by rw [hzero, _root_.map_zero]⟩

-- In degree one matching the contraction is impossible for a functional
-- which is nonzero on z, since the differential on constants is zero.
lemma central_high_zero (gr : ℕ → Submodule F L) [DirectSum.Decomposition gr]
    (hg : IsPositiveGrading F L gr) (hk : IsKoszul F L gr) {z : L}
    (hz : ∀ x : L, ⁅z,x⁆ = 0) {d : ℕ} (hm : z ∈ gr d) (hd : 2 ≤ d) : z = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one F hne
  let f : Alt F L 1 := AlternatingMap.ofSubsingleton F L F (0 : Fin 1) (p.comp (proj gr d))
  have hf : HasWeight gr d f := by
    intro a v hv ha
    have h : a 0 ≠ d := by simpa using ha
    change p (proj gr d (v 0)) = 0
    rw [proj_ne gr (hv 0) h, _root_.map_zero]
  have h : ins z (difC f) = 0 := by
    rw [ins_dif_center z hz, dif_zero_deg, neg_zero]
  obtain ⟨b, hb⟩ := descend_all gr hg hk hz hne hm hd f hf h
  rw [dif_zero_deg, _root_.map_zero] at hb
  have he := AlternatingMap.congr_fun hb (0 : Fin 0 → L)
  change (0 : F) = p (proj gr d z) at he
  rw [proj_same gr hm, hp] at he
  exact zero_ne_one he

theorem central_one (F L : Type) [Field F] [LieRing L] [LieAlgebra F L]
    (gr : ℕ → Submodule F L) (hg : IsPositiveGrading F L gr) (hk : IsKoszul F L gr)
    (z : L) (hz : ∀ x : L, ⁅z, x⁆ = 0) : z ∈ gr 1 := by
  classical
  let : DirectSum.Decomposition gr := hg.1.chooseDecomposition
  rw [← sum_support_decompose gr z]
  apply Submodule.sum_mem
  intro d _
  have hm : proj gr d z ∈ gr d := (decompose gr z d).property
  change proj gr d z ∈ gr 1
  by_cases h : d = 1
  · rwa [← h]
  have hzero : proj gr d z = 0 := by
    by_cases e : d = 0
    · rw [e, hg.2.1, Submodule.mem_bot] at hm
      rwa [e]
    · exact central_high_zero gr hg hk (proj_central gr hg hz d) hm (by omega)
  rw [hzero]
  exact (gr 1).zero_mem

end CenterProof

theorem OMA.solution : type_of% @OMA.S_mo_405111.main := by
  exact CenterProof.central_one
