import OMAStatements.S_mo_428694

open Set Filter Topology
open OMA.S_mo_428694

namespace OMA.Counter428694

abbrev R := OnePoint ℕ
abbrev G := (d : ℕ) → ℕ → ZMod (d + 2)
abbrev Ambient := R × R × G × Bool
abbrev row (n : ℕ) : R := (n : OnePoint ℕ)

def pulse (n : ℕ) : G := fun _ j => if j = n then 1 else 0

def stripe (n : ℕ) (g : G) : Prop :=
  ∀ d ≤ n, ∀ j ≤ n, g d j = pulse n d j

def hit (n : ℕ) (r s : R) (g : G) : Prop :=
  r = row n ∧ s = row n ∧ stripe n g

noncomputable def flag (r s : R) (g : G) : Bool := by
  classical
  exact if ∃ n, hit n r s g then true else false

noncomputable def graph (r s : R) (g : G) : Ambient := (r, s, g, flag r s g)
def carrier : Set Ambient := {p | ∃ r s g, graph r s g = p}

abbrev S := ↥(closure carrier)

instance : CompactSpace S := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

noncomputable def pack (r s : R) (g : G) : S :=
  ⟨graph r s g, subset_closure ⟨r,s,g,rfl⟩⟩

instance : Nonempty S := ⟨pack OnePoint.infty OnePoint.infty 0⟩

abbrev L (x : S) : R := x.val.1
abbrev Y (x : S) : R := x.val.2.1
abbrev M (x : S) : G := x.val.2.2.1

noncomputable instance : Semigroup S where
  mul x y := pack (L x) (Y y) (M x + M y)
  mul_assoc x y z := by
    change pack (L x) (Y z) ((M x + M y) + M z) = pack (L x) (Y z) (M x + (M y + M z))
    rw [add_assoc]

@[simp] lemma mulL (x y : S) : L (x * y) = L x := rfl
@[simp] lemma mulY (x y : S) : Y (x * y) = Y y := rfl
@[simp] lemma mulM (x y : S) : M (x * y) = M x + M y := rfl

lemma contL : Continuous L := continuous_subtype_val.fst
lemma contY : Continuous Y := continuous_subtype_val.snd.fst
lemma contM : Continuous M := continuous_subtype_val.snd.snd.fst

lemma open_row (n : ℕ) : IsOpen ({row n} : Set R) := by
  simpa only [Set.image_singleton] using
    (OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({n} : Set ℕ)))

lemma clopen_stripe (n : ℕ) : IsClopen {g : G | stripe n g} := by
  have aux : {g : G | stripe n g} = ⋂ (d : Fin (n+1)) (j : Fin (n+1)),
      (fun g : G => g d j) ⁻¹' {pulse n d j} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff, stripe]
    exact ⟨fun h d j => h d (Nat.le_of_lt_succ d.isLt) j (Nat.le_of_lt_succ j.isLt),
      fun h d hd j hj => h ⟨d, Nat.lt_succ_of_le hd⟩ ⟨j, Nat.lt_succ_of_le hj⟩⟩
  rw [aux]
  constructor
  · exact isClosed_iInter fun d => isClosed_iInter fun j =>
      isClosed_singleton.preimage ((continuous_apply j.val).comp (continuous_apply d.val))
  · exact isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun j =>
      (isOpen_discrete _).preimage ((continuous_apply j.val).comp (continuous_apply d.val))

lemma cont_pack {r s : S → R} {g : S → G}
    (hr : Continuous r) (hs : Continuous s) (hg : Continuous g)
    {b : ℕ} (hb : ∀ x n, hit n (r x) (s x) (g x) → n ≤ b) :
    Continuous fun x => pack (r x) (s x) (g x) := by
  classical
  let U : Set S := ⋃ n : Fin (b+1), {x | hit n (r x) (s x) (g x)}
  have hU₀ (n : ℕ) : IsClopen {x | hit n (r x) (s x) (g x)} := by
    have hn : IsClopen ({row n} : Set R) := ⟨isClosed_singleton, open_row n⟩
    exact (hn.preimage hr).inter ((hn.preimage hs).inter ((clopen_stripe n).preimage hg))
  have hU : IsClopen U := ⟨isClosed_iUnion_of_finite fun n => (hU₀ n).1,
    isOpen_iUnion fun n => (hU₀ n).2⟩
  have hflag : (fun x => flag (r x) (s x) (g x)) = U.boolIndicator := by
    funext x
    have hx : (∃ n, hit n (r x) (s x) (g x)) ↔ x ∈ U := by
      simp only [U, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨n,h⟩ => ⟨⟨n,Nat.lt_succ_of_le (hb x n h)⟩,h⟩,
        fun ⟨n,h⟩ => ⟨n,h⟩⟩
    simp [flag, Set.boolIndicator, hx]
  have hf : Continuous (fun x => flag (r x) (s x) (g x)) := by
    rw [hflag]
    exact (continuous_boolIndicator_iff_isClopen U).mpr hU
  exact (hr.prodMk (hs.prodMk (hg.prodMk hf))).subtype_mk _

lemma left_bound (r : R) : ∃ b : ℕ, ∀ n, r = row n → n ≤ b := by
  by_cases h : ∃ n, r = row n
  · obtain ⟨n, rfl⟩ := h
    exact ⟨n, fun k hk => (OnePoint.coe_injective hk).ge⟩
  · exact ⟨0, fun n hn => (h ⟨n, hn⟩).elim⟩

lemma cont_mul_left (a : S) : Continuous fun x : S => a * x := by
  obtain ⟨b,hb⟩ := left_bound (L a)
  exact cont_pack continuous_const contY (continuous_const.add contM) (b := b)
    fun _ n hn => hb n hn.1

lemma cont_mul_right (a : S) : Continuous fun x : S => x * a := by
  obtain ⟨b,hb⟩ := left_bound (Y a)
  exact cont_pack contL continuous_const (contM.add continuous_const) (b := b)
    fun _ n hn => hb n hn.2.1

lemma affine_bound (k : ℕ) (c : G) :
    ∃ b : ℕ, ∀ n (g : G), stripe n ((k+2) • g + c) → n ≤ b := by
  have coord (g : G) (j : ℕ) : ((k+2) • g + c) k j = c k j := by
    change (k+2) • (g k j) + c k j = c k j
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]
  by_cases h : ∃ n, k ≤ n ∧ ∃ g : G, stripe n ((k+2) • g + c)
  · obtain ⟨n, hkn, g, hg⟩ := h
    refine ⟨n, fun t f hf => le_of_not_gt fun hnt => ?_⟩
    have hn := hg k hkn n le_rfl
    have ht := hf k (hkn.trans hnt.le) n hnt.le
    rw [coord] at hn ht
    simp only [pulse] at hn
    simp only [pulse, if_neg (ne_of_lt hnt)] at ht
    have he : (1 : ZMod (k+2)) = 0 := hn.symm.trans ht
    have hv := congrArg ZMod.val he
    simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < k+2 by omega)] at hv
  · exact ⟨k, fun n g hg => le_of_not_gt fun hkn => h ⟨n,hkn.le,g,hg⟩⟩

def coeff (a : Option S) : G := a.elim 0 M

lemma startM (a : Option S) (x : S) : M (mulOptLeft a x) = coeff a + M x := by
  cases a <;> simp [mulOptLeft, coeff]

lemma finishM (a : Option S) (x : S) : M (mulOptRight x a) = M x + coeff a := by
  cases a <;> simp [mulOptRight, coeff]

lemma wordM (a b : Option S) (as : List (Option S)) (x : S) :
    M (polyMap a b as x) = (as.length+1) • M x + (coeff a + coeff b + (as.map coeff).sum) := by
  induction as generalizing a b with
  | nil =>
    simp only [polyMap, finishM, startM, List.length_nil, zero_add, one_nsmul,
      List.map_nil, List.sum_nil, add_zero]
    ac_rfl
  | cons t ts ih =>
    rw [polyMap, ih]
    change (ts.length+1) • M x +
      (M (mulOptRight (mulOptLeft a x) b) + coeff t + (ts.map coeff).sum) =
      (ts.length+1+1) • M x + (coeff a + coeff b + (coeff t + (ts.map coeff).sum))
    simp only [finishM, startM, add_nsmul, one_nsmul]
    ac_rfl

lemma finishL (x : S) (a : Option S) : L (mulOptRight x a) = L x := by
  cases a <;> rfl

lemma wordL (a b : Option S) (as : List (Option S)) (x : S) :
    L (polyMap a b as x) = L (mulOptLeft a x) := by
  induction as generalizing a b with
  | nil => exact finishL _ _
  | cons t ts ih =>
    rw [polyMap, ih]
    exact finishL _ _

def lastOpt (b : Option S) : List (Option S) → Option S
  | [] => b
  | t :: ts => lastOpt t ts

lemma wordY (a b : Option S) (as : List (Option S)) (x : S) :
    Y (polyMap a b as x) = Y (mulOptRight x (lastOpt b as)) := by
  induction as generalizing a b with
  | nil => cases a <;> cases b <;> rfl
  | cons t ts ih => rw [polyMap, ih, lastOpt]

lemma reconstruct (p x : S) (b : Option S) (as : List (Option S)) :
    polyMap (some p) b as x =
      pack (L (polyMap (some p) b as x)) (Y (polyMap (some p) b as x))
        (M (polyMap (some p) b as x)) := by
  induction as generalizing p b with
  | nil => cases b <;> rfl
  | cons t ts ih => rw [polyMap]; exact ih _ _

lemma poly : IsPolytopologicalSemigroup S := by
  intro a b as
  cases as with
  | nil =>
    have ha : Continuous (mulOptLeft a) := by
      cases a
      · exact continuous_id
      · exact cont_mul_left _
    have hb : Continuous (fun x : S => mulOptRight x b) := by
      cases b
      · exact continuous_id
      · exact cont_mul_right _
    exact hb.comp ha
  | cons t ts =>
    have hl : Continuous (fun x => L (polyMap a b (t :: ts) x)) := by
      simp only [wordL]
      cases a
      · exact contL
      · exact continuous_const
    have hy : Continuous (fun x => Y (polyMap a b (t :: ts) x)) := by
      simp only [wordY]
      cases lastOpt b (t :: ts)
      · exact contY
      · exact continuous_const
    let c : G := coeff a + coeff b + ((t :: ts).map coeff).sum
    have hc (x : S) : M (polyMap a b (t :: ts) x) = (ts.length+2) • M x + c :=
      wordM a b (t :: ts) x
    have hm : Continuous (fun x => M (polyMap a b (t :: ts) x)) := by
      simp only [hc]
      exact (contM.fun_nsmul (ts.length+2)).add continuous_const
    obtain ⟨bound,hbound⟩ := affine_bound ts.length c
    have hp := cont_pack hl hy hm (b := bound) (fun x n h => by
      apply hbound n (M x)
      rw [← hc x]
      exact h.2.2)
    convert hp using 1
    funext x
    rw [polyMap]
    exact reconstruct _ _ _ _

def K : Set S := {x | ∃ r s g, pack r s g = x}

lemma least_K : IsMinimalIdeal K := by
  constructor
  · refine ⟨⟨pack (row 0) (row 0) 0, row 0, row 0, 0, rfl⟩, fun x _ y => ?_⟩
    exact ⟨⟨L x,Y y,M x + M y,rfl⟩,⟨L y,Y x,M y + M x,rfl⟩⟩
  · intro J hJ x hx
    obtain ⟨r,s,g,rfl⟩ := hx
    obtain ⟨y,hy⟩ := hJ.1
    let p := pack r (row 0) (g - M y)
    let q := pack (row 0) s 0
    have hmem := (hJ.2 (p*y) (hJ.2 y hy p).2 q).1
    have he : (p*y)*q = pack r s g := by
      change pack r s (g - M y + M y + 0) = pack r s g
      simp
    exact he ▸ hmem

lemma image_K : (Subtype.val : S → Ambient) '' K = carrier := by
  ext p
  constructor
  · rintro ⟨x, ⟨r,s,g,rfl⟩, rfl⟩
    exact ⟨r,s,g,rfl⟩
  · rintro ⟨r,s,g,rfl⟩
    exact ⟨pack r s g, ⟨r,s,g,rfl⟩, rfl⟩

lemma row_lim : Tendsto row atTop (𝓝 OnePoint.infty) := by
  have h := (OnePoint.tendsto_coe_infty (X := ℕ))
  rwa [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h

lemma pulse_lim : Tendsto pulse atTop (𝓝 (0 : G)) := by
  apply tendsto_pi_nhds.mpr
  intro d
  apply tendsto_pi_nhds.mpr
  intro j
  have h : ∀ᶠ n : ℕ in atTop, (0 : ZMod (d+2)) = pulse n d j := by
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [pulse, ne_of_lt hn]
  exact tendsto_const_nhds.congr' h

lemma not_closed_carrier : ¬ IsClosed carrier := by
  intro h
  let f : ℕ → Ambient := fun n => (row n, row n, pulse n, true)
  have hf (n : ℕ) : f n ∈ carrier := by
    refine ⟨row n, row n, pulse n, ?_⟩
    have hn : ∃ k, hit k (row n) (row n) (pulse n) := ⟨n,rfl,rfl,fun _ _ _ _ => rfl⟩
    simp [graph, f, flag, hn]
  have hl : Tendsto f atTop (𝓝 ((OnePoint.infty, OnePoint.infty, 0, true) : Ambient)) :=
    row_lim.prodMk_nhds (row_lim.prodMk_nhds (pulse_lim.prodMk_nhds tendsto_const_nhds))
  obtain ⟨r,s,g,he⟩ := h.mem_of_tendsto hl (Eventually.of_forall hf)
  have hr : r = OnePoint.infty := congrArg Prod.fst he
  subst r
  have hnot : ¬ ∃ n, hit n OnePoint.infty s g := fun ⟨n, hn⟩ => OnePoint.infty_ne_coe n hn.1
  have hb : flag OnePoint.infty s g = true := congrArg (fun p : Ambient => p.2.2.2) he
  simp [flag, hnot] at hb

lemma not_closed_K : ¬ IsClosed K := by
  intro h
  have hc := (h.isCompact.image (continuous_subtype_val (p := (· ∈ closure carrier)))).isClosed
  exact not_closed_carrier (image_K ▸ hc)

end OMA.Counter428694

open OMA.Counter428694

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428694.main) := by
  intro h
  exact not_closed_K (h S poly K least_K)
