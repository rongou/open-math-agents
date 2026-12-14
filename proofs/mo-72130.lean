import OMAStatements.S_mo_72130

open OMA.S_mo_72130 Cardinal Set
namespace OMA.P_mo_72130

universe u
variable {I L T : Type u}

structure Discrete (I : Type u) where
  val : I

structure Node (I : Type u) where
  rank : I
  bit : Bool

lemma node_ext {a b : Node I} (h : a.rank = b.rank) (k : a.bit = b.bit) : a = b := by
  cases a; cases b; simp_all

def nodeEquiv (I : Type u) : Node I ≃ I × Bool where
  toFun a := (a.rank, a.bit)
  invFun a := ⟨a.1, a.2⟩
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by rintro ⟨a,b⟩; rfl

def discEquiv (I : Type u) : Discrete I ≃ I where
  toFun := Discrete.val
  invFun := Discrete.mk
  left_inv := by rintro ⟨a⟩; rfl
  right_inv := fun _ => rfl

lemma chainWO [PartialOrder T] [LinearOrder I] [WellFoundedLT I]
    (f : T → I) (hf : StrictMono f) (s : Set T) (hs : IsChain (· ≤ ·) s) :
    IsWellOrder s (· < ·) where
  wf := (InvImage.wf (fun a : s => f a.val) wellFounded_lt).mono fun _ _ h => hf h
  trichotomous a b hab hba := by
    by_contra h
    rcases hs a.property b.property (fun e => h (Subtype.ext e)) with hh | hh
    · exact hab (lt_of_le_of_ne hh h)
    · exact hba (lt_of_le_of_ne hh (Ne.symm h))

lemma boundBranches (κ : Cardinal.{u}) (T : Type u) [PartialOrder T]
    (ht : IsOrderTree T) (hm : Cardinal.mk T = κ) (h : Ordinal.{u}) :
    Cardinal.mk (BranchesOfHeight T h) ≤ dedStar κ := by
  apply le_csSup
  · use 2 ^ κ
    rintro μ ⟨A, _, _, ha, o, rfl⟩
    exact (mk_subtype_le _).trans_eq (by rw [mk_set, ha])
  · exact ⟨T, inferInstance, ht, hm, h, rfl⟩

lemma baseBound (κ : Cardinal.{u}) : κ ≤ dedStar κ := by
  let T := Discrete κ.ord.ToType
  letI : PartialOrder T :=
    { le := Eq
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ => Eq.trans
      le_antisymm := fun _ _ h _ => h }
  have hempty (t : T) : IsEmpty (Iio t) := ⟨fun a => by
    have h : a.val < t := a.property
    have e : a.val = t := (le_of_lt h : a.val ≤ t)
    exact h.ne e⟩
  have ht : IsOrderTree T := fun t => by
    letI := hempty t
    exact { wf := ⟨fun a => isEmptyElim a⟩
            trichotomous := fun a => isEmptyElim a }
  have hc (t : T) : IsMaxChain (· ≤ ·) ({t} : Set T) := by
    refine ⟨IsChain.singleton, fun s hs hsub => Subset.antisymm hsub ?_⟩
    intro a ha
    by_contra hn
    have hne : a ≠ t := by simpa using hn
    rcases hs ha (hsub (mem_singleton t)) hne with h | h
    · exact hne h
    · exact hne h.symm
  let g (t : T) : BranchesOfHeight T 1 := by
    letI : IsWellOrder ({t} : Set T) (· < ·) :=
      { wf := ⟨fun a => ⟨a, fun b h => (h.ne (Subsingleton.elim b a)).elim⟩⟩
        trichotomous := fun a b _ _ => Subsingleton.elim a b }
    exact ⟨{t}, hc t, inferInstance, Ordinal.type_eq_one_of_unique _⟩
  have hg : Function.Injective g := by
    intro a b h
    simpa [g] using congrArg Subtype.val h
  have hm : Cardinal.mk T = κ := (mk_congr (discEquiv _)).trans (mk_ord_toType κ)
  calc
    κ = Cardinal.mk T := hm.symm
    _ ≤ Cardinal.mk (BranchesOfHeight T 1) := mk_le_of_injective hg
    _ ≤ dedStar κ := boundBranches κ T ht hm 1

variable [LinearOrder I] [LinearOrder L]

def pat (p : I → L) (a : Node I) (j : I) : Prop :=
  if j = a.rank then a.bit = true else p j < p a.rank

def tree (p : I → L) : PartialOrder (Node I) where
  le a b := a.rank ≤ b.rank ∧ ∀ j ≤ a.rank, pat p a j ↔ pat p b j
  le_refl a := ⟨le_rfl, fun _ _ => Iff.rfl⟩
  le_trans a b c h k := ⟨h.1.trans k.1, fun j hj => (h.2 j hj).trans (k.2 j (hj.trans h.1))⟩
  le_antisymm a b h k := by
    have e : a.rank = b.rank := le_antisymm h.1 k.1
    have z := h.2 a.rank le_rfl
    simp [pat, e] at z
    exact node_ext e z

end OMA.P_mo_72130

open OMA.P_mo_72130

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_72130.main := by
  classical
  intro κ hκ
  apply not_lt_of_ge
  apply csSup_le'
  rintro μ ⟨L, _, _, _, D, hD, hcard, rfl⟩
  let I := κ.ord.ToType
  let e : I ≃ D := Classical.choice (Cardinal.eq.mp ((mk_ord_toType κ).trans hcard.symm))
  let p : I → L := fun i => (e i).val
  let T := Node I
  letI : PartialOrder T := tree p
  have hm : Cardinal.mk T = κ := by
    rw [show Cardinal.mk T = Cardinal.mk (I × Bool) from mk_congr (nodeEquiv I)]
    simp only [mk_prod, I, mk_ord_toType, mk_bool, lift_uzero, lift_ofNat]
    exact mul_eq_left hκ (ofNat_le_aleph0.trans hκ) (by simp)
  have hr : StrictMono (Node.rank : T → I) := by
    intro a b h
    have hab : a.rank ≤ b.rank ∧ ∀ j ≤ a.rank, pat p a j ↔ pat p b j := h.le
    refine lt_of_le_of_ne hab.1 fun ee => h.ne ?_
    have z := hab.2 a.rank le_rfl
    simp [pat, ee] at z
    exact node_ext ee z
  have ht : IsOrderTree T := fun t => chainWO Node.rank hr _ (by
    intro a ha b hb hn
    have hat : a ≤ t := le_of_lt (show a < t from ha)
    have hbt : b ≤ t := le_of_lt (show b < t from hb)
    rcases le_total a.rank b.rank with hab | hba
    · exact Or.inl ⟨hab, fun j hj => (hat.2 j hj).trans
        ((hbt.2 j (hj.trans hab)).symm)⟩
    · exact Or.inr ⟨hba, fun j hj => (hbt.2 j hj).trans
        ((hat.2 j (hj.trans hba)).symm)⟩)
  let C (x : L) : Set T := {a | ∀ j ≤ a.rank, pat p a j ↔ p j < x}
  have hc (x : L) : IsChain (· ≤ ·) (C x) := by
    intro a ha b hb hn
    rcases le_total a.rank b.rank with hab | hba
    · exact Or.inl ⟨hab, fun j hj => (ha j hj).trans (hb j (hj.trans hab)).symm⟩
    · exact Or.inr ⟨hba, fun j hj => (hb j hj).trans (ha j (hj.trans hba)).symm⟩
  choose M hM hCM using fun x => (hc x).exists_maxChain
  let wo (x : L) := chainWO Node.rank hr (M x) (hM x).isChain
  let H (x : L) := @Ordinal.type (M x) (· < ·) (wo x)
  have hH (x : L) : H x ≤ κ.ord := by
    letI := wo x
    have h := (RelEmbedding.ofMonotone (fun a : M x => a.val.rank) (fun _ _ h => hr h)).ordinal_type_le
    simpa [H, I, Ordinal.type_toType] using h
  let J := (κ.ord + 1).ToType
  let F (i : J) := BranchesOfHeight T i.toOrd.val
  let j (x : L) : J := Ordinal.ToType.mk ⟨H x, (hH x).trans_lt (lt_add_one _)⟩
  have hj (x : L) : (j x).toOrd.val = H x := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
  let B (x : L) : Sigma F := ⟨j x, ⟨M x, hM x, wo x, (hj x).symm⟩⟩
  let flag (x : L) : Bool := decide (∃ z < x, ∀ i, p i < z ↔ p i < x)
  let f (x : L) := (B x, flag x)
  have sep (x y : L) (hxy : x < y) (hf : f x = f y) : False := by
    have hmxy : M x = M y := congrArg (fun a : Sigma F × Bool => a.1.2.val) hf
    by_cases h : ∃ i, x ≤ p i ∧ p i < y
    · obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i : I | x ≤ p i ∧ p i < y} h
      have ha : (Node.mk i false) ∈ C x := by
        intro k hk
        rcases lt_or_eq_of_le hk with hki | rfl
        · have hn := fun hh => hmin k hh hki
          simp only [pat, if_neg hki.ne]
          change ¬ (x ≤ p k ∧ p k < y) at hn
          change p k < p i ↔ p k < x
          constructor
          · intro hki'
            by_contra hn'
            exact hn ⟨le_of_not_gt hn', hki'.trans hi.2⟩
          · exact fun h => h.trans_le hi.1
        · simp [pat, not_lt.mpr hi.1]
      have hb : (Node.mk i true) ∈ C y := by
        intro k hk
        rcases lt_or_eq_of_le hk with hki | rfl
        · have hn := fun hh => hmin k hh hki
          simp only [pat, if_neg hki.ne]
          change ¬ (x ≤ p k ∧ p k < y) at hn
          change p k < p i ↔ p k < y
          constructor
          · exact fun h => h.trans hi.2
          · intro hky
            by_contra hn'
            exact hn ⟨hi.1.trans (le_of_not_gt hn'), hky⟩
        · simp [pat, hi.2]
      have hh := (hM y).isChain (hmxy ▸ hCM x ha) (hCM y hb) (by intro he; cases he)
      rcases hh with hh | hh
      · have hh' := hh.2 i le_rfl
        simp [pat] at hh'
      · have hh' := hh.2 i le_rfl
        simp [pat] at hh'
    · have he (i : I) : p i < x ↔ p i < y := by
        constructor
        · exact fun hi => hi.trans hxy
        · intro hi
          by_contra hn
          exact h ⟨i, le_of_not_gt hn, hi⟩
      have hy : flag y = true := by simp [flag]; exact ⟨x, hxy, he⟩
      have hx : flag x = true := (congrArg Prod.snd hf).trans hy
      obtain ⟨z, hz, hze⟩ : ∃ z < x, ∀ i, p i < z ↔ p i < x := by simpa [flag] using hx
      obtain ⟨d, hd, hdz, hdy⟩ := hD.exists_mem_open isOpen_Ioo ⟨x, hz, hxy⟩
      let i := e.symm ⟨d, hd⟩
      have hp : p i = d := congrArg Subtype.val (e.apply_symm_apply ⟨d, hd⟩)
      have h1 := hze i
      have h2 := he i
      rw [hp] at h1 h2
      exact (not_lt_of_ge hdz.le) (h1.mpr (h2.mpr hdy))
  have hinj : Function.Injective f := by
    intro x y he
    rcases lt_trichotomy x y with h | h | h
    · exact (sep x y h he).elim
    · exact h
    · exact (sep y x h he.symm).elim
  have hbase := baseBound κ
  have hInf := hκ.trans hbase
  have hJ : Cardinal.mk J = κ := by
    simp [J, Ordinal.card_add_one, add_eq_left hκ (one_le_aleph0.trans hκ)]
  have hSig : Cardinal.mk (Sigma F) ≤ dedStar κ := by
    rw [mk_sigma]
    apply (sum_le_mk_mul_iSup _).trans
    apply mul_le_of_le hInf (hJ.le.trans hbase)
    letI : Nonempty J := ⟨Ordinal.ToType.mk ⟨κ.ord, by change κ.ord < κ.ord + 1; exact lt_add_one κ.ord⟩⟩
    exact ciSup_le (fun i => boundBranches κ T ht hm _)
  apply (mk_le_of_injective hinj).trans
  rw [mk_prod, lift_uzero, mk_bool, lift_ofNat]
  exact mul_le_of_le hInf hSig (ofNat_le_aleph0.trans hInf)
