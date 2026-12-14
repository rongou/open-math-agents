import OMAStatements.S_mo_515303

open FirstOrder OMA.S_mo_515303
namespace ChainModel
abbrev Z := ZFSet.{0}

-- Use separate tags for the integer chain and for the sets built over it.
noncomputable def atom (i : ℤ) : Z := ZFSet.pair ∅ (Ordinal.toZFSet (Encodable.encode i : ℕ))
noncomputable def node (s : Z) : Z := ZFSet.pair {∅} s

lemma atom_inj : Function.Injective atom := by
  intro i j h
  apply Encodable.encode_injective
  exact Nat.cast_injective (Ordinal.toZFSet_injective (ZFSet.pair_inj.mp h).2)

lemma node_inj : Function.Injective node := fun _ _ h => (ZFSet.pair_inj.mp h).2

lemma node_ne_atom (a : Z) (i : ℤ) : node a ≠ atom i := by
  intro h
  have h' : ({∅} : Z) = ∅ := (ZFSet.pair_inj.mp h).1
  have h'' : (∅ : Z) ∈ ({∅} : Z) := by simp
  rw [h'] at h''
  simp at h''

-- A singleton whose element is a chain point is already the next chain point.
noncomputable def pack (s : Z) : Z := by
  classical
  exact if h : ∃ i, s = {atom i} then atom (Classical.choose h + 1) else node s

lemma pack_single (i : ℤ) : pack {atom i} = atom (i + 1) := by
  classical
  have h : ∃ j, ({atom i} : Z) = {atom j} := ⟨i, rfl⟩
  have e : i = Classical.choose h := atom_inj (by simpa using Classical.choose_spec h)
  rw [pack, dif_pos h, ← e]

lemma pack_eq_atom {s : Z} {i : ℤ} : pack s = atom i ↔ s = {atom (i - 1)} := by
  classical
  constructor
  · intro h
    by_cases hs : ∃ j, s = {atom j}
    · obtain ⟨j, rfl⟩ := hs
      rw [pack_single] at h
      rw [← atom_inj h]
      congr 2
      omega
    · rw [pack, dif_neg hs] at h
      exact (node_ne_atom s i h).elim
  · intro h
    rw [h, pack_single, sub_add_cancel]

lemma pack_inj : Function.Injective pack := by
  classical
  intro a b e
  by_cases ha : ∃ i, a = {atom i}
  · obtain ⟨i, rfl⟩ := ha
    rw [pack_single] at e
    simpa using (pack_eq_atom.mp e.symm).symm
  by_cases hb : ∃ i, b = {atom i}
  · obtain ⟨i, rfl⟩ := hb
    rw [pack_single] at e
    simpa using pack_eq_atom.mp e
  · rw [pack, dif_neg ha, pack, dif_neg hb] at e
    exact node_inj e

noncomputable def kids (x : Z) : Z := Function.invFun pack x
@[simp] lemma kids_pack (s : Z) : kids (pack s) = s := Function.leftInverse_invFun pack_inj s
@[simp] lemma kids_atom (i : ℤ) : kids (atom i) = {atom (i - 1)} := by
  rw [← pack_eq_atom.mpr (rfl : ({atom (i - 1)} : Z) = _), kids_pack]

noncomputable def img (f : Z → Z) (a : Z) : Z :=
  ZFSet.range (fun x : {x : Z // x ∈ a} => f x.val)

@[simp] lemma mem_img {f : Z → Z} {a z : Z} :
    z ∈ img f a ↔ ∃ x ∈ a, f x = z := by
  rw [img, ZFSet.mem_range]
  exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩, fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

lemma img_congr {f g : Z → Z} {a : Z} (h : ∀ x ∈ a, f x = g x) : img f a = img g a := by
  ext x
  simp only [mem_img]
  exact ⟨fun ⟨y,hy,e⟩ => ⟨y,hy,(h y hy).symm.trans e⟩,
    fun ⟨y,hy,e⟩ => ⟨y,hy,(h y hy).trans e⟩⟩

@[simp] lemma img_single (f : Z → Z) (x : Z) : img f {x} = {f x} := by
  ext y
  simp [eq_comm]

noncomputable def layer (D : Z) : ℕ → Z
  | 0 => D
  | n + 1 => layer D n ∪ img pack (layer D n).powerset

lemma layer_step (D : Z) (n : ℕ) : layer D n ⊆ layer D (n+1) := by
  intro x hx
  exact ZFSet.mem_union.mpr (Or.inl hx)

lemma layer_mono (D : Z) {m n : ℕ} (h : m ≤ n) : layer D m ⊆ layer D n := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => layer_step D _ (ih hx)

lemma pack_layer {D s : Z} {n : ℕ} (h : s ⊆ layer D n) : pack s ∈ layer D (n+1) :=
  ZFSet.mem_union.mpr (Or.inr (mem_img.mpr ⟨s, ZFSet.mem_powerset.mpr h, rfl⟩))

lemma layer_ind {D : Z} {P : Z → Prop} (hD : ∀ x ∈ D, P x)
    (hP : ∀ (n : ℕ) (s : Z), s ⊆ layer D n → (∀ y ∈ layer D n, P y) → P (pack s)) :
    ∀ n x, x ∈ layer D n → P x := by
  intro n
  induction n with
  | zero => exact hD
  | succ n ih =>
    intro x hx
    change x ∈ layer D n ∪ img pack (layer D n).powerset at hx
    rcases ZFSet.mem_union.mp hx with hx | hx
    · exact ih x hx
    obtain ⟨s, hs, rfl⟩ := mem_img.mp hx
    exact hP n s (ZFSet.mem_powerset.mp hs) ih

-- The middle floor contains every finite ordinal code; the upper tower collects them.
noncomputable def tower (D : Z) : Z := ZFSet.iUnion (layer D)
noncomputable def seeds : Z := ZFSet.range atom
noncomputable def floor : Z := tower seeds
noncomputable def room : Z := tower floor
abbrev U : Type := Shrink.{0} ({x : Z // x ∈ room})

lemma mem_tower {D x : Z} : x ∈ tower D ↔ ∃ n, x ∈ layer D n := ZFSet.mem_iUnion

lemma into_tower {D x : Z} (hx : x ∈ D) : x ∈ tower D := mem_tower.mpr ⟨0,hx⟩

lemma tower_ind {D : Z} {P : Z → Prop} (hD : ∀ x ∈ D, P x)
    (hP : ∀ s : Z, (∀ y ∈ s, P y) → P (pack s)) : ∀ x ∈ tower D, P x := by
  intro x hx
  obtain ⟨n,hn⟩ := mem_tower.mp hx
  exact layer_ind hD (fun _ s hs ih => hP s (fun y hy => ih y (hs hy))) n x hn

lemma seeds_atom (i : ℤ) : atom i ∈ seeds := ZFSet.mem_range_self i
lemma room_atom (i : ℤ) : atom i ∈ room := into_tower (into_tower (seeds_atom i))

lemma rep {x : Z} (hx : x ∈ room) : pack (kids x) = x := by
  have step : ∀ s : Z, (∀ y ∈ s, pack (kids y) = y) → pack (kids (pack s)) = pack s := by
    intros; rw [kids_pack]
  refine tower_ind (tower_ind ?_ step) step x hx
  intro a ha
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
  exact pack_eq_atom.mpr (kids_atom i)

lemma layer_down {D : Z} (hD : ∀ x ∈ D, kids x ⊆ D) :
    ∀ n x, x ∈ layer D n → kids x ⊆ layer D n := by
  intro n
  induction n with
  | zero => exact hD
  | succ n ih =>
    intro x hx
    change x ∈ layer D n ∪ img pack (layer D n).powerset at hx
    have hs' : kids x ⊆ layer D n := by
      rcases ZFSet.mem_union.mp hx with hx | hx
      · exact ih x hx
      obtain ⟨s,hs,rfl⟩ := mem_img.mp hx
      simpa using ZFSet.mem_powerset.mp hs
    exact fun _ hy => layer_step D n (hs' hy)

lemma tower_down {D : Z} (hD : ∀ x ∈ D, kids x ⊆ D) : ∀ x ∈ tower D, kids x ⊆ tower D := by
  intro x hx y hy
  obtain ⟨n,hn⟩ := mem_tower.mp hx
  exact mem_tower.mpr ⟨n,layer_down hD n x hn hy⟩

lemma down_floor : ∀ x ∈ floor, kids x ⊆ floor := by
  apply tower_down
  intro x hx y hy
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
  rw [kids_atom, ZFSet.mem_singleton] at hy
  exact hy ▸ seeds_atom (i-1)

lemma down_room : ∀ x ∈ room, kids x ⊆ room := tower_down down_floor

lemma pack_room {s : Z} {n : ℕ} (h : s ⊆ layer floor n) : pack s ∈ room :=
  mem_tower.mpr ⟨n+1,pack_layer h⟩

lemma rank_node {s y : Z} (hy : y ∈ s) : y.rank < (node s).rank := by
  have h₁ : s ∈ ({({∅} : Z), s} : Z) := by simp
  have h₂ : ({({∅} : Z), s} : Z) ∈ node s := by simp [node, ZFSet.pair]
  exact (ZFSet.rank_lt_of_mem hy).trans ((ZFSet.rank_lt_of_mem h₁).trans (ZFSet.rank_lt_of_mem h₂))

-- Extend integer translation recursively, stopping at the tagged chain points.
noncomputable def shiftStep (k : ℤ) (x : Z) (rec : ∀ y : Z, y.rank < x.rank → Z) : Z := by
  classical
  exact if h : ∃ i, x = atom i then atom (Classical.choose h + k)
    else pack (img (fun y => if h : y.rank < x.rank then rec y h else y) (kids x))

noncomputable def shift (k : ℤ) (x : Z) : Z :=
  (InvImage.wf ZFSet.rank Ordinal.lt_wf).fix (shiftStep k) x

lemma shift_unfold (k : ℤ) (x : Z) : shift k x = shiftStep k x (fun y _ => shift k y) := by
  apply WellFounded.fix_eq

@[simp] lemma shift_atom (k i : ℤ) : shift k (atom i) = atom (i + k) := by
  classical
  have h : ∃ j, atom i = atom j := ⟨i,rfl⟩
  have e := atom_inj (Classical.choose_spec h)
  rw [shift_unfold, shiftStep, dif_pos h, ← e]

lemma shift_pack (k : ℤ) (s : Z) : shift k (pack s) = pack (img (shift k) s) := by
  classical
  by_cases hs : ∃ i, s = {atom i}
  · obtain ⟨i,rfl⟩ := hs
    simp only [pack_single, shift_atom, img_single]
    congr 1
    omega
  have he : pack s = node s := by rw [pack, dif_neg hs]
  have h : ¬ ∃ i, pack s = atom i := by
    rintro ⟨i,hi⟩
    rw [he] at hi
    exact node_ne_atom s i hi
  rw [shift_unfold, shiftStep, dif_neg h, kids_pack]
  congr 1
  apply img_congr
  intro y hy
  rw [dif_pos (show y.rank < (pack s).rank by rw [he]; exact rank_node hy)]

lemma shift_mem_tower (k : ℤ) {D : Z} (hD : ∀ x ∈ D, shift k x ∈ D) :
    ∀ x ∈ tower D, shift k x ∈ tower D := by
  have hL : ∀ n x, x ∈ layer D n → shift k x ∈ layer D n := by
    intro n
    induction n with
    | zero => exact hD
    | succ n ih =>
      intro x hx
      change x ∈ layer D n ∪ img pack (layer D n).powerset at hx
      rcases ZFSet.mem_union.mp hx with hx | hx
      · exact layer_step D n (ih x hx)
      obtain ⟨s,hs,rfl⟩ := mem_img.mp hx
      rw [shift_pack]
      apply pack_layer
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_img.mp hy
      exact ih z (ZFSet.mem_powerset.mp hs hz)
  intro x hx
  obtain ⟨n,hn⟩ := mem_tower.mp hx
  exact mem_tower.mpr ⟨n,hL n x hn⟩

lemma shift_mem (k : ℤ) {x : Z} (hx : x ∈ room) : shift k x ∈ room := by
  apply shift_mem_tower k (shift_mem_tower k ?_) x hx
  intro a ha
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
  simpa using seeds_atom (i+k)

lemma shift_inv (k : ℤ) {x : Z} (hx : x ∈ room) : shift (-k) (shift k x) = x := by
  have step : ∀ s : Z, (∀ y ∈ s, shift (-k) (shift k y) = y) →
      shift (-k) (shift k (pack s)) = pack s := by
    intro s hs
    rw [shift_pack, shift_pack]
    congr 1
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_img.mp ha
      obtain ⟨c,hc,rfl⟩ := mem_img.mp hb
      rwa [hs c hc]
    · intro ha
      exact mem_img.mpr ⟨shift k a, mem_img.mpr ⟨a,ha,rfl⟩,hs a ha⟩
  refine tower_ind (tower_ind ?_ step) step x hx
  intro a ha
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
  simp

noncomputable def val (x : U) : Z := ((equivShrink {x : Z // x ∈ room}).symm x).val
lemma val_mem (x : U) : val x ∈ room := ((equivShrink {x : Z // x ∈ room}).symm x).property
noncomputable def make (x : Z) (h : x ∈ room) : U := equivShrink {x : Z // x ∈ room} ⟨x,h⟩
@[simp] lemma val_make (x : Z) (h : x ∈ room) : val (make x h) = x := by simp [val, make]
lemma val_inj : Function.Injective val := fun _ _ h => (equivShrink _).symm.injective (Subtype.ext h)

instance graphU : membershipLanguage.Structure U where
  funMap f := Empty.elim f
  RelMap r := by
    change Language.graphRel _ at r
    cases r
    exact fun v => val (v 0) ∈ kids (val (v 1))

lemma mem_model {a x : U} : x ∈ members a ↔ val x ∈ kids (val a) := Iff.rfl

lemma sub_model (a b : U) : members a ⊆ members b ↔ kids (val a) ⊆ kids (val b) := by
  constructor
  · intro h z hz
    have hm := down_room _ (val_mem a) hz
    have hz' : make z hm ∈ members a := mem_model.mpr (by simpa using hz)
    simpa using mem_model.mp (h hz' : make z hm ∈ members b)
  · intro h z hz
    exact mem_model.mpr (h (mem_model.mp hz))

lemma exists_members (n : ℕ) (p : Z → Prop) (hp : ∀ z, p z → z ∈ layer floor n) :
    ∃ a : U, ∀ z : U, z ∈ members a ↔ p (val z) := by
  let s := (layer floor n).sep p
  have hs : s ⊆ layer floor n := fun _ h => (ZFSet.mem_sep.mp h).1
  refine ⟨make (pack s) (pack_room hs), fun z => ?_⟩
  rw [mem_model, val_make, kids_pack, ZFSet.mem_sep]
  exact ⟨And.right, fun hz => ⟨hp _ hz,hz⟩⟩

lemma exists_sub (a : U) (p : Z → Prop) :
    ∃ b : U, ∀ z : U, z ∈ members b ↔ z ∈ members a ∧ p (val z) := by
  obtain ⟨n,hn⟩ := mem_tower.mp (val_mem a)
  exact exists_members n (fun z => z ∈ kids (val a) ∧ p z)
    (fun _ hz => layer_down down_floor n _ hn hz.1)

noncomputable def bag : ℕ → Z
  | 0 => ∅
  | n+1 => insert (pack (bag n)) (bag n)

lemma bag_layer (n : ℕ) : bag n ⊆ layer seeds n := by
  induction n with
  | zero => simp [bag]
  | succ n ih =>
    intro z hz
    change z ∈ insert (pack (bag n)) (bag n) at hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact pack_layer ih
    · exact layer_step seeds n (ih hz)

lemma infinityU : ∃ i e : U, (∀ z : U, z ∉ members e) ∧ e ∈ members i ∧
    ∀ x ∈ members i, ∃ s ∈ members i, ∀ z : U, z ∈ members s ↔ z ∈ members x ∨ z = x := by
  obtain ⟨i,hi⟩ := exists_members 0 (fun z => ∃ n, pack (bag n) = z)
    (fun _ ⟨n,e⟩ => e ▸ mem_tower.mpr ⟨n+1,pack_layer (bag_layer n)⟩)
  let num (n : ℕ) := make (pack (bag n)) (into_tower (mem_tower.mpr ⟨n+1,pack_layer (bag_layer n)⟩))
  have hv (n : ℕ) : val (num n) = pack (bag n) := val_make _ _
  refine ⟨i, num 0, ?_, (hi _).mpr ⟨0,(hv 0).symm⟩, ?_⟩
  · intro z
    simp [mem_model,hv,bag]
  · intro x hx
    obtain ⟨n,hn⟩ := (hi x).mp hx
    refine ⟨num (n+1), (hi _).mpr ⟨n+1,(hv _).symm⟩, fun z => ?_⟩
    simp only [mem_model,hv,← hn,kids_pack,bag,ZFSet.mem_insert_iff]
    rw [hn,val_inj.eq_iff,or_comm]

def Reach (z x : Z) : Prop := Relation.TransGen (fun y b : Z => y ∈ kids b) z x

lemma reach_closed {z x s : Z} (h : Reach z x)
    (hx : kids x ⊆ s) (hs : ∀ y ∈ s, kids y ⊆ s) : z ∈ s := by
  induction h with
  | single e => exact hx e
  | tail _ e ih => exact ih (hs _ (hx e))

lemma tcU (x : U) : ∃ t : U, IsTransitiveClosure x t ∧
    ∀ z : U, z ∈ members t ↔ Reach (val z) (val x) := by
  obtain ⟨n,hn⟩ := mem_tower.mp (val_mem x)
  obtain ⟨t,ht⟩ := exists_members n (fun z => Reach z (val x))
    (fun _ h => reach_closed h (layer_down down_floor n _ hn) (layer_down down_floor n))
  refine ⟨t, ⟨?_, ?_, ?_⟩, ht⟩
  · intro y hy z hz
    have e : Reach (val z) (val y) := Relation.TransGen.single (mem_model.mp hz)
    exact (ht z).mpr (e.trans ((ht y).mp hy))
  · intro y hy
    exact (ht y).mpr (Relation.TransGen.single (mem_model.mp hy))
  · intro u hu hxu z hz
    have hu' : ∀ y ∈ kids (val u), kids y ⊆ kids (val u) := by
      intro y hy
      let a := make y (down_room _ (val_mem u) hy)
      have ha : val a = y := val_make _ _
      rw [← ha]
      exact (sub_model a u).mp (hu a (mem_model.mpr (ha ▸ hy)))
    exact mem_model.mpr (reach_closed ((ht z).mp hz) ((sub_model x u).mp hxu) hu')

lemma in_tc {z x : U} : InTransitiveClosure z x ↔ Reach (val z) (val x) := by
  obtain ⟨t,ht,h⟩ := tcU x
  constructor
  · rintro ⟨u,hu,hzu⟩
    exact (h z).mp (hu.2.2 t ht.1 ht.2.1 hzu)
  · intro hz
    exact ⟨t,ht,(h z).mpr hz⟩

def One (x : Z) : Prop := ∃ y : Z, kids x = {y}

lemma single_model (x : U) : SingletonSet x ↔ One (val x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨val y, ?_⟩
    ext z
    rw [ZFSet.mem_singleton]
    constructor
    · intro hz
      let d := make z (down_room _ (val_mem x) hz)
      have hd : val d = z := val_make _ _
      rw [← hd, h d (mem_model.mpr (by rwa [hd]))]
    · rintro rfl
      exact mem_model.mp hy
  · rintro ⟨y,hy⟩
    have hm : y ∈ room := down_room _ (val_mem x) (by simp [hy])
    refine ⟨make y hm, ?_, ?_⟩
    · simp [mem_model,hy]
    · intro z hz
      apply val_inj
      simpa [mem_model,hy] using hz

lemma hered_atom {x : Z} (hx : x ∈ room)
    (h : One x ∧ ∀ z, Reach z x → One z) : ∃ i, x = atom i := by
  let P := fun x => (One x ∧ ∀ z, Reach z x → One z) → ∃ i, x = atom i
  have step : ∀ s : Z, (∀ y ∈ s, P y) → P (pack s) := by
    intro s ih h
    obtain ⟨y,hy⟩ := h.1
    rw [kids_pack] at hy
    have hys : y ∈ s := by simp [hy]
    have e : Reach y (pack s) := Relation.TransGen.single (by simpa using hys)
    obtain ⟨i,rfl⟩ := ih y hys ⟨h.2 _ e, fun z hz => h.2 z (hz.trans e)⟩
    exact ⟨i+1,hy ▸ pack_single i⟩
  have hs : ∀ x ∈ seeds, P x := fun _ hx _ => Exists.elim (ZFSet.mem_range.mp hx) (fun i hi => ⟨i,hi.symm⟩)
  exact tower_ind (tower_ind hs step) step x hx h

lemma atom_reach {x z : Z} (h : Reach z x) : ∀ i, x = atom i → ∃ j, z = atom j ∧ j < i := by
  induction h with
  | single e =>
    rintro i rfl
    exact ⟨i-1, by simpa using e, by omega⟩
  | tail _ e ih =>
    rintro i rfl
    obtain ⟨j,hj,hlt⟩ := ih (i-1) (by simpa using e)
    exact ⟨j,hj,by omega⟩

lemma ahs_atom {x : U} {i : ℤ} (hx : val x = atom i) : AHS x := by
  refine ⟨(single_model x).mpr ⟨atom (i-1), by rw [hx,kids_atom]⟩, ?_⟩
  intro y hy
  obtain ⟨j,hj,_⟩ := atom_reach (in_tc.mp hy) i hx
  refine ⟨(single_model y).mpr ⟨atom (j-1), by rw [hj,kids_atom]⟩, ?_⟩
  intro hy'
  obtain ⟨k,hk,hlt⟩ := atom_reach (in_tc.mp hy') j hj
  exact (ne_of_lt hlt) (atom_inj (hk.symm.trans hj))

lemma only_atoms {x : U} (hx : AHS x) : ∃ i, val x = atom i := by
  apply hered_atom (val_mem x)
  refine ⟨(single_model x).mp hx.1, ?_⟩
  intro z hz
  have hm : z ∈ room := reach_closed hz (down_room _ (val_mem x)) down_room
  let a := make z hm
  have he : val a = z := val_make _ _
  rw [← he] at hz ⊢
  exact (single_model a).mp (hx.2 a (in_tc.mpr hz)).1

lemma shift_rel (k : ℤ) {x y : Z} (hx : x ∈ room) (hy : y ∈ room) :
    shift k y ∈ kids (shift k x) ↔ y ∈ kids x := by
  have he : kids (shift k x) = img (shift k) (kids x) := by
    conv_lhs => rw [← rep hx, shift_pack, kids_pack]
  rw [he,mem_img]
  refine ⟨?_, fun h => ⟨y,h,rfl⟩⟩
  rintro ⟨z,hz,e⟩
  have hz' := down_room _ hx hz
  have eq := congrArg (shift (-k)) e
  rw [shift_inv k hz',shift_inv k hy] at eq
  rwa [← eq]

noncomputable def perm (k : ℤ) : U ≃ U where
  toFun x := make (shift k (val x)) (shift_mem k (val_mem x))
  invFun x := make (shift (-k) (val x)) (shift_mem (-k) (val_mem x))
  left_inv x := val_inj (by simpa only [val_make] using shift_inv k (val_mem x))
  right_inv x := val_inj (by simpa only [val_make, neg_neg] using shift_inv (-k) (val_mem x))

noncomputable def aut (k : ℤ) : membershipLanguage.Equiv U U where
  toEquiv := perm k
  map_fun' f := Empty.elim f
  map_rel' r v := by
    change Language.graphRel _ at r
    cases r
    change val (perm k (v 0)) ∈ kids (val (perm k (v 1))) ↔ val (v 0) ∈ kids (val (v 1))
    simpa only [perm, Equiv.coe_fn_mk, val_make] using shift_rel k (val_mem (v 1)) (val_mem (v 0))

lemma schemaU : @ModelsSchema U graphU := by
  intro φ x hx y hy
  obtain ⟨i,hi⟩ := only_atoms hx
  have hy' : val y = atom (i-1) := by simpa [mem_model,hi] using hy
  have hxy : aut (-1) x = y := by
    apply val_inj
    change val (make _ _) = val y
    rw [val_make,hi,shift_atom,hy']
    rfl
  have h := Language.StrongHomClass.realize_formula (aut (-1)) φ (v := fun _ => x)
  simpa [Function.comp_def,hxy] using h.symm

lemma baseU : @ModelsBase U graphU := by
  refine ⟨?_, ?_, ?_, ?_, ?_, infinityU, ?_, ?_, ?_⟩
  · intro a b h
    apply val_inj
    have e : kids (val a) = kids (val b) := by
      ext z
      exact ⟨fun hz => (sub_model a b).mp (fun _ hw => (h _).mp hw) hz,
        fun hz => (sub_model b a).mp (fun _ hw => (h _).mpr hw) hz⟩
    rw [← rep (val_mem a),← rep (val_mem b),e]
  · obtain ⟨e,he⟩ := exists_members 0 (fun _ => False) (fun _ h => h.elim)
    exact ⟨e,fun z h => (he z).mp h⟩
  · intro a b
    obtain ⟨m,hm⟩ := mem_tower.mp (val_mem a)
    obtain ⟨n,hn⟩ := mem_tower.mp (val_mem b)
    obtain ⟨c,hc⟩ := exists_members (max m n) (fun z => z = val a ∨ z = val b) (by
      rintro z (rfl | rfl)
      · exact layer_mono floor (le_max_left m n) hm
      · exact layer_mono floor (le_max_right m n) hn)
    exact ⟨c,by simpa only [val_inj.eq_iff] using hc⟩
  · intro a
    obtain ⟨n,hn⟩ := mem_tower.mp (val_mem a)
    exact exists_members n (fun z => ∃ y : U, y ∈ members a ∧ z ∈ kids (val y)) (by
      rintro z ⟨y,hy,hz⟩
      exact layer_down down_floor n _ (layer_down down_floor n _ hn (mem_model.mp hy)) hz)
  · intro a
    obtain ⟨n,hn⟩ := mem_tower.mp (val_mem a)
    obtain ⟨p,hp⟩ := exists_members (n+1) (fun z => ∃ b : U, val b = z ∧ kids (val b) ⊆ kids (val a)) (by
      rintro z ⟨b,rfl,hb⟩
      rw [← rep (val_mem b)]
      exact pack_layer (fun _ hz => layer_down down_floor n _ hn (hb hz)))
    refine ⟨p, fun z => (hp z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨b,hb,hs⟩
      exact (sub_model z a).mpr (val_inj hb ▸ hs)
    · intro h
      exact ⟨z,rfl,(sub_model z a).mp h⟩
  · intro n φ p a
    classical
    let pred (z : Z) := if h : z ∈ room then φ.Realize (Fin.cons (make z h) p) else False
    obtain ⟨b,hb⟩ := exists_sub a pred
    refine ⟨b,fun x => (hb x).trans ?_⟩
    have he : make (val x) (val_mem x) = x := val_inj (val_make _ _)
    simp [pred,val_mem,he]
  · intro x
    obtain ⟨t,ht,_⟩ := tcU x
    exact ⟨t,ht⟩
  · exact ⟨make (atom 0) (room_atom 0), ahs_atom (val_make _ _)⟩

end ChainModel

theorem OMA.solution : type_of% @OMA.S_mo_515303.main := by
  constructor
  · intro _
    exact ⟨ChainModel.U,ChainModel.graphU,ChainModel.baseU,ChainModel.schemaU⟩
  · rintro ⟨M, s, h, _⟩
    exact ⟨M, s, h⟩
