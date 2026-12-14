import OMAStatements.S_mo_343913

open Set MeasureTheory TopologicalSpace
namespace OMA343913

abbrev B := ℕ → ℕ
abbrev X := Bool × (ℕ × B)

def tail (z : B) (n : ℕ) : B := fun m => z (Nat.pair n m + 1)

def pack (k : ℕ) (g : ℕ → B) : B
  | 0 => k
  | m+1 => g (Nat.unpair m).1 (Nat.unpair m).2

@[simp] lemma head_pack (k : ℕ) (g : ℕ → B) : pack k g 0 = k := rfl
@[simp] lemma tail_pack (k : ℕ) (g : ℕ → B) (n : ℕ) : tail (pack k g) n = g n := by
  funext m
  simp [tail, pack]

lemma pack_spec (z : B) (k : ℕ) (g : ℕ → B) :
    z = pack k g ↔ z 0 = k ∧ ∀ n, tail z n = g n := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, hg⟩
    funext m
    cases m with
    | zero => exact h
    | succ m =>
      have he := congrFun (hg (Nat.unpair m).1) (Nat.unpair m).2
      simpa [tail, pack] using he

lemma cont_tail (n : ℕ) : Continuous (fun z : B => tail z n) := by
  apply continuous_pi
  intro m
  exact continuous_apply _

def Coded (s : Set B) : Prop :=
  ∃ f : B → B, IsGδ {p : B × B | p.2 = f p.1} ∧ ∀ x, x ∈ s ↔ f x 0 ≠ 0

lemma bundle (f : ℕ → B → B) (hf : ∀ n, IsGδ {p : B × B | p.2 = f n p.1})
    (q : B → (ℕ → B) → Prop)
    (hq : IsGδ {p : B × B | q p.1 (tail p.2)})
    (hnq : IsGδ {p : B × B | ¬ q p.1 (tail p.2)}) :
    Coded {x | q x (fun n => f n x)} := by
  classical
  let g : B → B := fun x => pack (if q x (fun n => f n x) then 1 else 0) (fun n => f n x)
  refine ⟨g, ?_, ?_⟩
  · let A : Set (B × B) := ⋂ n, {p | tail p.2 n = f n p.1}
    let Q : Set (B × B) := {p | q p.1 (tail p.2)}
    let L : ℕ → Set (B × B) := fun k => {p | p.2 0 = k}
    have hA : IsGδ A := IsGδ.iInter fun n =>
      (hf n).preimage (continuous_fst.prodMk ((cont_tail n).comp continuous_snd))
    have hL (k : ℕ) : IsGδ (L k) :=
      (isClosed_eq ((continuous_apply (0 : ℕ)).comp (continuous_snd : Continuous (Prod.snd : B × B → B))) continuous_const).isGδ
    have he : {p : B × B | p.2 = g p.1} = A ∩ ((Q ∩ L 1) ∪ (Qᶜ ∩ L 0)) := by
      ext p
      simp only [g, pack_spec, A, Q, L, mem_inter_iff, mem_union, mem_compl_iff, mem_iInter, mem_ofPred_eq]
      by_cases h : ∀ n, tail p.2 n = f n p.1
      · have e : tail p.2 = fun n => f n p.1 := funext h
        rw [e]
        by_cases hh : q p.1 (fun n => f n p.1) <;> simp [hh]
      · simp [h]
    rw [he]
    exact hA.inter ((hq.inter (hL 1)).union (hnq.inter (hL 0)))
  · intro x
    change q x (fun n => f n x) ↔ g x 0 ≠ 0
    by_cases h : q x (fun n => f n x) <;> simp [g, h]

lemma coded_open {s : Set B} (hs : IsOpen s) : Coded s := by
  let f : ℕ → B → B := fun _ _ _ => 0
  have hf (n : ℕ) : IsGδ {p : B × B | p.2 = f n p.1} :=
    (isClosed_eq continuous_snd (continuous_const : Continuous (fun _ : B × B => (fun _ : ℕ => (0 : ℕ))))).isGδ
  exact bundle f hf (fun x _ => x ∈ s)
    (hs.isGδ.preimage continuous_fst) (hs.isClosed_compl.isGδ.preimage continuous_fst)

lemma coded_compl {s : Set B} (hs : Coded s) : Coded sᶜ := by
  obtain ⟨f, hf, h⟩ := hs
  have hq : IsClopen {p : B × B | tail p.2 0 0 = 0} :=
    (isClopen_discrete ({0} : Set ℕ)).preimage ((continuous_apply (0 : ℕ)).comp ((cont_tail 0).comp continuous_snd))
  convert bundle (fun _ => f) (fun _ => hf) (fun _ g => g 0 0 = 0)
    hq.1.isGδ hq.2.isClosed_compl.isGδ using 1
  ext x
  simp [h]

lemma coded_union {s : ℕ → Set B} (hs : ∀ n, Coded (s n)) : Coded (⋃ n, s n) := by
  choose f hf h using hs
  have ho : IsOpen {p : B × B | ∃ n, tail p.2 n 0 ≠ 0} := by
    have he : {p : B × B | ∃ n, tail p.2 n 0 ≠ 0} = ⋃ n : ℕ, {p : B × B | tail p.2 n 0 ≠ 0} := by
      ext p
      simp
    rw [he]
    apply isOpen_iUnion
    intro n
    exact (isClosed_eq ((continuous_apply (0 : ℕ)).comp ((cont_tail n).comp (continuous_snd : Continuous (Prod.snd : B × B → B)))) continuous_const).isOpen_compl
  convert bundle f hf (fun _ g => ∃ n, g n 0 ≠ 0) ho.isGδ ho.isClosed_compl.isGδ using 1
  ext x
  simp [h]

lemma coded_measurable {s : Set B} (hs : MeasurableSet s) : Coded s := by
  have ht : MeasurableSet[MeasurableSpace.generateFrom {t : Set B | IsOpen t}] s := by
    change MeasurableSet[borel B] s
    rwa [← BorelSpace.measurable_eq (α := B)]
  exact MeasurableSpace.generateFrom_induction _ (fun t _ => Coded t)
    (fun t ho _ => coded_open ho) (coded_open isOpen_empty)
    (fun _ _ => coded_compl) (fun _ _ => coded_union) s ht

def rel (b : ℕ → Set (B × B)) (c : B) (p : B × B) : Prop :=
  ∀ n, ∃ m, c (Nat.pair n m) ≠ 0 ∧ p ∈ b m

lemma meas_rel (b : ℕ → Set (B × B)) (hb : IsTopologicalBasis (range b)) :
    MeasurableSet {p : B × B | rel b p.1 p} := by
  have he : {p : B × B | rel b p.1 p} = ⋂ n : ℕ, ⋃ m : ℕ,
      ({p : B × B | p.1 (Nat.pair n m) ≠ 0} ∩ b m) := by
    ext p
    simp [rel]
  rw [he]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro m
  have hm : Measurable (fun p : B × B => p.1 (Nat.pair n m)) := by fun_prop
  have hz : MeasurableSet {p : B × B | p.1 (Nat.pair n m) ≠ 0} := (hm (measurableSet_singleton 0)).compl
  exact hz.inter (hb.isOpen (mem_range_self m)).measurableSet

lemma universal (b : ℕ → Set (B × B)) (hb : IsTopologicalBasis (range b))
    {s : Set (B × B)} (hs : IsGδ s) : ∃ c : B, ∀ p, rel b c p ↔ p ∈ s := by
  classical
  obtain ⟨u, hu, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hs
  let c : B := fun i => if b (Nat.unpair i).2 ⊆ u (Nat.unpair i).1 then 1 else 0
  refine ⟨c, ?_⟩
  intro p
  simp only [rel, c, Nat.unpair_pair, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not, mem_iInter]
  constructor
  · intro h n
    obtain ⟨m, hm, hp⟩ := h n
    exact hm hp
  · intro h n
    obtain ⟨v, ⟨m, rfl⟩, hp, hv⟩ := hb.exists_subset_of_mem_open (h n) (hu n)
    exact ⟨m, hv, hp⟩

abbrev Params (b : ℕ → Set (B × B)) := {x : B // ∃! y : B, rel b x (x,y)}

noncomputable def witness {b : ℕ → Set (B × B)} (p : Params b) : B := p.2.exists.choose

lemma witness_spec {b : ℕ → Set (B × B)} (p : Params b) (y : B) :
    rel b p.1 (p.1,y) ↔ y = witness p := by
  constructor
  · intro h
    obtain ⟨z,hz,huniq⟩ := p.2
    exact (huniq y h).trans (huniq (witness p) p.2.exists.choose_spec).symm
  · rintro rfl
    exact p.2.exists.choose_spec

lemma meas_wit_rel (b : ℕ → Set (B × B)) (hb : IsTopologicalBasis (range b)) :
    MeasurableSet {p : Params b × B | p.2 = witness p.1} := by
  have hm : Measurable (fun p : Params b × B => ((p.1 : B), p.2)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  convert hm (meas_rel b hb) using 1
  ext p
  exact (witness_spec p.1 p.2).symm

lemma nonmeasurable_witness (b : ℕ → Set (B × B)) (hb : IsTopologicalBasis (range b)) :
    ¬ Measurable (witness (b := b)) := by
  intro hm
  have h0 : Measurable (fun p : Params b => witness p 0) := by fun_prop
  have ht : MeasurableSet {p : Params b | witness p 0 = 0} := h0 (measurableSet_singleton 0)
  obtain ⟨s, hs, he⟩ := MeasurableSpace.measurableSet_comap.mp ht
  obtain ⟨f, hf, hfs⟩ := coded_measurable hs
  obtain ⟨c, hc⟩ := universal b hb hf
  have hcf (y : B) : rel b c (c,y) ↔ y = f c := hc (c,y)
  let cp : Params b := ⟨c, ⟨f c, (hcf _).2 rfl, fun y hy => (hcf y).1 hy⟩⟩
  have heq : f c = witness cp := (witness_spec cp (f c)).1 ((hcf _).2 rfl)
  have hmem : c ∈ s ↔ witness cp 0 = 0 := Iff.of_eq (congrArg (fun t : Set (Params b) => cp ∈ t) he)
  rw [← heq, hfs] at hmem
  exact not_iff_self hmem

lemma interval : ¬ Countable unitInterval := by
  change ¬ (Set.Icc (0 : ℝ) 1).Countable
  rw [Cardinal.Real.Icc_countable_iff]
  norm_num

lemma wide : ¬ Countable X := by
  intro hc
  obtain ⟨g, hg⟩ := exists_surjective_nat X
  let z : B := fun n => (g n).2.2 n + 1
  obtain ⟨n, hn⟩ := hg ((true, 0, z) : X)
  have he := congrArg (fun x : X => x.2.2 n) hn
  change (g n).2.2 n = (g n).2.2 n + 1 at he
  omega

def zeroB : B := fun _ => 0

noncomputable def zap (w : B) (x : X) : X := by
  classical
  exact if x.1 = true ∧ x.2.2 = w then
    if x.2.1 = 0 then (false, 0, zeroB) else (true, x.2.1 - 1, x.2.2)
  else if x.1 = false ∧ x.2.2 = zeroB then (false, x.2.1 + 1, x.2.2) else x

noncomputable def unzap (w : B) (x : X) : X := by
  classical
  exact if x.1 = false ∧ x.2.2 = zeroB then
    if x.2.1 = 0 then (true, 0, w) else (false, x.2.1 - 1, x.2.2)
  else if x.1 = true ∧ x.2.2 = w then (true, x.2.1 + 1, x.2.2) else x

noncomputable def perm (w : B) : X ≃ X where
  toFun := zap w
  invFun := unzap w
  left_inv := by
    classical
    rintro ⟨t,n,b⟩
    cases t <;> cases n <;> by_cases hw : b = w <;> by_cases hz : b = zeroB <;>
      simp_all [zap, unzap]
  right_inv := by
    classical
    rintro ⟨t,n,b⟩
    cases t <;> cases n <;> by_cases hw : b = w <;> by_cases hz : b = zeroB <;>
      simp_all [zap, unzap]

lemma meas_perm {Ω : Type*} [MeasurableSpace Ω] (w : Ω → B)
    (hw : MeasurableSet {p : Ω × B | p.2 = w p.1}) :
    Measurable (fun p : Ω × X => perm (w p.1) p.2) := by
  classical
  change Measurable (fun p : Ω × X => zap (w p.1) p.2)
  unfold zap
  have ht : Measurable (fun p : Ω × X => p.2.1) := by fun_prop
  have hn : Measurable (fun p : Ω × X => p.2.2.1) := by fun_prop
  have hb : Measurable (fun p : Ω × X => p.2.2.2) := by fun_prop
  have ha : MeasurableSet {p : Ω × X | p.2.2.2 = w p.1} := (measurable_fst.prodMk hb) hw
  have hz : MeasurableSet {p : Ω × X | p.2.2.2 = zeroB} := hb (measurableSet_singleton _)
  have h1 : MeasurableSet {p : Ω × X | p.2.1 = true} := ht (measurableSet_singleton _)
  have h0 : MeasurableSet {p : Ω × X | p.2.1 = false} := ht (measurableSet_singleton _)
  have h2 : MeasurableSet {p : Ω × X | p.2.2.1 = 0} := hn (measurableSet_singleton _)
  have hpred : Measurable (fun p : Ω × X => p.2.2.1 - 1) :=
    (measurable_from_nat (f := fun n : ℕ => n - 1)).comp hn
  have hsucc : Measurable (fun p : Ω × X => p.2.2.1 + 1) :=
    (measurable_from_nat (f := Nat.succ)).comp hn
  exact Measurable.ite (h1.inter ha)
    (Measurable.ite h2 measurable_const (measurable_const.prodMk (hpred.prodMk hb)))
    (Measurable.ite (h0.inter hz) (measurable_const.prodMk (hsucc.prodMk hb)) measurable_snd)

lemma inv_witness {Ω : Type*} [MeasurableSpace Ω] (w : Ω → B)
    (h : Measurable (fun p : Ω × X => (perm (w p.1)).symm p.2)) : Measurable w := by
  have harg : Measurable (fun p : Ω => ((p, (false, 0, zeroB)) : Ω × X)) := measurable_id.prodMk measurable_const
  have hproj : Measurable (fun x : X => x.2.2) := by fun_prop
  have hc := hproj.comp (h.comp harg)
  convert hc using 1
  funext p
  change w p = (unzap (w p) (false, 0, zeroB)).2.2
  simp [unzap]

lemma transfer {Ω : Type*} [MeasurableSpace Ω] (w : Ω → B)
    (hw : MeasurableSet {p : Ω × B | p.2 = w p.1})
    (h : ∀ f : Ω → unitInterval ≃ unitInterval,
      Measurable (fun p : Ω × unitInterval => f p.1 p.2) →
      Measurable (fun p : Ω × unitInterval => (f p.1).symm p.2)) : Measurable w := by
  let e : X ≃ᵐ unitInterval := PolishSpace.measurableEquivOfNotCountable wide interval
  let f : Ω → unitInterval ≃ unitInterval := fun p => (e.symm.toEquiv.trans (perm (w p))).trans e.toEquiv
  have hf : Measurable (fun p : Ω × unitInterval => f p.1 p.2) :=
    e.measurable.comp ((meas_perm w hw).comp (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd)))
  apply inv_witness
  have hinv := e.symm.measurable.comp ((h f hf).comp (measurable_fst.prodMk (e.measurable.comp measurable_snd)))
  convert hinv using 1
  funext p
  change (perm (w p.1)).symm p.2 = e.symm (e ((perm (w p.1)).symm (e.symm (e p.2))))
  simp

end OMA343913

open OMA343913

theorem OMA.solution : type_of% @OMA.S_mo_343913.main := by
  intro h
  obtain ⟨b, hb⟩ := exists_seq_basis (B × B)
  exact nonmeasurable_witness b hb (transfer witness (meas_wit_rel b hb) (h (Params b)))
