import OMAStatements.S_mo_471289
import Mathlib.SetTheory.Cardinal.Arithmetic

open OMA.S_mo_471289
open scoped Cardinal

universe u

section TransitiveClosure

private lemma mem_transitiveClosure {x y : ZFSet.{u}} :
    y ∈ transitiveClosure x ↔ ∃ n : ℕ, y ∈ iterSUnion n x := by
  simp [transitiveClosure, ZFSet.mem_iUnion]

private lemma subset_transitiveClosure (x : ZFSet.{u}) : x ⊆ transitiveClosure x := by
  intro y hy
  exact mem_transitiveClosure.mpr ⟨0, hy⟩

private lemma isTransitive_transitiveClosure (x : ZFSet.{u}) :
    (transitiveClosure x).IsTransitive := by
  intro z hz y hy
  obtain ⟨n, hn⟩ := mem_transitiveClosure.mp hz
  exact mem_transitiveClosure.mpr ⟨n + 1, ZFSet.mem_sUnion.mpr ⟨z, hn, hy⟩⟩

private lemma transitiveClosure_min {x t : ZFSet.{u}} (hxt : x ⊆ t) (ht : t.IsTransitive) :
    transitiveClosure x ⊆ t := by
  have hiter : ∀ n : ℕ, iterSUnion n x ⊆ t := by
    intro n
    induction n with
    | zero => exact hxt
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, hyz⟩ := ZFSet.mem_sUnion.mp hy
      exact ht z (ih hz) hyz
  intro y hy
  obtain ⟨n, hn⟩ := mem_transitiveClosure.mp hy
  exact hiter n hn

private lemma transitiveClosure_eq_self {x : ZFSet.{u}} (hx : x.IsTransitive) :
    transitiveClosure x = x :=
  ZFSet.ext fun _ => ⟨fun h => transitiveClosure_min (fun _ h' => h') hx h,
    fun h => subset_transitiveClosure x h⟩

private lemma mem_transitiveClosure_singleton_self (y : ZFSet.{u}) :
    y ∈ transitiveClosure ({y} : ZFSet.{u}) :=
  subset_transitiveClosure {y} (ZFSet.mem_singleton.mpr rfl)

end TransitiveClosure

section CardinalHelpers

private lemma mk_toSet_eq (a : ZFSet.{u}) :
    #(a.toSet) = Cardinal.lift.{u + 1, u} a.card :=
  ZFSet.cardinalMk_coe_sort

private lemma subnumerous_iff_card_le (a b : ZFSet.{u}) :
    Nonempty (a.toSet ↪ b.toSet) ↔ a.card ≤ b.card := by
  rw [← Cardinal.le_def, mk_toSet_eq, mk_toSet_eq, Cardinal.lift_le]

private lemma aleph0_le_card_of_infinite {x : ZFSet.{u}} (hx : x.toSet.Infinite) :
    Cardinal.aleph0 ≤ x.card := by
  have h1 : Cardinal.aleph0 ≤ #x.toSet := Cardinal.aleph0_le_mk_iff.mpr hx.to_subtype
  rw [mk_toSet_eq] at h1
  simpa [Cardinal.lift_aleph0] using h1

private lemma hStarTC_subset_hStar (x : ZFSet.{u}) : HStarTC x ⊆ HStar x := by
  intro y hy z hz
  change Nonempty ((transitiveClosure ({y} : ZFSet.{u})).toSet ↪ x.toSet) at hy
  rw [subnumerous_iff_card_le] at hy ⊢
  exact (ZFSet.card_mono ((isTransitive_transitiveClosure {y}) z hz)).trans hy

private lemma hStar_eq_hStarTC_of_infinite {x : ZFSet.{u}} (hx : x.toSet.Infinite) :
    HStar x = HStarTC x := by
  refine Set.Subset.antisymm ?_ (hStarTC_subset_hStar x)
  intro y hy
  have hinf : Cardinal.aleph0 ≤ #x.toSet := Cardinal.aleph0_le_mk_iff.mpr hx.to_subtype
  have hiter : ∀ n : ℕ, #(iterSUnion n ({y} : ZFSet.{u})).toSet ≤ #x.toSet := by
    intro n
    induction n with
    | zero =>
      have h1 : #({y} : ZFSet.{u}).toSet = 1 := by
        rw [mk_toSet_eq, ZFSet.card_singleton, Cardinal.lift_one]
      rw [iterSUnion, h1]
      exact (Cardinal.one_lt_aleph0.le).trans hinf
    | succ n ih =>
      have hset : (iterSUnion (n + 1) ({y} : ZFSet.{u})).toSet =
          ⋃ z ∈ (iterSUnion n ({y} : ZFSet.{u})).toSet, z.toSet := by
        ext w
        change w ∈ ZFSet.sUnion (iterSUnion n {y}) ↔ _
        rw [ZFSet.mem_sUnion]
        simp only [Set.mem_iUnion, exists_prop]
        rfl
      rw [hset]
      have hbi : #(⋃ z ∈ (iterSUnion n ({y} : ZFSet.{u})).toSet, z.toSet) ≤
          #(iterSUnion n ({y} : ZFSet.{u})).toSet *
            ⨆ z : (iterSUnion n ({y} : ZFSet.{u})).toSet, #z.1.toSet :=
        Cardinal.mk_biUnion_le (fun z : ZFSet.{u} => z.toSet) (iterSUnion n {y}).toSet
      have hsup : (⨆ z : (iterSUnion n ({y} : ZFSet.{u})).toSet, #z.1.toSet) ≤ #x.toSet := by
        refine ciSup_le' fun z => ?_
        have hz_tc : z.1 ∈ transitiveClosure ({y} : ZFSet.{u}) :=
          mem_transitiveClosure.mpr ⟨n, z.2⟩
        exact (Cardinal.le_def _ _).2 (hy z.1 hz_tc)
      calc
        #(⋃ z ∈ (iterSUnion n ({y} : ZFSet.{u})).toSet, z.toSet)
            ≤ #(iterSUnion n ({y} : ZFSet.{u})).toSet *
                ⨆ z : (iterSUnion n ({y} : ZFSet.{u})).toSet, #z.1.toSet := hbi
        _ ≤ #x.toSet * #x.toSet := mul_le_mul' ih hsup
        _ = #x.toSet := Cardinal.mul_eq_self hinf
  have htc_set : (transitiveClosure ({y} : ZFSet.{u})).toSet =
      ⋃ n : ULift.{u + 1} ℕ, (iterSUnion n.down ({y} : ZFSet.{u})).toSet := by
    ext w
    change w ∈ transitiveClosure {y} ↔ _
    rw [mem_transitiveClosure, Set.mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨ULift.up n, hn⟩, fun ⟨n, hn⟩ => ⟨n.down, hn⟩⟩
  have htc_le : #(transitiveClosure ({y} : ZFSet.{u})).toSet ≤ #x.toSet := by
    rw [htc_set]
    have h1 := Cardinal.mk_iUnion_le (fun n : ULift.{u + 1} ℕ => (iterSUnion n.down ({y} : ZFSet.{u})).toSet)
    have hsup : (⨆ n : ULift.{u + 1} ℕ, #(iterSUnion n.down ({y} : ZFSet.{u})).toSet) ≤ #x.toSet :=
      ciSup_le' fun n => hiter n.down
    have hmk_ulift : #(ULift.{u + 1} ℕ) = Cardinal.aleph0 := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    calc
      #(⋃ n : ULift.{u + 1} ℕ, (iterSUnion n.down ({y} : ZFSet.{u})).toSet)
          ≤ #(ULift.{u + 1} ℕ) * ⨆ n : ULift.{u + 1} ℕ, #(iterSUnion n.down ({y} : ZFSet.{u})).toSet := h1
      _ = Cardinal.aleph0 * ⨆ n : ULift.{u + 1} ℕ, #(iterSUnion n.down ({y} : ZFSet.{u})).toSet := by
          rw [hmk_ulift]
      _ ≤ #x.toSet * #x.toSet := mul_le_mul' hinf hsup
      _ = #x.toSet := Cardinal.mul_eq_self hinf
  exact (Cardinal.le_def _ _).1 htc_le

private lemma powerset_le_hStarTC_of_infinite {x : ZFSet.{u}} (hx : x.toSet.Infinite) :
    #x.powerset.toSet ≤ #(HStarTC x) := by
  have hcard_inf : Cardinal.aleph0 ≤ x.card := aleph0_le_card_of_infinite hx
  let u : ZFSet.{u} := x.card.ord.toZFSet
  have hu_trans : u.IsTransitive := (ZFSet.isOrdinal_toZFSet x.card.ord).1
  have hu_card : u.card = x.card := by
    simp [u, Ordinal.card_toZFSet, Cardinal.card_ord]
  have hpow_eq : #x.powerset.toSet = #u.powerset.toSet := by
    rw [mk_toSet_eq, mk_toSet_eq, ZFSet.card_powerset, ZFSet.card_powerset, hu_card]
  rw [hpow_eq]
  refine Cardinal.mk_le_mk_of_subset ?_
  intro y hy
  have hyu : y ⊆ u := ZFSet.mem_powerset.mp hy
  have hins_trans : (insert y u).IsTransitive := by
    intro z hz w hw
    rcases ZFSet.mem_insert_iff.mp hz with hzy | hzu
    · rw [hzy] at hw
      exact ZFSet.mem_insert_of_mem y (hyu hw)
    · exact ZFSet.mem_insert_of_mem y (hu_trans z hzu hw)
  have hsub : transitiveClosure ({y} : ZFSet.{u}) ⊆ insert y u :=
    transitiveClosure_min
      (fun z hz => by rw [ZFSet.mem_singleton.mp hz]; exact ZFSet.mem_insert y u)
      hins_trans
  change Nonempty ((transitiveClosure ({y} : ZFSet.{u})).toSet ↪ x.toSet)
  rw [subnumerous_iff_card_le]
  calc
    (transitiveClosure ({y} : ZFSet.{u})).card
        ≤ (insert y u).card := ZFSet.card_mono hsub
    _ ≤ u.card + 1 := ZFSet.card_insert_le
    _ = x.card + 1 := by rw [hu_card]
    _ = x.card := Cardinal.add_one_eq hcard_inf

private lemma hStarTC_le_powerset_of_infinite {x : ZFSet.{u}} (hx : x.toSet.Infinite) :
    #(HStarTC x) ≤ #x.powerset.toSet := by
  have hinf : Cardinal.aleph0 ≤ #x.toSet := Cardinal.aleph0_le_mk_iff.mpr hx.to_subtype
  let emb : ∀ y : HStarTC x, (transitiveClosure ({y.1} : ZFSet.{u})).toSet ↪ x.toSet :=
    fun y => Classical.choice y.2
  let encode : HStarTC x → Set x.toSet × Set (x.toSet × x.toSet) × x.toSet :=
    fun y =>
      (Set.range (emb y),
       {p : x.toSet × x.toSet | ∃ a b : (transitiveClosure ({y.1} : ZFSet.{u})).toSet,
         emb y a = p.1 ∧ emb y b = p.2 ∧ a.1 ∈ b.1},
       emb y ⟨y.1, mem_transitiveClosure_singleton_self y.1⟩)
  have hinj : Function.Injective encode := by
    intro y₁ y₂ heq
    have hrange : Set.range (emb y₁) = Set.range (emb y₂) := congrArg Prod.fst heq
    have hrel : {p : x.toSet × x.toSet | ∃ a b : (transitiveClosure ({y₁.1} : ZFSet.{u})).toSet,
          emb y₁ a = p.1 ∧ emb y₁ b = p.2 ∧ a.1 ∈ b.1} =
        {p : x.toSet × x.toSet | ∃ a b : (transitiveClosure ({y₂.1} : ZFSet.{u})).toSet,
          emb y₂ a = p.1 ∧ emb y₂ b = p.2 ∧ a.1 ∈ b.1} :=
      congrArg (fun t => t.2.1) heq
    have hroot : emb y₁ ⟨y₁.1, mem_transitiveClosure_singleton_self y₁.1⟩ =
        emb y₂ ⟨y₂.1, mem_transitiveClosure_singleton_self y₂.1⟩ :=
      congrArg (fun t => t.2.2) heq
    have hbij : ∀ a : (transitiveClosure ({y₁.1} : ZFSet.{u})).toSet,
        ∃ b : (transitiveClosure ({y₂.1} : ZFSet.{u})).toSet, emb y₂ b = emb y₁ a := by
      intro a
      have hm : emb y₁ a ∈ Set.range (emb y₂) := hrange ▸ Set.mem_range_self a
      exact hm
    let φ : (transitiveClosure ({y₁.1} : ZFSet.{u})).toSet →
        (transitiveClosure ({y₂.1} : ZFSet.{u})).toSet :=
      fun a => Classical.choose (hbij a)
    have hφ_eq : ∀ a, emb y₂ (φ a) = emb y₁ a := fun a => Classical.choose_spec (hbij a)
    have hφ_surj : Function.Surjective φ := by
      intro b
      have hm : emb y₂ b ∈ Set.range (emb y₁) := hrange.symm ▸ Set.mem_range_self b
      obtain ⟨a, ha⟩ := hm
      refine ⟨a, (emb y₂).injective ?_⟩
      rw [hφ_eq, ha]
    have hφ_mem : ∀ a b : (transitiveClosure ({y₁.1} : ZFSet.{u})).toSet,
        a.1 ∈ b.1 ↔ (φ a).1 ∈ (φ b).1 := by
      intro a b
      constructor
      · intro hab
        have hp : (emb y₁ a, emb y₁ b) ∈
            {p : x.toSet × x.toSet | ∃ a' b' : (transitiveClosure ({y₂.1} : ZFSet.{u})).toSet,
              emb y₂ a' = p.1 ∧ emb y₂ b' = p.2 ∧ a'.1 ∈ b'.1} := by
          rw [← hrel]
          exact ⟨a, b, rfl, rfl, hab⟩
        obtain ⟨a', b', ha', hb', ha'b'⟩ := hp
        have ha_eq : a' = φ a := (emb y₂).injective (ha'.trans (hφ_eq a).symm)
        have hb_eq : b' = φ b := (emb y₂).injective (hb'.trans (hφ_eq b).symm)
        rwa [← ha_eq, ← hb_eq]
      · intro hab
        have hp : (emb y₂ (φ a), emb y₂ (φ b)) ∈
            {p : x.toSet × x.toSet | ∃ a' b' : (transitiveClosure ({y₁.1} : ZFSet.{u})).toSet,
              emb y₁ a' = p.1 ∧ emb y₁ b' = p.2 ∧ a'.1 ∈ b'.1} := by
          rw [hrel]
          exact ⟨φ a, φ b, rfl, rfl, hab⟩
        obtain ⟨a', b', ha', hb', ha'b'⟩ := hp
        have ha_eq : a' = a := (emb y₁).injective (ha'.trans (hφ_eq a))
        have hb_eq : b' = b := (emb y₁).injective (hb'.trans (hφ_eq b))
        rwa [← ha_eq, ← hb_eq]
    have hφ_id : ∀ z : ZFSet.{u}, ∀ hz : z ∈ transitiveClosure ({y₁.1} : ZFSet.{u}),
        (φ ⟨z, hz⟩).1 = z := by
      intro z
      refine ZFSet.inductionOn z fun z ih hz => ?_
      apply ZFSet.ext
      intro v
      constructor
      · intro hv
        have hv_tc2 : v ∈ transitiveClosure ({y₂.1} : ZFSet.{u}) :=
          isTransitive_transitiveClosure {y₂.1} (φ ⟨z, hz⟩).1 (φ ⟨z, hz⟩).2 hv
        obtain ⟨u, hu⟩ := hφ_surj ⟨v, hv_tc2⟩
        have huz : u.1 ∈ z := (hφ_mem u ⟨z, hz⟩).mpr (by rw [hu]; exact hv)
        have huv : v = u.1 := by
          have := congrArg Subtype.val hu
          simpa [ih u.1 huz u.2] using this.symm
        rwa [huv]
      · intro hv
        have hv_tc1 : v ∈ transitiveClosure ({y₁.1} : ZFSet.{u}) :=
          isTransitive_transitiveClosure {y₁.1} z hz hv
        have hmem := (hφ_mem ⟨v, hv_tc1⟩ ⟨z, hz⟩).mp hv
        simpa [ih v hv hv_tc1] using hmem
    have hφ_root : φ ⟨y₁.1, mem_transitiveClosure_singleton_self y₁.1⟩ =
        ⟨y₂.1, mem_transitiveClosure_singleton_self y₂.1⟩ := by
      apply (emb y₂).injective
      rw [hφ_eq, hroot]
    have hy_eq : y₁.1 = y₂.1 := by
      have h1 := hφ_id y₁.1 (mem_transitiveClosure_singleton_self y₁.1)
      rw [hφ_root] at h1
      exact h1.symm
    exact Subtype.ext hy_eq
  have hle_prod : #(HStarTC x) ≤ #(Set x.toSet × Set (x.toSet × x.toSet) × x.toSet) :=
    Cardinal.mk_le_of_injective hinj
  have hprod_eq : #(Set x.toSet × Set (x.toSet × x.toSet) × x.toSet) = 2 ^ #x.toSet := by
    rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    rw [Cardinal.mul_eq_self hinf]
    have h2pow_inf : Cardinal.aleph0 ≤ (2 : Cardinal.{u + 1}) ^ #x.toSet :=
      hinf.trans (Cardinal.cantor #x.toSet).le
    have h1 : (2 : Cardinal.{u + 1}) ^ #x.toSet * #x.toSet = 2 ^ #x.toSet :=
      Cardinal.mul_eq_left h2pow_inf (Cardinal.cantor #x.toSet).le
        ((Cardinal.aleph0_pos.trans_le hinf).ne')
    rw [h1, Cardinal.mul_eq_self h2pow_inf]
  have hpow_eq : #x.powerset.toSet = 2 ^ #x.toSet := by
    rw [mk_toSet_eq, ZFSet.card_powerset, Cardinal.lift_power, Cardinal.lift_ofNat, mk_toSet_eq]
  rw [hpow_eq]
  exact hle_prod.trans hprod_eq.le

private lemma hStar_equiv_powerset_of_infinite {x : ZFSet.{u}} (hx : x.toSet.Infinite) :
    Nonempty (HStar x ≃ x.powerset.toSet) := by
  rw [hStar_eq_hStarTC_of_infinite hx]
  exact Cardinal.eq.mp (le_antisymm (hStarTC_le_powerset_of_infinite hx)
    (powerset_le_hStarTC_of_infinite hx))

end CardinalHelpers

section FiniteBoundary

private def iterSingleton : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => {iterSingleton n}

private lemma iterSingleton_injective : Function.Injective (iterSingleton.{u}) := by
  have hrank : ∀ n : ℕ, (iterSingleton.{u} n).rank = n := by
    intro n
    induction n with
    | zero => simp [iterSingleton]
    | succ n ih =>
      simp [iterSingleton, ZFSet.rank_singleton, ih]
  intro m n h
  have := congrArg ZFSet.rank h
  rw [hrank, hrank] at this
  exact Nat.cast_injective this

private lemma card_iterSingleton_le_one (n : ℕ) : (iterSingleton.{u} n).card ≤ 1 := by
  cases n with
  | zero => simp [iterSingleton]
  | succ n => simp [iterSingleton]

private lemma mem_tc_iterSingleton_eq (n : ℕ) :
    ∀ z ∈ transitiveClosure ({iterSingleton.{u} n} : ZFSet.{u}), ∃ k ≤ n, z = iterSingleton.{u} k := by
  induction n with
  | zero =>
    intro z hz
    have htrans : ({(∅ : ZFSet.{u})} : ZFSet.{u}).IsTransitive := by
      intro w hw u hu
      rw [ZFSet.mem_singleton.mp hw] at hu
      exact (ZFSet.notMem_empty u hu).elim
    rw [iterSingleton, transitiveClosure_eq_self htrans, ZFSet.mem_singleton] at hz
    exact ⟨0, le_rfl, hz⟩
  | succ n ih =>
    have htrans : (insert (iterSingleton.{u} (n + 1))
        (transitiveClosure ({iterSingleton.{u} n} : ZFSet.{u}))).IsTransitive := by
      intro w hw u hu
      rcases ZFSet.mem_insert_iff.mp hw with rfl | hwtc
      · rw [iterSingleton, ZFSet.mem_singleton] at hu
        rw [hu]
        exact ZFSet.mem_insert_of_mem (iterSingleton.{u} (n + 1)) (mem_transitiveClosure_singleton_self _)
      · exact ZFSet.mem_insert_of_mem (iterSingleton.{u} (n + 1)) (isTransitive_transitiveClosure _ w hwtc hu)
    have hsub : transitiveClosure ({iterSingleton.{u} (n + 1)} : ZFSet.{u}) ⊆
        insert (iterSingleton.{u} (n + 1)) (transitiveClosure ({iterSingleton.{u} n} : ZFSet.{u})) :=
      transitiveClosure_min
        (fun w hw => by rw [ZFSet.mem_singleton.mp hw]; exact ZFSet.mem_insert _ _)
        htrans
    intro z hz
    rcases ZFSet.mem_insert_iff.mp (hsub hz) with rfl | hztc
    · exact ⟨n + 1, le_rfl, rfl⟩
    · obtain ⟨k, hkn, rfl⟩ := ih z hztc
      exact ⟨k, Nat.le_succ_of_le hkn, rfl⟩

private lemma hStar_empty : HStar (∅ : ZFSet.{u}) = {∅} := by
  ext y
  simp only [HStar, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hle : y.card ≤ (∅ : ZFSet.{u}).card :=
      (subnumerous_iff_card_le y ∅).mp (hy y (mem_transitiveClosure_singleton_self y))
    rw [ZFSet.card_empty, le_zero_iff] at hle
    apply ZFSet.ext
    intro w
    simp only [ZFSet.notMem_empty, iff_false]
    intro hw
    have h1 : (1 : Cardinal.{u}) ≤ y.card := by
      rw [← ZFSet.card_singleton (x := w)]
      exact ZFSet.card_mono (fun u hu => by rw [ZFSet.mem_singleton.mp hu]; exact hw)
    rw [hle] at h1
    exact not_le_of_gt zero_lt_one h1
  · rintro rfl z hz
    have htrans : ({(∅ : ZFSet.{u})} : ZFSet.{u}).IsTransitive := by
      intro w hw u hu
      rw [ZFSet.mem_singleton.mp hw] at hu
      exact (ZFSet.notMem_empty u hu).elim
    rw [transitiveClosure_eq_self htrans, ZFSet.mem_singleton] at hz
    subst hz
    exact ⟨Function.Embedding.refl _⟩

private lemma hStarTC_empty : HStarTC (∅ : ZFSet.{u}) = ∅ := by
  ext y
  simp only [HStarTC, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨e⟩
  have hmem := (e ⟨y, mem_transitiveClosure_singleton_self y⟩).2
  exact ZFSet.notMem_empty _ hmem

private lemma hStar_singleton_empty_infinite : (HStar ({∅} : ZFSet.{u})).Infinite := by
  refine Set.infinite_of_injective_forall_mem iterSingleton_injective fun n => ?_
  intro z hz
  obtain ⟨k, _, rfl⟩ := mem_tc_iterSingleton_eq n z hz
  rw [subnumerous_iff_card_le, ZFSet.card_singleton]
  exact card_iterSingleton_le_one k

private lemma hStarTC_singleton_empty : HStarTC ({∅} : ZFSet.{u}) = {∅} := by
  ext y
  simp only [HStarTC, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e⟩
    apply ZFSet.ext
    intro z
    simp only [ZFSet.notMem_empty, iff_false]
    intro hzy
    have hy_tc : y ∈ transitiveClosure ({y} : ZFSet.{u}) := mem_transitiveClosure_singleton_self y
    have hz_tc : z ∈ transitiveClosure ({y} : ZFSet.{u}) :=
      isTransitive_transitiveClosure {y} y hy_tc hzy
    have heq1 : (e ⟨z, hz_tc⟩).1 = ∅ := ZFSet.mem_singleton.mp (e ⟨z, hz_tc⟩).2
    have heq2 : (e ⟨y, hy_tc⟩).1 = ∅ := ZFSet.mem_singleton.mp (e ⟨y, hy_tc⟩).2
    have hsubeq : (⟨z, hz_tc⟩ : (transitiveClosure ({y} : ZFSet.{u})).toSet) = ⟨y, hy_tc⟩ :=
      e.injective (Subtype.ext (heq1.trans heq2.symm))
    have hzy_eq : z = y := congrArg Subtype.val hsubeq
    rw [hzy_eq] at hzy
    exact ZFSet.mem_irrefl y hzy
  · rintro rfl
    have htrans : ({(∅ : ZFSet.{u})} : ZFSet.{u}).IsTransitive := by
      intro w hw u hu
      rw [ZFSet.mem_singleton.mp hw] at hu
      exact (ZFSet.notMem_empty u hu).elim
    rw [transitiveClosure_eq_self htrans]
    exact ⟨Function.Embedding.refl _⟩

end FiniteBoundary

theorem OMA.solution : type_of% @OMA.S_mo_471289.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨subset_transitiveClosure x, isTransitive_transitiveClosure x,
      fun t hxt ht => transitiveClosure_min hxt ht⟩
  · exact hStarTC_subset_hStar
  · intro x hx
    exact ⟨hStar_eq_hStarTC_of_infinite hx, hStar_equiv_powerset_of_infinite hx⟩
  · exact ⟨hStar_empty, hStarTC_empty⟩
  · exact ⟨hStar_singleton_empty_infinite, hStarTC_singleton_empty⟩
