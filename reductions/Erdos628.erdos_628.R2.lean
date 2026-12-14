import FormalConjectures.ErdosProblems.«628»

/-! Reduction Erdos628.erdos_628.R2 of Erdős Problem 628
Credit: @aptimass
The complete-join and colouring arguments adapt the local proof of the
independence-number-two variant in Erdos628Alpha2. They hold for arbitrary finite graphs. -/

namespace OMA.R_Erdos628_erdos_628_R2

/-- Gallai's order bound for a vertex-critical graph with no nontrivial complete join. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    let χ := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∀ v ∈ W, χ (W.erase v) < χ W) →
    (∀ B ⊆ W, B.Nonempty → (W \ B).Nonempty →
      ¬ (∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q)) →
    2 * χ W ≤ W.card + 1

/-- The Tihany partition on the large, vertex-critical, join-indecomposable pieces. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    let χ := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∀ v ∈ W, χ (W.erase v) < χ W) →
    (∀ B ⊆ W, B.Nonempty → (W \ B).Nonempty →
      ¬ (∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q)) →
    2 * χ W ≤ W.card + 1 →
    (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < χ W) →
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = χ W + 1 →
      ∃ S ⊆ W, a ≤ χ S ∧ b ≤ χ (W \ S)

/-- The chromatic number of an induced finite set is the least image size of a proper colouring. -/
theorem color_minimum {V : Type*} [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q) ∧
      (W.image c).card = n} (G.induce (W : Set V)).chromaticNumber.toNat := by
  classical
  let J := G.induce (W : Set V)
  have lower (c : V → ℕ) (hc : ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q) :
      J.chromaticNumber.toNat ≤ (W.image c).card := by
    let C : J.Coloring (W.image c) := SimpleGraph.Coloring.mk
      (fun x => ⟨c x.val, Finset.mem_image_of_mem _ x.property⟩)
      (fun {x y} h eq => hc x x.property y y.property h (congrArg Subtype.val eq))
    have h := C.colorable.chromaticNumber_le
    rw [Fintype.card_coe] at h
    exact ENat.toNat_le_of_le_natCast h
  refine ⟨?_, fun n ⟨c, hc, e⟩ => e ▸ lower c hc⟩
  obtain ⟨C⟩ := J.colorable_chromaticNumber_of_fintype
  let c : V → ℕ := fun x => if hx : x ∈ W then (C ⟨x, hx⟩).val else 0
  have hc : ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q := by
    intro p hp q hq hadj
    simpa [c, hp, hq, Fin.ext_iff] using C.valid (v := ⟨p, hp⟩) (w := ⟨q, hq⟩) hadj
  have sub : W.image c ⊆ Finset.range J.chromaticNumber.toNat := by
    rintro n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
    simp [c, hv]
  exact ⟨c, hc, le_antisymm (by simpa using Finset.card_le_card sub) (lower c hc)⟩

set_option maxHeartbeats 1200000 in
theorem join_facts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (χ : Finset V → ℕ)
    (minimum : ∀ W, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q) ∧
      (W.image c).card = n} (χ W)) :
    (∀ {S W : Finset V}, S ⊆ W → χ S ≤ χ W) ∧
    (∀ A B : Finset V, χ (A ∪ B) ≤ χ A + χ B) ∧
    (∀ W : Finset V, W.Nonempty → (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < χ W) → 3 ≤ χ W) ∧
    (∀ A B : Finset V, (∀ p ∈ A, ∀ q ∈ B, G.Adj p q) →
      (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b ≤ χ B + 1 → ∃ S ⊆ B, a ≤ χ S ∧ b ≤ χ (B \ S)) →
      3 ≤ χ B → ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b ≤ χ A + χ B + 1 →
      ∃ S ⊆ A ∪ B, a ≤ χ S ∧ b ≤ χ ((A ∪ B) \ S)) := by
  classical
  let Proper := fun (W : Finset V) (c : V → ℕ) =>
    ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q
  let Splits := fun (W : Finset V) (a b : ℕ) => ∃ S ⊆ W, a ≤ χ S ∧ b ≤ χ (W \ S)
  have chi_le {W : Finset V} {c : V → ℕ} (h : Proper W c) : χ W ≤ (W.image c).card :=
    (minimum W).2 ⟨c, h, rfl⟩
  have chi_spec (W : Finset V) : ∃ c, Proper W c ∧ (W.image c).card = χ W := (minimum W).1
  have restrict {W S : Finset V} {c : V → ℕ} (h : Proper W c) (sub : S ⊆ W) : Proper S c :=
    fun p hp q hq => h p (sub hp) q (sub hq)
  have chi_mono {S W : Finset V} (h : S ⊆ W) :
      χ S ≤ χ W := by
    obtain ⟨c, hc, hcard⟩ := chi_spec W
    calc χ S ≤ (S.image c).card := chi_le (restrict hc h)
      _ ≤ (W.image c).card := Finset.card_le_card (Finset.image_subset_image h)
      _ = χ W := hcard
  have chi_empty : χ ∅ = 0 := by
    have h : χ ∅ ≤ ((∅ : Finset V).image fun _ => 0).card :=
      chi_le fun p hp => absurd hp (Finset.notMem_empty p)
    simpa using h
  have chi_singleton_le (v : V) : χ {v} ≤ 1 := by
    have h : χ {v} ≤ (({v} : Finset V).image fun _ => 0).card :=
      chi_le fun p hp q hq hpq =>
        absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm)
          (G.ne_of_adj hpq)
    simpa using h
  have chi_union_ge {A B : Finset V}
      (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q) : χ A + χ B ≤ χ (A ∪ B) := by
    obtain ⟨c, hc, hcard⟩ := chi_spec (A ∪ B)
    have hdisj : Disjoint (A.image c) (B.image c) := by
      rw [Finset.disjoint_left]
      intro γ hA hB
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 hB
      exact hc p (Finset.mem_union_left _ hp) q (Finset.mem_union_right _ hq) (hAB p hp q hq)
        hq'.symm
    calc χ A + χ B ≤ (A.image c).card + (B.image c).card :=
          Nat.add_le_add (chi_le (restrict hc Finset.subset_union_left))
            (chi_le (restrict hc Finset.subset_union_right))
      _ = ((A ∪ B).image c).card := by
          rw [Finset.image_union, Finset.card_union_of_disjoint hdisj]
      _ = χ (A ∪ B) := hcard
  have chi_union_le (A B : Finset V) :
      χ (A ∪ B) ≤ χ A + χ B := by
    obtain ⟨c₁, h₁, e₁⟩ := chi_spec A
    obtain ⟨c₂, h₂, e₂⟩ := chi_spec B
    have hc : Proper (A ∪ B) fun p => if p ∈ A then 2 * c₁ p else 2 * c₂ p + 1 := by
      intro p hp q hq hadj
      change ∀ p ∈ A, ∀ q ∈ A, G.Adj p q → c₁ p ≠ c₁ q at h₁
      change ∀ p ∈ B, ∀ q ∈ B, G.Adj p q → c₂ p ≠ c₂ q at h₂
      have := h₁ p
      have := h₂ p
      grind
    have himg : ((A ∪ B).image fun p => if p ∈ A then 2 * c₁ p else 2 * c₂ p + 1) ⊆
        (A.image c₁).image (fun n => 2 * n) ∪ (B.image c₂).image (fun n => 2 * n + 1) := by
      intro γ hγ
      simp only [Finset.mem_image, Finset.mem_union] at hγ ⊢
      grind
    calc χ (A ∪ B) ≤ _ := chi_le hc
      _ ≤ _ := Finset.card_le_card himg
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (A.image c₁).card + (B.image c₂).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = χ A + χ B := by rw [e₁, e₂]
  have exists_subset_chi_eq (A : Finset V) :
      ∀ i ≤ χ A, ∃ S ⊆ A, χ S = i := by
    induction A using Finset.induction_on with
    | empty =>
      intro i hi
      rw [chi_empty] at hi
      exact ⟨∅, subset_rfl, by rw [chi_empty]; omega⟩
    | insert v A _ ih =>
      intro i hi
      by_cases h : i ≤ χ A
      · obtain ⟨S, hS, e⟩ := ih i h
        exact ⟨S, hS.trans (Finset.subset_insert _ _), e⟩
      · refine ⟨insert v A, subset_rfl, ?_⟩
        have h1 := chi_union_le {v} A
        have h2 := chi_singleton_le v
        rw [← Finset.insert_eq] at h1
        omega
  have splits_general (A : Finset V) {i : ℕ}
      (hi : i ≤ χ A) : Splits A i (χ A - i) := by
    obtain ⟨S, hS, e⟩ := exists_subset_chi_eq A i hi
    refine ⟨S, hS, e.ge, ?_⟩
    have h := chi_union_le S (A \ S)
    rw [Finset.union_sdiff_of_subset hS] at h
    omega
  have splits_join {A B : Finset V}
      (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q) {a₁ b₁ a₂ b₂ : ℕ}
      (h₁ : Splits A a₁ b₁) (h₂ : Splits B a₂ b₂) : Splits (A ∪ B) (a₁ + a₂) (b₁ + b₂) := by
    obtain ⟨S₁, hS₁, ha₁, hb₁⟩ := h₁
    obtain ⟨S₂, hS₂, ha₂, hb₂⟩ := h₂
    have hdisj : ∀ p ∈ A, p ∉ B := fun p hpA hpB => G.irrefl (hAB p hpA p hpB)
    refine ⟨S₁ ∪ S₂, Finset.union_subset_union hS₁ hS₂, ?_, ?_⟩
    · have := chi_union_ge (A := S₁) (B := S₂) fun p hp q hq =>
        hAB p (hS₁ hp) q (hS₂ hq)
      omega
    · have h1 := chi_union_ge (A := A \ S₁) (B := B \ S₂) fun p hp q hq =>
        hAB p (Finset.mem_sdiff.1 hp).1 q (Finset.mem_sdiff.1 hq).1
      have h2 : (A \ S₁) ∪ (B \ S₂) ⊆ (A ∪ B) \ (S₁ ∪ S₂) := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · obtain ⟨hA, hn⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hA, fun h =>
            (Finset.mem_union.mp h).elim hn (fun hs => hdisj v hA (hS₂ hs))⟩
        · obtain ⟨hB, hn⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hB, fun h =>
            (Finset.mem_union.mp h).elim (fun hs => hdisj v (hS₁ hs) hB) hn⟩
      have h3 := chi_mono h2
      omega
  have join_step {A B : Finset V}
      (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q)
      (hB : ∀ a b, 2 ≤ a → 2 ≤ b → a + b ≤ χ B + 1 → Splits B a b) (hB3 : 3 ≤ χ B)
      {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ χ A + χ B + 1) :
      Splits (A ∪ B) a b := by
    obtain ⟨i, hi⟩ : ∃ i, i = min (a - 2) (χ A) := ⟨_, rfl⟩
    have h₁ := splits_general A (i := i) (by omega)
    have h₂ := hB (a - i) (χ B + 1 - (a - i)) (by omega) (by omega) (by omega)
    obtain ⟨S, hS, h1, h2⟩ := splits_join hAB h₁ h₂
    exact ⟨S, hS, by omega, by omega⟩
  have three_le_chi {W : Finset V}
      (hne : W.Nonempty) (hcl : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < χ W) :
      3 ≤ χ W := by
    obtain ⟨q, hq⟩ := hne
    have h1 := hcl {q} (Finset.singleton_subset_iff.2 hq) (by simp)
    rw [Finset.card_singleton] at h1
    by_contra hlt
    have hprop : Proper W fun _ => 0 := by
      intro x hx y hy hxy
      have h2 := hcl {x, y} (by simp [Finset.insert_subset_iff, hx, hy]) (by
        rw [Finset.coe_pair, SimpleGraph.isClique_pair]
        exact fun _ => hxy)
      rw [Finset.card_pair (G.ne_of_adj hxy)] at h2
      omega
    have h3 := chi_le hprop
    rw [Finset.image_const ⟨q, hq⟩, Finset.card_singleton] at h3
    omega
  exact ⟨chi_mono, chi_union_le, fun _ => three_le_chi, fun _ _ cross localSplit low _ _ =>
    join_step cross localSplit low⟩

theorem finite_ground_case (orderBound : H1) (primeSplit : H2) (V : Type) [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hχ : G.chromaticNumber = (k : ℕ∞)) (free : G.CliqueFree k)
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b = k + 1) :
    ∃ s : Set V, (a : ℕ∞) ≤ (G.induce s).chromaticNumber ∧
      (b : ℕ∞) ≤ (G.induce sᶜ).chromaticNumber := by
  classical
  let χ := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
  obtain ⟨mono, union_le, three, join_step⟩ := join_facts G χ (color_minimum G)
  have split (W : Finset V) : (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < χ W) →
      ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i + j ≤ χ W + 1 →
        ∃ S ⊆ W, i ≤ χ S ∧ j ≤ χ (W \ S) := by
    induction W using Finset.strongInduction with
    | H W ih =>
      intro gap i j hi hj hij
      by_cases crit : ∀ v ∈ W, χ (W.erase v) < χ W
      · by_cases prime : ∀ B ⊆ W, B.Nonempty → (W \ B).Nonempty →
            ¬ (∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q)
        · have large := orderBound V G W crit prime
          obtain ⟨S, sub, left, right⟩ :=
            primeSplit V G W crit prime large gap i (χ W + 1 - i) hi (by omega)
              (show i + (χ W + 1 - i) = χ W + 1 by omega)
          exact ⟨S, sub, left, (show j ≤ χ W + 1 - i by omega).trans right⟩
        · simp only [not_forall] at prime
          obtain ⟨B, sub, neB, neA, noMissing⟩ := prime
          have cross : ∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q := fun p hp q hq =>
            by_contra fun h => noMissing ⟨p, hp, q, hq, h⟩
          have cover : W \ B ∪ B = W := Finset.sdiff_union_of_subset sub
          have sum_le := union_le (W \ B) B
          rw [cover] at sum_le
          have ltB : B ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
            rintro rfl
            simp at neA⟩
          have ltA : W \ B ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, by
            intro eq
            obtain ⟨x, hx⟩ := neB
            exact (Finset.mem_sdiff.mp (eq.symm ▸ sub hx : x ∈ W \ B)).2 hx⟩
          by_cases gapB : ∀ Q ⊆ B, G.IsClique (Q : Set V) → Q.card < χ B
          · have h := join_step _ _ cross (ih B ltB gapB) (three B neB gapB) i j hi hj (by omega)
            rwa [cover] at h
          · simp only [not_forall, not_lt] at gapB
            obtain ⟨QB, subQB, clQB, sizeQB⟩ := gapB
            have gapA : ∀ Q ⊆ W \ B, G.IsClique (Q : Set V) → Q.card < χ (W \ B) := by
              intro Q subQ clQ
              have disj : Disjoint Q QB := Finset.disjoint_left.mpr fun x hx hy =>
                (Finset.mem_sdiff.mp (subQ hx)).2 (subQB hy)
              have cl : G.IsClique ((Q ∪ QB : Finset V) : Set V) := by
                intro p hp q hq hpq
                rw [Finset.mem_coe, Finset.mem_union] at hp hq
                rcases hp with hp | hp <;> rcases hq with hq | hq
                · exact clQ hp hq hpq
                · exact cross p (subQ hp) q (subQB hq)
                · exact (cross q (subQ hq) p (subQB hp)).symm
                · exact clQB hp hq hpq
              have h := gap (Q ∪ QB)
                (Finset.union_subset (subQ.trans Finset.sdiff_subset) (subQB.trans sub)) cl
              rw [Finset.card_union_of_disjoint disj] at h
              omega
            have h := join_step B (W \ B) (fun p hp q hq => (cross q hq p hp).symm)
              (ih _ ltA gapA) (three _ neA gapA) i j hi hj (by omega)
            rwa [Finset.union_comm, cover] at h
      · simp only [not_forall, not_lt] at crit
        obtain ⟨v, hv, le⟩ := crit
        have smaller := Finset.erase_ssubset hv
        obtain ⟨S, sub, left, right⟩ := ih _ smaller
          (fun Q hQ hcl => (gap Q (hQ.trans smaller.subset) hcl).trans_le le)
          i j hi hj (by omega)
        exact ⟨S, sub.trans smaller.subset, left,
          right.trans (mono (Finset.sdiff_subset_sdiff smaller.subset subset_rfl))⟩
  have full : χ Finset.univ = k := by
    have eq : (G.induce (Finset.univ : Finset V)).chromaticNumber = G.chromaticNumber := by
      refine le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom
        ⟨fun x => x.val, fun h => h⟩) (SimpleGraph.chromaticNumber_mono_of_hom
        ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun h => h⟩)
    simp [χ, eq, hχ]
  have gap : ∀ Q ⊆ (Finset.univ : Finset V), G.IsClique (Q : Set V) → Q.card < χ Finset.univ := by
    intro Q _ hQ
    rw [full]
    by_contra! le
    obtain ⟨T, sub, card⟩ := Finset.exists_subset_card_eq le
    exact free T ⟨hQ.subset (Finset.coe_subset.mpr sub), card⟩
  obtain ⟨S, _, left, right⟩ := split Finset.univ gap a b ha hb (by omega)
  have lift {T : Finset V} {n : ℕ} (low : n ≤ χ T) :
      (n : ℕ∞) ≤ (G.induce (T : Set V)).chromaticNumber :=
    (Nat.cast_le.mpr low).trans (ENat.natCast_toNat_le_self _)
  refine ⟨(S : Set V), lift left, ?_⟩
  have hc : ((Finset.univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by ext x; simp
  exact hc ▸ lift right

theorem main : H1 → H2 → type_of% @Erdos628.erdos_628 := by
  intro h₁ h₂ V _ G k hχ free a b ha hb hab
  classical
  let e := Fintype.equivFin V
  let J := G.comap e.symm
  have eq : J.chromaticNumber = G.chromaticNumber := by
    refine le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom ⟨e.symm, fun h => h⟩)
      (SimpleGraph.chromaticNumber_mono_of_hom ⟨e, fun {x y} h => ?_⟩)
    simpa [J] using h
  have cl : J.CliqueFree k := SimpleGraph.CliqueFree.comap
    ⟨SimpleGraph.Hom.toCopy ⟨e.symm, fun h => h⟩ e.symm.injective⟩ free
  obtain ⟨S, left, right⟩ := finite_ground_case h₁ h₂ _ J k (eq.trans hχ) cl a b ha hb hab
  refine ⟨e ⁻¹' S, left.trans (SimpleGraph.chromaticNumber_mono_of_hom ?_),
    right.trans (SimpleGraph.chromaticNumber_mono_of_hom ?_)⟩
  · exact ⟨fun x => ⟨e.symm x.val, by
      change e (e.symm x.val) ∈ S
      simpa only [Equiv.apply_symm_apply] using (show x.val ∈ S from x.property)⟩, fun h => h⟩
  · exact ⟨fun x => ⟨e.symm x.val, by
      change e (e.symm x.val) ∉ S
      simpa only [Equiv.apply_symm_apply] using (show x.val ∉ S from x.property)⟩, fun h => h⟩

end OMA.R_Erdos628_erdos_628_R2
