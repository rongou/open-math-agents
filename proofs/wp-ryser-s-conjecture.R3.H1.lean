import OMAReductions.R_wp_ryser_s_conjecture_R3

-- Credit: @bigdegenenergy

open Finset

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R3.H1 := by
  intro V _ _ part H hH
  classical
  let A : Finset V := univ.filter (fun v => part v = 0)
  let B : Finset V := univ.filter (fun v => part v = 1)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro v hvA hvB
    simp only [A, B, mem_filter, mem_univ, true_and] at hvA hvB
    exact absurd (hvA.symm.trans hvB) (by decide)
  have h_edge_iff : ∀ u ∈ A, ∀ w ∈ B, ({u, w} ∈ H ↔ ∃ e ∈ H, u ∈ e ∧ w ∈ e) := by
    intro u hu w hw
    constructor
    · intro hmem
      exact ⟨{u, w}, hmem, mem_insert_self u _, mem_insert_of_mem (mem_singleton_self w)⟩
    · rintro ⟨e, heH, hue, hwe⟩
      simp only [A, B, mem_filter, mem_univ, true_and] at hu hw
      have he_eq : e = {u, w} := by
        ext x
        constructor
        · intro hxe
          rcases (by omega : part x = 0 ∨ part x = 1) with hpx | hpx
          · have := (hH e heH 0).unique ⟨hxe, hpx⟩ ⟨hue, hu⟩
            simp [this]
          · have := (hH e heH 1).unique ⟨hxe, hpx⟩ ⟨hwe, hw⟩
            simp [this]
        · intro hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hue
          · rw [mem_singleton.mp hx]
            exact hwe
      rwa [← he_eq]
  let adj (u : V) : Finset V := B.filter (fun w => {u, w} ∈ H)
  let N (X : Finset V) : Finset V := X.biUnion adj
  have hNB : ∀ X, N X ⊆ B := by
    intro X w hw
    obtain ⟨u, _, hwu⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hwu).1
  let score (X : Finset V) : ℤ := (X.card : ℤ) - ((N X).card : ℤ)
  have hpow : A.powerset.Nonempty := ⟨∅, empty_mem_powerset A⟩
  obtain ⟨S, hS_pow, hS_max⟩ := exists_max_image A.powerset score hpow
  have hSA : S ⊆ A := mem_powerset.mp hS_pow
  let T : Finset V := (A \ S) ∪ N S
  have hT_trans : ∀ e ∈ H, (e ∩ T).Nonempty := by
    intro e heH
    obtain ⟨u, ⟨hue, hu0⟩, _⟩ := hH e heH 0
    obtain ⟨w, ⟨hwe, hw1⟩, _⟩ := hH e heH 1
    have huA : u ∈ A := mem_filter.mpr ⟨mem_univ u, hu0⟩
    have hwB : w ∈ B := mem_filter.mpr ⟨mem_univ w, hw1⟩
    by_cases huS : u ∈ S
    · refine ⟨w, mem_inter.mpr ⟨hwe, mem_union_right _ ?_⟩⟩
      refine mem_biUnion.mpr ⟨u, huS, mem_filter.mpr ⟨hwB, ?_⟩⟩
      exact (h_edge_iff u huA w hwB).mpr ⟨e, heH, hue, hwe⟩
    · exact ⟨u, mem_inter.mpr ⟨hue, mem_union_left _ (mem_sdiff.mpr ⟨huA, huS⟩)⟩⟩
  let t₁ (u : {u : V // u ∈ A \ S}) : Finset V := adj u.1 \ N S
  have hHall₁ : ∀ X' : Finset {u : V // u ∈ A \ S}, X'.card ≤ (X'.biUnion t₁).card := by
    intro X'
    let X : Finset V := X'.image Subtype.val
    have hX_sub : X ⊆ A \ S := by
      intro u hu
      obtain ⟨u', _, rfl⟩ := mem_image.mp hu
      exact u'.2
    have hX_card : X'.card = X.card := (card_image_of_injective X' Subtype.val_injective).symm
    have hbi : X'.biUnion t₁ = N X \ N S := by
      ext w
      simp only [mem_biUnion, mem_sdiff, t₁, N, X, mem_image, Subtype.exists]
      constructor
      · rintro ⟨u, hu, huX', hwu, hwNS⟩
        exact ⟨⟨u, ⟨u, hu, huX', rfl⟩, hwu⟩, hwNS⟩
      · rintro ⟨⟨u, ⟨u', hu', hu'X', rfl⟩, hwu⟩, hwNS⟩
        exact ⟨u', hu', hu'X', hwu, hwNS⟩
    have hSX_pow : S ∪ X ∈ A.powerset :=
      mem_powerset.mpr (union_subset hSA (hX_sub.trans sdiff_subset))
    have hmax := hS_max (S ∪ X) hSX_pow
    have hSX_disj : Disjoint S X := by
      rw [disjoint_right]
      intro u huX huS
      exact (mem_sdiff.mp (hX_sub huX)).2 huS
    have hcard_SX : (S ∪ X).card = S.card + X.card := card_union_of_disjoint hSX_disj
    have hN_union : N (S ∪ X) = N S ∪ N X := union_biUnion
    have hcard_N : (N (S ∪ X)).card = (N S).card + (N X \ N S).card := by
      rw [hN_union, ← union_sdiff_self_eq_union]
      exact card_union_of_disjoint disjoint_sdiff_self_right
    rw [hX_card, hbi]
    dsimp only [score] at hmax
    omega
  obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t₁).mp hHall₁
  let t₂ (w : {w : V // w ∈ N S}) : Finset V := S.filter (fun u => w.1 ∈ adj u)
  have hHall₂ : ∀ Y' : Finset {w : V // w ∈ N S}, Y'.card ≤ (Y'.biUnion t₂).card := by
    intro Y'
    let Y : Finset V := Y'.image Subtype.val
    let Z : Finset V := Y'.biUnion t₂
    have hY_sub : Y ⊆ N S := by
      intro w hw
      obtain ⟨w', _, rfl⟩ := mem_image.mp hw
      exact w'.2
    have hZ_sub : Z ⊆ S := by
      intro u hu
      obtain ⟨w', _, huw⟩ := mem_biUnion.mp hu
      exact (mem_filter.mp huw).1
    have hY_card : Y'.card = Y.card := (card_image_of_injective Y' Subtype.val_injective).symm
    have hNSZ_sub : N (S \ Z) ⊆ N S \ Y := by
      intro w hw
      obtain ⟨u, huSZ, hwu⟩ := mem_biUnion.mp hw
      have huS : u ∈ S := (mem_sdiff.mp huSZ).1
      have huZ : u ∉ Z := (mem_sdiff.mp huSZ).2
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u, huS, hwu⟩, ?_⟩
      intro hwY
      obtain ⟨w', hw'Y', rfl⟩ := mem_image.mp hwY
      apply huZ
      exact mem_biUnion.mpr ⟨w', hw'Y', mem_filter.mpr ⟨huS, hwu⟩⟩
    have hSZ_pow : S \ Z ∈ A.powerset := mem_powerset.mpr (sdiff_subset.trans hSA)
    have hmax := hS_max (S \ Z) hSZ_pow
    have hcard_SZ : (S \ Z).card + Z.card = S.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hZ_sub]
    have hcard_NSY : (N S \ Y).card + Y.card = (N S).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hY_sub]
    have hcard_NSZ : (N (S \ Z)).card ≤ (N S \ Y).card := card_le_card hNSZ_sub
    rw [hY_card]
    change Y.card ≤ Z.card
    dsimp only [score] at hmax
    omega
  obtain ⟨f₂, hf₂_inj, hf₂_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t₂).mp hHall₂
  let M₁ : Finset (Finset V) := (A \ S).attach.image (fun u => {u.1, f₁ u})
  let M₂ : Finset (Finset V) := (N S).attach.image (fun w => {f₂ w, w.1})
  let M : Finset (Finset V) := M₁ ∪ M₂
  refine ⟨T, hT_trans, M, ?_, ?_, ?_⟩
  · intro e heM
    rcases mem_union.mp heM with he₁ | he₂
    · obtain ⟨u, _, rfl⟩ := mem_image.mp he₁
      have hfu := (mem_sdiff.mp (hf₁_mem u)).1
      exact (mem_filter.mp hfu).2
    · obtain ⟨w, _, rfl⟩ := mem_image.mp he₂
      have hfw := (mem_filter.mp (hf₂_mem w)).2
      exact (mem_filter.mp hfw).2
  · intro e heM f hfM hef
    have hdisj_pair : ∀ {a₁ b₁ a₂ b₂ : V}, a₁ ∈ A → a₂ ∈ A → b₁ ∈ B → b₂ ∈ B →
        a₁ ≠ a₂ → b₁ ≠ b₂ → Disjoint ({a₁, b₁} : Finset V) {a₂, b₂} := by
      intro a₁ b₁ a₂ b₂ ha₁ ha₂ hb₁ hb₂ ha_ne hb_ne
      rw [disjoint_left]
      intro x hx₁ hx₂
      rcases mem_insert.mp hx₁ with rfl | hx₁
      · rcases mem_insert.mp hx₂ with rfl | hx₂
        · exact ha_ne rfl
        · rw [mem_singleton.mp hx₂] at ha₁
          exact disjoint_left.mp hAB ha₁ hb₂
      · rcases mem_singleton.mp hx₁ with rfl
        rcases mem_insert.mp hx₂ with h | hx₂
        · rw [← h] at ha₂
          exact disjoint_left.mp hAB ha₂ hb₁
        · exact hb_ne (mem_singleton.mp hx₂)
    rcases mem_union.mp heM with he₁ | he₂ <;> rcases mem_union.mp hfM with hf₁ | hf₂
    · obtain ⟨u₁, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨u₂, _, rfl⟩ := mem_image.mp hf₁
      have hu_ne : u₁ ≠ u₂ := fun h => hef (by subst h; rfl)
      have hu₁A : u₁.1 ∈ A := (mem_sdiff.mp u₁.2).1
      have hu₂A : u₂.1 ∈ A := (mem_sdiff.mp u₂.2).1
      have hf₁B : f₁ u₁ ∈ B := (mem_filter.mp (mem_sdiff.mp (hf₁_mem u₁)).1).1
      have hf₂B : f₁ u₂ ∈ B := (mem_filter.mp (mem_sdiff.mp (hf₁_mem u₂)).1).1
      exact hdisj_pair hu₁A hu₂A hf₁B hf₂B (Subtype.coe_ne_coe.mpr hu_ne) (hf₁_inj.ne hu_ne)
    · obtain ⟨u, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨w, _, rfl⟩ := mem_image.mp hf₂
      have huA : u.1 ∈ A := (mem_sdiff.mp u.2).1
      have hfwA : f₂ w ∈ A := hSA (mem_filter.mp (hf₂_mem w)).1
      have hfuB : f₁ u ∈ B := (mem_filter.mp (mem_sdiff.mp (hf₁_mem u)).1).1
      have hwB : w.1 ∈ B := hNB S w.2
      have ha_ne : u.1 ≠ f₂ w := fun h => (mem_sdiff.mp u.2).2 (h ▸ (mem_filter.mp (hf₂_mem w)).1)
      have hb_ne : f₁ u ≠ w.1 := fun h => (mem_sdiff.mp (hf₁_mem u)).2 (h ▸ w.2)
      exact hdisj_pair huA hfwA hfuB hwB ha_ne hb_ne
    · obtain ⟨w, _, rfl⟩ := mem_image.mp he₂
      obtain ⟨u, _, rfl⟩ := mem_image.mp hf₁
      have huA : u.1 ∈ A := (mem_sdiff.mp u.2).1
      have hfwA : f₂ w ∈ A := hSA (mem_filter.mp (hf₂_mem w)).1
      have hfuB : f₁ u ∈ B := (mem_filter.mp (mem_sdiff.mp (hf₁_mem u)).1).1
      have hwB : w.1 ∈ B := hNB S w.2
      have ha_ne : f₂ w ≠ u.1 := fun h => (mem_sdiff.mp u.2).2 (h ▸ (mem_filter.mp (hf₂_mem w)).1)
      have hb_ne : w.1 ≠ f₁ u := fun h => (mem_sdiff.mp (hf₁_mem u)).2 (h ▸ w.2)
      exact hdisj_pair hfwA huA hwB hfuB ha_ne hb_ne
    · obtain ⟨w₁, _, rfl⟩ := mem_image.mp he₂
      obtain ⟨w₂, _, rfl⟩ := mem_image.mp hf₂
      have hw_ne : w₁ ≠ w₂ := fun h => hef (by subst h; rfl)
      have hfw₁A : f₂ w₁ ∈ A := hSA (mem_filter.mp (hf₂_mem w₁)).1
      have hfw₂A : f₂ w₂ ∈ A := hSA (mem_filter.mp (hf₂_mem w₂)).1
      have hw₁B : w₁.1 ∈ B := hNB S w₁.2
      have hw₂B : w₂.1 ∈ B := hNB S w₂.2
      exact hdisj_pair hfw₁A hfw₂A hw₁B hw₂B (hf₂_inj.ne hw_ne) (Subtype.coe_ne_coe.mpr hw_ne)
  · have hM₁_card : M₁.card = (A \ S).card := by
      rw [← card_attach (s := A \ S)]
      apply card_image_of_injective
      intro u₁ u₂ heq
      dsimp only at heq
      have hu₁A : u₁.1 ∈ A := (mem_sdiff.mp u₁.2).1
      have hmem : u₁.1 ∈ ({u₂.1, f₁ u₂} : Finset V) := heq ▸ mem_insert_self u₁.1 _
      rcases mem_insert.mp hmem with h | h
      · exact Subtype.ext h
      · have hf₂B : f₁ u₂ ∈ B := (mem_filter.mp (mem_sdiff.mp (hf₁_mem u₂)).1).1
        rw [mem_singleton.mp h] at hu₁A
        exact absurd hu₁A (disjoint_right.mp hAB hf₂B)
    have hM₂_card : M₂.card = (N S).card := by
      rw [← card_attach (s := N S)]
      apply card_image_of_injective
      intro w₁ w₂ heq
      dsimp only at heq
      have hw₁B : w₁.1 ∈ B := hNB S w₁.2
      have hmem : w₁.1 ∈ ({f₂ w₂, w₂.1} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hmem with h | h
      · have hfw₂A : f₂ w₂ ∈ A := hSA (mem_filter.mp (hf₂_mem w₂)).1
        rw [h] at hw₁B
        exact absurd hfw₂A (disjoint_right.mp hAB hw₁B)
      · exact Subtype.ext (mem_singleton.mp h)
    have hM_disj : Disjoint M₁ M₂ := by
      rw [disjoint_left]
      intro e he₁ he₂
      obtain ⟨u, _, rfl⟩ := mem_image.mp he₁
      obtain ⟨w, _, heq⟩ := mem_image.mp he₂
      have huA : u.1 ∈ A := (mem_sdiff.mp u.2).1
      have hmem : u.1 ∈ ({f₂ w, w.1} : Finset V) := heq ▸ mem_insert_self u.1 _
      rcases mem_insert.mp hmem with h | h
      · exact (mem_sdiff.mp u.2).2 (h ▸ (mem_filter.mp (hf₂_mem w)).1)
      · have hwB : w.1 ∈ B := hNB S w.2
        rw [mem_singleton.mp h] at huA
        exact disjoint_left.mp hAB huA hwB
    have hT_disj : Disjoint (A \ S) (N S) :=
      hAB.mono sdiff_subset (hNB S)
    rw [card_union_of_disjoint hT_disj, card_union_of_disjoint hM_disj, hM₁_card, hM₂_card]
