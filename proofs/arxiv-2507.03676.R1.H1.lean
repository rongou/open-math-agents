import OMAReductions.R_arxiv_2507_03676_R1

/-!
Step H1 of reduction R1 for arxiv-2507.03676: the extension threshold for Δ = 1 is 1/2.
Credit: @bigdegenenergy.

Upper bound: start from any injective extension of the partial embedding and repair bad
matching edges one at a time by a swap; a counting argument (two degrees above n/2)
always provides a good swap partner.
Lower bound: for d < 1/2 the complete bipartite graph with parts k-1 and k+1 does not
contain a perfect matching on 2k vertices.
-/

namespace OMA.P_arxiv_2507_03676_R1_H1

open Classical

lemma card_pre {n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n → Fin n)
    (hg : Function.Injective g) (u : Fin n) :
    (Finset.univ.filter (fun z => G.Adj u (g z))).card = (G.neighborSet u).ncard := by
  have hb : Function.Bijective g := Finite.injective_iff_bijective.mp hg
  have h1 : G.neighborSet u = ↑((Finset.univ.filter (fun z => G.Adj u (g z))).image g) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨z, rfl⟩ := hb.2 w
      exact ⟨z, h, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  rw [h1, Set.ncard_coe_finset, Finset.card_image_of_injective _ hg]

lemma uniq {n : ℕ} (H : SimpleGraph (Fin n)) (hH : ∀ v, (H.neighborSet v).ncard ≤ 1)
    {a b c : Fin n} (hb : H.Adj a b) (hc : H.Adj a c) : b = c :=
  (Set.ncard_le_one_iff (Set.toFinite _)).mp (hH a) hb hc

noncomputable def bad {n : ℕ} (G H : SimpleGraph (Fin n)) (g : Fin n → Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ y, H.Adj x y ∧ ¬ G.Adj (g x) (g y))

lemma swap_step {n : ℕ} (G H : SimpleGraph (Fin n)) (hH : ∀ v, (H.neighborSet v).ncard ≤ 1)
    (S : Finset (Fin n)) (g : Fin n → Fin n) (hg : Function.Injective g)
    (x y : Fin n) (hxy : H.Adj x y) (hbad : ¬ G.Adj (g x) (g y)) (hy : y ∉ S)
    (hbig : (S.card : ℝ) + 2 <
      ((G.neighborSet (g x)).ncard : ℝ) + ((G.neighborSet (g y)).ncard : ℝ) - n) :
    ∃ g' : Fin n → Fin n, Function.Injective g' ∧ (∀ t ∈ S, g' t = g t) ∧
      bad G H g' ⊆ (bad G H g).erase x := by
  let A := Finset.univ.filter (fun z => G.Adj (g x) (g z))
  let Av := Finset.univ.filter (fun z => G.Adj (g y) (g z))
  let C := Finset.univ.filter (fun z => ¬ G.Adj (g y) (g z))
  let B := Finset.univ.filter (fun z => ∃ w, H.Adj z w ∧ ¬ G.Adj (g y) (g w))
  have hA : A.card = (G.neighborSet (g x)).ncard := card_pre G g hg (g x)
  have hAv : Av.card = (G.neighborSet (g y)).ncard := card_pre G g hg (g y)
  have hCAv : Av.card + C.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun z => G.Adj (g y) (g z))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  let p : Fin n → Fin n := fun w => if h : ∃ z, H.Adj w z then h.choose else w
  have hp : ∀ w z, H.Adj w z → p w = z := by
    intro w z hwz
    have h : ∃ z, H.Adj w z := ⟨z, hwz⟩
    simp only [p, dif_pos h]
    exact uniq H hH h.choose_spec hwz
  have hBC : B ⊆ C.image p := by
    intro z hz
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨w, hzw, hw⟩ := hz
    rw [Finset.mem_image]
    exact ⟨w, by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; exact hw,
      hp w z hzw.symm⟩
  have hBcard : B.card ≤ C.card := (Finset.card_le_card hBC).trans Finset.card_image_le
  have hex : ∃ z ∈ A, z ∉ S ∧ z ≠ x ∧ z ≠ y ∧ z ∉ B := by
    by_contra hne
    push_neg at hne
    have hsub : A ⊆ S ∪ ({x, y} ∪ B) := by
      intro z hz
      by_cases h1 : z ∈ S
      · exact Finset.mem_union_left _ h1
      by_cases h2 : z = x
      · simp [h2]
      by_cases h3 : z = y
      · simp [h3]
      have := hne z hz h1 h2 h3
      simp [this]
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le S ({x, y} ∪ B)
    have c3 := Finset.card_union_le ({x, y} : Finset (Fin n)) B
    have c4 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have h5 : (A.card : ℝ) ≤ S.card + 2 + C.card := by
      have : A.card ≤ S.card + 2 + C.card := by omega
      exact_mod_cast this
    have hc : (Av.card : ℝ) + C.card = n := by exact_mod_cast hCAv
    rw [hA] at h5
    rw [hAv] at hc
    linarith
  obtain ⟨z, hzA, hzS, hzx, hzy, hzB⟩ := hex
  have hzA' : G.Adj (g x) (g z) := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hzA
    exact hzA
  have hzB' : ∀ w, H.Adj z w → G.Adj (g y) (g w) := by
    intro w hw
    by_contra hc
    exact hzB (by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hw, hc⟩)
  have hxy' : x ≠ y := H.ne_of_adj hxy
  refine ⟨fun t => g (Equiv.swap y z t), hg.comp (Equiv.injective _), ?_, ?_⟩
  · intro t ht
    have h1 : t ≠ y := fun h => hy (h ▸ ht)
    have h2 : t ≠ z := fun h => hzS (h ▸ ht)
    simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro t ht
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨w, htw, hbw⟩ := ht
    by_cases htx : t = x
    · subst htx
      have hw : w = y := uniq H hH htw hxy
      subst hw
      rw [Equiv.swap_apply_of_ne_of_ne hxy' hzx.symm, Equiv.swap_apply_left] at hbw
      exact absurd hzA' hbw
    by_cases hty : t = y
    · subst hty
      have hw : w = x := uniq H hH htw hxy.symm
      subst hw
      rw [Equiv.swap_apply_of_ne_of_ne hxy' hzx.symm, Equiv.swap_apply_left] at hbw
      exact absurd hzA'.symm hbw
    by_cases htz : t = z
    · subst htz
      have hwy : w ≠ y := by
        intro h
        subst h
        exact hzx (uniq H hH htw.symm hxy.symm)
      have hwz : w ≠ t := (H.ne_of_adj htw).symm
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwy hwz] at hbw
      exact absurd (hzB' w htw) hbw
    rw [Equiv.swap_apply_of_ne_of_ne hty htz] at hbw
    by_cases hwz : w = z
    · subst hwz
      rw [Equiv.swap_apply_right] at hbw
      exact absurd (hzB' t htw.symm).symm hbw
    by_cases hwy : w = y
    · subst hwy
      exact absurd (uniq H hH htw.symm hxy.symm) htx
    rw [Equiv.swap_apply_of_ne_of_ne hwy hwz] at hbw
    rw [Finset.mem_erase]
    refine ⟨htx, ?_⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, htw, hbw⟩

theorem upper : OMA.S_arxiv_2507_03676.ExtensionAt 1 ((1 : ℝ) / 2) := by
  intro γ hγ
  refine ⟨γ, hγ, ⌈2 / γ⌉₊ + 1, ?_⟩
  intro n hn G H hG hH S f hS hf
  have hn' : 2 < γ * n := by
    have h1 : (2 / γ) ≤ (⌈2 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / γ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    have h3 : 2 / γ < n := by linarith
    rw [div_lt_iff₀ hγ] at h3
    linarith
  let f' : Fin n → Fin n := fun t => if h : t ∈ S then f ⟨t, h⟩ else t
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset (Fin n))) (s := S) (f := f') (by simp)
    (Finset.subset_univ _) (by
      intro a ha b hb hab
      have ha' : a ∈ S := Finset.mem_coe.mp ha
      have hb' : b ∈ S := Finset.mem_coe.mp hb
      simp only [f', dif_pos ha', dif_pos hb'] at hab
      have := f.injective hab
      exact congrArg Subtype.val this)
  let g0 : Fin n → Fin n := fun t => (e t : Fin n)
  have hg0 : Function.Injective g0 := fun a b h => e.injective (Subtype.ext h)
  have hg0S : ∀ t (ht : t ∈ S), g0 t = f ⟨t, ht⟩ := by
    intro t ht
    have := he t ht
    simp only [g0, this, f', dif_pos ht]
  have step : ∀ g : Fin n → Fin n, Function.Injective g →
      (∀ t (ht : t ∈ S), g t = f ⟨t, ht⟩) → ∀ x ∈ bad G H g,
      ∃ g' : Fin n → Fin n, Function.Injective g' ∧ (∀ t (ht : t ∈ S), g' t = f ⟨t, ht⟩) ∧
        (bad G H g').card < (bad G H g).card := by
    intro g hg hgS x hx
    have hx' := hx
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    obtain ⟨y, hxy, hb⟩ := hx'
    have big : ∀ a b : Fin n, (S.card : ℝ) + 2 <
        ((G.neighborSet (g a)).ncard : ℝ) + ((G.neighborSet (g b)).ncard : ℝ) - n := by
      intro a b
      have := hG (g a)
      have := hG (g b)
      linarith
    by_cases hy : y ∈ S
    · by_cases hxS : x ∈ S
      · exfalso
        apply hb
        rw [hgS x hxS, hgS y hy]
        exact hf ⟨x, hxS⟩ ⟨y, hy⟩ hxy
      · have hy' : y ∈ bad G H g := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, hxy.symm, fun h => hb h.symm⟩
        obtain ⟨g', hg', hg'S, hsub⟩ := swap_step G H hH S g hg y x hxy.symm
          (fun h => hb h.symm) hxS (big y x)
        refine ⟨g', hg', fun t ht => (hg'S t ht).trans (hgS t ht), ?_⟩
        exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hy')
    · obtain ⟨g', hg', hg'S, hsub⟩ := swap_step G H hH S g hg x y hxy hb hy (big x y)
      refine ⟨g', hg', fun t ht => (hg'S t ht).trans (hgS t ht), ?_⟩
      exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hx)
  have key : ∀ m : ℕ, ∀ g : Fin n → Fin n, Function.Injective g →
      (∀ t (ht : t ∈ S), g t = f ⟨t, ht⟩) → (bad G H g).card ≤ m →
      ∃ g' : Fin n ↪ Fin n, (∀ x y, H.Adj x y → G.Adj (g' x) (g' y)) ∧
        ∀ x, g' x.val = f x := by
    intro m
    induction m with
    | zero =>
      intro g hg hgS hm
      have he : bad G H g = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
      refine ⟨⟨g, hg⟩, ?_, ?_⟩
      · intro x y hxy
        by_contra hc
        have : x ∈ bad G H g := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y, hxy, hc⟩
        rw [he] at this
        simp at this
      · intro x
        exact hgS x.val x.2
    | succ m ih =>
      intro g hg hgS hm
      by_cases he : bad G H g = ∅
      · exact ih g hg hgS (by rw [he]; simp)
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
        obtain ⟨g', hg', hg'S, hlt⟩ := step g hg hgS x hx
        exact ih g' hg' hg'S (by omega)
  exact key _ g0 hg0 hg0S le_rfl

theorem lower (d : ℝ) (hd : OMA.S_arxiv_2507_03676.ExtensionAt 1 d) : (1 : ℝ) / 2 ≤ d := by
  by_contra hlt
  push_neg at hlt
  have hγ : 0 < (1 / 2 - d) / 2 := by linarith
  obtain ⟨η, hη, N, hN⟩ := hd ((1 / 2 - d) / 2) hγ
  set γ := (1 / 2 - d) / 2 with hγdef
  set k := N + ⌈1 / (2 * γ)⌉₊ + 2 with hk
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ 2 * γ * k := by
    have h1 : 1 / (2 * γ) ≤ (⌈1 / (2 * γ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / (2 * γ)⌉₊ : ℝ) ≤ k := by
      rw [hk]; push_cast; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have h3 : 1 / (2 * γ) ≤ k := h1.trans h2
    rw [div_le_iff₀ (by linarith)] at h3
    linarith
  let G : SimpleGraph (Fin (2 * k)) :=
    { Adj := fun i j => (i.val < k - 1 ↔ ¬ j.val < k - 1)
      symm := ⟨fun i j h => by tauto⟩
      loopless := ⟨fun i h => by tauto⟩ }
  let H : SimpleGraph (Fin (2 * k)) :=
    { Adj := fun i j => i.val + k = j.val ∨ j.val + k = i.val
      symm := ⟨fun i j h => h.symm⟩
      loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩ }
  have hHdeg : ∀ v, (H.neighborSet v).ncard ≤ 1 := by
    intro v
    rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro a b ha hb
    simp only [SimpleGraph.mem_neighborSet, H] at ha hb
    have := a.isLt
    have := b.isLt
    have := v.isLt
    apply Fin.ext
    omega
  have hGdeg : ∀ v, (d + γ) * ((2 * k : ℕ) : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := by
    intro v
    have hc : k - 1 ≤ (G.neighborSet v).ncard := by
      have hu : (Set.univ : Set (Fin (k - 1))).ncard = k - 1 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [← hu]
      by_cases hv : v.val < k - 1
      · refine Set.ncard_le_ncard_of_injOn
          (fun i : Fin (k - 1) => (⟨i.val + k, by have := i.isLt; omega⟩ : Fin (2 * k)))
          ?_ ?_ (Set.toFinite _)
        · intro i _
          simp only [SimpleGraph.mem_neighborSet, G]
          have := i.isLt
          constructor
          · intro _; omega
          · intro _; exact hv
        · intro i _ j _ hij
          simp only [Fin.mk.injEq] at hij
          exact Fin.ext (by omega)
      · refine Set.ncard_le_ncard_of_injOn
          (fun i : Fin (k - 1) => (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * k)))
          ?_ ?_ (Set.toFinite _)
        · intro i _
          simp only [SimpleGraph.mem_neighborSet, G]
          have := i.isLt
          constructor
          · intro h; exact absurd h hv
          · intro h; exact absurd i.isLt h
        · intro i _ j _ hij
          simp only [Fin.mk.injEq] at hij
          exact Fin.ext hij
    have hc' : ((k - 1 : ℕ) : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hc
    have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk'] at hc'
    have : (d + γ) * ((2 * k : ℕ) : ℝ) = (k : ℝ) - 2 * γ * k := by
      push_cast; rw [hγdef]; ring
    rw [this]
    linarith
  let f0 : (↑(∅ : Finset (Fin (2 * k))) : Set (Fin (2 * k))) ↪ Fin (2 * k) :=
    ⟨fun x => absurd x.2 (by simp), fun a _ _ => absurd a.2 (by simp)⟩
  obtain ⟨g, hgH, -⟩ := hN (2 * k) (by omega) G H hGdeg hHdeg ∅ f0
    (by simp; positivity) (fun x _ _ => absurd x.2 (by simp))
  let Sm := Finset.univ.filter (fun i : Fin (2 * k) => (g i).val < k - 1)
  let L := Finset.univ.filter (fun i : Fin (2 * k) => ¬ (g i).val < k - 1)
  have hSm : Sm.card ≤ k - 1 := by
    have := Finset.card_le_card_of_injOn (s := Sm) (t := Finset.range (k - 1))
      (fun i => (g i).val) (by
        intro i hi
        simp only [Sm, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
        simp only [Finset.coe_range, Set.mem_Iio]
        exact hi) (by
        intro i _ j _ hij
        exact g.injective (Fin.ext hij))
    simpa using this
  let p : Fin (2 * k) → Fin (2 * k) := fun i =>
    if h : i.val < k then ⟨i.val + k, by omega⟩ else ⟨i.val - k, by have := i.isLt; omega⟩
  have hp : ∀ i, H.Adj i (p i) := by
    intro i
    simp only [H, p]
    split_ifs with h
    · left; rfl
    · right; simp only; omega
  have hL : L.card ≤ Sm.card := by
    refine Finset.card_le_card_of_injOn p ?_ ?_
    · intro i hi
      simp only [L, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [Sm, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have := hgH i (p i) (hp i)
      simp only [G] at this
      tauto
    · intro i _ j _ hij
      have hj := (hp j).symm
      rw [← hij] at hj
      exact uniq H hHdeg (hp i).symm hj
  have hsum : Sm.card + L.card = 2 * k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (p := fun i : Fin (2 * k) => (g i).val < k - 1)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  omega

end OMA.P_arxiv_2507_03676_R1_H1

theorem OMA.solution : OMA.R_arxiv_2507_03676_R1.H1 := by
  unfold OMA.R_arxiv_2507_03676_R1.H1
  exact ⟨OMA.P_arxiv_2507_03676_R1_H1.upper,
    fun d hd => OMA.P_arxiv_2507_03676_R1_H1.lower d hd⟩
