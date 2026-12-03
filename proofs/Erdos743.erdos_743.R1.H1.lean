import OMAReductions.R_Erdos743_erdos_743_R1

/-!
# Proof of `Erdos743.erdos_743.R1.H1`

Gyárfás and Lehel (1978): any sequence of trees `T 2, ..., T n`, each a star or a path, packs into
the complete graph `K_n`. We partition `K_n` into two half-triangles `i + j ≤ n - 1` and
`i + j ≥ n`, and peel each half-triangle two sizes at a time using row zero for a star or the two
outermost anti-diagonals for a path.
-/

-- Step Erdos743.erdos_743.R1.H1: hypothesis H1 of reduction Erdos743.erdos_743.R1
-- Credit: @dicksonsam

namespace OMA.Proof_Erdos743_erdos_743_R1_H1

open SimpleGraph Erdos743

private def HalfTriPred (m k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ m + 1 ∧ (m + 1 - k) % 2 = 0

private def zigzag (m : ℕ) (t : Fin (m + 1)) : Fin (m + 1) :=
  ⟨if t.val % 2 = 0 then m - t.val / 2 else t.val / 2, by split_ifs <;> omega⟩

private lemma zigzag_injective (m : ℕ) : Function.Injective (zigzag m) := by
  intro t₁ t₂ h
  have hv := congrArg Fin.val h
  dsimp only [zigzag] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private lemma zigzag_adj_sum (m : ℕ) {u v : Fin (m + 1)} (h : (pathGraph (m + 1)).Adj u v) :
    (zigzag m u).val + (zigzag m v).val = m ∨ (zigzag m u).val + (zigzag m v).val = m - 1 := by
  rw [pathGraph_adj] at h
  dsimp only [zigzag]
  rcases h with h | h <;> split_ifs <;> omega

private lemma star_zero_edge {m : ℕ} (c : Fin (m + 1)) {a b : Fin (m + 1)}
    (h : ((starGraph c).map (Equiv.swap c ⟨0, Nat.zero_lt_succ m⟩)).Adj a b) :
    (a.val = 0 ∨ b.val = 0) ∧ a.val + b.val ≤ m := by
  rw [map_adj'] at h
  obtain ⟨-, x, y, hxy, rfl, rfl⟩ := h
  rw [starGraph_adj] at hxy
  rcases hxy.2 with rfl | rfl
  · simp only [Equiv.swap_apply_left, zero_add, true_or, true_and]
    exact Nat.le_of_lt_succ (Equiv.swap x ⟨0, Nat.zero_lt_succ m⟩ y).isLt
  · simp only [Equiv.swap_apply_left, add_zero, or_true, true_and]
    exact Nat.le_of_lt_succ (Equiv.swap y ⟨0, Nat.zero_lt_succ m⟩ x).isLt

private lemma path_zigzag_edge {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    (e : G ≃g pathGraph (m + 1)) {a b : Fin (m + 1)}
    (h : (G.map (fun x => zigzag m (e x))).Adj a b) :
    a.val + b.val = m ∨ a.val + b.val = m - 1 := by
  rw [map_adj'] at h
  obtain ⟨-, x, y, hxy, rfl, rfl⟩ := h
  exact zigzag_adj_sum m (e.map_rel_iff.mpr hxy)

private lemma disjoint_map_comp {α₁ α₂ β γ : Type*}
    {G₁ : SimpleGraph α₁} {G₂ : SimpleGraph α₂}
    {f₁ : α₁ → β} {f₂ : α₂ → β} {g : β → γ}
    (hg : Function.Injective g)
    (hdisj : Disjoint (G₁.map f₁).edgeSet (G₂.map f₂).edgeSet) :
    Disjoint (G₁.map (g ∘ f₁)).edgeSet (G₂.map (g ∘ f₂)).edgeSet := by
  rw [Set.disjoint_left] at hdisj ⊢
  intro e he1 he2
  induction e using Sym2.ind with
  | _ a b =>
  rw [mem_edgeSet, map_adj'] at he1 he2
  obtain ⟨hab1, x₁, y₁, hxy₁, hx₁, hy₁⟩ := he1
  obtain ⟨hab2, x₂, y₂, hxy₂, hx₂, hy₂⟩ := he2
  have hfx : f₁ x₁ = f₂ x₂ := hg (hx₁.trans hx₂.symm)
  have hfy : f₁ y₁ = f₂ y₂ := hg (hy₁.trans hy₂.symm)
  have hne : f₁ x₁ ≠ f₁ y₁ := fun h =>
    hab1 (by rw [← hx₁, ← hy₁, Function.comp_apply, Function.comp_apply, h])
  have h1 : s(f₁ x₁, f₁ y₁) ∈ (G₁.map f₁).edgeSet := by
    rw [mem_edgeSet, map_adj']
    exact ⟨hne, x₁, y₁, hxy₁, rfl, rfl⟩
  have h2 : s(f₁ x₁, f₁ y₁) ∈ (G₂.map f₂).edgeSet := by
    rw [hfx, hfy, mem_edgeSet, map_adj']
    exact ⟨hfx ▸ hfy ▸ hne, x₂, y₂, hxy₂, rfl, rfl⟩
  exact hdisj h1 h2

private lemma adj_map_comp_iff {α β γ : Type*} {G : SimpleGraph α} {f : α → β} {g : β → γ}
    {a b : γ} (h : (G.map (g ∘ f)).Adj a b) :
    ∃ u v : β, (G.map f).Adj u v ∧ g u = a ∧ g v = b := by
  rw [map_adj'] at h
  obtain ⟨hab, x, y, hxy, rfl, rfl⟩ := h
  refine ⟨f x, f y, ?_, rfl, rfl⟩
  rw [map_adj']
  exact ⟨fun heq => hab (congrArg g heq), x, y, hxy, rfl, rfl⟩

private lemma halfTri_pack (T : (k : ℕ) → SimpleGraph (Fin k)) :
    ∀ m : ℕ,
      (∀ k, HalfTriPred m k →
        (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k)) →
      ∃ f : (k : ℕ) → Fin k → Fin (m + 1),
        (∀ k, HalfTriPred m k → Function.Injective (f k)) ∧
        (∀ k, HalfTriPred m k → ∀ a b : Fin (m + 1), ((T k).map (f k)).Adj a b →
          a.val + b.val ≤ m) ∧
        (∀ k l, HalfTriPred m k → HalfTriPred m l → k < l →
          Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hT
    rcases m with _ | _ | m'
    · -- m = 0: HalfTriPred 0 k is empty
      refine ⟨fun _ _ => ⟨0, Nat.zero_lt_succ 0⟩, ?_, ?_, ?_⟩
      · intro k hk; exfalso; exact absurd hk.1 (by have := hk.2.1; omega)
      · intro k hk; exfalso; exact absurd hk.1 (by have := hk.2.1; omega)
      · intro k _ hk; exfalso; exact absurd hk.1 (by have := hk.2.1; omega)
    · -- m = 1: only k = 2 satisfies HalfTriPred 1 k
      have hk2 : HalfTriPred 1 2 := ⟨le_rfl, le_rfl, by decide⟩
      rcases hT 2 hk2 with ⟨c, hstar⟩ | hpath
      · let topMap : Fin 2 → Fin 2 := Equiv.swap c ⟨0, Nat.zero_lt_succ 1⟩
        let f : (k : ℕ) → Fin k → Fin 2 := fun k =>
          if hk : k = 2 then fun x => topMap (Fin.cast hk x)
          else fun _ => ⟨0, Nat.zero_lt_succ 1⟩
        have hf2 : f 2 = topMap := by ext x; simp [f]
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk
          have hkeq : k = 2 := by have := hk.1; have := hk.2.1; omega
          subst hkeq
          rw [hf2]
          exact (Equiv.swap c ⟨0, Nat.zero_lt_succ 1⟩).injective
        · intro k hk a b hab
          have hkeq : k = 2 := by have := hk.1; have := hk.2.1; omega
          subst hkeq
          rw [hf2, hstar] at hab
          exact (star_zero_edge c hab).2
        · intro k l hk hl hkl
          exfalso
          have := hk.1; have := hk.2.1; have := hl.1; have := hl.2.1; omega
      · obtain ⟨e⟩ := hpath
        let topMap : Fin 2 → Fin 2 := fun x => zigzag 1 (e x)
        let f : (k : ℕ) → Fin k → Fin 2 := fun k =>
          if hk : k = 2 then fun x => topMap (Fin.cast hk x)
          else fun _ => ⟨0, Nat.zero_lt_succ 1⟩
        have hf2 : f 2 = topMap := by ext x; simp [f]
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk
          have hkeq : k = 2 := by have := hk.1; have := hk.2.1; omega
          subst hkeq
          rw [hf2]
          exact (zigzag_injective 1).comp e.injective
        · intro k hk a b hab
          have hkeq : k = 2 := by have := hk.1; have := hk.2.1; omega
          subst hkeq
          rw [hf2] at hab
          rcases path_zigzag_edge e hab with hsum | hsum <;> omega
        · intro k l hk hl hkl
          exfalso
          have := hk.1; have := hk.2.1; have := hl.1; have := hl.2.1; omega
    · -- m = m' + 2: peel T (m' + 3) and recurse on m'
      have hpred_sub : ∀ k, HalfTriPred m' k → HalfTriPred (m' + 2) k := by
        rintro k ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, by omega⟩
      have hpred_lt : ∀ k, HalfTriPred (m' + 2) k → k ≠ m' + 3 → HalfTriPred m' k := by
        rintro k ⟨h1, h2, h3⟩ hne
        exact ⟨h1, by omega, by omega⟩
      obtain ⟨f', hf'_inj, hf'_sum, hf'_disj⟩ :=
        ih m' (by omega) (fun k hk => hT k (hpred_sub k hk))
      have htop_pred : HalfTriPred (m' + 2) (m' + 3) := ⟨by omega, le_rfl, by simp⟩
      rcases hT (m' + 3) htop_pred with ⟨c, hstar⟩ | hpath
      · -- Case 1: T (m' + 3) is a star
        let topMap : Fin (m' + 3) → Fin (m' + 3) := Equiv.swap c ⟨0, Nat.zero_lt_succ (m' + 2)⟩
        let shift : Fin (m' + 1) → Fin (m' + 3) := fun x => ⟨x.val + 1, by omega⟩
        have hshift_inj : Function.Injective shift := by
          intro x y h
          apply Fin.ext
          have := congrArg Fin.val h
          dsimp only [shift] at this
          omega
        let f : (k : ℕ) → Fin k → Fin (m' + 3) := fun k =>
          if hk : k = m' + 3 then fun x => topMap (Fin.cast hk x)
          else shift ∘ f' k
        have hftop : f (m' + 3) = topMap := by ext x; simp [f]
        have hfsub : ∀ k, k ≠ m' + 3 → f k = shift ∘ f' k := fun k hk => by
          simp [f, hk]
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkeq : k = m' + 3
          · subst hkeq
            rw [hftop]
            exact (Equiv.swap c ⟨0, Nat.zero_lt_succ (m' + 2)⟩).injective
          · rw [hfsub k hkeq]
            exact hshift_inj.comp (hf'_inj k (hpred_lt k hk hkeq))
        · intro k hk a b hab
          by_cases hkeq : k = m' + 3
          · subst hkeq
            rw [hftop, hstar] at hab
            exact (star_zero_edge c hab).2
          · rw [hfsub k hkeq] at hab
            obtain ⟨u, v, huv, rfl, rfl⟩ := adj_map_comp_iff hab
            have hsum := hf'_sum k (hpred_lt k hk hkeq) u v huv
            dsimp only [shift]
            omega
        · intro k l hk hl hkl
          have hkne : k ≠ m' + 3 := by have := hl.2.1; omega
          by_cases hleq : l = m' + 3
          · subst hleq
            rw [Set.disjoint_left]
            intro ed hek hel
            induction ed using Sym2.ind with
            | _ a b =>
            rw [mem_edgeSet, hfsub k hkne] at hek
            rw [mem_edgeSet, hftop, hstar] at hel
            obtain ⟨u, v, -, rfl, rfl⟩ := adj_map_comp_iff hek
            obtain ⟨hzero, -⟩ := star_zero_edge c hel
            dsimp only [shift] at hzero
            omega
          · rw [hfsub k hkne, hfsub l hleq]
            exact disjoint_map_comp hshift_inj
              (hf'_disj k l (hpred_lt k hk hkne) (hpred_lt l hl hleq) hkl)
      · -- Case 2: T (m' + 3) is isomorphic to pathGraph (m' + 3)
        obtain ⟨e⟩ := hpath
        let topMap : Fin (m' + 3) → Fin (m' + 3) := fun x => zigzag (m' + 2) (e x)
        let incl : Fin (m' + 1) → Fin (m' + 3) := fun x => ⟨x.val, by omega⟩
        have hincl_inj : Function.Injective incl := by
          intro x y h
          apply Fin.ext
          have := congrArg Fin.val h
          dsimp only [incl] at this
          exact this
        let f : (k : ℕ) → Fin k → Fin (m' + 3) := fun k =>
          if hk : k = m' + 3 then fun x => topMap (Fin.cast hk x)
          else incl ∘ f' k
        have hftop : f (m' + 3) = topMap := by ext x; simp [f]
        have hfsub : ∀ k, k ≠ m' + 3 → f k = incl ∘ f' k := fun k hk => by
          simp [f, hk]
        refine ⟨f, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkeq : k = m' + 3
          · subst hkeq
            rw [hftop]
            exact (zigzag_injective (m' + 2)).comp e.injective
          · rw [hfsub k hkeq]
            exact hincl_inj.comp (hf'_inj k (hpred_lt k hk hkeq))
        · intro k hk a b hab
          by_cases hkeq : k = m' + 3
          · subst hkeq
            rw [hftop] at hab
            rcases path_zigzag_edge e hab with hsum | hsum <;> omega
          · rw [hfsub k hkeq] at hab
            obtain ⟨u, v, huv, rfl, rfl⟩ := adj_map_comp_iff hab
            have hsum := hf'_sum k (hpred_lt k hk hkeq) u v huv
            dsimp only [incl]
            omega
        · intro k l hk hl hkl
          have hkne : k ≠ m' + 3 := by have := hl.2.1; omega
          by_cases hleq : l = m' + 3
          · subst hleq
            rw [Set.disjoint_left]
            intro ed hek hel
            induction ed using Sym2.ind with
            | _ a b =>
            rw [mem_edgeSet, hfsub k hkne] at hek
            rw [mem_edgeSet, hftop] at hel
            obtain ⟨u, v, huv, rfl, rfl⟩ := adj_map_comp_iff hek
            have hsum_k := hf'_sum k (hpred_lt k hk hkne) u v huv
            have hsum_l := path_zigzag_edge e hel
            dsimp only [incl] at hsum_l
            rcases hsum_l with hsum_l | hsum_l <;> omega
          · rw [hfsub k hkne, hfsub l hleq]
            exact disjoint_map_comp hincl_inj
              (hf'_disj k l (hpred_lt k hk hkne) (hpred_lt l hl hleq) hkl)

end OMA.Proof_Erdos743_erdos_743_R1_H1

theorem OMA.solution : OMA.R_Erdos743_erdos_743_R1.H1 := by
  intro n T hT _
  open SimpleGraph Erdos743 OMA.Proof_Erdos743_erdos_743_R1_H1 in
  by_cases hn : n < 2
  · refine ⟨fun k => False.elim (by have := k.2.1; have := k.2.2; omega), ?_, ?_⟩
    · intro k; exact False.elim (by have := k.2.1; have := k.2.2; omega)
    · intro k; exact False.elim (by have := k.2.1; have := k.2.2; omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨fA, hfA_inj, hfA_sum, hfA_disj⟩ :=
      halfTri_pack T (m + 1) (fun k hk => (hT k ⟨hk.1, hk.2.1⟩).2)
    obtain ⟨fB, hfB_inj, hfB_sum, hfB_disj⟩ :=
      halfTri_pack T m (fun k hk => (hT k ⟨hk.1, by have := hk.2.1; omega⟩).2)
    let rev : Fin (m + 1) → Fin (m + 2) := fun x => ⟨m + 1 - x.val, by omega⟩
    have hrev_inj : Function.Injective rev := by
      intro x y h
      apply Fin.ext
      have := congrArg Fin.val h
      dsimp only [rev] at this
      omega
    let f : (k : Set.Icc 2 (m + 2)) → Fin k → Fin (m + 2) := fun k =>
      if (m + 2 - k.1) % 2 = 0 then fA k.1 else rev ∘ fB k.1
    have hpredA : ∀ k : Set.Icc 2 (m + 2), (m + 2 - k.1) % 2 = 0 → HalfTriPred (m + 1) k.1 :=
      fun k hpar => ⟨k.2.1, k.2.2, hpar⟩
    have hpredB : ∀ k : Set.Icc 2 (m + 2), (m + 2 - k.1) % 2 ≠ 0 → HalfTriPred m k.1 :=
      fun k hpar => ⟨k.2.1, by have := k.2.2; omega, by have := k.2.2; omega⟩
    refine ⟨f, ?_, ?_⟩
    · intro k
      dsimp only [f]
      split_ifs with hpar
      · exact hfA_inj k.1 (hpredA k hpar)
      · exact hrev_inj.comp (hfB_inj k.1 (hpredB k hpar))
    · intro k l hkl
      dsimp only [f]
      by_cases hkpar : (m + 2 - k.1) % 2 = 0 <;> by_cases hlpar : (m + 2 - l.1) % 2 = 0 <;>
        simp only [hkpar, hlpar, ↓reduceIte]
      · exact hfA_disj k.1 l.1 (hpredA k hkpar) (hpredA l hlpar) hkl
      · rw [Set.disjoint_left]
        intro ed hek hel
        induction ed using Sym2.ind with
        | _ a b =>
        rw [mem_edgeSet] at hek hel
        have hsum_k := hfA_sum k.1 (hpredA k hkpar) a b hek
        obtain ⟨u, v, huv, rfl, rfl⟩ := adj_map_comp_iff hel
        have hsum_l := hfB_sum l.1 (hpredB l hlpar) u v huv
        dsimp only [rev] at hsum_k
        omega
      · rw [Set.disjoint_left]
        intro ed hek hel
        induction ed using Sym2.ind with
        | _ a b =>
        rw [mem_edgeSet] at hek hel
        obtain ⟨u, v, huv, rfl, rfl⟩ := adj_map_comp_iff hek
        have hsum_k := hfB_sum k.1 (hpredB k hkpar) u v huv
        have hsum_l := hfA_sum l.1 (hpredA l hlpar) (rev u) (rev v) hel
        dsimp only [rev] at hsum_l
        omega
      · exact disjoint_map_comp hrev_inj
          (hfB_disj k.1 l.1 (hpredB k hkpar) (hpredB l hlpar) hkl)
