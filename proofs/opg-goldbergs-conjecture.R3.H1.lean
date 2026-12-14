import OMAReductions.R_opg_goldbergs_conjecture_R3

/-!
# Proof of H1 (König's Line Coloring Theorem)

Credit: @bigdegenenergy

Every finite loopless bipartite multigraph with maximum degree at most `k` admits
a proper edge coloring with `k` colors. We proceed by induction on the edge subset
`S : Finset E`, extending a partial coloring to a new edge `e₀ = s(u, v)` by picking
missing colors `α` at `u` and `β` at `v` and, if `α ≠ β`, swapping colors `α` and `β`
on the `(α, β)`-Kempe component of `u` (which cannot reach `v` by bipartiteness).
-/

namespace OMA.R_opg_goldbergs_conjecture_R3.H1Proof

private def AltStep {V E : Type} (ends : E → Sym2 V) (S : Finset E) {k : ℕ}
    (c : E → Fin k) (α β : Fin k) (x y : V) : Prop :=
  ∃ e ∈ S, (c e = α ∨ c e = β) ∧ ends e = s(x, y)

private lemma altStep_symm {V E : Type} {ends : E → Sym2 V} {S : Finset E} {k : ℕ}
    {c : E → Fin k} {α β : Fin k} {x y : V}
    (h : AltStep ends S c α β x y) : AltStep ends S c α β y x := by
  rcases h with ⟨e, he, hc, hxy⟩
  exact ⟨e, he, hc, by rw [hxy, Sym2.eq_swap]⟩

private lemma not_reach_of_kempe {V E : Type} (ends : E → Sym2 V)
    (hl : ∀ e, ¬ (ends e).IsDiag)
    (bip : V → Bool) (hbip : ∀ e : E, ∀ x y : V, ends e = s(x, y) → bip x ≠ bip y)
    (S : Finset E) {k : ℕ} (c : E → Fin k)
    (hc : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (∃ x, x ∈ ends e ∧ x ∈ ends f) → c e ≠ c f)
    (α β : Fin k) (hαβ : α ≠ β)
    (u v : V) (huv : bip u ≠ bip v)
    (hα : ∀ e ∈ S, u ∈ ends e → c e ≠ α)
    (hβ : ∀ e ∈ S, v ∈ ends e → c e ≠ β) :
    ¬ Relation.ReflTransGen (AltStep ends S c α β) u v := by
  classical
  intro hreach
  have reach_to_walk : ∀ y, Relation.ReflTransGen (AltStep ends S c α β) u y →
      ∃ n : ℕ, ∃ f : ℕ → V, f 0 = u ∧ f n = y ∧ ∀ i < n, AltStep ends S c α β (f i) (f (i + 1)) := by
    intro y hy
    induction hy with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | @tail b z _ hstep ih =>
      rcases ih with ⟨n, f, hf0, hfn, hfstep⟩
      refine ⟨n + 1, fun i => if i ≤ n then f i else z, by simp [hf0], by simp, ?_⟩
      intro i hi
      by_cases hin : i < n
      · have hi1 : i + 1 ≤ n := hin
        simp only [le_of_lt hin, ↓reduceIte, hi1]
        exact hfstep i hin
      · have hin_eq : i = n := by omega
        subst hin_eq
        simpa [hfn] using hstep
  have hex := reach_to_walk v hreach
  set m := Nat.find hex
  obtain ⟨f, hf0, hfm, hfstep⟩ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have hfv : f 0 = v := by rw [← hm_eq]; exact hfm
    rw [hf0] at hfv
    exact huv (congrArg bip hfv)
  have hno_back : ∀ i, i + 2 ≤ m → f i ≠ f (i + 2) := by
    intro i hi heq
    let g : ℕ → V := fun j => if j ≤ i then f j else f (j + 2)
    have hg0 : g 0 = u := by simp [g, hf0]
    have hgm : g (m - 2) = v := by
      dsimp [g]
      by_cases hle : m - 2 ≤ i
      · have hie : i = m - 2 := by omega
        rw [if_pos hle, ← hie, heq]
        have hm2 : i + 2 = m := by omega
        rw [hm2, hfm]
      · rw [if_neg hle]
        have hm2 : m - 2 + 2 = m := by omega
        rw [hm2, hfm]
    have hgstep : ∀ j < m - 2, AltStep ends S c α β (g j) (g (j + 1)) := by
      intro j hj
      dsimp [g]
      by_cases hji : j < i
      · have h1 : j ≤ i := le_of_lt hji
        have h2 : j + 1 ≤ i := hji
        rw [if_pos h1, if_pos h2]
        exact hfstep j (by omega)
      · by_cases hjeq : j = i
        · subst hjeq
          rw [if_pos le_rfl, if_neg (by omega), heq]
          exact hfstep (j + 2) (by omega)
        · rw [if_neg (by omega), if_neg (by omega)]
          exact hfstep (j + 2) (by omega)
    exact Nat.find_min hex (by omega : m - 2 < m) ⟨g, hg0, hgm, hgstep⟩
  have hbip_i : ∀ i ≤ m, bip (f i) = if i % 2 = 0 then bip u else !bip u := by
    intro i hi
    induction i with
    | zero => simp [hf0]
    | succ i ih =>
      obtain ⟨e, _, _, he⟩ := hfstep i (by omega)
      have hne := hbip e (f i) (f (i + 1)) he
      have hih := ih (by omega)
      have hmod : (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 := by omega
      cases hbu : bip u <;> cases hbi : bip (f (i + 1)) <;>
        by_cases hm : i % 2 = 0 <;> simp_all
  have hcol_i : ∀ i < m, ∀ e ∈ S, ends e = s(f i, f (i + 1)) →
      (c e = α ∨ c e = β) → c e = if i % 2 = 0 then β else α := by
    intro i
    induction i with
    | zero =>
      intro _ e heS he hce
      have hu : u ∈ ends e := by
        rw [← hf0, he]
        exact Sym2.mem_mk_left _ _
      have hne := hα e heS hu
      rcases hce with h1 | h2
      · exact absurd h1 hne
      · simp [h2]
    | succ i ih =>
      intro hi1 e' he'S he' hce'
      obtain ⟨e, heS, hce, he⟩ := hfstep i (by omega)
      have hcol_prev := ih (by omega) e heS he hce
      have hne_edges : e ≠ e' := by
        intro heq
        subst heq
        rw [he] at he'
        rcases Sym2.eq_iff.mp he' with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hdiag : (ends e).IsDiag := by
            rw [he, h1]
            exact Sym2.mk_isDiag_iff.mpr rfl
          exact hl e hdiag
        · exact hno_back i (by omega) h1
      have hmem1 : f (i + 1) ∈ ends e := by rw [he]; exact Sym2.mem_mk_right _ _
      have hmem2 : f (i + 1) ∈ ends e' := by rw [he']; exact Sym2.mem_mk_left _ _
      have hne_col := hc e heS e' he'S hne_edges ⟨f (i + 1), hmem1, hmem2⟩
      have hmod : (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 := by omega
      by_cases hm : i % 2 = 0
      · simp only [hm, ↓reduceIte] at hcol_prev
        have hm1 : ¬ (i + 1) % 2 = 0 := by omega
        simp only [hm1, ↓reduceIte]
        rcases hce' with h1 | h2
        · exact h1
        · exact absurd (hcol_prev.trans h2.symm) hne_col
      · simp only [hm, ↓reduceIte] at hcol_prev
        have hm1 : (i + 1) % 2 = 0 := by omega
        simp only [hm1, ↓reduceIte]
        rcases hce' with h1 | h2
        · exact absurd (hcol_prev.trans h1.symm) hne_col
        · exact h2
  have hm_odd : m % 2 ≠ 0 := by
    have hm_bip := hbip_i m le_rfl
    rw [hfm] at hm_bip
    intro hm_even
    simp only [hm_even, ↓reduceIte] at hm_bip
    exact huv hm_bip.symm
  obtain ⟨e, heS, hce, he⟩ := hfstep (m - 1) (by omega)
  have hm1_even : (m - 1) % 2 = 0 := by omega
  have hcol_last := hcol_i (m - 1) (by omega) e heS he hce
  simp only [hm1_even, ↓reduceIte] at hcol_last
  have hv : v ∈ ends e := by
    rw [← hfm, he]
    have hadd : m - 1 + 1 = m := by omega
    rw [hadd]
    exact Sym2.mem_mk_right _ _
  exact hβ e heS hv hcol_last

end OMA.R_opg_goldbergs_conjecture_R3.H1Proof

theorem OMA.solution : OMA.R_opg_goldbergs_conjecture_R3.H1 := by
  intro V E _ _ _ ends hl ⟨bip, hbip⟩ k hdeg
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hno : ∀ e : E, False := by
      intro e
      obtain ⟨u, v, he⟩ := (Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends e) : ∃ a b, ends e = s(a, b))
      have hu : u ∈ ends e := by rw [he]; exact Sym2.mem_mk_left _ _
      have hmem : e ∈ Finset.univ.filter fun e' => u ∈ ends e' := by simp [hu]
      have hpos : 0 < (Finset.univ.filter fun e' => u ∈ ends e').card :=
        Finset.card_pos.mpr ⟨e, hmem⟩
      have hle := hdeg u
      omega
    exact ⟨fun e => (hno e).elim, fun e => (hno e).elim⟩
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    suffices h : ∀ S : Finset E, (∀ v : V, (S.filter fun e => v ∈ ends e).card ≤ k) →
        ∃ c : E → Fin k, ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
          (∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f by
      obtain ⟨c, hc⟩ := h Finset.univ hdeg
      exact ⟨c, fun e f hne hv => hc e (Finset.mem_univ e) f (Finset.mem_univ f) hne hv⟩
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨fun _ => ⟨0, hk⟩, fun _ he => (Finset.notMem_empty _ he).elim⟩
    | insert e₀ S he₀ ih =>
      intro hdegS
      have hdegS' : ∀ v : V, (S.filter fun e => v ∈ ends e).card ≤ k := by
        intro v
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) (hdegS v)
      obtain ⟨c, hc⟩ := ih hdegS'
      obtain ⟨u, v, he₀_eq⟩ := (Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends e₀) : ∃ a b, ends e₀ = s(a, b))
      have huv_ne : u ≠ v := by
        intro heq
        apply hl e₀
        rw [he₀_eq, heq]
        exact Sym2.mk_isDiag_iff.mpr rfl
      have huv_bip : bip u ≠ bip v := hbip e₀ u v he₀_eq
      have hlt_deg : ∀ x : V, x ∈ ends e₀ → (S.filter fun e => x ∈ ends e).card < k := by
        intro x hx
        have hsub : insert e₀ (S.filter fun e => x ∈ ends e) ⊆ (insert e₀ S).filter fun e => x ∈ ends e := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heS
          · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx⟩
          · rcases Finset.mem_filter.mp heS with ⟨heS', hxe⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem heS', hxe⟩
        have hnot : e₀ ∉ S.filter fun e => x ∈ ends e := fun hm => he₀ (Finset.mem_filter.mp hm).1
        have hcard : (S.filter fun e => x ∈ ends e).card + 1 ≤
            ((insert e₀ S).filter fun e => x ∈ ends e).card := by
          rw [← Finset.card_insert_of_notMem hnot]
          exact Finset.card_le_card hsub
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans hcard (hdegS x))
      have hmiss : ∀ x : V, x ∈ ends e₀ → ∃ γ : Fin k, ∀ e ∈ S, x ∈ ends e → c e ≠ γ := by
        intro x hx
        have hcard : ((S.filter fun e => x ∈ ends e).image c).card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt Finset.card_image_le (hlt_deg x hx)
        obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        refine ⟨γ, fun e heS hxe heq => hγ ?_⟩
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hxe⟩, heq⟩
      obtain ⟨α, hα⟩ := hmiss u (by rw [he₀_eq]; exact Sym2.mem_mk_left _ _)
      obtain ⟨β, hβ⟩ := hmiss v (by rw [he₀_eq]; exact Sym2.mem_mk_right _ _)
      by_cases hαβ : α = β
      · subst hαβ
        refine ⟨fun e => if e = e₀ then α else c e, ?_⟩
        intro e he f hf hne ⟨x, hxe, hxf⟩
        rcases Finset.mem_insert.mp he with he_eq | heS <;>
          rcases Finset.mem_insert.mp hf with hf_eq | hfS
        · exact absurd (he_eq.trans hf_eq.symm) hne
        · rw [he_eq] at hxe ⊢
          have hxuv : x = u ∨ x = v := by
            rw [he₀_eq, Sym2.mem_iff] at hxe
            exact hxe
          have hfe0 : f ≠ e₀ := fun h => he₀ (h ▸ hfS)
          simp only [↓reduceIte, hfe0]
          rcases hxuv with rfl | rfl
          · exact (hα f hfS hxf).symm
          · exact (hβ f hfS hxf).symm
        · rw [hf_eq] at hxf ⊢
          have hxuv : x = u ∨ x = v := by
            rw [he₀_eq, Sym2.mem_iff] at hxf
            exact hxf
          have hee0 : e ≠ e₀ := fun h => he₀ (h ▸ heS)
          simp only [hee0, ↓reduceIte]
          rcases hxuv with rfl | rfl
          · exact hα e heS hxe
          · exact hβ e heS hxe
        · have hee0 : e ≠ e₀ := fun h => he₀ (h ▸ heS)
          have hfe0 : f ≠ e₀ := fun h => he₀ (h ▸ hfS)
          simp only [hee0, ↓reduceIte, hfe0]
          exact hc e heS f hfS hne ⟨x, hxe, hxf⟩
      · let C : V → Prop := Relation.ReflTransGen
          (OMA.R_opg_goldbergs_conjecture_R3.H1Proof.AltStep ends S c α β) u
        have hCv : ¬ C v :=
          OMA.R_opg_goldbergs_conjecture_R3.H1Proof.not_reach_of_kempe
            ends hl bip hbip S c hc α β hαβ u v huv_bip hα hβ
        have hCu : C u := Relation.ReflTransGen.refl
        have hC_edge : ∀ e ∈ S, (c e = α ∨ c e = β) → ∀ x ∈ ends e, ∀ y ∈ ends e, C x ↔ C y := by
          intro e heS hce x hx y hy
          by_cases hxy : x = y
          · rw [hxy]
          · have he_eq : ends e = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
            have hstep : OMA.R_opg_goldbergs_conjecture_R3.H1Proof.AltStep ends S c α β x y :=
              ⟨e, heS, hce, he_eq⟩
            exact ⟨fun h => h.tail hstep,
              fun h => h.tail (OMA.R_opg_goldbergs_conjecture_R3.H1Proof.altStep_symm hstep)⟩
        let swap : Fin k → Fin k := fun col => if col = α then β else if col = β then α else col
        have hswap_inj : Function.Injective swap := by
          intro a b hab
          dsimp [swap] at hab
          split_ifs at hab <;> simp_all
        let c' : E → Fin k := fun e =>
          if e = e₀ then β
          else if e ∈ S ∧ (c e = α ∨ c e = β) ∧ (∃ z, z ∈ ends e ∧ C z) then
            swap (c e)
          else c e
        have hc'_at : ∀ e ∈ S, ∀ x ∈ ends e,
            (C x → c' e = swap (c e)) ∧ (¬ C x → c' e = c e) := by
          intro e heS x hx
          have hee0 : e ≠ e₀ := fun h => he₀ (h ▸ heS)
          constructor
          · intro hCx
            dsimp [c']
            rw [if_neg hee0]
            split_ifs with hcond
            · rfl
            · have hnot : ¬ (c e = α ∨ c e = β) := fun hce => hcond ⟨heS, hce, x, hx, hCx⟩
              dsimp [swap]
              rw [if_neg (fun h => hnot (Or.inl h)), if_neg (fun h => hnot (Or.inr h))]
          · intro hnCx
            dsimp [c']
            rw [if_neg hee0]
            split_ifs with hcond
            · exfalso
              rcases hcond with ⟨_, hce, z, hz, hCz⟩
              exact hnCx ((hC_edge e heS hce x hx z hz).mpr hCz)
            · rfl
        refine ⟨c', ?_⟩
        intro e he f hf hne ⟨x, hxe, hxf⟩
        rcases Finset.mem_insert.mp he with he_eq | heS <;>
          rcases Finset.mem_insert.mp hf with hf_eq | hfS
        · exact absurd (he_eq.trans hf_eq.symm) hne
        · rw [he_eq] at hxe ⊢
          have hce0 : c' e₀ = β := by simp [c']
          rw [hce0]
          have hxuv : x = u ∨ x = v := by rw [he₀_eq, Sym2.mem_iff] at hxe; exact hxe
          rcases hxuv with hxu | hxv
          · rw [hxu] at hxf
            rw [(hc'_at f hfS u hxf).1 hCu]
            intro heq
            dsimp [swap] at heq
            split_ifs at heq with h1 h2
            · exact hα f hfS hxf h1
            · exact hαβ heq.symm
            · exact h2 heq.symm
          · rw [hxv] at hxf
            rw [(hc'_at f hfS v hxf).2 hCv]
            exact (hβ f hfS hxf).symm
        · rw [hf_eq] at hxf ⊢
          have hcf0 : c' e₀ = β := by simp [c']
          rw [hcf0]
          have hxuv : x = u ∨ x = v := by rw [he₀_eq, Sym2.mem_iff] at hxf; exact hxf
          rcases hxuv with hxu | hxv
          · rw [hxu] at hxe
            rw [(hc'_at e heS u hxe).1 hCu]
            intro heq
            dsimp [swap] at heq
            split_ifs at heq with h1 h2
            · exact hα e heS hxe h1
            · exact hαβ heq
            · exact h2 heq
          · rw [hxv] at hxe
            rw [(hc'_at e heS v hxe).2 hCv]
            exact hβ e heS hxe
        · have hne_c : c e ≠ c f := hc e heS f hfS hne ⟨x, hxe, hxf⟩
          by_cases hCx : C x
          · rw [(hc'_at e heS x hxe).1 hCx, (hc'_at f hfS x hxf).1 hCx]
            exact fun heq => hne_c (hswap_inj heq)
          · rw [(hc'_at e heS x hxe).2 hCx, (hc'_at f hfS x hxf).2 hCx]
            exact hne_c
