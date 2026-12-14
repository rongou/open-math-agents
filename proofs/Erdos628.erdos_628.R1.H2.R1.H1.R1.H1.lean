import OMAReductions.R_Erdos628_erdos_628_R1_H2_R1_H1_R1

/-! Proof of Erdos628.erdos_628.R1.H2.R1.H1.R1.H1 via Longbrake-Tariq Theorem 3.1. -/

-- Step Erdos628.erdos_628.R1.H2.R1.H1.R1.H1
-- Credit: @aren209

open SimpleGraph Finset
open scoped Classical

private lemma erdos628_colorable_of_missed_class {V : Type*} (G : SimpleGraph V)
    (s : Finset V) {m : ℕ} (C : (G.induce (s : Set V)ᶜ).Coloring (Fin m)) (j : Fin m)
    (misses : ∀ (v : {x : V // x ∉ s}), C v = j → ∃ u : s, ¬ G.Adj v.val u.val) :
    G.Colorable (s.card + (m - 1)) := by
  classical
  let D := {i : Fin m // i ≠ j}
  let choice (v : {x : V // x ∉ s}) (hv : C v = j) : s := (misses v hv).choose
  have hChoice (v : {x : V // x ∉ s}) (hv : C v = j) : ¬ G.Adj v.val (choice v hv).val :=
    (misses v hv).choose_spec
  let paint (x : V) : s ⊕ D :=
    if hx : x ∈ s then Sum.inl ⟨x, hx⟩ else
      let v : {v : V // v ∉ s} := ⟨x, hx⟩
      if hv : C v = j then Sum.inl (choice v hv) else Sum.inr ⟨C v, hv⟩
  have cross (u v : V) (hu : u ∈ s) (hv : v ∉ s) (hadj : G.Adj u v)
      (heq : paint u = paint v) : False := by
    let z : {z : V // z ∉ s} := ⟨v, hv⟩
    by_cases hz : C z = j
    · have equ : (⟨u, hu⟩ : s) = choice z hz := by simpa [paint, hu, hv, z, hz] using heq
      have hvu : u = (choice z hz).val := congrArg Subtype.val equ
      exact hChoice z hz (hvu ▸ hadj.symm)
    · simp [paint, hu, hv, z, hz] at heq
  let coloring : G.Coloring (s ⊕ D) := Coloring.mk paint (by
    intro u v hadj heq
    by_cases hu : u ∈ s <;> by_cases hv : v ∈ s
    · have equ : (⟨u, hu⟩ : s) = ⟨v, hv⟩ := by simpa [paint, hu, hv] using heq
      exact hadj.ne (congrArg Subtype.val equ)
    · exact cross u v hu hv hadj heq
    · exact cross v u hv hu hadj.symm heq.symm
    · let x : {x : V // x ∉ s} := ⟨u, hu⟩
      let y : {y : V // y ∉ s} := ⟨v, hv⟩
      have hne := C.valid (v := x) (w := y) hadj
      by_cases hx : C x = j <;> by_cases hy : C y = j
      · exact hne (hx.trans hy.symm)
      · simp [paint, hu, hv, x, y, hx, hy] at heq
      · simp [paint, hu, hv, x, y, hx, hy] at heq
      · have pu : paint u = Sum.inr (⟨C x, hx⟩ : D) := by simp [paint, hu, x, hx]
        have pv : paint v = Sum.inr (⟨C y, hy⟩ : D) := by simp [paint, hv, y, hy]
        rw [pu, pv] at heq
        exact hne (congrArg Subtype.val (Sum.inr.inj heq)))
  simpa [D] using coloring.colorable

private lemma erdos628_compl_colorable_of_no_split {n a b : ℕ} (G : SimpleGraph (Fin n))
    (hno : ¬ ∃ s : Set (Fin n), (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞))
    (hb : 1 ≤ b) {s : Finset (Fin n)} (hs : G.IsNClique a s) :
    (G.induce (s : Set (Fin n))ᶜ).Colorable (b - 1) := by
  have hsχ : (a : ℕ∞) ≤ (G.induce (s : Set (Fin n))).chromaticNumber := by
    rw [induce_eq_top.mpr hs.isClique, chromaticNumber_top]
    change (a : ℕ∞) ≤ (Fintype.card s : ℕ)
    simp only [Fintype.card_coe, hs.card_eq, le_refl]
  have hcomp : (G.induce (s : Set (Fin n))ᶜ).chromaticNumber < (b : ℕ∞) := by
    by_contra! hge
    exact hno ⟨(s : Set (Fin n)), hsχ, hge⟩
  have hb' : (b : ℕ∞) = ((b - 1 : ℕ) : ℕ∞) + 1 := by
    norm_cast
    omega
  exact chromaticNumber_le_iff_colorable.mp (ENat.lt_natCast_add_one_iff.mp (hb' ▸ hcomp))

private lemma erdos628_periodic_of_window_inj {a m : ℕ} (f : ℕ → Fin (a + 1))
    (_hm : a + 1 ≤ m)
    (hinj : ∀ i j, i < j → j < m → j - i ≤ a → f i ≠ f j) :
    ∀ i, i < m → f i = f (i % (a + 1)) := by
  have hstep : ∀ t, t + a + 1 < m → f (t + a + 1) = f t := by
    intro t ht
    let g : Fin (a + 1) → Fin (a + 1) := fun k => f (t + k.val)
    have hginj : Function.Injective g := by
      intro k₁ k₂ hk
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exfalso
        exact hinj (t + k₁.val) (t + k₂.val) (by omega) (by omega) (by omega) hk
      · exact Fin.ext heq
      · exfalso
        exact hinj (t + k₂.val) (t + k₁.val) (by omega) (by omega) (by omega) hk.symm
    have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hginj
    obtain ⟨k, hk⟩ := hgsurj (f (t + a + 1))
    by_cases hk0 : k.val = 0
    · simpa [g, hk0] using hk.symm
    · exfalso
      exact hinj (t + k.val) (t + a + 1) (by omega) ht (by omega) hk
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < a + 1
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : a + 1 ≤ i := by omega
      let t := i - (a + 1)
      have hit : i = t + a + 1 := by omega
      have htm : t < m := by omega
      have hti : t < i := by omega
      have hmod : t % (a + 1) = i % (a + 1) := by
        rw [hit, show t + a + 1 = t + (a + 1) by omega, Nat.add_mod_right]
      calc
        f i = f (t + a + 1) := by rw [hit]
        _ = f t := hstep t (by omega)
        _ = f (t % (a + 1)) := ih t hti htm
        _ = f (i % (a + 1)) := by rw [hmod]

private lemma erdos628_build_disjoint_clique {n a : ℕ} (G : SimpleGraph (Fin n))
    (X : Finset (Fin n)) (hX : G.IsNClique a X)
    (hcommon : ∀ s : Finset (Fin n), G.IsNClique a s →
      a + 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card) :
    ∀ i, i ≤ a → ∃ A : List (Fin n), A.length = i ∧ A.Nodup ∧ (∀ v ∈ A, v ∉ X) ∧
      ∃ R : Finset (Fin n), R ⊆ X ∧ R.card = a - i ∧ Disjoint A.toFinset R ∧
        G.IsClique (A.toFinset ∪ R : Finset (Fin n)) := by
  intro i hi
  induction i with
  | zero =>
    exact ⟨[], rfl, List.nodup_nil, by simp, X, Subset.rfl, by simp [hX.card_eq],
      by simp, by simpa using hX.isClique⟩
  | succ i ih =>
    obtain ⟨A, hlen, hnod, hnotX, R, hRX, hRcard, hdisj, hcl⟩ := ih (by omega)
    let S : Finset (Fin n) := A.toFinset ∪ R
    have hScard : S.card = a := by
      rw [card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnod, hlen, hRcard]
      omega
    have hS : G.IsNClique a S := ⟨hcl, hScard⟩
    let N := univ.filter (fun v => ∀ u ∈ S, G.Adj v u)
    have hN : a + 1 ≤ N.card := hcommon S hS
    have hXRcard : (X \ R).card < N.card := by
      have h1 : (X \ R).card = X.card - R.card := card_sdiff_of_subset hRX
      rw [hX.card_eq, hRcard] at h1
      omega
    obtain ⟨w, hwN, hwXR⟩ := exists_mem_notMem_of_card_lt_card hXRcard
    have hwS : ∀ u ∈ S, G.Adj w u := (mem_filter.mp hwN).2
    have hwNotS : w ∉ S := fun h => G.irrefl (hwS w h)
    have hwNotA : w ∉ A := fun h => hwNotS (mem_union_left R (List.mem_toFinset.mpr h))
    have hwNotR : w ∉ R := fun h => hwNotS (mem_union_right A.toFinset h)
    have hwNotX : w ∉ X := by
      intro hx
      exact hwXR (mem_sdiff.mpr ⟨hx, hwNotR⟩)
    have hRpos : 0 < R.card := by omega
    obtain ⟨x, hxR⟩ := card_pos.mp hRpos
    let R' := R.erase x
    let A' := A ++ [w]
    have hA'len : A'.length = i + 1 := by simp [A', hlen]
    have hA'nod : A'.Nodup := by
      rw [List.nodup_append]
      exact ⟨hnod, List.nodup_singleton w, fun u hu v hv => by
        simp only [List.mem_singleton] at hv
        subst hv
        exact fun he => hwNotA (he ▸ hu)⟩
    have hA'notX : ∀ v ∈ A', v ∉ X := by
      intro v hv
      simp only [A', List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hnotX v hv
      · exact hwNotX
    have hR'X : R' ⊆ X := (erase_subset x R).trans hRX
    have hR'card : R'.card = a - (i + 1) := by
      rw [card_erase_of_mem hxR, hRcard]
      omega
    have hdisj' : Disjoint A'.toFinset R' := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvR : v ∈ R := mem_of_mem_erase hv2
      simp only [A', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, mem_union, mem_singleton, List.mem_toFinset] at hv1
      rcases hv1 with hvA | rfl
      · exact (Finset.disjoint_left.mp hdisj) (List.mem_toFinset.mpr hvA) hvR
      · exact hwNotR hvR
    have hcl' : G.IsClique (A'.toFinset ∪ R' : Finset (Fin n)) := by
      have hsub : A'.toFinset ∪ R' ⊆ insert w S := by
        intro v hv
        simp only [A', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, mem_union, mem_singleton, List.mem_toFinset] at hv
        rcases hv with (hv | hvw) | hv
        · exact mem_insert_of_mem (mem_union_left R (List.mem_toFinset.mpr hv))
        · rw [hvw]
          exact mem_insert_self w S
        · exact mem_insert_of_mem (mem_union_right A.toFinset (mem_of_mem_erase hv))
      have hins : G.IsClique (insert w S : Finset (Fin n)) := by
        rw [Finset.coe_insert]
        exact hcl.insert (fun u hu _ => hwS u hu)
      exact hins.subset (Finset.coe_subset.mpr hsub)
    exact ⟨A', hA'len, hA'nod, hA'notX, R', hR'X, hR'card, hdisj', hcl'⟩

private def Erdos628Good {n : ℕ} (X : Finset (Fin n)) (a : ℕ) (G : SimpleGraph (Fin n))
    (A : List (Fin n)) : Prop :=
  a ≤ A.length ∧ A.Nodup ∧ (∀ v ∈ A, v ∉ X) ∧
    ∀ i j (hij : i < j) (hj : j < A.length), j - i ≤ a →
      G.Adj (A[i]'(lt_trans hij hj)) A[j]

private lemma erdos628_exists_maximal_good {n : ℕ} (X : Finset (Fin n)) (a : ℕ)
    (G : SimpleGraph (Fin n)) (A₀ : List (Fin n)) (hA₀ : Erdos628Good X a G A₀) :
    ∃ A : List (Fin n), Erdos628Good X a G A ∧
      ∀ w : Fin n, w ∉ X →
        (∀ i (hi : i < A.length), A.length - a ≤ i → G.Adj A[i] w) → w ∈ A := by
  have hmain : ∀ d : ℕ, ∀ A : List (Fin n), Erdos628Good X a G A → n - A.length = d →
      ∃ B : List (Fin n), Erdos628Good X a G B ∧
        ∀ w : Fin n, w ∉ X →
          (∀ i (hi : i < B.length), B.length - a ≤ i → G.Adj B[i] w) → w ∈ B := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro A hA hd
      by_cases hmax : ∀ w : Fin n, w ∉ X →
          (∀ i (hi : i < A.length), A.length - a ≤ i → G.Adj A[i] w) → w ∈ A
      · exact ⟨A, hA, hmax⟩
      · push Not at hmax
        obtain ⟨w, hwX, hwadj, hwA⟩ := hmax
        let A' := A ++ [w]
        have hA'nod : A'.Nodup := by
          rw [List.nodup_append]
          exact ⟨hA.2.1, List.nodup_singleton w, fun u hu v hv => by
            simp only [List.mem_singleton] at hv
            subst hv
            exact fun he => hwA (he ▸ hu)⟩
        have hAlen : a ≤ A.length := hA.1
        have hA'good : Erdos628Good X a G A' := by
          refine ⟨by simp [A']; omega, hA'nod, ?_, ?_⟩
          · intro v hv
            simp only [A', List.mem_append, List.mem_singleton] at hv
            rcases hv with hv | rfl
            · exact hA.2.2.1 v hv
            · exact hwX
          · intro i j hij hj hdiff
            have hj_orig := hj
            simp only [A', List.length_append, List.length_singleton] at hj
            by_cases hjlt : j < A.length
            · have hi' : i < A.length := lt_trans hij hjlt
              have e1 : A'[i]'(lt_trans hij hj_orig) = A[i] := List.getElem_append_left hi'
              have e2 : A'[j]'hj_orig = A[j] := List.getElem_append_left hjlt
              rw [e1, e2]
              exact hA.2.2.2 i j hij hjlt hdiff
            · have hj_eq : j = A.length := by omega
              subst hj_eq
              have hi' : i < A.length := hij
              have e1 : A'[i]'(lt_trans hij hj_orig) = A[i] := List.getElem_append_left hi'
              have e2 : A'[A.length]'hj_orig = w := by simp [A']
              rw [e1, e2]
              exact hwadj i hi' (by omega)
        have hlen_le : A'.length ≤ n := by
          have := List.toFinset_card_of_nodup hA'nod
          have hc : A'.toFinset.card ≤ (univ : Finset (Fin n)).card := card_le_univ _
          simpa using this.symm.trans_le hc
        have hAle : A.length < n := by
          simp only [A', List.length_append, List.length_singleton] at hlen_le
          omega
        have hlt : n - A'.length < d := by
          simp only [A', List.length_append, List.length_singleton]
          omega
        exact ih (n - A'.length) hlt A' hA'good rfl
  exact hmain (n - A₀.length) A₀ hA₀ rfl

private lemma erdos628_mod_pigeonhole_bound {a m r₀ : ℕ} (ha : 3 ≤ a)
    (S : Finset ℕ) (hS : S ⊆ Finset.range m) (hcard : a ≤ S.card)
    (hmod : ∀ q ∈ S, q % (a + 1) = r₀) : a + 1 ≤ m := by
  let T := S.image (fun q => q / (a + 1))
  have hinj : Set.InjOn (fun q => q / (a + 1)) S := by
    intro x hx y hy hxy
    dsimp only at hxy
    have h1 := Nat.div_add_mod x (a + 1)
    have h2 := Nat.div_add_mod y (a + 1)
    rw [hmod x hx] at h1
    rw [hmod y hy] at h2
    rw [hxy] at h1
    omega
  have hTcard : a ≤ T.card := by
    simpa [T, card_image_of_injOn hinj] using hcard
  have hex : ∃ k ∈ T, a - 1 ≤ k := by
    by_contra! hlt
    have hsub : T ⊆ Finset.range (a - 1) := by
      intro k hk
      exact mem_range.mpr (hlt k hk)
    have hle := card_le_card hsub
    rw [card_range] at hle
    omega
  obtain ⟨k, hkT, hkge⟩ := hex
  obtain ⟨q, hqS, hqk⟩ := mem_image.mp hkT
  have hqm : q < m := mem_range.mp (hS hqS)
  have hdiv : (a + 1) * k ≤ q := by
    rw [← hqk]
    exact Nat.mul_div_le q (a + 1)
  have h2le : 2 ≤ k := by omega
  have hmul : 2 * (a + 1) ≤ (a + 1) * k := by
    rw [Nat.mul_comm 2 (a + 1)]
    exact Nat.mul_le_mul_left (a + 1) h2le
  omega

private lemma erdos628_common_mod_const {n a : ℕ} (G : SimpleGraph (Fin n))
    (X L NL : Finset (Fin n)) (A : List (Fin n)) (ha : 3 ≤ a)
    (hAnotX : ∀ v ∈ A, v ∉ X)
    (hAadj : ∀ i j (hij : i < j) (hj : j < A.length), j - i ≤ a →
      G.Adj (A[i]'(lt_trans hij hj)) A[j])
    (hLmem_iff : ∀ v : Fin n, v ∈ L ↔
      ∃ i : ℕ, ∃ hi : i < A.length, A.length - a ≤ i ∧ A[i] = v)
    (hNL_adj : ∀ w ∈ NL, ∀ u ∈ L, G.Adj w u)
    (hNLcompl_card : a ≤ (NL \ X).card)
    (hNLcompl_sub : ∀ w ∈ NL \ X, ∃ q : ℕ, ∃ hq : q < A.length - a, A[q] = w)
    (hXcol : (G.induce (X : Set (Fin n))ᶜ).Colorable (a + 1)) :
    a + 1 ≤ A.length - a ∧
      ∀ w ∈ NL \ X, ∃ q : ℕ, ∃ hq : q < A.length - a,
        A[q] = w ∧ q % (a + 1) = (A.length - a - 1) % (a + 1) := by
  let p := A.length
  let ϕ := hXcol.some
  have hpa_pos : a ≤ p - a := by
    have hsub : NL \ X ⊆ (A.take (p - a)).toFinset := by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := hNLcompl_sub w hw
      rw [List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨q, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take]
    have h1 : (NL \ X).card ≤ (A.take (p - a)).length :=
      (card_le_card hsub).trans (List.toFinset_card_le _)
    rw [List.length_take] at h1
    omega
  have hp_ge_2a : a + 1 ≤ p := by omega
  let f : ℕ → Fin (a + 1) := fun i =>
    if hi : i < p then ϕ ⟨A[i], hAnotX A[i] (List.getElem_mem hi)⟩ else 0
  have hfinj : ∀ i j, i < j → j < p → j - i ≤ a → f i ≠ f j := by
    intro i j hij hj hdiff heq
    have hi : i < p := lt_trans hij hj
    simp only [f, hi, hj, dif_pos] at heq
    exact ϕ.valid (v := ⟨A[i], hAnotX A[i] (List.getElem_mem hi)⟩)
      (w := ⟨A[j], hAnotX A[j] (List.getElem_mem hj)⟩) (hAadj i j hij hj hdiff) heq
  have hfper := erdos628_periodic_of_window_inj f hp_ge_2a hfinj
  let r₀ := (p - a - 1) % (a + 1)
  have hqmod : ∀ w ∈ NL \ X, ∃ q : ℕ, ∃ hq : q < p - a, A[q] = w ∧ q % (a + 1) = r₀ := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := hNLcompl_sub w hw
    have hqp : q < p := by omega
    refine ⟨q, hq, rfl, ?_⟩
    have hq_ne_tail : ∀ i, p - a ≤ i → i < p → f q ≠ f i := by
      intro i hige hip heq
      simp only [f, hqp, hip, dif_pos] at heq
      have hiL' : A[i] ∈ L := (hLmem_iff A[i]).mpr ⟨i, hip, hige, rfl⟩
      have hwL : ∀ u ∈ L, G.Adj A[q] u := hNL_adj A[q] (mem_sdiff.mp hw).1
      exact ϕ.valid (v := ⟨A[q], hAnotX A[q] (List.getElem_mem hqp)⟩)
        (w := ⟨A[i], hAnotX A[i] (List.getElem_mem hip)⟩) (hwL A[i] hiL') heq
    have hf_eq : f q = f (p - a - 1) := by
      let g : Fin (a + 1) → Fin (a + 1) := fun idx => f (p - a - 1 + idx.val)
      have hginj : Function.Injective g := by
        intro k₁ k₂ hk
        rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
        · exfalso
          exact hfinj (p - a - 1 + k₁.val) (p - a - 1 + k₂.val) (by omega) (by omega)
            (by omega) hk
        · exact Fin.ext heq
        · exfalso
          exact hfinj (p - a - 1 + k₂.val) (p - a - 1 + k₁.val) (by omega) (by omega)
            (by omega) hk.symm
      have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hginj
      obtain ⟨k, hk⟩ := hgsurj (f q)
      by_cases hk0 : k.val = 0
      · simpa [g, hk0] using hk.symm
      · exfalso
        exact hq_ne_tail (p - a - 1 + k.val) (by omega) (by omega) hk.symm
    rw [hfper q hqp, hfper (p - a - 1) (by omega)] at hf_eq
    by_contra hne_mod
    rcases lt_trichotomy (q % (a + 1)) r₀ with hlt | heq | hgt
    · exact hfinj (q % (a + 1)) r₀ hlt
        (by have := Nat.mod_lt (p - a - 1) (by omega : 0 < a + 1); omega)
        (by have := Nat.mod_lt (p - a - 1) (by omega : 0 < a + 1); omega) hf_eq
    · exact hne_mod heq
    · exact hfinj r₀ (q % (a + 1)) hgt
        (by have := Nat.mod_lt q (by omega : 0 < a + 1); omega)
        (by have := Nat.mod_lt q (by omega : 0 < a + 1); omega) hf_eq.symm
  let S : Finset ℕ := (Finset.range (p - a)).filter (fun q => q % (a + 1) = r₀)
  have hSsub : S ⊆ Finset.range (p - a) := filter_subset _ _
  have hSmod : ∀ q ∈ S, q % (a + 1) = r₀ := fun q hq => (mem_filter.mp hq).2
  have hNL_in_S : NL \ X ⊆ S.image (fun q => if hq : q < p then A[q] else A[0]'(by omega)) := by
    intro w hw
    obtain ⟨q, hq, rfl, hqm⟩ := hqmod w hw
    have hqp : q < p := by omega
    refine mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_range.mpr hq, hqm⟩, by simp [hqp]⟩
  have hScard : a ≤ S.card := le_trans hNLcompl_card ((card_le_card hNL_in_S).trans card_image_le)
  exact ⟨erdos628_mod_pigeonhole_bound ha S hSsub hScard hSmod, hqmod⟩

theorem OMA.solution :
    OMA.R_Erdos628_erdos_628_R1_H2_R1_H1_R1.H1 := by
  intro n k G hχ hk hcrit a b ha hab hsum hfreeB hnotfreeA hcommon hk_le
  by_cases hba : b = a
  · subst hba
    exact absurd hfreeB hnotfreeA
  by_cases hba1 : b = a + 1
  · exfalso
    unfold CliqueFree at hnotfreeA
    push Not at hnotfreeA
    obtain ⟨s, hs⟩ := hnotfreeA
    have hN : a ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card := by
      have := hcommon s hs
      omega
    have hpos : 0 < (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hvadj : ∀ u ∈ s, G.Adj v u := (mem_filter.mp hv).2
    have hvnot : v ∉ s := fun h => G.irrefl (hvadj v h)
    have hcl : G.IsClique (insert v s : Finset (Fin n)) := by
      rw [Finset.coe_insert]
      exact hs.isClique.insert (fun u hu _ => hvadj u hu)
    have hcard : (insert v s).card = b := by
      rw [card_insert_of_notMem hvnot, hs.card_eq]
      omega
    exact hfreeB (insert v s) ⟨hcl, hcard⟩
  have hba2 : b = a + 2 := by omega
  have hk2 : k = 2 * a + 1 := by omega
  subst hba2
  subst hk2
  by_contra hsplit
  unfold CliqueFree at hnotfreeA
  push Not at hnotfreeA
  obtain ⟨X, hX⟩ := hnotfreeA
  have hcommon' : ∀ s : Finset (Fin n), G.IsNClique a s →
      a + 1 ≤ (univ.filter (fun v => ∀ u ∈ s, G.Adj v u)).card := by
    intro s hs
    have := hcommon s hs
    omega
  obtain ⟨A₀, hA₀len, hA₀nod, hA₀notX, R₀, hR₀X, hR₀card, _, hA₀cl⟩ :=
    erdos628_build_disjoint_clique G X hX hcommon' a le_rfl
  have hR₀emp : R₀ = ∅ := card_eq_zero.mp (by omega)
  subst hR₀emp
  simp only [union_empty] at hA₀cl
  have hA₀good : Erdos628Good X a G A₀ := by
    refine ⟨by omega, hA₀nod, hA₀notX, ?_⟩
    intro i j hij hj _
    have hiA : A₀[i] ∈ A₀.toFinset := List.mem_toFinset.mpr (List.getElem_mem (lt_trans hij hj))
    have hjA : A₀[j] ∈ A₀.toFinset := List.mem_toFinset.mpr (List.getElem_mem hj)
    have hne : A₀[i] ≠ A₀[j] := fun he => (Nat.ne_of_lt hij) (hA₀nod.getElem_inj_iff.mp he)
    exact hA₀cl hiA hjA hne
  obtain ⟨A, hAgood, hAmax⟩ := erdos628_exists_maximal_good X a G A₀ hA₀good
  let p := A.length
  have hp_ge : a ≤ p := hAgood.1
  have hAnod : A.Nodup := hAgood.2.1
  have hAnotX : ∀ v ∈ A, v ∉ X := hAgood.2.2.1
  have hAadj : ∀ i j (hij : i < j) (hj : j < p), j - i ≤ a →
      G.Adj (A[i]'(lt_trans hij hj)) A[j] := hAgood.2.2.2
  let L : Finset (Fin n) := (A.drop (p - a)).toFinset
  have hLdrop_len : (A.drop (p - a)).length = a := by
    rw [List.length_drop]
    omega
  have hLdrop_nod : (A.drop (p - a)).Nodup := hAnod.drop
  have hLcard : L.card = a := by
    dsimp [L]
    rw [List.toFinset_card_of_nodup hLdrop_nod, hLdrop_len]
  have hLmem_iff : ∀ v : Fin n, v ∈ L ↔ ∃ i : ℕ, ∃ hi : i < p, p - a ≤ i ∧ A[i] = v := by
    intro v
    dsimp [L]
    rw [List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [List.length_drop] at hj
      refine ⟨p - a + j, by omega, by omega, ?_⟩
      rw [List.getElem_drop]
    · rintro ⟨i, hi, hge, rfl⟩
      refine ⟨i - (p - a), by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
  have hLcl : G.IsClique (L : Set (Fin n)) := by
    intro u hu v hv huv
    obtain ⟨i, hi, hige, rfl⟩ := (hLmem_iff u).mp hu
    obtain ⟨j, hj, hjge, rfl⟩ := (hLmem_iff v).mp hv
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hAadj i j hlt hj (by omega)
    · exact absurd rfl huv
    · exact (hAadj j i hgt hi (by omega)).symm
  have hL : G.IsNClique a L := ⟨hLcl, hLcard⟩
  let NL := univ.filter (fun v => ∀ u ∈ L, G.Adj v u)
  have hNLcard : a + 1 ≤ NL.card := hcommon' L hL
  have hNLX_card : (NL ∩ X).card ≤ 1 := by
    by_contra! hgt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
    have huL : ∀ w ∈ L, G.Adj u w := (mem_filter.mp (mem_inter.mp hu).1).2
    have hvL : ∀ w ∈ L, G.Adj v w := (mem_filter.mp (mem_inter.mp hv).1).2
    have huX : u ∈ X := (mem_inter.mp hu).2
    have hvX : v ∈ X := (mem_inter.mp hv).2
    have huvAdj : G.Adj u v := hX.isClique huX hvX huv
    have huNotL : u ∉ L := fun h => G.irrefl (huL u h)
    have hvNotL : v ∉ L := fun h => G.irrefl (hvL v h)
    let T := insert u (insert v L)
    have hTcl : G.IsClique (T : Set (Fin n)) := by
      change G.IsClique ((insert u (insert v L) : Finset (Fin n)) : Set (Fin n))
      rw [Finset.coe_insert, Finset.coe_insert]
      apply IsClique.insert
      · exact hLcl.insert (fun w hw _ => hvL w hw)
      · intro w hw _
        simp only [Set.mem_insert_iff, mem_coe] at hw
        rcases hw with rfl | hw
        · exact huvAdj
        · exact huL w hw
    have hTcard : T.card = a + 2 := by
      dsimp [T]
      have huNotvL : u ∉ insert v L := by
        simp only [mem_insert, not_or]
        exact ⟨huv, huNotL⟩
      rw [card_insert_of_notMem huNotvL, card_insert_of_notMem hvNotL, hLcard]
    exact hfreeB T ⟨hTcl, hTcard⟩
  have hNLcompl_card : a ≤ (NL \ X).card := by
    have hsdiff := card_sdiff_add_card_inter NL X
    omega
  have hNLcompl_sub : ∀ w ∈ NL \ X, ∃ q : ℕ, ∃ hq : q < p - a, A[q] = w := by
    intro w hw
    have hwNL := (mem_sdiff.mp hw).1
    have hwNotX := (mem_sdiff.mp hw).2
    have hwL : ∀ u ∈ L, G.Adj w u := (mem_filter.mp hwNL).2
    have hwA : w ∈ A := by
      apply hAmax w hwNotX
      intro i hi hige
      have hiL : A[i] ∈ L := (hLmem_iff A[i]).mpr ⟨i, hi, hige, rfl⟩
      exact (hwL A[i] hiL).symm
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hwA
    have hq_lt : q < p - a := by
      by_contra! hge
      have hqL : A[q] ∈ L := (hLmem_iff A[q]).mpr ⟨q, hq, hge, rfl⟩
      exact G.irrefl (hwL A[q] hqL)
    exact ⟨q, hq_lt, rfl⟩
  have hXcol : (G.induce (X : Set (Fin n))ᶜ).Colorable (a + 1) := by
    simpa using erdos628_compl_colorable_of_no_split G hsplit (by omega) hX
  obtain ⟨hp_sub_ge, hqmod⟩ := erdos628_common_mod_const G X L NL A ha hAnotX hAadj
    hLmem_iff (fun w hw => (mem_filter.mp hw).2) hNLcompl_card hNLcompl_sub hXcol
  let r₀ := (p - a - 1) % (a + 1)
  have hLcol : (G.induce (L : Set (Fin n))ᶜ).Colorable (a + 1) := by
    simpa using erdos628_compl_colorable_of_no_split G hsplit (by omega) hL
  let ψ := hLcol.some
  have hprefix_notL : ∀ i (hi : i < p - a), (A[i]'(by omega)) ∉ L := by
    intro i hi hiL
    obtain ⟨j, hj, hjge, hj_eq⟩ := (hLmem_iff (A[i]'(by omega))).mp hiL
    have : i = j := hAnod.getElem_inj_iff.mp hj_eq.symm
    omega
  let gψ : ℕ → Fin (a + 1) := fun i =>
    if hi : i < p - a then ψ ⟨A[i]'(by omega), hprefix_notL i hi⟩ else 0
  have hgψ_inj : ∀ i j, i < j → j < p - a → j - i ≤ a → gψ i ≠ gψ j := by
    intro i j hij hj hdiff heq
    have hi : i < p - a := lt_trans hij hj
    simp only [gψ, hi, hj, dif_pos] at heq
    exact ψ.valid (v := ⟨A[i]'(by omega), hprefix_notL i hi⟩)
      (w := ⟨A[j]'(by omega), hprefix_notL j hj⟩) (hAadj i j hij (by omega) hdiff) heq
  have hgψ_per := erdos628_periodic_of_window_inj gψ hp_sub_ge hgψ_inj
  have hr₀_lt : r₀ < p - a :=
    lt_of_lt_of_le (Nat.mod_lt (p - a - 1) (by omega : 0 < a + 1)) hp_sub_ge
  let c₀ : Fin (a + 1) := gψ r₀
  let usedX : Finset (Fin (a + 1)) :=
    (NL ∩ X).image (fun x => if hxL : x ∈ (L : Set (Fin n))ᶜ then ψ ⟨x, hxL⟩ else 0)
  let used : Finset (Fin (a + 1)) := insert c₀ usedX
  have hused_card : used.card ≤ 2 := by
    have h1 : usedX.card ≤ (NL ∩ X).card := card_image_le
    have h2 : used.card ≤ usedX.card + 1 := card_insert_le _ _
    omega
  have huniv_card : (univ : Finset (Fin (a + 1))).card = a + 1 := Fintype.card_fin (a + 1)
  have hdiff_pos : 0 < ((univ : Finset (Fin (a + 1))) \ used).card := by
    have hle := card_sdiff_add_card_inter (univ : Finset (Fin (a + 1))) used
    have : used.card < (univ : Finset (Fin (a + 1))).card := by omega
    have hsub : used ⊆ univ := subset_univ _
    have hs := card_sdiff_of_subset hsub
    omega
  obtain ⟨j, hj⟩ := card_pos.mp hdiff_pos
  have hj_not : j ∉ used := (mem_sdiff.mp hj).2
  have hmisses : ∀ v : {x : Fin n // x ∉ L}, ψ v = j → ∃ u : L, ¬ G.Adj v.val u.val := by
    intro v hv
    by_contra hno
    push Not at hno
    have hvNL : v.val ∈ NL := mem_filter.mpr ⟨mem_univ _, fun u hu => hno ⟨u, hu⟩⟩
    by_cases hvX : v.val ∈ X
    · have hvNX : v.val ∈ NL ∩ X := mem_inter.mpr ⟨hvNL, hvX⟩
      have hj_used : j ∈ used := by
        apply mem_insert_of_mem
        refine mem_image.mpr ⟨v.val, hvNX, ?_⟩
        have hvLc : v.val ∈ (L : Set (Fin n))ᶜ := v.property
        rw [dif_pos hvLc]
        exact hv
      exact hj_not hj_used
    · have hvNXc : v.val ∈ NL \ X := mem_sdiff.mpr ⟨hvNL, hvX⟩
      obtain ⟨q, hq, hAq, hqmod'⟩ := hqmod v.val hvNXc
      have h1 : gψ q = c₀ := by
        rw [hgψ_per q hq, hqmod']
      have hq' : q < p - a := hq
      have h2 : ψ v = gψ q := by
        change ψ v = (if hi : q < p - a then ψ ⟨A[q]'(by omega), hprefix_notL q hi⟩ else 0)
        rw [dif_pos hq']
        exact congrArg ψ (Subtype.ext hAq.symm)
      have hj_eq : j = c₀ := hv.symm.trans (h2.trans h1)
      exact hj_not (hj_eq ▸ mem_insert_self c₀ usedX)
  have hcol2a := erdos628_colorable_of_missed_class G L ψ j hmisses
  have hle2a : G.chromaticNumber ≤ ((L.card + ((a + 1) - 1) : ℕ) : ℕ∞) := hcol2a.chromaticNumber_le
  rw [hχ, hLcard, ENat.natCast_le_natCast] at hle2a
  omega
