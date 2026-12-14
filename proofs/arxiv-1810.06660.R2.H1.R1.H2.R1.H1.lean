import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R1

namespace Arxiv181006660H1

section OrbitParity

variable {Γ : Type} [Group Γ]

private noncomputable def q0 (g x : Γ) : Finset Γ := by
  classical
  exact (Finset.range (orderOf g)).image (fun m => x * g ^ m)

private lemma q1 (g x : Γ) (hd : 0 < orderOf g) : x ∈ q0 g x := by
  classical
  rw [q0, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr hd, by simp⟩

private lemma q2 (g x : Γ) (hd : 0 < orderOf g) : (q0 g x).Nonempty :=
  ⟨x, q1 g x hd⟩

private lemma q3 (g x : Γ) (hd : 0 < orderOf g) (m : ℕ) :
    q0 g (x * g ^ m) = q0 g x := by
  classical
  set d := orderOf g
  ext y
  simp only [q0, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩
    refine ⟨(m + j) % d, Nat.mod_lt _ hd, ?_⟩
    rw [mul_assoc, ← pow_add, pow_mod_orderOf]
  · rintro ⟨k, hk, rfl⟩
    let j : ℕ := (d - m % d + k) % d
    refine ⟨j, Nat.mod_lt _ hd, ?_⟩
    rw [mul_assoc, ← pow_add, ← pow_mod_orderOf]
    have hmod : (m + j) % d = k := by
      have hm_lt : m % d < d := Nat.mod_lt m hd
      have h1 : (m + j) % d = (m % d + (d - m % d + k)) % d := by
        dsimp only [j]
        rw [Nat.add_mod, Nat.mod_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      have h3 : m % d + (d - m % d + k) = d + k := by omega
      rw [h1, h3, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
    rw [hmod]

private noncomputable def q4 (A : Finset Γ) : Γ := by
  classical
  exact if h : A.Nonempty then h.choose else 1

private lemma q5 {A : Finset Γ} (hA : A.Nonempty) : q4 A ∈ A := by
  classical
  simp only [q4, dif_pos hA]
  exact hA.choose_spec

private lemma q6 (g : Γ) (hd : 0 < orderOf g) (x : Γ) :
    ∃ m : ℕ, m < orderOf g ∧ q4 (q0 g x) * g ^ m = x := by
  classical
  set r := q4 (q0 g x)
  have hmem : r ∈ q0 g x := q5 (q2 g x hd)
  rw [q0, Finset.mem_image] at hmem
  rcases hmem with ⟨t, _, ht⟩
  have heq : q0 g r = q0 g x := by
    rw [← ht]
    exact q3 g x hd t
  have hx : x ∈ q0 g r := by
    rw [heq]
    exact q1 g x hd
  rw [q0, Finset.mem_image] at hx
  rcases hx with ⟨m, hm, hmx⟩
  exact ⟨m, Finset.mem_range.mp hm, hmx⟩

private noncomputable def q7 (g : Γ) (hd : 0 < orderOf g) (x : Γ) : ℕ :=
  Classical.choose (q6 g hd x)

private lemma q8 (g : Γ) (hd : 0 < orderOf g) (x : Γ) :
    q7 g hd x < orderOf g :=
  (Classical.choose_spec (q6 g hd x)).1

private lemma q9 (g : Γ) (hd : 0 < orderOf g) (x : Γ) :
    q4 (q0 g x) * g ^ q7 g hd x = x :=
  (Classical.choose_spec (q6 g hd x)).2

private lemma q10 (g : Γ) {r : Γ} {m₁ m₂ : ℕ}
    (hm₁ : m₁ < orderOf g) (hm₂ : m₂ < orderOf g)
    (heq : r * g ^ m₁ = r * g ^ m₂) : m₁ = m₂ := by
  have hpow : g ^ m₁ = g ^ m₂ := mul_left_cancel heq
  have hmod : m₁ ≡ m₂ [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
  change m₁ % orderOf g = m₂ % orderOf g at hmod
  rwa [Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] at hmod

private lemma q11 (g : Γ) (hd : 0 < orderOf g) (x : Γ) :
    q7 g hd (x * g) = (q7 g hd x + 1) % orderOf g := by
  have horb : q0 g (x * g) = q0 g x := by
    simpa [pow_one] using q3 g x hd 1
  have hrep : q4 (q0 g (x * g)) = q4 (q0 g x) := congrArg q4 horb
  have h1 : q4 (q0 g x) * g ^ q7 g hd (x * g) = x * g := by
    rw [← hrep]
    exact q9 g hd (x * g)
  have h2 : q4 (q0 g x) * g ^ ((q7 g hd x + 1) % orderOf g) = x * g := by
    rw [pow_mod_orderOf, pow_succ, ← mul_assoc, q9 g hd x]
  exact q10 g (q8 g hd (x * g)) (Nat.mod_lt _ hd) (h1.trans h2.symm)

private lemma q12 (g : Γ) (hd : 0 < orderOf g) (hev : Even (orderOf g)) (x : Γ) :
    q7 g hd (x * g) % 2 ≠ q7 g hd x % 2 := by
  rw [q11 g hd x]
  have h2 : 2 ∣ orderOf g := even_iff_two_dvd.mp hev
  rw [Nat.mod_mod_of_dvd (q7 g hd x + 1) h2]
  omega

end OrbitParity

private lemma q13
    (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hn : 16 ≤ n)
    (Γ : Type) [Group Γ] (f : Fin n ≃ Γ) (S : Finset Γ)
    (hev : ∀ s ∈ S, Even (orderOf s))
    (hs : ∀ u v, G.Adj u v ↔ (f u)⁻¹ * f v ∈ S) :
    G.lineGraph.Colorable k := by
  classical
  let _ : Fintype Γ := Fintype.ofEquiv (Fin n) f
  -- S is symmetric
  have hS_symm : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hsS
    have hadj : G.Adj (f.symm 1) (f.symm s) := (hs _ _).mpr (by simpa using hsS)
    have hsym : G.Adj (f.symm s) (f.symm 1) := hadj.symm
    have hmem := (hs _ _).mp hsym
    simpa using hmem
  -- S has cardinality k
  have hS_card : S.card = k := by
    let u₀ : Fin n := ⟨0, by omega⟩
    have hdeg : (G.neighborFinset u₀).card = k := by
      rw [G.card_neighborFinset_eq_degree]
      exact hreg u₀
    rw [← hdeg]
    symm
    refine Finset.card_bij (fun v _ => (f u₀)⁻¹ * f v) ?_ ?_ ?_
    · intro v hv
      exact (hs u₀ v).mp ((G.mem_neighborFinset u₀ v).mp hv)
    · intro v₁ _ v₂ _ heq
      exact f.injective (mul_left_cancel heq)
    · intro s hsS
      refine ⟨f.symm (f u₀ * s), ?_, by simp⟩
      rw [G.mem_neighborFinset]
      exact (hs u₀ _).mpr (by simpa using hsS)
  -- Every element of S has positive order
  have hord_pos : ∀ s ∈ S, 0 < orderOf s :=
    fun s _ => (isOfFinOrder_of_finite s).orderOf_pos
  -- Symmetric edge color function on ordered pairs (u, v)
  let pairColor : Fin n → Fin n → Γ := fun u v =>
    let x := f u
    let y := f v
    let s := x⁻¹ * y
    if s⁻¹ = s then s
    else if f.symm s < f.symm s⁻¹ then
      if h : 0 < orderOf s then
        if q7 s h x % 2 = 0 then s else s⁻¹
      else s
    else
      if h : 0 < orderOf s⁻¹ then
        if q7 s⁻¹ h y % 2 = 0 then s⁻¹ else s
      else s⁻¹
  have hpair_symm : ∀ u v : Fin n, pairColor u v = pairColor v u := by
    intro u v
    dsimp only [pairColor]
    have hinv : ((f v)⁻¹ * f u) = ((f u)⁻¹ * f v)⁻¹ := by group
    rw [hinv, inv_inv]
    set s := (f u)⁻¹ * f v
    by_cases h1 : s⁻¹ = s
    · rw [if_pos h1, if_pos h1.symm, h1]
    · have h1' : s ≠ s⁻¹ := fun h => h1 h.symm
      rw [if_neg h1, if_neg h1']
      by_cases hlt : f.symm s < f.symm s⁻¹
      · have hnot : ¬ f.symm s⁻¹ < f.symm s := not_lt.mpr hlt.le
        rw [if_pos hlt, if_neg hnot]
      · have hne : f.symm s ≠ f.symm s⁻¹ := fun h => h1' (f.symm.injective h)
        have hlt' : f.symm s⁻¹ < f.symm s := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        rw [if_neg hlt, if_pos hlt']
  let edgeColor : Sym2 (Fin n) → Γ := Sym2.lift ⟨pairColor, hpair_symm⟩
  have hedge_mem : ∀ e : G.edgeSet, edgeColor e.1 ∈ S := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change pairColor u v ∈ S
      have hadj : G.Adj u v := he
      have hsS : (f u)⁻¹ * f v ∈ S := (hs u v).mp hadj
      have hsinvS : ((f u)⁻¹ * f v)⁻¹ ∈ S := hS_symm _ hsS
      dsimp only [pairColor]
      split_ifs <;> assumption
  -- Two distinct incident edges never get the same color
  have hedge_valid : ∀ {e₁ e₂ : G.edgeSet}, G.lineGraph.Adj e₁ e₂ →
      edgeColor e₁.1 ≠ edgeColor e₂.1 := by
    intro e₁ e₂ hadj
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
    rcases hadj with ⟨hne, v, hv₁, hv₂⟩
    obtain ⟨u₁, hu₁⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨u₂, hu₂⟩ := Sym2.mem_iff_exists.mp hv₂
    have he₁_adj : G.Adj v u₁ := by
      have h := e₁.2
      rw [hu₁] at h
      exact h
    have he₂_adj : G.Adj v u₂ := by
      have h := e₂.2
      rw [hu₂] at h
      exact h
    have hu_ne : u₁ ≠ u₂ := by
      intro heq
      apply hne
      apply Subtype.ext
      rw [hu₁, hu₂, heq]
    have hcol₁ : edgeColor e₁.1 = pairColor v u₁ := by
      rw [hu₁]; rfl
    have hcol₂ : edgeColor e₂.1 = pairColor v u₂ := by
      rw [hu₂]; rfl
    rw [hcol₁, hcol₂]
    set x := f v
    set s₁ := x⁻¹ * f u₁
    set s₂ := x⁻¹ * f u₂
    have hs₁S : s₁ ∈ S := (hs v u₁).mp he₁_adj
    have hs₂S : s₂ ∈ S := (hs v u₂).mp he₂_adj
    have hs_ne : s₁ ≠ s₂ := by
      intro heq
      apply hu_ne
      exact f.injective (mul_left_cancel heq)
    have hpair_in : ∀ u : Fin n, pairColor v u = (x⁻¹ * f u) ∨ pairColor v u = (x⁻¹ * f u)⁻¹ := by
      intro u
      dsimp only [pairColor]
      split_ifs <;> simp [x]
    intro hsame
    have h1 : pairColor v u₁ = s₁ ∨ pairColor v u₁ = s₁⁻¹ := hpair_in u₁
    have h2 : pairColor v u₂ = s₂ ∨ pairColor v u₂ = s₂⁻¹ := hpair_in u₂
    have hs_inv : s₁ = s₂⁻¹ := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact hs_ne (h1.symm.trans (hsame.trans h2))
      · exact h1.symm.trans (hsame.trans h2)
      · have h := h1.symm.trans (hsame.trans h2)
        have := congrArg Inv.inv h
        simpa using this
      · exfalso
        have h := h1.symm.trans (hsame.trans h2)
        have := congrArg Inv.inv h
        exact hs_ne (by simpa using this)
    have hs₁_not_inv : s₁⁻¹ ≠ s₁ := by
      intro h
      apply hs_ne
      have h2 : s₁⁻¹ = s₂ := by simpa using congrArg Inv.inv hs_inv
      exact h.symm.trans h2
    have hs₂_eq : s₂ = s₁⁻¹ := by
      rw [hs_inv, inv_inv]
    have hs₂_not_inv : s₂⁻¹ ≠ s₂ := by
      rw [hs₂_eq, inv_inv]
      exact fun h => hs₁_not_inv h.symm
    have hfu₁ : f u₁ = x * s₁ := by
      simp [s₁]
    have hfu₂ : f u₂ = x * s₁⁻¹ := by
      rw [← hs₂_eq]; simp [s₂]
    by_cases hlt : f.symm s₁ < f.symm s₁⁻¹
    · have hnot : ¬ f.symm s₂ < f.symm s₂⁻¹ := by
        rw [hs₂_eq, inv_inv]
        exact not_lt.mpr hlt.le
      have hp1 : pairColor v u₁ = if q7 s₁ (hord_pos s₁ hs₁S) x % 2 = 0 then s₁ else s₁⁻¹ := by
        dsimp only [pairColor]
        change (if s₁⁻¹ = s₁ then _ else if f.symm s₁ < f.symm s₁⁻¹ then
          if h : 0 < orderOf s₁ then if q7 s₁ h x % 2 = 0 then s₁ else s₁⁻¹ else s₁ else _) = _
        rw [if_neg hs₁_not_inv, if_pos hlt, dif_pos (hord_pos s₁ hs₁S)]
      have hp2 : pairColor v u₂ =
          if q7 s₁ (hord_pos s₁ hs₁S) (x * s₁⁻¹) % 2 = 0 then s₁ else s₁⁻¹ := by
        dsimp only [pairColor]
        change (if s₂⁻¹ = s₂ then _ else if f.symm s₂ < f.symm s₂⁻¹ then _ else
          if h : 0 < orderOf s₂⁻¹ then
            if q7 s₂⁻¹ h (f u₂) % 2 = 0 then s₂⁻¹ else s₂ else s₂⁻¹) = _
        rw [if_neg hs₂_not_inv, if_neg hnot, hfu₂]
        simp only [hs₂_eq, inv_inv, dif_pos (hord_pos s₁ hs₁S)]
      have hpar := q12 s₁ (hord_pos s₁ hs₁S) (hev s₁ hs₁S) (x * s₁⁻¹)
      have hmul : x * s₁⁻¹ * s₁ = x := by group
      rw [hmul] at hpar
      rw [hp1, hp2] at hsame
      split_ifs at hsame with ha hb
      · exact hpar (by omega)
      · exact hs₁_not_inv hsame.symm
      · exact hs₁_not_inv hsame
      · have ha1 : q7 s₁ (hord_pos s₁ hs₁S) x % 2 = 1 := by omega
        have hb1 : q7 s₁ (hord_pos s₁ hs₁S) (x * s₁⁻¹) % 2 = 1 := by omega
        exact hpar (by omega)
    · have hne_sym : f.symm s₁ ≠ f.symm s₁⁻¹ := fun h => hs₁_not_inv (f.symm.injective h).symm
      have hlt2 : f.symm s₂ < f.symm s₂⁻¹ := by
        rw [hs₂_eq, inv_inv]
        exact lt_of_le_of_ne (not_lt.mp hlt) hne_sym.symm
      have hp1 : pairColor v u₁ =
          if q7 s₂ (hord_pos s₂ hs₂S) (x * s₂⁻¹) % 2 = 0 then s₂ else s₂⁻¹ := by
        dsimp only [pairColor]
        change (if s₁⁻¹ = s₁ then _ else if f.symm s₁ < f.symm s₁⁻¹ then _ else
          if h : 0 < orderOf s₁⁻¹ then
            if q7 s₁⁻¹ h (f u₁) % 2 = 0 then s₁⁻¹ else s₁ else s₁⁻¹) = _
        rw [if_neg hs₁_not_inv, if_neg hlt, hfu₁]
        simp only [hs_inv, inv_inv, dif_pos (hord_pos s₂ hs₂S)]
      have hp2 : pairColor v u₂ =
          if q7 s₂ (hord_pos s₂ hs₂S) x % 2 = 0 then s₂ else s₂⁻¹ := by
        dsimp only [pairColor]
        change (if s₂⁻¹ = s₂ then _ else if f.symm s₂ < f.symm s₂⁻¹ then
          if h : 0 < orderOf s₂ then if q7 s₂ h x % 2 = 0 then s₂ else s₂⁻¹ else s₂ else _) = _
        rw [if_neg hs₂_not_inv, if_pos hlt2, dif_pos (hord_pos s₂ hs₂S)]
      have hpar := q12 s₂ (hord_pos s₂ hs₂S) (hev s₂ hs₂S) (x * s₂⁻¹)
      have hmul : x * s₂⁻¹ * s₂ = x := by group
      rw [hmul] at hpar
      rw [hp1, hp2] at hsame
      split_ifs at hsame with ha hb
      · exact hpar (by omega)
      · exact hs₂_not_inv hsame.symm
      · exact hs₂_not_inv hsame
      · have ha1 : q7 s₂ (hord_pos s₂ hs₂S) (x * s₂⁻¹) % 2 = 1 := by omega
        have hb1 : q7 s₂ (hord_pos s₂ hs₂S) x % 2 = 1 := by omega
        exact hpar (by omega)
  let eS : {s : Γ // s ∈ S} ≃ Fin k :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])
  refine ⟨SimpleGraph.Coloring.mk (fun e => eS ⟨edgeColor e.1, hedge_mem e⟩) ?_⟩
  intro e₁ e₂ hadj heq
  exact hedge_valid hadj (congrArg Subtype.val (eS.injective heq))

end Arxiv181006660H1

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R1.H1 := by
  intro n k G _ hreg hn _ _ _ Γ _ f S hev hs
  exact Arxiv181006660H1.q13 n k G hreg hn Γ f S hev hs
