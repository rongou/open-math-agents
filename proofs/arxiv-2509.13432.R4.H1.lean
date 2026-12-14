import OMAReductions.R_arxiv_2509_13432_R4
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_arxiv_2509_13432_R4.H1 := by
  classical
  intro n hn edge _ _ htrans hdeg
  let Out (v : Fin n) : Finset (Fin n) := Finset.univ.filter (edge v)
  let In (v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun u => edge u v)
  have memOut (v u : Fin n) : u ∈ Out v ↔ edge v u := by
    simp [Out]
  have memIn (v u : Fin n) : u ∈ In v ↔ edge u v := by
    simp [In]
  have outCard (v : Fin n) : (Out v).card = 2 := by
    have hs : (↑(Out v) : Set (Fin n)) = {u | edge v u} := by
      ext u
      change u ∈ Out v ↔ edge v u
      exact memOut v u
    simpa only [← hs, Set.ncard_coe_finset] using hdeg v
  have inCardEq (x y : Fin n) : (In x).card = (In y).card := by
    obtain ⟨σ, hσ, haut⟩ := htrans x y
    have hm : (In x).map σ.toEmbedding = In y := by
      ext a
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        apply (memIn y (σ b)).2
        rw [← hσ]
        exact (haut b x).2 ((memIn x b).1 hb)
      · intro ha
        obtain ⟨b, rfl⟩ := σ.surjective a
        refine Finset.mem_map.mpr ⟨b, (memIn x b).2 ?_, rfl⟩
        apply (haut b x).1
        rw [hσ]
        exact (memIn y (σ b)).1 ha
    simpa only [Finset.card_map] using congrArg Finset.card hm
  have filterCount (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ v ∈ s, (if p v then (1 : ℕ) else 0) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const]
  have count (s t : Finset (Fin n)) :
      (∑ v ∈ s, (t.filter (edge v)).card) =
        ∑ u ∈ t, (s.filter (fun v => edge v u)).card := by
    simp only [filterCount]
    exact Finset.sum_comm
  have inCard (x : Fin n) : (In x).card = 2 := by
    have h := count Finset.univ Finset.univ
    change (∑ v : Fin n, (Out v).card) = ∑ u : Fin n, (In u).card at h
    have hInEq : ∀ u, (In u).card = (In x).card := fun u => inCardEq u x
    simp only [outCard, hInEq, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at h
    exact (mul_left_cancel₀ (Nat.ne_of_gt hn) h).symm
  have hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion Out).card := by
    intro s
    let t := s.biUnion Out
    have hout (v : Fin n) (hv : v ∈ s) : t.filter (edge v) = Out v := by
      ext u
      rw [Finset.mem_filter, memOut]
      exact ⟨And.right, fun he =>
        ⟨Finset.mem_biUnion.mpr ⟨v, hv, (memOut v u).2 he⟩, he⟩⟩
    have hin (u : Fin n) : (s.filter (fun v => edge v u)).card ≤ 2 := by
      rw [← inCard u]
      apply Finset.card_le_card
      intro v hv
      exact (memIn u v).2 (Finset.mem_filter.mp hv).2
    have h : s.card * 2 ≤ t.card * 2 := calc
      s.card * 2 = ∑ _v ∈ s, (2 : ℕ) := by simp [Finset.sum_const]
      _ = ∑ v ∈ s, (t.filter (edge v)).card := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hout v hv, outCard]
      _ = ∑ u ∈ t, (s.filter (fun v => edge v u)).card := count s t
      _ ≤ ∑ _u ∈ t, (2 : ℕ) := Finset.sum_le_sum (fun u _ => hin u)
      _ = t.card * 2 := by simp [Finset.sum_const]
    change s.card ≤ t.card
    omega
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective] at hall
  obtain ⟨f, hf, hfOut⟩ := hall
  let σ₀ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hσ₀ (v : Fin n) : σ₀ v ∈ Out v := hfOut v
  have herase (v : Fin n) : ∃ u, (Out v).erase (σ₀ v) = {u} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_erase_of_mem (hσ₀ v), outCard]
  choose g hg using herase
  have hgmem (v : Fin n) : g v ∈ (Out v).erase (σ₀ v) := by
    simp [hg v]
  have hgNe (v : Fin n) : g v ≠ σ₀ v :=
    (Finset.mem_erase.mp (hgmem v)).1
  have hgEdge (v : Fin n) : edge v (g v) :=
    (memOut v (g v)).1 (Finset.mem_erase.mp (hgmem v)).2
  have hgInj : Function.Injective g := by
    intro a b hab
    let u := g b
    have hp : σ₀.symm u ∈ In u := by
      apply (memIn u (σ₀.symm u)).2
      have he := (memOut (σ₀.symm u) (σ₀ (σ₀.symm u))).1 (hσ₀ (σ₀.symm u))
      simpa only [σ₀.apply_symm_apply] using he
    have hc : ((In u).erase (σ₀.symm u)).card = 1 := by
      rw [Finset.card_erase_of_mem hp, inCard]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
    have hm (v : Fin n) (hv : g v = u) : v ∈ (In u).erase (σ₀.symm u) := by
      refine Finset.mem_erase.mpr ⟨?_, (memIn u v).2 ?_⟩
      · intro he
        apply hgNe v
        calc
          g v = u := hv
          _ = σ₀ (σ₀.symm u) := (σ₀.apply_symm_apply u).symm
          _ = σ₀ v := congrArg (fun z => σ₀ z) he.symm
      · rw [← hv]
        exact hgEdge v
    have ha : a = w := by
      simpa only [hw, Finset.mem_singleton] using hm a hab
    have hb : b = w := by
      simpa only [hw, Finset.mem_singleton] using hm b rfl
    exact ha.trans hb.symm
  let σ₁ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hgInj)
  let F : Fin 2 → Equiv.Perm (Fin n) := fun i => if i = 0 then σ₀ else σ₁
  have hF0 (v : Fin n) : F 0 v = σ₀ v := by
    simp [F]
  have hF1 (v : Fin n) : F 1 v = g v := by
    change (if (1 : Fin 2) = 0 then σ₀ else σ₁) v = g v
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  refine ⟨F, ?_, ?_⟩
  · intro v i
    fin_cases i
    · exact (hF0 v).symm ▸ (memOut v (σ₀ v)).1 (hσ₀ v)
    · exact (hF1 v).symm ▸ hgEdge v
  · intro v u he
    by_cases h : u = σ₀ v
    · refine ⟨0, (hF0 v).trans h.symm, ?_⟩
      intro i hi
      fin_cases i
      · rfl
      · exact (hgNe v ((hF1 v).symm.trans (hi.trans h))).elim
    · have hm : u ∈ (Out v).erase (σ₀ v) :=
        Finset.mem_erase.mpr ⟨h, (memOut v u).2 he⟩
      have hu : u = g v := by
        simpa only [hg v, Finset.mem_singleton] using hm
      refine ⟨1, (hF1 v).trans hu.symm, ?_⟩
      intro i hi
      fin_cases i
      · exact (h (hi.symm.trans (hF0 v))).elim
      · rfl
