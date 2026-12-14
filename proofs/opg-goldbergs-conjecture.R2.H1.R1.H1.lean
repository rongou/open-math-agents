import OMAReductions.R_opg_goldbergs_conjecture_R2_H1_R1
import Mathlib

/-!
Proof of Vizing's Theorem on finite simple loopless edge-sets (OMA.R_opg_goldbergs_conjecture_R2_H1_R1.H1).
-/

open scoped Sym2

section VizingProof

private def ProperCol {V : Type} {k : ℕ} (s : Finset (Sym2 V)) (c : Sym2 V → Fin k) : Prop :=
  ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

private def MissingCol {V : Type} {k : ℕ} (s : Finset (Sym2 V)) (c : Sym2 V → Fin k)
    (v : V) (a : Fin k) : Prop :=
  ∀ e ∈ s, v ∈ e → c e ≠ a

private lemma exists_missing {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : Finset (Sym2 V)) (c : Sym2 V → Fin k) (_hc : ProperCol s c)
    (v : V) (hdeg : (s.filter (fun e => v ∈ e)).card < k) :
    ∃ a : Fin k, MissingCol s c v a := by
  classical
  let used : Finset (Fin k) := (s.filter (fun e => v ∈ e)).image c
  have hcard : used.card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_image_le hdeg
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, fun e he hv => ?_⟩
  intro hce
  apply ha
  rw [Finset.mem_image]
  exact ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩, hce⟩

private lemma sym2_eq_of_mem {V : Type} {u v w : V} (hw : w ∈ s(u, v)) (h1 : w ≠ u) : w = v := by
  rw [Sym2.mem_iff] at hw
  exact hw.resolve_left h1

private lemma sym2_pair_eq_iff {V : Type} {u v₁ v₂ : V} (h1 : v₁ ≠ u) (_h2 : v₂ ≠ u) :
    s(u, v₁) = s(u, v₂) ↔ v₁ = v₂ := by
  constructor
  · intro h
    have hv : v₁ ∈ s(u, v₂) := by rw [← h]; exact Sym2.mem_mk_right u v₁
    exact sym2_eq_of_mem hv h1
  · intro h; rw [h]

private lemma rotate_fan {V : Type} [DecidableEq V] {k : ℕ}
    (s : Finset (Sym2 V)) (u : V) (F : List V) (col : Fin k) (c : Sym2 V → Fin k)
    (hc : ProperCol s c)
    (hFne : F ≠ [])
    (hFnodup : F.Nodup)
    (hFne_u : ∀ v ∈ F, v ≠ u)
    (hFedges : ∀ i : ℕ, (hi : 0 < i) → (hi2 : i < F.length) →
      s(u, F[i]) ∈ s ∧ MissingCol s c F[i - 1] (c s(u, F[i])))
    (hcol_last : MissingCol s c (F.getLast hFne) col)
    (hcol_u : MissingCol s c u col)
    (h0_notin : s(u, F.head hFne) ∉ s) :
    ∃ c' : Sym2 V → Fin k, ProperCol (insert (s(u, F.head hFne)) s) c' := by
  classical
  let idxOf (e : Sym2 V) : Option (Fin F.length) :=
    Fin.find? (fun i : Fin F.length => e = s(u, F[i]))
  let c' (e : Sym2 V) : Fin k :=
    match idxOf e with
    | none => c e
    | some i =>
      if h : i.1 + 1 < F.length then c s(u, F[i.1 + 1]) else col
  have hidx_spec : ∀ i : Fin F.length, idxOf s(u, F[i]) = some i := by
    intro i
    apply Fin.find?_eq_some_iff.mpr
    refine ⟨decide_eq_true rfl, fun j hj => ?_⟩
    simp only [decide_eq_false_iff_not]
    intro hjeq
    have hFi : F[i] ≠ u := hFne_u _ (List.getElem_mem _)
    have hFj : F[j] ≠ u := hFne_u _ (List.getElem_mem _)
    have heq : F[i] = F[j] := (sym2_pair_eq_iff hFi hFj).mp hjeq
    exact absurd (Fin.ext (hFnodup.getElem_inj_iff.mp heq)) (Fin.ne_of_lt hj).symm
  have hidx_eq : ∀ e i, idxOf e = some i → e = s(u, F[i]) := by
    intro e i hi
    exact of_decide_eq_true (Fin.find?_eq_some_iff.mp hi).1
  refine ⟨c', fun e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩ => ?_⟩
  by_cases hwu : w = u
  · rw [hwu] at hw₁ hw₂
    -- At vertex u, all edges in insert e0 s have distinct c' colors
    rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
    rcases Finset.mem_insert.mp he₂ with rfl | he₂'
    · exact absurd rfl hne
    · -- e₁ = s(u, F.head), e₂ ∈ s
      have h0 : (0 : ℕ) < F.length := List.length_pos_of_ne_nil hFne
      have he1_eq : s(u, F.head hFne) = s(u, F[(⟨0, h0⟩ : Fin F.length)]) := by
        simp [List.head_eq_getElem]
      have hc1 : c' (s(u, F.head hFne)) =
          if h : 1 < F.length then c s(u, F[1]) else col := by
        dsimp [c']
        rw [he1_eq, hidx_spec ⟨0, h0⟩]
      cases hidx2 : idxOf e₂ with
      | none =>
        have hc2 : c' e₂ = c e₂ := by dsimp [c']; rw [hidx2]
        rw [hc1, hc2]
        split_ifs with h1
        · intro heq
          have hmem1 : s(u, F[1]) ∈ s := (hFedges 1 Nat.zero_lt_one h1).1
          have hne12 : s(u, F[1]) ≠ e₂ := by
            intro h
            have : idxOf e₂ = some ⟨1, h1⟩ := by rw [← h]; exact hidx_spec ⟨1, h1⟩
            rw [this] at hidx2; contradiction
          exact hc _ hmem1 _ he₂' hne12 ⟨u, Sym2.mem_mk_left _ _, hw₂⟩ heq
        · exact fun heq => hcol_u _ he₂' hw₂ heq.symm
      | some j =>
        have he2_eq : e₂ = s(u, F[j]) := hidx_eq e₂ j hidx2
        have hj0 : 0 < j.1 := by
          by_contra hle
          have hjz : j.1 = 0 := Nat.eq_zero_of_not_pos hle
          have : e₂ = s(u, F.head hFne) := by
            rw [he2_eq]; congr 1; simp [List.head_eq_getElem, hjz]
          exact h0_notin (this ▸ he₂')
        have h1 : 1 < F.length := lt_of_le_of_lt hj0 j.2
        have hc2 : c' e₂ = if h : j.1 + 1 < F.length then c s(u, F[j.1 + 1]) else col := by
          dsimp [c']; rw [hidx2]
        rw [hc1, hc2, dif_pos h1]
        split_ifs with hj1
        · intro heq
          have hmem1 : s(u, F[1]) ∈ s := (hFedges 1 Nat.zero_lt_one h1).1
          have hmem2 : s(u, F[j.1 + 1]) ∈ s := (hFedges (j.1 + 1) (Nat.succ_pos _) hj1).1
          have hne12 : s(u, F[1]) ≠ s(u, F[j.1 + 1]) := by
            intro h
            have hF1 : F[1] ≠ u := hFne_u _ (List.getElem_mem _)
            have hFj1 : F[j.1 + 1] ≠ u := hFne_u _ (List.getElem_mem _)
            have := hFnodup.getElem_inj_iff.mp ((sym2_pair_eq_iff hF1 hFj1).mp h)
            omega
          exact hc _ hmem1 _ hmem2 hne12 ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ heq
        · exact fun heq => hcol_u _ (hFedges 1 Nat.zero_lt_one h1).1 (Sym2.mem_mk_left _ _) heq
    · -- e₁ ∈ s, e₂ = s(u, F.head)
      have h0 : (0 : ℕ) < F.length := List.length_pos_of_ne_nil hFne
      have he2_eq : s(u, F.head hFne) = s(u, F[(⟨0, h0⟩ : Fin F.length)]) := by
        simp [List.head_eq_getElem]
      have hc2 : c' (s(u, F.head hFne)) =
          if h : 1 < F.length then c s(u, F[1]) else col := by
        dsimp [c']
        rw [he2_eq, hidx_spec ⟨0, h0⟩]
      cases hidx1 : idxOf e₁ with
      | none =>
        have hc1 : c' e₁ = c e₁ := by dsimp [c']; rw [hidx1]
        rw [hc1, hc2]
        split_ifs with h1
        · intro heq
          have hmem2 : s(u, F[1]) ∈ s := (hFedges 1 Nat.zero_lt_one h1).1
          have hne12 : e₁ ≠ s(u, F[1]) := by
            intro h
            have : idxOf e₁ = some ⟨1, h1⟩ := by rw [h]; exact hidx_spec ⟨1, h1⟩
            rw [this] at hidx1; contradiction
          exact hc _ he₁' _ hmem2 hne12 ⟨u, hw₁, Sym2.mem_mk_left _ _⟩ heq
        · exact fun heq => hcol_u _ he₁' hw₁ heq
      | some i =>
        have he1_eq : e₁ = s(u, F[i]) := hidx_eq e₁ i hidx1
        have hi0 : 0 < i.1 := by
          by_contra hle
          have hiz : i.1 = 0 := Nat.eq_zero_of_not_pos hle
          have : e₁ = s(u, F.head hFne) := by
            rw [he1_eq]; congr 1; simp [List.head_eq_getElem, hiz]
          exact h0_notin (this ▸ he₁')
        have h1 : 1 < F.length := lt_of_le_of_lt hi0 i.2
        have hc1 : c' e₁ = if h : i.1 + 1 < F.length then c s(u, F[i.1 + 1]) else col := by
          dsimp [c']; rw [hidx1]
        rw [hc1, hc2, dif_pos h1]
        split_ifs with hi1
        · intro heq
          have hmem1 : s(u, F[i.1 + 1]) ∈ s := (hFedges (i.1 + 1) (Nat.succ_pos _) hi1).1
          have hmem2 : s(u, F[1]) ∈ s := (hFedges 1 Nat.zero_lt_one h1).1
          have hne12 : s(u, F[i.1 + 1]) ≠ s(u, F[1]) := by
            intro h
            have hFi1 : F[i.1 + 1] ≠ u := hFne_u _ (List.getElem_mem _)
            have hF1 : F[1] ≠ u := hFne_u _ (List.getElem_mem _)
            have := hFnodup.getElem_inj_iff.mp ((sym2_pair_eq_iff hFi1 hF1).mp h)
            omega
          exact hc _ hmem1 _ hmem2 hne12 ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ heq
        · exact fun heq => hcol_u _ (hFedges 1 Nat.zero_lt_one h1).1 (Sym2.mem_mk_left _ _) heq.symm
    · -- e₁ ∈ s, e₂ ∈ s
      cases hidx1 : idxOf e₁ with
      | none =>
        cases hidx2 : idxOf e₂ with
        | none =>
          have hc1 : c' e₁ = c e₁ := by dsimp [c']; rw [hidx1]
          have hc2 : c' e₂ = c e₂ := by dsimp [c']; rw [hidx2]
          rw [hc1, hc2]
          exact hc _ he₁' _ he₂' hne ⟨u, hw₁, hw₂⟩
        | some j =>
          have hc1 : c' e₁ = c e₁ := by dsimp [c']; rw [hidx1]
          have hc2 : c' e₂ = if h : j.1 + 1 < F.length then c s(u, F[j.1 + 1]) else col := by
            dsimp [c']; rw [hidx2]
          rw [hc1, hc2]
          split_ifs with hj1
          · intro heq
            have hmem2 : s(u, F[j.1 + 1]) ∈ s := (hFedges (j.1 + 1) (Nat.succ_pos _) hj1).1
            have hne12 : e₁ ≠ s(u, F[j.1 + 1]) := by
              intro h
              have : idxOf e₁ = some ⟨j.1 + 1, hj1⟩ := by rw [h]; exact hidx_spec ⟨j.1 + 1, hj1⟩
              rw [this] at hidx1; contradiction
            exact hc _ he₁' _ hmem2 hne12 ⟨u, hw₁, Sym2.mem_mk_left _ _⟩ heq
          · exact fun heq => hcol_u _ he₁' hw₁ heq
      | some i =>
        cases hidx2 : idxOf e₂ with
        | none =>
          have hc1 : c' e₁ = if h : i.1 + 1 < F.length then c s(u, F[i.1 + 1]) else col := by
            dsimp [c']; rw [hidx1]
          have hc2 : c' e₂ = c e₂ := by dsimp [c']; rw [hidx2]
          rw [hc1, hc2]
          split_ifs with hi1
          · intro heq
            have hmem1 : s(u, F[i.1 + 1]) ∈ s := (hFedges (i.1 + 1) (Nat.succ_pos _) hi1).1
            have hne12 : s(u, F[i.1 + 1]) ≠ e₂ := by
              intro h
              have : idxOf e₂ = some ⟨i.1 + 1, hi1⟩ := by rw [← h]; exact hidx_spec ⟨i.1 + 1, hi1⟩
              rw [this] at hidx2; contradiction
            exact hc _ hmem1 _ he₂' hne12 ⟨u, Sym2.mem_mk_left _ _, hw₂⟩ heq
          · exact fun heq => hcol_u _ he₂' hw₂ heq.symm
        | some j =>
          have hc1 : c' e₁ = if h : i.1 + 1 < F.length then c s(u, F[i.1 + 1]) else col := by
            dsimp [c']; rw [hidx1]
          have hc2 : c' e₂ = if h : j.1 + 1 < F.length then c s(u, F[j.1 + 1]) else col := by
            dsimp [c']; rw [hidx2]
          have hij : i ≠ j := by
            intro h
            rw [hidx_eq e₁ i hidx1, hidx_eq e₂ j hidx2, h] at hne
            exact hne rfl
          rw [hc1, hc2]
          split_ifs with hi1 hj1
          · intro heq
            have hmem1 : s(u, F[i.1 + 1]) ∈ s := (hFedges (i.1 + 1) (Nat.succ_pos _) hi1).1
            have hmem2 : s(u, F[j.1 + 1]) ∈ s := (hFedges (j.1 + 1) (Nat.succ_pos _) hj1).1
            have hne12 : s(u, F[i.1 + 1]) ≠ s(u, F[j.1 + 1]) := by
              intro h
              have hFi1 : F[i.1 + 1] ≠ u := hFne_u _ (List.getElem_mem _)
              have hFj1 : F[j.1 + 1] ≠ u := hFne_u _ (List.getElem_mem _)
              have heq_idx := hFnodup.getElem_inj_iff.mp ((sym2_pair_eq_iff hFi1 hFj1).mp h)
              apply hij; ext; omega
            exact hc _ hmem1 _ hmem2 hne12 ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ heq
          · exact fun heq => hcol_u _ (hFedges (i.1 + 1) (Nat.succ_pos _) hi1).1 (Sym2.mem_mk_left _ _) heq
          · exact fun heq => hcol_u _ (hFedges (j.1 + 1) (Nat.succ_pos _) (by omega)).1 (Sym2.mem_mk_left _ _) heq.symm
          · exfalso; apply hij; ext; omega
  · -- w ≠ u
    cases hidx1 : idxOf e₁ with
    | none =>
      cases hidx2 : idxOf e₂ with
      | none =>
        have he1' : e₁ ∈ s := by
          rcases Finset.mem_insert.mp he₁ with rfl | h
          · have h0 : (0 : ℕ) < F.length := List.length_pos_of_ne_nil hFne
            have : idxOf (s(u, F.head hFne)) = some ⟨0, h0⟩ := by
              rw [show s(u, F.head hFne) = s(u, F[(⟨0, h0⟩ : Fin F.length)]) by simp [List.head_eq_getElem]]
              exact hidx_spec ⟨0, h0⟩
            rw [this] at hidx1; contradiction
          · exact h
        have he2' : e₂ ∈ s := by
          rcases Finset.mem_insert.mp he₂ with rfl | h
          · have h0 : (0 : ℕ) < F.length := List.length_pos_of_ne_nil hFne
            have : idxOf (s(u, F.head hFne)) = some ⟨0, h0⟩ := by
              rw [show s(u, F.head hFne) = s(u, F[(⟨0, h0⟩ : Fin F.length)]) by simp [List.head_eq_getElem]]
              exact hidx_spec ⟨0, h0⟩
            rw [this] at hidx2; contradiction
          · exact h
        have hc1 : c' e₁ = c e₁ := by dsimp [c']; rw [hidx1]
        have hc2 : c' e₂ = c e₂ := by dsimp [c']; rw [hidx2]
        rw [hc1, hc2]
        exact hc _ he1' _ he2' hne ⟨w, hw₁, hw₂⟩
      | some j =>
        have he1' : e₁ ∈ s := by
          rcases Finset.mem_insert.mp he₁ with rfl | h
          · have h0 : (0 : ℕ) < F.length := List.length_pos_of_ne_nil hFne
            have : idxOf (s(u, F.head hFne)) = some ⟨0, h0⟩ := by
              rw [show s(u, F.head hFne) = s(u, F[(⟨0, h0⟩ : Fin F.length)]) by simp [List.head_eq_getElem]]
              exact hidx_spec ⟨0, h0⟩
            rw [this] at hidx1; contradiction
          · exact h
        have hwj : w = F[j] := by
          rw [hidx_eq e₂ j hidx2] at hw₂
          exact sym2_eq_of_mem hw₂ hwu
        have hc1 : c' e₁ = c e₁ := by dsimp [c']; rw [hidx1]
        have hc2 : c' e₂ = if h : j.1 + 1 < F.length then c s(u, F[j.1 + 1]) else col := by
          dsimp [c']; rw [hidx2]
        rw [hc1, hc2]
        split_ifs with hj1
        · have hmiss := (hFedges (j.1 + 1) (Nat.succ_pos _) hj1).2
          simp only [Nat.add_sub_cancel] at hmiss
          exact fun heq => hmiss _ he1' (hwj ▸ hw₁) heq
        · have hlast : F[j] = F.getLast hFne := by
            have hjeq : (j : ℕ) = F.length - 1 := by have := j.2; omega
            rw [List.getLast_eq_getElem]
            simp only [Fin.getElem_fin, hjeq]
          exact fun heq => hcol_last _ he1' (hlast ▸ hwj ▸ hw₁) heq
    | some i =>
      cases hidx2 : idxOf e₂ with
      | none =>
        have he2' : e₂ ∈ s := by
          rcases Finset.mem_insert.mp he₂ with rfl | h
          · have h0 : (0 : ℕ) < F.length := List.length_pos_of_ne_nil hFne
            have : idxOf (s(u, F.head hFne)) = some ⟨0, h0⟩ := by
              rw [show s(u, F.head hFne) = s(u, F[(⟨0, h0⟩ : Fin F.length)]) by simp [List.head_eq_getElem]]
              exact hidx_spec ⟨0, h0⟩
            rw [this] at hidx2; contradiction
          · exact h
        have hwi : w = F[i] := by
          rw [hidx_eq e₁ i hidx1] at hw₁
          exact sym2_eq_of_mem hw₁ hwu
        have hc1 : c' e₁ = if h : i.1 + 1 < F.length then c s(u, F[i.1 + 1]) else col := by
          dsimp [c']; rw [hidx1]
        have hc2 : c' e₂ = c e₂ := by dsimp [c']; rw [hidx2]
        rw [hc1, hc2]
        split_ifs with hi1
        · have hmiss := (hFedges (i.1 + 1) (Nat.succ_pos _) hi1).2
          simp only [Nat.add_sub_cancel] at hmiss
          exact fun heq => hmiss _ he2' (hwi ▸ hw₂) heq.symm
        · have hlast : F[i] = F.getLast hFne := by
            have hieq : (i : ℕ) = F.length - 1 := by have := i.2; omega
            rw [List.getLast_eq_getElem]
            simp only [Fin.getElem_fin, hieq]
          exact fun heq => hcol_last _ he2' (hlast ▸ hwi ▸ hw₂) heq.symm
      | some j =>
        exfalso
        have hwi : w = F[i] := by
          rw [hidx_eq e₁ i hidx1] at hw₁
          exact sym2_eq_of_mem hw₁ hwu
        have hwj : w = F[j] := by
          rw [hidx_eq e₂ j hidx2] at hw₂
          exact sym2_eq_of_mem hw₂ hwu
        have hij : i = j := by
          ext; exact hFnodup.getElem_inj_iff.mp (hwi.symm.trans hwj)
        rw [hidx_eq e₁ i hidx1, hidx_eq e₂ j hidx2, hij] at hne
        exact hne rfl

private def chainEdges {V : Type} [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | x :: y :: rest => insert s(x, y) (chainEdges (y :: rest))

private lemma mem_chainEdges_iff {V : Type} [DecidableEq V] (L : List V) (e : Sym2 V) :
    e ∈ chainEdges L ↔ ∃ t : ℕ, ∃ ht : t + 1 < L.length, e = s(L[t], L[t + 1]) := by
  induction L with
  | nil => simp [chainEdges]
  | cons x rest ih =>
    cases rest with
    | nil => simp [chainEdges]
    | cons y rest' =>
      simp only [chainEdges, Finset.mem_insert, ih, List.length_cons]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨t + 1, by omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | zero => exact Or.inl rfl
        | succ t' => exact Or.inr ⟨t', by omega, rfl⟩

private lemma mem_of_mem_chainEdges {V : Type} [DecidableEq V] {L : List V} {e : Sym2 V} {w : V}
    (he : e ∈ chainEdges L) (hw : w ∈ e) : w ∈ L := by
  rw [mem_chainEdges_iff] at he
  obtain ⟨t, ht, rfl⟩ := he
  rw [Sym2.mem_iff] at hw
  rcases hw with rfl | rfl <;> exact List.getElem_mem _

private lemma chainEdges_last_unique {V : Type} [DecidableEq V] {L : List V} (hLne : L ≠ [])
    (hLnodup : L.Nodup) {e : Sym2 V} (he : e ∈ chainEdges L) (hlast : L.getLast hLne ∈ e) :
    ∃ hlen : 2 ≤ L.length, e = s(L[L.length - 2], L[L.length - 1]) := by
  rw [mem_chainEdges_iff] at he
  obtain ⟨t, ht, rfl⟩ := he
  have hlen : 2 ≤ L.length := by omega
  refine ⟨hlen, ?_⟩
  rw [List.getLast_eq_getElem] at hlast
  rw [Sym2.mem_iff] at hlast
  rcases hlast with h | h
  · have := hLnodup.getElem_inj_iff.mp h
    omega
  · have := hLnodup.getElem_inj_iff.mp h
    have ht' : t = L.length - 2 := by omega
    subst ht'
    simp only [show L.length - 2 + 1 = L.length - 1 by omega]

private lemma exists_max_kempe {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : Finset (Sym2 V)) (hloop : ∀ e ∈ s, ¬ e.IsDiag)
    (c : Sym2 V → Fin k) (hc : ProperCol s c) (a d : Fin k) (had : a ≠ d)
    (v₀ : V) (hmiss0 : MissingCol s c v₀ d) :
    ∃ L : List V, ∃ hLne : L ≠ [], L.head hLne = v₀ ∧ L.Nodup ∧
      (∀ t : ℕ, (ht : t + 1 < L.length) →
        s(L[t], L[t + 1]) ∈ s ∧ c s(L[t], L[t + 1]) = (if Even t then a else d)) ∧
      (∀ y : V, s(L.getLast hLne, y) ∈ s →
        c s(L.getLast hLne, y) ≠ (if Even (L.length - 1) then a else d)) := by
  classical
  let Valid (L : List V) : Prop :=
    ∃ hLne : L ≠ [], L.head hLne = v₀ ∧ L.Nodup ∧
      ∀ t : ℕ, (ht : t + 1 < L.length) →
        s(L[t], L[t + 1]) ∈ s ∧ c s(L[t], L[t + 1]) = (if Even t then a else d)
  let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun m => ∃ L : List V, Valid L ∧ L.length = m)
  have h1mem : 1 ∈ lens := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, [v₀], ⟨List.cons_ne_nil _ _, rfl, List.nodup_singleton _, fun t ht => by simp at ht⟩, rfl⟩
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  let m := lens.max' ⟨1, h1mem⟩
  have hm_mem : m ∈ lens := Finset.max'_mem lens ⟨1, h1mem⟩
  rw [Finset.mem_filter, Finset.mem_range] at hm_mem
  obtain ⟨_, L, ⟨hLne, hLhead, hLnodup, hLedges⟩, hLlen⟩ := hm_mem
  refine ⟨L, hLne, hLhead, hLnodup, hLedges, fun y hy hcy => ?_⟩
  by_cases hyL : y ∈ L
  · obtain ⟨t, ht, hyt⟩ := List.mem_iff_getElem.mp hyL
    have hyne : y ≠ L.getLast hLne := by
      intro heq
      rw [heq] at hy
      exact hloop _ hy (Sym2.mk_isDiag_iff.mpr rfl)
    rw [List.getLast_eq_getElem] at hyne hy hcy
    have ht_lt : t < L.length - 1 := by
      rcases lt_trichotomy t (L.length - 1) with h | h | h
      · exact h
      · exfalso; apply hyne; rw [← hyt]; congr 1
      · omega
    by_cases ht_prev : t + 1 = L.length - 1
    · have hed := (hLedges t (by omega)).2
      have hsym : s(L[L.length - 1], y) = s(L[t], L[t + 1]) := by
        rw [← hyt, Sym2.eq_swap]
        simp only [ht_prev]
      rw [hsym, hed] at hcy
      by_cases hevt : Even t
      · have hodd : ¬ Even (L.length - 1) := by rw [← ht_prev, Nat.even_add_one]; exact not_not.mpr hevt
        simp [hevt, hodd] at hcy
        exact had hcy
      · have hevn : Even (L.length - 1) := by rw [← ht_prev, Nat.even_add_one]; exact hevt
        simp [hevt, hevn] at hcy
        exact had hcy.symm
    · have ht_lt2 : t + 1 < L.length - 1 := by omega
      by_cases ht0 : t = 0
      · subst ht0
        have h0eq : L[0] = v₀ := by rw [← hLhead, List.head_eq_getElem]
        have hL01 := hLedges 0 (by omega)
        have hL01_col : c s(L[0], L[1]) = a := by simpa using hL01.2
        have hne_edges : s(L[L.length - 1], y) ≠ s(L[0], L[1]) := by
          intro h
          have h1 : L[1] ∈ s(L[L.length - 1], y) := by rw [h]; exact Sym2.mem_mk_right _ _
          rw [Sym2.mem_iff] at h1
          rcases h1 with h1 | h1
          · have := hLnodup.getElem_inj_iff.mp h1; omega
          · rw [← hyt] at h1; have := hLnodup.getElem_inj_iff.mp h1; omega
        have hy_mem : L[0] ∈ s(L[L.length - 1], y) := by rw [← hyt]; exact Sym2.mem_mk_right _ _
        by_cases hev : Even (L.length - 1)
        · simp only [hev, ↓reduceIte] at hcy
          exact hc _ hy _ hL01.1 hne_edges ⟨L[0], hy_mem, Sym2.mem_mk_left _ _⟩ (hcy.trans hL01_col.symm)
        · simp only [hev, ↓reduceIte] at hcy
          exact hmiss0 _ hy (h0eq ▸ hy_mem) hcy
      · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
        have he1 := hLedges (t - 1) (by omega)
        have he2 := hLedges t (by omega)
        have hprev_eq : t - 1 + 1 = t := Nat.sub_add_cancel htpos
        have hmem1 : L[t] ∈ s(L[t - 1], L[t - 1 + 1]) := by
          simp only [hprev_eq]; exact Sym2.mem_mk_right _ _
        have hmem2 : L[t] ∈ s(L[t], L[t + 1]) := Sym2.mem_mk_left _ _
        have hmem_y : L[t] ∈ s(L[L.length - 1], y) := by rw [← hyt]; exact Sym2.mem_mk_right _ _
        have hne1 : s(L[L.length - 1], y) ≠ s(L[t - 1], L[t - 1 + 1]) := by
          intro h
          have h1 : L[t - 1] ∈ s(L[L.length - 1], y) := by rw [h]; exact Sym2.mem_mk_left _ _
          rw [Sym2.mem_iff] at h1
          rcases h1 with h1 | h1
          · have := hLnodup.getElem_inj_iff.mp h1; omega
          · rw [← hyt] at h1; have := hLnodup.getElem_inj_iff.mp h1; omega
        have hne2 : s(L[L.length - 1], y) ≠ s(L[t], L[t + 1]) := by
          intro h
          have h1 : L[t + 1] ∈ s(L[L.length - 1], y) := by rw [h]; exact Sym2.mem_mk_right _ _
          rw [Sym2.mem_iff] at h1
          rcases h1 with h1 | h1
          · have := hLnodup.getElem_inj_iff.mp h1; omega
          · rw [← hyt] at h1; have := hLnodup.getElem_inj_iff.mp h1; omega
        by_cases hev : Even (L.length - 1) <;> by_cases hevt : Even t
        · simp only [hev, ↓reduceIte] at hcy
          simp only [hevt, ↓reduceIte] at he2
          exact hc _ hy _ he2.1 hne2 ⟨L[t], hmem_y, hmem2⟩ (hcy.trans he2.2.symm)
        · have hevt1 : Even (t - 1) := by
            rcases Nat.even_or_odd (t - 1) with h | h
            · exact h
            · exfalso; apply hevt; rw [← hprev_eq]; exact h.add_one
          simp only [hev, ↓reduceIte] at hcy
          simp only [hevt1, ↓reduceIte] at he1
          exact hc _ hy _ he1.1 hne1 ⟨L[t], hmem_y, hmem1⟩ (hcy.trans he1.2.symm)
        · have hodd1 : ¬ Even (t - 1) := by
            intro h; rw [← hprev_eq, Nat.even_add_one] at hevt; exact hevt h
          simp only [hev, ↓reduceIte] at hcy
          simp only [hodd1, ↓reduceIte] at he1
          exact hc _ hy _ he1.1 hne1 ⟨L[t], hmem_y, hmem1⟩ (hcy.trans he1.2.symm)
        · simp only [hev, ↓reduceIte] at hcy
          simp only [hevt, ↓reduceIte] at he2
          exact hc _ hy _ he2.1 hne2 ⟨L[t], hmem_y, hmem2⟩ (hcy.trans he2.2.symm)
  · -- y ∉ L: L ++ [y] is a Valid chain of length L.length + 1
    let L' := L ++ [y]
    have hL'ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil hLne _
    have hL'head : L'.head hL'ne = v₀ := by
      rw [List.head_append_left hLne, hLhead]
    have hL'nodup : L'.Nodup := List.nodup_append.mpr ⟨hLnodup, List.nodup_singleton y, by
      intro x hx1 z hz
      rcases List.mem_singleton.mp hz with rfl
      exact fun h => hyL (h ▸ hx1)⟩
    have hL'edges : ∀ t : ℕ, (ht : t + 1 < L'.length) →
        s(L'[t], L'[t + 1]) ∈ s ∧ c s(L'[t], L'[t + 1]) = (if Even t then a else d) := by
      intro t ht
      rw [List.length_append, List.length_singleton] at ht
      by_cases htL : t + 1 < L.length
      · have h1 : L'[t] = L[t] := List.getElem_append_left (by omega)
        have h2 : L'[t + 1] = L[t + 1] := List.getElem_append_left htL
        rw [h1, h2]
        exact hLedges t htL
      · have hteq : t = L.length - 1 := by omega
        subst hteq
        have h1 : L'[L.length - 1] = L.getLast hLne := by
          rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hLne) Nat.zero_lt_one),
            List.getLast_eq_getElem]
        have h2 : L'[L.length - 1 + 1] = y := by
          have : L.length - 1 + 1 = L.length := Nat.sub_add_cancel (List.length_pos_of_ne_nil hLne)
          simp only [L', this, List.getElem_append_right (le_refl L.length), Nat.sub_self, List.getElem_singleton]
        rw [h1, h2]
        exact ⟨hy, hcy⟩
    have hlen_le : L'.length ≤ m := by
      apply Finset.le_max'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, L', ⟨hL'ne, hL'head, hL'nodup, hL'edges⟩, rfl⟩
      have := hL'nodup.length_le_card
      omega
    rw [List.length_append, List.length_singleton, hLlen] at hlen_le
    omega

private lemma kempe_swap {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : Finset (Sym2 V)) (hloop : ∀ e ∈ s, ¬ e.IsDiag)
    (c : Sym2 V → Fin k) (hc : ProperCol s c) (a d : Fin k) (had : a ≠ d)
    (v₀ : V) (hmiss0 : MissingCol s c v₀ d) :
    ∃ L : List V, ∃ hLne : L ≠ [], L.head hLne = v₀ ∧ L.Nodup ∧
      (∀ t : ℕ, (ht : t + 1 < L.length) →
        s(L[t], L[t + 1]) ∈ s ∧ c s(L[t], L[t + 1]) = (if Even t then a else d)) ∧
      let c₁ : Sym2 V → Fin k := fun e =>
        if e ∈ chainEdges L then (if c e = a then d else a) else c e
      ProperCol s c₁ ∧
      MissingCol s c₁ v₀ a ∧
      (∀ v : V, v ≠ v₀ → v ≠ L.getLast hLne → ∀ col : Fin k, MissingCol s c v col → MissingCol s c₁ v col) ∧
      (∀ v : V, v ∉ L → ∀ e : Sym2 V, v ∈ e → c₁ e = c e) ∧
      (∀ u : V, u = L.getLast hLne → u ≠ v₀ → MissingCol s c u a → MissingCol s c₁ u d) ∧
      (∀ u : V, u = L.getLast hLne → u ≠ v₀ → MissingCol s c u d → MissingCol s c₁ u a) := by
  classical
  obtain ⟨L, hLne, hLhead, hLnodup, hLedges, hLmax⟩ :=
    exists_max_kempe s hloop c hc a d had v₀ hmiss0
  let c₁ : Sym2 V → Fin k := fun e =>
    if e ∈ chainEdges L then (if c e = a then d else a) else c e
  have hchain_col : ∀ e ∈ chainEdges L, c e = a ∨ c e = d := by
    intro e he
    rw [mem_chainEdges_iff] at he
    obtain ⟨t, ht, rfl⟩ := he
    rw [(hLedges t ht).2]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hconflict : ∀ (e₁ e₂ : Sym2 V) (w : V), e₁ ∈ s → e₂ ∈ s → e₁ ≠ e₂ →
      w ∈ e₁ → w ∈ e₂ → e₁ ∈ chainEdges L → e₂ ∉ chainEdges L →
      (c e₂ = a ∨ c e₂ = d) → False := by
    intro e₁ e₂ w he₁ he₂ hne hw₁ hw₂ h1 h2 hc2_ad
    rw [mem_chainEdges_iff] at h1
    obtain ⟨t, ht, rfl⟩ := h1
    have hwL : w = L[t] ∨ w = L[t + 1] := by
      rw [Sym2.mem_iff] at hw₁; exact hw₁
    have hidx : ∃ i : ℕ, ∃ hi : i < L.length, w = L[i] := by
      rcases hwL with rfl | rfl
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨t + 1, ht, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hidx
    by_cases hi0 : i = 0
    · subst hi0
      have hi1 : 1 < L.length := by omega
      have he01 := hLedges 0 hi1
      have hcol01 : c s(L[0], L[1]) = a := by simpa using he01.2
      have hv0 : L[0] = v₀ := by rw [← hLhead, List.head_eq_getElem]
      rcases hc2_ad with hc2 | hc2
      · have hne01 : s(L[0], L[1]) ≠ e₂ := by
          intro h; rw [← h] at h2; apply h2
          rw [mem_chainEdges_iff]; exact ⟨0, hi1, rfl⟩
        exact hc _ he01.1 _ he₂ hne01 ⟨L[0], Sym2.mem_mk_left _ _, hw₂⟩ (hcol01.trans hc2.symm)
      · exact hmiss0 _ he₂ (hv0 ▸ hw₂) hc2
    · by_cases hilast : i = L.length - 1
      · have hlen2 : 2 ≤ L.length := by omega
        have he_last := hLedges (L.length - 2) (by omega)
        have hlast_eq : L.getLast hLne = L[i] := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hne_last : s(L[L.length - 2], L[L.length - 2 + 1]) ≠ e₂ := by
          intro h; rw [← h] at h2; apply h2
          rw [mem_chainEdges_iff]; exact ⟨L.length - 2, by omega, rfl⟩
        have hmem_last : L[i] ∈ s(L[L.length - 2], L[L.length - 2 + 1]) := by
          simp only [show L.length - 2 + 1 = i by omega]; exact Sym2.mem_mk_right _ _
        have he2_other : ∃ z, e₂ = s(L.getLast hLne, z) := by
          obtain ⟨x, y⟩ := e₂
          rw [Sym2.mem_iff] at hw₂
          rcases hw₂ with rfl | rfl
          · exact ⟨y, by rw [hlast_eq]⟩
          · exact ⟨x, by rw [hlast_eq, Sym2.eq_swap]⟩
        obtain ⟨z, rfl⟩ := he2_other
        rcases hc2_ad with hc2 | hc2
        · by_cases hev : Even (L.length - 1)
          · have hmax_i := hLmax z he₂
            simp only [hev, ↓reduceIte] at hmax_i
            exact hmax_i hc2
          · have hev2 : Even (L.length - 2) := by
              rcases Nat.even_or_odd (L.length - 2) with h | h
              · exact h
              · exfalso; apply hev; rw [show L.length - 1 = L.length - 2 + 1 by omega]; exact h.add_one
            have hcol_last : c s(L[L.length - 2], L[L.length - 2 + 1]) = a := by
              simpa [hev2] using he_last.2
            exact hc _ he_last.1 _ he₂ hne_last ⟨L[i], hmem_last, hw₂⟩ (hcol_last.trans hc2.symm)
        · by_cases hev : Even (L.length - 1)
          · have hodd2 : ¬ Even (L.length - 2) := by
              intro h
              rw [show L.length - 1 = L.length - 2 + 1 by omega, Nat.even_add_one] at hev
              exact hev h
            have hcol_last : c s(L[L.length - 2], L[L.length - 2 + 1]) = d := by
              simpa [hodd2] using he_last.2
            exact hc _ he_last.1 _ he₂ hne_last ⟨L[i], hmem_last, hw₂⟩ (hcol_last.trans hc2.symm)
          · have hmax_i := hLmax z he₂
            simp only [hev, ↓reduceIte] at hmax_i
            exact hmax_i hc2
      · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
        have hi1 : i + 1 < L.length := by omega
        have he_prev := hLedges (i - 1) (by omega)
        have he_next := hLedges i hi1
        have hprev_eq : i - 1 + 1 = i := Nat.sub_add_cancel hipos
        have hmem_prev : L[i] ∈ s(L[i - 1], L[i - 1 + 1]) := by
          simp only [hprev_eq]; exact Sym2.mem_mk_right _ _
        have hmem_next : L[i] ∈ s(L[i], L[i + 1]) := Sym2.mem_mk_left _ _
        have hne_prev : s(L[i - 1], L[i - 1 + 1]) ≠ e₂ := by
          intro h; rw [← h] at h2; apply h2
          rw [mem_chainEdges_iff]; exact ⟨i - 1, by omega, rfl⟩
        have hne_next : s(L[i], L[i + 1]) ≠ e₂ := by
          intro h; rw [← h] at h2; apply h2
          rw [mem_chainEdges_iff]; exact ⟨i, hi1, rfl⟩
        rcases hc2_ad with hc2 | hc2 <;> by_cases hevi : Even i
        · have hcol : c s(L[i], L[i + 1]) = a := by simpa [hevi] using he_next.2
          exact hc _ he_next.1 _ he₂ hne_next ⟨L[i], hmem_next, hw₂⟩ (hcol.trans hc2.symm)
        · have hev1 : Even (i - 1) := by
            rcases Nat.even_or_odd (i - 1) with h | h
            · exact h
            · exfalso; apply hevi; rw [← hprev_eq]; exact h.add_one
          have hcol : c s(L[i - 1], L[i - 1 + 1]) = a := by simpa [hev1] using he_prev.2
          exact hc _ he_prev.1 _ he₂ hne_prev ⟨L[i], hmem_prev, hw₂⟩ (hcol.trans hc2.symm)
        · have hodd1 : ¬ Even (i - 1) := by
            intro h; rw [← hprev_eq, Nat.even_add_one] at hevi; exact hevi h
          have hcol : c s(L[i - 1], L[i - 1 + 1]) = d := by simpa [hodd1] using he_prev.2
          exact hc _ he_prev.1 _ he₂ hne_prev ⟨L[i], hmem_prev, hw₂⟩ (hcol.trans hc2.symm)
        · have hcol : c s(L[i], L[i + 1]) = d := by simpa [hevi] using he_next.2
          exact hc _ he_next.1 _ he₂ hne_next ⟨L[i], hmem_next, hw₂⟩ (hcol.trans hc2.symm)
  have hproper : ProperCol s c₁ := by
    intro e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩
    dsimp [c₁]
    by_cases h1 : e₁ ∈ chainEdges L <;> by_cases h2 : e₂ ∈ chainEdges L
    · rw [if_pos h1, if_pos h2]
      rcases hchain_col e₁ h1 with hc1 | hc1 <;> rcases hchain_col e₂ h2 with hc2 | hc2
      · exfalso; exact hc _ he₁ _ he₂ hne ⟨w, hw₁, hw₂⟩ (hc1.trans hc2.symm)
      · rw [hc1, hc2, if_pos rfl, if_neg had.symm]; exact had.symm
      · rw [hc1, hc2, if_neg had.symm, if_pos rfl]; exact had
      · exfalso; exact hc _ he₁ _ he₂ hne ⟨w, hw₁, hw₂⟩ (hc1.trans hc2.symm)
    · rw [if_pos h1, if_neg h2]
      intro heq
      have hc2_ad : c e₂ = a ∨ c e₂ = d := by
        rw [← heq]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      exact hconflict e₁ e₂ w he₁ he₂ hne hw₁ hw₂ h1 h2 hc2_ad
    · rw [if_neg h1, if_pos h2]
      intro heq
      have hc1_ad : c e₁ = a ∨ c e₁ = d := by
        rw [heq]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      exact hconflict e₂ e₁ w he₂ he₁ hne.symm hw₂ hw₁ h2 h1 hc1_ad
    · rw [if_neg h1, if_neg h2]
      exact hc _ he₁ _ he₂ hne ⟨w, hw₁, hw₂⟩
  refine ⟨L, hLne, hLhead, hLnodup, hLedges, hproper, ?_, ?_, ?_, ?_, ?_⟩
  · -- MissingCol s c₁ v₀ a
    intro e he hv
    dsimp [c₁]
    split_ifs with hchain hc_a
    · exact had.symm
    · exfalso
      rcases hchain_col e hchain with hca | hcd
      · exact hc_a hca
      · exact hmiss0 e he hv hcd
    · intro hca
      rw [mem_chainEdges_iff] at hchain
      by_cases hlen : 1 < L.length
      · have he01 := hLedges 0 hlen
        have hcol01 : c s(L[0], L[1]) = a := by simpa using he01.2
        have hne01 : s(L[0], L[1]) ≠ e := by
          intro h; apply hchain; rw [← h]; exact ⟨0, hlen, rfl⟩
        have hv0 : L[0] = v₀ := by rw [← hLhead, List.head_eq_getElem]
        exact hc _ he01.1 _ he hne01 ⟨v₀, hv0 ▸ Sym2.mem_mk_left _ _, hv⟩ (hcol01.trans hca.symm)
      · obtain ⟨x, y⟩ := e
        rw [Sym2.mem_iff] at hv
        have hlen1 : L.length = 1 := Nat.le_antisymm (Nat.not_lt.mp hlen) (List.length_pos_of_ne_nil hLne)
        have hlast_eq : L.getLast hLne = v₀ := by
          rw [List.getLast_eq_getElem, ← hLhead, List.head_eq_getElem]
          congr 1; omega
        have hev0 : Even (L.length - 1) := by rw [hlen1]; simp
        rcases hv with rfl | rfl
        · exact hLmax y (by rw [hlast_eq]; exact he) (by rw [hlast_eq]; simpa [hev0] using hca)
        · exact hLmax x (by rw [hlast_eq, Sym2.eq_swap]; exact he) (by rw [hlast_eq, Sym2.eq_swap]; simpa [hev0] using hca)
  · -- intermediate / non-endpoint vertices preserve MissingCol
    intro v hv0 hvlast col hmiss e he hv
    dsimp [c₁]
    split_ifs with hchain hc_a
    · intro hcol
      have hcol_ad : col = a ∨ col = d := by
        rw [← hcol]; exact Or.inr rfl
      rw [mem_chainEdges_iff] at hchain
      obtain ⟨t, ht, rfl⟩ := hchain
      have hwL : v = L[t] ∨ v = L[t + 1] := by rw [Sym2.mem_iff] at hv; exact hv
      have hidx : ∃ i : ℕ, ∃ hi : i < L.length, v = L[i] := by
        rcases hwL with rfl | rfl
        · exact ⟨t, by omega, rfl⟩
        · exact ⟨t + 1, ht, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hidx
      have hipos : 0 < i := by
        by_contra hle
        apply hv0
        rw [← hLhead, List.head_eq_getElem]
        congr 1; omega
      have hi1 : i + 1 < L.length := by
        by_contra hge
        apply hvlast
        rw [List.getLast_eq_getElem]
        congr 1; omega
      have he_prev := hLedges (i - 1) (by omega)
      have he_next := hLedges i hi1
      have hprev_eq : i - 1 + 1 = i := Nat.sub_add_cancel hipos
      have hmem_prev : L[i] ∈ s(L[i - 1], L[i - 1 + 1]) := by simp only [hprev_eq]; exact Sym2.mem_mk_right _ _
      have hmem_next : L[i] ∈ s(L[i], L[i + 1]) := Sym2.mem_mk_left _ _
      rcases hcol_ad with rfl | rfl
      · by_cases hevi : Even i
        · exact hmiss _ he_next.1 hmem_next (by simpa [hevi] using he_next.2)
        · have hev1 : Even (i - 1) := by
            rcases Nat.even_or_odd (i - 1) with h | h
            · exact h
            · exfalso; apply hevi; rw [← hprev_eq]; exact h.add_one
          exact hmiss _ he_prev.1 hmem_prev (by simpa [hev1] using he_prev.2)
      · by_cases hevi : Even i
        · have hodd1 : ¬ Even (i - 1) := by
            intro h; rw [← hprev_eq, Nat.even_add_one] at hevi; exact hevi h
          exact hmiss _ he_prev.1 hmem_prev (by simpa [hodd1] using he_prev.2)
        · exact hmiss _ he_next.1 hmem_next (by simpa [hevi] using he_next.2)
    · intro hcol
      have hcol_ad : col = a ∨ col = d := by rw [← hcol]; exact Or.inl rfl
      rw [mem_chainEdges_iff] at hchain
      obtain ⟨t, ht, rfl⟩ := hchain
      have hwL : v = L[t] ∨ v = L[t + 1] := by rw [Sym2.mem_iff] at hv; exact hv
      have hidx : ∃ i : ℕ, ∃ hi : i < L.length, v = L[i] := by
        rcases hwL with rfl | rfl
        · exact ⟨t, by omega, rfl⟩
        · exact ⟨t + 1, ht, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hidx
      have hipos : 0 < i := by
        by_contra hle; apply hv0; rw [← hLhead, List.head_eq_getElem]; congr 1; omega
      have hi1 : i + 1 < L.length := by
        by_contra hge; apply hvlast; rw [List.getLast_eq_getElem]; congr 1; omega
      have he_prev := hLedges (i - 1) (by omega)
      have he_next := hLedges i hi1
      have hprev_eq : i - 1 + 1 = i := Nat.sub_add_cancel hipos
      have hmem_prev : L[i] ∈ s(L[i - 1], L[i - 1 + 1]) := by simp only [hprev_eq]; exact Sym2.mem_mk_right _ _
      have hmem_next : L[i] ∈ s(L[i], L[i + 1]) := Sym2.mem_mk_left _ _
      rcases hcol_ad with rfl | rfl
      · by_cases hevi : Even i
        · exact hmiss _ he_next.1 hmem_next (by simpa [hevi] using he_next.2)
        · have hev1 : Even (i - 1) := by
            rcases Nat.even_or_odd (i - 1) with h | h
            · exact h
            · exfalso; apply hevi; rw [← hprev_eq]; exact h.add_one
          exact hmiss _ he_prev.1 hmem_prev (by simpa [hev1] using he_prev.2)
      · by_cases hevi : Even i
        · have hodd1 : ¬ Even (i - 1) := by
            intro h; rw [← hprev_eq, Nat.even_add_one] at hevi; exact hevi h
          exact hmiss _ he_prev.1 hmem_prev (by simpa [hodd1] using he_prev.2)
        · exact hmiss _ he_next.1 hmem_next (by simpa [hevi] using he_next.2)
    · exact hmiss _ he hv
  · -- v ∉ L implies c₁ e = c e for v ∈ e
    intro v hvL e hv
    dsimp [c₁]
    rw [if_neg (fun h => hvL (mem_of_mem_chainEdges h hv))]
  · -- u = L.getLast, u ≠ v₀, MissingCol s c u a -> MissingCol s c₁ u d
    intro u hu_last hu_ne hmiss_u e he hu
    dsimp [c₁]
    split_ifs with hchain hc_a
    · exact absurd hc_a (hmiss_u e he hu)
    · exact had
    · intro hcd
      subst hu_last
      have hlen2 : 2 ≤ L.length := by
        by_contra hlt
        have hlen1 : L.length = 1 := Nat.le_antisymm (by omega) (List.length_pos_of_ne_nil hLne)
        apply hu_ne
        rw [List.getLast_eq_getElem, ← hLhead, List.head_eq_getElem]; congr 1; omega
      have he_last := hLedges (L.length - 2) (by omega)
      have hlast_eq : L.length - 2 + 1 = L.length - 1 := by omega
      have hmem_last : L.getLast hLne ∈ s(L[L.length - 2], L[L.length - 1]) := by
        rw [List.getLast_eq_getElem]; exact Sym2.mem_mk_right _ _
      have hcol_d : c s(L[L.length - 2], L[L.length - 1]) = d := by
        have := he_last.2; simp only [hlast_eq] at this
        split_ifs at this
        · exfalso; exact hmiss_u _ (by simp only [← hlast_eq]; exact he_last.1) hmem_last this
        · exact this
      have hne_last : s(L[L.length - 2], L[L.length - 1]) ≠ e := by
        intro h; apply hchain; rw [← h, mem_chainEdges_iff]
        exact ⟨L.length - 2, by omega, by simp only [hlast_eq]⟩
      exact hc _ (by simp only [← hlast_eq]; exact he_last.1) _ he hne_last ⟨L.getLast hLne, hmem_last, hu⟩ (hcol_d.trans hcd.symm)
  · -- u = L.getLast, u ≠ v₀, MissingCol s c u d -> MissingCol s c₁ u a
    intro u hu_last hu_ne hmiss_u e he hu
    dsimp [c₁]
    split_ifs with hchain hc_a
    · exact had.symm
    · exfalso
      rcases hchain_col e hchain with hca | hcd
      · exact hc_a hca
      · exact hmiss_u e he hu hcd
    · intro hca
      subst hu_last
      have hlen2 : 2 ≤ L.length := by
        by_contra hlt
        have hlen1 : L.length = 1 := Nat.le_antisymm (by omega) (List.length_pos_of_ne_nil hLne)
        apply hu_ne
        rw [List.getLast_eq_getElem, ← hLhead, List.head_eq_getElem]; congr 1; omega
      have he_last := hLedges (L.length - 2) (by omega)
      have hlast_eq : L.length - 2 + 1 = L.length - 1 := by omega
      have hmem_last : L.getLast hLne ∈ s(L[L.length - 2], L[L.length - 1]) := by
        rw [List.getLast_eq_getElem]; exact Sym2.mem_mk_right _ _
      have hcol_a : c s(L[L.length - 2], L[L.length - 1]) = a := by
        have := he_last.2; simp only [hlast_eq] at this
        split_ifs at this
        · exact this
        · exfalso; exact hmiss_u _ (by simp only [← hlast_eq]; exact he_last.1) hmem_last this
      have hne_last : s(L[L.length - 2], L[L.length - 1]) ≠ e := by
        intro h; apply hchain; rw [← h, mem_chainEdges_iff]
        exact ⟨L.length - 2, by omega, by simp only [hlast_eq]⟩
      exact hc _ (by simp only [← hlast_eq]; exact he_last.1) _ he hne_last ⟨L.getLast hLne, hmem_last, hu⟩ (hcol_a.trans hca.symm)

private lemma extend_coloring {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (s : Finset (Sym2 V)) (hloop : ∀ e ∈ s, ¬ e.IsDiag)
    (u v₀ : V) (huv : u ≠ v₀) (he0 : s(u, v₀) ∉ s)
    (hdeg : ∀ v : V, ((insert s(u, v₀) s).filter (fun e => v ∈ e)).card + 1 ≤ k)
    (c : Sym2 V → Fin k) (hc : ProperCol s c) :
    ∃ c' : Sym2 V → Fin k, ProperCol (insert s(u, v₀) s) c' := by
  classical
  let ValidFan (F : List V) : Prop :=
    ∃ hFne : F ≠ [], F.head hFne = v₀ ∧ F.Nodup ∧ (∀ v ∈ F, v ≠ u) ∧
      ∀ i : ℕ, (hi : 0 < i) → (hi2 : i < F.length) →
        s(u, F[i]) ∈ s ∧ MissingCol s c F[i - 1] (c s(u, F[i]))
  let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun m => ∃ F : List V, ValidFan F ∧ F.length = m)
  have h1mem : 1 ∈ lens := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, [v₀], ⟨List.cons_ne_nil _ _, rfl, List.nodup_singleton _, fun v hv => ?_,
      fun i hi hi2 => by simp only [List.length_singleton] at hi2; omega⟩, rfl⟩
    · have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    · rw [List.mem_singleton] at hv; exact hv ▸ huv.symm
  let m := lens.max' ⟨1, h1mem⟩
  have hm_mem : m ∈ lens := Finset.max'_mem lens ⟨1, h1mem⟩
  rw [Finset.mem_filter, Finset.mem_range] at hm_mem
  obtain ⟨_, F, ⟨hFne, hFhead, hFnodup, hFne_u, hFedges⟩, hFlen⟩ := hm_mem
  have hdeg_s : ∀ v : V, (s.filter (fun e => v ∈ e)).card < k := by
    intro v
    have hsub : s.filter (fun e => v ∈ e) ⊆ (insert s(u, v₀) s).filter (fun e => v ∈ e) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_insert_of_mem he.1, he.2⟩
    have := Finset.card_le_card hsub
    have := hdeg v
    omega
  let vm := F.getLast hFne
  obtain ⟨d, hmiss_d⟩ := exists_missing s c hc vm (hdeg_s vm)
  by_cases hud : MissingCol s c u d
  · have hres := rotate_fan s u F d c hc hFne hFnodup hFne_u hFedges hmiss_d hud (by rwa [hFhead])
    rwa [hFhead] at hres
  · simp only [MissingCol, not_forall, not_ne_iff] at hud
    obtain ⟨ew, hew_s, huw, hcew⟩ := hud
    have hew_nd : ¬ ew.IsDiag := hloop ew hew_s
    obtain ⟨w, hew_eq, hwu⟩ : ∃ w, ew = s(u, w) ∧ w ≠ u := by
      obtain ⟨x, y⟩ := ew
      rw [Sym2.mem_iff] at huw
      rcases huw with rfl | rfl
      · exact ⟨y, rfl, fun h => hew_nd (Sym2.mk_isDiag_iff.mpr h.symm)⟩
      · exact ⟨x, Sym2.eq_swap, fun h => hew_nd (Sym2.mk_isDiag_iff.mpr h)⟩
    subst hew_eq
    have hwF : w ∈ F := by
      by_contra hw_notin
      let F' := F ++ [w]
      have hF'ne : F' ≠ [] := List.append_ne_nil_of_left_ne_nil hFne _
      have hF'head : F'.head hF'ne = v₀ := by rw [List.head_append_left hFne, hFhead]
      have hF'nodup : F'.Nodup := List.nodup_append.mpr ⟨hFnodup, List.nodup_singleton w, by
        intro x hx1 z hz
        rcases List.mem_singleton.mp hz with rfl
        exact fun h => hw_notin (h ▸ hx1)⟩
      have hF'ne_u : ∀ v ∈ F', v ≠ u := by
        intro v hv
        rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hFne_u v hv
        · exact hwu
      have hF'edges : ∀ i : ℕ, (hi : 0 < i) → (hi2 : i < F'.length) →
          s(u, F'[i]) ∈ s ∧ MissingCol s c F'[i - 1] (c s(u, F'[i])) := by
        intro i hi hi2
        rw [List.length_append, List.length_singleton] at hi2
        by_cases hiF : i < F.length
        · have h1 : F'[i] = F[i] := List.getElem_append_left hiF
          have h2 : F'[i - 1] = F[i - 1] := List.getElem_append_left (by omega)
          rw [h1, h2]
          exact hFedges i hi hiF
        · have hieq : i = F.length := by omega
          subst hieq
          have h1 : F'[F.length] = w := by
            simp [F']
          have h2 : F'[F.length - 1] = vm := by
            dsimp [vm]
            rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hFne) Nat.zero_lt_one),
              List.getLast_eq_getElem]
          rw [h1, h2, hcew]
          exact ⟨hew_s, hmiss_d⟩
      have hlen_le : F'.length ≤ m := by
        apply Finset.le_max'
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, F', ⟨hF'ne, hF'head, hF'nodup, hF'ne_u, hF'edges⟩, rfl⟩
        have := hF'nodup.length_le_card
        omega
      rw [List.length_append, List.length_singleton, hFlen] at hlen_le
      omega
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hwF
    have hj_pos : 0 < j := by
      by_contra hle
      have hjz : j = 0 := Nat.eq_zero_of_not_pos hle
      have hwv0 : w = v₀ := by rw [← hj_eq, ← hFhead, List.head_eq_getElem]; congr 1
      exact he0 (hwv0 ▸ hew_s)
    have hj_lt_last : j < F.length - 1 := by
      rcases lt_trichotomy j (F.length - 1) with h | h | h
      · exact h
      · exfalso
        have hwvm : w = vm := by
          dsimp [vm]
          rw [← hj_eq, List.getLast_eq_getElem]
          simp only [h]
        exact hmiss_d s(u, w) hew_s (hwvm ▸ Sym2.mem_mk_right u w) hcew
      · omega
    obtain ⟨a, hmiss_a⟩ := exists_missing s c hc u (hdeg_s u)
    have had : a ≠ d := by
      intro heq
      rw [heq] at hmiss_a
      exact hmiss_a s(u, w) hew_s (Sym2.mem_mk_left u w) hcew
    obtain ⟨L, hLne, hLhead, hLnodup, hLedges, hc1_proper, hmiss1_vm, hmiss1_other, hc1_notin,
      hmiss1_last_u_d, hmiss1_last_last_a⟩ := kempe_swap s hloop c hc a d had vm hmiss_d
    let c₁ : Sym2 V → Fin k := fun e =>
      if e ∈ chainEdges L then (if c e = a then d else a) else c e
    change ProperCol s c₁ at hc1_proper
    change MissingCol s c₁ vm a at hmiss1_vm
    change ∀ v : V, v ≠ vm → v ≠ L.getLast hLne → ∀ col : Fin k, MissingCol s c v col → MissingCol s c₁ v col at hmiss1_other
    change ∀ v : V, v ∉ L → ∀ e : Sym2 V, v ∈ e → c₁ e = c e at hc1_notin
    change ∀ u' : V, u' = L.getLast hLne → u' ≠ vm → MissingCol s c u' a → MissingCol s c₁ u' d at hmiss1_last_u_d
    change ∀ u' : V, u' = L.getLast hLne → u' ≠ vm → MissingCol s c u' d → MissingCol s c₁ u' a at hmiss1_last_last_a
    have hmiss1_non_ad : ∀ v : V, ∀ col : Fin k, col ≠ a → col ≠ d →
        MissingCol s c v col → MissingCol s c₁ v col := by
      intro v col hca hcd hmiss e he hv
      dsimp [c₁]
      split_ifs with hchain hc_a
      · exact hcd.symm
      · exact hca.symm
      · exact hmiss e he hv
    have hc1_non_ad : ∀ e : Sym2 V, c e ≠ a → c e ≠ d → c₁ e = c e := by
      intro e hca hcd
      dsimp [c₁]
      rw [if_neg]
      intro hchain
      rw [mem_chainEdges_iff] at hchain
      obtain ⟨t, ht, rfl⟩ := hchain
      have hed := (hLedges t ht).2
      split_ifs at hed
      · exact hca hed
      · exact hcd hed
    have hvm_ne_u : u ≠ vm := (hFne_u vm (List.getLast_mem hFne)).symm
    by_cases hu_last : u = L.getLast hLne
    · have hmiss1_u_d : MissingCol s c₁ u d := hmiss1_last_u_d u hu_last hvm_ne_u hmiss_a
      let F' := F.take j
      have hF'len : F'.length = j := List.length_take_of_le (le_of_lt hj_lt)
      have hF'ne : F' ≠ [] := by rw [← List.length_pos_iff_ne_nil, hF'len]; exact hj_pos
      have hF'head : F'.head hF'ne = v₀ := by
        rw [List.head_eq_getElem, List.getElem_take, ← List.head_eq_getElem hFne, hFhead]
      have hF'nodup : F'.Nodup := hFnodup.take
      have hF'ne_u : ∀ v ∈ F', v ≠ u := fun v hv => hFne_u v (List.mem_of_mem_take hv)
      have hF'edges : ∀ i : ℕ, (hi : 0 < i) → (hi2 : i < F'.length) →
          s(u, F'[i]) ∈ s ∧ MissingCol s c₁ F'[i - 1] (c₁ s(u, F'[i])) := by
        intro i hi hi2
        rw [hF'len] at hi2
        have h1 : F'[i] = F[i] := List.getElem_take
        have h2 : F'[i - 1] = F[i - 1] := List.getElem_take
        rw [h1, h2]
        have hFi := hFedges i hi (lt_trans hi2 hj_lt)
        have hne_a : c s(u, F[i]) ≠ a := hmiss_a _ hFi.1 (Sym2.mem_mk_left _ _)
        have hne_d : c s(u, F[i]) ≠ d := by
          have hne_ij : s(u, F[i]) ≠ s(u, F[j]) := by
            intro h
            have h1' : F[i] ≠ u := hFne_u _ (List.getElem_mem _)
            have h2' : F[j] ≠ u := hFne_u _ (List.getElem_mem _)
            have := hFnodup.getElem_inj_iff.mp ((sym2_pair_eq_iff h1' h2').mp h)
            omega
          rw [← hcew, ← hj_eq]
          exact hc _ hFi.1 _ (hj_eq ▸ hew_s) hne_ij ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        rw [hc1_non_ad _ hne_a hne_d]
        exact ⟨hFi.1, hmiss1_non_ad _ _ hne_a hne_d hFi.2⟩
      have hlast_eq : F'.getLast hF'ne = F[j - 1] := by
        rw [List.getLast_eq_getElem, List.getElem_take]
        simp only [hF'len]
      have hmiss_last_d : MissingCol s c₁ (F'.getLast hF'ne) d := by
        rw [hlast_eq]
        have hne_vm : F[j - 1] ≠ vm := by
          dsimp [vm]
          rw [List.getLast_eq_getElem]
          intro h
          have := hFnodup.getElem_inj_iff.mp h
          omega
        have hne_last : F[j - 1] ≠ L.getLast hLne := by
          rw [← hu_last]
          exact hFne_u _ (List.getElem_mem _)
        apply hmiss1_other _ hne_vm hne_last d
        have hFj := hFedges j hj_pos hj_lt
        rw [hj_eq, hcew] at hFj
        exact hFj.2
      have hres := rotate_fan s u F' d c₁ hc1_proper hF'ne hF'nodup hF'ne_u hF'edges hmiss_last_d hmiss1_u_d
        (by rwa [hF'head])
      rwa [hF'head] at hres
    · have hu_notin_L : u ∉ L := by
        intro huL
        obtain ⟨t, ht, hut⟩ := List.mem_iff_getElem.mp huL
        by_cases ht0 : t = 0
        · subst ht0
          apply hvm_ne_u
          rw [← hut, ← hLhead, List.head_eq_getElem]
        · by_cases htlast : t = L.length - 1
          · apply hu_last
            rw [← hut, List.getLast_eq_getElem]
            simp only [htlast]
          · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
            have ht1 : t + 1 < L.length := by omega
            by_cases hevt : Even t
            · have he_next := hLedges t ht1
              have hcol : c s(L[t], L[t + 1]) = a := by simpa [hevt] using he_next.2
              exact hmiss_a _ he_next.1 (hut ▸ Sym2.mem_mk_left _ _) hcol
            · have hev1 : Even (t - 1) := by
                rcases Nat.even_or_odd (t - 1) with h | h
                · exact h
                · exfalso; apply hevt
                  rw [show t = t - 1 + 1 by omega]; exact h.add_one
              have he_prev := hLedges (t - 1) (by omega)
              have hcol : c s(L[t - 1], L[t - 1 + 1]) = a := by simpa [hev1] using he_prev.2
              have hmem : L[t] ∈ s(L[t - 1], L[t - 1 + 1]) := by
                simp only [show t - 1 + 1 = t by omega]; exact Sym2.mem_mk_right _ _
              exact hmiss_a _ he_prev.1 (hut ▸ hmem) hcol
      have hmiss1_u_a : MissingCol s c₁ u a := by
        intro e he hu
        rw [hc1_notin u hu_notin_L e hu]
        exact hmiss_a e he hu
      by_cases hj_last : F[j - 1] = L.getLast hLne
      · have hFj1_ne_vm : F[j - 1] ≠ vm := by
          dsimp [vm]
          rw [List.getLast_eq_getElem]
          intro h; have := hFnodup.getElem_inj_iff.mp h; omega
        have hFj1_miss_d : MissingCol s c F[j - 1] d := by
          have hFj := hFedges j hj_pos hj_lt
          rw [hj_eq, hcew] at hFj
          exact hFj.2
        have hmiss1_Fj1_a : MissingCol s c₁ F[j - 1] a :=
          hmiss1_last_last_a F[j - 1] hj_last hFj1_ne_vm hFj1_miss_d
        let F' := F.take j
        have hF'len : F'.length = j := List.length_take_of_le (le_of_lt hj_lt)
        have hF'ne : F' ≠ [] := by rw [← List.length_pos_iff_ne_nil, hF'len]; exact hj_pos
        have hF'head : F'.head hF'ne = v₀ := by
          rw [List.head_eq_getElem, List.getElem_take, ← List.head_eq_getElem hFne, hFhead]
        have hF'nodup : F'.Nodup := hFnodup.take
        have hF'ne_u : ∀ v ∈ F', v ≠ u := fun v hv => hFne_u v (List.mem_of_mem_take hv)
        have hF'edges : ∀ i : ℕ, (hi : 0 < i) → (hi2 : i < F'.length) →
            s(u, F'[i]) ∈ s ∧ MissingCol s c₁ F'[i - 1] (c₁ s(u, F'[i])) := by
          intro i hi hi2
          rw [hF'len] at hi2
          have h1 : F'[i] = F[i] := List.getElem_take
          have h2 : F'[i - 1] = F[i - 1] := List.getElem_take
          rw [h1, h2]
          have hFi := hFedges i hi (lt_trans hi2 hj_lt)
          rw [hc1_notin u hu_notin_L _ (Sym2.mem_mk_left _ _)]
          have hne_vm : F[i - 1] ≠ vm := by
            dsimp [vm]
            rw [List.getLast_eq_getElem]
            intro h; have := hFnodup.getElem_inj_iff.mp h; omega
          have hne_last : F[i - 1] ≠ L.getLast hLne := by
            rw [← hj_last]
            intro h; have := hFnodup.getElem_inj_iff.mp h; omega
          exact ⟨hFi.1, hmiss1_other _ hne_vm hne_last _ hFi.2⟩
        have hlast_eq : F'.getLast hF'ne = F[j - 1] := by
          rw [List.getLast_eq_getElem, List.getElem_take]
          simp only [hF'len]
        have hres := rotate_fan s u F' a c₁ hc1_proper hF'ne hF'nodup hF'ne_u hF'edges
          (hlast_eq ▸ hmiss1_Fj1_a) hmiss1_u_a (by rwa [hF'head])
        rwa [hF'head] at hres
      · have hFedges1 : ∀ i : ℕ, (hi : 0 < i) → (hi2 : i < F.length) →
            s(u, F[i]) ∈ s ∧ MissingCol s c₁ F[i - 1] (c₁ s(u, F[i])) := by
          intro i hi hi2
          have hFi := hFedges i hi hi2
          rw [hc1_notin u hu_notin_L _ (Sym2.mem_mk_left _ _)]
          refine ⟨hFi.1, ?_⟩
          by_cases hij : i = j
          · subst hij
            have hne_vm : F[i - 1] ≠ vm := by
              dsimp [vm]
              rw [List.getLast_eq_getElem]
              intro h; have := hFnodup.getElem_inj_iff.mp h; omega
            exact hmiss1_other _ hne_vm hj_last _ hFi.2
          · have hne_a : c s(u, F[i]) ≠ a := hmiss_a _ hFi.1 (Sym2.mem_mk_left _ _)
            have hne_d : c s(u, F[i]) ≠ d := by
              have hne_ij : s(u, F[i]) ≠ s(u, F[j]) := by
                intro h
                have h1' : F[i] ≠ u := hFne_u _ (List.getElem_mem _)
                have h2' : F[j] ≠ u := hFne_u _ (List.getElem_mem _)
                exact hij (hFnodup.getElem_inj_iff.mp ((sym2_pair_eq_iff h1' h2').mp h))
              rw [← hcew, ← hj_eq]
              exact hc _ hFi.1 _ (hj_eq ▸ hew_s) hne_ij ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
            exact hmiss1_non_ad _ _ hne_a hne_d hFi.2
        have hres := rotate_fan s u F a c₁ hc1_proper hFne hFnodup hFne_u hFedges1 hmiss1_vm hmiss1_u_a
          (by rwa [hFhead])
        rwa [hFhead] at hres

theorem OMA.solution : OMA.R_opg_goldbergs_conjecture_R2_H1_R1.H1 := by
  intro V _ _ s k hloop hdeg
  classical
  induction s using Finset.induction_on with
  | empty =>
    by_cases hk : 0 < k
    · exact ⟨fun _ => ⟨0, hk⟩, fun _ h => by simp at h⟩
    · by_cases hV : Nonempty V
      · obtain ⟨v⟩ := hV
        have := hdeg v
        omega
      · exact ⟨fun e => False.elim (hV ⟨e.out.1⟩), fun _ h => by simp at h⟩
  | insert e₀ s he0 ih =>
    have hloop_s : ∀ e ∈ s, ¬ e.IsDiag := fun e he => hloop e (Finset.mem_insert_of_mem he)
    have hdeg_s : ∀ v : V, (s.filter (fun e => v ∈ e)).card + 1 ≤ k := by
      intro v
      have hsub : s.filter (fun e => v ∈ e) ⊆ (insert e₀ s).filter (fun e => v ∈ e) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨Finset.mem_insert_of_mem he.1, he.2⟩
      exact le_trans (Nat.add_le_add_right (Finset.card_le_card hsub) 1) (hdeg v)
    obtain ⟨c, hc⟩ := ih hloop_s hdeg_s
    have he0_nd : ¬ e₀.IsDiag := hloop e₀ (Finset.mem_insert_self _ _)
    obtain ⟨u, v₀, rfl, huv⟩ : ∃ u v₀ : V, e₀ = s(u, v₀) ∧ u ≠ v₀ := by
      obtain ⟨x, y⟩ := e₀
      exact ⟨x, y, rfl, fun h => he0_nd (Sym2.mk_isDiag_iff.mpr h)⟩
    exact extend_coloring s hloop_s u v₀ huv he0 hdeg c hc

end VizingProof
