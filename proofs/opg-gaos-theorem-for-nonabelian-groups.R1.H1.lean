import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1
import Mathlib

-- Step opg-gaos-theorem-for-nonabelian-groups.R1.H1: hypothesis H1 of reduction opg-gaos-theorem-for-nonabelian-groups.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_opg_gaos_theorem_for_nonabelian_groups


open OMA.S_opg_gaos_theorem_for_nonabelian_groups

theorem OMA.solution : OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H1 := by
  classical
  intro G _ _
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  have hex : {m : ℕ | ∀ a : Fin m → G, HasProdOneSubseq a n}.Nonempty := by
    refine ⟨n * n + 1, ?_⟩
    intro a
    obtain ⟨g, hg⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card a (n := n)
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
    let t := Finset.univ.filter fun i => a i = g
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin n) (β := ↥t) (by rw [Fintype.card_fin, Fintype.card_coe]; exact hg.le)
    refine ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h), ?_⟩
    have he : ∀ i, a (e i).val = g := fun i => (Finset.mem_filter.mp (e i).property).2
    simp only [he, List.ofFn_const, List.prod_replicate]
    exact pow_card_eq_one
  let m := s' G
  have hm : ∀ a : Fin m → G, HasProdOneSubseq a n := Nat.sInf_mem hex
  obtain ⟨u, hu, _⟩ := hm (fun _ => 1)
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_injective u hu
  let k := m + 1 - n
  suffices s G ≤ k by
    change s G + n - 1 ≤ m
    unfold k at *
    omega
  apply Nat.sInf_le
  intro a
  let f : Fin m → Option (Fin k) := fun i => if h : i.val < k then some ⟨i.val, h⟩ else none
  let b : Fin m → G := fun i => ((f i).map a).getD 1
  obtain ⟨j, hj, hp⟩ := hm b
  let l := (List.ofFn j).filterMap f
  have hd : l.Nodup := by
    apply List.Nodup.filterMap _ (List.nodup_ofFn.mpr hj)
    intro x y z hx hy
    simp only [f, Option.mem_def] at hx hy
    split at hx <;> split at hy <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact Fin.ext (congrArg (@Fin.val k) (hx.trans hy.symm))
  have hl : 0 < l.length := by
    by_contra! h
    have hem : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hge (i : Fin n) : k ≤ (j i).val := by
      by_contra! hi
      have hmem : (⟨(j i).val, hi⟩ : Fin k) ∈ l :=
        List.mem_filterMap.mpr ⟨j i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [f, hi]⟩
      simp [hem] at hmem
    let v : Fin n → Fin (m - k) := fun i => ⟨(j i).val - k, by have := hge i; omega⟩
    have hv : Function.Injective v := by
      intro i r hr
      have he := congrArg Fin.val hr
      simp only [v] at he
      apply hj
      apply Fin.ext
      have := hge i
      have := hge r
      omega
    have hc := Fintype.card_le_of_injective v hv
    rw [Fintype.card_fin, Fintype.card_fin] at hc
    unfold k at hc
    omega
  refine ⟨l.length, hl, l.get, fun _ _ h => hd.get_inj_iff.mp h, ?_⟩
  have prod (xs : List (Fin m)) : ((xs.filterMap f).map a).prod = (xs.map b).prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hx : f x <;> simp [b, hx, ih]
  change (List.ofFn (a ∘ l.get)).prod = 1
  rw [← List.map_ofFn, List.ofFn_get]
  unfold l
  rw [prod, List.map_ofFn]
  exact hp
