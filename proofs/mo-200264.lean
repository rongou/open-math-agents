import OMAStatements.S_mo_200264

namespace OMA.P_mo_200264
open OMA.S_mo_200264

/-! ### Part 1: Pigeonhole & List Length Helpers -/

private lemma fin_inj_le : {a b : Nat} → (f : Fin a → Fin b) → Function.Injective f → a ≤ b
  | 0, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | a + 1, b + 1, f, hf => by
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let g : Fin a → Fin b := fun i =>
      let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if hlt : y.val < (f last).val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hne : y ≠ f last := fun h => by have := hf h; simp [last] at this; omega
        have : y.val ≠ (f last).val := fun h => hne (Fin.ext h)
        omega⟩
    have hg : Function.Injective g := fun i j hij => by
      have hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val := fun h => by
        have := hf (Fin.ext h); simp [last] at this; omega
      have hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val := fun h => by
        have := hf (Fin.ext h); simp [last] at this; omega
      have hv : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val =
                (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
        dsimp [g] at hij; split at hij <;> split at hij <;> simp only [Fin.mk.injEq] at hij <;> omega
      exact Fin.ext (by simpa using hf (Fin.ext hv))
    exact Nat.succ_le_succ (fin_inj_le g hg)

private lemma nodup_getElem_inj {α : Type} : {L : List α} → L.Nodup →
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnd.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnd.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private lemma nodup_all_fin_length {n : Nat} (L : List (Fin n))
    (hnd : L.Nodup) (hall : ∀ v : Fin n, v ∈ L) : L.length = n := by
  have h1 : L.length ≤ n := fin_inj_le (fun i => L[i]) fun i j hij =>
    Fin.ext (nodup_getElem_inj hnd i.isLt j.isLt hij)
  have h2 : n ≤ L.length := fin_inj_le
    (fun v => ⟨L.idxOf v, List.idxOf_lt_length_of_mem (hall v)⟩) fun u v huv => by
      have hidx : L.idxOf u = L.idxOf v := congrArg Fin.val huv
      have hu := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hall u))
      have hv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hall v))
      calc u = L[L.idxOf u]'(List.idxOf_lt_length_of_mem (hall u)) := hu.symm
        _ = L[L.idxOf v]'(List.idxOf_lt_length_of_mem (hall v)) := by simp [hidx]
        _ = v := hv
  exact Nat.le_antisymm h1 h2

/-! ### Part 2: Cyclic Boundary Splicing -/

private def cycNext {α : Type} (L : List α) (i : Fin L.length) : α :=
  L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))

private def cycEdge {α : Type} (L : List α) (u v : α) : Prop :=
  ∃ i : Fin L.length, (L[i] = u ∧ cycNext L i = v) ∨ (L[i] = v ∧ cycNext L i = u)

private def spliceAt {α : Type} (L : List α) (idx : Nat) (w : α) : List α :=
  L.take (idx + 1) ++ w :: L.drop (idx + 1)

private lemma spliceAt_length {α : Type} (L : List α) (idx : Nat) (w : α) :
    (spliceAt L idx w).length = L.length + 1 := by simp [spliceAt]; omega

private lemma mem_spliceAt {α : Type} (L : List α) (idx : Nat) (w x : α) :
    x ∈ spliceAt L idx w ↔ x ∈ L ∨ x = w := by
  constructor
  · intro hx; simp only [spliceAt, List.mem_append, List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr rfl
    · exact Or.inl (List.mem_of_mem_drop h)
  · rintro (h | rfl)
    · rw [← List.take_append_drop (idx + 1) L] at h
      simp only [spliceAt, List.mem_append, List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun h => Or.inr (Or.inr h))
    · simp [spliceAt]

private lemma nodup_spliceAt {α : Type} (L : List α) (idx : Nat) (w : α)
    (hnd : L.Nodup) (hw : w ∉ L) : (spliceAt L idx w).Nodup := by
  have hsplit : (L.take (idx + 1) ++ L.drop (idx + 1)).Nodup := by rwa [List.take_append_drop]
  rw [List.nodup_append] at hsplit
  simp only [spliceAt, List.nodup_append, List.nodup_cons]
  refine ⟨hsplit.1, ⟨fun h => hw (List.mem_of_mem_drop h), hsplit.2.1⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact fun h => hw (h ▸ List.mem_of_mem_take ha)
  · exact hsplit.2.2 a ha b hb

private lemma spliceAt_get_le {α : Type} (L : List α) (idx j : Nat) (w : α)
    (hidx : idx < L.length) (hj : j ≤ idx) :
    (spliceAt L idx w)[j]'(by rw [spliceAt_length]; omega) = L[j]'(by omega) := by
  have ht : (L.take (idx + 1)).length = idx + 1 := by simp; omega
  simp only [spliceAt]; rw [List.getElem_append_left (by omega)]; exact List.getElem_take

private lemma spliceAt_get_eq {α : Type} (L : List α) (idx : Nat) (w : α) (hidx : idx < L.length) :
    (spliceAt L idx w)[idx + 1]'(by rw [spliceAt_length]; omega) = w := by
  have ht : (L.take (idx + 1)).length = idx + 1 := by simp; omega
  simp only [spliceAt]; rw [List.getElem_append_right (by omega)]; simp [ht]

private lemma spliceAt_get_gt {α : Type} (L : List α) (idx j : Nat) (w : α)
    (hidx : idx < L.length) (hj1 : idx + 1 < j) (hj2 : j < L.length + 1) :
    (spliceAt L idx w)[j]'(by rw [spliceAt_length]; omega) = L[j - 1]'(by omega) := by
  have ht : (L.take (idx + 1)).length = idx + 1 := by simp; omega
  simp only [spliceAt]; rw [List.getElem_append_right (by omega)]
  have hsub : j - (L.take (idx + 1)).length = (j - idx - 2) + 1 := by omega
  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

private lemma spliceAt_next_eq {α : Type} (L : List α) (idx : Fin L.length) (w : α) :
    cycNext (spliceAt L idx.val w) ⟨idx.val, by rw [spliceAt_length]; omega⟩ = w ∧
    cycNext (spliceAt L idx.val w) ⟨idx.val + 1, by rw [spliceAt_length]; omega⟩ = cycNext L idx := by
  have hlen := spliceAt_length L idx.val w
  refine ⟨?_, ?_⟩
  · simp only [cycNext, Nat.mod_eq_of_lt (show idx.val + 1 < (spliceAt L idx.val w).length by omega)]
    exact spliceAt_get_eq L idx.val w idx.isLt
  · simp only [cycNext]
    by_cases hlast : idx.val + 1 < L.length
    · simp only [Nat.mod_eq_of_lt (show idx.val + 1 + 1 < (spliceAt L idx.val w).length by omega),
                 Nat.mod_eq_of_lt hlast]
      simpa using spliceAt_get_gt L idx.val (idx.val + 2) w idx.isLt (by omega) (by omega)
    · have heq : idx.val + 1 = L.length := by omega
      simp only [show (idx.val + 1 + 1) % (spliceAt L idx.val w).length = 0 by rw [hlen, heq, Nat.mod_self],
                 show (idx.val + 1) % L.length = 0 by rw [heq, Nat.mod_self]]
      exact spliceAt_get_le L idx.val 0 w idx.isLt (Nat.zero_le _)

private lemma spliceAt_pair_lt {α : Type} (L : List α) (idx : Fin L.length) (w : α)
    (r : Fin L.length) (hlt : r.val < idx.val) :
    (spliceAt L idx.val w)[r.val]'(by rw [spliceAt_length]; omega) = L[r] ∧
    cycNext (spliceAt L idx.val w) ⟨r.val, by rw [spliceAt_length]; omega⟩ = cycNext L r := by
  have hlen := spliceAt_length L idx.val w
  refine ⟨spliceAt_get_le L idx.val r.val w idx.isLt (by omega), ?_⟩
  simp only [cycNext, Nat.mod_eq_of_lt (show r.val + 1 < (spliceAt L idx.val w).length by omega),
             Nat.mod_eq_of_lt (show r.val + 1 < L.length by omega)]
  exact spliceAt_get_le L idx.val (r.val + 1) w idx.isLt (by omega)

private lemma spliceAt_pair_gt {α : Type} (L : List α) (idx : Fin L.length) (w : α)
    (r : Fin L.length) (hgt : idx.val < r.val) :
    (spliceAt L idx.val w)[r.val + 1]'(by rw [spliceAt_length]; omega) = L[r] ∧
    cycNext (spliceAt L idx.val w) ⟨r.val + 1, by rw [spliceAt_length]; omega⟩ = cycNext L r := by
  have hlen := spliceAt_length L idx.val w
  refine ⟨by simpa using spliceAt_get_gt L idx.val (r.val + 1) w idx.isLt (by omega) (by omega), ?_⟩
  simp only [cycNext]
  by_cases hlast : r.val + 1 < L.length
  · simp only [Nat.mod_eq_of_lt (show r.val + 1 + 1 < (spliceAt L idx.val w).length by omega),
               Nat.mod_eq_of_lt hlast]
    simpa using spliceAt_get_gt L idx.val (r.val + 2) w idx.isLt (by omega) (by omega)
  · have heq : r.val + 1 = L.length := by omega
    simp only [show (r.val + 1 + 1) % (spliceAt L idx.val w).length = 0 by rw [hlen, heq, Nat.mod_self],
               show (r.val + 1) % L.length = 0 by rw [heq, Nat.mod_self]]
    exact spliceAt_get_le L idx.val 0 w idx.isLt (Nat.zero_le _)

/-! ### Part 3: General Structural Obstruction (Self-Indexing Shelling → Hamiltonian Cycle) -/

private lemma exists_cutoff (f : Nat → Nat) :
    ∀ (m : Nat), 0 < m → f 0 = 0 → (∀ j, 0 < j → j < m → 1 ≤ f j) →
      (∀ i j, i ≤ j → j < m → f i ≤ f j) →
      ∃ K, 1 ≤ K ∧ K ≤ m ∧ (∀ j, 0 < j → j < K → f j = 1) ∧ (∀ j, K ≤ j → j < m → 2 ≤ f j)
  | 0, hm, _, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, _, _, _ => ⟨1, Nat.le_refl 1, Nat.le_refl 1, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
  | m + 2, _, h0, hpos, hmono => by
    by_cases hlast : 2 ≤ f (m + 1)
    · obtain ⟨K, hK1, hKm, hlt, hge⟩ := exists_cutoff f (m + 1) (Nat.succ_pos m) h0
        (fun j h1 h2 => hpos j h1 (Nat.lt_succ_of_lt h2))
        (fun i j hij hj => hmono i j hij (Nat.lt_succ_of_lt hj))
      refine ⟨K, hK1, Nat.le_succ_of_le hKm, hlt, fun j hKj hjm => ?_⟩
      by_cases hjm' : j < m + 1
      · exact hge j hKj hjm'
      · have : j = m + 1 := by omega
        subst this; exact hlast
    · refine ⟨m + 2, by omega, Nat.le_refl _, fun j hj1 hj2 => ?_, fun _ _ _ => by omega⟩
      have h1 := hpos j hj1 hj2
      have h2 := hmono j (m + 1) (by omega) (by omega)
      omega

private lemma prevRidge_symm {P : Simplicial3Polytope} {ord : Equiv.Perm (Fin P.m)}
    {j : Fin P.m} {u v : Fin P.n} (h : prevRidge P ord j u v) : prevRidge P ord j v u :=
  let ⟨i, hi, hu, hv⟩ := h; ⟨i, hi, hv, hu⟩

private lemma restCard_eq_one_decomp {P : Simplicial3Polytope} {ord : Equiv.Perm (Fin P.m)}
    {j : Fin P.m} (h1 : restCard P ord j = 1) :
    ∃ u v w : Fin P.n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∀ x, (P.facets (ord j)).mem x ↔ x = u ∨ x = v ∨ x = w) ∧
      prevRidge P ord j u v ∧ ¬ prevRidge P ord j u w ∧ ¬ prevRidge P ord j v w := by
  classical
  dsimp only [restCard] at h1
  let t := P.facets (ord j)
  by_cases hab : prevRidge P ord j t.a t.b <;>
  by_cases hbc : prevRidge P ord j t.b t.c <;>
  by_cases hca : prevRidge P ord j t.c t.a <;>
  simp only [t, hab, hbc, hca, ↓reduceIte] at h1
  · omega
  · omega
  · omega
  · exact ⟨t.a, t.b, t.c, t.hab, t.hca.symm, t.hbc, fun _ => Iff.rfl,
      hab, fun h => hca (prevRidge_symm h), hbc⟩
  · omega
  · exact ⟨t.b, t.c, t.a, t.hbc, t.hab.symm, t.hca,
      fun x => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp [t],
                fun h => by rcases h with rfl | rfl | rfl <;> simp [Tri.mem, t]⟩,
      hbc, fun h => hab (prevRidge_symm h), hca⟩
  · exact ⟨t.c, t.a, t.b, t.hca, t.hbc.symm, t.hab,
      fun x => ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp [t],
                fun h => by rcases h with rfl | rfl | rfl <;> simp [Tri.mem, t]⟩,
      hca, fun h => hbc (prevRidge_symm h), hab⟩
  · omega

private lemma restCard_ge_two_verts {P : Simplicial3Polytope} {ord : Equiv.Perm (Fin P.m)}
    {j : Fin P.m} (h2 : 2 ≤ restCard P ord j) (v : Fin P.n) (hv : (P.facets (ord j)).mem v) :
    prevVert P ord j v := by
  classical
  dsimp only [restCard] at h2
  let t := P.facets (ord j)
  by_cases hab : prevRidge P ord j t.a t.b <;>
  by_cases hbc : prevRidge P ord j t.b t.c <;>
  by_cases hca : prevRidge P ord j t.c t.a <;>
  simp only [t, hab, hbc, hca, ↓reduceIte] at h2 <;>
  try omega
  all_goals
    rcases hv with rfl | rfl | rfl
    all_goals first
      | (rcases hab with ⟨i, hi, ha, _⟩; exact ⟨i, hi, ha⟩)
      | (rcases hab with ⟨i, hi, _, hb⟩; exact ⟨i, hi, hb⟩)
      | (rcases hbc with ⟨i, hi, hb, _⟩; exact ⟨i, hi, hb⟩)
      | (rcases hbc with ⟨i, hi, _, hc⟩; exact ⟨i, hi, hc⟩)
      | (rcases hca with ⟨i, hi, hc, _⟩; exact ⟨i, hi, hc⟩)
      | (rcases hca with ⟨i, hi, _, ha⟩; exact ⟨i, hi, ha⟩)

private lemma selfIndexing_implies_hamCycle (P : Simplicial3Polytope)
    (ord : Equiv.Perm (Fin P.m)) (hSI : IsSelfIndexingShelling P ord) : HasHamCycle P := by
  have h0 : restCard P ord ⟨0, P.hm⟩ = 0 := by
    classical
    simp only [restCard, prevRidge]
    simp
  let f : Nat → Nat := fun j => if hj : j < P.m then restCard P ord ⟨j, hj⟩ else 2
  obtain ⟨K, hK1, hKm, hKlt, hKge⟩ := exists_cutoff f P.m P.hm
    (by simp [f, P.hm, h0])
    (fun j hj1 hj2 => by
      classical simp only [f, hj2, ↓reduceDIte, restCard]
      rcases (hSI.1 ⟨j, hj2⟩ hj1).1 with h | h | h <;> simp [h] <;> omega)
    (fun i j hij hj => by
      have hi : i < P.m := Nat.lt_of_le_of_lt hij hj
      simp only [f, hi, hj, ↓reduceDIte]; exact hSI.2 ⟨i, hi⟩ ⟨j, hj⟩ hij)
  have hInv : ∀ k, 1 ≤ k → k ≤ K →
      ∃ L : List (Fin P.n), 0 < L.length ∧ L.Nodup ∧
        (∀ v, v ∈ L ↔ ∃ i : Fin P.m, i.val < k ∧ (P.facets (ord i)).mem v) ∧
        (∀ i : Fin L.length, edgeAdj P L[i] (cycNext L i)) ∧
        (∀ u v : Fin P.n, u ≠ v → ¬ cycEdge L u v →
          (∃ i : Fin P.m, i.val < k ∧ (P.facets (ord i)).mem u ∧ (P.facets (ord i)).mem v) →
          ∃ i₁ i₂ : Fin P.m, i₁ ≠ i₂ ∧ i₁.val < k ∧ i₂.val < k ∧
            (P.facets (ord i₁)).mem u ∧ (P.facets (ord i₁)).mem v ∧
            (P.facets (ord i₂)).mem u ∧ (P.facets (ord i₂)).mem v) := by
    intro k hk1 hkK
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        let t := P.facets (ord ⟨0, P.hm⟩)
        refine ⟨[t.a, t.b, t.c], by simp, by simp [t.hab, t.hbc, t.hca.symm], ?_, ?_, ?_⟩
        · intro v; constructor
          · intro hv; exact ⟨⟨0, P.hm⟩, Nat.zero_lt_one, by simpa [Tri.mem] using hv⟩
          · rintro ⟨i, hi, hv⟩; have : i = ⟨0, P.hm⟩ := Fin.ext (by dsimp; omega)
            subst this; simpa [Tri.mem] using hv
        · rintro ⟨i, hi⟩
          match i, hi with
          | 0, _ => exact ⟨t.hab, ord ⟨0, P.hm⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩
          | 1, _ => exact ⟨t.hbc, ord ⟨0, P.hm⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          | 2, _ =>
            simp only [cycNext, List.length_cons, List.length_nil]
            exact ⟨t.hca, ord ⟨0, P.hm⟩, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · intro u v huv hnc ⟨i, hi, hu, hv⟩
          have : i = ⟨0, P.hm⟩ := Fin.ext (by dsimp; omega); subst this
          exfalso; apply hnc
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          all_goals first
            | exact absurd rfl huv
            | exact ⟨⟨0, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨⟨0, by simp⟩, Or.inr ⟨rfl, rfl⟩⟩
            | exact ⟨⟨1, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨⟨1, by simp⟩, Or.inr ⟨rfl, rfl⟩⟩
            | exact ⟨⟨2, by simp⟩, Or.inl ⟨rfl, by simp [cycNext, t]⟩⟩
            | exact ⟨⟨2, by simp⟩, Or.inr ⟨rfl, by simp [cycNext, t]⟩⟩
      · have hklt : k < P.m := by omega
        obtain ⟨L, hLpos, hLnd, hLmem, hLadj, hLint⟩ := ih (by omega) (by omega)
        have hrest : restCard P ord ⟨k, hklt⟩ = 1 := by simpa [f, hklt] using hKlt k (by omega) hkK
        obtain ⟨u, v, w, huv, huw, hvw, hmem, hruv, hruw, hrvw⟩ := restCard_eq_one_decomp hrest
        have hcyc : cycEdge L u v := by
          by_contra hnc
          obtain ⟨i₁, i₂, hne12, hi₁, hi₂, hu1, hv1, hu2, hv2⟩ := hLint u v huv hnc hruv
          rcases P.h_edge_at_most_two u v huv (ord i₁) (ord i₂) (ord ⟨k, hklt⟩)
            hu1 hv1 hu2 hv2 ((hmem u).mpr (Or.inl rfl)) ((hmem v).mpr (Or.inr (Or.inl rfl))) with h | h | h
          · exact hne12 (ord.injective h)
          · have := congrArg Fin.val (ord.injective h); dsimp at this; omega
          · have := congrArg Fin.val (ord.injective h); dsimp at this; omega
        have hwL : w ∉ L := fun hw => by
          obtain ⟨x, hxw, hxm, hrxw⟩ := (hSI.1 ⟨k, hklt⟩ (by dsimp; omega)).2 w
            ((hmem w).mpr (Or.inr (Or.inr rfl))) ((hLmem w).mp hw)
          rcases (hmem x).mp hxm with rfl | rfl | rfl
          · exact hruw hrxw
          · exact hrvw hrxw
          · exact hxw rfl
        rcases hcyc with ⟨idx, hidx⟩
        let L' := spliceAt L idx.val w
        have hL'len : L'.length = L.length + 1 := spliceAt_length L idx.val w
        have hnx := spliceAt_next_eq L idx w
        have hpair_u : u ∈ L := let ⟨i, hi, hu, _⟩ := hruv; (hLmem u).mpr ⟨i, hi, hu⟩
        have hpair_v : v ∈ L := let ⟨i, hi, _, hv⟩ := hruv; (hLmem v).mpr ⟨i, hi, hv⟩
        refine ⟨L', by omega, nodup_spliceAt L idx.val w hLnd hwL, ?_, ?_, ?_⟩
        · intro x; rw [mem_spliceAt, hLmem]
          constructor
          · rintro (⟨i, hi, hx⟩ | rfl)
            · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
            · exact ⟨⟨k, hklt⟩, Nat.lt_succ_self k, (hmem x).mpr (Or.inr (Or.inr rfl))⟩
          · rintro ⟨i, hi, hx⟩
            by_cases hik : i.val < k
            · exact Or.inl ⟨i, hik, hx⟩
            · have : i = ⟨k, hklt⟩ := Fin.ext (by dsimp; omega); subst this
              rcases (hmem x).mp hx with rfl | rfl | rfl
              · exact Or.inl ((hLmem x).mp hpair_u)
              · exact Or.inl ((hLmem x).mp hpair_v)
              · exact Or.inr rfl
        · intro ⟨j, hj⟩
          by_cases hlt : j < idx.val
          · have hp := spliceAt_pair_lt L idx w ⟨j, by omega⟩ hlt
            simpa [L', hp.1, hp.2] using hLadj ⟨j, by omega⟩
          · by_cases heq : j = idx.val
            · subst heq
              have h1 := spliceAt_get_le L idx.val idx.val w idx.isLt (Nat.le_refl _)
              change edgeAdj P (spliceAt L idx.val w)[idx.val] (cycNext (spliceAt L idx.val w) ⟨idx.val, _⟩)
              rw [h1, hnx.1]
              change edgeAdj P L[idx] w
              rcases hidx with ⟨hu0, _⟩ | ⟨hv0, _⟩
              · rw [hu0]; exact ⟨huw, ord ⟨k, hklt⟩, (hmem u).mpr (Or.inl rfl), (hmem w).mpr (Or.inr (Or.inr rfl))⟩
              · rw [hv0]; exact ⟨hvw, ord ⟨k, hklt⟩, (hmem v).mpr (Or.inr (Or.inl rfl)), (hmem w).mpr (Or.inr (Or.inr rfl))⟩
            · by_cases heq1 : j = idx.val + 1
              · subst heq1
                have h1 := spliceAt_get_eq L idx.val w idx.isLt
                change edgeAdj P (spliceAt L idx.val w)[idx.val + 1] (cycNext (spliceAt L idx.val w) ⟨idx.val + 1, _⟩)
                rw [h1, hnx.2]
                rcases hidx with ⟨_, hv0⟩ | ⟨_, hu0⟩
                · rw [hv0]; exact ⟨hvw.symm, ord ⟨k, hklt⟩, (hmem w).mpr (Or.inr (Or.inr rfl)), (hmem v).mpr (Or.inr (Or.inl rfl))⟩
                · rw [hu0]; exact ⟨huw.symm, ord ⟨k, hklt⟩, (hmem w).mpr (Or.inr (Or.inr rfl)), (hmem u).mpr (Or.inl rfl)⟩
              · have hp := spliceAt_pair_gt L idx w ⟨j - 1, by omega⟩ (by dsimp; omega)
                have hjfin : (⟨j, hj⟩ : Fin L'.length) = ⟨(j - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hjfin]
                change edgeAdj P ((spliceAt L idx.val w)[(j - 1) + 1]'(by rw [spliceAt_length]; omega)) (cycNext (spliceAt L idx.val w) ⟨(j - 1) + 1, by rw [spliceAt_length]; omega⟩)
                rw [hp.1, hp.2]
                exact hLadj ⟨j - 1, by omega⟩
        · intro x y hxy hnc ⟨j, hj, hx, hy⟩
          have hcy_uw : cycEdge L' u w := by
            rcases hidx with ⟨hu0, _⟩ | ⟨_, hu0⟩
            · exact ⟨⟨idx.val, by omega⟩, Or.inl ⟨(spliceAt_get_le L idx.val idx.val w idx.isLt (Nat.le_refl _)).trans hu0, hnx.1⟩⟩
            · exact ⟨⟨idx.val + 1, by omega⟩, Or.inr ⟨spliceAt_get_eq L idx.val w idx.isLt, hnx.2.trans hu0⟩⟩
          have hcy_vw : cycEdge L' v w := by
            rcases hidx with ⟨_, hv0⟩ | ⟨hv0, _⟩
            · exact ⟨⟨idx.val + 1, by omega⟩, Or.inr ⟨spliceAt_get_eq L idx.val w idx.isLt, hnx.2.trans hv0⟩⟩
            · exact ⟨⟨idx.val, by omega⟩, Or.inl ⟨(spliceAt_get_le L idx.val idx.val w idx.isLt (Nat.le_refl _)).trans hv0, hnx.1⟩⟩
          have hcy_symm : ∀ a b, cycEdge L' a b → cycEdge L' b a := fun _ _ ⟨r, hr⟩ => ⟨r, hr.elim Or.inr Or.inl⟩
          by_cases hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          · rcases hruv with ⟨i₀, hi₀, hu₀, hv₀⟩
            have hne_i0 : i₀ ≠ ⟨k, hklt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨i₀, ⟨k, hklt⟩, hne_i0, Nat.lt_succ_of_lt hi₀, Nat.lt_succ_self k,
                hu₀, hv₀, (hmem x).mpr (Or.inl rfl), (hmem y).mpr (Or.inr (Or.inl rfl))⟩
            · exact ⟨i₀, ⟨k, hklt⟩, hne_i0, Nat.lt_succ_of_lt hi₀, Nat.lt_succ_self k,
                hv₀, hu₀, (hmem x).mpr (Or.inr (Or.inl rfl)), (hmem y).mpr (Or.inl rfl)⟩
          · have hjk : j.val < k := by
              by_contra hge; have : j = ⟨k, hklt⟩ := Fin.ext (by dsimp; omega); subst this
              rcases (hmem x).mp hx with rfl | rfl | rfl <;> rcases (hmem y).mp hy with rfl | rfl | rfl
              all_goals first
                | exact hxy rfl | exact hpair (Or.inl ⟨rfl, rfl⟩) | exact hpair (Or.inr ⟨rfl, rfl⟩)
                | exact hnc hcy_uw | exact hnc (hcy_symm _ _ hcy_uw)
                | exact hnc hcy_vw | exact hnc (hcy_symm _ _ hcy_vw)
            have hncL : ¬ cycEdge L x y := fun ⟨r, hr⟩ => hnc <| by
              by_cases hlt : r.val < idx.val
              · have hp := spliceAt_pair_lt L idx w r hlt
                exact ⟨⟨r.val, by omega⟩, by simpa [L', hp.1, hp.2] using hr⟩
              · by_cases hgt : idx.val < r.val
                · have hp := spliceAt_pair_gt L idx w r hgt
                  exact ⟨⟨r.val + 1, by omega⟩, by simpa [L', hp.1, hp.2] using hr⟩
                · have hr_eq : r = idx := Fin.ext (by omega); subst hr_eq
                  exfalso; rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hidx with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
                  · exact hpair (Or.inl ⟨h1.symm.trans hu0, h2.symm.trans hv0⟩)
                  · exact hpair (Or.inr ⟨h1.symm.trans hv0, h2.symm.trans hu0⟩)
                  · exact hpair (Or.inr ⟨h2.symm.trans hv0, h1.symm.trans hu0⟩)
                  · exact hpair (Or.inl ⟨h2.symm.trans hu0, h1.symm.trans hv0⟩)
            obtain ⟨i₁, i₂, hne12, hi₁, hi₂, hx1, hy1, hx2, hy2⟩ := hLint x y hxy hncL ⟨j, hjk, hx, hy⟩
            exact ⟨i₁, i₂, hne12, by omega, by omega, hx1, hy1, hx2, hy2⟩
  obtain ⟨L, hLpos, hLnd, hLmem, hLadj, _⟩ := hInv K hK1 (Nat.le_refl K)
  have hAllCov : ∀ j : Nat, (hj : j < P.m) → ∀ v, (P.facets (ord ⟨j, hj⟩)).mem v →
      ∃ i : Fin P.m, i.val < K ∧ (P.facets (ord i)).mem v := fun j =>
    Nat.strongRecOn j fun j ih hj v hv =>
      if hjK : j < K then ⟨⟨j, hj⟩, hjK, hv⟩
      else
        let hge2 : 2 ≤ restCard P ord ⟨j, hj⟩ := by simpa [f, hj] using hKge j (by omega) hj
        let ⟨i, hi, hvi⟩ := restCard_ge_two_verts hge2 v hv
        ih i.val hi i.isLt v hvi
  have hallL : ∀ v : Fin P.n, v ∈ L := fun v => by
    obtain ⟨f₀, hf₀⟩ := P.h_cover v
    obtain ⟨j, rfl⟩ := ord.surjective f₀
    exact (hLmem v).mpr (hAllCov j.val j.isLt v hf₀)
  have hLlen : L.length = P.n := nodup_all_fin_length L hLnd hallL
  refine ⟨{
    toFun := fun i => L[i.val]'(by omega)
    invFun := fun v => ⟨L.idxOf v, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hallL v)) hLlen⟩
    left_inv := fun i => by
      have hlt : L.idxOf (L[i.val]'(by omega)) < L.length :=
        List.idxOf_lt_length_of_mem (List.getElem_mem (by omega))
      have heq : L[L.idxOf (L[i.val]'(by omega))]'hlt = L[i.val]'(by omega) := List.getElem_idxOf hlt
      exact Fin.ext (nodup_getElem_inj hLnd hlt (by omega) heq)
    right_inv := fun v => List.getElem_idxOf (List.idxOf_lt_length_of_mem (hallL v))
  }, fun i => by simpa [cycNext, hLlen] using hLadj ⟨i.val, by omega⟩⟩

/-! ### Part 4: Explicit 11-Vertex, 18-Facet Kleetope Counterexample -/

private def kPts (v : Fin 11) : Vec3 := match v.val with
  | 0 => (21, -21, 0)  | 1 => (-21, 0, 21)   | 2 => (0, 21, -21)
  | 3 => (21, 21, 21)  | 4 => (-21, -21, -21) | 5 => (8, -2, 18)
  | 6 => (-2, 18, 8)   | 7 => (18, 8, -2)    | 8 => (-8, -18, 2)
  | 9 => (-18, 2, -8)  | _ => (2, -8, -18)

private def mkTri (a b c : Fin 11) (hab : a ≠ b := by decide)
    (hbc : b ≠ c := by decide) (hca : c ≠ a := by decide) : Tri 11 := ⟨a, b, c, hab, hbc, hca⟩

private def kFacets (f : Fin 18) : Tri 11 := match f.val with
  | 0 => mkTri 0 1 5  | 1 => mkTri 1 3 5  | 2 => mkTri 3 0 5
  | 3 => mkTri 1 2 6  | 4 => mkTri 2 3 6  | 5 => mkTri 3 1 6
  | 6 => mkTri 2 0 7  | 7 => mkTri 0 3 7  | 8 => mkTri 3 2 7
  | 9 => mkTri 0 1 8  | 10 => mkTri 1 4 8 | 11 => mkTri 4 0 8
  | 12 => mkTri 1 2 9 | 13 => mkTri 2 4 9 | 14 => mkTri 4 1 9
  | 15 => mkTri 2 0 10 | 16 => mkTri 0 4 10 | _ => mkTri 4 2 10

private def kNormals (f : Fin 18) : Vec3 := match f.val with
  | 0 => (1, -23, 25)   | 1 => (1, -2, 11)    | 2 => (17, -13, 26)
  | 3 => (-23, 25, 1)   | 4 => (-2, 11, 1)    | 5 => (-13, 26, 17)
  | 6 => (25, 1, -23)   | 7 => (11, 1, -2)    | 8 => (26, 17, -13)
  | 9 => (-1, -25, 23)  | 10 => (-17, -26, 13) | 11 => (-1, -11, 2)
  | 12 => (-25, 23, -1) | 13 => (-26, 13, -17) | 14 => (-11, 2, -1)
  | 15 => (23, -1, -25) | 16 => (13, -17, -26) | _ => (2, -1, -11)

private def kRhs (f : Fin 18) : Int := match f.val with
  | 0 | 3 | 6 | 9 | 12 | 15 => 504
  | 1 | 4 | 7 | 11 | 14 | 17 => 210
  | _ => 630

private lemma countP_le_two_imp {α : Type} [DecidableEq α] {l : List α} {p : α → Bool}
    (hnd : l.Nodup) (hle : l.countP p ≤ 2) {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (pa : p a = true) (pb : p b = true) (pc : p c = true) :
    a = b ∨ a = c ∨ b = c := by
  have h1 : ∀ {u : α} {ys : List α}, u ∈ ys → p u = true → 1 ≤ ys.countP p := by
    intro u ys hu pu
    have : ys.countP p ≠ 0 := fun hz => by have := List.countP_eq_zero.mp hz _ hu; simp [pu] at this
    omega
  have h2 : ∀ {u v : α} {ys : List α}, ys.Nodup → u ≠ v → u ∈ ys → v ∈ ys →
      p u = true → p v = true → 2 ≤ ys.countP p := by
    intro u v ys hys huv hu hv pu pv
    induction ys with
    | nil => cases hu
    | cons y ys' ih =>
      rw [List.nodup_cons] at hys; simp only [List.countP_cons, List.mem_cons] at hu hv ⊢
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl huv
      · have h1v := h1 hv pv; simp only [pu, ↓reduceIte]; omega
      · have h1u := h1 hu pu; simp only [pv, ↓reduceIte]; omega
      · have := ih hys.2 hu hv; split <;> omega
  by_contra h
  have hab : a ≠ b := fun e => h (Or.inl e)
  have hac : a ≠ c := fun e => h (Or.inr (Or.inl e))
  have hbc : b ≠ c := fun e => h (Or.inr (Or.inr e))
  have h3 : 3 ≤ l.countP p := by
    clear h hle
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.countP_cons, List.mem_cons] at ha hb hc ⊢
      rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc
      all_goals first
        | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
        | (have := h2 hnd.2 hbc hb hc pb pc; simp only [pa, ↓reduceIte]; omega)
        | (have := h2 hnd.2 hac ha hc pa pc; simp only [pb, ↓reduceIte]; omega)
        | (have := h2 hnd.2 hab ha hb pa pb; simp only [pc, ↓reduceIte]; omega)
        | (have := ih hnd.2 ha hb hc; split <;> omega)
  omega

private lemma k_edge_count : ∀ u v : Fin 11, u ≠ v →
    (List.finRange 18).countP (fun f => decide ((kFacets f).mem u ∧ (kFacets f).mem v)) ≤ 2 := by
  decide

private def kleetopePolytope : Simplicial3Polytope where
  n := 11
  m := 18
  hm := by decide
  pts := kPts
  facets := kFacets
  normals := kNormals
  rhs := kRhs
  h_support := by decide
  h_cover := by decide
  h_edge_at_most_two := fun u v huv f₁ f₂ f₃ h1u h1v h2u h2v h3u h3v =>
    countP_le_two_imp (List.nodup_finRange 18) (k_edge_count u v huv)
      (List.mem_finRange f₁) (List.mem_finRange f₂) (List.mem_finRange f₃)
      (by simp [h1u, h1v]) (by simp [h2u, h2v]) (by simp [h3u, h3v])

private lemma k_apices_indep :
    ∀ (f : Fin 18) (u v : Fin 11), 5 ≤ u.val → 5 ≤ v.val → u ≠ v →
      ¬ ((kFacets f).mem u ∧ (kFacets f).mem v) := by
  decide

private lemma kleetope_not_hamCycle : ¬ HasHamCycle kleetopePolytope := by
  rintro ⟨c, hc⟩
  let nxt : Fin 11 → Fin 11 := fun i => ⟨(i.val + 1) % 11, Nat.mod_lt _ (by decide)⟩
  have hnxt_inj : Function.Injective nxt := fun i j h =>
    Fin.ext (by have : (i.val + 1) % 11 = (j.val + 1) % 11 := congrArg Fin.val h; omega)
  let g : Fin 6 → Fin 5 := fun j =>
    let v : Fin 11 := ⟨5 + j.val, by omega⟩
    let w : Fin 11 := c (nxt (c.symm v))
    ⟨w.val, by
      by_contra hge
      have hadj := hc (c.symm v)
      rw [c.apply_symm_apply v] at hadj
      rcases hadj with ⟨hne, f, hfv, hfw⟩
      exact k_apices_indep f v w (by simp [v]) (by omega) hne ⟨hfv, hfw⟩⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h => by
    have hval : (g j₁).val = (g j₂).val := congrArg Fin.val h
    dsimp [g] at hval
    have h1 := c.symm.injective (hnxt_inj (c.injective (Fin.ext hval)))
    have h2 : 5 + j₁.val = 5 + j₂.val := congrArg Fin.val h1
    exact Fin.ext (by omega)
  have := fin_inj_le g hg_inj
  omega

private lemma main_proof :
    (∀ P : Simplicial3Polytope,
      (∃ ord : Equiv.Perm (Fin P.m), IsSelfIndexingShelling P ord) → HasHamCycle P) ∧
    (∃ P : Simplicial3Polytope,
      P.n = 11 ∧ P.m = 18 ∧ ¬ ∃ ord : Equiv.Perm (Fin P.m), IsSelfIndexingShelling P ord) :=
  ⟨fun P ⟨ord, hSI⟩ => selfIndexing_implies_hamCycle P ord hSI,
   ⟨kleetopePolytope, rfl, rfl, fun ⟨ord, hSI⟩ =>
      kleetope_not_hamCycle (selfIndexing_implies_hamCycle kleetopePolytope ord hSI)⟩⟩

end OMA.P_mo_200264

theorem OMA.solution : type_of% @OMA.S_mo_200264.main :=
  OMA.P_mo_200264.main_proof
