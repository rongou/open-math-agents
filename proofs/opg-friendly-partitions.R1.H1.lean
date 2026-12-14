import OMAReductions.R_opg_friendly_partitions_R1
import Mathlib

section
open Finset SimpleGraph

private def e01 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) : ℕ :=
  if G.Adj u w then 1 else 0

private lemma e01_comm {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :
    e01 G u w = e01 G w u := by simp [e01, G.adj_comm]

private lemma sum_e01 {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    ∑ w ∈ S, e01 G u w = (S.filter (G.Adj u)).card := by simp only [e01, ← card_filter]

private lemma sum_univ_e01 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (u : V) : ∑ w : V, e01 G u w = 3 := by
  rw [sum_e01, show univ.filter (G.Adj u) = G.neighborFinset u by
    ext w; simp [mem_neighborFinset], card_neighborFinset_eq_degree]
  exact hr u

private lemma two_le_e01 {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C : Finset V} {x y z : V} (h : y ≠ z) (hy : y ∈ C) (hz : z ∈ C)
    (ay : G.Adj x y) (az : G.Adj x z) : 2 ≤ ∑ w ∈ C, e01 G x w := by
  rw [sum_e01, ← card_pair h]
  refine card_le_card fun a ha => mem_filter.mpr ?_
  rcases mem_insert.mp ha with rfl | ha
  · exact ⟨hy, ay⟩
  · rw [mem_singleton.mp ha]; exact ⟨hz, az⟩

private lemma two_core {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ m (U : Finset V), U.card = m → U.Nonempty → 2 * U.card ≤ ∑ u ∈ U, ∑ w ∈ U, e01 G u w →
      ∃ C ⊆ U, C.Nonempty ∧ ∀ u ∈ C, 2 ≤ ∑ w ∈ C, e01 G u w := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hm hne hsum
    by_cases hall : ∀ u ∈ U, 2 ≤ ∑ w ∈ U, e01 G u w
    · exact ⟨U, Subset.rfl, hne, hall⟩
    · push Not at hall; obtain ⟨u₀, hu₀, hlt⟩ := hall
      let U' := U.erase u₀
      have hins : insert u₀ U' = U := insert_erase hu₀
      have hnot : u₀ ∉ U' := notMem_erase u₀ U
      have h00 : e01 G u₀ u₀ = 0 := by simp [e01]
      have hsp : ∑ u ∈ U, ∑ w ∈ U, e01 G u w =
          2 * (∑ w ∈ U', e01 G u₀ w) + ∑ u ∈ U', ∑ w ∈ U', e01 G u w := by
        rw [← hins, sum_insert hnot, sum_insert hnot, h00, zero_add]
        have h2 : ∑ u ∈ U', ∑ w ∈ insert u₀ U', e01 G u w =
            (∑ w ∈ U', e01 G u₀ w) + ∑ u ∈ U', ∑ w ∈ U', e01 G u w := by
          rw [← sum_congr rfl fun u _ => e01_comm G u u₀, ← sum_add_distrib]
          exact sum_congr rfl fun u _ => sum_insert hnot
        rw [h2]; omega
      have hd0 : ∑ w ∈ U', e01 G u₀ w ≤ 1 := by
        rw [← hins, sum_insert hnot, h00, zero_add] at hlt; omega
      have hc : U.card = U'.card + 1 := by rw [← hins, card_insert_of_notMem hnot]
      by_cases hne' : U'.Nonempty
      · obtain ⟨C, hCU', hCne, hC2⟩ := ih U'.card (by omega) U' rfl hne' (by omega)
        exact ⟨C, hCU'.trans (erase_subset u₀ U), hCne, hC2⟩
      · rw [not_nonempty_iff_eq_empty.mp hne', sum_empty, sum_empty] at hsp
        have := card_pos.mpr hne; omega

private def tval {V : Type} (v₀ : V) (nxt : V → V → Bool → V) : List Bool → V × V
  | [] => (v₀, v₀)
  | b :: l => (nxt (tval v₀ nxt l).1 (tval v₀ nxt l).2 b, (tval v₀ nxt l).1)

private def pref {k : ℕ} (h : Fin k → Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => (if hm : m < k then h ⟨m, hm⟩ else false) :: pref h m

private lemma pref_len {k : ℕ} (h : Fin k → Bool) (m : ℕ) : (pref h m).length = m := by
  induction m <;> simp [pref, *]

private lemma small_two_core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : 32 ≤ Fintype.card V) (hr : G.IsRegularOfDegree 3) :
    ∃ C : Finset V, C.Nonempty ∧ 2 * C.card ≤ Fintype.card V ∧ ∀ u ∈ C, 2 ≤ ∑ w ∈ C, e01 G u w := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hc2 : ∀ u p : V, 1 < ((G.neighborFinset u) \ {p}).card := fun u p => by
    have hd : (G.neighborFinset u).card = 3 := by simpa [card_neighborFinset_eq_degree] using hr u
    have := le_card_sdiff {p} (G.neighborFinset u); simp [hd] at this; omega
  choose c0 hc0 c1 hc1 hc_ne using fun u p => one_lt_card.mp (hc2 u p)
  let nxt (u p : V) (b : Bool) := if b then c1 u p else c0 u p
  have hm : ∀ u p b, nxt u p b ∈ (G.neighborFinset u) \ {p} := fun u p b => by
    cases b <;> simp [nxt, hc0, hc1]
  have hadj : ∀ u p b, G.Adj u (nxt u p b) := fun u p b =>
    (mem_neighborFinset _ _ _).mp (mem_sdiff.mp (hm u p b)).1
  have hne_p : ∀ u p b, nxt u p b ≠ p := fun u p b => by simpa using (mem_sdiff.mp (hm u p b)).2
  have hinj_b : ∀ u p b₁ b₂, b₁ ≠ b₂ → nxt u p b₁ ≠ nxt u p b₂ := fun u p b₁ b₂ hb => by
    cases b₁ <;> cases b₂ <;> simp [nxt, hc_ne, (hc_ne u p).symm] at hb ⊢
  let φ (l : List Bool) : V := (tval v₀ nxt l).1
  let tadj (a b : List Bool) : Prop := (∃ c, a = c :: b) ∨ ∃ c, b = c :: a
  have ht_adj : ∀ a b, tadj a b → G.Adj (φ a) (φ b) := by
    rintro a b (⟨c, rfl⟩ | ⟨c, rfl⟩); exact (hadj _ _ _).symm; exact hadj _ _ _
  have ht_inj : ∀ x a b, tadj x a → tadj x b → a ≠ b → φ a ≠ φ b := by
    rintro x a b (⟨ca, hxa⟩ | ⟨ca, rfl⟩) (⟨cb, hxb⟩ | ⟨cb, rfl⟩) hab
    · rw [hxa] at hxb; cases hxb; exact (hab rfl).elim
    · subst hxa; exact (hne_p _ _ _).symm
    · subst hxb; exact hne_p _ _ _
    · exact hinj_b _ _ ca cb fun h => hab (h ▸ rfl)
  let r := Nat.log 2 (Fintype.card V)
  let k := r + 1
  have hk_card : 4 * k ≤ Fintype.card V := by
    have hr5 : 5 ≤ r := (show 5 = Nat.log 2 32 by decide) ▸ Nat.log_mono_right hV
    have hp : 2 ^ r ≤ Fintype.card V := Nat.pow_log_le_self 2 (by omega)
    have h4 : ∀ m, 4 * (m + 6) ≤ 2 ^ (m + 5) := fun m => by
      induction m with | zero => decide | succ m _ => rw [pow_succ]; omega
    have := h4 (r - 5)
    rw [show r - 5 + 5 = r by omega, show r - 5 + 6 = k by omega] at this; omega
  obtain ⟨f, g, hfg, hwfg⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun f : Fin k → Bool => φ (pref f k))
    (by simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, k, r] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V))
  let D := univ.filter fun t : Fin k => f t ≠ g t
  have hD : D.Nonempty := let ⟨t, ht⟩ := Function.ne_iff.mp hfg; ⟨t, mem_filter.mpr ⟨mem_univ t, ht⟩⟩
  let s := D.min' hD
  have hfs : f s ≠ g s := (mem_filter.mp (min'_mem D hD)).2
  have hps : pref f s = pref g s := by
    have hp : ∀ m ≤ (s : ℕ), pref f m = pref g m := fun m => by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm'; rw [pref, pref, ih (by omega)]
        split_ifs with hmk
        · congr 1; by_contra hne
          have := min'_le D ⟨m, hmk⟩ (mem_filter.mpr ⟨mem_univ _, hne⟩)
          exact absurd this (by change ¬ (s : ℕ) ≤ m; omega)
        · rfl
    exact hp s le_rfl
  let d := k - s
  let u₀ (t : ℕ) : List Bool := if t ≤ d then pref f (k - t) else pref g (s + (t - d))
  have hu₀_g : ∀ t, d ≤ t → u₀ t = pref g (s + (t - d)) := fun t ht => by
    dsimp only [u₀]; split_ifs with hle
    · have : t = d := by omega
      subst this; rw [show k - d = s by have := s.isLt; omega, hps]; simp
    · rfl
  let P (L : ℕ) : Prop := 1 ≤ L ∧ ∃ u : ℕ → List Bool,
    (∀ t < L, tadj (u t) (u (t + 1))) ∧ (∀ t, t + 2 ≤ L → u (t + 2) ≠ u t) ∧ φ (u 0) = φ (u L)
  have hP0 : P (2 * d) := by
    have hd1 : 1 ≤ d := by have := s.isLt; omega
    refine ⟨by omega, u₀, fun t ht => ?_, fun t ht heq => ?_, ?_⟩
    · by_cases htd : t < d
      · left; dsimp only [u₀]
        rw [if_pos (by omega), if_pos (by omega), show k - t = (k - (t + 1)) + 1 by have := s.isLt; omega, pref]
        exact ⟨_, rfl⟩
      · right; rw [hu₀_g t (by omega), hu₀_g (t + 1) (by omega),
          show (s : ℕ) + (t + 1 - d) = ((s : ℕ) + (t - d)) + 1 by omega, pref]
        exact ⟨_, rfl⟩
    · by_cases hmid : t = d - 1
      · subst hmid
        have h1 : u₀ (d - 1) = f s :: pref f s := by
          dsimp only [u₀]; rw [if_pos (by omega), show k - (d - 1) = (s : ℕ) + 1 by have := s.isLt; omega,
            pref, dif_pos s.isLt]
        have h2 : u₀ (d - 1 + 2) = g s :: pref g s := by
          rw [hu₀_g _ (by omega), show (s : ℕ) + (d - 1 + 2 - d) = (s : ℕ) + 1 by omega, pref, dif_pos s.isLt]
        rw [h1, h2] at heq; exact hfs (List.cons.inj heq).1.symm
      · have hlen := congrArg List.length heq
        by_cases hle : t + 2 ≤ d
        · dsimp only [u₀] at hlen; rw [if_pos hle, if_pos (by omega), pref_len, pref_len] at hlen
          have := s.isLt; omega
        · rw [hu₀_g _ (by omega), hu₀_g _ (by omega), pref_len, pref_len] at hlen; omega
    · dsimp only [u₀]; rw [if_pos (Nat.zero_le d), Nat.sub_zero, if_neg (by omega),
        show (s : ℕ) + (2 * d - d) = k by have := s.isLt; omega]
      exact hwfg
  classical
  have hexP : ∃ L, P L := ⟨2 * d, hP0⟩
  let L := Nat.find hexP
  have hL_le : L ≤ 2 * d := Nat.find_min' hexP hP0
  obtain ⟨hL1, u, hu_adj, hu_nb, hu_eq_raw⟩ := Nat.find_spec hexP
  have hu_eq : φ (u 0) = φ (u L) := hu_eq_raw
  have hL3 : 3 ≤ L := by
    have hne1 : L ≠ 1 := fun h1 => (ht_adj _ _ (hu_adj 0 (by omega))).ne (by rwa [h1] at hu_eq)
    have hne2 : L ≠ 2 := fun h2 =>
      ht_inj (u 1) (u 0) (u 2) (hu_adj 0 (by omega)).symm (hu_adj 1 (by omega))
        (hu_nb 0 (by omega)).symm (by rwa [h2] at hu_eq)
    omega
  let C := (range L).image fun t => φ (u t)
  have hmem : ∀ a ≤ L, φ (u a) ∈ C := fun a ha => by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · rw [← hu_eq]; exact mem_image_of_mem _ (mem_range.mpr (by omega))
    · exact mem_image_of_mem _ (mem_range.mpr hlt)
  refine ⟨C, ⟨φ (u 0), hmem 0 (by omega)⟩, ?_, fun x hx => ?_⟩
  · have hc : C.card ≤ L := card_image_le.trans (by simp)
    have : d ≤ k := Nat.sub_le k s; omega
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have htl : t < L := mem_range.mp ht
    by_cases ht0 : t = 0
    · subst ht0
      have hne0 : φ (u 1) ≠ φ (u (L - 1)) := fun heq =>
        Nat.find_min hexP (show L - 2 < L by omega)
          ⟨by omega, fun m => u (m + 1), fun m hm => hu_adj (m + 1) (by omega),
            fun m hm => hu_nb (m + 1) (by omega),
            by simpa [show L - 2 + 1 = L - 1 by omega] using heq⟩
      exact two_le_e01 G hne0 (hmem 1 (by omega)) (hmem (L - 1) (by omega))
        (ht_adj _ _ (hu_adj 0 (by omega)))
        (by rw [hu_eq]; exact (ht_adj _ _ ((show L - 1 + 1 = L by omega) ▸ hu_adj (L - 1) (by omega))).symm)
    · exact two_le_e01 G
        (ht_inj (u t) (u (t + 1)) (u (t - 1)) (hu_adj t htl)
          (((show t - 1 + 1 = t by omega) ▸ hu_adj (t - 1) (by omega)).symm)
          ((show t - 1 + 2 = t + 1 by omega) ▸ hu_nb (t - 1) (by omega)))
        (hmem (t + 1) (by omega)) (hmem (t - 1) (by omega))
        (ht_adj _ _ (hu_adj t htl))
        ((ht_adj _ _ ((show t - 1 + 1 = t by omega) ▸ hu_adj (t - 1) (by omega))).symm)

private lemma cut_ins {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {X : Finset V} {v : V} (hv : v ∉ X) :
    (∑ u ∈ insert v X, ∑ w ∈ (insert v X)ᶜ, e01 G u w) + ∑ w ∈ X, e01 G v w =
      (∑ u ∈ X, ∑ w ∈ Xᶜ, e01 G u w) + ∑ w ∈ (insert v X)ᶜ, e01 G v w := by
  let Y := (insert v X)ᶜ
  have hvY : v ∉ Y := by simp [Y]
  rw [show (insert v X)ᶜ = Y from rfl, show Xᶜ = insert v Y by ext z; simp [Y, hv], sum_insert hv]
  have hR : ∑ u ∈ X, ∑ w ∈ insert v Y, e01 G u w =
      (∑ w ∈ X, e01 G v w) + ∑ u ∈ X, ∑ w ∈ Y, e01 G u w := by
    rw [← sum_congr rfl fun u _ => e01_comm G u v, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_insert hvY
  rw [hR]; omega

theorem OMA.solution : OMA.R_opg_friendly_partitions_R1.H1 := by
  refine ⟨32, fun V _ _ G _ hV hr => ?_⟩
  obtain ⟨C₁, hC₁_ne, hC₁_c, hC₁_d⟩ := small_two_core G hV hr
  let U := univ \ C₁
  have hdisj : Disjoint C₁ U := disjoint_sdiff
  have hun : C₁ ∪ U = univ := union_sdiff_of_subset (subset_univ C₁)
  have hUc : C₁.card + U.card = Fintype.card V := by
    simpa [card_univ] using (card_union_of_disjoint hdisj).symm.trans (congrArg card hun)
  have hcr : ∑ w ∈ C₁, ∑ u ∈ U, e01 G w u ≤ C₁.card :=
    (sum_le_sum (g := fun _ => 1) fun w hw => by
      have : ∑ z ∈ C₁, e01 G w z + ∑ z ∈ U, e01 G w z = 3 := by
        rw [← sum_union hdisj, hun, sum_univ_e01 G hr w]
      have := hC₁_d w hw; omega).trans (by simp)
  have hUs : 2 * U.card ≤ ∑ u ∈ U, ∑ w ∈ U, e01 G u w := by
    have h3 : 3 * U.card = (∑ u ∈ U, ∑ w ∈ C₁, e01 G u w) + ∑ u ∈ U, ∑ w ∈ U, e01 G u w := by
      rw [← sum_add_distrib, show 3 * U.card = ∑ _u ∈ U, 3 by simp [mul_comm]]
      exact sum_congr rfl fun u _ => by rw [← sum_union hdisj, hun, sum_univ_e01 G hr u]
    have hsym : ∑ u ∈ U, ∑ w ∈ C₁, e01 G u w = ∑ w ∈ C₁, ∑ u ∈ U, e01 G w u := by
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => e01_comm G u w
    omega
  obtain ⟨C₂, hC₂_s, hC₂_ne, hC₂_d⟩ := two_core G U.card U rfl (card_pos.mp (by omega)) hUs
  let S := univ.filter fun A : Finset V => C₁ ⊆ A ∧ Disjoint A C₂
  let cut (A : Finset V) := ∑ u ∈ A, ∑ w ∈ Aᶜ, e01 G u w
  obtain ⟨A, hAS, hAmin⟩ := exists_min_image S cut
    ⟨C₁, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hdisj.mono_right hC₂_s⟩⟩
  obtain ⟨_, hC₁A, hAC₂⟩ := mem_filter.mp hAS
  have hC₂Ac : C₂ ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h => disjoint_left.mp hAC₂ h hx
  refine ⟨A, hC₁_ne.mono hC₁A, hC₂_ne.mono hC₂Ac, fun v => ?_⟩
  have htot : ∑ w ∈ A, e01 G v w + ∑ w ∈ Aᶜ, e01 G v w = 3 := by
    rw [← sum_union disjoint_compl_right, union_compl, sum_univ_e01 G hr v]
  have hnb : ∀ (P : V → Prop) [DecidablePred P] (X : Finset V), (∀ w, P w ↔ w ∈ X) →
      ((G.neighborFinset v).filter P).card = ∑ w ∈ X, e01 G v w := fun P _ X hX => by
    rw [sum_e01]; congr 1; ext w; simp [mem_neighborFinset, hX w, and_comm]
  by_cases hvA : v ∈ A
  · rw [hnb _ A (by simp [hvA]), hnb _ Aᶜ (by simp [hvA])]
    by_cases hv1 : v ∈ C₁
    · have := (hC₁_d v hv1).trans (sum_le_sum_of_subset hC₁A); omega
    · let B := A.erase v
      have hminB := hAmin B (mem_filter.mpr ⟨mem_univ _,
        fun x hx => mem_erase.mpr ⟨fun h => hv1 (h ▸ hx), hC₁A hx⟩,
        hAC₂.mono_left (erase_subset v A)⟩)
      have hce := cut_ins G (notMem_erase v A)
      change cut (insert v B) + ∑ w ∈ B, e01 G v w = cut B + ∑ w ∈ (insert v B)ᶜ, e01 G v w at hce
      rw [insert_erase hvA] at hce
      have := sum_le_sum_of_subset (f := e01 G v) (erase_subset v A)
      dsimp only [cut, B] at hminB hce this ⊢; omega
  · rw [hnb _ Aᶜ (by simp [hvA]), hnb _ A (by simp [hvA])]
    by_cases hv2 : v ∈ C₂
    · have := (hC₂_d v hv2).trans (sum_le_sum_of_subset hC₂Ac); omega
    · let B := insert v A
      have hminB := hAmin B (mem_filter.mpr ⟨mem_univ _,
        hC₁A.trans (subset_insert v A), disjoint_insert_left.mpr ⟨hv2, hAC₂⟩⟩)
      have hce := cut_ins G hvA
      have := sum_le_sum_of_subset (f := e01 G v) (compl_subset_compl.mpr (subset_insert v A))
      dsimp only [cut, B] at hminB hce this ⊢; omega

end
