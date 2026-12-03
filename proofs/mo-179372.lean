import OMAStatements.S_mo_179372

namespace OMA.P_mo_179372

open OMA.S_mo_179372 Finset Filter Topology

private def shift {W : ℕ} (s : Fin W → Bool) (b : Bool) : Fin W → Bool :=
  fun i => if h : i.val + 1 < W then s ⟨i.val + 1, h⟩ else b

private def endState {W : ℕ} : (Fin W → Bool) → List Bool → (Fin W → Bool)
  | s, [] => s
  | s, b :: bs => endState (shift s b) bs

private lemma endState_append {W : ℕ} (s : Fin W → Bool) (u v : List Bool) :
    endState s (u ++ v) = endState (endState s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => exact ih (shift s b)

private lemma endState_apply {W : ℕ} (s : Fin W → Bool) (bs : List Bool) (i : Fin W) :
    endState s bs i =
      if h : i.val + bs.length < W then s ⟨i.val + bs.length, h⟩
      else bs.getD (i.val + bs.length - W) false := by
  induction bs generalizing s i with
  | nil => simp [endState, i.isLt]
  | cons b bs ih =>
    simp only [endState, ih, List.length_cons]
    by_cases h1 : i.val + (bs.length + 1) < W
    · rw [dif_pos h1, dif_pos (by omega : i.val + bs.length < W)]
      dsimp only [shift]
      rw [dif_pos (by omega : i.val + bs.length + 1 < W)]
      rfl
    · rw [dif_neg h1]
      by_cases h2 : i.val + bs.length < W
      · rw [dif_pos h2]
        dsimp only [shift]
        rw [dif_neg (by omega : ¬ i.val + bs.length + 1 < W)]
        have hidx : i.val + (bs.length + 1) - W = 0 := by omega
        rw [hidx]; rfl
      · rw [dif_neg h2]
        have hidx : i.val + (bs.length + 1) - W = (i.val + bs.length - W) + 1 := by omega
        rw [hidx]; rfl

private def ValidStep (k : ℕ) (D : Finset ℕ) (W : ℕ) (s : Fin W → Bool) (b : Bool) : Prop :=
  ∀ d ∈ D, b = true ∨ ∃ i : Fin W, ∃ j < k - 1, i.val + (j + 1) * d = W ∧ s i = true

private def ValidWalk (k : ℕ) (D : Finset ℕ) (W : ℕ) : (Fin W → Bool) → List Bool → Prop
  | _, [] => True
  | s, b :: bs => ValidStep k D W s b ∧ ValidWalk k D W (shift s b) bs

private lemma validWalk_append {k W : ℕ} {D : Finset ℕ} (s : Fin W → Bool) (u v : List Bool) :
    ValidWalk k D W s (u ++ v) ↔ ValidWalk k D W s u ∧ ValidWalk k D W (endState s u) v := by
  induction u generalizing s with
  | nil => simp [ValidWalk, endState]
  | cons b u ih => simp [ValidWalk, endState, ih, and_assoc]

private lemma validWalk_replicate {k W : ℕ} {D : Finset ℕ} (s : Fin W → Bool) (bs : List Bool)
    (hv : ValidWalk k D W s bs) (hcyc : endState s bs = s) :
    ∀ m : ℕ, ValidWalk k D W s (List.replicate m bs).flatten ∧
      endState s (List.replicate m bs).flatten = s
  | 0 => ⟨trivial, rfl⟩
  | m + 1 => by
    obtain ⟨ihv, ihc⟩ := validWalk_replicate s bs hv hcyc m
    simp only [List.replicate_succ, List.flatten_cons, validWalk_append, endState_append, hcyc]
    exact ⟨⟨hv, ihv⟩, ihc⟩

private def ones (bs : List Bool) : ℕ := bs.count true

private lemma ones_append (u v : List Bool) : ones (u ++ v) = ones u + ones v :=
  List.count_append

private lemma peel_bound {k W : ℕ} {D : Finset ℕ} {cstar p : ℕ}
    (hmin : ∀ (s : Fin W → Bool) (bs : List Bool),
      0 < bs.length → bs.length ≤ 2 ^ W → ValidWalk k D W s bs → endState s bs = s →
        cstar * bs.length ≤ p * ones bs) :
    ∀ (s : Fin W → Bool) (bs : List Bool), ValidWalk k D W s bs →
      cstar * bs.length ≤ p * ones bs + cstar * 2 ^ W := by
  intro s bs
  induction hlen : bs.length using Nat.strong_induction_on generalizing s bs with
  | h n ih =>
    intro hv
    by_cases hle : n ≤ 2 ^ W
    · exact le_trans (Nat.mul_le_mul_left cstar hle) (Nat.le_add_left _ _)
    · let f : Fin (2 ^ W + 1) → (Fin W → Bool) := fun i => endState s (bs.take i.val)
      have hcard : Fintype.card (Fin W → Bool) < Fintype.card (Fin (2 ^ W + 1)) := by
        simp [Fintype.card_bool]
      obtain ⟨i1, i2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hex : ∃ a b : ℕ, a < b ∧ b ≤ 2 ^ W ∧ endState s (bs.take a) = endState s (bs.take b) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact ⟨i1.val, i2.val, hlt, by omega, heq⟩
        · exact ⟨i2.val, i1.val, hlt, by omega, heq.symm⟩
      obtain ⟨a, b, hab, hb, hstate⟩ := hex
      let u := bs.take a
      let v := (bs.drop a).take (b - a)
      let w := bs.drop b
      have hsplit : bs = u ++ v ++ w := by
        have h1 : u ++ v = bs.take b := by
          dsimp only [u, v]
          rw [← List.take_add, show a + (b - a) = b by omega]
        rw [h1, List.take_append_drop]
      have hulen : u.length = a := by dsimp only [u]; rw [List.length_take]; omega
      have hvlen : v.length = b - a := by dsimp only [v]; rw [List.length_take, List.length_drop]; omega
      have hwlen : w.length = n - b := by dsimp only [w]; rw [List.length_drop]; omega
      have hv1 : ValidWalk k D W s u ∧ ValidWalk k D W (endState s u) v ∧
          ValidWalk k D W (endState (endState s u) v) w := by
        rw [hsplit, validWalk_append, validWalk_append, endState_append] at hv
        exact ⟨hv.1.1, hv.1.2, hv.2⟩
      have hcyc : endState (endState s u) v = endState s u := by
        have h1 : u ++ v = bs.take b := by
          dsimp only [u, v]; rw [← List.take_add, show a + (b - a) = b by omega]
        rw [← endState_append, h1]; exact hstate.symm
      have hv_min : cstar * v.length ≤ p * ones v :=
        hmin (endState s u) v (by omega) (by omega) hv1.2.1 hcyc
      have huw_valid : ValidWalk k D W s (u ++ w) := by
        rw [validWalk_append]
        exact ⟨hv1.1, hcyc ▸ hv1.2.2⟩
      have huw_len : (u ++ w).length < n := by rw [List.length_append, hulen, hwlen]; omega
      have huw_ih := ih (u ++ w).length huw_len s (u ++ w) rfl huw_valid
      have hones : ones bs = ones (u ++ w) + ones v := by
        rw [hsplit, ones_append, ones_append, ones_append]; ring
      have hlen_eq : bs.length = (u ++ w).length + v.length := by
        rw [hsplit, List.length_append, List.length_append, List.length_append]; ring
      rw [← hlen, hlen_eq, hones, mul_add, mul_add]
      omega

private lemma density_periodicSet {p : ℕ} (hp : 0 < p) (R : Finset ℕ) (hR : R ⊆ Finset.range p) :
    HasDensity (periodicSet p R) ((R.card : ℝ) / p) := by
  classical
  have hblock : ∀ q : ℕ,
      ((Finset.Icc (q * p + 1) ((q + 1) * p)).filter (fun a => a % p ∈ R)).card = R.card := by
    intro q
    refine Finset.card_bij (fun a _ => a % p) ?_ ?_ ?_
    · intro a ha; exact (mem_filter.mp ha).2
    · intro a1 ha1 a2 ha2 hmod
      have h1 := mem_Icc.mp (mem_filter.mp ha1).1
      have h2 := mem_Icc.mp (mem_filter.mp ha2).1
      have hd1 : a1 / p = if a1 = (q + 1) * p then q + 1 else q := by
        split_ifs with h
        · rw [h, Nat.mul_div_cancel _ hp]
        · exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have hd2 : a2 / p = if a2 = (q + 1) * p then q + 1 else q := by
        split_ifs with h
        · rw [h, Nat.mul_div_cancel _ hp]
        · exact Nat.div_eq_of_lt_le (by omega) (by omega)
      by_cases he1 : a1 = (q + 1) * p
      · by_cases he2 : a2 = (q + 1) * p
        · exact he1.trans he2.symm
        · have hm1 : a1 % p = 0 := by rw [he1, Nat.mul_mod_left]
          have hm2 : a2 % p ≠ 0 := by
            intro h0
            have := Nat.mod_add_div a2 p
            rw [h0, zero_add, hd2, if_neg he2] at this
            nlinarith
          exact absurd (hmod.symm.trans hm1) hm2
      · by_cases he2 : a2 = (q + 1) * p
        · have hm2 : a2 % p = 0 := by rw [he2, Nat.mul_mod_left]
          have hm1 : a1 % p ≠ 0 := by
            intro h0
            have := Nat.mod_add_div a1 p
            rw [h0, zero_add, hd1, if_neg he1] at this
            nlinarith
          exact absurd (hmod.trans hm2) hm1
        · rw [← Nat.mod_add_div a1 p, ← Nat.mod_add_div a2 p, hmod, hd1, hd2, if_neg he1, if_neg he2]
    · intro r hr
      have hrp : r < p := mem_range.mp (hR hr)
      rcases eq_or_ne r 0 with rfl | hr0
      · refine ⟨(q + 1) * p, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩, ?_⟩
        · rwa [Nat.mul_mod_left]
        · exact Nat.mul_mod_left _ _
      · refine ⟨q * p + r, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by rw [add_mul, one_mul]; omega⟩, ?_⟩, ?_⟩
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrp]; exact hr
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrp]
  have hqblock : ∀ q : ℕ,
      ((Finset.Icc 1 (q * p)).filter (fun a => a % p ∈ R)).card = q * R.card := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hunion : Finset.Icc 1 ((q + 1) * p) = Finset.Icc 1 (q * p) ∪ Finset.Icc (q * p + 1) ((q + 1) * p) := by
        ext a; simp only [mem_Icc, mem_union]; rw [add_mul, one_mul]; omega
      have hdisj : Disjoint (Finset.Icc 1 (q * p)) (Finset.Icc (q * p + 1) ((q + 1) * p)) := by
        rw [Finset.disjoint_left]; intro a h1 h2; rw [mem_Icc] at h1 h2; omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
        ih, hblock q]
      ring
  rw [HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((p : ℝ) / ε)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  let q := n / p
  have hqp : q * p ≤ n ∧ n < (q + 1) * p :=
    ⟨Nat.div_mul_le_self n p, by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hp⟩
  have hlo : q * R.card ≤ ((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card := by
    rw [← hqblock q]
    refine Finset.card_le_card fun a ha => ?_
    rcases mem_filter.mp ha with ⟨haI, haR⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp haI).1, (mem_Icc.mp haI).2.trans hqp.1⟩, haR⟩
  have hhi : ((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card ≤ (q + 1) * R.card := by
    rw [← hqblock (q + 1)]
    refine Finset.card_le_card fun a ha => ?_
    rcases mem_filter.mp ha with ⟨haI, haR⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp haI).1, (mem_Icc.mp haI).2.trans hqp.2.le⟩, haR⟩
  have hRle : R.card ≤ p := by
    calc R.card ≤ (Finset.range p).card := Finset.card_le_card hR
      _ = p := Finset.card_range p
  have hprop : proportion (periodicSet p R) n =
      (((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card : ℝ) / n := by
    unfold proportion; congr 1
  rw [hprop, Real.dist_eq, abs_lt]
  have hnpos : (0 : ℝ) < n := by positivity
  have hppos : (0 : ℝ) < p := by positivity
  have hqpR1 : (q : ℝ) * p ≤ n := by exact_mod_cast hqp.1
  have hqpR2 : (n : ℝ) ≤ ((q : ℝ) + 1) * p := by exact_mod_cast hqp.2.le
  have hloR : (q : ℝ) * R.card ≤ (((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card : ℝ) ≤ ((q : ℝ) + 1) * R.card := by
    exact_mod_cast hhi
  have hRleR : (R.card : ℝ) ≤ p := by exact_mod_cast hRle
  have hp_div : (p : ℝ) / n < ε := by
    rw [div_lt_iff₀ hnpos]
    have h1 : (p : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hnN
    nlinarith
  constructor
  · have h1 : (R.card : ℝ) / p - (p : ℝ) / n ≤
        (((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card : ℝ) / n := by
      rw [sub_le_iff_le_add, div_le_iff₀ hppos]
      have h2 : (R.card : ℝ) * n - (R.card : ℝ) * p ≤ (q : ℝ) * R.card * p := by nlinarith
      have h3 : (((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card : ℝ) / n + (p : ℝ) / n =
          ((((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card : ℝ) + p) / n := by ring
      rw [h3, div_mul_eq_mul_div, le_div_iff₀ hnpos]
      nlinarith
    linarith
  · have h1 : (((Finset.Icc 1 n).filter (fun a => a ∈ periodicSet p R)).card : ℝ) / n ≤
        (R.card : ℝ) / p + (p : ℝ) / n := by
      rw [div_le_iff₀ hnpos]
      have h2 : ((q : ℝ) + 1) * R.card * p ≤ (R.card : ℝ) * n + (p : ℝ) * p := by nlinarith
      have h3 : ((R.card : ℝ) / p + (p : ℝ) / n) * n = (R.card : ℝ) * n / p + p := by field_simp
      rw [h3, ← mul_le_mul_iff_right₀ hppos]
      have h4 : (p : ℝ) * ((R.card : ℝ) * n / p + p) = (R.card : ℝ) * n + p * p := by field_simp
      rw [h4]; nlinarith
    linarith

private lemma ofFn_snoc {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => f i.val) =
      (List.ofFn fun i : Fin n => f i.val) ++ [f n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
    · have hin : i = n := by simp at h1; omega
      subst hin
      rw [List.getElem_append_right (by simp)]
      simp

theorem main_proof : ∀ (k : ℕ) (D : Finset ℕ), 0 < k → D.Nonempty →
    (∀ d ∈ D, 0 < d) →
    ∃ p : ℕ, 0 < p ∧ p ≤ 2 ^ ((k - 1) * D.sup id) ∧
      ∃ R : Finset ℕ, R ⊆ Finset.range p ∧
        Hits k D (periodicSet p R) ∧ HasDensity (periodicSet p R) ((R.card : ℝ) / p) ∧
        ∀ (H : Set ℕ) (x : ℝ), Hits k D H → HasDensity H x → (R.card : ℝ) / p ≤ x := by
  intro k D hk hDne hDpos
  classical
  let W := (k - 1) * D.sup id
  let Cand := (p : Fin (2 ^ W)) × (Fin W → Bool) × (Fin (p.val + 1) → Bool)
  let isCycle : Cand → Prop := fun ⟨p, s, f⟩ =>
    ValidWalk k D W s (List.ofFn f) ∧ endState s (List.ofFn f) = s
  let S : Finset Cand := Finset.univ.filter isCycle
  have hSne : S.Nonempty := by
    refine ⟨⟨⟨0, pow_pos (by decide) W⟩, fun _ => true, fun _ => true⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · simp only [List.ofFn_succ, List.ofFn_zero, ValidWalk, and_true]
      intro d _; exact Or.inl rfl
    · simp only [List.ofFn_succ, List.ofFn_zero, endState]
      funext i; dsimp only [shift]; split_ifs <;> rfl
  let ratio : Cand → ℚ := fun ⟨p, _, f⟩ => (ones (List.ofFn f) : ℚ) / (p.val + 1 : ℕ)
  obtain ⟨best, hbestS, hbest_min⟩ := Finset.exists_min_image S ratio hSne
  rcases best with ⟨pfin, sstar, fstar⟩
  let p := pfin.val + 1
  let bs := List.ofFn fstar
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp_le : p ≤ 2 ^ W := pfin.isLt
  have hbs_len : bs.length = p := List.length_ofFn
  have hbest_cyc : ValidWalk k D W sstar bs ∧ endState sstar bs = sstar := (mem_filter.mp hbestS).2
  have hmin_nat : ∀ (s : Fin W → Bool) (u : List Bool),
      0 < u.length → u.length ≤ 2 ^ W → ValidWalk k D W s u → endState s u = s →
        ones bs * u.length ≤ p * ones u := by
    intro s u hu0 hule huv huc
    let c : Cand := ⟨⟨u.length - 1, by omega⟩, s, fun i => u.get ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩
    have hofFn : List.ofFn (fun i : Fin ((u.length - 1) + 1) => u.get ⟨i.val, by omega⟩) = u := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2; rw [List.getElem_ofFn, List.get_eq_getElem]
    have hcS : c ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change ValidWalk k D W s (List.ofFn _) ∧ endState s (List.ofFn _) = s
      rw [hofFn]; exact ⟨huv, huc⟩
    have hrat := hbest_min c hcS
    dsimp only [ratio, c] at hrat
    rw [hofFn, show u.length - 1 + 1 = u.length by omega] at hrat
    have hpQ : (0 : ℚ) < p := by positivity
    have huQ : (0 : ℚ) < u.length := by positivity
    have hcross : (ones bs : ℚ) * u.length ≤ p * ones u := by
      have := (div_le_div_iff₀ hpQ huQ).mp hrat
      linarith
    exact_mod_cast hcross
  let R : Finset ℕ := (Finset.range p).filter (fun r => bs.getD r false = true)
  have hRsub : R ⊆ Finset.range p := filter_subset _ _
  have hRcard : R.card = ones bs := by
    dsimp only [ones, R]
    rw [← hbs_len, List.count_eq_length_filter]
    have haux : ∀ L : List Bool,
        ((Finset.range L.length).filter (fun i => L.getD i false = true)).card =
          (L.filter (· == true)).length := by
      intro L
      induction L with
      | nil => simp
      | cons b L ih =>
        rw [List.filter_cons, List.length_cons]
        have hrange : (Finset.range (L.length + 1)).filter (fun i => (b :: L).getD i false = true) =
            (if b = true then {0} else ∅) ∪
            ((Finset.range L.length).filter (fun i => L.getD i false = true)).image Nat.succ := by
          ext i
          cases i with
          | zero =>
            simp only [mem_filter, mem_range, Nat.zero_lt_succ, true_and, mem_union, mem_image,
              Nat.succ_ne_zero, and_false, exists_false, or_false]
            cases b <;> simp [List.getD]
          | succ i =>
            simp only [mem_filter, mem_range, Nat.succ_lt_succ_iff, mem_union, mem_image,
              Nat.succ.injEq, exists_eq_right]
            have h0 : i + 1 ∉ (if b = true then ({0} : Finset ℕ) else ∅) := by
              split_ifs <;> simp
            simp [h0, List.getD]
        rw [hrange, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Nat.succ_injective, ih]
        · cases b <;> simp [add_comm]
        · rw [Finset.disjoint_left]; intro x hx hy
          rcases mem_image.mp hy with ⟨y, _, rfl⟩
          split_ifs at hx <;> simp at hx
    exact haux bs
  have hgetD_per : ∀ a : ℕ, a ∈ periodicSet p R ↔ bs.getD (a % p) false = true := fun a => by
    change a % p ∈ R ↔ _
    simp [R, Nat.mod_lt a hp_pos]
  refine ⟨p, hp_pos, hp_le, R, hRsub, ?_, density_periodicSet hp_pos R hRsub, ?_⟩
  · -- Hits k D (periodicSet p R)
    intro a ha d hd
    let N := a + (k - 1) * d + W * p + 1
    have hWle : W ≤ W * p := Nat.le_mul_of_pos_right W hp_pos
    have hNgt : W < N := by omega
    let L := (List.replicate (N + 1) bs).flatten
    have hLlen : L.length = (N + 1) * p := by
      simp [L, List.length_flatten, List.map_replicate, List.sum_replicate, hbs_len]
    have hNlt : N < L.length := by
      rw [hLlen]
      have : N + 1 ≤ (N + 1) * p := Nat.le_mul_of_pos_right (N + 1) hp_pos
      omega
    have hLget : ∀ idx < L.length, L.getD idx false = bs.getD (idx % p) false := by
      intro idx hidx
      have haux : ∀ r : ℕ, ∀ t < (List.replicate r bs).flatten.length,
          (List.replicate r bs).flatten.getD t false = bs.getD (t % p) false := by
        intro r
        induction r with
        | zero => intro t ht; simp at ht
        | succ r ihr =>
          intro t ht
          simp only [List.replicate_succ, List.flatten_cons] at ht ⊢
          by_cases htp : t < p
          · rw [Nat.mod_eq_of_lt htp, List.getD_eq_getElem _ _ ht,
              List.getElem_append_left (by omega : t < bs.length),
              List.getD_eq_getElem _ _ (by omega : t < bs.length)]
          · rw [List.getD_eq_getElem _ _ ht, List.getElem_append_right (by omega : bs.length ≤ t)]
            have hlt : t - p < (List.replicate r bs).flatten.length := by
              rw [List.length_append, hbs_len] at ht; omega
            rw [← List.getD_eq_getElem _ _ (by omega), hbs_len, ihr (t - p) hlt,
              show (t - p) % p = t % p by
                have : t = (t - p) + p := by omega
                conv_rhs => rw [this, Nat.add_mod_right]]
      exact haux (N + 1) idx hidx
    have hLv : ValidWalk k D W sstar L := (validWalk_replicate sstar bs hbest_cyc.1 hbest_cyc.2 (N + 1)).1
    have hsplit : L = L.take (N - 1) ++ L.getD (N - 1) false :: L.drop N := by
      have h1 : L.drop (N - 1) = L[N - 1]'(by omega) :: L.drop N := by
        rw [List.drop_eq_getElem_cons (by omega : N - 1 < L.length), show N - 1 + 1 = N by omega]
      calc L = L.take (N - 1) ++ L.drop (N - 1) := (List.take_append_drop (N - 1) L).symm
        _ = L.take (N - 1) ++ L.getD (N - 1) false :: L.drop N := by
          rw [h1, List.getD_eq_getElem _ _ (by omega)]
    rw [hsplit, validWalk_append] at hLv
    have hstep : ValidStep k D W (endState sstar (L.take (N - 1))) (L.getD (N - 1) false) := hLv.2.1
    rcases hstep d hd with htrue | ⟨i, j, hj, hij, hsi⟩
    · refine ⟨k - 1, by omega, (hgetD_per (a + (k - 1) * d)).mpr ?_⟩
      rw [hLget (N - 1) (by omega)] at htrue
      have hmod : (N - 1) % p = (a + (k - 1) * d) % p := by
        rw [show N - 1 = (a + (k - 1) * d) + W * p from rfl, Nat.add_mul_mod_self_right]
      rwa [← hmod]
    · refine ⟨k - 2 - j, by omega, (hgetD_per (a + (k - 2 - j) * d)).mpr ?_⟩
      rw [endState_apply] at hsi
      have htakelen : (L.take (N - 1)).length = N - 1 := by rw [List.length_take]; omega
      rw [htakelen, dif_neg (by omega : ¬ i.val + (N - 1) < W)] at hsi
      let idx := i.val + (N - 1) - W
      have hidx_lt : idx < N - 1 := by dsimp [idx]; omega
      have hget_eq : (L.take (N - 1)).getD idx false = L.getD idx false := by
        rw [List.getD_eq_getElem _ _ (by rw [htakelen]; exact hidx_lt), List.getElem_take,
          List.getD_eq_getElem _ _ (by omega)]
      rw [hget_eq, hLget idx (by omega)] at hsi
      have hmod : idx % p = (a + (k - 2 - j) * d) % p := by
        have h1 : (k - 2 - j) * d + (j + 1) * d = (k - 1) * d := by
          rw [← add_mul, show k - 2 - j + (j + 1) = k - 1 by omega]
        rw [show idx = (a + (k - 2 - j) * d) + W * p by dsimp [idx, N]; omega,
          Nat.add_mul_mod_self_right]
      rwa [← hmod]
  · -- Lower bound for every H with Hits k D H and HasDensity H x
    intro H x hH hHx
    let s0 : Fin W → Bool := fun _ => true
    have hwalk : ∀ n : ℕ, ValidWalk k D W s0 (List.ofFn fun i : Fin n => decide (i.val + 1 ∈ H)) := by
      intro n
      induction n with
      | zero => trivial
      | succ n ih =>
        rw [ofFn_snoc (fun t => decide (t + 1 ∈ H)) n, validWalk_append]
        refine ⟨ih, ?_, trivial⟩
        intro d hd
        by_cases hmem : n + 1 ∈ H
        · exact Or.inl (decide_eq_true hmem)
        · right
          by_cases hsmall : n + 1 ≤ (k - 1) * d
          · have hdle : d ≤ D.sup id := Finset.le_sup (f := id) hd
            have hkd : (k - 1) * d ≤ W := Nat.mul_le_mul_left (k - 1) hdle
            have hk2 : 2 ≤ k := by
              by_contra! h1
              have hk1 : k = 1 := by omega
              rw [hk1] at hH
              obtain ⟨j, hj, hjm⟩ := hH (n + 1) (Nat.succ_pos n) d hd
              have hj0 : j = 0 := by omega
              subst hj0; simp at hjm; exact hmem hjm
            have hdpos : 0 < d := hDpos d hd
            have hpos : 0 < (k - 1) * d := Nat.mul_pos (by omega) hdpos
            let idx : Fin W := ⟨W - (k - 1) * d, by omega⟩
            refine ⟨idx, k - 2, by omega, by dsimp [idx]; rw [show k - 2 + 1 = k - 1 by omega]; omega, ?_⟩
            rw [endState_apply]
            have hlt : idx.val + (List.ofFn fun i : Fin n => decide (i.val + 1 ∈ H)).length < W := by
              rw [List.length_ofFn]; dsimp [idx]; omega
            rw [dif_pos hlt]
          · push Not at hsmall
            let a := n + 1 - (k - 1) * d
            obtain ⟨j', hj', hja⟩ := hH a (by omega) d hd
            by_cases hlast : j' = k - 1
            · exfalso; apply hmem
              have : a + j' * d = n + 1 := by dsimp [a]; rw [hlast]; omega
              rwa [← this]
            · have hdle : d ≤ D.sup id := Finset.le_sup (f := id) hd
              have hjd : (k - 1 - j') * d ≤ W := by
                calc (k - 1 - j') * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
                  _ ≤ W := Nat.mul_le_mul_left (k - 1) hdle
              have hjd_pos : 0 < (k - 1 - j') * d := Nat.mul_pos (by omega) (hDpos d hd)
              let idx : Fin W := ⟨W - (k - 1 - j') * d, by omega⟩
              refine ⟨idx, k - 2 - j', by omega, by dsimp [idx]; rw [show k - 2 - j' + 1 = k - 1 - j' by omega]; omega, ?_⟩
              rw [endState_apply, List.length_ofFn]
              have hge : ¬ idx.val + n < W := by
                dsimp [idx]
                have : (k - 1 - j') * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
                omega
              rw [dif_neg hge]
              have hpos_idx : idx.val + n - W < n := by dsimp [idx]; omega
              rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hpos_idx),
                List.getElem_ofFn]
              have heq : idx.val + n - W + 1 = a + j' * d := by
                dsimp [idx, a]
                have h1 : (k - 1 - j') * d + j' * d = (k - 1) * d := by
                  rw [← add_mul, show k - 1 - j' + j' = k - 1 by omega]
                omega
              rw [heq]
              exact decide_eq_true hja
    have hpeel : ∀ n : ℕ, 0 < n →
        (R.card : ℝ) / p - ((R.card : ℝ) * (2 ^ W : ℕ)) / ((p : ℝ) * n) ≤ proportion H n := by
      intro n hn
      let u := List.ofFn fun i : Fin n => decide (i.val + 1 ∈ H)
      have hbnd := peel_bound hmin_nat s0 u (hwalk n)
      rw [List.length_ofFn, ← hRcard] at hbnd
      have hones_eq : ones u = ((Finset.Icc 1 n).filter (· ∈ H)).card := by
        dsimp only [ones, u]
        rw [List.count_eq_length_filter]
        have haux : ∀ m : ℕ, ((List.ofFn fun i : Fin m => decide (i.val + 1 ∈ H)).filter (· == true)).length =
            ((Finset.Icc 1 m).filter (· ∈ H)).card := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [ofFn_snoc (fun t => decide (t + 1 ∈ H)) m, List.filter_append, List.length_append, ihm]
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, Finset.filter_insert]
            by_cases hm : m + 1 ∈ H
            · rw [if_pos hm, Finset.card_insert_of_notMem (by simp)]; simp [hm]
            · rw [if_neg hm]; simp [hm]
        exact haux n
      rw [hones_eq] at hbnd
      have hprop : proportion H n = (((Finset.Icc 1 n).filter (· ∈ H)).card : ℝ) / n := by
        unfold proportion; congr 1
      rw [hprop]
      have hbndR : (R.card : ℝ) * n ≤ p * (((Finset.Icc 1 n).filter (· ∈ H)).card : ℝ) +
          (R.card : ℝ) * (2 ^ W : ℕ) := by exact_mod_cast hbnd
      have hppos : (0 : ℝ) < p := by positivity
      have hnpos : (0 : ℝ) < n := by positivity
      rw [sub_le_iff_le_add]
      have h1 : (R.card : ℝ) / p ≤
          (((Finset.Icc 1 n).filter (· ∈ H)).card : ℝ) / n +
          ((R.card : ℝ) * (2 ^ W : ℕ)) / ((p : ℝ) * n) := by
        rw [div_le_iff₀ hppos]
        have h2 : ((((Finset.Icc 1 n).filter (· ∈ H)).card : ℝ) / n +
            ((R.card : ℝ) * (2 ^ W : ℕ)) / ((p : ℝ) * n)) * p =
            (p * (((Finset.Icc 1 n).filter (· ∈ H)).card : ℝ) + (R.card : ℝ) * (2 ^ W : ℕ)) / n := by
          field_simp
        rw [h2, le_div_iff₀ hnpos]
        linarith
      linarith
    have hlim : Tendsto (fun n : ℕ => (R.card : ℝ) / p - ((R.card : ℝ) * (2 ^ W : ℕ)) / ((p : ℝ) * n))
        atTop (nhds ((R.card : ℝ) / p)) := by
      have h0 : Tendsto (fun n : ℕ => ((R.card : ℝ) * (2 ^ W : ℕ)) / ((p : ℝ) * n)) atTop (nhds 0) := by
        have hden : Tendsto (fun n : ℕ => (p : ℝ) * (n : ℝ)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.div_atTop hden
      simpa using tendsto_const_nhds.sub h0
    exact le_of_tendsto_of_tendsto hlim hHx (eventually_atTop.mpr ⟨1, fun n hn => hpeel n (by omega)⟩)

end OMA.P_mo_179372

theorem OMA.solution : type_of% @OMA.S_mo_179372.main := OMA.P_mo_179372.main_proof
