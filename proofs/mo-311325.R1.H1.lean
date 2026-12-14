import OMAReductions.R_mo_311325_R1

/-!
# Proof of `OMA.R_mo_311325_R1.H1`: Krenn's conjecture for nonnegative real weights

Credit: @bigdegenenergy

We prove that for every even `n ≥ 6`, no `3`-colored bi-colored weighted graph on `n` vertices with
nonnegative real weights is monochromatic (`OMA.R_mo_311325_R1.H1`).

## Proof outline
1. From `IsMonochromatic w` and nonnegativity, each monochromatic coloring `fun _ => k` (`k : Fin 3`)
   has weight `1`, so there exists a perfect matching `σ k` whose matched edges all have nonzero
   `(k, k)`-weight; conversely, any non-constant coloring `c` admitting a perfect matching of
   nonzero weight forces `colorWeight w c ≠ 0`, a contradiction.
2. This reduces `H1` to a purely combinatorial statement (`exists_validMix`): for any three
   fixed-point-free involutions `σ 0, σ 1, σ 2` on `Fin n` (`Even n`, `6 ≤ n`), there exists a
   non-constant `c : Fin n → Fin 3` such that `∀ x, c (σ (c x) x) = c x` (so `x ↦ σ (c x) x` is a
   perfect matching monochromatic on each matched pair).
3. Taking `ρ = σ 1 * σ 0` and `x₀ = 0`, the dihedral relation `σ 0 * ρ ^ k = (ρ ^ k)⁻¹ * σ 0` plus
   fixed-point-freeness implies that the `ρ`-orbit `A` of `x₀` and `B = σ 0 '' A` are disjoint, and
   `S = A ∪ B` is invariant under both `σ 0` and `σ 1`. If `S ≠ univ`, coloring `S` by `1` and
   `Sᶜ` by `0` works.
4. Otherwise `2 * L = n`, giving an explicit cyclic relabeling `φ : Fin n ≃ Fin n` in which `σ 0`
   pairs `(2q, 2q + 1)` and `σ 1` pairs `(2q + 1, (2q + 2) mod n)`. Pulling `σ` back along `φ`, the
   third involution `μ = σ' 2` either has an opposite-parity chord `{u, v}` (splitting the cycle
   into two even arcs matched by `σ' 0` and `σ' 1`) or all chords of `μ` preserve parity, in which
   case a shortest chord `{a, b}` and `{a + 1, μ (a + 1)}` form two crossing chords of opposite
   parities (splitting `Fin n` into `4` vertices of color `2` and four even arcs matched by `σ' 0`
   and `σ' 1`, non-constant because `n ≥ 6 > 4`).
-/

namespace OMA.P_mo_311325_R1_H1

open Finset

def ValidMix {n : ℕ} (σ : Fin 3 → Equiv.Perm (Fin n)) (c : Fin n → Fin 3) : Prop :=
  (∀ x : Fin n, c (σ (c x) x) = c x) ∧ ¬ ∃ k : Fin 3, ∀ x : Fin n, c x = k

lemma validMix_pullback {n : ℕ} {σ : Fin 3 → Equiv.Perm (Fin n)} (φ : Fin n ≃ Fin n)
    {c' : Fin n → Fin 3}
    (hc' : ValidMix (fun k => φ.trans ((σ k).trans φ.symm)) c') :
    ValidMix σ (fun x => c' (φ.symm x)) := by
  refine ⟨fun x => ?_, ?_⟩
  · have h := hc'.1 (φ.symm x)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact h
  · rintro ⟨k, hk⟩
    exact hc'.2 ⟨k, fun i => by simpa using hk (φ i)⟩

lemma not_const_of_ne {n : ℕ} {c : Fin n → Fin 3} {x y : Fin n} (h : c x ≠ c y) :
    ¬ ∃ k : Fin 3, ∀ z : Fin n, c z = k := by
  rintro ⟨k, hk⟩
  exact h ((hk x).trans (hk y).symm)

lemma inner_step {n : ℕ} (hn_even : n % 2 = 0)
    {σ' : Fin 3 → Equiv.Perm (Fin n)}
    (h0 : ∀ x : Fin n, (σ' 0 x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1)
    (h1 : ∀ x : Fin n, (σ' 1 x).val =
      if x.val = 0 then n - 1
      else if x.val = n - 1 then 0
      else if x.val % 2 = 1 then x.val + 1 else x.val - 1)
    {lo hi x : Fin n} (hlo : lo.val < x.val) (hhi : x.val < hi.val)
    (hpar : lo.val % 2 ≠ hi.val % 2) :
    let k : Fin 3 := if lo.val % 2 = 0 then 1 else 0
    lo.val < (σ' k x).val ∧ (σ' k x).val < hi.val := by
  have hlo_lt : lo.val < n := lo.isLt
  have hhi_lt : hi.val < n := hi.isLt
  have hx_lt : x.val < n := x.isLt
  dsimp only
  split_ifs with hev
  · rw [h1 x]; split_ifs <;> omega
  · rw [h0 x]; split_ifs <;> omega

lemma outer_step {n : ℕ} (hn_even : n % 2 = 0)
    {σ' : Fin 3 → Equiv.Perm (Fin n)}
    (h0 : ∀ x : Fin n, (σ' 0 x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1)
    (h1 : ∀ x : Fin n, (σ' 1 x).val =
      if x.val = 0 then n - 1
      else if x.val = n - 1 then 0
      else if x.val % 2 = 1 then x.val + 1 else x.val - 1)
    {lo hi x : Fin n} (hlohi : lo.val < hi.val)
    (hpar : lo.val % 2 ≠ hi.val % 2)
    (hout : x.val < lo.val ∨ hi.val < x.val) :
    let k : Fin 3 := if lo.val % 2 = 0 then 0 else 1
    (σ' k x).val < lo.val ∨ hi.val < (σ' k x).val := by
  have hlo_lt : lo.val < n := lo.isLt
  have hhi_lt : hi.val < n := hi.isLt
  have hx_lt : x.val < n := x.isLt
  dsimp only
  split_ifs with hev
  · rw [h0 x]; split_ifs <;> omega
  · rw [h1 x]; split_ifs <;> omega

lemma validMix_of_opp_chord {n : ℕ} (hn_even : n % 2 = 0) (hn6 : 6 ≤ n)
    {σ' : Fin 3 → Equiv.Perm (Fin n)}
    (hσ2 : ∀ x : Fin n, σ' 2 x ≠ x ∧ σ' 2 (σ' 2 x) = x)
    (h0 : ∀ x : Fin n, (σ' 0 x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1)
    (h1 : ∀ x : Fin n, (σ' 1 x).val =
      if x.val = 0 then n - 1
      else if x.val = n - 1 then 0
      else if x.val % 2 = 1 then x.val + 1 else x.val - 1)
    {u : Fin n} (hu : u < σ' 2 u) (hpar : u.val % 2 ≠ (σ' 2 u).val % 2) :
    ∃ c : Fin n → Fin 3, ValidMix σ' c := by
  let v := σ' 2 u
  let c_in : Fin 3 := if u.val % 2 = 0 then 1 else 0
  let c_out : Fin 3 := if u.val % 2 = 0 then 0 else 1
  let c : Fin n → Fin 3 := fun x =>
    if x = u ∨ x = v then 2
    else if u.val < x.val ∧ x.val < v.val then c_in
    else c_out
  have hc_def : ∀ z : Fin n, c z =
      if z = u ∨ z = v then 2
      else if u.val < z.val ∧ z.val < v.val then c_in
      else c_out := fun _ => rfl
  refine ⟨c, fun x => ?_, ?_⟩
  · by_cases hxuv : x = u ∨ x = v
    · have hcx : c x = 2 := by rw [hc_def, if_pos hxuv]
      rw [hcx, hc_def]
      rcases hxuv with rfl | rfl
      · rw [if_pos (Or.inr rfl)]
      · rw [if_pos (Or.inl (hσ2 u).2)]
    · by_cases hxin : u.val < x.val ∧ x.val < v.val
      · have hcx : c x = c_in := by rw [hc_def, if_neg hxuv, if_pos hxin]
        rw [hcx, hc_def]
        have hy := inner_step hn_even h0 h1 hxin.1 hxin.2 hpar
        change u.val < (σ' c_in x).val ∧ (σ' c_in x).val < v.val at hy
        have hne : ¬ (σ' c_in x = u ∨ σ' c_in x = v) := by
          rintro (h | h) <;> rw [h] at hy <;> omega
        rw [if_neg hne, if_pos hy]
      · have hcx : c x = c_out := by rw [hc_def, if_neg hxuv, if_neg hxin]
        rw [hcx, hc_def]
        have hxout : x.val < u.val ∨ v.val < x.val := by
          have hxu : x.val ≠ u.val := fun h => hxuv (Or.inl (Fin.ext h))
          have hxv : x.val ≠ v.val := fun h => hxuv (Or.inr (Fin.ext h))
          omega
        have hy := outer_step hn_even h0 h1 hu hpar hxout
        change (σ' c_out x).val < u.val ∨ v.val < (σ' c_out x).val at hy
        have hne : ¬ (σ' c_out x = u ∨ σ' c_out x = v) := by
          rintro (h | h) <;> rw [h] at hy <;> omega
        have hnin : ¬ (u.val < (σ' c_out x).val ∧ (σ' c_out x).val < v.val) := by omega
        rw [if_neg hne, if_neg hnin]
  · have hcard : ({u, v} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
      have hle : ({u, v} : Finset (Fin n)).card ≤ 2 := card_le_two
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_insert, mem_singleton] at hz
    refine not_const_of_ne (x := u) (y := z) ?_
    have hcu : c u = 2 := if_pos (Or.inl rfl)
    rw [hcu]
    dsimp only [c, c_in, c_out]
    rw [if_neg hz]
    split_ifs <;> decide

lemma validMix_of_crossing_chords {n : ℕ} (hn_even : n % 2 = 0) (hn6 : 6 ≤ n)
    {σ' : Fin 3 → Equiv.Perm (Fin n)}
    (h0 : ∀ x : Fin n, (σ' 0 x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1)
    (h1 : ∀ x : Fin n, (σ' 1 x).val =
      if x.val = 0 then n - 1
      else if x.val = n - 1 then 0
      else if x.val % 2 = 1 then x.val + 1 else x.val - 1)
    {p q r s : Fin n}
    (hpq : p.val < q.val) (hqr : q.val < r.val) (hrs : r.val < s.val)
    (hmp : σ' 2 p = r) (hmr : σ' 2 r = p) (hmq : σ' 2 q = s) (hms : σ' 2 s = q)
    (hpr_par : p.val % 2 = r.val % 2) (hqs_par : q.val % 2 = s.val % 2)
    (hpq_par : p.val % 2 ≠ q.val % 2) :
    ∃ c : Fin n → Fin 3, ValidMix σ' c := by
  let c_pq : Fin 3 := if p.val % 2 = 0 then 1 else 0
  let c_qr : Fin 3 := if q.val % 2 = 0 then 1 else 0
  let c_rs : Fin 3 := if r.val % 2 = 0 then 1 else 0
  let c_out : Fin 3 := if p.val % 2 = 0 then 0 else 1
  let c : Fin n → Fin 3 := fun x =>
    if x = p ∨ x = q ∨ x = r ∨ x = s then 2
    else if p.val < x.val ∧ x.val < q.val then c_pq
    else if q.val < x.val ∧ x.val < r.val then c_qr
    else if r.val < x.val ∧ x.val < s.val then c_rs
    else c_out
  have hc_def : ∀ z : Fin n, c z =
      if z = p ∨ z = q ∨ z = r ∨ z = s then 2
      else if p.val < z.val ∧ z.val < q.val then c_pq
      else if q.val < z.val ∧ z.val < r.val then c_qr
      else if r.val < z.val ∧ z.val < s.val then c_rs
      else c_out := fun _ => rfl
  refine ⟨c, fun x => ?_, ?_⟩
  · by_cases hx4 : x = p ∨ x = q ∨ x = r ∨ x = s
    · have hcx : c x = 2 := by rw [hc_def, if_pos hx4]
      rw [hcx, hc_def]
      rcases hx4 with rfl | rfl | rfl | rfl
      · rw [hmp, if_pos (Or.inr (Or.inr (Or.inl rfl)))]
      · rw [hmq, if_pos (Or.inr (Or.inr (Or.inr rfl)))]
      · rw [hmr, if_pos (Or.inl rfl)]
      · rw [hms, if_pos (Or.inr (Or.inl rfl))]
    · by_cases hxpq : p.val < x.val ∧ x.val < q.val
      · have hcx : c x = c_pq := by rw [hc_def, if_neg hx4, if_pos hxpq]
        rw [hcx, hc_def]
        have hy := inner_step hn_even h0 h1 hxpq.1 hxpq.2 hpq_par
        change p.val < (σ' c_pq x).val ∧ (σ' c_pq x).val < q.val at hy
        have hne : ¬ (σ' c_pq x = p ∨ σ' c_pq x = q ∨ σ' c_pq x = r ∨ σ' c_pq x = s) := by
          rintro (h | h | h | h) <;> rw [h] at hy <;> omega
        rw [if_neg hne, if_pos hy]
      · by_cases hxqr : q.val < x.val ∧ x.val < r.val
        · have hcx : c x = c_qr := by rw [hc_def, if_neg hx4, if_neg hxpq, if_pos hxqr]
          rw [hcx, hc_def]
          have hqr_par : q.val % 2 ≠ r.val % 2 := by omega
          have hy := inner_step hn_even h0 h1 hxqr.1 hxqr.2 hqr_par
          change q.val < (σ' c_qr x).val ∧ (σ' c_qr x).val < r.val at hy
          have hne : ¬ (σ' c_qr x = p ∨ σ' c_qr x = q ∨ σ' c_qr x = r ∨ σ' c_qr x = s) := by
            rintro (h | h | h | h) <;> rw [h] at hy <;> omega
          have hnpq : ¬ (p.val < (σ' c_qr x).val ∧ (σ' c_qr x).val < q.val) := by omega
          rw [if_neg hne, if_neg hnpq, if_pos hy]
        · by_cases hxrs : r.val < x.val ∧ x.val < s.val
          · have hcx : c x = c_rs := by
              rw [hc_def, if_neg hx4, if_neg hxpq, if_neg hxqr, if_pos hxrs]
            rw [hcx, hc_def]
            have hrs_par : r.val % 2 ≠ s.val % 2 := by omega
            have hy := inner_step hn_even h0 h1 hxrs.1 hxrs.2 hrs_par
            change r.val < (σ' c_rs x).val ∧ (σ' c_rs x).val < s.val at hy
            have hne : ¬ (σ' c_rs x = p ∨ σ' c_rs x = q ∨ σ' c_rs x = r ∨ σ' c_rs x = s) := by
              rintro (h | h | h | h) <;> rw [h] at hy <;> omega
            have hnpq : ¬ (p.val < (σ' c_rs x).val ∧ (σ' c_rs x).val < q.val) := by omega
            have hnqr : ¬ (q.val < (σ' c_rs x).val ∧ (σ' c_rs x).val < r.val) := by omega
            rw [if_neg hne, if_neg hnpq, if_neg hnqr, if_pos hy]
          · have hcx : c x = c_out := by
              rw [hc_def, if_neg hx4, if_neg hxpq, if_neg hxqr, if_neg hxrs]
            rw [hcx, hc_def]
            have hps : p.val < s.val := by omega
            have hps_par : p.val % 2 ≠ s.val % 2 := by omega
            have hxout : x.val < p.val ∨ s.val < x.val := by
              have hxp : x.val ≠ p.val := fun h => hx4 (Or.inl (Fin.ext h))
              have hxq : x.val ≠ q.val := fun h => hx4 (Or.inr (Or.inl (Fin.ext h)))
              have hxr : x.val ≠ r.val := fun h => hx4 (Or.inr (Or.inr (Or.inl (Fin.ext h))))
              have hxs : x.val ≠ s.val := fun h => hx4 (Or.inr (Or.inr (Or.inr (Fin.ext h))))
              omega
            have hy := outer_step hn_even h0 h1 hps hps_par hxout
            change (σ' c_out x).val < p.val ∨ s.val < (σ' c_out x).val at hy
            have hne : ¬ (σ' c_out x = p ∨ σ' c_out x = q ∨ σ' c_out x = r ∨ σ' c_out x = s) := by
              rintro (h | h | h | h) <;> rw [h] at hy <;> omega
            have hnpq : ¬ (p.val < (σ' c_out x).val ∧ (σ' c_out x).val < q.val) := by omega
            have hnqr : ¬ (q.val < (σ' c_out x).val ∧ (σ' c_out x).val < r.val) := by omega
            have hnrs : ¬ (r.val < (σ' c_out x).val ∧ (σ' c_out x).val < s.val) := by omega
            rw [if_neg hne, if_neg hnpq, if_neg hnqr, if_neg hnrs]
  · have hcard : ({p, q, r, s} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
      have h12 : ({p, q, r, s} : Finset (Fin n)).card ≤ ({q, r, s} : Finset (Fin n)).card + 1 :=
        card_insert_le _ _
      have h23 : ({q, r, s} : Finset (Fin n)).card ≤ ({r, s} : Finset (Fin n)).card + 1 :=
        card_insert_le _ _
      have h34 : ({r, s} : Finset (Fin n)).card ≤ 2 := card_le_two
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_insert, mem_singleton] at hz
    refine not_const_of_ne (x := p) (y := z) ?_
    have hcp : c p = 2 := if_pos (Or.inl rfl)
    rw [hcp]
    dsimp only [c, c_pq, c_qr, c_rs, c_out]
    rw [if_neg hz]
    split_ifs <;> decide

lemma validMix_standard_cycle {n : ℕ} (hn_even : n % 2 = 0) (hn6 : 6 ≤ n)
    {σ' : Fin 3 → Equiv.Perm (Fin n)}
    (hσ2 : ∀ x : Fin n, σ' 2 x ≠ x ∧ σ' 2 (σ' 2 x) = x)
    (h0 : ∀ x : Fin n, (σ' 0 x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1)
    (h1 : ∀ x : Fin n, (σ' 1 x).val =
      if x.val = 0 then n - 1
      else if x.val = n - 1 then 0
      else if x.val % 2 = 1 then x.val + 1 else x.val - 1) :
    ∃ c : Fin n → Fin 3, ValidMix σ' c := by
  by_cases hopp : ∃ u : Fin n, u < σ' 2 u ∧ u.val % 2 ≠ (σ' 2 u).val % 2
  · obtain ⟨u, hu, hpar⟩ := hopp
    exact validMix_of_opp_chord hn_even hn6 hσ2 h0 h1 hu hpar
  · have hsame : ∀ x : Fin n, (σ' 2 x).val % 2 = x.val % 2 := by
      intro x
      rcases lt_or_gt_of_ne (hσ2 x).1.symm with hlt | hgt
      · by_contra hpar
        exact hopp ⟨x, hlt, Ne.symm hpar⟩
      · by_contra hpar
        exact hopp ⟨σ' 2 x, by rwa [(hσ2 x).2], by rwa [(hσ2 x).2]⟩
    let U := univ.filter (fun x : Fin n => x < σ' 2 x)
    have hU_ne : U.Nonempty := by
      let x₀ : Fin n := ⟨0, by omega⟩
      refine ⟨x₀, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hne : (σ' 2 x₀).val ≠ 0 := fun h => (hσ2 x₀).1 (Fin.ext h)
      exact Nat.pos_of_ne_zero hne
    obtain ⟨a, haU, hmin⟩ := exists_min_image U (fun x => (σ' 2 x).val - x.val) hU_ne
    have ha_lt : a < σ' 2 a := (mem_filter.mp haU).2
    let b := σ' 2 a
    have hab_lt : a.val < b.val := ha_lt
    have hab_par : a.val % 2 = b.val % 2 := (hsame a).symm
    have hb_lt_n : b.val < n := b.isLt
    let u : Fin n := ⟨a.val + 1, by omega⟩
    let v := σ' 2 u
    have huv_ne : v ≠ u := (hσ2 u).1
    have hv_par : v.val % 2 = u.val % 2 := hsame u
    have hv_out : v.val < a.val ∨ b.val < v.val := by
      by_contra! h_in
      have hv_gt_a : a.val < v.val := by
        change v.val % 2 = (a.val + 1) % 2 at hv_par
        omega
      have hv_lt_b : v.val < b.val := by
        change v.val % 2 = (a.val + 1) % 2 at hv_par
        omega
      rcases lt_or_gt_of_ne huv_ne.symm with huv | hvu
      · have huU : u ∈ U := mem_filter.mpr ⟨mem_univ _, huv⟩
        have hm := hmin u huU
        change b.val - a.val ≤ v.val - (a.val + 1) at hm
        omega
      · have hvU : v ∈ U := mem_filter.mpr ⟨mem_univ _, by rwa [show σ' 2 v = u from (hσ2 u).2]⟩
        have hm := hmin v hvU
        rw [show σ' 2 v = u from (hσ2 u).2] at hm
        change b.val - a.val ≤ (a.val + 1) - v.val at hm
        omega
    rcases hv_out with hva | hbv
    · refine validMix_of_crossing_chords hn_even hn6 h0 h1
        (p := v) (q := a) (r := u) (s := b) hva (by change a.val < a.val + 1; omega)
        (by change a.val + 1 < b.val; omega) (hσ2 u).2 rfl rfl (hσ2 a).2
        hv_par hab_par ?_
      change v.val % 2 = (a.val + 1) % 2 at hv_par
      omega
    · refine validMix_of_crossing_chords hn_even hn6 h0 h1
        (p := a) (q := u) (r := b) (s := v) (by change a.val < a.val + 1; omega)
        (by change a.val + 1 < b.val; omega) hbv rfl (hσ2 a).2 rfl (hσ2 u).2
        hab_par hv_par.symm ?_
      change a.val % 2 ≠ (a.val + 1) % 2
      omega

lemma dihedral_conj_pow {α : Type*} {σ₀ σ₁ : Equiv.Perm α}
    (h0 : ∀ x, σ₀ (σ₀ x) = x) (h1 : ∀ x, σ₁ (σ₁ x) = x) (k : ℕ) :
    σ₀ * (σ₁ * σ₀) ^ k = ((σ₁ * σ₀) ^ k)⁻¹ * σ₀ := by
  have hinv : (σ₁ * σ₀)⁻¹ = σ₀ * σ₁ := by
    apply inv_eq_of_mul_eq_one_right
    ext x
    simp [h0, h1]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : σ₀ * (σ₁ * σ₀) = (σ₁ * σ₀)⁻¹ * σ₀ := by rw [hinv, mul_assoc]
    calc σ₀ * (σ₁ * σ₀) ^ (k + 1)
        = (σ₀ * (σ₁ * σ₀)) * (σ₁ * σ₀) ^ k := by rw [pow_succ', ← mul_assoc]
      _ = (σ₁ * σ₀)⁻¹ * (σ₀ * (σ₁ * σ₀) ^ k) := by rw [hstep, mul_assoc]
      _ = ((σ₁ * σ₀)⁻¹ * ((σ₁ * σ₀) ^ k)⁻¹) * σ₀ := by rw [ih, ← mul_assoc]
      _ = ((σ₁ * σ₀) ^ k * (σ₁ * σ₀))⁻¹ * σ₀ := by rw [← mul_inv_rev]
      _ = ((σ₁ * σ₀) ^ (k + 1))⁻¹ * σ₀ := by rw [← pow_succ]

lemma orbit_disjoint_of_fpf {n : ℕ} {σ₀ σ₁ : Equiv.Perm (Fin n)}
    (h0 : ∀ x, σ₀ x ≠ x ∧ σ₀ (σ₀ x) = x)
    (h1 : ∀ x, σ₁ x ≠ x ∧ σ₁ (σ₁ x) = x)
    (x₀ : Fin n) (i j : ℕ) :
    ((σ₁ * σ₀) ^ i) x₀ ≠ σ₀ (((σ₁ * σ₀) ^ j) x₀) := by
  let ρ := σ₁ * σ₀
  intro heq
  have hconj := dihedral_conj_pow (fun x => (h0 x).2) (fun x => (h1 x).2) j
  have heq' : (ρ ^ i) x₀ = ((ρ ^ j)⁻¹ * σ₀) x₀ := by
    rw [← hconj]
    exact heq
  have hm : (ρ ^ (j + i)) x₀ = σ₀ x₀ := by
    calc (ρ ^ (j + i)) x₀
        = (ρ ^ j) ((ρ ^ i) x₀) := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = (ρ ^ j) (((ρ ^ j)⁻¹ * σ₀) x₀) := by rw [heq']
      _ = σ₀ x₀ := by simp
  let m := j + i
  change (ρ ^ m) x₀ = σ₀ x₀ at hm
  by_cases hmev : m % 2 = 0
  · let q := m / 2
    have hmq : m = q + q := by omega
    let z := (ρ ^ q) x₀
    have hfix : σ₀ z = z := by
      have hc := dihedral_conj_pow (fun x => (h0 x).2) (fun x => (h1 x).2) q
      calc σ₀ z
          = (σ₀ * ρ ^ q) x₀ := rfl
        _ = ((ρ ^ q)⁻¹ * σ₀) x₀ := by rw [hc]
        _ = (ρ ^ q)⁻¹ (σ₀ x₀) := rfl
        _ = (ρ ^ q)⁻¹ ((ρ ^ (q + q)) x₀) := by rw [← hmq, hm]
        _ = z := by rw [pow_add, ← Equiv.Perm.mul_apply, inv_mul_cancel_left]
    exact (h0 z).1 hfix
  · let q := m / 2
    have hmq : m = (q + 1) + q := by omega
    let w := (ρ ^ q) x₀
    let z := σ₀ w
    have hstep1 : σ₁ z = (ρ ^ (q + 1)) x₀ := by
      calc σ₁ z
          = (ρ * ρ ^ q) x₀ := rfl
        _ = (ρ ^ (q + 1)) x₀ := by rw [← pow_succ']
    have hstep2 : σ₀ (σ₁ z) = w := by
      have hc := dihedral_conj_pow (fun x => (h0 x).2) (fun x => (h1 x).2) (q + 1)
      calc σ₀ (σ₁ z)
          = (σ₀ * ρ ^ (q + 1)) x₀ := by rw [hstep1]; rfl
        _ = ((ρ ^ (q + 1))⁻¹ * σ₀) x₀ := by rw [hc]
        _ = (ρ ^ (q + 1))⁻¹ (σ₀ x₀) := rfl
        _ = (ρ ^ (q + 1))⁻¹ ((ρ ^ ((q + 1) + q)) x₀) := by rw [← hmq, hm]
        _ = w := by rw [pow_add ρ (q + 1) q, ← Equiv.Perm.mul_apply, inv_mul_cancel_left]
    have hfix : σ₁ z = z := by
      calc σ₁ z = σ₀ (σ₀ (σ₁ z)) := ((h0 _).2).symm
        _ = σ₀ w := by rw [hstep2]
        _ = z := rfl
    exact (h1 z).1 hfix

lemma exists_validMix {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
    {σ : Fin 3 → Equiv.Perm (Fin n)}
    (hσ : ∀ k : Fin 3, ∀ x : Fin n, σ k x ≠ x ∧ σ k (σ k x) = x) :
    ∃ c : Fin n → Fin 3, ValidMix σ c := by
  have hn_mod : n % 2 = 0 := Nat.even_iff.mp hn_even
  let σ₀ := σ 0
  let σ₁ := σ 1
  let ρ := σ₁ * σ₀
  let x₀ : Fin n := ⟨0, by omega⟩
  have hex_per : ∃ L : ℕ, 0 < L ∧ (ρ ^ L) x₀ = x₀ := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (ρ ^ k) x₀)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
    refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have hj : j = i + (j - i) := (Nat.add_sub_of_le hlt.le).symm
    have hmul : (ρ ^ i) ((ρ ^ (j - i)) x₀) = (ρ ^ i) x₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hj, heq]
    exact (ρ ^ i).injective hmul
  classical
  let L := Nat.find hex_per
  have hL_spec := Nat.find_spec hex_per
  have hL_pos : 0 < L := hL_spec.1
  have hL_eq : (ρ ^ L) x₀ = x₀ := hL_spec.2
  have hL_inj : ∀ q₁ q₂ : ℕ, q₁ < L → q₂ < L → (ρ ^ q₁) x₀ = (ρ ^ q₂) x₀ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ heq
    by_contra hne
    wlog hlt : q₁ < q₂ generalizing q₁ q₂
    · exact this q₂ q₁ hq₂ hq₁ heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hsub_lt : q₂ - q₁ < L := by omega
    have hsub_pos : 0 < q₂ - q₁ := by omega
    have hsub_eq : (ρ ^ (q₂ - q₁)) x₀ = x₀ := by
      have hq₂_eq : q₂ = q₁ + (q₂ - q₁) := (Nat.add_sub_of_le hlt.le).symm
      have hmul : (ρ ^ q₁) ((ρ ^ (q₂ - q₁)) x₀) = (ρ ^ q₁) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, ← hq₂_eq, heq]
      exact (ρ ^ q₁).injective hmul
    exact Nat.find_min hex_per hsub_lt ⟨hsub_pos, hsub_eq⟩
  let A := (range L).image (fun q => (ρ ^ q) x₀)
  let B := (range L).image (fun q => σ₀ ((ρ ^ q) x₀))
  let S := A ∪ B
  have hS_σ₀ : ∀ y ∈ S, σ₀ y ∈ S := by
    intro y hy
    simp only [S, A, B, mem_union, mem_image, mem_range] at hy ⊢
    rcases hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
    · rw [(hσ 0 _).2]
      exact Or.inl ⟨q, hq, rfl⟩
  have hS_σ₁ : ∀ y ∈ S, σ₁ y ∈ S := by
    intro y hy
    simp only [S, A, B, mem_union, mem_image, mem_range] at hy ⊢
    rcases hy with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · by_cases hq0 : q = 0
      · subst hq0
        refine Or.inr ⟨L - 1, by omega, ?_⟩
        have hstep : σ₁ (σ₀ ((ρ ^ (L - 1)) x₀)) = (ρ ^ 0) x₀ := by
          calc σ₁ (σ₀ ((ρ ^ (L - 1)) x₀))
              = (ρ * ρ ^ (L - 1)) x₀ := rfl
            _ = (ρ ^ (L - 1 + 1)) x₀ := by rw [← pow_succ']
            _ = (ρ ^ L) x₀ := by rw [Nat.sub_add_cancel hL_pos]
            _ = (ρ ^ 0) x₀ := by simpa using hL_eq
        exact ((hσ 1 _).2).symm.trans (congrArg σ₁ hstep)
      · refine Or.inr ⟨q - 1, by omega, ?_⟩
        have hstep : σ₁ (σ₀ ((ρ ^ (q - 1)) x₀)) = (ρ ^ q) x₀ := by
          calc σ₁ (σ₀ ((ρ ^ (q - 1)) x₀))
              = (ρ * ρ ^ (q - 1)) x₀ := rfl
            _ = (ρ ^ (q - 1 + 1)) x₀ := by rw [← pow_succ']
            _ = (ρ ^ q) x₀ := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)]
        exact ((hσ 1 _).2).symm.trans (congrArg σ₁ hstep)
    · by_cases hqL : q + 1 = L
      · refine Or.inl ⟨0, hL_pos, ?_⟩
        exact (calc σ₁ (σ₀ ((ρ ^ q) x₀))
            = (ρ * ρ ^ q) x₀ := rfl
          _ = (ρ ^ (q + 1)) x₀ := by rw [← pow_succ']
          _ = (ρ ^ L) x₀ := by rw [hqL]
          _ = (ρ ^ 0) x₀ := by simpa using hL_eq).symm
      · refine Or.inl ⟨q + 1, by omega, ?_⟩
        exact (calc σ₁ (σ₀ ((ρ ^ q) x₀))
            = (ρ * ρ ^ q) x₀ := rfl
          _ = (ρ ^ (q + 1)) x₀ := by rw [← pow_succ']).symm
  by_cases hS_univ : S = univ
  · have hA_card : A.card = L := by
      rw [card_image_of_injOn]
      · exact card_range L
      · intro q₁ hq₁ q₂ hq₂ heq
        exact hL_inj q₁ q₂ (mem_range.mp hq₁) (mem_range.mp hq₂) heq
    have hB_card : B.card = L := by
      rw [card_image_of_injOn]
      · exact card_range L
      · intro q₁ hq₁ q₂ hq₂ heq
        exact hL_inj q₁ q₂ (mem_range.mp hq₁) (mem_range.mp hq₂) (σ₀.injective heq)
    have hdisj : Disjoint A B := by
      rw [disjoint_left]
      intro y hyA hyB
      simp only [A, B, mem_image, mem_range] at hyA hyB
      obtain ⟨i, _, rfl⟩ := hyA
      obtain ⟨j, _, heq⟩ := hyB
      exact orbit_disjoint_of_fpf (hσ 0) (hσ 1) x₀ i j heq.symm
    have h2L : 2 * L = n := by
      have hc : S.card = n := by rw [hS_univ, card_univ, Fintype.card_fin]
      rw [← hc, card_union_of_disjoint hdisj, hA_card, hB_card]
      omega
    let φ_fun : Fin n → Fin n := fun k =>
      if k.val % 2 = 0 then (ρ ^ (k.val / 2)) x₀ else σ₀ ((ρ ^ (k.val / 2)) x₀)
    have hφ_inj : Function.Injective φ_fun := by
      intro k₁ k₂ heq
      have hk₁ : k₁.val / 2 < L := by omega
      have hk₂ : k₂.val / 2 < L := by omega
      dsimp only [φ_fun] at heq
      split_ifs at heq with h₁ h₂ h₂
      · have hq := hL_inj _ _ hk₁ hk₂ heq
        exact Fin.ext (by omega)
      · exact False.elim (orbit_disjoint_of_fpf (hσ 0) (hσ 1) x₀ _ _ heq)
      · exact False.elim (orbit_disjoint_of_fpf (hσ 0) (hσ 1) x₀ _ _ heq.symm)
      · have hq := hL_inj _ _ hk₁ hk₂ (σ₀.injective heq)
        exact Fin.ext (by omega)
    let φ : Fin n ≃ Fin n :=
      Equiv.ofBijective φ_fun ⟨hφ_inj, Finite.injective_iff_surjective.mp hφ_inj⟩
    have hφ_apply : ∀ k : Fin n, φ k =
        if k.val % 2 = 0 then (ρ ^ (k.val / 2)) x₀ else σ₀ ((ρ ^ (k.val / 2)) x₀) :=
      fun _ => rfl
    let σ' : Fin 3 → Equiv.Perm (Fin n) := fun k => φ.trans ((σ k).trans φ.symm)
    have hσ'2 : ∀ x : Fin n, σ' 2 x ≠ x ∧ σ' 2 (σ' 2 x) = x := by
      intro x
      refine ⟨fun h => ?_, ?_⟩
      · have h' := congrArg φ h
        simp only [σ', Equiv.trans_apply, Equiv.apply_symm_apply] at h'
        exact (hσ 2 (φ x)).1 h'
      · simp [σ', (hσ 2 (φ x)).2]
    have h0' : ∀ x : Fin n, (σ' 0 x).val = if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
      intro x
      have hx_lt : x.val < n := x.isLt
      by_cases hev : x.val % 2 = 0
      · let y : Fin n := ⟨x.val + 1, by omega⟩
        suffices h : σ' 0 x = y by rw [h, if_pos hev]
        apply φ.injective
        simp only [σ', Equiv.trans_apply, Equiv.apply_symm_apply]
        rw [hφ_apply x, hφ_apply y, if_pos hev, if_neg (by change (x.val + 1) % 2 ≠ 0; omega)]
        have hdiv : (x.val + 1) / 2 = x.val / 2 := by omega
        change σ₀ ((ρ ^ (x.val / 2)) x₀) = σ₀ ((ρ ^ ((x.val + 1) / 2)) x₀)
        rw [hdiv]
      · let y : Fin n := ⟨x.val - 1, by omega⟩
        suffices h : σ' 0 x = y by rw [h, if_neg hev]
        apply φ.injective
        simp only [σ', Equiv.trans_apply, Equiv.apply_symm_apply]
        rw [hφ_apply x, hφ_apply y, if_neg hev, if_pos (by change (x.val - 1) % 2 = 0; omega)]
        have hdiv : (x.val - 1) / 2 = x.val / 2 := by omega
        change σ₀ (σ₀ ((ρ ^ (x.val / 2)) x₀)) = (ρ ^ ((x.val - 1) / 2)) x₀
        rw [(hσ 0 _).2, hdiv]
    have h1_odd : ∀ x : Fin n, x.val % 2 = 1 →
        σ 1 (φ x) = φ (if h : x.val = n - 1 then ⟨0, by omega⟩ else ⟨x.val + 1, by omega⟩) := by
      intro x hodd
      have hx_lt : x.val < n := x.isLt
      rw [hφ_apply x, if_neg (by omega)]
      split_ifs with hlast
      · rw [hφ_apply]
        simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, Equiv.Perm.one_apply]
        have hdiv : x.val / 2 + 1 = L := by omega
        calc σ₁ (σ₀ ((ρ ^ (x.val / 2)) x₀))
            = (ρ * ρ ^ (x.val / 2)) x₀ := rfl
          _ = (ρ ^ (x.val / 2 + 1)) x₀ := by rw [← pow_succ']
          _ = (ρ ^ L) x₀ := by rw [hdiv]
          _ = x₀ := hL_eq
      · rw [hφ_apply]
        have hev' : (x.val + 1) % 2 = 0 := by omega
        have hdiv : (x.val + 1) / 2 = x.val / 2 + 1 := by omega
        simp only [hev', ↓reduceIte, hdiv]
        calc σ₁ (σ₀ ((ρ ^ (x.val / 2)) x₀))
            = (ρ * ρ ^ (x.val / 2)) x₀ := rfl
          _ = (ρ ^ (x.val / 2 + 1)) x₀ := by rw [← pow_succ']
    have h1' : ∀ x : Fin n, (σ' 1 x).val =
        if x.val = 0 then n - 1
        else if x.val = n - 1 then 0
        else if x.val % 2 = 1 then x.val + 1 else x.val - 1 := by
      intro x
      have hx_lt : x.val < n := x.isLt
      by_cases hx0 : x.val = 0
      · let y : Fin n := ⟨n - 1, by omega⟩
        suffices h : σ' 1 x = y by rw [h, if_pos hx0]
        apply φ.injective
        simp only [σ', Equiv.trans_apply, Equiv.apply_symm_apply]
        have hy := h1_odd y (by change (n - 1) % 2 = 1; omega)
        rw [dif_pos rfl] at hy
        have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
        rw [hx_eq, ← hy, (hσ 1 _).2]
      · by_cases hxn : x.val = n - 1
        · let y : Fin n := ⟨0, by omega⟩
          suffices h : σ' 1 x = y by rw [h, if_neg hx0, if_pos hxn]
          apply φ.injective
          simp only [σ', Equiv.trans_apply, Equiv.apply_symm_apply]
          have hx_odd := h1_odd x (by omega)
          rwa [dif_pos hxn] at hx_odd
        · by_cases hodd : x.val % 2 = 1
          · let y : Fin n := ⟨x.val + 1, by omega⟩
            suffices h : σ' 1 x = y by rw [h, if_neg hx0, if_neg hxn, if_pos hodd]
            apply φ.injective
            simp only [σ', Equiv.trans_apply, Equiv.apply_symm_apply]
            have hx_odd := h1_odd x hodd
            rwa [dif_neg hxn] at hx_odd
          · let y : Fin n := ⟨x.val - 1, by omega⟩
            suffices h : σ' 1 x = y by rw [h, if_neg hx0, if_neg hxn, if_neg hodd]
            apply φ.injective
            simp only [σ', Equiv.trans_apply, Equiv.apply_symm_apply]
            have hy_odd := h1_odd y (by change (x.val - 1) % 2 = 1; omega)
            rw [dif_neg (by change x.val - 1 ≠ n - 1; omega)] at hy_odd
            have hy_val : y.val = x.val - 1 := rfl
            have hy_eq : (⟨y.val + 1, by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
            rw [hy_eq] at hy_odd
            rw [← hy_odd, (hσ 1 _).2]
    obtain ⟨c', hc'⟩ := validMix_standard_cycle hn_mod hn6 hσ'2 h0' h1'
    exact ⟨_, validMix_pullback φ hc'⟩
  · have hS_lt : S.card < (univ : Finset (Fin n)).card :=
      card_lt_card (ssubset_univ_iff.mpr hS_univ)
    obtain ⟨y₀, _, hy₀⟩ := exists_mem_notMem_of_card_lt_card hS_lt
    have hx₀S : x₀ ∈ S := mem_union_left B (mem_image.mpr ⟨0, mem_range.mpr hL_pos, rfl⟩)
    let c : Fin n → Fin 3 := fun x => if x ∈ S then 1 else 0
    refine ⟨c, fun x => ?_, ?_⟩
    · dsimp only [c]
      by_cases hxS : x ∈ S
      · rw [if_pos hxS, if_pos (hS_σ₁ x hxS)]
      · have hnS : σ₀ x ∉ S := by
          intro h
          have h' := hS_σ₀ (σ₀ x) h
          rw [(hσ 0 x).2] at h'
          exact hxS h'
        rw [if_neg hxS, if_neg hnS]
    · refine not_const_of_ne (x := x₀) (y := y₀) ?_
      dsimp only [c]
      rw [if_pos hx₀S, if_neg hy₀]
      decide

lemma sum_ne_zero_of_exists_ne_zero {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℂ)
    (hf : ∀ x ∈ s, (f x).im = 0 ∧ 0 ≤ (f x).re)
    {x₀ : α} (hx₀ : x₀ ∈ s) (hne : f x₀ ≠ 0) :
    ∑ x ∈ s, f x ≠ 0 := by
  have hx₀' := hf x₀ hx₀
  have hre_pos : 0 < (f x₀).re := by
    refine lt_of_le_of_ne hx₀'.2 fun h => hne ?_
    apply Complex.ext
    · exact h.symm
    · exact hx₀'.1
  have hrest := OMA.R_mo_311325_R1.sum_im_zero_re_nonneg (s.erase x₀) f
    (fun x hx => hf x (mem_of_mem_erase hx))
  rw [← add_sum_erase s f hx₀]
  intro hsum0
  have hre0 : (f x₀ + ∑ x ∈ s.erase x₀, f x).re = 0 := by rw [hsum0, Complex.zero_re]
  rw [Complex.add_re] at hre0
  linarith [hrest.2]

end OMA.P_mo_311325_R1_H1

theorem OMA.solution : OMA.R_mo_311325_R1.H1 := by
  intro n hn_even hn6 ⟨w, hw_nn, hw_mono⟩
  have hex_pm : ∀ k : Fin 3, ∃ σ ∈ OMA.S_mo_311325.perfectMatchings n,
      ∀ i : Fin n, i < σ i → w i (σ i) k k ≠ 0 := by
    intro k
    have hcw : OMA.S_mo_311325.colorWeight w (fun _ => k) = 1 := by
      rw [hw_mono (fun _ => k), if_pos ⟨k, fun _ => rfl⟩]
    have hne : OMA.S_mo_311325.colorWeight w (fun _ => k) ≠ 0 := by
      rw [hcw]
      exact one_ne_zero
    obtain ⟨σ, hσ_mem, hprod_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨σ, hσ_mem, fun i hi => ?_⟩
    exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  let σ : Fin 3 → Equiv.Perm (Fin n) := fun k => Classical.choose (hex_pm k)
  have hσ_mem : ∀ k : Fin 3, σ k ∈ OMA.S_mo_311325.perfectMatchings n :=
    fun k => (Classical.choose_spec (hex_pm k)).1
  have hσ_wt : ∀ k : Fin 3, ∀ i : Fin n, i < σ k i → w i (σ k i) k k ≠ 0 :=
    fun k => (Classical.choose_spec (hex_pm k)).2
  have hσ_fpf : ∀ k : Fin 3, ∀ x : Fin n, σ k x ≠ x ∧ σ k (σ k x) = x := by
    intro k x
    exact (Finset.mem_filter.mp (hσ_mem k)).2 x
  obtain ⟨c, hc_inv, hc_nonconst⟩ :=
    OMA.P_mo_311325_R1_H1.exists_validMix hn_even hn6 hσ_fpf
  let f : Fin n → Fin n := fun x => σ (c x) x
  have hf_inv : Function.Involutive f := by
    intro x
    dsimp only [f]
    rw [hc_inv x]
    exact (hσ_fpf (c x) x).2
  let τ : Equiv.Perm (Fin n) :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv }
  have hτ_mem : τ ∈ OMA.S_mo_311325.perfectMatchings n := by
    rw [OMA.S_mo_311325.perfectMatchings, Finset.mem_filter]
    exact ⟨Finset.mem_univ τ, fun i => ⟨(hσ_fpf (c i) i).1, hf_inv i⟩⟩
  have hτ_prod_ne : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i < τ i),
      w i (τ i) (c i) (c (τ i))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hi_lt : i < σ (c i) i := (Finset.mem_filter.mp hi).2
    have hci : c (τ i) = c i := hc_inv i
    rw [hci]
    exact hσ_wt (c i) i hi_lt
  have hcw_ne : OMA.S_mo_311325.colorWeight w c ≠ 0 := by
    refine OMA.P_mo_311325_R1_H1.sum_ne_zero_of_exists_ne_zero
      (OMA.S_mo_311325.perfectMatchings n) _ (fun σ' _ => ?_) hτ_mem hτ_prod_ne
    exact OMA.R_mo_311325_R1.prod_im_zero_re_nonneg _ _ fun i _ =>
      hw_nn i (σ' i) (c i) (c (σ' i))
  have hcw_zero : OMA.S_mo_311325.colorWeight w c = 0 := by
    rw [hw_mono c, if_neg hc_nonconst]
  exact hcw_ne hcw_zero
