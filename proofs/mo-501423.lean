import OMAStatements.S_mo_501423
import Mathlib

open scoped RealInnerProductSpace
open OMA.S_mo_501423

namespace OMA.P_mo_501423

private lemma inner_unit {v : P3} (h : ‖v‖ = 1) : ⟪v, v⟫ = 1 := by
  rw [real_inner_self_eq_norm_mul_norm, h, mul_one]

private lemma inner_edges {x y z : P3} (hy : dist y x = 1) (hz : dist z x = 1)
    (hyz : dist y z = 1) : ⟪y - x, z - x⟫ = 1 / 2 := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hy, hz, hyz]
  norm_num

private lemma perp_zero {e f d u : P3} (he : ⟪e, e⟫ = 1) (hf : ⟪f, f⟫ = 1)
    (hef : ⟪e, f⟫ = 1 / 2) (hde : ⟪d, e⟫ = 0) (hdf : ⟪d, f⟫ = 0)
    (hd : d ≠ 0) (hue : ⟪u, e⟫ = 0) (huf : ⟪u, f⟫ = 0) (hud : ⟪u, d⟫ = 0) :
    u = 0 := by
  let v : Fin 3 → P3 := ![e, f, d]
  have hfe : ⟪f, e⟫ = 1 / 2 := (real_inner_comm e f).trans hef
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_three] at hc
    change c 0 • e + c 1 • f + c 2 • d = 0 at hc
    have h1 := congrArg (fun p : P3 => ⟪p, e⟫) hc
    have h2 := congrArg (fun p : P3 => ⟪p, f⟫) hc
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, he, hf, hef, hfe,
      hde, hdf] at h1 h2
    have h0 : c 0 = 0 := by linarith
    have h1' : c 1 = 0 := by linarith
    have h2' : c 2 = 0 := by
      simpa [h0, h1', smul_eq_zero, hd] using hc
    fin_cases i <;> assumption
  have ht : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hi]; simp [P3])
  have hk : Submodule.span ℝ (Set.range v) ≤ (innerSL ℝ u).toLinearMap.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change ⟪u, v i⟫ = 0
    fin_cases i <;> assumption
  have hu := hk (show u ∈ Submodule.span ℝ (Set.range v) by rw [ht]; trivial)
  exact inner_self_eq_zero.mp hu

private lemma opposite_formula {x y z a b : P3}
    (hyx : dist y x = 1) (hzx : dist z x = 1) (hyz : dist y z = 1)
    (hax : dist a x = 1) (hay : dist a y = 1) (haz : dist a z = 1)
    (hbx : dist b x = 1) (hby : dist b y = 1) (hbz : dist b z = 1) (hne : b ≠ a) :
    b = (2 / 3 : ℝ) • (x + y + z) - a := by
  let e := y - x
  let f := z - x
  let v := a - x
  let w := b - x
  have he : ⟪e, e⟫ = 1 := inner_unit (by simpa [e, dist_eq_norm] using hyx)
  have hf : ⟪f, f⟫ = 1 := inner_unit (by simpa [f, dist_eq_norm] using hzx)
  have hv : ⟪v, v⟫ = 1 := inner_unit (by simpa [v, dist_eq_norm] using hax)
  have hw : ⟪w, w⟫ = 1 := inner_unit (by simpa [w, dist_eq_norm] using hbx)
  have hef : ⟪e, f⟫ = 1 / 2 := inner_edges hyx hzx hyz
  have hfe : ⟪f, e⟫ = 1 / 2 := (real_inner_comm e f).trans hef
  have hve : ⟪v, e⟫ = 1 / 2 := inner_edges hax hyx hay
  have hvf : ⟪v, f⟫ = 1 / 2 := inner_edges hax hzx haz
  have hwe : ⟪w, e⟫ = 1 / 2 := inner_edges hbx hyx hby
  have hwf : ⟪w, f⟫ = 1 / 2 := inner_edges hbx hzx hbz
  let d := w - v
  let u := w + v - (2 / 3 : ℝ) • (e + f)
  have hde : ⟪d, e⟫ = 0 := by simp [d, inner_sub_left, hwe, hve]
  have hdf : ⟪d, f⟫ = 0 := by simp [d, inner_sub_left, hwf, hvf]
  have hd : d ≠ 0 := by simpa [d, w, v, sub_eq_zero] using hne
  have hue : ⟪u, e⟫ = 0 := by
    simp only [u, inner_sub_left, inner_add_left, real_inner_smul_left, hwe, hve, he, hfe]
    norm_num
  have huf : ⟪u, f⟫ = 0 := by
    simp only [u, inner_sub_left, inner_add_left, real_inner_smul_left, hwf, hvf, hf, hef]
    norm_num
  have hud : ⟪u, d⟫ = 0 := by
    have hed : ⟪e, d⟫ = 0 := (real_inner_comm d e).trans hde
    have hfd : ⟪f, d⟫ = 0 := (real_inner_comm d f).trans hdf
    simp only [u, inner_sub_left, inner_add_left, real_inner_smul_left, hed, hfd,
      add_zero, mul_zero, sub_zero]
    simp only [d, inner_sub_right, hw, hv, real_inner_comm v w]
    ring
  have hu := perp_zero he hf hef hde hdf hd hue huf hud
  change (b - x) + (a - x) - (2 / 3 : ℝ) • ((y - x) + (z - x)) = 0 at hu
  linear_combination (norm := module) hu

private structure Across (F : Finset P3) (a b : P3) : Prop where
  card : F.card = 3
  old_out : a ∉ F
  new_out : b ∉ F
  reflect : b = (2 / 3 : ℝ) • ∑ p ∈ F, p - a

private lemma peel {F T : Finset P3} (h : F ⊆ T) (hF : F.card = 3) (hT : T.card = 4) :
    ∃ a, a ∉ F ∧ T = insert a F := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (T \ F).card = 1 by
    rw [Finset.card_sdiff_of_subset h, hT, hF])
  have ham : a ∈ T \ F := by simp [ha]
  refine ⟨a, (Finset.mem_sdiff.mp ham).2, ?_⟩
  simpa [ha] using (Finset.sdiff_union_of_subset h).symm

private lemma stack_across {A B : Finset P3} (h : Stack A B) :
    ∃ F a b, A = insert a F ∧ B = insert b F ∧ Across F a b := by
  classical
  obtain ⟨hA, hB, hF⟩ := h
  obtain ⟨a, ha, hAa⟩ := peel Finset.inter_subset_left hF hA.1
  obtain ⟨b, hb, hBb⟩ := peel Finset.inter_subset_right hF hB.1
  have haA : a ∈ A := hAa.symm ▸ Finset.mem_insert_self a (A ∩ B)
  have hbB : b ∈ B := hBb.symm ▸ Finset.mem_insert_self b (A ∩ B)
  have hba : b ≠ a := fun eq => hb (Finset.mem_inter.mpr ⟨eq.symm ▸ haA, hbB⟩)
  refine ⟨A ∩ B, a, b, hAa, hBb, hF, ha, hb, ?_⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp hF
  have hx : x ∈ A ∩ B := by simp [hxyz]
  have hy : y ∈ A ∩ B := by simp [hxyz]
  have hz : z ∈ A ∩ B := by simp [hxyz]
  have distA : ∀ p ∈ A ∩ B, dist a p = 1 := fun p hp =>
    hA.2 a haA p (Finset.mem_inter.mp hp).1 (fun heq => ha (heq ▸ hp))
  have distB : ∀ p ∈ A ∩ B, dist b p = 1 := fun p hp =>
    hB.2 b hbB p (Finset.mem_inter.mp hp).2 (fun heq => hb (heq ▸ hp))
  have distF : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, p ≠ q → dist p q = 1 := fun p hp q hq =>
    hA.2 p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1
  rw [hxyz]
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset P3) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset P3) by simpa using hyz), Finset.sum_singleton,
    ← add_assoc]
  exact opposite_formula (distF y hy x hx hxy.symm) (distF z hz x hx hxz.symm)
    (distF y hy z hz hyz) (distA x hx) (distA y hy) (distA z hz)
    (distB x hx) (distB y hy) (distB z hz) hba

-- The indices record the last face and its two opposite vertices.
private inductive Trail (A : Finset P3) : Finset P3 → P3 → P3 → Prop where
  | first {F a b} : A = insert a F → Across F a b → Trail A F a b
  | next {F a b G c d} : Trail A F a b → insert b F = insert c G → b ∈ G →
      Across G c d → Trail A G c d

private lemma Trail.across {A F : Finset P3} {a b : P3} (h : Trail A F a b) :
    Across F a b := by
  cases h <;> assumption

private def Reduced (A B : Finset P3) : Prop :=
  A = B ∨ ∃ F a b, B = insert b F ∧ Trail A F a b

private lemma reduce_walk {A B : Finset P3} (h : Relation.ReflTransGen Stack A B) :
    Reduced A B := by
  classical
  induction h with
  | refl => exact Or.inl rfl
  | @tail P Q _ step ih =>
    obtain ⟨G, c, d, hp, hq, cross⟩ := stack_across step
    rcases ih with eq | ⟨F, a, b, he, trail⟩
    · exact Or.inr ⟨G, c, d, hq, .first (eq.trans hp) cross⟩
    have join := he.symm.trans hp
    by_cases hbc : b = c
    · subst c
      have face : F = G := by
        simpa [Finset.erase_insert, trail.across.new_out, cross.old_out] using
          congrArg (fun T : Finset P3 => T.erase b) join
      subst G
      have hda : d = a := by
        rw [cross.reflect, trail.across.reflect, sub_sub_cancel]
      have prev : Q = insert a F := hq.trans (by rw [hda])
      cases trail with
      | first ha _ => exact Or.inl (ha.trans prev.symm)
      | next ht he _ _ => exact Or.inr ⟨_, _, _, prev.trans he.symm, ht⟩
    · have hm : b ∈ G := by
        have hb : b ∈ insert c G := join ▸ Finset.mem_insert_self b F
        exact (Finset.mem_insert.mp hb).resolve_left hbc
      exact Or.inr ⟨G, c, d, hq, .next trail join hm cross⟩

private noncomputable def coord (o e p : P3) : ℝ := 2 * ⟪e, p - o⟫

private lemma sum_coord (o e : P3) (F : Finset P3) :
    ∑ p ∈ F, coord o e p = 2 * (⟪e, ∑ p ∈ F, p⟫ - (F.card : ℝ) * ⟪e, o⟫) := by
  simp only [coord, inner_sub_right, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  exact (map_sum (innerSL ℝ e) id F).symm

private lemma Across.coord_eq {F : Finset P3} {a b : P3} (h : Across F a b) (o e : P3) :
    3 * coord o e b = 2 * (∑ p ∈ F, coord o e p) - 3 * coord o e a := by
  rw [h.reflect, sum_coord, h.card]
  simp only [coord, inner_sub_right, real_inner_smul_right, Nat.cast_ofNat]
  ring

private lemma sum_scaled {F : Finset P3} {f : P3 → ℝ} {N : P3 → ℤ} {n : ℕ}
    (h : ∀ p ∈ F, (3 : ℝ)^n * f p = N p) :
    (3 : ℝ)^n * (∑ p ∈ F, f p) = (↑(∑ p ∈ F, N p) : ℝ) := by
  rw [Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl h

-- Raising the scale multiplies the retained numerators by three.
-- The new numerator is twice the face sum modulo three.
private lemma next_scale {F : Finset P3} {a b o e : P3} {n : ℕ} {N : P3 → ℤ}
    (h : Across F a b) (hN : ∀ p ∈ insert a F, (3 : ℝ)^n * coord o e p = N p)
    (hmod : (∑ p ∈ F, N p) % 3 ≠ 0) :
    ∃ M : P3 → ℤ, (∀ p ∈ insert b F, (3 : ℝ)^(n + 1) * coord o e p = M p) ∧
      M b % 3 ≠ 0 ∧ ∀ p ∈ F, M p % 3 = 0 := by
  classical
  let k : ℤ := ∑ p ∈ F, N p
  let M (p : P3) := if p = b then 2 * k - 3 * N a else 3 * N p
  have ha := hN a (Finset.mem_insert_self a F)
  have hf (p : P3) (hp : p ∈ F) := hN p (Finset.mem_insert_of_mem hp)
  have hs : (3 : ℝ)^n * (∑ p ∈ F, coord o e p) = k := sum_scaled hf
  refine ⟨M, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only [M, if_pos rfl, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, pow_succ]
      linear_combination (3 : ℝ)^n * h.coord_eq o e + 2 * hs - 3 * ha
    · have hne : p ≠ b := fun eq => h.new_out (eq ▸ hp)
      simp only [M, if_neg hne, Int.cast_mul, Int.cast_ofNat, pow_succ]
      linear_combination 3 * hf p hp
  · simp only [M, if_pos rfl]
    change k % 3 ≠ 0 at hmod
    omega
  · intro p hp
    have hne : p ≠ b := fun eq => h.new_out (eq ▸ hp)
    simp [M, hne]

private lemma sum_mod_zero {F : Finset P3} {N : P3 → ℤ}
    (h : ∀ p ∈ F, N p % 3 = 0) : (∑ p ∈ F, N p) % 3 = 0 :=
  Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun p hp => Int.dvd_of_emod_eq_zero (h p hp))

private lemma sum_mod_insert {F : Finset P3} {N : P3 → ℤ} {v : P3} (hv : v ∉ F)
    (h : ∀ p ∈ F, N p % 3 = 0) (hn : N v % 3 ≠ 0) :
    (∑ p ∈ insert v F, N p) % 3 ≠ 0 := by
  classical
  rw [Finset.sum_insert hv, Int.add_emod, sum_mod_zero h, add_zero, Int.emod_emod]
  exact hn

-- The first face has scalar coordinates two, one, and one.
private lemma initial_scale {A F : Finset P3} {a b : P3} (hA : IsUnitRegTet A)
    (eq : A = insert a F) (h : Across F a b) :
    ∃ (o e : P3) (N : P3 → ℤ), (∀ p ∈ A, coord o e p = N p) ∧ (∑ p ∈ F, N p) % 3 ≠ 0 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp h.card
  have hx : x ∈ F := by simp [hxyz]
  have haA : a ∈ A := by simp [eq]
  have hxA : x ∈ A := by rw [eq]; exact Finset.mem_insert_of_mem hx
  have hxa : x ≠ a := fun he => h.old_out (he ▸ hx)
  let N (p : P3) : ℤ := if p = a then 0 else if p = x then 2 else 1
  refine ⟨a, x - a, N, ?_, ?_⟩
  · intro p hp
    by_cases hpa : p = a
    · subst p
      simp [coord, N]
    · by_cases hpx : p = x
      · subst p
        have hh := inner_unit (v := x - a) (by simpa [dist_eq_norm] using hA.2 x hxA a haA hxa)
        simp only [coord, N, if_neg hxa, hh]
        norm_num
      · have hh := inner_edges (hA.2 x hxA a haA hxa) (hA.2 p hp a haA hpa)
          (hA.2 x hxA p hp (Ne.symm hpx))
        norm_num [coord, N, hpa, hpx, hh]
  · have hya : y ≠ a := fun he => h.old_out (he ▸ (show y ∈ F by simp [hxyz]))
    have hza : z ≠ a := fun he => h.old_out (he ▸ (show z ∈ F by simp [hxyz]))
    rw [hxyz, Finset.sum_insert (show x ∉ ({y, z} : Finset P3) by simp [hxy, hxz]),
      Finset.sum_insert (show y ∉ ({z} : Finset P3) by simpa using hyz), Finset.sum_singleton]
    norm_num [N, hxa, hya, hza, hxy.symm, hxz.symm]

private lemma Trail.scale {A F : Finset P3} {a b : P3} (t : Trail A F a b)
    (hA : IsUnitRegTet A) :
    ∃ (o e : P3) (n : ℕ) (N : P3 → ℤ), (∀ p ∈ A, ∃ i : ℤ, coord o e p = i) ∧
      (∀ p ∈ insert b F, (3 : ℝ)^(n + 1) * coord o e p = N p) ∧
      N b % 3 ≠ 0 ∧ ∀ p ∈ F, N p % 3 = 0 := by
  classical
  induction t with
  | @first F a b eq h =>
    obtain ⟨o, e, N, hN, hmod⟩ := initial_scale hA eq h
    obtain ⟨M, hM, hb, hf⟩ := next_scale (n := 0) (N := N) h
      (by simpa [← eq] using hN) hmod
    exact ⟨o, e, 0, M, fun p hp => ⟨N p, hN p hp⟩, hM, hb, hf⟩
  | @next F a b G c d t eq hbg h ih =>
    obtain ⟨o, e, n, N, hbase, hN, hb, hf⟩ := ih
    have hgb : ∀ p ∈ G.erase b, N p % 3 = 0 := by
      intro p hp
      obtain ⟨hne, hg⟩ := Finset.mem_erase.mp hp
      have hm : p ∈ insert b F := eq.symm ▸ Finset.mem_insert_of_mem hg
      exact hf p ((Finset.mem_insert.mp hm).resolve_left hne)
    have hmod : (∑ p ∈ G, N p) % 3 ≠ 0 := by
      simpa only [Finset.insert_erase hbg] using
        sum_mod_insert (Finset.notMem_erase b G) hgb hb
    obtain ⟨M, hM, hd, hg⟩ := next_scale h (by simpa only [← eq] using hN) hmod
    exact ⟨o, e, n + 1, M, hbase, hM, hd, hg⟩

private lemma sum_integer {F : Finset P3} {f : P3 → ℝ}
    (h : ∀ p ∈ F, ∃ i : ℤ, f p = i) : ∃ i : ℤ, ∑ p ∈ F, f p = i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p F hp ih =>
    obtain ⟨i, hi⟩ := h p (Finset.mem_insert_self p F)
    obtain ⟨j, hj⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
    exact ⟨i + j, by rw [Finset.sum_insert hp, hi, hj, Int.cast_add]⟩

private lemma stack_symm {A B : Finset P3} (h : Stack A B) : Stack B A :=
  ⟨h.2.1, h.1, by rw [Finset.inter_comm]; exact h.2.2⟩

private lemma reverse_walk {A B : Finset P3} (h : Relation.ReflTransGen Stack A B) :
    Relation.ReflTransGen Stack B A := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (stack_symm step)

private lemma regular_end {A B : Finset P3} (hA : IsUnitRegTet A)
    (h : Relation.ReflTransGen Stack A B) : IsUnitRegTet B := by
  cases h with
  | refl => exact hA
  | tail _ hs => exact hs.2.1

private lemma distinct_barycenters {A B : Finset P3} (hA : IsUnitRegTet A)
    (hB : IsUnitRegTet B) (h : Relation.ReflTransGen Stack A B)
    (hc : barycenter A = barycenter B) : A = B := by
  classical
  rcases reduce_walk h with he | ⟨F, a, b, he, t⟩
  · exact he
  exfalso
  obtain ⟨o, e, n, N, hbase, hN, hb, hf⟩ := t.scale hA
  have hs : ∑ p ∈ A, p = ∑ p ∈ B, p := by
    exact smul_right_injective P3 (by norm_num : (1 / 4 : ℝ) ≠ 0) hc
  have hc' : ∑ p ∈ A, coord o e p = ∑ p ∈ B, coord o e p := by
    rw [sum_coord, sum_coord, hs, hA.1, hB.1]
  obtain ⟨i, hi⟩ := sum_integer hbase
  have hscaled := sum_scaled (F := insert b F) hN
  have hcoord : ∑ p ∈ A, coord o e p = ∑ p ∈ insert b F, coord o e p := he ▸ hc'
  rw [← hcoord, hi] at hscaled
  have hcast : (3 : ℤ)^(n + 1) * i = ∑ p ∈ insert b F, N p := by exact_mod_cast hscaled
  apply sum_mod_insert t.across.new_out hf hb
  rw [← hcast, pow_succ]
  exact Int.emod_eq_zero_of_dvd ⟨(3 : ℤ)^n * i, by ring⟩

end OMA.P_mo_501423

theorem OMA.solution : type_of% @OMA.S_mo_501423.main := by
  intro T₀ hT S S' hS hS' hc
  open OMA.P_mo_501423 in
  exact distinct_barycenters (regular_end hT hS) (regular_end hT hS')
    ((reverse_walk hS).trans hS') hc
