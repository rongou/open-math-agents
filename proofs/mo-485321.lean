import OMAStatements.S_mo_485321
import Mathlib
-- Credit: @pankajarm
-- Proof of all parts of the formalized MO 485321 statement (rigidity of PGL2, tree arguments over ZMod 2,
-- explicit octahedral and Klein-four Mobius maps, tangent pushforward computations).

namespace OMA.X176w2C

open OMA.S_mo_485321

universe u

variable {K : Type u} [Field K] [DecidableEq K]

lemma fix_some {g : Mobius K} {z : K} (h : mobiusAct g (some z) = some z) :
    g.c * (z * z) + (g.d - g.a) * z - g.b = 0 := by
  simp only [mobiusAct] at h
  split_ifs at h with hz
  simp only [Option.some.injEq] at h
  rw [div_eq_iff hz] at h
  linear_combination -h

lemma fix_none {g : Mobius K} (h : mobiusAct g none = none) : g.c = 0 := by
  simp only [mobiusAct] at h
  split_ifs at h with hc
  exact hc

lemma quad_zero {c e b z1 z2 z3 : K} (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (h1 : c * (z1 * z1) + e * z1 - b = 0) (h2 : c * (z2 * z2) + e * z2 - b = 0)
    (h3 : c * (z3 * z3) + e * z3 - b = 0) : c = 0 ∧ e = 0 ∧ b = 0 := by
  have s12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr h12
  have s13 : z1 - z3 ≠ 0 := sub_ne_zero.mpr h13
  have s23 : z2 - z3 ≠ 0 := sub_ne_zero.mpr h23
  have e12 : (z1 - z2) * (c * (z1 + z2) + e) = 0 := by linear_combination h1 - h2
  have e13 : (z1 - z3) * (c * (z1 + z3) + e) = 0 := by linear_combination h1 - h3
  have f12 := (mul_eq_zero.mp e12).resolve_left s12
  have f13 := (mul_eq_zero.mp e13).resolve_left s13
  have hc : (z2 - z3) * c = 0 := by linear_combination f12 - f13
  have hc0 := (mul_eq_zero.mp hc).resolve_left s23
  have he : e = 0 := by linear_combination f12 - (z1 + z2) * hc0
  refine ⟨hc0, he, ?_⟩
  linear_combination -h1 + (z1 * z1) * hc0 + z1 * he

lemma lin_zero {e b z1 z2 : K} (h12 : z1 ≠ z2)
    (h1 : e * z1 - b = 0) (h2 : e * z2 - b = 0) : e = 0 ∧ b = 0 := by
  have s12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr h12
  have e12 : (z1 - z2) * e = 0 := by linear_combination h1 - h2
  have he := (mul_eq_zero.mp e12).resolve_left s12
  exact ⟨he, by linear_combination -h1 + z1 * he⟩

/-- A Möbius map fixing three distinct points is scalar. -/
lemma fix3 (g : Mobius K) (p0 p1 p2 : ProjLine K) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2)
    (h12 : p1 ≠ p2) (f0 : mobiusAct g p0 = p0) (f1 : mobiusAct g p1 = p1)
    (f2 : mobiusAct g p2 = p2) : g.c = 0 ∧ g.b = 0 ∧ g.d = g.a := by
  have key : ∀ z1 z2 : K, z1 ≠ z2 → g.c = 0 → mobiusAct g (some z1) = some z1 →
      mobiusAct g (some z2) = some z2 → g.c = 0 ∧ g.b = 0 ∧ g.d = g.a := by
    intro z1 z2 hz hc a1 a2
    have q1 := fix_some a1
    have q2 := fix_some a2
    rw [hc, zero_mul, zero_add] at q1 q2
    obtain ⟨he, hb⟩ := lin_zero hz q1 q2
    exact ⟨hc, hb, by linear_combination he⟩
  rcases p0 with _ | z0 <;> rcases p1 with _ | z1 <;> rcases p2 with _ | z2
  · exact absurd rfl h01
  · exact absurd rfl h01
  · exact absurd rfl h02
  · exact key z1 z2 (fun h => h12 (by rw [h])) (fix_none f0) f1 f2
  · exact absurd rfl h12
  · exact key z0 z2 (fun h => h02 (by rw [h])) (fix_none f1) f0 f2
  · exact key z0 z1 (fun h => h01 (by rw [h])) (fix_none f2) f0 f1
  · obtain ⟨hc, he, hb⟩ := quad_zero (fun h => h01 (by rw [h])) (fun h => h02 (by rw [h]))
      (fun h => h12 (by rw [h])) (fix_some f0) (fix_some f1) (fix_some f2)
    exact ⟨hc, hb, by linear_combination he⟩

lemma act_scalar (g : Mobius K) (hc : g.c = 0) (hb : g.b = 0) (hd : g.d = g.a)
    (p : ProjLine K) : mobiusAct g p = p := by
  have ha : g.a ≠ 0 := by
    intro ha; apply g.det_ne; rw [ha, hc]; ring
  rcases p with _ | z
  · simp [mobiusAct, hc]
  · simp only [mobiusAct, hc, hb, hd, zero_mul, zero_add, ha, if_false, add_zero]
    rw [mul_div_cancel_left₀ z ha]

lemma part1c (n : ℕ) (p : SmoothConfig K n) (σ : Equiv.Perm (Fin n)) :
    InSmoothIsotropy p σ →
    (∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ σ i = i ∧ σ j = j ∧ σ k = k) →
    σ = Equiv.refl (Fin n) := by
  rintro ⟨g, hg⟩ ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
  have f0 : mobiusAct g (p.pts i) = p.pts i := by rw [hg, hi]
  have f1 : mobiusAct g (p.pts j) = p.pts j := by rw [hg, hj]
  have f2 : mobiusAct g (p.pts k) = p.pts k := by rw [hg, hk]
  obtain ⟨hc, hb, hd⟩ := fix3 g _ _ _ (fun h => hij (p.inj h)) (fun h => hik (p.inj h))
    (fun h => hjk (p.inj h)) f0 f1 f2
  ext l
  have := hg l
  rw [act_scalar g hc hb hd] at this
  exact congrArg Fin.val (p.inj this).symm

lemma part1c' (n : ℕ) (hn : 5 ≤ n) (p : SmoothConfig K n) (i j : Fin n) (hij : i ≠ j) :
    ¬ InSmoothIsotropy p (Equiv.swap i j) := by
  intro h
  -- find three indices different from i and j
  have : ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
      c ≠ i ∧ c ≠ j := by
    have hcard : (({i, j}ᶜ : Finset (Fin n))).card ≥ 3 := by
      rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]; omega
    obtain ⟨s, hs, hs3⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs3
    have ha := hs (by simp : a ∈ ({a, b, c} : Finset _))
    have hb := hs (by simp : b ∈ ({a, b, c} : Finset _))
    have hc := hs (by simp : c ∈ ({a, b, c} : Finset _))
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
    exact ⟨a, b, c, hab, hac, hbc, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2⟩
  obtain ⟨a, b, c, hab, hac, hbc, hai, haj, hbi, hbj, hci, hcj⟩ := this
  have := part1c n p _ h ⟨a, b, c, hab, hac, hbc, Equiv.swap_apply_of_ne_of_ne hai haj,
    Equiv.swap_apply_of_ne_of_ne hbi hbj, Equiv.swap_apply_of_ne_of_ne hci hcj⟩
  have h2 : (Equiv.swap i j) i = j := Equiv.swap_apply_left i j
  rw [this] at h2
  exact hij h2


lemma hcomp (g h : Mobius K) (p : ProjLine K) :
    mobiusAct (mobiusMul g h) p = mobiusAct g (mobiusAct h p) := by
  cases p with
  | none =>
    simp only [mobiusAct, mobiusMul]
    by_cases hc : h.c = 0
    · have hha : h.a ≠ 0 := by intro ha; apply h.det_ne; rw [ha, hc]; simp
      simp only [hc, ↓reduceIte, mul_zero, add_zero]
      by_cases hgc0 : g.c = 0
      · simp [hgc0]
      · simp [hgc0, hha, mul_div_mul_right _ _ hha]
    · simp only [hc, ↓reduceIte]
      have h1 : g.c * (h.a / h.c) + g.d = (g.c * h.a + g.d * h.c) / h.c := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hc]
      have h2 : g.a * (h.a / h.c) + g.b = (g.a * h.a + g.b * h.c) / h.c := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hc]
      simp only [h1, h2]
      by_cases hnum : g.c * h.a + g.d * h.c = 0
      · simp [hnum]
      · simp [hnum, hc, div_div_div_cancel_right₀ hc]
  | some z =>
    simp only [mobiusAct, mobiusMul]
    have hden : (g.c * h.a + g.d * h.c) * z + (g.c * h.b + g.d * h.d) =
        g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) := by
      simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
    have hnum : (g.a * h.a + g.b * h.c) * z + (g.a * h.b + g.b * h.d) =
        g.a * (h.a * z + h.b) + g.b * (h.c * z + h.d) := by
      simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
    simp only [hden, hnum]
    by_cases hhz : h.c * z + h.d = 0
    · have hha : h.a * z + h.b ≠ 0 := by
        intro hab; apply h.det_ne
        have e1 : h.a * h.d - h.b * h.c =
            h.a * (h.c * z + h.d) - h.c * (h.a * z + h.b) := by
          rw [mul_add, mul_add, mul_left_comm h.c h.a z, mul_comm h.c h.b,
              sub_eq_add_neg, sub_eq_add_neg, neg_add,
              add_comm (h.a * (h.c * z)), add_assoc, add_neg_cancel_left]
        rw [e1, hhz, hab]; simp
      simp only [hhz, ↓reduceIte, mul_zero, add_zero]
      by_cases hgc : g.c = 0
      · simp [hgc]
      · simp [hgc, hha, mul_div_mul_right _ _ hha]
    · simp only [hhz, ↓reduceIte]
      have h1 : g.c * ((h.a * z + h.b) / (h.c * z + h.d)) + g.d =
          (g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d)) / (h.c * z + h.d) := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhz]
      have h2 : g.a * ((h.a * z + h.b) / (h.c * z + h.d)) + g.b =
          (g.a * (h.a * z + h.b) + g.b * (h.c * z + h.d)) / (h.c * z + h.d) := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhz]
      simp only [h1, h2]
      by_cases hgd : g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) = 0
      · simp [hgd]
      · simp [hgd, hhz, div_div_div_cancel_right₀ hhz]

def adj (g : Mobius K) : Mobius K where
  a := g.d
  b := -g.b
  c := -g.c
  d := g.a
  det_ne := by
    have := g.det_ne
    intro h; apply this; linear_combination h

lemma adj_act (g : Mobius K) (p : ProjLine K) : mobiusAct (adj g) (mobiusAct g p) = p := by
  rw [← hcomp]
  have hd := g.det_ne
  apply act_scalar
  · simp only [mobiusMul, adj]; ring
  · simp only [mobiusMul, adj]; ring
  · simp only [mobiusMul, adj]; ring

lemma act_adj (g : Mobius K) (p : ProjLine K) : mobiusAct g (mobiusAct (adj g) p) = p := by
  rw [← hcomp]
  apply act_scalar
  · simp only [mobiusMul, adj]; ring
  · simp only [mobiusMul, adj]; ring
  · simp only [mobiusMul, adj]; ring

/-- normal form: sends p0, p1, p2 to 0, ∞, 1 -/
lemma normal_form (p0 p1 p2 : ProjLine K) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    ∃ g : Mobius K, mobiusAct g p0 = some 0 ∧ mobiusAct g p1 = none ∧
      mobiusAct g p2 = some 1 := by
  rcases p0 with _ | z0 <;> rcases p1 with _ | z1 <;> rcases p2 with _ | z2
  · exact absurd rfl h01
  · exact absurd rfl h01
  · exact absurd rfl h02
  · have h : z2 - z1 ≠ 0 := sub_ne_zero.mpr (fun h => h12 (by rw [h]))
    refine ⟨⟨0, z2 - z1, 1, -z1, by intro e; apply h; linear_combination -e⟩, ?_, ?_, ?_⟩
    · simp [mobiusAct]
    · simp [mobiusAct]
    · simp only [mobiusAct]
      rw [if_neg (by intro e; apply h; linear_combination e)]
      simp only [Option.some.injEq]
      rw [div_eq_one_iff_eq (by intro e; apply h; linear_combination e)]; ring
  · exact absurd rfl h12
  · have h : z2 - z0 ≠ 0 := sub_ne_zero.mpr (fun h => h02 (by rw [h]))
    refine ⟨⟨1, -z0, 0, z2 - z0, by intro e; apply h; linear_combination e⟩, ?_, ?_, ?_⟩
    · simp only [mobiusAct]
      rw [if_neg (by simpa using h)]
      simp
    · simp [mobiusAct]
    · simp only [mobiusAct]
      rw [if_neg (by simpa using h)]
      simp only [Option.some.injEq]
      rw [div_eq_one_iff_eq (by simpa using h)]; ring
  · have h : z0 - z1 ≠ 0 := sub_ne_zero.mpr (fun h => h01 (by rw [h]))
    refine ⟨⟨1, -z0, 1, -z1, by intro e; apply h; linear_combination e⟩, ?_, ?_, ?_⟩
    · simp only [mobiusAct]
      rw [if_neg (by intro e; apply h; linear_combination e)]
      simp
    · simp [mobiusAct]
    · simp [mobiusAct]
  · have h01' : z0 - z1 ≠ 0 := sub_ne_zero.mpr (fun h => h01 (by rw [h]))
    have h02' : z2 - z0 ≠ 0 := sub_ne_zero.mpr (fun h => h02 (by rw [h.symm]))
    have h12' : z2 - z1 ≠ 0 := sub_ne_zero.mpr (fun h => h12 (by rw [h]))
    refine ⟨⟨z2 - z1, -z0 * (z2 - z1), z2 - z0, -z1 * (z2 - z0), ?_⟩, ?_, ?_, ?_⟩
    · have : (z2 - z1) * (-z1 * (z2 - z0)) - -z0 * (z2 - z1) * (z2 - z0) =
          (z2 - z1) * (z2 - z0) * (z0 - z1) := by ring
      rw [this]; exact mul_ne_zero (mul_ne_zero h12' h02') h01'
    · simp only [mobiusAct]
      rw [if_neg (by
        intro e; apply mul_ne_zero h02' h01'; linear_combination e)]
      simp only [Option.some.injEq]
      rw [div_eq_zero_iff]; left; ring
    · simp only [mobiusAct]
      rw [if_pos (by ring)]
    · simp only [mobiusAct]
      rw [if_neg (by
        intro e; apply mul_ne_zero h02' h12'; linear_combination e)]
      simp only [Option.some.injEq]
      rw [div_eq_one_iff_eq (by
        intro e; apply mul_ne_zero h02' h12'; linear_combination e)]; ring

lemma part1a (p0 p1 p2 q0 q1 q2 : ProjLine K) :
        p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
        q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
        ∃ g : Mobius K,
          mobiusAct g p0 = q0 ∧ mobiusAct g p1 = q1 ∧ mobiusAct g p2 = q2 ∧
          ∀ h : Mobius K,
            mobiusAct h p0 = q0 → mobiusAct h p1 = q1 → mobiusAct h p2 = q2 →
            MobiusEquiv g h := by
  intro h01 h02 h12 k01 k02 k12
  obtain ⟨np, a0, a1, a2⟩ := normal_form p0 p1 p2 h01 h02 h12
  obtain ⟨nq, b0, b1, b2⟩ := normal_form q0 q1 q2 k01 k02 k12
  refine ⟨mobiusMul (adj nq) np, ?_, ?_, ?_, ?_⟩
  · rw [hcomp, a0, ← b0, adj_act]
  · rw [hcomp, a1, ← b1, adj_act]
  · rw [hcomp, a2, ← b2, adj_act]
  · intro h c0 c1 c2
    set g := mobiusMul (adj nq) np
    have g0 : mobiusAct g p0 = q0 := by rw [hcomp, a0, ← b0, adj_act]
    have g1 : mobiusAct g p1 = q1 := by rw [hcomp, a1, ← b1, adj_act]
    have g2 : mobiusAct g p2 = q2 := by rw [hcomp, a2, ← b2, adj_act]
    set k := mobiusMul (adj g) h with hk
    have f : ∀ p q, mobiusAct g p = q → mobiusAct h p = q → mobiusAct k p = p := by
      intro p q e1 e2
      rw [hk, hcomp, e2, ← e1, adj_act]
    obtain ⟨kc, kb, kd⟩ := fix3 k p0 p1 p2 h01 h02 h12 (f _ _ g0 c0) (f _ _ g1 c1) (f _ _ g2 c2)
    simp only [hk, mobiusMul, adj] at kc kb kd
    have hdet := g.det_ne
    have hka : k.a ≠ 0 := by
      intro e; apply k.det_ne; rw [e]
      simp only [hk, mobiusMul, adj] at e ⊢
      rw [kc]; ring
    simp only [hk, mobiusMul, adj] at hka
    refine ⟨(g.d * h.a + -g.b * h.c) / (g.a * g.d - g.b * g.c), div_ne_zero hka hdet, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hdet]; linear_combination g.b * kc
    · rw [div_mul_eq_mul_div, eq_div_iff hdet]; linear_combination g.a * kb + g.b * kd
    · rw [div_mul_eq_mul_div, eq_div_iff hdet]; linear_combination g.d * kc
    · rw [div_mul_eq_mul_div, eq_div_iff hdet]; linear_combination g.c * kb + g.d * kd

lemma countP_finRange {n : ℕ} (q : Fin n → Bool) :
    (List.finRange n).countP q = (Finset.univ.filter (fun i => q i = true)).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, List.toFinset_finRange]

lemma foldr_eq_sum {m : ℕ} (f : Fin m → ℕ) :
    (List.finRange m).foldr (fun v acc => f v + acc) 0 = ∑ v, f v := by
  rw [Fin.sum_univ_def]
  induction (List.finRange m) with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma fiber_sum {α : Type*} {m : ℕ} (s : Finset α) (f : α → Fin m) :
    ∑ v : Fin m, (s.filter (fun i => f i = v)).card = s.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)]

lemma part4a (n : ℕ) (C : StableCurve K n) (hn : 3 ≤ n) :
    (List.finRange (C.numEdges + 1)).foldr (fun v acc => (compValence C v - 3) + acc) 0 +
      C.numEdges = n - 3 := by
  rw [foldr_eq_sum (fun v => compValence C v - 3)]
  have hval : ∀ v, compValence C v =
      (Finset.univ.filter (fun i => C.markVert i = v)).card +
      (Finset.univ.filter (fun e => C.end0 e = v)).card +
      (Finset.univ.filter (fun e => C.end1 e = v)).card := by
    intro v
    simp only [compValence, countP_finRange, decide_eq_true_eq]
  have hsum : ∑ v, compValence C v = n + C.numEdges + C.numEdges := by
    simp only [hval, Finset.sum_add_distrib]
    rw [fiber_sum, fiber_sum, fiber_sum]
    simp
  have hge : ∀ v, 3 ≤ compValence C v := fun v => C.stable v
  have hsub : ∑ v, (compValence C v - 3) + ∑ _v : Fin (C.numEdges + 1), 3 =
      ∑ v, compValence C v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hge v))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsub
  omega

lemma foldr_le {α : Type*} (f : α → ℕ) (l : List α) (h : ∀ x ∈ l, f x ≤ 2) :
    l.foldr (fun σ acc => f σ + acc) 0 ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

lemma part3a (n : ℕ) (p : SmoothConfig K n) (H : List (Equiv.Perm (Fin n))) :
        H.Nodup → (∀ σ ∈ H, InSmoothIsotropy p σ) →
        (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).foldr
          (fun σ acc => (List.finRange n).countP (fun i => decide (σ i = i)) + acc) 0 ≤
        2 * (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).length := by
  intro _ hiso
  apply foldr_le
  intro σ hσ
  rw [List.mem_filter] at hσ
  obtain ⟨hmem, hnt⟩ := hσ
  by_contra hlt
  push Not at hlt
  rw [countP_finRange] at hlt
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi hj hk
  have := part1c n p σ (hiso σ hmem) ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
  subst this
  simp at hnt


lemma pgl2Eval_zero (p : ProjLine K) : pgl2Eval (0 : K) 0 0 p = 0 := by
  cases p <;> simp [pgl2Eval]

lemma gauge_of_eq {n : ℕ} {C : StableCurve K n} {u v : PreTangent K C}
    (h1 : ∀ i, u.dMark i = v.dMark i) (h2 : ∀ e, u.dNode0 e = v.dNode0 e)
    (h3 : ∀ e, u.dNode1 e = v.dNode1 e) (h4 : ∀ e, u.smooth e = v.smooth e) :
    GaugeEquiv C u v := by
  refine ⟨fun _ => (0, 0, 0), ?_, ?_, ?_, h4⟩
  · intro i; simp only [pgl2Eval_zero, h1, sub_self]
  · intro e; simp only [pgl2Eval_zero, h2, sub_self]
  · intro e; simp only [pgl2Eval_zero, h3, sub_self]

def negMob : Mobius K := ⟨-1, 0, 0, 1, by norm_num⟩

def cfg6 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : SmoothConfig K 6 where
  pts := ![some 0, none, some 1, some (-1), some 2, some (-2)]
  inj := by
    have a1 : (1 : K) ≠ -1 := by intro h; apply h2; linear_combination h
    have a2 : (1 : K) ≠ 2 := by intro h; apply one_ne_zero (α := K); linear_combination -h
    have a3 : (1 : K) ≠ -2 := by intro h; apply h3; linear_combination h
    have a4 : (-1 : K) ≠ 2 := by intro h; apply h3; linear_combination -h
    have a5 : (-1 : K) ≠ -2 := by intro h; apply one_ne_zero (α := K); linear_combination h
    have a6 : (2 : K) ≠ -2 := by
      intro h; apply h2; exact mul_self_eq_zero.mp (by linear_combination h)
    have b1 : (0 : K) ≠ -1 := by intro h; apply one_ne_zero (α := K); linear_combination h
    have b2 : (0 : K) ≠ -2 := by intro h; apply h2; linear_combination h
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact absurd h (by assumption) | exact absurd h.symm (by assumption)

lemma part5c : (2 : K) ≠ 0 → (3 : K) ≠ 0 →
        ∃ (p : SmoothConfig K 6) (φ : StableCurveAut (smoothAsStable (by decide : 3 ≤ 6) p))
          (u1 u2 : PreTangent K (smoothAsStable (by decide : 3 ≤ 6) p)),
          φ.perm = (Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 4 5) ∧
          GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
            (preTangentPush φ u1) (preTangentSmul (-1 : K) u1) ∧
          GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
            (preTangentPush φ u2) (preTangentSmul (-1 : K) u2) ∧
          ∀ c1 c2 : K,
            GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
              (preTangentAdd (preTangentSmul c1 u1) (preTangentSmul c2 u2))
              ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ →
            c1 = 0 ∧ c2 = 0 := by
  intro h2 h3
  refine ⟨cfg6 h2 h3, ⟨(Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 4 5), Equiv.refl _,
    Equiv.refl _, fun _ => false, fun _ => negMob, fun _ => rfl, ?_, fun e => Fin.elim0 e⟩,
    ⟨![0, 0, 1, 1, 0, 0], fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun e => Fin.elim0 e⟩,
    ⟨![0, 0, 0, 0, 1, 1], fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun e => Fin.elim0 e⟩,
    rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [smoothAsStable, cfg6, mobiusAct, negMob, Equiv.swap_apply_def]
  · apply gauge_of_eq
    · intro i
      fin_cases i <;> simp [smoothAsStable, cfg6, preTangentPush, preTangentSmul, mobiusDeriv,
        negMob, Equiv.swap_apply_def]
    all_goals intro e; exact Fin.elim0 e
  · apply gauge_of_eq
    · intro i
      fin_cases i <;> simp [smoothAsStable, cfg6, preTangentPush, preTangentSmul, mobiusDeriv,
        negMob, Equiv.swap_apply_def]
    all_goals intro e; exact Fin.elim0 e
  · intro c1 c2 ⟨X, hX, _, _, _⟩
    rcases hx : X 0 with ⟨α, β, γ⟩
    have hY : ∀ v, X v = (α, β, γ) := fun v => by
      rw [← hx]; exact congrArg X (Fin.ext (by have := v.isLt; change v.val < 1 at this; change v.val = 0; omega))
    have hX' : ∀ i : Fin 6, (c1 * (![0, 0, 1, 1, 0, 0] : Fin 6 → K) i +
        c2 * (![0, 0, 0, 0, 1, 1] : Fin 6 → K) i) - 0 = pgl2Eval α β γ ((cfg6 h2 h3).pts i) := by
      intro i
      have := hX i
      rw [hY] at this
      exact this
    have e0 := hX' 0
    have e1 := hX' 1
    have e2 := hX' 2
    have e3 := hX' 3
    have e4 := hX' 4
    have e5 := hX' 5
    simp [smoothAsStable, cfg6, preTangentAdd, preTangentSmul, pgl2Eval, hY] at e0 e1 e2 e3 e4 e5
    have hb : β + β = 0 := by linear_combination e3 - e2
    rw [← two_mul] at hb
    have hb' : β = 0 := (mul_eq_zero.mp hb).resolve_left h2
    rw [← e0, e1, hb'] at e2 e4
    simp at e2 e4
    exact ⟨e2, e4⟩


lemma charZero_of (h : HasCharZero K) : CharZero K :=
  charZero_of_inj_zero (fun n hn => by by_contra h'; exact h n h' hn)

lemma two_ne_of (h : HasCharZero K) : (2 : K) ≠ 0 := by
  have := h 2 (by norm_num); exact_mod_cast this

lemma one_ne_neg_one_of (h : HasCharZero K) : (1 : K) ≠ -1 := by
  intro e; apply two_ne_of h; linear_combination e

lemma two_others {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∃ a b : Fin n, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j := by
  have hcard : 1 < (({i, j}ᶜ : Finset (Fin n))).card := by
    rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  exact ⟨a, b, hab, ha.1, ha.2, hb.1, hb.2⟩

lemma reach_fin2 (end0 end1 : Fin 1 → Fin 2) (h0 : end0 0 = 0) (h1 : end1 0 = 1)
    (u v : Fin 2) : DualReach end0 end1 u v := by
  have a01 : DualAdj end0 end1 0 1 := ⟨0, Or.inl ⟨h0, h1⟩⟩
  have a10 : DualAdj end0 end1 1 0 := ⟨0, Or.inr ⟨h0, h1⟩⟩
  fin_cases u <;> fin_cases v
  · exact DualReach.refl _
  · exact DualReach.step (DualReach.refl _) a01
  · exact DualReach.step (DualReach.refl _) a10
  · exact DualReach.refl _

def twoComp (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) (hK : HasCharZero K) :
    StableCurve K n where
  numEdges := 1
  end0 := fun _ => 0
  end1 := fun _ => 1
  no_loop := fun _ => by decide
  connected := reach_fin2 _ _ rfl rfl
  markVert := fun k => if k = i ∨ k = j then 0 else 1
  markPos := fun k => if k = i then some 1 else if k = j then some (-1) else some (k.val : K)
  nodePos0 := fun _ => some 0
  nodePos1 := fun _ => none
  mark_disj := by
    have := charZero_of hK
    have h1 := one_ne_neg_one_of hK
    intro a b hv hp
    by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
      by_cases hbj : b = j <;> simp_all [eq_comm]
    · exact Fin.ext (by exact_mod_cast hp)
  node0_disj := fun e1 e2 _ _ => Subsingleton.elim _ _
  node1_disj := fun e1 e2 _ _ => Subsingleton.elim _ _
  node01_disj := fun e1 e2 h => absurd h (by decide)
  mark_node0_disj := by
    have h2 := two_ne_of hK
    intro k e hk
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · rw [hkj]; simp [Ne.symm hij]
      · simp [hki, hkj] at hk
  mark_node1_disj := by
    intro k e _
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · rw [hkj]; simp [Ne.symm hij]
      · simp [hki, hkj]
  stable := by
    intro v
    obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := two_others hn i j hij
    simp only [countP_finRange]
    fin_cases v
    · have : 1 < (Finset.univ.filter (fun k : Fin n =>
          decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = 0) = true)).card :=
        Finset.one_lt_card.mpr ⟨i, by simp, j, by simp, hij⟩
      have h2 : 0 < (Finset.univ.filter (fun e : Fin 1 =>
          decide ((0 : Fin 2) = 0) = true)).card := by decide
      simp only [Fin.zero_eta, Fin.isValue] at this h2 ⊢
      omega
    · have : 1 < (Finset.univ.filter (fun k : Fin n =>
          decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = 1) = true)).card :=
        Finset.one_lt_card.mpr ⟨a, by simp [hai, haj], b, by simp [hbi, hbj], hab⟩
      have h2 : 0 < (Finset.univ.filter (fun e : Fin 1 =>
          decide ((1 : Fin 2) = 1) = true)).card := by decide
      simp only [Fin.mk_one, Fin.isValue] at this h2 ⊢
      omega

def twoAut (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) (hK : HasCharZero K) :
    StableCurveAut (twoComp (K := K) n hn i j hij hK) where
  perm := Equiv.swap i j
  vertPerm := Equiv.refl _
  edgePerm := Equiv.refl _
  edgeFlip := fun _ => false
  compMap := fun v => if v.val = 0 then negMob else mobiusId
  mark_vert_compat := by
    intro k
    simp only [twoComp, Equiv.refl_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | simp_all
  mark_pos_compat := by
    intro k
    show mobiusAct (if (if k = i ∨ k = j then (0 : Fin 2) else 1).val = 0 then negMob else mobiusId)
      (if k = i then some 1 else if k = j then some (-1) else some (k.val : K)) =
      (if Equiv.swap i j k = i then some 1 else if Equiv.swap i j k = j then some (-1)
        else some ((Equiv.swap i j k).val : K))
    by_cases hki : k = i
    · subst hki
      rw [if_pos (Or.inl rfl), if_pos (by rfl), if_pos rfl, Equiv.swap_apply_left, if_neg (Ne.symm hij),
        if_pos rfl]
      simp [mobiusAct, negMob]
    · by_cases hkj : k = j
      · subst hkj
        rw [if_pos (Or.inr rfl), if_pos (by rfl), if_neg hki, if_pos rfl, Equiv.swap_apply_right,
          if_pos rfl]
        simp [mobiusAct, negMob]
      · have hc : ¬(k = i ∨ k = j) := by tauto
        rw [if_neg hc, if_neg (by decide : ¬((1 : Fin 2).val = 0)), if_neg hki, if_neg hkj,
          Equiv.swap_apply_of_ne_of_ne hki hkj, if_neg hki, if_neg hkj]
        simp [mobiusAct, mobiusId]
  edge_compat := by
    intro e
    show (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ mobiusAct negMob (some (0 : K)) = some 0 ∧
      mobiusAct mobiusId (none : ProjLine K) = none
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [mobiusAct, negMob, mobiusId]

lemma part4c (hK : HasCharZero K) (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∃ C : StableCurve K n, C.numEdges = 1 ∧ InCurveIsotropy C (Equiv.swap i j) :=
  ⟨twoComp n hn i j hij hK, rfl, twoAut n hn i j hij hK, rfl⟩


lemma part5b (hK : HasCharZero K) (n : ℕ) (hn : 5 ≤ n) :
        ∃ (C : StableCurve K n) (φ : StableCurveAut C) (uNeg : PreTangent K C),
          C.numEdges = 1 ∧
          φ.perm = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
          ¬ GaugeEquiv C uNeg ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ ∧
          GaugeEquiv C (preTangentPush φ uNeg) (preTangentSmul (-1 : K) uNeg) ∧
          ∀ w : PreTangent K C,
            ∃ α : K, ∃ wPos : PreTangent K C,
              GaugeEquiv C (preTangentPush φ wPos) wPos ∧
              GaugeEquiv C w (preTangentAdd (preTangentSmul α uNeg) wPos) := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨twoComp n (by omega) ⟨0, by omega⟩ ⟨1, by omega⟩ hij hK,
    twoAut n (by omega) ⟨0, by omega⟩ ⟨1, by omega⟩ hij hK,
    ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1⟩, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨X, _, _, _, h⟩
    have := h ⟨0, Nat.one_pos⟩
    simp at this
  · apply gauge_of_eq <;> intro x <;>
      simp [preTangentPush, preTangentSmul, twoAut, twoComp, mobiusDeriv, negMob, mobiusId]
  · intro w
    refine ⟨w.smooth ⟨0, Nat.one_pos⟩, ⟨w.dMark, w.dNode0, w.dNode1, fun _ => 0⟩, ?_, ?_⟩
    · refine ⟨fun v => if v.val = 0 then (-2 * w.dNode0 ⟨0, Nat.one_pos⟩, 0,
        2 * w.dNode0 ⟨0, Nat.one_pos⟩ - w.dMark ⟨0, by omega⟩ - w.dMark ⟨1, by omega⟩) else (0, 0, 0),
        ?_, ?_, ?_, ?_⟩
      · intro k
        by_cases h0 : k = ⟨0, by omega⟩
        · subst h0
          simp [preTangentPush, twoAut, twoComp, mobiusDeriv, negMob, pgl2Eval]
          ring
        · by_cases h1 : k = ⟨1, by omega⟩
          · subst h1
            simp [preTangentPush, twoAut, twoComp, mobiusDeriv, negMob, pgl2Eval]
            ring
          · simp [preTangentPush, twoAut, twoComp, mobiusDeriv, mobiusId, pgl2Eval, h0, h1,
              Equiv.swap_apply_of_ne_of_ne h0 h1]
      · intro e
        have he : e = ⟨0, Nat.one_pos⟩ := Fin.ext (by
          have := e.isLt; change e.val < 1 at this; change e.val = 0; omega)
        subst he
        simp [preTangentPush, twoAut, twoComp, mobiusDeriv, negMob, pgl2Eval]
        change -w.dNode0 ⟨0, Nat.one_pos⟩ - w.dNode0 ⟨0, Nat.one_pos⟩ =
          -(2 * w.dNode0 ⟨0, Nat.one_pos⟩)
        ring
      · intro e
        simp [preTangentPush, twoAut, twoComp, mobiusDeriv, mobiusId, pgl2Eval]
        exact sub_self _
      · intro e
        simp [preTangentPush, twoAut, twoComp, mobiusDeriv, mobiusId, negMob]
    · apply gauge_of_eq <;> intro x <;> simp [preTangentAdd, preTangentSmul]
      have hx : x = ⟨0, Nat.one_pos⟩ := Fin.ext (by
          have := x.isLt; change x.val < 1 at this; change x.val = 0; omega)
      rw [hx]


def adT (g : Mobius K) (t : K × K × K) : K × K × K :=
  ((t.1 * (g.a * g.a) - t.2.1 * (g.a * g.b) + t.2.2 * (g.b * g.b)) / (g.a * g.d - g.b * g.c),
   (-2 * t.1 * (g.a * g.c) + t.2.1 * (g.a * g.d + g.b * g.c) - 2 * t.2.2 * (g.b * g.d)) /
     (g.a * g.d - g.b * g.c),
   (t.1 * (g.c * g.c) - t.2.1 * (g.c * g.d) + t.2.2 * (g.d * g.d)) / (g.a * g.d - g.b * g.c))

lemma deriv_eval (g : Mobius K) (t : K × K × K) (p : ProjLine K) :
    mobiusDeriv g p * pgl2Eval t.1 t.2.1 t.2.2 p =
      pgl2Eval (adT g t).1 (adT g t).2.1 (adT g t).2.2 (mobiusAct g p) := by
  have hD := g.det_ne
  obtain ⟨α, β, γ⟩ := t
  rcases p with _ | z
  · by_cases hc : g.c = 0
    · have ha : g.a ≠ 0 := by intro ha; apply hD; rw [ha, hc]; ring
      have hd : g.d ≠ 0 := by intro hd; apply hD; rw [hd, hc]; ring
      simp only [mobiusDeriv, mobiusAct, hc, if_true, pgl2Eval, adT]
      field_simp
      ring
    · simp only [mobiusDeriv, mobiusAct, hc, if_false, pgl2Eval, adT]
      field_simp
      ring
  · by_cases hz : g.c * z + g.d = 0
    · have hd : g.d = -(g.c * z) := by linear_combination hz
      simp only [mobiusDeriv, mobiusAct, hz, if_true, pgl2Eval, adT]
      rw [hd] at hD ⊢
      field_simp
      ring
    · simp only [mobiusDeriv, mobiusAct, hz, if_false, pgl2Eval, adT]
      field_simp
      ring

lemma det_mul (g h : Mobius K) : (mobiusMul g h).a * (mobiusMul g h).d -
    (mobiusMul g h).b * (mobiusMul g h).c = (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by
  simp only [mobiusMul]; ring

lemma deriv_mul (g h : Mobius K) (p : ProjLine K) :
    mobiusDeriv (mobiusMul g h) p = mobiusDeriv g (mobiusAct h p) * mobiusDeriv h p := by
  have hDg := g.det_ne
  have hDh := h.det_ne
  have hdm := det_mul g h
  set m := mobiusMul g h with hm
  have ma : m.a = g.a * h.a + g.b * h.c := rfl
  have mb : m.b = g.a * h.b + g.b * h.d := rfl
  have mc : m.c = g.c * h.a + g.d * h.c := rfl
  have md : m.d = g.c * h.b + g.d * h.d := rfl
  clear_value m
  rcases p with _ | z
  · by_cases hc : h.c = 0
    · have ha : h.a ≠ 0 := by intro ha; apply hDh; rw [ha, hc]; ring
      have hd : h.d ≠ 0 := by intro hd; apply hDh; rw [hd, hc]; ring
      by_cases hgc : g.c = 0
      · have hga : g.a ≠ 0 := by intro ha; apply hDg; rw [ha, hgc]; ring
        have hgd : g.d ≠ 0 := by intro hd; apply hDg; rw [hd, hgc]; ring
        have e1' : m.c = 0 := by rw [mc, hc, hgc]; ring
        simp only [mobiusDeriv, mobiusAct, if_pos hc, if_pos hgc, if_pos e1']
        rw [hdm, ma, hc, hgc]
        field_simp
        try ring
      · have e1' : m.c ≠ 0 := by rw [mc, hc]; simpa using mul_ne_zero hgc ha
        simp only [mobiusDeriv, mobiusAct, if_pos hc, if_neg hgc, if_neg e1']
        rw [hdm, mc, hc]
        field_simp
        try ring
    · by_cases hw : g.c * (h.a / h.c) + g.d = 0
      · have hgd : g.d = -(g.c * (h.a / h.c)) := by linear_combination hw
        have e1' : m.c = 0 := by rw [mc, hgd]; field_simp; ring
        simp only [mobiusDeriv, mobiusAct, if_neg hc, if_pos hw, if_pos e1']
        rw [hdm]
        have hDg' : g.a * g.d - g.b * g.c = -(g.c * (g.a * (h.a / h.c) + g.b)) := by
          rw [hgd]; ring
        have hx : g.a * (h.a / h.c) + g.b ≠ 0 := by
          intro e; apply hDg; rw [hDg', e]; ring
        have e2 : m.a = h.c * (g.a * (h.a / h.c) + g.b) := by rw [ma]; field_simp
        rw [e2, hDg']
        field_simp
        try ring
      · have e1' : m.c ≠ 0 := by
          have : m.c = h.c * (g.c * (h.a / h.c) + g.d) := by rw [mc]; field_simp
          rw [this]; exact mul_ne_zero hc hw
        simp only [mobiusDeriv, mobiusAct, if_neg hc, if_neg hw, if_neg e1']
        rw [hdm, mc]
        have : g.c * h.a + g.d * h.c = h.c * (g.c * (h.a / h.c) + g.d) := by field_simp
        rw [this]
        field_simp
        try ring
  · by_cases hz : h.c * z + h.d = 0
    · have hhd : h.d = -(h.c * z) := by linear_combination hz
      have hDh' : h.a * h.d - h.b * h.c = -(h.c * (h.a * z + h.b)) := by rw [hhd]; ring
      have hx : h.a * z + h.b ≠ 0 := by intro e; apply hDh; rw [hDh', e]; ring
      have hhc : h.c ≠ 0 := by intro e; apply hDh; rw [hhd, e]; ring
      have e1 : m.c * z + m.d = g.c * (h.a * z + h.b) := by rw [mc, md, hhd]; ring
      by_cases hgc : g.c = 0
      · have hga : g.a ≠ 0 := by intro ha; apply hDg; rw [ha, hgc]; ring
        have hgd : g.d ≠ 0 := by intro e; apply hDg; rw [e, hgc]; ring
        have e1' : m.c * z + m.d = 0 := by rw [e1, hgc, zero_mul]
        simp only [mobiusDeriv, mobiusAct, if_pos hz, if_pos hgc, if_pos e1']
        rw [hdm, mc, hgc, hDh']
        field_simp
        try ring
      · have e1' : m.c * z + m.d ≠ 0 := by rw [e1]; exact mul_ne_zero hgc hx
        simp only [mobiusDeriv, mobiusAct, if_pos hz, if_neg hgc, if_neg e1']
        rw [hdm, e1, hDh']
        field_simp
        try ring
    · have e1 : m.c * z + m.d =
          (h.c * z + h.d) * (g.c * ((h.a * z + h.b) / (h.c * z + h.d)) + g.d) := by
        rw [mc, md]; field_simp; ring
      by_cases hw : g.c * ((h.a * z + h.b) / (h.c * z + h.d)) + g.d = 0
      · have e1' : m.c * z + m.d = 0 := by rw [e1, hw, mul_zero]
        simp only [mobiusDeriv, mobiusAct, if_neg hz, if_pos hw, if_pos e1']
        rw [hdm]
        have hgd : g.d = -(g.c * ((h.a * z + h.b) / (h.c * z + h.d))) := by
          linear_combination hw
        have e3 : m.c = g.c * (h.a * h.d - h.b * h.c) / (h.c * z + h.d) := by
          have hz' : z * h.c + h.d ≠ 0 := by rwa [mul_comm]
          rw [mc, hgd]; field_simp; ring
        rw [e3]
        field_simp
        try ring
      · have e1' : m.c * z + m.d ≠ 0 := by
          rw [e1]; exact mul_ne_zero hz hw
        simp only [mobiusDeriv, mobiusAct, if_neg hz, if_neg hw, if_neg e1']
        rw [hdm, e1]
        field_simp
        try ring

lemma deriv_id (p : ProjLine K) : mobiusDeriv (mobiusId : Mobius K) p = 1 := by
  rcases p with _ | z <;> simp [mobiusDeriv, mobiusId]

lemma push_gauge {n : ℕ} {C : StableCurve K n} (φ : StableCurveAut C) {u v : PreTangent K C}
    (h : GaugeEquiv C u v) : GaugeEquiv C (preTangentPush φ u) (preTangentPush φ v) := by
  obtain ⟨X, h1, h2, h3, h4⟩ := h
  have h1' : ∀ j, u.dMark j - v.dMark j = pgl2Eval (X (C.markVert j)).1 (X (C.markVert j)).2.1
      (X (C.markVert j)).2.2 (C.markPos j) := h1
  have h2' : ∀ j, u.dNode0 j - v.dNode0 j = pgl2Eval (X (C.end0 j)).1 (X (C.end0 j)).2.1
      (X (C.end0 j)).2.2 (C.nodePos0 j) := h2
  have h3' : ∀ j, u.dNode1 j - v.dNode1 j = pgl2Eval (X (C.end1 j)).1 (X (C.end1 j)).2.1
      (X (C.end1 j)).2.2 (C.nodePos1 j) := h3
  refine ⟨fun w => adT (φ.compMap (φ.vertPerm.symm w)) (X (φ.vertPerm.symm w)), ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [preTangentPush]
    set j := φ.perm.symm i with hj
    have hi : i = φ.perm j := by rw [hj, Equiv.apply_symm_apply]
    clear_value j
    subst hi
    rw [φ.mark_vert_compat, Equiv.symm_apply_apply, ← mul_sub, h1' j, deriv_eval,
      φ.mark_pos_compat]
  · intro e
    simp only [preTangentPush]
    set e' := φ.edgePerm.symm e with he
    have hi : e = φ.edgePerm e' := by rw [he, Equiv.apply_symm_apply]
    clear_value e'
    subst hi
    have hc := φ.edge_compat e'
    cases hf : φ.edgeFlip e'
    · simp only [hf] at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      simp only [Bool.false_eq_true, if_false]
      rw [c1, Equiv.symm_apply_apply, ← mul_sub, h2' e', deriv_eval, c3]
    · simp only [hf] at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      simp only [if_true]
      rw [c1, Equiv.symm_apply_apply, ← mul_sub, h3' e', deriv_eval, c4]
  · intro e
    simp only [preTangentPush]
    set e' := φ.edgePerm.symm e with he
    have hi : e = φ.edgePerm e' := by rw [he, Equiv.apply_symm_apply]
    clear_value e'
    subst hi
    have hc := φ.edge_compat e'
    cases hf : φ.edgeFlip e'
    · simp only [hf] at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      simp only [Bool.false_eq_true, if_false]
      rw [c2, Equiv.symm_apply_apply, ← mul_sub, h3' e', deriv_eval, c4]
    · simp only [hf] at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      simp only [if_true]
      rw [c2, Equiv.symm_apply_apply, ← mul_sub, h2' e', deriv_eval, c3]
  · intro e
    simp only [preTangentPush, h4]

lemma push_comp {n : ℕ} {C : StableCurve K n} (φ ψ : StableCurveAut C) (u : PreTangent K C) :
    GaugeEquiv C (preTangentPush (stableCurveAutComp ψ φ) u)
      (preTangentPush ψ (preTangentPush φ u)) := by
  have cperm : (stableCurveAutComp ψ φ).edgePerm = φ.edgePerm.trans ψ.edgePerm := rfl
  have cflip : ∀ x, (stableCurveAutComp ψ φ).edgeFlip x =
      xor (φ.edgeFlip x) (ψ.edgeFlip (φ.edgePerm x)) := fun _ => rfl
  have cmap : ∀ v, (stableCurveAutComp ψ φ).compMap v =
      mobiusMul (ψ.compMap (φ.vertPerm v)) (φ.compMap v) := fun _ => rfl
  apply gauge_of_eq
  · intro i
    simp only [preTangentPush, stableCurveAutComp, Equiv.symm_trans_apply]
    set k := ψ.perm.symm i with hk
    set j := φ.perm.symm k with hj
    have hjk : k = φ.perm j := by rw [hj, Equiv.apply_symm_apply]
    clear_value j k
    subst hjk
    rw [deriv_mul, φ.mark_pos_compat j, ← φ.mark_vert_compat j]
    ring
  · intro e
    simp only [preTangentPush]
    rw [cperm, cflip, cmap, cmap, Equiv.symm_trans_apply]
    set f := ψ.edgePerm.symm e with hf
    set e' := φ.edgePerm.symm f with he
    have hfe : f = φ.edgePerm e' := by rw [he, Equiv.apply_symm_apply]
    clear_value e' f
    subst hfe
    have hc := φ.edge_compat e'
    cases h1 : φ.edgeFlip e' <;> cases h2 : ψ.edgeFlip (φ.edgePerm e') <;>
      simp only [h1] at hc <;> obtain ⟨c1, c2, c3, c4⟩ := hc <;>
      simp only [h1, h2, Bool.false_eq_true, if_false, if_true, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor]
    all_goals
      first
      | (rw [deriv_mul, c3, c1]; ring)
      | (rw [deriv_mul, c4, c2]; ring)
      | (rw [deriv_mul, c3, c2]; ring)
      | (rw [deriv_mul, c4, c1]; ring)
  · intro e
    simp only [preTangentPush]
    rw [cperm, cflip, cmap, cmap, Equiv.symm_trans_apply]
    set f := ψ.edgePerm.symm e with hf
    set e' := φ.edgePerm.symm f with he
    have hfe : f = φ.edgePerm e' := by rw [he, Equiv.apply_symm_apply]
    clear_value e' f
    subst hfe
    have hc := φ.edge_compat e'
    cases h1 : φ.edgeFlip e' <;> cases h2 : ψ.edgeFlip (φ.edgePerm e') <;>
      simp only [h1] at hc <;> obtain ⟨c1, c2, c3, c4⟩ := hc <;>
      simp only [h1, h2, Bool.false_eq_true, if_false, if_true, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor]
    all_goals
      first
      | (rw [deriv_mul, c3, c1]; ring)
      | (rw [deriv_mul, c4, c2]; ring)
      | (rw [deriv_mul, c3, c2]; ring)
      | (rw [deriv_mul, c4, c1]; ring)
  · intro e
    simp only [preTangentPush, stableCurveAutComp, Equiv.symm_trans_apply]
    set f := ψ.edgePerm.symm e with hf
    set e' := φ.edgePerm.symm f with he
    have hfe : f = φ.edgePerm e' := by rw [he, Equiv.apply_symm_apply]
    clear_value e' f
    subst hfe
    have hc := φ.edge_compat e'
    cases h1 : φ.edgeFlip e' <;> simp only [h1] at hc <;> obtain ⟨c1, c2, c3, c4⟩ := hc
    · rw [deriv_mul, deriv_mul, c3, c4, c1, c2]; ring
    · rw [deriv_mul, deriv_mul, c3, c4, c1, c2]; ring

lemma part5a (n : ℕ) (C : StableCurve K n) (φ ψ : StableCurveAut C)
          (u v : PreTangent K C) (c : K) :
        (GaugeEquiv C u v → GaugeEquiv C (preTangentPush φ u) (preTangentPush φ v)) ∧
        GaugeEquiv C (preTangentPush φ (preTangentAdd u v))
          (preTangentAdd (preTangentPush φ u) (preTangentPush φ v)) ∧
        GaugeEquiv C (preTangentPush φ (preTangentSmul c u))
          (preTangentSmul c (preTangentPush φ u)) ∧
        GaugeEquiv C (preTangentPush (stableCurveAutId C) u) u ∧
        GaugeEquiv C (preTangentPush (stableCurveAutComp ψ φ) u)
          (preTangentPush ψ (preTangentPush φ u)) := by
  refine ⟨push_gauge φ, ?_, ?_, ?_, push_comp φ ψ u⟩
  · apply gauge_of_eq <;> intro x <;> simp only [preTangentPush, preTangentAdd] <;>
      (try split_ifs) <;> ring
  · apply gauge_of_eq <;> intro x <;> simp only [preTangentPush, preTangentSmul] <;>
      (try split_ifs) <;> ring
  · apply gauge_of_eq <;> intro x <;>
      simp [preTangentPush, stableCurveAutId, deriv_id]


lemma reach_trans {m : ℕ} {e0 e1 : Fin m → Fin (m + 1)} {u v w : Fin (m + 1)}
    (h1 : DualReach e0 e1 u v) (h2 : DualReach e0 e1 v w) : DualReach e0 e1 u w := by
  induction h2 with
  | refl => exact h1
  | step _ hadj ih => exact DualReach.step ih hadj

lemma reach_symm {m : ℕ} {e0 e1 : Fin m → Fin (m + 1)} {u v : Fin (m + 1)}
    (h : DualReach e0 e1 u v) : DualReach e0 e1 v u := by
  induction h with
  | refl => exact DualReach.refl _
  | step _ hadj ih =>
    obtain ⟨e, he⟩ := hadj
    have hadj' : DualAdj e0 e1 _ _ := ⟨e, he.symm⟩
    exact reach_trans (DualReach.step (DualReach.refl _) hadj') ih

lemma path_reach (m : ℕ) (u v : Fin (m + 1)) :
    DualReach (fun e : Fin m => (⟨e.val, by omega⟩ : Fin (m + 1)))
      (fun e : Fin m => (⟨e.val + 1, by omega⟩ : Fin (m + 1))) u v := by
  have h0 : ∀ v : Fin (m + 1), DualReach (fun e : Fin m => (⟨e.val, by omega⟩ : Fin (m + 1)))
      (fun e : Fin m => (⟨e.val + 1, by omega⟩ : Fin (m + 1))) 0 v := by
    intro v
    obtain ⟨v, hv⟩ := v
    induction v with
    | zero => exact DualReach.refl _
    | succ k ih =>
      exact DualReach.step (ih (by omega)) ⟨⟨k, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact reach_trans (reach_symm (h0 u)) (h0 v)

def pathCurve (k : ℕ) (hk : 2 ≤ k) (hK : HasCharZero K) : StableCurve K (2 * k) where
  numEdges := k - 1
  end0 := fun e => ⟨e.val, by omega⟩
  end1 := fun e => ⟨e.val + 1, by omega⟩
  no_loop := fun e h => by simp [Fin.ext_iff] at h
  connected := path_reach (k - 1)
  markVert := fun i => ⟨i.val / 2, by omega⟩
  markPos := fun i => if i.val % 2 = 0 then some 1 else some (-1)
  nodePos0 := fun _ => some 0
  nodePos1 := fun _ => none
  mark_disj := by
    have h1 := one_ne_neg_one_of hK
    intro a b hv hp
    simp only [Fin.ext_iff] at hv ⊢
    split_ifs at hp with ha hb hb <;> simp_all <;> omega
  node0_disj := fun e1 e2 h _ => by simp [Fin.ext_iff] at h; exact Fin.ext h
  node1_disj := fun e1 e2 h _ => by simp [Fin.ext_iff] at h; exact Fin.ext h
  node01_disj := fun e1 e2 _ => by simp
  mark_node0_disj := by
    intro i e _
    split_ifs <;> simp
  mark_node1_disj := by
    intro i e _
    split_ifs <;> simp
  stable := by
    intro v
    simp only [countP_finRange]
    have hm : 1 < (Finset.univ.filter (fun i : Fin (2 * k) =>
        decide ((⟨i.val / 2, by omega⟩ : Fin (k - 1 + 1)) = v) = true)).card := by
      refine Finset.one_lt_card.mpr ⟨⟨2 * v.val, by omega⟩, ?_, ⟨2 * v.val + 1, by omega⟩, ?_, ?_⟩
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]; omega
      · simp [Fin.ext_iff]
    by_cases hv : v.val < k - 1
    · have he : 0 < (Finset.univ.filter (fun e : Fin (k - 1) =>
          decide ((⟨e.val, by omega⟩ : Fin (k - 1 + 1)) = v) = true)).card :=
        Finset.card_pos.mpr ⟨⟨v.val, hv⟩, by simp [Fin.ext_iff]⟩
      omega
    · have he : 0 < (Finset.univ.filter (fun e : Fin (k - 1) =>
          decide ((⟨e.val + 1, by omega⟩ : Fin (k - 1 + 1)) = v) = true)).card :=
        Finset.card_pos.mpr ⟨⟨v.val - 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
      omega

def partner {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

lemma partner_val_div {k : ℕ} (i : Fin (2 * k)) : (partner i).val / 2 = i.val / 2 := by
  simp only [partner]; split_ifs <;> omega

lemma partner_partner {k : ℕ} (i : Fin (2 * k)) : partner (partner i) = i := by
  apply Fin.ext; simp only [partner]; split_ifs <;> omega

def flipPerm (k : ℕ) (b : Fin (k - 1 + 1) → Bool) (hk : 2 ≤ k) : Equiv.Perm (Fin (2 * k)) :=
  Function.Involutive.toPerm (fun i => if b ⟨i.val / 2, by omega⟩ then partner i else i) (by
    intro i
    by_cases h : b ⟨i.val / 2, by omega⟩ = true
    · have h' : b ⟨(partner i).val / 2, by omega⟩ = true := by
        rw [show (⟨(partner i).val / 2, _⟩ : Fin (k - 1 + 1)) = ⟨i.val / 2, by omega⟩ from
          Fin.ext (partner_val_div i)]; exact h
      simp only [h, h', if_true, partner_partner]
    · simp only [h, Bool.false_eq_true, if_false])

lemma flipPerm_apply (k : ℕ) (b : Fin (k - 1 + 1) → Bool) (hk : 2 ≤ k) (i : Fin (2 * k)) :
    flipPerm k b hk i = if b ⟨i.val / 2, by omega⟩ then partner i else i := rfl

def pathAut (k : ℕ) (hk : 2 ≤ k) (hK : HasCharZero K) (b : Fin (k - 1 + 1) → Bool) :
    StableCurveAut (pathCurve (K := K) k hk hK) where
  perm := flipPerm k b hk
  vertPerm := Equiv.refl _
  edgePerm := Equiv.refl _
  edgeFlip := fun _ => false
  compMap := fun v => if b v then negMob else mobiusId
  mark_vert_compat := by
    intro i
    show (⟨(flipPerm k b hk i).val / 2, _⟩ : Fin (k - 1 + 1)) = ⟨i.val / 2, _⟩
    apply Fin.ext
    rw [flipPerm_apply]
    split_ifs
    · exact partner_val_div i
    · rfl
  mark_pos_compat := by
    intro i
    show mobiusAct (if b ⟨i.val / 2, by omega⟩ then negMob else mobiusId)
      (if i.val % 2 = 0 then some 1 else some (-1)) =
      (if (flipPerm k b hk i).val % 2 = 0 then some 1 else some (-1))
    rw [flipPerm_apply]
    by_cases h : b ⟨i.val / 2, by omega⟩ = true
    · simp only [h, if_true, partner]
      by_cases hp : i.val % 2 = 0
      · simp [hp, mobiusAct, negMob]; omega
      · simp [hp, mobiusAct, negMob]; omega
    · simp only [h, Bool.false_eq_true, if_false]
      split_ifs <;> simp [mobiusAct, mobiusId]
  edge_compat := by
    intro e
    refine ⟨rfl, rfl, ?_, ?_⟩
    · show mobiusAct (if b _ then negMob else mobiusId) (some (0 : K)) = some 0
      split_ifs <;> simp [mobiusAct, negMob, mobiusId]
    · show mobiusAct (if b _ then negMob else mobiusId) (none : ProjLine K) = none
      split_ifs <;> simp [mobiusAct, negMob, mobiusId]

lemma flipPerm_inj (k : ℕ) (hk : 2 ≤ k) : Function.Injective (fun b => flipPerm k b hk) := by
  intro b b' h
  funext v
  have hv2 : 2 * v.val < 2 * k := by have := v.isLt; omega
  have := congrArg (fun σ : Equiv.Perm (Fin (2 * k)) => (σ ⟨2 * v.val, hv2⟩).val) h
  simp only [flipPerm_apply, partner] at this
  have hv : (⟨(2 * v.val) / 2, by omega⟩ : Fin (k - 1 + 1)) = v := Fin.ext (by simp)
  rw [hv] at this
  cases hb : b v <;> cases hb' : b' v <;> simp [hb, hb'] at this ⊢

lemma part4d (hK : HasCharZero K) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (C : StableCurve K (2 * k)) (G : List (Equiv.Perm (Fin (2 * k)))),
      G.Nodup ∧ G.length = 2 ^ k ∧ ∀ σ ∈ G, InCurveIsotropy C σ := by
  refine ⟨pathCurve k hk hK,
    (Finset.univ : Finset (Fin (k - 1 + 1) → Bool)).toList.map (fun b => flipPerm k b hk),
    ?_, ?_, ?_⟩
  · exact (Finset.nodup_toList _).map (flipPerm_inj k hk)
  · simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    congr 1; omega
  · intro σ hσ
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hσ
    exact ⟨pathAut k hk hK b, rfl⟩


lemma act_ss {a b c d z w : K} (hdet : a * d - b * c ≠ 0) (h1 : c * z + d ≠ 0)
    (h2 : a * z + b = w * (c * z + d)) :
    mobiusAct (⟨a, b, c, d, hdet⟩ : Mobius K) (some z) = some w := by
  simp only [mobiusAct, if_neg h1, Option.some.injEq]
  rw [div_eq_iff h1]; exact h2

lemma act_sn {a b c d z : K} (hdet : a * d - b * c ≠ 0) (h1 : c * z + d = 0) :
    mobiusAct (⟨a, b, c, d, hdet⟩ : Mobius K) (some z) = none := by
  simp only [mobiusAct, if_pos h1]

lemma act_ns {a b c d w : K} (hdet : a * d - b * c ≠ 0) (h1 : c ≠ 0) (h2 : a = w * c) :
    mobiusAct (⟨a, b, c, d, hdet⟩ : Mobius K) none = some w := by
  simp only [mobiusAct, if_neg h1, Option.some.injEq]
  rw [div_eq_iff h1]; exact h2

lemma act_nn {a b c d : K} (hdet : a * d - b * c ≠ 0) (h1 : c = 0) :
    mobiusAct (⟨a, b, c, d, hdet⟩ : Mobius K) none = none := by
  simp only [mobiusAct, if_pos h1]

def cfgOct (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) : SmoothConfig K 6 where
  pts := ![some 0, none, some 1, some (-1), some iK, some (-iK)]
  inj := by
    have f0 : ((0) : K) ≠ (1) := by
      intro h; apply h2; linear_combination (-2) * h + (0) * hi
    have f1 : ((0) : K) ≠ (-1) := by
      intro h; apply h2; linear_combination (2) * h + (0) * hi
    have f2 : ((0) : K) ≠ (iK) := by
      intro h; apply h2; linear_combination (2*iK) * h + (2) * hi
    have f3 : ((0) : K) ≠ (-iK) := by
      intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi
    have f4 : ((1) : K) ≠ (-1) := by
      intro h; apply h2; linear_combination (1) * h + (0) * hi
    have f5 : ((1) : K) ≠ (iK) := by
      intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi
    have f6 : ((1) : K) ≠ (-iK) := by
      intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi
    have f7 : ((-1) : K) ≠ (iK) := by
      intro h; apply h2; linear_combination (iK - 1) * h + (1) * hi
    have f8 : ((-1) : K) ≠ (-iK) := by
      intro h; apply h2; linear_combination (-iK - 1) * h + (1) * hi
    have f9 : ((iK) : K) ≠ (-iK) := by
      intro h; apply h2; linear_combination (-iK) * h + (2) * hi
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact absurd h (by assumption) | exact absurd h.symm (by assumption)

def oct0P : Equiv.Perm (Fin 6) := ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩

lemma oct0 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct0P := by
  refine ⟨⟨(1), (0), (0), (1), (by intro h; apply h2; linear_combination (2) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (0)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_nn _ rfl
  · exact act_ss (z := (1)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)

def oct1P : Equiv.Perm (Fin 6) := ⟨![0, 1, 4, 5, 3, 2], ![0, 1, 5, 4, 2, 3], by decide, by decide⟩

lemma oct1 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct1P := by
  refine ⟨⟨(iK), (0), (0), (1), (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (0)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_nn _ rfl
  · exact act_ss (z := (1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (-1) * hi)

def oct2P : Equiv.Perm (Fin 6) := ⟨![2, 3, 1, 0, 4, 5], ![3, 2, 0, 1, 4, 5], by decide, by decide⟩

lemma oct2 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct2P := by
  refine ⟨⟨(1), (1), (-1), (1), (by intro h; apply h2; linear_combination (1) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-1)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (1) * hi)

def oct3P : Equiv.Perm (Fin 6) := ⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩

lemma oct3 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct3P := by
  refine ⟨⟨(-1), (0), (0), (1), (by intro h; apply h2; linear_combination (-2) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (0)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_nn _ rfl
  · exact act_ss (z := (1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)

def oct4P : Equiv.Perm (Fin 6) := ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩

lemma oct4 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct4P := by
  refine ⟨⟨(iK), (1), (-iK), (1), (by intro h; apply h2; linear_combination (-iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-1)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_sn (z := (-iK)) _ (by linear_combination (1) * hi)

def oct5P : Equiv.Perm (Fin 6) := ⟨![4, 5, 1, 0, 3, 2], ![3, 2, 5, 4, 0, 1], by decide, by decide⟩

lemma oct5 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct5P := by
  refine ⟨⟨(iK), (iK), (-1), (1), (by intro h; apply h2; linear_combination (-iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (-1) * hi)

def oct6P : Equiv.Perm (Fin 6) := ⟨![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], by decide, by decide⟩

lemma oct6 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct6P := by
  refine ⟨⟨(0), (1), (-1), (0), (by intro h; apply h2; linear_combination (2) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_sn (z := (0)) _ (by linear_combination (0) * hi)
  · exact act_ns (w := (0)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi) (by linear_combination (1) * hi)

def oct7P : Equiv.Perm (Fin 6) := ⟨![0, 1, 5, 4, 2, 3], ![0, 1, 4, 5, 3, 2], by decide, by decide⟩

lemma oct7 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct7P := by
  refine ⟨⟨(-iK), (0), (0), (1), (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (0)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_nn _ rfl
  · exact act_ss (z := (1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (-iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (1) * hi)

def oct8P : Equiv.Perm (Fin 6) := ⟨![2, 3, 0, 1, 5, 4], ![2, 3, 0, 1, 5, 4], by decide, by decide⟩

lemma oct8 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct8P := by
  refine ⟨⟨(-1), (1), (1), (1), (by intro h; apply h2; linear_combination (-1) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (-1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (1) * hi)

def oct9P : Equiv.Perm (Fin 6) := ⟨![4, 5, 3, 2, 0, 1], ![4, 5, 3, 2, 0, 1], by decide, by decide⟩

lemma oct9 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct9P := by
  refine ⟨⟨(-1), (iK), (-iK), (1), (by intro h; apply h2; linear_combination (-1) * h + (1) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-iK)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (1)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (-iK)) _ (by linear_combination (1) * hi)

def oct10P : Equiv.Perm (Fin 6) := ⟨![1, 0, 4, 5, 2, 3], ![1, 0, 4, 5, 2, 3], by decide, by decide⟩

lemma oct10 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct10P := by
  refine ⟨⟨(0), (1), (-iK), (0), (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_sn (z := (0)) _ (by linear_combination (0) * hi)
  · exact act_ns (w := (0)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (-2) * h + (2) * hi) (by linear_combination (1) * hi)

def oct11P : Equiv.Perm (Fin 6) := ⟨![3, 2, 1, 0, 5, 4], ![3, 2, 1, 0, 5, 4], by decide, by decide⟩

lemma oct11 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct11P := by
  refine ⟨⟨(-1), (-1), (-1), (1), (by intro h; apply h2; linear_combination (-1) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (1)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (-iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (-1) * hi)

def oct12P : Equiv.Perm (Fin 6) := ⟨![1, 0, 5, 4, 3, 2], ![1, 0, 5, 4, 3, 2], by decide, by decide⟩

lemma oct12 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct12P := by
  refine ⟨⟨(0), (iK), (-1), (0), (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_sn (z := (0)) _ (by linear_combination (0) * hi)
  · exact act_ns (w := (0)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi) (by linear_combination (0) * hi)

def oct13P : Equiv.Perm (Fin 6) := ⟨![3, 2, 0, 1, 4, 5], ![2, 3, 1, 0, 4, 5], by decide, by decide⟩

lemma oct13 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct13P := by
  refine ⟨⟨(-1), (1), (-1), (-1), (by intro h; apply h2; linear_combination (1) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-1)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (1)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (0)) _ (by intro h; apply h2; linear_combination (-1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (-1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (iK - 1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-iK - 1) * h + (1) * hi) (by linear_combination (1) * hi)

def oct14P : Equiv.Perm (Fin 6) := ⟨![2, 3, 5, 4, 1, 0], ![5, 4, 0, 1, 3, 2], by decide, by decide⟩

lemma oct14 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct14P := by
  refine ⟨⟨(-iK), (1), (iK), (1), (by intro h; apply h2; linear_combination (iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-1)) _ (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_sn (z := (iK)) _ (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (1) * hi) (by linear_combination (1) * hi)

def oct15P : Equiv.Perm (Fin 6) := ⟨![4, 5, 0, 1, 2, 3], ![2, 3, 4, 5, 0, 1], by decide, by decide⟩

lemma oct15 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct15P := by
  refine ⟨⟨(-iK), (iK), (1), (1), (by intro h; apply h2; linear_combination (iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (-1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (-iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (1) * hi)

def oct16P : Equiv.Perm (Fin 6) := ⟨![1, 0, 2, 3, 5, 4], ![1, 0, 2, 3, 5, 4], by decide, by decide⟩

lemma oct16 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct16P := by
  refine ⟨⟨(0), (1), (1), (0), (by intro h; apply h2; linear_combination (-2) * h + (0) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_sn (z := (0)) _ (by linear_combination (0) * hi)
  · exact act_ns (w := (0)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (1) * hi)

def oct17P : Equiv.Perm (Fin 6) := ⟨![3, 2, 5, 4, 0, 1], ![4, 5, 1, 0, 3, 2], by decide, by decide⟩

lemma oct17 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct17P := by
  refine ⟨⟨(-iK), (-1), (-iK), (1), (by intro h; apply h2; linear_combination (iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-1)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (1)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (-1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (1) * hi) (by linear_combination (-1) * hi)
  · exact act_sn (z := (-iK)) _ (by linear_combination (1) * hi)

def oct18P : Equiv.Perm (Fin 6) := ⟨![3, 2, 4, 5, 1, 0], ![5, 4, 1, 0, 2, 3], by decide, by decide⟩

lemma oct18 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct18P := by
  refine ⟨⟨(-iK), (1), (-iK), (-1), (by intro h; apply h2; linear_combination (-iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-1)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (1)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (iK)) _ (by intro h; apply h2; linear_combination (iK - 1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (-1)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-iK - 1) * h + (1) * hi) (by linear_combination (1) * hi)
  · exact act_sn (z := (iK)) _ (by linear_combination (-1) * hi)
  · exact act_ss (z := (-iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (-1) * h + (1) * hi) (by linear_combination (1) * hi)

def oct19P : Equiv.Perm (Fin 6) := ⟨![5, 4, 1, 0, 2, 3], ![3, 2, 4, 5, 1, 0], by decide, by decide⟩

lemma oct19 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct19P := by
  refine ⟨⟨(-iK), (-iK), (-1), (1), (by intro h; apply h2; linear_combination (iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (iK)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (-iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (1) * hi)

def oct20P : Equiv.Perm (Fin 6) := ⟨![5, 4, 0, 1, 3, 2], ![2, 3, 5, 4, 1, 0], by decide, by decide⟩

lemma oct20 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct20P := by
  refine ⟨⟨(-iK), (iK), (-1), (-1), (by intro h; apply h2; linear_combination (-iK) * h + (2) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (iK)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (1)) (w := (0)) _ (by intro h; apply h2; linear_combination (-1) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (-1)) _ (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (-1)) _ (by intro h; apply h2; linear_combination (iK - 1) * h + (1) * hi) (by linear_combination (-1) * hi)
  · exact act_ss (z := (-iK)) (w := (1)) _ (by intro h; apply h2; linear_combination (-iK - 1) * h + (1) * hi) (by linear_combination (1) * hi)

def oct21P : Equiv.Perm (Fin 6) := ⟨![4, 5, 2, 3, 1, 0], ![5, 4, 2, 3, 0, 1], by decide, by decide⟩

lemma oct21 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct21P := by
  refine ⟨⟨(1), (iK), (iK), (1), (by intro h; apply h2; linear_combination (1) * h + (1) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2*iK) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (1)) (w := (1)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (iK)) _ (by linear_combination (1) * hi)
  · exact act_ss (z := (-iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (1) * hi) (by linear_combination (0) * hi)

def oct22P : Equiv.Perm (Fin 6) := ⟨![5, 4, 2, 3, 0, 1], ![4, 5, 2, 3, 1, 0], by decide, by decide⟩

lemma oct22 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct22P := by
  refine ⟨⟨(1), (-iK), (-iK), (1), (by intro h; apply h2; linear_combination (1) * h + (1) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (iK)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (1)) (w := (1)) _ (by intro h; apply h2; linear_combination (iK + 1) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (1 - iK) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (1) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (-iK)) _ (by linear_combination (1) * hi)

def oct23P : Equiv.Perm (Fin 6) := ⟨![5, 4, 3, 2, 1, 0], ![5, 4, 3, 2, 1, 0], by decide, by decide⟩

lemma oct23 (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    InSmoothIsotropy (cfgOct h2 iK hi) oct23P := by
  refine ⟨⟨(1), (iK), (-iK), (-1), (by intro h; apply h2; linear_combination (-1) * h + (1) * hi)⟩, ?_⟩
  intro i; fin_cases i
  · exact act_ss (z := (0)) (w := (-iK)) _ (by intro h; apply h2; linear_combination (-2) * h + (0) * hi) (by linear_combination (0) * hi)
  · exact act_ns (w := (iK)) _ (by intro h; apply h2; linear_combination (2*iK) * h + (2) * hi) (by linear_combination (1) * hi)
  · exact act_ss (z := (1)) (w := (-1)) _ (by intro h; apply h2; linear_combination (iK - 1) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_ss (z := (-1)) (w := (1)) _ (by intro h; apply h2; linear_combination (-iK - 1) * h + (1) * hi) (by linear_combination (0) * hi)
  · exact act_sn (z := (iK)) _ (by linear_combination (-1) * hi)
  · exact act_ss (z := (-iK)) (w := (0)) _ (by intro h; apply h2; linear_combination (-1) * h + (1) * hi) (by linear_combination (0) * hi)

lemma part3b (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    ∃ (p : SmoothConfig K 6) (G : List (Equiv.Perm (Fin 6))),
      G.Nodup ∧ G.length = 24 ∧ ∀ σ ∈ G, InSmoothIsotropy p σ := by
  refine ⟨cfgOct h2 iK hi, [oct0P, oct1P, oct2P, oct3P, oct4P, oct5P, oct6P, oct7P, oct8P, oct9P, oct10P, oct11P, oct12P, oct13P, oct14P, oct15P, oct16P, oct17P, oct18P, oct19P, oct20P, oct21P, oct22P, oct23P], by decide, rfl, ?_⟩
  intro σ hσ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact oct0 h2 iK hi
  · exact oct1 h2 iK hi
  · exact oct2 h2 iK hi
  · exact oct3 h2 iK hi
  · exact oct4 h2 iK hi
  · exact oct5 h2 iK hi
  · exact oct6 h2 iK hi
  · exact oct7 h2 iK hi
  · exact oct8 h2 iK hi
  · exact oct9 h2 iK hi
  · exact oct10 h2 iK hi
  · exact oct11 h2 iK hi
  · exact oct12 h2 iK hi
  · exact oct13 h2 iK hi
  · exact oct14 h2 iK hi
  · exact oct15 h2 iK hi
  · exact oct16 h2 iK hi
  · exact oct17 h2 iK hi
  · exact oct18 h2 iK hi
  · exact oct19 h2 iK hi
  · exact oct20 h2 iK hi
  · exact oct21 h2 iK hi
  · exact oct22 h2 iK hi
  · exact oct23 h2 iK hi


lemma act_of_equiv {g h : Mobius K} (hgh : MobiusEquiv g h) (z : ProjLine K) :
    mobiusAct g z = mobiusAct h z := by
  obtain ⟨t, ht, ha, hb, hc, hd⟩ := hgh
  rcases z with _ | z
  · simp only [mobiusAct, hc, ha, mul_eq_zero, ht, false_or]
    split_ifs with h0
    · rfl
    · rw [mul_div_mul_left _ _ ht]
  · simp only [mobiusAct, ha, hb, hc, hd]
    have e1 : t * g.c * z + t * g.d = t * (g.c * z + g.d) := by ring
    have e2 : t * g.a * z + t * g.b = t * (g.a * z + g.b) := by ring
    rw [e1, e2]
    simp only [mul_eq_zero, ht, false_or]
    split_ifs with h0
    · rfl
    · rw [mul_div_mul_left _ _ ht]

open Classical in
noncomputable def mobFor {n : ℕ} (q : Fin n → ProjLine K)
    (t : Fin n × Fin n × Fin n × Fin n × Fin n × Fin n) : Mobius K :=
  if h : ∃ g : Mobius K, mobiusAct g (q t.1) = q t.2.2.2.1 ∧ mobiusAct g (q t.2.1) = q t.2.2.2.2.1 ∧
      mobiusAct g (q t.2.2.1) = q t.2.2.2.2.2 then Classical.choose h else mobiusId

lemma mobFor_spec {n : ℕ} (q : Fin n → ProjLine K) (hq : Function.Injective q)
    (a b c a' b' c' : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : Mobius K)
    (ha : mobiusAct g (q a) = q a') (hb : mobiusAct g (q b) = q b')
    (hc : mobiusAct g (q c) = q c') (z : ProjLine K) :
    mobiusAct (mobFor q (a, b, c, a', b', c')) z = mobiusAct g z := by
  have hex : ∃ g : Mobius K, mobiusAct g (q a) = q a' ∧ mobiusAct g (q b) = q b' ∧
      mobiusAct g (q c) = q c' := ⟨g, ha, hb, hc⟩
  have hdef : mobFor q (a, b, c, a', b', c') = Classical.choose hex := by
    simp only [mobFor]; rw [dif_pos hex]
  obtain ⟨k0, k1, k2⟩ := Classical.choose_spec hex
  have d01 : q a' ≠ q b' := by
    intro h; apply hab; apply hq; rw [← adj_act g (q a), ha, h, ← hb, adj_act]
  have d02 : q a' ≠ q c' := by
    intro h; apply hac; apply hq; rw [← adj_act g (q a), ha, h, ← hc, adj_act]
  have d12 : q b' ≠ q c' := by
    intro h; apply hbc; apply hq; rw [← adj_act g (q b), hb, h, ← hc, adj_act]
  obtain ⟨g0, -, -, -, hu⟩ := part1a (q a) (q b) (q c) (q a') (q b') (q c')
    (fun h => hab (hq h)) (fun h => hac (hq h)) (fun h => hbc (hq h)) d01 d02 d12
  rw [hdef, ← act_of_equiv (hu _ k0 k1 k2), act_of_equiv (hu g ha hb hc)]

lemma fixset_finite (h : Mobius K) (hm : ∃ z, mobiusAct h z ≠ z) :
    {y : K | mobiusAct h (some y) = some y}.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hs3⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨y1, y2, y3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs3
  have f1 : y1 ∈ ({y1, y2, y3} : Finset K) := by simp
  have f2 : y2 ∈ ({y1, y2, y3} : Finset K) := by simp
  have f3 : y3 ∈ ({y1, y2, y3} : Finset K) := by simp
  obtain ⟨hc, hb, hd⟩ := fix3 h (some y1) (some y2) (some y3) (by simpa using h12)
    (by simpa using h13) (by simpa using h23) (hs f1) (hs f2) (hs f3)
  obtain ⟨z, hz⟩ := hm
  exact hz (act_scalar h hc hb hd z)

lemma three_avoid {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
      c ≠ i ∧ c ≠ j := by
  have hcard : 3 ≤ (({i, j}ᶜ : Finset (Fin n))).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_two (a := i) (b := j); omega
  obtain ⟨s, hs, hs3⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs3
  have ha := hs (by simp : a ∈ ({a, b, c} : Finset _))
  have hb := hs (by simp : b ∈ ({a, b, c} : Finset _))
  have hc := hs (by simp : c ∈ ({a, b, c} : Finset _))
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
  exact ⟨a, b, c, hab, hac, hbc, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2⟩

lemma part2b (hK : HasCharZero K) (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : SmoothConfig K n, ∀ σ : Equiv.Perm (Fin n),
      InSmoothIsotropy p σ → σ = Equiv.refl (Fin n) := by
  have := charZero_of hK
  set q : Fin n → ProjLine K := fun i => some (i.val : K) with hqdef
  have hq : Function.Injective q := by
    intro a b h; simp only [hqdef, Option.some.injEq, Nat.cast_inj] at h; exact Fin.ext h
  set L : Fin n := ⟨n - 1, by omega⟩ with hL
  set T := Fin n × Fin n × Fin n × Fin n × Fin n × Fin n
  set BA : Set K := some ⁻¹' Set.range (fun r : T × Fin n => mobiusAct (mobFor q r.1) (q r.2))
  set BB : Set K := ⋃ r : T × Fin n,
    {y : K | mobiusAct (mobFor q r.1) (some y) = some y ∧ mobiusAct (mobFor q r.1) (q r.2) ≠ q r.2}
  set BC : Set K := Set.range (fun k : Fin n => (k.val : K))
  have hfin : (BA ∪ BB ∪ BC).Finite := by
    refine ((Set.Finite.preimage (Option.some_injective K).injOn (Set.finite_range _)).union
      (Set.finite_iUnion (fun r => ?_))).union (Set.finite_range _)
    by_cases hm : mobiusAct (mobFor q r.1) (q r.2) ≠ q r.2
    · exact (fixset_finite _ ⟨_, hm⟩).subset (fun y hy => hy.1)
    · convert Set.finite_empty
      ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; exact hm
  obtain ⟨x, hx⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or] at hx
  obtain ⟨⟨hxA, hxB⟩, hxC⟩ := hx
  set P : Fin n → ProjLine K := fun i => if i = L then some x else q i with hP
  have hPq : ∀ i, i ≠ L → P i = q i := fun i hi => by simp only [hP, if_neg hi]
  have hPL : P L = some x := by simp only [hP, if_pos rfl]
  have hPinj : Function.Injective P := by
    intro a b h
    by_cases ha : a = L <;> by_cases hb : b = L
    · rw [ha, hb]
    · rw [ha, hPL, hPq b hb] at h
      exact absurd ⟨b, (Option.some.inj h).symm⟩ hxC
    · rw [hb, hPL, hPq a ha] at h
      exact absurd ⟨a, Option.some.inj h⟩ hxC
    · rw [hPq a ha, hPq b hb] at h; exact hq h
  refine ⟨⟨P, hPinj⟩, fun σ ⟨g, hg⟩ => ?_⟩
  have hg' : ∀ i, mobiusAct g (P i) = P (σ i) := hg
  -- step 1 : σ L = L
  have hσL : σ L = L := by
    by_contra hne
    set i := σ.symm L with hi
    have hσi : σ i = L := by rw [hi, Equiv.apply_symm_apply]
    have hiL : i ≠ L := by intro h; apply hne; rw [← h, hσi, h]
    obtain ⟨a, b, c, hab, hac, hbc, hai, haL, hbi, hbL, hci, hcL⟩ := three_avoid hn i L
    have hσa : σ a ≠ L := by intro h; apply hai; apply σ.injective; rw [h, hσi]
    have hσb : σ b ≠ L := by intro h; apply hbi; apply σ.injective; rw [h, hσi]
    have hσc : σ c ≠ L := by intro h; apply hci; apply σ.injective; rw [h, hσi]
    have ka : mobiusAct g (q a) = q (σ a) := by rw [← hPq a haL, hg', hPq _ hσa]
    have kb : mobiusAct g (q b) = q (σ b) := by rw [← hPq b hbL, hg', hPq _ hσb]
    have kc : mobiusAct g (q c) = q (σ c) := by rw [← hPq c hcL, hg', hPq _ hσc]
    apply hxA
    refine ⟨((a, b, c, σ a, σ b, σ c), i), ?_⟩
    simp only
    rw [mobFor_spec q hq a b c _ _ _ hab hac hbc g ka kb kc, ← hPq i hiL, hg', hσi, hPL]
  -- step 2 : σ fixes everything
  ext k
  by_contra hk
  have hkL : k ≠ L := by intro h; apply hk; rw [h, hσL]; rfl
  have hσk : σ k ≠ L := by intro h; apply hkL; apply σ.injective; rw [h, hσL]
  obtain ⟨a, b, c, hab, hac, hbc, haL, -, hbL, -, hcL, -⟩ := three_avoid hn L L
  have hσa : σ a ≠ L := by intro h; apply haL; apply σ.injective; rw [h, hσL]
  have hσb : σ b ≠ L := by intro h; apply hbL; apply σ.injective; rw [h, hσL]
  have hσc : σ c ≠ L := by intro h; apply hcL; apply σ.injective; rw [h, hσL]
  have ka : mobiusAct g (q a) = q (σ a) := by rw [← hPq a haL, hg', hPq _ hσa]
  have kb : mobiusAct g (q b) = q (σ b) := by rw [← hPq b hbL, hg', hPq _ hσb]
  have kc : mobiusAct g (q c) = q (σ c) := by rw [← hPq c hcL, hg', hPq _ hσc]
  apply hxB
  refine Set.mem_iUnion.mpr ⟨((a, b, c, σ a, σ b, σ c), k), ?_, ?_⟩
  · simp only
    rw [mobFor_spec q hq a b c _ _ _ hab hac hbc g ka kb kc, ← hPL, hg', hσL]
  · simp only
    rw [mobFor_spec q hq a b c _ _ _ hab hac hbc g ka kb kc, ← hPq k hkL, hg', hPq _ hσk]
    rw [hPq k hkL]
    intro h; exact hk (congrArg Fin.val (hq h))


lemma deriv_scalar (g : Mobius K) (hc : g.c = 0) (hb : g.b = 0) (hd : g.d = g.a)
    (p : ProjLine K) : mobiusDeriv g p = 1 := by
  have ha : g.a ≠ 0 := by intro ha; apply g.det_ne; rw [ha, hc]; ring
  rcases p with _ | z
  · simp only [mobiusDeriv, hc, hb, hd, if_true]; field_simp; ring
  · simp only [mobiusDeriv, hc, hb, hd, zero_mul, zero_add, ha, if_false]; field_simp; ring

lemma deriv_adj_mul (h : Mobius K) (p : ProjLine K) :
    mobiusDeriv (adj h) (mobiusAct h p) * mobiusDeriv h p = 1 := by
  rw [← deriv_mul]
  apply deriv_scalar <;> simp only [mobiusMul, adj] <;> ring

lemma tangent_of_normal (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)) (hσ : ∀ i, σ (σ i) = i)
    (h g' : Mobius K)
    (hg' : ∀ i, mobiusAct g' (mobiusAct h (p.pts i)) = mobiusAct h (p.pts (σ i)))
    (Y : (Fin 4 → K) → K × K × K)
    (hY : ∀ U i, pgl2Eval (Y U).1 (Y U).2.1 (Y U).2.2 (mobiusAct h (p.pts i)) =
      mobiusDeriv g' (mobiusAct h (p.pts (σ i))) * U (σ i) - U i) :
    InSmoothIsotropy p σ ∧
    ∃ φ : StableCurveAut (smoothAsStable (by decide : 3 ≤ 4) p), φ.perm = σ ∧
      ∀ u : PreTangent K (smoothAsStable (by decide : 3 ≤ 4) p),
        GaugeEquiv (smoothAsStable (by decide : 3 ≤ 4) p) (preTangentPush φ u) u := by
  set g := mobiusMul (adj h) (mobiusMul g' h) with hg
  have hact : ∀ i, mobiusAct g (p.pts i) = p.pts (σ i) := by
    intro i; rw [hg, hcomp, hcomp, hg', adj_act]
  refine ⟨⟨g, hact⟩, ⟨σ, Equiv.refl _, Equiv.refl _, fun _ => false, fun _ => g,
    fun _ => rfl, hact, fun e => Fin.elim0 e⟩, rfl, ?_⟩
  intro u
  have hsymm : ∀ i, σ.symm i = σ i := by
    intro i; rw [Equiv.symm_apply_eq, hσ]
  set U : Fin 4 → K := fun i => mobiusDeriv h (p.pts i) * u.dMark i with hU
  refine ⟨fun _ => adT (adj h) (Y U), ?_, fun e => Fin.elim0 e, fun e => Fin.elim0 e,
    fun e => Fin.elim0 e⟩
  intro i
  show mobiusDeriv g (p.pts (σ.symm i)) * u.dMark (σ.symm i) - u.dMark i =
    pgl2Eval (adT (adj h) (Y U)).1 (adT (adj h) (Y U)).2.1 (adT (adj h) (Y U)).2.2 (p.pts i)
  rw [hsymm, ← adj_act h (p.pts i), ← deriv_eval, hY U i, hg, deriv_mul, deriv_mul, hcomp, hg',
    hσ]
  have k1 := deriv_adj_mul h (p.pts i)
  simp only [hU]
  linear_combination (u.dMark i) * k1

lemma act_inj (h : Mobius K) {p q : ProjLine K} (e : mobiusAct h p = mobiusAct h q) : p = q := by
  rw [← adj_act h p, e, adj_act]

lemma normalize4 (p : SmoothConfig K 4) : ∃ (h : Mobius K) (l : K),
    mobiusAct h (p.pts 0) = some 0 ∧ mobiusAct h (p.pts 1) = none ∧
    mobiusAct h (p.pts 2) = some 1 ∧ mobiusAct h (p.pts 3) = some l ∧ l ≠ 0 ∧ l ≠ 1 := by
  have d : ∀ i j : Fin 4, i ≠ j → p.pts i ≠ p.pts j := fun i j hij e => hij (p.inj e)
  obtain ⟨h, h0, h1, h2⟩ := normal_form (p.pts 0) (p.pts 1) (p.pts 2) (d 0 1 (by decide))
    (d 0 2 (by decide)) (d 1 2 (by decide))
  rcases h3 : mobiusAct h (p.pts 3) with _ | l
  · exact absurd (act_inj h (h3.trans h1.symm)) (d 3 1 (by decide))
  · refine ⟨h, l, h0, h1, h2, h3, ?_, ?_⟩
    · intro e; rw [e] at h3; exact d 3 0 (by decide) (act_inj h (h3.trans h0.symm))
    · intro e; rw [e] at h3; exact d 3 2 (by decide) (act_inj h (h3.trans h2.symm))

lemma v4_tangent (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinV4) :
    InSmoothIsotropy p σ ∧
    ∃ φ : StableCurveAut (smoothAsStable (by decide : 3 ≤ 4) p), φ.perm = σ ∧
      ∀ u : PreTangent K (smoothAsStable (by decide : 3 ≤ 4) p),
        GaugeEquiv (smoothAsStable (by decide : 3 ≤ 4) p) (preTangentPush φ u) u := by
  obtain ⟨h, l, q0, q1, q2, q3, hl0, hl1⟩ := normalize4 p
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hl1'' : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1)
  have hl1n : -1 + l ≠ 0 := by intro e; apply hl1'; linear_combination e
  have hA : 1 + -l ≠ 0 := by intro e; apply hl1'; linear_combination -e
  have hB : l + -1 ≠ 0 := by intro e; apply hl1'; linear_combination e
  have hC : -l + 1 ≠ 0 := by intro e; apply hl1'; linear_combination -e
  have fv : ∀ i, mobiusAct h (p.pts i) = (![some 0, none, some 1, some l] : Fin 4 → ProjLine K) i := by
    intro i; fin_cases i
    exacts [q0, q1, q2, q3]
  simp only [kleinV4, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · refine tangent_of_normal p _ (fun i => rfl) h mobiusId ?_ (fun _ => (0, 0, 0)) ?_
    · intro i; rw [act_scalar mobiusId rfl rfl rfl]; rfl
    · intro U i; rw [pgl2Eval_zero, deriv_id]; simp
  · refine tangent_of_normal p _ (by decide) h ⟨0, l, 1, 0, by simpa using hl0⟩ ?_
      (fun U => (l * U 1 - U 0, (-U 3 / l - U 2) - (l * U 1 - U 0) - (U 1 - U 0 / l),
        U 1 - U 0 / l)) ?_
    · intro i
      rw [fv, fv]
      fin_cases i <;> simp [mobiusAct, hl0, Equiv.swap_apply_def]
    · intro U i
      rw [fv, fv]
      fin_cases i <;> simp [mobiusDeriv, pgl2Eval, hl0, Equiv.swap_apply_def] <;>
        (try split_ifs) <;> (try field_simp [hl0, hl1', hl1'', hl1n, hA, hB, hC]) <;>
        first
        | ring1
        | (exfalso; simp_all; done)
        | (simp; done)
        | (generalize hw : (1 - l)⁻¹ = w; have hw' : w * (1 - l) = 1 := (by rw [← hw]; exact inv_mul_cancel₀ hl1''); linear_combination (U 3) * hw')
        | (simp_all; done)
  · refine tangent_of_normal p _ (by decide) h ⟨l, -l, 1, -l, by
        intro e; apply mul_ne_zero hl0 hl1''; linear_combination e⟩ ?_
      (fun U => (l / (1 - l) * U 2 - U 0,
        ((1 - l) / l * U 0 - U 2) - (l / (1 - l) * U 2 - U 0) - (U 3 / (l * (1 - l)) + U 1),
        U 3 / (l * (1 - l)) + U 1)) ?_
    · intro i
      rw [fv, fv]
      fin_cases i <;> simp [mobiusAct, hl0, hl1, hl1'', hl1n, hA, hB, hC, Equiv.swap_apply_def] <;>
        (try split_ifs) <;> (try field_simp [hl0, hl1', hl1'', hl1n, hA, hB, hC]) <;>
        first
        | ring1
        | (exfalso; simp_all; done)
        | (simp; done)
        | (generalize hw : (1 - l)⁻¹ = w; have hw' : w * (1 - l) = 1 := (by rw [← hw]; exact inv_mul_cancel₀ hl1''); linear_combination (U 3) * hw')
        | (simp_all; done)
    · intro U i
      rw [fv, fv]
      fin_cases i <;> simp [mobiusDeriv, pgl2Eval, hl0, hl1, hl1'', hl1n, hA, hB, hC, Equiv.swap_apply_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;>
        (try split_ifs) <;> (try field_simp [hl0, hl1', hl1'', hl1n, hA, hB, hC]) <;>
        first
        | ring1
        | (exfalso; simp_all; done)
        | (simp; done)
        | (generalize hw : (1 - l)⁻¹ = w; have hw' : w * (1 - l) = 1 := (by rw [← hw]; exact inv_mul_cancel₀ hl1''); linear_combination (U 3) * hw')
        | (simp_all; done)
  · refine tangent_of_normal p _ (by decide) h ⟨1, -l, 1, -1, by
        intro e; apply hl1'; linear_combination e⟩ ?_
      (fun U => (U 3 / (l - 1) - U 0,
        ((1 - l) * U 1 - U 2) - (U 3 / (l - 1) - U 0) - (U 2 / (l - 1) + U 1),
        U 2 / (l - 1) + U 1)) ?_
    · intro i
      rw [fv, fv]
      fin_cases i <;> simp [mobiusAct, hl0, hl1, hl1'', hl1n, hA, hB, hC, Equiv.swap_apply_def] <;>
        (try split_ifs) <;> (try field_simp [hl0, hl1', hl1'', hl1n, hA, hB, hC]) <;>
        first
        | ring1
        | (exfalso; simp_all; done)
        | (simp; done)
        | (generalize hw : (1 - l)⁻¹ = w; have hw' : w * (1 - l) = 1 := (by rw [← hw]; exact inv_mul_cancel₀ hl1''); linear_combination (U 3) * hw')
        | (simp_all; done)
    · intro U i
      rw [fv, fv]
      fin_cases i <;> simp [mobiusDeriv, pgl2Eval, hl0, hl1, hl1'', hl1n, hA, hB, hC, Equiv.swap_apply_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;>
        (try split_ifs) <;> (try field_simp [hl0, hl1', hl1'', hl1n, hA, hB, hC]) <;>
        first
        | ring1
        | (exfalso; simp_all; done)
        | (simp; done)
        | (generalize hw : (1 - l)⁻¹ = w; have hw' : w * (1 - l) = 1 := (by rw [← hw]; exact inv_mul_cancel₀ hl1''); linear_combination (U 3) * hw')
        | (simp_all; done)

def crf (a b c d : ProjLine K) : K :=
  match a, b, c, d with
  | some z0, some z1, some z2, some z3 => ((z3 - z0) * (z1 - z2)) / ((z3 - z2) * (z1 - z0))
  | none,    some z1, some z2, some z3 => (z1 - z2) / (z3 - z2)
  | some z0, none,    some z2, some z3 => (z3 - z0) / (z3 - z2)
  | some z0, some z1, none,    some z3 => (z3 - z0) / (z1 - z0)
  | some z0, some z1, some z2, none    => (z1 - z2) / (z1 - z0)
  | _,       _,       _,       _       => 0

lemma crf_v4 (a b c d : ProjLine K) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    crf b a d c = crf a b c d ∧ crf c d a b = crf a b c d ∧ crf d c b a = crf a b c d := by
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d <;>
    simp only [ne_eq, not_true_eq_false, Option.some.injEq, reduceCtorEq, not_false_eq_true]
      at hab hac had hbc hbd hcd <;>
    (try contradiction)
  all_goals
    simp only [crf]
    refine ⟨?_, ?_, ?_⟩
  all_goals
    (try have := sub_ne_zero.mpr hab); (try have := sub_ne_zero.mpr hac)
    (try have := sub_ne_zero.mpr had); (try have := sub_ne_zero.mpr hbc)
    (try have := sub_ne_zero.mpr hbd); (try have := sub_ne_zero.mpr hcd)
    (try have := sub_ne_zero.mpr (Ne.symm hab)); (try have := sub_ne_zero.mpr (Ne.symm hac))
    (try have := sub_ne_zero.mpr (Ne.symm had)); (try have := sub_ne_zero.mpr (Ne.symm hbc))
    (try have := sub_ne_zero.mpr (Ne.symm hbd)); (try have := sub_ne_zero.mpr (Ne.symm hcd))
    first
    | trivial
    | rfl
    | (field_simp; done)
    | (field_simp; ring1)
    | ring1

lemma part2a (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinV4) :
        InSmoothIsotropy p σ ∧
        crossRatio ⟨fun i => p.pts (σ i), p.inj.comp σ.injective⟩ = crossRatio p ∧
        ∃ φ : StableCurveAut (smoothAsStable (le_refl 3 |>.trans (by decide : 3 ≤ 4)) p),
          φ.perm = σ ∧
          ∀ u : PreTangent K (smoothAsStable (by decide : 3 ≤ 4) p),
            GaugeEquiv (smoothAsStable (by decide : 3 ≤ 4) p) (preTangentPush φ u) u := by
  obtain ⟨h1, h2⟩ := v4_tangent p σ hσ
  refine ⟨h1, ?_, h2⟩
  have d : ∀ i j : Fin 4, i ≠ j → p.pts i ≠ p.pts j := fun i j hij e => hij (p.inj e)
  obtain ⟨c1, c2, c3⟩ := crf_v4 (p.pts 0) (p.pts 1) (p.pts 2) (p.pts 3) (d 0 1 (by decide))
    (d 0 2 (by decide)) (d 0 3 (by decide)) (d 1 2 (by decide)) (d 1 3 (by decide))
    (d 2 3 (by decide))
  simp only [kleinV4, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · rfl
  · exact c1
  · exact c2
  · exact c3


section Tree
variable {m : ℕ} (e0 e1 : Fin m → Fin (m + 1))

def colv (e : Fin m) : Fin (m + 1) → ZMod 2 := Pi.single (e0 e) 1 + Pi.single (e1 e) 1

def vecO : Option (Fin m) → (Fin (m + 1) → ZMod 2)
  | none => Pi.single 0 1
  | some e => colv e0 e1 e

lemma two_single (v : Fin (m + 1)) :
    (Pi.single v 1 : Fin (m + 1) → ZMod 2) + Pi.single v 1 = 0 := by
  rw [← Pi.single_add]; rw [show (1 : ZMod 2) + 1 = 0 from rfl, Pi.single_zero]

lemma tree_surj (hconn : ∀ u v, DualReach e0 e1 u v) :
    Function.Surjective (Fintype.linearCombination (ZMod 2) (vecO e0 e1)) := by
  set Φ := Fintype.linearCombination (ZMod 2) (vecO e0 e1)
  have hvec : ∀ o, vecO e0 e1 o ∈ LinearMap.range Φ := by
    intro o
    refine ⟨Pi.single o 1, ?_⟩
    simp only [Φ, Fintype.linearCombination_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsing : ∀ v, (Pi.single v 1 : Fin (m + 1) → ZMod 2) ∈ LinearMap.range Φ := by
    intro v
    have hr := hconn 0 v
    induction hr with
    | refl => exact hvec none
    | step _ hadj ih =>
      obtain ⟨e, he | he⟩ := hadj
      · have := (LinearMap.range Φ).add_mem ih (hvec (some e))
        simp only [vecO, colv, he.1, he.2] at this
        rwa [← add_assoc, two_single, zero_add] at this
      · have := (LinearMap.range Φ).add_mem ih (hvec (some e))
        simp only [vecO, colv, he.1, he.2] at this
        rwa [add_comm (Pi.single _ 1) (Pi.single _ 1), ← add_assoc, two_single, zero_add] at this
  intro f
  have : f = ∑ v, f v • (Pi.single v 1 : Fin (m + 1) → ZMod 2) := by
    ext w; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact (LinearMap.range Φ).sum_mem (fun v _ => (LinearMap.range Φ).smul_mem _ (hsing v))

lemma tree_inj (hconn : ∀ u v, DualReach e0 e1 u v) :
    Function.Injective (Fintype.linearCombination (ZMod 2) (vecO e0 e1)) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (tree_surj e0 e1 hconn)
  simp [Module.finrank_fintype_fun_eq_card]

lemma tree_li (hconn : ∀ u v, DualReach e0 e1 u v) : LinearIndependent (ZMod 2) (colv e0 e1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set G : Option (Fin m) → ZMod 2 := fun o => match o with | none => 0 | some e => g e
  have hG : Fintype.linearCombination (ZMod 2) (vecO e0 e1) G =
      Fintype.linearCombination (ZMod 2) (vecO e0 e1) 0 := by
    rw [map_zero, Fintype.linearCombination_apply, Fintype.sum_option]
    simp only [G, vecO, zero_smul, zero_add]
    exact hg
  have := congrFun (tree_inj e0 e1 hconn hG) (some i)
  simpa [G] using this

lemma colv_apply (e : Fin m) (w : Fin (m + 1)) :
    colv e0 e1 e w = (if w = e0 e then 1 else 0) + (if w = e1 e then 1 else 0) := by
  simp [colv, Pi.single_apply]

end Tree

lemma sum_single_one {m : ℕ} (a : Fin (m + 1)) :
    ∑ w, (Pi.single a 1 : Fin (m + 1) → ZMod 2) w = 1 := by
  simp [Pi.single_apply]

lemma sum_colv {m : ℕ} (e0 e1 : Fin m → Fin (m + 1)) (e : Fin m) :
    ∑ w, colv e0 e1 e w = 0 := by
  simp only [colv, Pi.add_apply, Finset.sum_add_distrib, sum_single_one]; rfl

lemma part4b (n : ℕ) (C : StableCurve K n) (φ : StableCurveAut C) :
    (∃ v : Fin (C.numEdges + 1), φ.vertPerm v = v) ∨
    (∃ e : Fin C.numEdges, φ.edgePerm e = e) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hv, he⟩ := hcon
  have hcol : ∀ e, colv C.end0 C.end1 (φ.edgePerm e) =
      fun w => colv C.end0 C.end1 e (φ.vertPerm.symm w) := by
    intro e; funext w
    have hc := φ.edge_compat e
    cases hf : φ.edgeFlip e <;> simp only [hf] at hc <;> obtain ⟨c1, c2, -, -⟩ := hc <;>
      simp only [colv_apply, c1, c2, Equiv.symm_apply_eq] <;> ring
  set Φ := Fintype.linearCombination (ZMod 2) (vecO C.end0 C.end1)
  have hinj := tree_inj C.end0 C.end1 C.connected
  have hsurj := tree_surj C.end0 C.end1 C.connected
  obtain ⟨z, hz⟩ := hsurj (Pi.single (φ.vertPerm 0) 1 + Pi.single 0 1)
  have hz0 : z none = 0 := by
    have := congrArg (fun f : Fin (C.numEdges + 1) → ZMod 2 => ∑ w, f w) hz
    simp only [Φ, Fintype.linearCombination_apply, Fintype.sum_option, vecO, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib] at this
    rw [Finset.sum_comm] at this
    simp only [← Finset.mul_sum, sum_colv, sum_single_one, mul_zero, Finset.sum_const_zero,
      zero_add, mul_one] at this
    rw [add_zero] at this
    rw [this]; rfl
  let Q : (Option (Fin C.numEdges) → ZMod 2) →ₗ[ZMod 2] (Option (Fin C.numEdges) → ZMod 2) :=
    { toFun := fun g o => match o with
        | none => g none
        | some e => g (some (φ.edgePerm.symm e)) + z (some e) * g none
      map_add' := by
        intro g h; funext o; cases o <;> simp <;> ring
      map_smul' := by
        intro c g; funext o; cases o <;> simp <;> ring }
  let P : (Fin (C.numEdges + 1) → ZMod 2) →ₗ[ZMod 2] (Fin (C.numEdges + 1) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) φ.vertPerm.symm
  have hPQ : ∀ g, P (Φ g) = Φ (Q g) := by
    intro g
    funext w
    have L : P (Φ g) w = g none * (if w = φ.vertPerm 0 then 1 else 0) +
        ∑ e, g (some e) * colv C.end0 C.end1 e (φ.vertPerm.symm w) := by
      simp [P, Φ, LinearMap.funLeft_apply, Fintype.linearCombination_apply, Fintype.sum_option,
        vecO, Finset.sum_apply, Pi.single_apply, Equiv.symm_apply_eq]
    have R : Φ (Q g) w = g none * (if w = 0 then 1 else 0) +
        ∑ e, (g (some (φ.edgePerm.symm e)) + z (some e) * g none) * colv C.end0 C.end1 e w := by
      simp [Φ, Q, Fintype.linearCombination_apply, Fintype.sum_option, vecO, Finset.sum_apply,
        Pi.single_apply]
    have Z : ∑ e, z (some e) * colv C.end0 C.end1 e w =
        (if w = φ.vertPerm 0 then 1 else 0) + (if w = 0 then 1 else 0) := by
      have := congrFun hz w
      simpa [Φ, Fintype.linearCombination_apply, Fintype.sum_option, vecO, hz0, Finset.sum_apply,
        Pi.single_apply] using this
    have hre : ∑ e, g (some e) * colv C.end0 C.end1 e (φ.vertPerm.symm w) =
        ∑ e, g (some (φ.edgePerm.symm e)) * colv C.end0 C.end1 e w := by
      rw [← Equiv.sum_comp φ.edgePerm
        (fun e => g (some (φ.edgePerm.symm e)) * colv C.end0 C.end1 e w)]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [Equiv.symm_apply_apply, hcol]
    have hsplit : ∑ e, (g (some (φ.edgePerm.symm e)) + z (some e) * g none) *
        colv C.end0 C.end1 e w = ∑ e, g (some (φ.edgePerm.symm e)) * colv C.end0 C.end1 e w +
        g none * ∑ e, z (some e) * colv C.end0 C.end1 e w := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [L, R, hre, hsplit, Z]
    linear_combination (-(g none * (if w = 0 then 1 else 0))) * h2
  set Φe := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hconj : P = Φe.conj Q := by
    apply LinearMap.ext; intro f
    obtain ⟨g, rfl⟩ := hsurj f
    rw [LinearEquiv.conj_apply_apply]
    have : Φe.symm (Φ g) = g := Φe.symm_apply_apply g
    rw [this, hPQ]; rfl
  have htr := LinearMap.trace_conj' Q Φe
  rw [← hconj] at htr
  rw [LinearMap.trace_eq_matrix_trace (ZMod 2) (Pi.basisFun (ZMod 2) _),
    LinearMap.trace_eq_matrix_trace (ZMod 2) (Pi.basisFun (ZMod 2) _)] at htr
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr] at htr
  rw [Fintype.sum_option] at htr
  simp only [P, Q, LinearMap.funLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
    Equiv.symm_apply_eq, reduceCtorEq, if_false, mul_zero, add_zero, if_true,
    Option.some.injEq] at htr
  have h1 : ∀ x : Fin (C.numEdges + 1), (if x = φ.vertPerm x then (1 : ZMod 2) else 0) = 0 := by
    intro x; rw [if_neg (fun h => hv x h.symm)]
  have h2 : ∀ x : Fin C.numEdges, (if x = φ.edgePerm x then (1 : ZMod 2) else 0) = 0 := by
    intro x; rw [if_neg (fun h => he x h.symm)]
  simp only [h1, h2, Finset.sum_const_zero, zero_add] at htr
  exact absurd htr (by decide)


lemma two_single' {m : ℕ} (f : Fin (m + 1) → ZMod 2) : f + f = 0 := by
  funext w; simp only [Pi.add_apply, Pi.zero_apply]
  generalize f w = x; revert x; decide

lemma li_sum2 {m : ℕ} {e0 e1 : Fin m → Fin (m + 1)} (hli : LinearIndependent (ZMod 2) (colv e0 e1))
    {a b : Fin m} (h : colv e0 e1 a = colv e0 e1 b) : a = b := by
  by_contra hab
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0)) (by
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, h]
    exact two_single' _) a
  simp only [if_true] at this
  rw [if_neg hab] at this
  exact absurd this (by decide)

lemma li_sum4 {m : ℕ} {e0 e1 : Fin m → Fin (m + 1)} (hli : LinearIndependent (ZMod 2) (colv e0 e1))
    {a b c d : Fin m} (h : colv e0 e1 a + colv e0 e1 b + colv e0 e1 c + colv e0 e1 d = 0)
    (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a) : False := by
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0) +
      (if i = c then 1 else 0) + (if i = d then 1 else 0)) (by
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h) a
  simp [hb.symm, hc.symm, hd.symm] at this

lemma col_aut {n : ℕ} {C : StableCurve K n} (χ : StableCurveAut C) (e : Fin C.numEdges) :
    colv C.end0 C.end1 (χ.edgePerm e) =
      Pi.single (χ.vertPerm (C.end0 e)) 1 + Pi.single (χ.vertPerm (C.end1 e)) 1 := by
  have hc := χ.edge_compat e
  cases hf : χ.edgeFlip e <;> simp only [hf] at hc <;> obtain ⟨c1, c2, -, -⟩ := hc <;>
    simp only [colv, c1, c2]
  exact add_comm _ _

lemma mobEquiv_common {g h k : Mobius K} (h1 : MobiusEquiv g h) (h2 : MobiusEquiv g k) :
    MobiusEquiv h k := by
  obtain ⟨t, ht, a1, b1, c1, d1⟩ := h1
  obtain ⟨s, hs, a2, b2, c2, d2⟩ := h2
  refine ⟨s / t, div_ne_zero hs ht, ?_, ?_, ?_, ?_⟩ <;>
    [rw [a2, a1]; rw [b2, b1]; rw [c2, c1]; rw [d2, d1]] <;> field_simp

lemma colE {n : ℕ} {C : StableCurve K n} (χ : StableCurveAut C) (x : Fin C.numEdges)
    (w z : Fin (C.numEdges + 1))
    (hx : (C.end0 x = w ∧ C.end1 x = z) ∨ (C.end1 x = w ∧ C.end0 x = z)) :
    colv C.end0 C.end1 (χ.edgePerm x) = Pi.single (χ.vertPerm w) 1 + Pi.single (χ.vertPerm z) 1 := by
  rw [col_aut]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact add_comm _ _

set_option maxHeartbeats 1000000 in
lemma vert_eq (n : ℕ) (C : StableCurve K n) (φ ψ : StableCurveAut C) (hp : φ.perm = ψ.perm) :
    ∀ v, φ.vertPerm v = ψ.vertPerm v := by
  have hli := tree_li C.end0 C.end1 C.connected
  set A := Finset.univ.filter (fun v => φ.vertPerm v ≠ ψ.vertPerm v) with hA
  by_contra hcon
  push Not at hcon
  obtain ⟨v0, hv0⟩ := hcon
  have memA : ∀ v, v ∈ A ↔ φ.vertPerm v ≠ ψ.vertPerm v := by intro v; simp [hA]
  have hA0 : v0 ∈ A := (memA v0).mpr hv0
  have nomark : ∀ i, C.markVert i ∉ A := by
    intro i h; rw [memA] at h; apply h
    rw [← φ.mark_vert_compat, ← ψ.mark_vert_compat, hp]
  have key : ∀ v ∈ A, ∀ e e' : Fin C.numEdges, ∀ u u' : Fin (C.numEdges + 1),
      ((C.end0 e = v ∧ C.end1 e = u) ∨ (C.end1 e = v ∧ C.end0 e = u)) → u ∉ A →
      ((C.end0 e' = v ∧ C.end1 e' = u') ∨ (C.end1 e' = v ∧ C.end0 e' = u')) → u' ∉ A →
      e = e' := by
    intro v hv e e' u u' he hu he' hu'
    by_contra hne
    have hvu : v ≠ u := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => C.no_loop e (by rw [h1, h2, h])
      · exact fun h => C.no_loop e (by rw [h1, h2, h])
    have hvu' : v ≠ u' := by
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact fun h => C.no_loop e' (by rw [h1, h2, h])
      · exact fun h => C.no_loop e' (by rw [h1, h2, h])
    have hφu : ψ.vertPerm u = φ.vertPerm u := by
      by_contra h; exact hu ((memA u).mpr (Ne.symm h))
    have hφu' : ψ.vertPerm u' = φ.vertPerm u' := by
      by_contra h; exact hu' ((memA u').mpr (Ne.symm h))
    have hvA := (memA v).mp hv
    have n1 : φ.vertPerm v ≠ φ.vertPerm u := φ.vertPerm.injective.ne hvu
    have n2 : φ.vertPerm v ≠ φ.vertPerm u' := φ.vertPerm.injective.ne hvu'
    have cφe := colE φ e v u he
    have cψe := colE ψ e v u he
    have cφe' := colE φ e' v u' he'
    have cψe' := colE ψ e' v u' he'
    rw [hφu] at cψe
    rw [hφu'] at cψe'
    apply li_sum4 hli (a := φ.edgePerm e) (b := ψ.edgePerm e) (c := φ.edgePerm e')
      (d := ψ.edgePerm e')
    · rw [cφe, cψe, cφe', cψe']
      funext w
      simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply]
      split_ifs <;> decide
    · intro h
      have := congrFun (congrArg (colv C.end0 C.end1) h) (φ.vertPerm v)
      rw [cψe, cφe] at this
      simp [Pi.single_apply, hvA, n1, Ne.symm hvA] at this
    · intro h; exact hne (φ.edgePerm.injective h).symm
    · intro h
      have := congrFun (congrArg (colv C.end0 C.end1) h) (φ.vertPerm v)
      rw [cψe', cφe] at this
      simp [Pi.single_apply, hvA, n1, n2, Ne.symm hvA] at this
  set EA := Finset.univ.filter (fun e => C.end0 e ∈ A ∧ C.end1 e ∈ A) with hEA
  have hdeg : ∀ v ∈ A, 2 ≤ (EA.filter (fun e => C.end0 e = v)).card +
      (EA.filter (fun e => C.end1 e = v)).card := by
    intro v hv
    have hst := C.stable v
    have hm0 : (List.finRange n).countP (fun i => decide (C.markVert i = v)) = 0 := by
      rw [List.countP_eq_zero]
      intro i _ h
      simp only [decide_eq_true_eq] at h
      exact nomark i (h ▸ hv)
    rw [hm0, countP_finRange, countP_finRange] at hst
    simp only [decide_eq_true_eq, zero_add] at hst
    set S0 := Finset.univ.filter (fun e => C.end0 e = v)
    set S1 := Finset.univ.filter (fun e => C.end1 e = v)
    have c0 := Finset.card_filter_add_card_filter_not (s := S0) (fun e => C.end1 e ∈ A)
    have c1 := Finset.card_filter_add_card_filter_not (s := S1) (fun e => C.end0 e ∈ A)
    have e0 : S0.filter (fun e => C.end1 e ∈ A) = EA.filter (fun e => C.end0 e = v) := by
      ext e; simp only [S0, hEA, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hv, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    have e1 : S1.filter (fun e => C.end0 e ∈ A) = EA.filter (fun e => C.end1 e = v) := by
      ext e; simp only [S1, hEA, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1 ▸ hv⟩, h1⟩
      · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨h1, h2⟩
    have hout : (S0.filter (fun e => ¬ C.end1 e ∈ A) ∪ S1.filter (fun e => ¬ C.end0 e ∈ A)).card
        ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact key v hv x y _ _ (Or.inl ⟨hx1, rfl⟩) hx2 (Or.inl ⟨hy1, rfl⟩) hy2
      · exact key v hv x y _ _ (Or.inl ⟨hx1, rfl⟩) hx2 (Or.inr ⟨hy1, rfl⟩) hy2
      · exact key v hv x y _ _ (Or.inr ⟨hx1, rfl⟩) hx2 (Or.inl ⟨hy1, rfl⟩) hy2
      · exact key v hv x y _ _ (Or.inr ⟨hx1, rfl⟩) hx2 (Or.inr ⟨hy1, rfl⟩) hy2
    have hdisj : Disjoint (S0.filter (fun e => ¬ C.end1 e ∈ A))
        (S1.filter (fun e => ¬ C.end0 e ∈ A)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact C.no_loop e (h1.1.trans h2.1.symm)
    rw [Finset.card_union_of_disjoint hdisj] at hout
    rw [e0] at c0
    rw [e1] at c1
    omega
  have hsum : ∑ v ∈ A, ((EA.filter (fun e => C.end0 e = v)).card +
      (EA.filter (fun e => C.end1 e = v)).card) = 2 * EA.card := by
    rw [Finset.sum_add_distrib,
      ← Finset.card_eq_sum_card_fiberwise (f := C.end0) (fun e he => (Finset.mem_filter.mp he).2.1),
      ← Finset.card_eq_sum_card_fiberwise (f := C.end1) (fun e he => (Finset.mem_filter.mp he).2.2)]
    ring
  have hge : 2 * A.card ≤ 2 * EA.card := by
    rw [← hsum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hdeg
  have li' : LinearIndependent (ZMod 2) (fun e : EA => colv C.end0 C.end1 e.1) :=
    hli.comp Subtype.val Subtype.val_injective
  set W := (A.erase v0).image (fun v => (Pi.single v 1 : Fin (C.numEdges + 1) → ZMod 2) +
    Pi.single v0 1) with hW
  have mem : ∀ x ∈ A, (Pi.single x 1 : Fin (C.numEdges + 1) → ZMod 2) + Pi.single v0 1 ∈
      Submodule.span (ZMod 2) (W : Set (Fin (C.numEdges + 1) → ZMod 2)) := by
    intro x hx
    by_cases hx0 : x = v0
    · rw [hx0, two_single]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx0, hx⟩, rfl⟩))
  have hspan : Set.range (fun e : EA => colv C.end0 C.end1 e.1) ≤
      Submodule.span (ZMod 2) (W : Set (Fin (C.numEdges + 1) → ZMod 2)) := by
    rintro _ ⟨⟨e, he⟩, rfl⟩
    have h01 := (Finset.mem_filter.mp he).2
    have : colv C.end0 C.end1 e = (Pi.single (C.end0 e) 1 + Pi.single v0 1) +
        (Pi.single (C.end1 e) 1 + Pi.single v0 1) := by
      rw [add_add_add_comm, two_single, add_zero]; rfl
    simp only [this]
    exact Submodule.add_mem _ (mem _ h01.1) (mem _ h01.2)
  have hle := linearIndependent_le_span_aux' _ li' (W : Set _) hspan
  have hle2 : EA.card ≤ W.card := by simpa using hle
  have hW' : W.card ≤ A.card - 1 := by
    rw [← Finset.card_erase_of_mem hA0]; exact Finset.card_image_le
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨v0, hA0⟩
  omega

lemma part1b (n : ℕ) (C : StableCurve K n) (φ ψ : StableCurveAut C) (hp : φ.perm = ψ.perm) :
    StableCurveAutEquiv φ ψ := by
  have hli := tree_li C.end0 C.end1 C.connected
  have hV := vert_eq n C φ ψ hp
  have hE : ∀ e, φ.edgePerm e = ψ.edgePerm e := fun e =>
    li_sum2 hli (by rw [col_aut, col_aut, hV, hV])
  have hF : ∀ e, φ.edgeFlip e = ψ.edgeFlip e := by
    intro e
    have hc := φ.edge_compat e
    have hd := ψ.edge_compat e
    cases h1 : φ.edgeFlip e <;> cases h2 : ψ.edgeFlip e <;> simp only [h1, h2] at hc hd <;>
      (try rfl) <;>
      (exfalso; apply C.no_loop e; apply φ.vertPerm.injective; rw [← hc.1, hE, hd.1, hV])
  refine ⟨hp, Equiv.ext hV, Equiv.ext hE, funext hF, ?_⟩
  intro v
  set SM := (Finset.univ.filter (fun i => C.markVert i = v)).image C.markPos
  set S0 := (Finset.univ.filter (fun e => C.end0 e = v)).image C.nodePos0
  set S1 := (Finset.univ.filter (fun e => C.end1 e = v)).image C.nodePos1
  have cM : SM.card = (Finset.univ.filter (fun i => C.markVert i = v)).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hj
    exact C.mark_disj i j (hi.trans hj.symm) h
  have c0 : S0.card = (Finset.univ.filter (fun e => C.end0 e = v)).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hj
    exact C.node0_disj i j (hi.trans hj.symm) h
  have c1 : S1.card = (Finset.univ.filter (fun e => C.end1 e = v)).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hj
    exact C.node1_disj i j (hi.trans hj.symm) h
  have d1 : Disjoint SM S0 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [SM, S0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨i, hi, rfl⟩ := hp1
    obtain ⟨e, he, h⟩ := hp2
    exact C.mark_node0_disj i e (hi.trans he.symm) h.symm
  have d2 : Disjoint (SM ∪ S0) S1 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [SM, S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨e, he, rfl⟩ := hp2
    rcases hp1 with ⟨i, hi, h⟩ | ⟨e', he', h⟩
    · exact C.mark_node1_disj i e (hi.trans he.symm) h
    · exact C.node01_disj e' e (he'.trans he.symm) h
  have hcard : 2 < (SM ∪ S0 ∪ S1).card := by
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, cM, c0, c1]
    have := C.stable v
    rw [countP_finRange, countP_finRange, countP_finRange] at this
    simp only [decide_eq_true_eq] at this
    omega
  have agree : ∀ p ∈ SM ∪ S0 ∪ S1, mobiusAct (φ.compMap v) p = mobiusAct (ψ.compMap v) p := by
    intro p hp'
    simp only [SM, S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp'
    rcases hp' with (⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · subst hi; rw [φ.mark_pos_compat, ψ.mark_pos_compat, hp]
    · subst he
      have hc := φ.edge_compat e
      have hd := ψ.edge_compat e
      rw [← hF e] at hd
      cases h1 : φ.edgeFlip e <;> simp only [h1] at hc hd
      · rw [hc.2.2.1, hd.2.2.1, hE]
      · rw [hc.2.2.1, hd.2.2.1, hE]
    · subst he
      have hc := φ.edge_compat e
      have hd := ψ.edge_compat e
      rw [← hF e] at hd
      cases h1 : φ.edgeFlip e <;> simp only [h1] at hc hd
      · rw [hc.2.2.2, hd.2.2.2, hE]
      · rw [hc.2.2.2, hd.2.2.2, hE]
  obtain ⟨p0, h0, p1, h1, p2, h2, h01, h02, h12⟩ := Finset.two_lt_card.mp hcard
  set g := φ.compMap v
  obtain ⟨g0, -, -, -, hu⟩ := part1a p0 p1 p2 (mobiusAct g p0) (mobiusAct g p1) (mobiusAct g p2)
    h01 h02 h12 (fun h => h01 (act_inj g h)) (fun h => h02 (act_inj g h))
    (fun h => h12 (act_inj g h))
  exact mobEquiv_common (hu g rfl rfl rfl)
    (hu _ (agree p0 h0).symm (agree p1 h1).symm (agree p2 h2).symm)

theorem fullSol : type_of% @OMA.S_mo_485321.main := by
  refine ⟨fun K _ _ => ⟨?_, ?_, ?_, ?_⟩, fun K _ _ => ⟨?_, ?_⟩, fun K _ _ => ⟨?_, ?_⟩,
    fun K _ _ => ⟨?_, ?_, ?_, ?_⟩, fun K _ _ => ⟨?_, ?_, ?_⟩⟩
  · exact fun p0 p1 p2 q0 q1 q2 => part1a p0 p1 p2 q0 q1 q2
  · exact fun n C φ ψ hp => part1b n C φ ψ hp
  · exact fun n p σ => part1c n p σ
  · exact fun n hn p i j hij => part1c' n hn p i j hij
  · exact fun p σ hσ => part2a p σ hσ
  · exact fun hK n hn => part2b hK n hn
  · exact fun n p H => part3a n p H
  · exact fun h2 iK hi => part3b h2 iK hi
  · exact fun n C hn => part4a n C hn
  · exact fun n C φ => part4b n C φ
  · exact fun hK n hn i j hij => part4c hK n hn i j hij
  · exact fun hK k hk => part4d hK k hk
  · exact fun n C φ ψ u v c => part5a n C φ ψ u v c
  · exact fun hK n hn => part5b hK n hn
  · exact part5c

end OMA.X176w2C

theorem OMA.solution : type_of% @OMA.S_mo_485321.main := OMA.X176w2C.fullSol
