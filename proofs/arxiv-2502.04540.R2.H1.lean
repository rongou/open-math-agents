import OMAReductions.R_arxiv_2502_04540_R2
import Mathlib

/-!
# The sharp cop dichotomy for abelian groups

The metric preliminaries and the bottleneck-to-one-cop argument below are
adapted from @longvvy's merged weak dichotomy proof (PR #222589).
The clear row/column idea also appears in @ordinarybob's R2.H1 desk plan (2375069).
Here we construct the grids intrinsically, without the classification of abelian groups.
-/

namespace OMA.AbelianCops
open OMA.S_arxiv_2502_04540 OMA.R_arxiv_2502_04540_R2
/-! ### Cayley graph metric -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3d9431fe7cbe186d3e91a5db124e497763731411/proofs/arxiv-2502.04540.R1.H1.lean#L18-L82 (via LTS Wiki)

section CayleyBasics

variable {G : Type} [Group G] (S : Finset G)

def leftMulIso (g : G) : cayleyGraph S ≃g cayleyGraph S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by
    intro x y
    simp [cayleyGraph, mul_assoc]

lemma dist_left_mul (g x y : G) :
    (cayleyGraph S).dist (g * x) (g * y) = (cayleyGraph S).dist x y :=
  iso_dist (leftMulIso S g) x y

lemma cayley_reachable_one (hS : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    (cayleyGraph S).Reachable 1 x := by
  have hx : x ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    by_cases h1 : s = 1
    · subst h1; exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm h1, Or.inl (by simpa using hs)⟩
  | one => exact SimpleGraph.Reachable.refl 1
  | mul a b _ _ ha hb =>
    have h1 : (cayleyGraph S).Reachable (a * 1) (a * b) := hb.map (leftMulIso S a).toHom
    rw [mul_one] at h1
    exact ha.trans h1
  | inv a _ ha =>
    have h1 : (cayleyGraph S).Reachable (a⁻¹ * 1) (a⁻¹ * a) := ha.map (leftMulIso S a⁻¹).toHom
    rw [mul_one, inv_mul_cancel] at h1
    exact h1.symm

lemma cayley_connected (hS : Subgroup.closure (S : Set G) = ⊤) :
    (cayleyGraph S).Connected := by
  refine ⟨fun x y => (cayley_reachable_one S hS x).symm.trans (cayley_reachable_one S hS y)⟩

lemma dist_eq_zero_iff_eq (hS : Subgroup.closure (S : Set G) = ⊤) {x y : G} :
    (cayleyGraph S).dist x y = 0 ↔ x = y := by
  have hc := cayley_connected S hS
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  exact ⟨fun h => h.resolve_right (fun hn => hn (hc x y)), Or.inl⟩

lemma dist_triangle (hS : Subgroup.closure (S : Set G) = ⊤) (x y z : G) :
    (cayleyGraph S).dist x z ≤ (cayleyGraph S).dist x y + (cayleyGraph S).dist y z := by
  have hc := cayley_connected S hS
  obtain ⟨p, hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hc y z).exists_walk_length_eq_dist
  calc (cayleyGraph S).dist x z ≤ (p.append q).length := SimpleGraph.dist_le _
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = (cayleyGraph S).dist x y + (cayleyGraph S).dist y z := by rw [hp, hq]

lemma dist_adj_le (x y : G) (h : (cayleyGraph S).Adj x y) :
    (cayleyGraph S).dist x y ≤ 1 := by
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa using this

lemma dist_le_of_mem_support {x y z : G} (w : (cayleyGraph S).Walk x y)
    (hz : z ∈ w.support) : (cayleyGraph S).dist x z ≤ w.length := by
  classical
  have h1 := SimpleGraph.dist_le (w.takeUntil z hz)
  have h2 := SimpleGraph.Walk.length_takeUntil_le_length w hz
  exact h1.trans h2

end CayleyBasics
/-! ### Bottleneck property implies `WeakWin Γ 1` -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3d9431fe7cbe186d3e91a5db124e497763731411/proofs/arxiv-2502.04540.R1.H1.lean#L729-L1084 (via LTS Wiki)

section BottleneckWin

variable {G : Type} [Group G] (S : Finset G)

def Bottleneck (Δ : ℕ) : Prop :=
  ∀ (x y : G) (p : (cayleyGraph S).Walk x y),
    p.length = (cayleyGraph S).dist x y →
    ∀ m ∈ p.support, ∀ q : (cayleyGraph S).Walk x y,
      ∃ z ∈ q.support, (cayleyGraph S).dist z m ≤ Δ

lemma walk_getVert_dist_le (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∀ {x y : G} (p : (cayleyGraph S).Walk x y) (k : ℕ), k ≤ p.length →
      (cayleyGraph S).dist x (p.getVert k) ≤ k ∧
      (cayleyGraph S).dist (p.getVert k) y ≤ p.length - k := by
  intro x y p
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | @cons u v z huv rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.dist_self, le_refl, Nat.sub_zero, true_and]
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons huv rest)
    | succ k =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons,
        Nat.add_sub_add_right]
      have hk' : k ≤ rest.length := by simp at hk; omega
      obtain ⟨h1, h2⟩ := ih k hk'
      exact ⟨(dist_triangle S hS u v (rest.getVert k)).trans
        (Nat.add_le_add (dist_adj_le S u v huv) h1 |>.trans (by omega)), h2⟩

lemma geodesic_getVert_dist (hS : Subgroup.closure (S : Set G) = ⊤)
    {x y : G} (p : (cayleyGraph S).Walk x y) (hp : p.length = (cayleyGraph S).dist x y)
    (k : ℕ) (hk : k ≤ p.length) :
    (cayleyGraph S).dist x (p.getVert k) = k ∧
    (cayleyGraph S).dist (p.getVert k) y = p.length - k := by
  obtain ⟨h1, h2⟩ := walk_getVert_dist_le S hS p k hk
  have htri := dist_triangle S hS x (p.getVert k) y
  omega

lemma walk_getVert_pair_dist_le (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∀ {x y : G} (p : (cayleyGraph S).Walk x y) (i j : ℕ), i ≤ j → j ≤ p.length →
      (cayleyGraph S).dist (p.getVert i) (p.getVert j) ≤ j - i := by
  intro x y p
  induction p with
  | nil =>
    intro i j hij hj
    have hi0 : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; simp
  | @cons u v z huv rest ih =>
    intro i j hij hj
    cases i with
    | zero =>
      simpa using (walk_getVert_dist_le S hS (SimpleGraph.Walk.cons huv rest) j hj).1
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.add_sub_add_right]
        exact ih i j (by omega) (by simp at hj; omega)

lemma mem_support_iff_getVert {x y : G} (p : (cayleyGraph S).Walk x y) (u : G) :
    u ∈ p.support → ∃ k ≤ p.length, p.getVert k = u := by
  induction p with
  | nil =>
    intro hu
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    exact ⟨0, le_rfl, hu.symm⟩
  | @cons a b c hab rest ih =>
    intro hu
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, hget⟩ := ih hu'
      exact ⟨k + 1, by simp; omega, by simpa using hget⟩

/-- If every walk from `base` to `r` hits `B(c, Δ)` and a walk `w` from `r` to `r'` avoids
`B(c, Δ)`, then every walk from `base` to `r'` still hits `B(c, Δ)`. -/
lemma sep_preserved_by_walk {base c r r' : G} {Δ : ℕ}
    (hsep : ∀ q : (cayleyGraph S).Walk base r, ∃ z ∈ q.support, (cayleyGraph S).dist z c ≤ Δ)
    (w : (cayleyGraph S).Walk r r')
    (havoid : ∀ z ∈ w.support, Δ < (cayleyGraph S).dist c z) :
    ∀ q : (cayleyGraph S).Walk base r', ∃ z ∈ q.support, (cayleyGraph S).dist z c ≤ Δ := by
  intro q
  obtain ⟨z, hz, hdz⟩ := hsep (q.append w.reverse)
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hzq | hzw
  · exact ⟨z, hzq, hdz⟩
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzw
    have hlt := havoid z hzw
    rw [SimpleGraph.dist_comm] at hlt
    omega

/-- If every walk from `base` to `r` hits `B(c, Δ)` and `dist base c > R + Δ`, then any walk
starting at `r` that avoids `B(c, Δ)` stays strictly outside `B(base, R)`. -/
lemma sep_defends_ball (hS : Subgroup.closure (S : Set G) = ⊤)
    {base c r r' : G} {R Δ : ℕ}
    (hfar : R + Δ < (cayleyGraph S).dist base c)
    (hsep : ∀ q : (cayleyGraph S).Walk base r, ∃ z ∈ q.support, (cayleyGraph S).dist z c ≤ Δ)
    (w : (cayleyGraph S).Walk r r')
    (havoid : ∀ z ∈ w.support, Δ < (cayleyGraph S).dist c z) :
    ∀ x ∈ w.support, R < (cayleyGraph S).dist base x := by
  classical
  intro x hx
  by_contra hle
  push Not at hle
  obtain ⟨px, hpx⟩ := (cayley_connected S hS base x).exists_walk_length_eq_dist
  let q : (cayleyGraph S).Walk base r := px.append (w.takeUntil x hx).reverse
  obtain ⟨z, hz, hdz⟩ := hsep q
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hzp | hzw
  · have h1 := dist_le_of_mem_support S px hzp
    have htri := dist_triangle S hS base z c
    omega
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzw
    have hzw' := SimpleGraph.Walk.support_takeUntil_subset_support w hx hzw
    have hlt := havoid z hzw'
    rw [SimpleGraph.dist_comm] at hlt
    omega

/-- **Case 1**: If `cayleyGraph S` satisfies the bottleneck property with parameter `Δ`,
then one cop wins the weak game (`WeakWin (cayleyGraph S) 1`). -/
theorem bottleneck_implies_weakWin_one (hS : Subgroup.closure (S : Set G) = ⊤)
    {Δ : ℕ} (hB : Bottleneck S Δ) :
    WeakWin (cayleyGraph S) 1 := by
  classical
  let Γ := cayleyGraph S
  have hconn := cayley_connected S hS
  refine ⟨Nat.zero_lt_one, fun base => ?_⟩
  refine ⟨2 * Δ + 1, 2 * Δ + 1, by omega, by omega, fun rs R _ _ => ?_⟩
  -- Helper: given current cop position `c` and robber position `r`, choose the next cop move.
  let nextMove : G → G → ℕ → Move (cayleyGraph S) := fun c r t =>
    if _h1 : t < R + Δ + 1 then
      let p := Classical.choose (hconn base r).exists_walk_length_eq_dist
      if _h2 : t + 1 < p.length then
        let c' := p.getVert (t + 1)
        if _h3 : (cayleyGraph S).dist c c' ≤ 2 * Δ + 1 then
          ⟨c, c', Classical.choose (hconn c c').exists_walk_length_eq_dist⟩
        else
          ⟨c, c, SimpleGraph.Walk.nil⟩
      else
        ⟨c, c, SimpleGraph.Walk.nil⟩
    else
      ⟨c, c, SimpleGraph.Walk.nil⟩
  let copPosFold (start : G) (hist : List (Move (cayleyGraph S))) : G :=
    (hist.foldl (fun (acc : G × G × ℕ) (m : Move (cayleyGraph S)) =>
      let (c, r, t) := acc
      let c' := (nextMove c r t).arrival
      (c', m.arrival, t + 1)) (base, start, 0)).1
  let robberPosOf (start : G) (hist : List (Move (cayleyGraph S))) : G :=
    match hist.getLast? with
    | none => start
    | some m => m.arrival
  let strat : CopStrategy (cayleyGraph S) 1 :=
    { initial := fun _ => base
      move := fun start hist _ =>
        nextMove (copPosFold start hist) (robberPosOf start hist) hist.length }
  refine ⟨strat, fun start robber hleg => ?_⟩
  intro cops
  have hfold : ∀ t : ℕ,
      ((List.range t).map robber).foldl (fun (acc : G × G × ℕ) (m : Move (cayleyGraph S)) =>
        let (c, r, s) := acc
        ((nextMove c r s).arrival, m.arrival, s + 1)) (base, start, 0) =
      (position base (cops 0) t, position start robber t, t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hr : robberPosOf start ((List.range t).map robber) = position start robber t := by
        cases t with
        | zero => rfl
        | succ t' =>
          simp only [robberPosOf, List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            position]
      have hc : copPosFold start ((List.range t).map robber) = position base (cops 0) t := by
        simp only [copPosFold, ih]
      have hlen : ((List.range t).map robber).length = t := by simp
      have hmove : cops 0 t = nextMove (position base (cops 0) t) (position start robber t) t := by
        change strat.move start ((List.range t).map robber) 0 = _
        simp only [strat, hc, hr, hlen]
      simp only [position, hmove]
  have hcops_eq : ∀ t : ℕ,
      cops 0 t = nextMove (position base (cops 0) t) (position start robber t) t := by
    intro t
    have hr : robberPosOf start ((List.range t).map robber) = position start robber t := by
      cases t with
      | zero => rfl
      | succ t' =>
        simp only [robberPosOf, List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          position]
    have hc : copPosFold start ((List.range t).map robber) = position base (cops 0) t := by
      simp only [copPosFold, hfold t]
    have hlen : ((List.range t).map robber).length = t := by simp
    change strat.move start ((List.range t).map robber) 0 = _
    simp only [strat, hc, hr, hlen]
  have hnext_legal : ∀ c r t, (nextMove c r t).departure = c ∧ (nextMove c r t).walk.length ≤ 2 * Δ + 1 := by
    intro c r t
    dsimp only [nextMove]
    by_cases h1 : t < R + Δ + 1
    · rw [dif_pos h1]
      by_cases h2 : t + 1 < (Classical.choose (hconn base r).exists_walk_length_eq_dist).length
      · rw [dif_pos h2]
        by_cases h3 : (cayleyGraph S).dist c ((Classical.choose (hconn base r).exists_walk_length_eq_dist).getVert (t + 1)) ≤ 2 * Δ + 1
        · rw [dif_pos h3]
          refine ⟨rfl, ?_⟩
          have hw := Classical.choose_spec (hconn c ((Classical.choose (hconn base r).exists_walk_length_eq_dist).getVert (t + 1))).exists_walk_length_eq_dist
          dsimp only
          rw [hw]
          exact h3
        · rw [dif_neg h3]; exact ⟨rfl, by simp⟩
      · rw [dif_neg h2]; exact ⟨rfl, by simp⟩
    · rw [dif_neg h1]; exact ⟨rfl, by simp⟩
  have hcops_legal : ∀ i : Fin 1, LegalMoves (2 * Δ + 1) (strat.initial i) (cops i) := by
    intro i t
    fin_cases i
    change (cops 0 t).departure = position base (cops 0) t ∧ (cops 0 t).walk.length ≤ 2 * Δ + 1
    rw [hcops_eq t]
    exact hnext_legal _ _ _
  refine ⟨hcops_legal, ?_⟩
  by_cases hcap : Captured (2 * Δ + 1) start robber cops
  · exact Or.inl hcap
  · right
    have hno_cap_cop : ∀ t, ∀ x ∈ (cops 0 t).walk.support,
        2 * Δ + 1 < (cayleyGraph S).dist x (position start robber t) := by
      intro t x hx
      by_contra hle; push Not at hle
      exact hcap ⟨t, 0, Or.inl ⟨x, hx, hle⟩⟩
    have hno_cap_rob : ∀ t, ∀ x ∈ (robber t).walk.support,
        2 * Δ + 1 < (cayleyGraph S).dist (cops 0 t).arrival x := by
      intro t x hx
      by_contra hle; push Not at hle
      exact hcap ⟨t, 0, Or.inr ⟨x, hx, hle⟩⟩
    have hinv : ∀ t : ℕ,
        (cayleyGraph S).dist base (position base (cops 0) t) = min t (R + Δ + 1) ∧
        (∀ q : (cayleyGraph S).Walk base (position start robber t),
          ∃ z ∈ q.support, (cayleyGraph S).dist z (position base (cops 0) t) ≤ Δ) := by
      intro t
      induction t with
      | zero =>
        refine ⟨by simp [position], fun q => ⟨base, SimpleGraph.Walk.start_mem_support q, by simp [position]⟩⟩
      | succ t ih =>
        obtain ⟨hdist_t, hsep_t⟩ := ih
        set c := position base (cops 0) t
        set r := position start robber t
        have hrob_dep : (robber t).departure = r := (hleg t).1
        have hrob_avoid : ∀ x ∈ (robber t).walk.support, Δ < (cayleyGraph S).dist (cops 0 t).arrival x := by
          intro x hx
          have := hno_cap_rob t x hx
          omega
        by_cases h1 : t < R + Δ + 1
        · have hdist_c : (cayleyGraph S).dist base c = t := by rw [hdist_t]; omega
          set p := Classical.choose (hconn base r).exists_walk_length_eq_dist
          have hp : p.length = (cayleyGraph S).dist base r :=
            Classical.choose_spec (hconn base r).exists_walk_length_eq_dist
          obtain ⟨u, hu_supp, hdu⟩ := hsep_t p
          obtain ⟨k, hk_le, hku⟩ := mem_support_iff_getVert S p u hu_supp
          obtain ⟨hdk_left, hdk_right⟩ := geodesic_getVert_dist S hS p hp k hk_le
          rw [hku] at hdk_left hdk_right
          have h2 : t + 1 < p.length := by
            by_contra hle
            push Not at hle
            have htri1 := dist_triangle S hS base u c
            have htri2 := dist_triangle S hS c u r
            have hdu' : (cayleyGraph S).dist c u ≤ Δ := by rw [SimpleGraph.dist_comm]; exact hdu
            have hcr : (cayleyGraph S).dist c r ≤ 2 * Δ + 1 := by omega
            have hmem : c ∈ (cops 0 t).walk.support := by
              have hdep : (cops 0 t).departure = c := (hcops_legal 0 t).1
              rw [← hdep]
              exact SimpleGraph.Walk.start_mem_support _
            have hgt : 2 * Δ + 1 < (cayleyGraph S).dist c r := hno_cap_cop t c hmem
            omega
          set c' := p.getVert (t + 1)
          have h3 : (cayleyGraph S).dist c c' ≤ 2 * Δ + 1 := by
            have htri_u1 := dist_triangle S hS base u c
            have htri_u2 := dist_triangle S hS base c u
            have hdu' : (cayleyGraph S).dist c u ≤ Δ := by rw [SimpleGraph.dist_comm]; exact hdu
            have hdist_uc' : (cayleyGraph S).dist u c' ≤ Δ + 1 := by
              rw [← hku]
              by_cases hkt : k ≤ t + 1
              · exact (walk_getVert_pair_dist_le S hS p k (t + 1) hkt (by omega)).trans (by omega)
              · rw [SimpleGraph.dist_comm]
                exact (walk_getVert_pair_dist_le S hS p (t + 1) k (by omega) hk_le).trans (by omega)
            exact (dist_triangle S hS c u c').trans (by omega)
          have harr : (cops 0 t).arrival = c' := by
            rw [hcops_eq t]
            change (nextMove c r t).arrival = c'
            dsimp only [nextMove]
            rw [dif_pos h1, dif_pos h2, dif_pos h3]
          have hpos_succ : position base (cops 0) (t + 1) = c' := harr
          rw [hpos_succ]
          refine ⟨?_, ?_⟩
          · have hd' := (geodesic_getVert_dist S hS p hp (t + 1) (by omega)).1
            rw [hd']; omega
          · have hsep_c' : ∀ q : (cayleyGraph S).Walk base r, ∃ z ∈ q.support, (cayleyGraph S).dist z c' ≤ Δ :=
              hB base r p hp c' (SimpleGraph.Walk.getVert_mem_support p (t + 1))
            let hwalk : (cayleyGraph S).Walk r (position start robber (t + 1)) :=
              (robber t).walk.copy hrob_dep rfl
            have hwalk_supp : hwalk.support = (robber t).walk.support :=
              SimpleGraph.Walk.support_copy _ _ _
            have havoid' : ∀ z ∈ hwalk.support, Δ < (cayleyGraph S).dist c' z := by
              intro z hz
              rw [hwalk_supp] at hz
              rw [← harr]
              exact hrob_avoid z hz
            exact sep_preserved_by_walk S hsep_c' hwalk havoid'
        · have harr : (cops 0 t).arrival = c := by
            rw [hcops_eq t]
            change (nextMove c r t).arrival = c
            dsimp only [nextMove]
            rw [dif_neg h1]
          have hpos_succ : position base (cops 0) (t + 1) = c := harr
          rw [hpos_succ]
          refine ⟨by rw [hdist_t]; omega, ?_⟩
          let hwalk : (cayleyGraph S).Walk r (position start robber (t + 1)) :=
            (robber t).walk.copy hrob_dep rfl
          have hwalk_supp : hwalk.support = (robber t).walk.support :=
            SimpleGraph.Walk.support_copy _ _ _
          have havoid' : ∀ z ∈ hwalk.support, Δ < (cayleyGraph S).dist c z := by
            intro z hz
            rw [hwalk_supp] at hz
            rw [← harr]
            exact hrob_avoid z hz
          exact sep_preserved_by_walk S hsep_t hwalk havoid'
    refine ⟨R + Δ + 1, fun t ht x hx => ?_⟩
    obtain ⟨hdist_t, hsep_t⟩ := hinv t
    have hfar : R + Δ < (cayleyGraph S).dist base (position base (cops 0) t) := by rw [hdist_t]; omega
    have h1 : ¬ (t < R + Δ + 1) := by omega
    have harr : (cops 0 t).arrival = position base (cops 0) t := by
      rw [hcops_eq t]
      dsimp only [nextMove]
      rw [dif_neg h1]
    have hrob_dep : (robber t).departure = position start robber t := (hleg t).1
    let hwalk : (cayleyGraph S).Walk (position start robber t) (position start robber (t + 1)) :=
      (robber t).walk.copy hrob_dep rfl
    have hwalk_supp : hwalk.support = (robber t).walk.support :=
      SimpleGraph.Walk.support_copy _ _ _
    have hx' : x ∈ hwalk.support := by rw [hwalk_supp]; exact hx
    have havoid : ∀ z ∈ hwalk.support, Δ < (cayleyGraph S).dist (position base (cops 0) t) z := by
      intro z hz
      rw [hwalk_supp] at hz
      rw [← harr]
      have := hno_cap_rob t z hz
      omega
    exact sep_defends_ball S hS hfar hsep_t hwalk havoid x hx'

end BottleneckWin
end OMA.AbelianCops


namespace OMA.AbelianCops
open OMA.S_arxiv_2502_04540
/-! ### Straight powers of a generator

A shortest word can be sorted. If each letter admits a shortcut at some
power, the multiplicity of each letter in every shortest word is bounded.
-/

section Geometry
variable {G : Type} [CommGroup G] (S : Finset G)

lemma prodBound (hS : Subgroup.closure (S : Set G) = ⊤)
    (a b : G) : (cayleyGraph S).dist 1 (a * b) ≤ (cayleyGraph S).dist 1 a + (cayleyGraph S).dist 1 b := by
  have t := dist_triangle S hS 1 a (a*b)
  have e := dist_left_mul S a 1 b
  rw [mul_one] at e
  omega

lemma wordOfWalk (A : Finset G) (hA : ∀ a b, (cayleyGraph S).Adj a b → a⁻¹*b ∈ A)
    {x y : G} (p : (cayleyGraph S).Walk x y) :
    ∃ l : List G, (∀ a ∈ l, a ∈ A) ∧ l.length = p.length ∧ l.prod = x⁻¹*y := by
  induction p with
  | nil => exact ⟨[], by simp⟩
  | @cons x z y h p ih =>
    obtain ⟨l,hl,e,r⟩ := ih
    refine ⟨(x⁻¹*z)::l, ?_, by simp [e], by simp [r, mul_assoc]⟩
    simpa using And.intro (hA x z h) hl

lemma collectLetter (A : Finset G) [DecidableEq G] (a : G) (l : List G)
    (hl : ∀ x ∈ l, x ∈ insert a A) :
    ∃ (n : ℕ) (u : List G), (∀ x ∈ u, x ∈ A) ∧
      l.length = n + u.length ∧ l.prod = a^n * u.prod := by
  induction l with
  | nil => exact ⟨0, [], by simp⟩
  | cons x l ih =>
    simp only [List.forall_mem_cons, Finset.mem_insert] at hl
    obtain ⟨n,u,hu,e,r⟩ := ih (by simpa only [Finset.mem_insert] using hl.2)
    rcases hl.1 with h|h
    · subst x
      exact ⟨n+1,u,hu,by simp [e]; omega,by rw [List.prod_cons,r,pow_succ']; group⟩
    · exact ⟨n,x::u, by simpa using And.intro h hu, by simp [e, Nat.add_assoc],
        by simp only [List.prod_cons,r]; ac_rfl⟩

lemma sortedBound (hS : Subgroup.closure (S : Set G) = ⊤) (A : Finset G)
    (ha : ∀ a ∈ A, (cayleyGraph S).dist 1 a ≤ 1) (hs : ∀ a ∈ A, ∃ n : ℕ, (cayleyGraph S).dist 1 (a^n) < n) :
    ∃ B, ∀ l : List G, (∀ a ∈ l, a ∈ A) → (cayleyGraph S).dist 1 l.prod ≤ l.length ∧
      (l.length ≤ (cayleyGraph S).dist 1 l.prod → l.length ≤ B) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    rintro (_|⟨a,l⟩) hl <;> simp_all
    exact (hl a).1 rfl |>.elim
  | @insert a A _ ih =>
    obtain ⟨B,hB⟩ := ih (fun x hx => ha x (Finset.mem_insert_of_mem hx))
      (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨m,hm⟩ := hs a (by simp)
    have hpow (n : ℕ) : (cayleyGraph S).dist 1 (a^n) ≤ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        exact (prodBound S hS _ _).trans (Nat.add_le_add ih (ha a (by simp)))
    refine ⟨m+B, fun l hl => ?_⟩
    obtain ⟨n,u,hu,e,r⟩ := collectLetter A a l hl
    have hn := hpow n
    have ht := prodBound S hS (a^n) u.prod
    obtain ⟨h1,h2⟩ := hB u hu
    rw [r,e]
    refine ⟨by omega, fun h => ?_⟩
    by_cases hmn : m ≤ n
    · have h3 := prodBound S hS (a^m) (a^(n-m))
      rw [← pow_add, Nat.add_sub_of_le hmn] at h3
      have := hpow (n-m)
      omega
    · omega

lemma straightOrBounded (hS : Subgroup.closure (S : Set G) = ⊤) :
    (∃ g : G, ∀ n : ℕ, (cayleyGraph S).dist 1 (g^n) = n) ∨ ∃ B, ∀ x y, (cayleyGraph S).dist x y ≤ B := by
  classical
  let A := S ∪ S.image (fun a => a⁻¹)
  have ha (a : G) (h : a ∈ A) : (cayleyGraph S).dist 1 a ≤ 1 := by
    by_cases e : a = 1
    · simp [e]
    apply dist_adj_le
    refine ⟨Ne.symm e, ?_⟩
    simp only [inv_one, one_mul, mul_one]
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inl h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (by simpa)
  by_cases hs : ∀ a ∈ A, ∃ n : ℕ, (cayleyGraph S).dist 1 (a^n) < n
  · right
    obtain ⟨B,hB⟩ := sortedBound S hS A ha hs
    refine ⟨B, fun x y => ?_⟩
    obtain ⟨p,hp⟩ := (cayley_connected S hS x y).exists_walk_length_eq_dist
    have hA (a b : G) (h : (cayleyGraph S).Adj a b) : a⁻¹*b ∈ A := by
      apply Finset.mem_union.mpr
      exact h.2.imp_right fun h' => Finset.mem_image.mpr ⟨_,h',by simp⟩
    obtain ⟨l,hl,e,r⟩ := wordOfWalk S A hA p
    have t := (hB l hl).2
    have w := dist_left_mul S x 1 (x⁻¹*y)
    rw [mul_one, mul_inv_cancel_left] at w
    rw [r,e,hp,← w] at t
    exact t le_rfl
  · push Not at hs
    obtain ⟨a,ha',h⟩ := hs
    refine Or.inl ⟨a, fun n => le_antisymm ?_ (h n)⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (prodBound S hS _ _).trans (Nat.add_le_add ih (ha a ha'))

end Geometry
end OMA.AbelianCops


namespace OMA.AbelianCops
open OMA.S_arxiv_2502_04540

/-! ### A coarsely dense straight line gives bottlenecks -/
section Line
variable {G : Type} [CommGroup G] (S : Finset G)

lemma axisDist {g : G} (hg : ∀ n : ℕ, (cayleyGraph S).dist 1 (g^n) = n) (i j : ℤ) :
    (cayleyGraph S).dist (g^i) (g^j) = (j-i).natAbs := by
  have hn (a : ℤ) : (cayleyGraph S).dist 1 (g^a) = a.natAbs := by
    by_cases h : 0 ≤ a
    · have e : a = (a.natAbs : ℤ) := by omega
      rw [e, zpow_natCast, hg]
      omega
    · have e : a = -(a.natAbs : ℤ) := by omega
      have t := dist_left_mul S (g^a.natAbs) 1 ((g^a.natAbs)⁻¹)
      rw [mul_one, mul_inv_cancel, SimpleGraph.dist_comm, hg] at t
      conv_lhs => rw [e,zpow_neg,zpow_natCast]
      exact t.symm
  have t := dist_left_mul S (g^i) 1 (g^(j-i))
  rw [mul_one, ← zpow_add, add_sub_cancel, hn] at t
  exact t

lemma crossWalk (f : G → ℤ) (L : ℕ)
    (hf : ∀ x y, (cayleyGraph S).Adj x y → (f y - f x).natAbs ≤ L)
    {x y : G} (p : (cayleyGraph S).Walk x y) (t : ℤ)
    (h : f x ≤ t ∧ t ≤ f y ∨ f y ≤ t ∧ t ≤ f x) :
    ∃ z ∈ p.support, (t - f z).natAbs ≤ L := by
  induction p with
  | @nil x => exact ⟨x,by simp,by omega⟩
  | @cons x u y e p ih =>
    by_cases h' : f u ≤ t ∧ t ≤ f y ∨ f y ≤ t ∧ t ≤ f u
    · obtain ⟨z,hz,r⟩ := ih h'
      exact ⟨z, List.mem_cons_of_mem _ hz,r⟩
    · have := hf x u e
      exact ⟨x,by simp,by omega⟩

lemma nearInterval (x m y : ℤ) (D : ℕ)
    (h : (m-x).natAbs + (y-m).natAbs ≤ (y-x).natAbs + 6*D) :
    (m-x).natAbs ≤ 3*D ∨ (m-y).natAbs ≤ 3*D ∨
      x ≤ m ∧ m ≤ y ∨ y ≤ m ∧ m ≤ x := by omega

lemma lineDense (hS : Subgroup.closure (S : Set G) = ⊤)
    {g : G} (hg : ∀ n : ℕ, (cayleyGraph S).dist 1 (g^n) = n)
    (D : ℕ) (hD : ∀ x : G, ∃ i : ℤ, (cayleyGraph S).dist x (g^i) ≤ D) :
    Bottleneck S (5*D+1) := by
  choose f hf using hD
  have app (a b : G) : (cayleyGraph S).dist a b ≤ (f b - f a).natAbs + 2*D ∧
      (f b - f a).natAbs ≤ (cayleyGraph S).dist a b + 2*D := by
    have ax := axisDist S hg (f a) (f b)
    have h1 := dist_triangle S hS a (g^f a) b
    have h2 := dist_triangle S hS (g^f a) (g^f b) b
    have h3 := dist_triangle S hS (g^f a) a (g^f b)
    have h4 := dist_triangle S hS a b (g^f b)
    rw [SimpleGraph.dist_comm (u := g^f b) (v := b)] at h2
    rw [SimpleGraph.dist_comm (u := g^f a) (v := a)] at h3
    have := hf a
    have := hf b
    omega
  intro x y p hp m hm q
  obtain ⟨i,hi,rfl⟩ := mem_support_iff_getVert S p m hm
  obtain ⟨ha,hb⟩ := geodesic_getVert_dist S hS p hp i hi
  have h1 := app x (p.getVert i)
  have h2 := app (p.getVert i) y
  have h3 := app x y
  have h4 := nearInterval (f x) (f (p.getVert i)) (f y) D (by omega)
  rcases h4 with h|h|h
  · exact ⟨x,q.start_mem_support, by omega⟩
  · have := app y (p.getVert i)
    exact ⟨y,q.end_mem_support,by omega⟩
  · have step (a b : G) (hab : (cayleyGraph S).Adj a b) :
        (f b - f a).natAbs ≤ 2*D+1 := by
      have := dist_adj_le S a b hab
      have := app a b
      omega
    obtain ⟨z,hz,he⟩ := crossWalk S f _ step q _ h
    have := app z (p.getVert i)
    exact ⟨z,hz,by omega⟩

end Line
end OMA.AbelianCops


namespace OMA.AbelianCops
open OMA.S_arxiv_2502_04540

/-! ### Grids from shortest coset representatives

Choose a shortest representative y of a coset far from the axis. Two
vertices on a geodesic from 1 to y cannot get any closer by translating
one along the axis. This controls the vertical coordinate. The triangle
inequality then controls the horizontal coordinate with a factor of two.
-/

section GridConstruction
variable {G : Type} [CommGroup G] (S : Finset G)

/-- The first coordinate labels a lane. The second runs along that lane. -/
structure Board (N : ℕ) where
  pt : Bool → ℕ → ℕ → G
  flip : ∀ b i j, pt b i j = pt (!b) j i
  close : ∀ b i j, i ≤ N → j ≤ N → (cayleyGraph S).dist 1 (pt b i j) ≤ 2*N
  along : ∀ b i j v, j ≤ N → v ≤ N → (cayleyGraph S).dist (pt b i j) (pt b i v) ≤ Nat.dist j v
  apart : ∀ b i j u v, i ≤ N → j ≤ N → u ≤ N → v ≤ N →
    i ≤ u + 2 * (cayleyGraph S).dist (pt b i j) (pt b u v)

lemma shortestRep (g : G) (x : G) :
    ∃ y : G, (∃ i : ℤ, (cayleyGraph S).dist 1 y = (cayleyGraph S).dist (g^i) x) ∧ ∀ i : ℤ, (cayleyGraph S).dist 1 y ≤ (cayleyGraph S).dist (g^i) y := by
  classical
  have ex : ∃ n, ∃ i : ℤ, (cayleyGraph S).dist (g^i) x = n := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  have e := dist_left_mul S (g^i) 1 ((g^i)⁻¹*x)
  rw [mul_one,mul_inv_cancel_left] at e
  refine ⟨_,⟨i,e.symm⟩,fun j => ?_⟩
  rw [← e,hi, ← dist_left_mul S (g^i) (g^j) _, mul_inv_cancel_left, ← zpow_add]
  exact Nat.find_min' ex ⟨i+j,rfl⟩

lemma gridExists (hS : Subgroup.closure (S : Set G) = ⊤)
    {g : G} (hg : ∀ n : ℕ, (cayleyGraph S).dist 1 (g^n) = n)
    (hn : ¬ ∃ D : ℕ, ∀ x : G, ∃ i : ℤ, (cayleyGraph S).dist x (g^i) ≤ D)
    (N : ℕ) : Nonempty (Board S N) := by
  push Not at hn
  obtain ⟨x,hx⟩ := hn N
  obtain ⟨y,⟨a,ha⟩,hy⟩ := shortestRep S g x
  obtain ⟨p,hp⟩ := (cayley_connected S hS 1 y).exists_walk_length_eq_dist
  have hl : N ≤ p.length := by
    rw [hp,ha,SimpleGraph.dist_comm]
    exact (hx a).le
  let z := p.getVert
  let X := fun i j : ℕ => g^(i : ℤ) * z j
  have radial (j) (hj : j ≤ N) : (cayleyGraph S).dist 1 (z j) = j ∧ (cayleyGraph S).dist (z j) y = p.length-j :=
    geodesic_getVert_dist S hS p hp j (hj.trans hl)
  have hor (i u j : ℕ) : (cayleyGraph S).dist (X i j) (X u j) = Nat.dist i u := by
    dsimp only [X]
    rw [mul_comm _ (z j), mul_comm _ (z j),dist_left_mul,axisDist S hg]
    unfold Nat.dist
    omega
  have vert (i j v : ℕ) (hj : j ≤ N) (hv : v ≤ N) :
      (cayleyGraph S).dist (X i j) (X i v) ≤ Nat.dist j v := by
    dsimp only [X,z]
    rw [dist_left_mul]
    unfold Nat.dist
    rcases le_total j v with h|h
    · have := walk_getVert_pair_dist_le S hS p j v h (hv.trans hl)
      omega
    · rw [SimpleGraph.dist_comm]
      have := walk_getVert_pair_dist_le S hS p v j h (hj.trans hl)
      omega
  have left (i j : ℕ) (hj : j ≤ N) : (cayleyGraph S).dist (g^(i : ℤ)) (X i j) = j := by
    simpa only [X, mul_one, (radial j hj).1] using dist_left_mul S (g^(i : ℤ)) 1 (z j)
  have lower (i j u v : ℕ) (hj : j ≤ N) (hv : v ≤ N) :
      j ≤ v + (cayleyGraph S).dist (X i j) (X u v) := by
    have e := hy ((u : ℤ) - i)
    rw [← dist_left_mul S (g^(i : ℤ)) (g^((u : ℤ) - i)) y, ← zpow_add, add_sub_cancel] at e
    have e1 := dist_triangle S hS (g^(u : ℤ)) (X u v) (g^(i : ℤ)*y)
    have e2 := dist_triangle S hS (X u v) (X i j) (g^(i : ℤ)*y)
    have e3 : (cayleyGraph S).dist (X i j) (g^(i : ℤ)*y) = p.length-j := by
      dsimp only [X]
      rw [dist_left_mul, (radial j hj).2]
    rw [left u v hv] at e1
    rw [SimpleGraph.dist_comm (u := X u v) (v := X i j),e3] at e2
    omega
  have upper (i j u v : ℕ) (hj : j ≤ N) (hv : v ≤ N) :
      i ≤ u + 2 * (cayleyGraph S).dist (X i j) (X u v) := by
    have t := dist_triangle S hS (X i j) (X u v) (X u j)
    rw [hor] at t
    have t1 := lower i j u v hj hv
    have t2 := lower u v i j hv hj
    rw [SimpleGraph.dist_comm] at t2
    have t3 := vert u v j hv hj
    unfold Nat.dist at t t3
    omega
  have bounded (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) : (cayleyGraph S).dist 1 (X i j) ≤ 2*N := by
    have h := dist_triangle S hS 1 (g^(i : ℤ)) (X i j)
    rw [left i j hj, zpow_natCast,hg] at h
    omega
  refine ⟨⟨fun b i j => if b then X i j else X j i, ?_, ?_, ?_, ?_⟩⟩
  · intro b i j
    cases b <;> rfl
  · intro b i j hi hj
    cases b
    · exact bounded j i hj hi
    · exact bounded i j hi hj
  · intro b i j v hj hv
    cases b
    · exact (hor j v i).le
    · exact vert i j v hj hv
  · intro b i j u v hi hj hu hv
    cases b
    · change i ≤ u + 2 * (cayleyGraph S).dist (X j i) (X v u)
      have := lower j i v u hi hu
      omega
    · exact upper i j u v hj hv

end GridConstruction
end OMA.AbelianCops


namespace OMA.AbelianCops
open OMA.S_arxiv_2502_04540

/-! ### An invariant for evading any history-dependent cop strategy

Choose a legal move even outside the invariant. This lets us invoke the
legality clause of HasWinningStrategy before reasoning about the actual
cop moves. Inside the invariant, a buffer of c+s protects both walks.
-/

section Evasion
variable {G : Type} [CommGroup G] (S : Finset G)

lemma escape (hS : Subgroup.closure (S : Set G) = ⊤)
    {k c s r R : ℕ} (P : (Fin k → G) → G → Prop)
    (initial : ∀ a, ∃ x, P a x)
    (next : ∀ a x, P a x → (cayleyGraph S).dist 1 x ≤ R ∧ (∀ i, r+c+s < (cayleyGraph S).dist (a i) x) ∧
      ∃ y, (cayleyGraph S).dist x y ≤ s ∧ ∀ b : Fin k → G, (∀ i, (cayleyGraph S).dist (a i) (b i) ≤ c) → P b y) :
    ¬ HasWinningStrategy (cayleyGraph S) k 1 c s r R := by
  classical
  rintro ⟨strat,win⟩
  obtain ⟨start,hstart⟩ := initial strat.initial
  have act (a : Fin k → G) (x : G) :
      ∃ m : (Move (cayleyGraph S)), m.departure = x ∧ m.walk.length ≤ s ∧
        (P a x → ∀ b : Fin k → G, (∀ i, (cayleyGraph S).dist (a i) (b i) ≤ c) → P b m.arrival) := by
    by_cases h : P a x
    · obtain ⟨y,hxy,hy⟩ := (next a x h).2.2
      obtain ⟨w,hw⟩ := (cayley_connected S hS x y).exists_walk_length_eq_dist
      exact ⟨⟨x,y,w⟩,rfl,hw.le.trans hxy,fun _ => hy⟩
    · exact ⟨⟨x,x,.nil⟩,rfl,Nat.zero_le _,fun he => (h he).elim⟩
  choose move hm using act
  let play : ℕ → List (Move (cayleyGraph S)) × (Fin k → G) × G :=
    Nat.rec ([],strat.initial,start) fun _ q =>
      let m := move q.2.1 q.2.2
      (q.1 ++ [m], fun i => (strat.move start q.1 i).arrival, m.arrival)
  let robber := fun t => move (play t).2.1 (play t).2.2
  let cops := fun i t => strat.move start ((List.range t).map robber) i
  have hist (t : ℕ) : (play t).1 = (List.range t).map robber := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change (play t).1 ++ [robber t] = _
      rw [ih,List.range_succ,List.map_append,List.map_singleton]
  have pos (t : ℕ) : position start robber t = (play t).2.2 := by cases t <;> rfl
  have legal : LegalMoves s start robber := by
    intro t
    rw [pos t]
    exact ⟨(hm _ _).1,(hm _ _).2.1⟩
  obtain ⟨hc,hw⟩ := win start robber legal
  have copPos (i : Fin k) (t : ℕ) :
      position (strat.initial i) (cops i) t = (play t).2.1 i := by
    cases t with
    | zero => rfl
    | succ t =>
      change (cops i t).arrival = (strat.move start (play t).1 i).arrival
      rw [hist t]
  have near (i : Fin k) (t : ℕ) (z : G) (hz : z ∈ (cops i t).walk.support) :
      (cayleyGraph S).dist ((play t).2.1 i) z ≤ c := by
    have e : (cops i t).departure = position (strat.initial i) (cops i) t := (hc i t).1
    rw [← copPos i t,← e]
    exact (dist_le_of_mem_support S _ hz).trans (hc i t).2
  have advance (i : Fin k) (t : ℕ) : (cayleyGraph S).dist ((play t).2.1 i) ((play (t+1)).2.1 i) ≤ c := by
    rw [← copPos i (t+1)]
    exact near i t _ (cops i t).walk.end_mem_support
  have inv (t : ℕ) : P (play t).2.1 (play t).2.2 := by
    induction t with
    | zero => exact hstart
    | succ t ih =>
      exact (hm _ _).2.2 ih _ (fun i => advance i t)
  have safe (i : Fin k) (t : ℕ) : r+c+s < (cayleyGraph S).dist ((play t).2.1 i) (position start robber t) := by
    rw [pos t]
    exact (next _ _ (inv t)).2.1 i
  rcases hw with ⟨t,i,⟨z,hz,h⟩|⟨z,hz,h⟩⟩ | ⟨t,ht⟩
  · have := near i t z hz
    have := safe i t
    have := dist_triangle S hS ((play t).2.1 i) z (position start robber t)
    omega
  · change (cayleyGraph S).dist (cops i t).arrival z ≤ r at h
    have t1 := near i t _ (cops i t).walk.end_mem_support
    have t2 := dist_triangle S hS ((play t).2.1 i) (cops i t).arrival z
    have t3 := dist_triangle S hS ((play t).2.1 i) z (position start robber t)
    have t4 : (cayleyGraph S).dist z (position start robber t) ≤ s := by
      rw [SimpleGraph.dist_comm,← (legal t).1]
      exact (dist_le_of_mem_support S _ hz).trans (legal t).2
    have := safe i t
    omega
  · have e := ht t le_rfl _ (robber t).walk.start_mem_support
    rw [(legal t).1,pos t] at e
    exact e.not_ge (next _ _ (inv t)).1

end Evasion
end OMA.AbelianCops


namespace OMA.AbelianCops
open OMA.S_arxiv_2502_04540

/-! ### Alternating lanes

At any time the robber is travelling along a clear lane to the crossing
with another clear lane. With n turns left on this leg, the two lanes
have buffers for n and n+T turns respectively. At the crossing, swap
their roles and choose a fresh target by pigeonhole.
-/
section Lanes
variable {G : Type} [CommGroup G] {S : Finset G} {N k : ℕ}

def Clear (B : Board S N) (a : Fin k → G) (b : Bool) (i L : ℕ) : Prop :=
  ∀ j, j ≤ N → ∀ u, L < (cayleyGraph S).dist (a u) (B.pt b i j)

lemma freeLane (hS : Subgroup.closure (S : Set G) = ⊤)
    (B : Board S N) (a : Fin k → G) (b : Bool) {L A : ℕ}
    (hA : 4*L < A) (hN : k*A ≤ N) : ∃ i ≤ N, Clear B a b i L := by
  classical
  by_contra! h
  have fit (i : Fin (k+1)) : i.val*A ≤ N :=
    (Nat.mul_le_mul_right A (Nat.le_of_lt_succ i.isLt)).trans hN
  have bad (i : Fin (k+1)) :
      ∃ j, j ≤ N ∧ ∃ u, (cayleyGraph S).dist (a u) (B.pt b (i.val*A) j) ≤ L := by
    have e := h _ (fit i)
    unfold Clear at e
    push Not at e
    exact e
  choose j hj u hu using bad
  obtain ⟨i,l,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt u (by simp)
  have impossible (i l : Fin (k+1)) (lt : i.val < l.val) (eq : u i = u l) : False := by
    have t := dist_triangle S hS (B.pt b (l.val*A) (j l)) (a (u l)) (B.pt b (i.val*A) (j i))
    have p := hu i
    rw [eq] at p
    have q := hu l
    rw [SimpleGraph.dist_comm] at q
    have sep := B.apart b (l.val*A) (j l) (i.val*A) (j i) (fit l) (hj l) (fit i) (hj i)
    have m := Nat.mul_le_mul_right A (show i.val+1 ≤ l.val from lt)
    rw [Nat.succ_mul] at m
    omega
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact impossible i l lt eq
  · exact impossible l i lt eq.symm

lemma clearStep (hS : Subgroup.closure (S : Set G) = ⊤)
    {B : Board S N} {a a' : Fin k → G} {b : Bool} {i L c : ℕ}
    (h : Clear B a b i (L+c)) (e : ∀ u, (cayleyGraph S).dist (a u) (a' u) ≤ c) :
    Clear B a' b i L := by
  intro j hj u
  have := h j hj u
  have := e u
  have := dist_triangle S hS (a u) (a' u) (B.pt b i j)
  omega

lemma toward (j v n s : ℕ) (hj : j ≤ N) (hv : v ≤ N)
    (h : Nat.dist j v ≤ (n+1)*s) :
    ∃ w ≤ N, Nat.dist j w ≤ s ∧ Nat.dist w v ≤ n*s := by
  rw [Nat.succ_mul] at h
  unfold Nat.dist at *
  by_cases e : j ≤ v
  · exact ⟨min v (j+s), by omega, by omega, by omega⟩
  · exact ⟨max v (j-s), by omega, by omega, by omega⟩

def Leg (B : Board S N) (T c s r : ℕ) (a : Fin k → G) (x : G) (n : ℕ) : Prop :=
  ∃ (b : Bool) (i j v : ℕ), i ≤ N ∧ j ≤ N ∧ v ≤ N ∧ x = B.pt b i j ∧
    Nat.dist j v ≤ n*s ∧ Clear B a b i (r+s+n*c) ∧ Clear B a (!b) v (r+s+(n+T)*c)

lemma fresh (hS : Subgroup.closure (S : Set G) = ⊤)
    (B : Board S N) {T c s r A : ℕ} (hA : 4*(r+s+(T+T)*c) < A)
    (hN : k*A ≤ N) (hs : N ≤ T*s)
    {a : Fin k → G} {b : Bool} {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (h : Clear B a b i (r+s+T*c)) : Leg B T c s r a (B.pt b i j) T := by
  obtain ⟨v,hv,e⟩ := freeLane hS B a (!b) hA hN
  exact ⟨b,i,j,v,hi,hj,hv,rfl,by unfold Nat.dist; omega,h,e⟩

lemma runBoard (hS : Subgroup.closure (S : Set G) = ⊤)
    (B : Board S N) {T c s r A : ℕ} (ht : 0 < T) (hA : 4*(r+s+(T+T)*c) < A)
    (hN : k*A ≤ N) (hs : N ≤ T*s) :
    ¬ HasWinningStrategy (cayleyGraph S) k 1 c s r (2*N+1) := by
  let P := fun (a : Fin k → G) x => ∃ n : ℕ, 0 < n ∧ Leg B T c s r a x n
  apply escape S hS P
  · intro a
    have t : 4*(r+s+T*c) < A := by rw [Nat.add_mul] at hA; omega
    obtain ⟨i,hi,e⟩ := freeLane hS B a true t hN
    exact ⟨_,T,ht,fresh hS B hA hN hs hi (Nat.zero_le N) e⟩
  · rintro a x ⟨_|n,hn,h⟩
    · omega
    obtain ⟨b,i,j,v,hi,hj,hv,rfl,hd,h1,h2⟩ := h
    obtain ⟨w,hw,hw1,hw2⟩ := toward j v n s hj hv hd
    rw [Nat.succ_mul,← Nat.add_assoc] at h1
    rw [Nat.succ_add, Nat.succ_mul,← Nat.add_assoc] at h2
    refine ⟨(B.close b i j hi hj).trans (by omega), fun u => ?_,
      B.pt b i w,(B.along b i j w hj hw).trans hw1,fun a' e => ?_⟩
    · have := h1 j hj u
      omega
    · have e1 := clearStep hS h1 e
      have e2 := clearStep hS h2 e
      by_cases hn' : 0 < n
      · exact ⟨n,hn',b,i,w,v,hi,hw,hv,rfl,hw2,e1,e2⟩
      · have : n = 0 := by omega
        subst n
        have ew : w = v := by unfold Nat.dist at hw2; simp only [zero_mul] at hw2; omega
        subst w
        rw [B.flip]
        rw [zero_add] at e2
        exact ⟨T,ht,fresh hS B hA hN hs hv hi e2⟩

end Lanes
end OMA.AbelianCops


namespace OMA.AbelianCops
open OMA.S_arxiv_2502_04540

/-- Only the size of the board and the number of turns in a leg
depend on the reach. The robber speed is chosen first. -/
lemma boardsDefeatStrong {G : Type} [CommGroup G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤)
    (boards : ∀ N, Nonempty (Board S N)) :
    ¬ ∃ k, StrongWin (cayleyGraph S) k := by
  rintro ⟨k,hk,h⟩
  obtain ⟨c,_,hc⟩ := h 1
  let s := k*(8*c+5)
  have hs : 0 < s := Nat.mul_pos hk (by omega)
  obtain ⟨r,_,hr⟩ := hc s hs
  let T := r+s+1
  let A := T*(8*c+5)
  have ht : 0 < T := by omega
  have ha : 4*(r+s+(T+T)*c) < A := by
    have e : A = 8*(T*c)+5*T := by unfold A; ring
    rw [add_mul T T]
    omega
  have en : k*A ≤ T*s := by unfold A s; exact le_of_eq (by ring)
  obtain ⟨B⟩ := boards (k*A)
  exact runBoard hS B ht ha le_rfl en (hr _ (by omega))

end OMA.AbelianCops

open OMA.S_arxiv_2502_04540 OMA.AbelianCops

theorem OMA.solution : OMA.R_arxiv_2502_04540_R2.H1 := by
  intro G _ S hS
  rcases straightOrBounded S hS with ⟨g,hg⟩ | ⟨D,hD⟩
  · by_cases near : ∃ D : ℕ, ∀ x : G, ∃ i : ℤ, (cayleyGraph S).dist x (g^i) ≤ D
    · obtain ⟨D,hD⟩ := near
      exact Or.inl (bottleneck_implies_weakWin_one S hS (lineDense S hS hg D hD))
    · exact Or.inr (boardsDefeatStrong S hS (gridExists S hS hg near))
  · left
    apply bottleneck_implies_weakWin_one S hS (Δ := D)
    intro x y _ _ m _ q
    exact ⟨x,q.start_mem_support,hD x m⟩
