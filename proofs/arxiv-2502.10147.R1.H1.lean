import OMAReductions.R_arxiv_2502_10147_R1
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Proof of `arxiv-2502.10147.R1.H1`: Las Vergnas–Meyniel Kempe-Recoloring Theorem

Credit: @bigdegenenergy

We prove that every finite simple graph `G` on `Fin n` is `k`-Kempe-recolorable
whenever `G.maxDegree + 1 ≤ k`, by induction on `n`.
-/

namespace OMA.P_arxiv_2502_10147_R1_H1

open OMA.S_arxiv_2502_10147

/-- Performing a Kempe swap `(a, b)` on the component of `root` in `{v | c v = a ∨ c v = b}`
produces a valid `G.Coloring (Fin k)` related to `c` by `IsKempeChange G`. -/
private lemma exists_kempeStep {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (root : {v : Fin n | c v = a ∨ c v = b}) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧
      (∀ v : Fin n,
        let onComp := ∃ hv : v ∈ {w | c w = a ∨ c w = b},
          (G.induce {w | c w = a ∨ c w = b}).Reachable root ⟨v, hv⟩
        (onComp → c' v = Equiv.swap a b (c v)) ∧
        (¬ onComp → c' v = c v)) := by
  classical
  let allowed : Set (Fin n) := {w | c w = a ∨ c w = b}
  let onComp (v : Fin n) : Prop :=
    ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
  let f : Fin n → Fin k := fun v => if onComp v then Equiv.swap a b (c v) else c v
  have hvalid : ∀ {u v : Fin n}, G.Adj u v → f u ≠ f v := by
    intro u v huv hEq
    dsimp only [f] at hEq
    by_cases hu : onComp u <;> by_cases hv : onComp v
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv ((Equiv.swap a b).injective hEq)
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hu with ⟨hu_mem, hu_reach⟩
      have hcu : c u = a ∨ c u = b := hu_mem
      have hcv_mem : v ∈ allowed := by
        rcases hcu with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq.symm
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq.symm
      apply hv
      refine ⟨hcv_mem, hu_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hv with ⟨hv_mem, hv_reach⟩
      have hcv : c v = a ∨ c v = b := hv_mem
      have hcu_mem : u ∈ allowed := by
        rcases hcv with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq
      apply hu
      refine ⟨hcu_mem, hv_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv.symm
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv hEq
  let c' : G.Coloring (Fin k) := SimpleGraph.Coloring.mk f hvalid
  refine ⟨c', ⟨a, b, hab, root, ?_⟩, ?_⟩
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]

/-- If no neighbor of `v` has color `b`, then a Kempe swap `(c v, b)` rooted at `v`
only changes the color of `v` (to `b`) and leaves every other vertex unchanged. -/
private lemma exists_kempeStep_singleton {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (v : Fin n) (b : Fin k) (hb : c v ≠ b)
    (hno : ∀ u : Fin n, G.Adj v u → c u ≠ b) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧ c' v = b ∧ ∀ u : Fin n, u ≠ v → c' u = c u := by
  let a := c v
  have hroot : v ∈ {w : Fin n | c w = a ∨ c w = b} := Or.inl rfl
  rcases exists_kempeStep G c a b hb ⟨v, hroot⟩ with ⟨c', hkempe, hspec⟩
  have hreach_eq : ∀ {w : Fin n} (hw : w ∈ {u : Fin n | c u = a ∨ c u = b}),
      (G.induce {u : Fin n | c u = a ∨ c u = b}).Reachable ⟨v, hroot⟩ ⟨w, hw⟩ → w = v := by
    intro w hw hreach
    rcases hreach with ⟨walk⟩
    cases walk with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      exfalso
      have hadjG : G.Adj v z.1 := hadj
      rcases z.2 with hza | hzb
      · exact c.valid hadjG hza.symm
      · exact hno z.1 hadjG hzb
  refine ⟨c', hkempe, ?_, ?_⟩
  · have hv_comp : ∃ hv : v ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨v, hv⟩ :=
      ⟨hroot, SimpleGraph.Reachable.refl _⟩
    rw [(hspec v).1 hv_comp]
    exact Equiv.swap_apply_left a b
  · intro u hu
    have hu_not : ¬ ∃ hv : u ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨u, hv⟩ := by
      rintro ⟨hu_mem, hreach⟩
      exact hu (hreach_eq hu_mem hreach)
    exact (hspec u).2 hu_not

/-- In any simple graph `H`, a walk whose endpoints are not `v` can be replaced by a walk
avoiding `v` whenever `v` has degree at most `1` in `H`. -/
private lemma exists_walk_avoiding_deg_le_one {W : Type*} (H : SimpleGraph W) (v : W)
    (hdeg : ∀ x y : W, H.Adj v x → H.Adj v y → x = y) :
    ∀ (m : ℕ) {u w : W} (p : H.Walk u w), p.length ≤ m → u ≠ v → w ≠ v →
      ∃ q : H.Walk u w, v ∉ q.support := by
  intro m
  induction m with
  | zero =>
    intro u w p hp hu _
    cases p with
    | nil => exact ⟨.nil, by simp [hu.symm]⟩
    | cons _ _ => simp at hp
  | succ m ih =>
    intro u w p hp hu hw
    cases p with
    | nil => exact ⟨.nil, by simp [hu.symm]⟩
    | @cons _ z _ hadj p' =>
      by_cases hzv : z = v
      · subst hzv
        cases p' with
        | nil => exact absurd rfl hw
        | @cons _ z' _ hadj' p'' =>
          have huz' : u = z' := hdeg u z' hadj.symm hadj'
          subst huz'
          have hlen : p''.length ≤ m := by
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
          exact ih p'' hlen hu hw
      · have hlen : p'.length ≤ m := by
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega
        rcases ih p' hlen hzv hw with ⟨q', hq'⟩
        exact ⟨.cons hadj q', by simp [hu.symm, hq']⟩

/-- Lifting a walk avoiding `Fin.last n` from `G.induce allowed` to
`(G.comap Fin.castSucc).induce allowed'`. -/
private lemma walk_comap_of_avoiding_last {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (allowed : Set (Fin (n + 1))) (allowed' : Set (Fin n))
    (hsub : ∀ i : Fin n, i.castSucc ∈ allowed ↔ i ∈ allowed')
    {u w : allowed} (q : (G.induce allowed).Walk u w)
    (havoid : ∀ x ∈ q.support, x.1 ≠ Fin.last n) :
    ∀ {i j : Fin n} (hi : i ∈ allowed') (hj : j ∈ allowed'),
      u.1 = i.castSucc → w.1 = j.castSucc →
      ((G.comap Fin.castSucc).induce allowed').Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
  induction q with
  | nil =>
    intro i j hi hj hu hw
    have hij : i = j := Fin.castSucc_injective n (hu.symm.trans hw)
    subst hij
    exact SimpleGraph.Reachable.refl _
  | @cons u x w hadj q' ih =>
    intro i j hi hj hu hw
    have hx_ne : x.1 ≠ Fin.last n := havoid x (by simp)
    rcases Fin.exists_castSucc_eq.mpr hx_ne with ⟨k, hk⟩
    have hk_mem : k ∈ allowed' := (hsub k).mp (hk ▸ x.2)
    have hadj' : ((G.comap Fin.castSucc).induce allowed').Adj ⟨i, hi⟩ ⟨k, hk_mem⟩ := by
      change G.Adj i.castSucc k.castSucc
      rw [← hu, hk]
      exact hadj
    have hreach' := ih (fun y hy => havoid y (by simp [hy])) hk_mem hj hk.symm hw
    exact hadj'.reachable.trans hreach'

/-- Lifting a single Kempe step on `G' := G.comap Fin.castSucc` to a sequence of at most
two Kempe steps on `G`. -/
private lemma lift_kempeStep {n k : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (hdeg : G.maxDegree + 1 ≤ k)
    (c₁ : G.Coloring (Fin k))
    (c₁' c₂' : (G.comap Fin.castSucc).Coloring (Fin k))
    (hrest : ∀ i : Fin n, c₁ i.castSucc = c₁' i)
    (hkempe : IsKempeChange (G.comap Fin.castSucc) c₁' c₂') :
    ∃ c₂ : G.Coloring (Fin k),
      Relation.ReflTransGen (IsKempeChange G) c₁ c₂ ∧
      ∀ i : Fin n, c₂ i.castSucc = c₂' i := by
  let G' := G.comap Fin.castSucc
  rcases hkempe with ⟨a, b, hab, root', hspec'⟩
  let allowed' : Set (Fin n) := {i | c₁' i = a ∨ c₁' i = b}
  let v := Fin.last n
  -- Helper: given a coloring `c` agreeing with `c₁'` on `Fin.castSucc`, if `v` has at most one
  -- neighbor in `G.induce {u | c u = a ∨ c u = b}`, then performing the Kempe step `(a, b)`
  -- rooted at `root'.1.castSucc` in `G` lifts `c₂'`.
  have lift_direct : ∀ (c : G.Coloring (Fin k)),
      (∀ i : Fin n, c i.castSucc = c₁' i) →
      (∀ x y : {w : Fin (n + 1) | c w = a ∨ c w = b},
        ∀ hv : v ∈ {w : Fin (n + 1) | c w = a ∨ c w = b},
          (G.induce {w : Fin (n + 1) | c w = a ∨ c w = b}).Adj ⟨v, hv⟩ x →
          (G.induce {w : Fin (n + 1) | c w = a ∨ c w = b}).Adj ⟨v, hv⟩ y → x = y) →
      ∃ c₂ : G.Coloring (Fin k),
        IsKempeChange G c c₂ ∧ ∀ i : Fin n, c₂ i.castSucc = c₂' i := by
    intro c hc_rest hdeg_v
    let allowed : Set (Fin (n + 1)) := {w | c w = a ∨ c w = b}
    have hsub : ∀ i : Fin n, i.castSucc ∈ allowed ↔ i ∈ allowed' := by
      intro i
      simp only [allowed, allowed', Set.mem_ofPred_eq, hc_rest i]
    have hroot_mem : root'.1.castSucc ∈ allowed := (hsub root'.1).mpr root'.2
    rcases exists_kempeStep G c a b hab ⟨root'.1.castSucc, hroot_mem⟩ with ⟨c₂, hstep, hspec⟩
    refine ⟨c₂, hstep, ?_⟩
    intro i
    have hi_iff : (∃ hi : i.castSucc ∈ allowed,
        (G.induce allowed).Reachable ⟨root'.1.castSucc, hroot_mem⟩ ⟨i.castSucc, hi⟩) ↔
        (∃ hi' : i ∈ allowed', (G'.induce allowed').Reachable root' ⟨i, hi'⟩) := by
      constructor
      · rintro ⟨hi, hreach⟩
        have hi' : i ∈ allowed' := (hsub i).mp hi
        refine ⟨hi', ?_⟩
        by_cases hv_mem : v ∈ allowed
        · rcases hreach with ⟨p⟩
          have hne_root : root'.1.castSucc ≠ v := Fin.castSucc_ne_last root'.1
          have hne_i : i.castSucc ≠ v := Fin.castSucc_ne_last i
          have hdeg_ind : ∀ x y : allowed,
              (G.induce allowed).Adj ⟨v, hv_mem⟩ x →
              (G.induce allowed).Adj ⟨v, hv_mem⟩ y → x = y :=
            fun x y hx hy => hdeg_v x y hv_mem hx hy
          rcases exists_walk_avoiding_deg_le_one (G.induce allowed) ⟨v, hv_mem⟩ hdeg_ind
            p.length p le_rfl (fun h => hne_root (congrArg Subtype.val h))
            (fun h => hne_i (congrArg Subtype.val h)) with ⟨q, hq⟩
          have hq_avoid : ∀ x ∈ q.support, x.1 ≠ v := by
            intro x hx hxv
            apply hq
            have : x = ⟨v, hv_mem⟩ := Subtype.ext hxv
            rwa [← this]
          exact walk_comap_of_avoiding_last G allowed allowed' hsub q hq_avoid
            root'.2 hi' rfl rfl
        · rcases hreach with ⟨p⟩
          have hq_avoid : ∀ x ∈ p.support, x.1 ≠ v := by
            intro x _ hxv
            exact hv_mem (hxv ▸ x.2)
          exact walk_comap_of_avoiding_last G allowed allowed' hsub p hq_avoid
            root'.2 hi' rfl rfl
      · rintro ⟨hi', hreach'⟩
        refine ⟨(hsub i).mpr hi', ?_⟩
        rcases hreach' with ⟨p⟩
        let f : G'.induce allowed' →g G.induce allowed :=
          { toFun := fun x => ⟨x.1.castSucc, (hsub x.1).mpr x.2⟩
            map_rel' := fun hadj => hadj }
        exact ⟨p.map f⟩
    by_cases hcomp : ∃ hi' : i ∈ allowed', (G'.induce allowed').Reachable root' ⟨i, hi'⟩
    · have hcompG : ∃ hi : i.castSucc ∈ allowed,
          (G.induce allowed).Reachable ⟨root'.1.castSucc, hroot_mem⟩ ⟨i.castSucc, hi⟩ :=
        hi_iff.mpr hcomp
      rw [(hspec i.castSucc).1 hcompG, (hspec' i).1 hcomp, hc_rest i]
    · have hcompG : ¬ ∃ hi : i.castSucc ∈ allowed,
          (G.induce allowed).Reachable ⟨root'.1.castSucc, hroot_mem⟩ ⟨i.castSucc, hi⟩ := by
        intro h
        exact hcomp (hi_iff.mp h)
      rw [(hspec i.castSucc).2 hcompG, (hspec' i).2 hcomp, hc_rest i]
  -- Case split on whether `c₁ v` is `a`, `b`, or neither.
  by_cases hcv : c₁ v = a ∨ c₁ v = b
  · -- Check whether there is an unused color `d ∉ {a, b}` outside the neighborhood of `v`.
    by_cases hex : ∃ d : Fin k, d ≠ a ∧ d ≠ b ∧ ∀ u : Fin (n + 1), G.Adj v u → c₁ u ≠ d
    · rcases hex with ⟨d, hda, hdb, hno⟩
      have hne_d : c₁ v ≠ d := by
        rcases hcv with h | h
        · exact h ▸ hda.symm
        · exact h ▸ hdb.symm
      rcases exists_kempeStep_singleton G c₁ v d hne_d hno with ⟨cmid, hstep1, hcv_mid, hrest_mid⟩
      have hmid_rest : ∀ i : Fin n, cmid i.castSucc = c₁' i := by
        intro i
        rw [hrest_mid i.castSucc (Fin.castSucc_ne_last i), hrest i]
      have hnot_mem : v ∉ {w : Fin (n + 1) | cmid w = a ∨ cmid w = b} := by
        simp only [Set.mem_ofPred_eq, hcv_mid]
        exact not_or.mpr ⟨hda, hdb⟩
      rcases lift_direct cmid hmid_rest (fun _ _ hv => absurd hv hnot_mem) with
        ⟨c₂, hstep2, hc₂_rest⟩
      exact ⟨c₂, Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2), hc₂_rest⟩
    · push Not at hex
      -- Every `d ∉ {a, b}` appears on a neighbor of `v`, so `v` has at most one neighbor
      -- of color `a` or `b` in `{w | c₁ w = a ∨ c₁ w = b}`.
      have hdeg_v : ∀ x y : {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b},
          ∀ hv : v ∈ {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b},
            (G.induce {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b}).Adj ⟨v, hv⟩ x →
            (G.induce {w : Fin (n + 1) | c₁ w = a ∨ c₁ w = b}).Adj ⟨v, hv⟩ y → x = y := by
        intro x y _ hx_adj hy_adj
        by_contra hxy
        have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hxG : G.Adj v x.1 := hx_adj
        have hyG : G.Adj v y.1 := hy_adj
        -- Let `col_v = c₁ v` and `col_other` be the other color in `{a, b}`.
        -- Both `c₁ x.1` and `c₁ y.1` must equal `col_other`.
        have hcol : ∃ col_other : Fin k, col_other ≠ c₁ v ∧ c₁ x.1 = col_other ∧ c₁ y.1 = col_other := by
          rcases hcv with hv_a | hv_b
          · refine ⟨b, ?_, ?_, ?_⟩
            · rw [hv_a]; exact hab.symm
            · rcases x.2 with h | h
              · exact absurd (hv_a.trans h.symm) (c₁.valid hxG)
              · exact h
            · rcases y.2 with h | h
              · exact absurd (hv_a.trans h.symm) (c₁.valid hyG)
              · exact h
          · refine ⟨a, ?_, ?_, ?_⟩
            · rw [hv_b]; exact hab
            · rcases x.2 with h | h
              · exact h
              · exact absurd (hv_b.trans h.symm) (c₁.valid hxG)
            · rcases y.2 with h | h
              · exact h
              · exact absurd (hv_b.trans h.symm) (c₁.valid hyG)
        rcases hcol with ⟨col_other, hother_ne, hcx, hcy⟩
        let S := G.neighborFinset v
        let S' := S.erase x.1
        have hxS : x.1 ∈ S := (G.mem_neighborFinset v x.1).mpr hxG
        have hyS' : y.1 ∈ S' := Finset.mem_erase.mpr ⟨hxy_val.symm, (G.mem_neighborFinset v y.1).mpr hyG⟩
        have himg : Finset.univ.erase (c₁ v) ⊆ S'.image c₁ := by
          intro d hd
          rcases Finset.mem_erase.mp hd with ⟨hd_ne_v, _⟩
          by_cases hd_other : d = col_other
          · exact Finset.mem_image.mpr ⟨y.1, hyS', hcy.trans hd_other.symm⟩
          · have hda : d ≠ a := by
              rcases hcv with hv_a | hv_b
              · exact hv_a ▸ hd_ne_v
              · exact fun h => hd_other (by
                  rcases x.2 with hxa | hxb
                  · exact h.trans (hxa.symm.trans hcx)
                  · exact absurd (hv_b.trans hxb.symm) (c₁.valid hxG))
            have hdb : d ≠ b := by
              rcases hcv with hv_a | hv_b
              · exact fun h => hd_other (by
                  rcases x.2 with hxa | hxb
                  · exact absurd (hv_a.trans hxa.symm) (c₁.valid hxG)
                  · exact h.trans (hxb.symm.trans hcx))
              · exact hv_b ▸ hd_ne_v
            rcases hex d hda hdb with ⟨u, huG, hcu⟩
            have hu_ne_x : u ≠ x.1 := fun h => hd_other (hcu.symm.trans (h ▸ hcx))
            have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hu_ne_x, (G.mem_neighborFinset v u).mpr huG⟩
            exact Finset.mem_image.mpr ⟨u, huS', hcu⟩
        have hcard1 : (Finset.univ.erase (c₁ v)).card ≤ S'.card :=
          (Finset.card_le_card himg).trans Finset.card_image_le
        have hcard2 : (Finset.univ.erase (c₁ v)).card + 1 = k := by
          rw [Finset.card_erase_add_one (Finset.mem_univ (c₁ v)), Finset.card_fin]
        have hcard3 : S'.card + 1 = G.degree v := by
          rw [Finset.card_erase_add_one hxS, G.card_neighborFinset_eq_degree v]
        have hdeg_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
        omega
      rcases lift_direct c₁ hrest hdeg_v with ⟨c₂, hstep, hc₂_rest⟩
      exact ⟨c₂, Relation.ReflTransGen.single hstep, hc₂_rest⟩
  · rcases lift_direct c₁ hrest (fun _ _ hv => absurd hv hcv) with ⟨c₂, hstep, hc₂_rest⟩
    exact ⟨c₂, Relation.ReflTransGen.single hstep, hc₂_rest⟩

/-- Main inductive proof of `G.maxDegree + 1 ≤ k → IsRecolorable G k` for any `DecidableRel G.Adj`. -/
private theorem recolorable_of_maxDegree_add_one_le :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
      G.maxDegree + 1 ≤ k → IsRecolorable G k := by
  intro n
  induction n with
  | zero =>
    intro G _ k _ source target
    have hEq : source = target := by
      ext x
      exact x.elim0
    rw [hEq]
  | succ n ih =>
    intro G _ k hdeg source target
    let G' : SimpleGraph (Fin n) := G.comap Fin.castSucc
    let decG' : DecidableRel G'.Adj := fun i j => ‹DecidableRel G.Adj› i.castSucc j.castSucc
    have hdeg' : G'.maxDegree ≤ G.maxDegree := by
      apply G'.maxDegree_le_of_forall_degree_le
      intro i
      have hinj : (G'.neighborFinset i).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ⊆
          G.neighborFinset i.castSucc := by
        intro u hu
        rcases Finset.mem_map.mp hu with ⟨j, hj, rfl⟩
        exact (G.mem_neighborFinset i.castSucc j.castSucc).mpr
          ((G'.mem_neighborFinset i j).mp hj)
      have hcard := Finset.card_le_card hinj
      rw [Finset.card_map, G'.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard
      exact hcard.trans (G.degree_le_maxDegree i.castSucc)
    have hrecol' : IsRecolorable G' k := ih G' k (le_trans (Nat.add_le_add_right hdeg' 1) hdeg)
    let hom : G' →g G := ⟨Fin.castSucc, fun h => h⟩
    let source' : G'.Coloring (Fin k) := source.comp hom
    let target' : G'.Coloring (Fin k) := target.comp hom
    have hseq' : Relation.ReflTransGen (IsKempeChange G') source' target' := hrecol' source' target'
    have hlift : ∀ (c₂' : G'.Coloring (Fin k)),
        Relation.ReflTransGen (IsKempeChange G') source' c₂' →
        ∃ c₂ : G.Coloring (Fin k),
          Relation.ReflTransGen (IsKempeChange G) source c₂ ∧
          ∀ i : Fin n, c₂ i.castSucc = c₂' i := by
      intro c₂' hwalk
      induction hwalk with
      | refl => exact ⟨source, Relation.ReflTransGen.refl, fun _ => rfl⟩
      | @tail c_mid' c_end' _ hstep ih_walk =>
        rcases ih_walk with ⟨c_mid, hreach_mid, hrest_mid⟩
        rcases lift_kempeStep G hdeg c_mid c_mid' c_end' hrest_mid hstep with
          ⟨c_end, hreach_step, hrest_end⟩
        exact ⟨c_end, hreach_mid.trans hreach_step, hrest_end⟩
    rcases hlift target' hseq' with ⟨c_final, hreach_final, hrest_final⟩
    let v := Fin.last n
    by_cases hv : c_final v = target v
    · have hEq : c_final = target := by
        ext u
        by_cases hu : u = v
        · rw [hu, hv]
        · rcases Fin.exists_castSucc_eq.mpr hu with ⟨i, rfl⟩
          exact congrArg Fin.val (hrest_final i)
      rwa [← hEq]
    · have hno : ∀ u : Fin (n + 1), G.Adj v u → c_final u ≠ target v := by
        intro u huG
        have hu_ne : u ≠ v := (G.ne_of_adj huG).symm
        rcases Fin.exists_castSucc_eq.mpr hu_ne with ⟨i, rfl⟩
        rw [hrest_final i]
        exact (target.valid huG).symm
      rcases exists_kempeStep_singleton G c_final v (target v) hv hno with
        ⟨c_end, hstep_end, hcv_end, hrest_end⟩
      have hEq : c_end = target := by
        ext u
        by_cases hu : u = v
        · rw [hu, hcv_end]
        · rw [hrest_end u hu]
          rcases Fin.exists_castSucc_eq.mpr hu with ⟨i, rfl⟩
          exact congrArg Fin.val (hrest_final i)
      rw [← hEq]
      exact hreach_final.tail hstep_end

end OMA.P_arxiv_2502_10147_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_10147_R1.H1 := by
  intro n G k hdeg
  let dec : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  exact OMA.P_arxiv_2502_10147_R1_H1.recolorable_of_maxDegree_add_one_le n G k hdeg
