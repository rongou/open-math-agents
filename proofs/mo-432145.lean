import OMAStatements.S_mo_432145

/-!
# Logarithmic speed walks on trees

Source: https://mathoverflow.net/questions/432145
Credit: @bufoproover

Let T be the infinite 3-regular tree, represented by an infinite connected
acyclic simple graph in which every vertex has exactly three neighbors.
Write d_T for its shortest-path distance, with each edge of length one.

An infinite walk is a map f from the natural numbers, starting at zero, to the
vertices of T such that d_T(f(a), f(a + 1)) ≤ 1 for every time a. In particular,
the walk may stay at the same vertex for a step.

The walk has logarithmic speed if there is a real constant C such that
d_T(f(a), f(b)) ≤ C(1 + ln(1 + |a - b|)) for all natural numbers a and b.
Here ln is the natural logarithm, and |a - b| is the absolute difference.

Does there exist such a walk with one finite bound on the number of visits to
each vertex? The bound counts time indices, including time zero and any
consecutive visits to the same vertex. Equivalently, one natural-number bound
must apply to every vertex and every prefix of length R, whose time indices
are exactly the natural numbers less than R. The prefix for R = 0 is empty.

The source asks, if the answer is negative, how g(R) grows, where g(R) is the
maximum over vertices of the number of visits in the prefix of length R.
The theorem states the affirmative answer to the existence question.
-/

namespace Src.S_mo_432145

noncomputable def prefixVisits {V : Type*} (f : ℕ → V) (v : V) (R : ℕ) : ℕ := by
  classical
  exact ((Finset.range R).filter (fun a => f a = v)).card

def Claim : Prop :=
    ∀ {V : Type*} [Infinite V] (T : SimpleGraph V),
      T.IsTree →
      (∀ v : V, (T.neighborSet v).encard = 3) →
      ∃ f : ℕ → V,
        (∀ a : ℕ, T.dist (f a) (f (a + 1)) ≤ 1) ∧
        (∃ C : ℝ, ∀ a b : ℕ,
          (T.dist (f a) (f b) : ℝ) ≤
            C * (1 + Real.log (1 + |(a : ℝ) - (b : ℝ)|))) ∧
        (∃ M : ℕ, ∀ (v : V) (R : ℕ), prefixVisits f v R ≤ M) 

end Src.S_mo_432145

noncomputable section

open SimpleGraph

namespace EmbedAux

variable {V : Type*} [Infinite V] {T : SimpleGraph V}

lemma exists_two_neighbors (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3)
    (p x : V) :
    ∃ f : Bool → V, Function.Injective f ∧ ∀ b, T.Adj x (f b) ∧ f b ≠ p := by
  classical
  have hfin : (T.neighborSet x).Finite := Set.finite_of_encard_eq_coe (hdeg x)
  let ns := hfin.toFinset
  have hns : ns.card = 3 := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hdeg x] at this
    exact_mod_cast this.symm
  let s := ns.erase p
  have hs : 2 ≤ s.card := by
    change 2 ≤ (ns.erase p).card
    by_cases hp : p ∈ ns
    · rw [Finset.card_erase_of_mem hp, hns]
    · rw [Finset.erase_eq_of_notMem hp, hns]; norm_num
  obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hs
  let e : Bool ≃ t := Fintype.equivOfCardEq (by rw [Fintype.card_bool, Fintype.card_coe, htcard])
  refine ⟨fun b => (e b).1, ?_, ?_⟩
  · intro a b hab
    apply e.injective
    exact Subtype.ext hab
  · intro b
    have hmem : (e b).1 ∈ t := (e b).2
    have hmem2 := htsub hmem
    have hadj : (e b).1 ∈ T.neighborSet x := by
      have := Finset.mem_erase.mp hmem2
      exact hfin.mem_toFinset.mp this.2
    refine ⟨hadj, ?_⟩
    have := Finset.mem_erase.mp hmem2
    exact this.1

noncomputable def chooseTwo (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3)
    (p x : V) : Bool → V :=
  Classical.choose (exists_two_neighbors hT hdeg p x)

lemma chooseTwo_spec (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3)
    (p x : V) :
    Function.Injective (chooseTwo hT hdeg p x) ∧ ∀ b, T.Adj x (chooseTwo hT hdeg p x b) ∧ chooseTwo hT hdeg p x b ≠ p :=
  Classical.choose_spec (exists_two_neighbors hT hdeg p x)

noncomputable def E (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    List Bool → V × V :=
  fun xs => List.reverseRecOn xs (v0, v0) (fun xs b ih =>
    (chooseTwo hT hdeg ih.2 ih.1 b, ih.1))

noncomputable def F (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    List Bool → V :=
  fun xs => (E hT hdeg v0 xs).1

noncomputable def P (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    List Bool → V :=
  fun xs => (E hT hdeg v0 xs).2

lemma E_nil (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    E hT hdeg v0 [] = (v0, v0) := by simp [E]

lemma E_snoc (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) (b : Bool) :
    E hT hdeg v0 (xs ++ [b]) =
      (chooseTwo hT hdeg (P hT hdeg v0 xs) (F hT hdeg v0 xs) b, F hT hdeg v0 xs) := by simp [E, F, P]

lemma F_nil (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    F hT hdeg v0 [] = v0 := by simp [F, E]

lemma P_nil (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    P hT hdeg v0 [] = v0 := by simp [P, E]

lemma F_snoc (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) (b : Bool) :
    F hT hdeg v0 (xs ++ [b]) = chooseTwo hT hdeg (P hT hdeg v0 xs) (F hT hdeg v0 xs) b := by
  exact congrArg Prod.fst (E_snoc hT hdeg v0 xs b)

lemma P_snoc (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) (b : Bool) :
    P hT hdeg v0 (xs ++ [b]) = F hT hdeg v0 xs := by
  exact congrArg Prod.snd (E_snoc hT hdeg v0 xs b)

lemma F_adj_snoc (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) (b : Bool) :
    T.Adj (F hT hdeg v0 xs) (F hT hdeg v0 (xs ++ [b])) := by
  rw [F_snoc]
  exact (chooseTwo_spec hT hdeg (P hT hdeg v0 xs) (F hT hdeg v0 xs)).2 b |>.1

lemma F_ne_parent_snoc (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) (b : Bool) :
    F hT hdeg v0 (xs ++ [b]) ≠ P hT hdeg v0 xs := by
  rw [F_snoc]
  exact (chooseTwo_spec hT hdeg (P hT hdeg v0 xs) (F hT hdeg v0 xs)).2 b |>.2

end EmbedAux

namespace EmbedAux

variable {V : Type*} [Infinite V] {T : SimpleGraph V}

lemma unique_closer (hT : T.IsTree) (v0 x : V) (hx : x ≠ v0) :
    ∃! p, T.Adj x p ∧ T.dist v0 p = T.dist v0 x - 1 := by
  classical
  have hconn := hT.connected
  have hdpos : 0 < T.dist v0 x := hconn.pos_dist_of_ne (Ne.symm hx)
  obtain ⟨p, hppath, hplen⟩ := hconn.exists_path_of_dist v0 x
  have hpnil : ¬ p.Nil := by
    intro hnil
    have : T.dist v0 x = 0 := by
      have := p.length_eq_zero_iff.mpr hnil
      omega
    omega
  have hadj := p.adj_penultimate hpnil
  have hqlen : p.dropLast.length = T.dist v0 x - 1 := by simp [hplen]
  have hdistle : T.dist v0 p.penultimate ≤ T.dist v0 x - 1 := by
    rw [← hqlen]
    exact dist_le p.dropLast
  have hdistge : T.dist v0 x - 1 ≤ T.dist v0 p.penultimate := by
    by_contra hlt
    have hlt' : T.dist v0 p.penultimate < T.dist v0 x - 1 := Nat.lt_of_not_ge hlt
    have htri : T.dist v0 x ≤ T.dist v0 p.penultimate + T.dist p.penultimate x := hconn.dist_triangle
    have hdist1 : T.dist p.penultimate x = 1 := dist_eq_one_iff_adj.mpr hadj
    omega
  have hdisteq : T.dist v0 p.penultimate = T.dist v0 x - 1 := le_antisymm hdistle hdistge
  refine ⟨p.penultimate, ⟨hadj.symm, hdisteq⟩, ?_⟩
  intro q hq
  obtain ⟨qpath, hqpath, hqlenq⟩ := hconn.exists_path_of_dist v0 q
  obtain ⟨ppath, hppath', hplenp⟩ := hconn.exists_path_of_dist v0 p.penultimate
  -- use paths for q and p.penultimate, append edges to x
  have hdq : T.dist v0 q = T.dist v0 x - 1 := hq.2
  have hdp : T.dist v0 p.penultimate = T.dist v0 x - 1 := hdisteq
  let Q := qpath.concat hq.1.symm
  let P := ppath.concat hadj
  have hQlen : Q.length = T.dist v0 x := by
    simp [Q, hqlenq, hdq]
    omega
  have hPlen : P.length = T.dist v0 x := by
    simp [P, hplenp, hdp]
    omega
  have hQpath : Q.IsPath := Q.isPath_of_length_eq_dist hQlen
  have hPpath : P.IsPath := P.isPath_of_length_eq_dist hPlen
  have huniq := hT.existsUnique_path v0 x
  have hQP : Q = P := huniq.unique hQpath hPpath
  have hpen : Q.penultimate = P.penultimate := congrArg SimpleGraph.Walk.penultimate hQP
  have hQpen : Q.penultimate = q := Walk.penultimate_concat qpath hq.1.symm
  have hPpen : P.penultimate = p.penultimate := Walk.penultimate_concat ppath hadj
  rw [hQpen, hPpen] at hpen
  exact hpen

end EmbedAux

namespace EmbedAux

variable {V : Type*} [Infinite V] {T : SimpleGraph V}

lemma P_adj (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) (hxs : xs ≠ []) :
    T.Adj (F hT hdeg v0 xs) (P hT hdeg v0 xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact False.elim (hxs rfl)
  | append_singleton xs b ih =>
      rw [P_snoc]
      exact (F_adj_snoc hT hdeg v0 xs b).symm

lemma dist_root_parent (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) :
    T.dist v0 (F hT hdeg v0 xs) = xs.length ∧
      (xs ≠ [] → T.dist v0 (P hT hdeg v0 xs) = xs.length - 1) := by
  classical
  induction xs using List.reverseRecOn with
  | nil =>
      constructor
      · simp [F_nil]
      · intro h; exact False.elim (h rfl)
  | append_singleton xs b ih =>
      let x := F hT hdeg v0 xs
      let c := F hT hdeg v0 (xs ++ [b])
      let p := P hT hdeg v0 xs
      have hadj : T.Adj x c := F_adj_snoc hT hdeg v0 xs b
      have hne : c ≠ p := F_ne_parent_snoc hT hdeg v0 xs b
      have hdistx : T.dist v0 x = xs.length := ih.1
      constructor
      · by_cases hxs : xs = []
        · subst xs
          have hcv : c ≠ v0 := by simpa [x, c, p, F_nil, P_nil] using hne
          have hadj' : T.Adj v0 c := by simpa [x, F_nil] using hadj
          have := dist_eq_one_iff_adj.mpr hadj'
          simpa [c] using this
        · have hxp : T.dist v0 p = xs.length - 1 := ih.2 hxs
          have hpadj : T.Adj x p := P_adj hT hdeg v0 xs hxs
          have hxne : x ≠ v0 := by
            intro h
            have : xs.length = 0 := by simpa [x, h] using hdistx.symm
            exact hxs (List.length_eq_zero_iff.mp this)
          rcases hT.dist_eq_dist_add_one_of_adj v0 hadj with hcase | hcase
          · -- dist x = dist c + 1, so c is closer; uniqueness forces c = p
            have hdc : T.dist v0 c = xs.length - 1 := by omega
            have huniq := unique_closer hT v0 x hxne
            have hcp : c = p := by
              apply huniq.unique
              · exact ⟨hadj, by simpa [hdistx] using hdc⟩
              · exact ⟨hpadj, by simpa [hdistx] using hxp⟩
            exact False.elim (hne hcp)
          · -- dist c = dist x + 1
            simpa [c, hdistx] using hcase
      · intro _
        rw [P_snoc]
        simpa [x] using hdistx

lemma dist_root (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs : List Bool) :
    T.dist v0 (F hT hdeg v0 xs) = xs.length :=
  (dist_root_parent hT hdeg v0 xs).1

end EmbedAux

namespace EmbedAux

variable {V : Type*} [Infinite V] {T : SimpleGraph V}

lemma F_injective (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    Function.Injective (F hT hdeg v0) := by
  classical
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
      intro ys h
      have hlen : ([] : List Bool).length = ys.length := by
        have := congrArg (T.dist v0) h
        simpa [dist_root hT hdeg v0] using this
      exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton xs b ih =>
      intro ys h
      have hlen : (xs ++ [b]).length = ys.length := by
        have := congrArg (T.dist v0) h
        simpa [dist_root hT hdeg v0] using this
      have hysne : ys ≠ [] := by
        intro hy
        simp [hy] at hlen
      let y0 := ys.dropLast
      let b' := ys.getLast hysne
      have hy : y0 ++ [b'] = ys := List.dropLast_append_getLast hysne
      have h' : F hT hdeg v0 (xs ++ [b]) = F hT hdeg v0 (y0 ++ [b']) := by
        rw [hy]
        exact h
      let x := F hT hdeg v0 (xs ++ [b])
      have hxne : x ≠ v0 := by
        intro hx
        have := dist_root hT hdeg v0 (xs ++ [b])
        simp [x, hx] at this
      have hlenx : T.dist v0 x = (xs ++ [b]).length := dist_root hT hdeg v0 (xs ++ [b])
      have hxlen : (xs ++ [b]).length = xs.length + 1 := by simp
      have hylen : ys.length = y0.length + 1 := by
        have := congrArg List.length hy
        simpa using this.symm
      have hdistxs : T.dist v0 (F hT hdeg v0 xs) = (xs ++ [b]).length - 1 := by
        simpa [hxlen] using dist_root hT hdeg v0 xs
      have hdistys : T.dist v0 (F hT hdeg v0 y0) = (xs ++ [b]).length - 1 := by
        have hd := dist_root hT hdeg v0 y0
        omega
      have huniq := unique_closer hT v0 x hxne
      have hfx : F hT hdeg v0 xs = F hT hdeg v0 y0 := by
        apply huniq.unique
        · constructor
          · have hp1 := P_adj hT hdeg v0 (xs ++ [b]) (by simp)
            rwa [P_snoc] at hp1
          · simpa [hlenx] using hdistxs
        · constructor
          · -- adjacency x to F y0, using h' and P_adj of y0++[b']
            have hp := P_adj hT hdeg v0 (y0 ++ [b']) (by simp)
            rw [P_snoc] at hp
            -- hp : Adj (F (y0++[b'])) (F y0); rewrite h'
            rw [← h'] at hp
            exact hp
          · simpa [hlenx] using hdistys
      have hxy : xs = y0 := ih hfx
      have hb : b = b' := by
        have hc := h'
        rw [F_snoc, F_snoc] at hc
        rw [← hxy] at hc
        exact (chooseTwo_spec hT hdeg (P hT hdeg v0 xs) (F hT hdeg v0 xs)).1 hc
      rw [← hy, ← hxy]
      exact congrArg (fun z => xs ++ [z]) hb

lemma embed_dist_append (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (xs ys : List Bool) :
    T.dist (F hT hdeg v0 xs) (F hT hdeg v0 (xs ++ ys)) ≤ ys.length := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys b ih =>
      rw [← List.append_assoc]
      have htri := hT.connected.dist_triangle (u := F hT hdeg v0 xs) (v := F hT hdeg v0 (xs ++ ys))
        (w := F hT hdeg v0 ((xs ++ ys) ++ [b]))
      have hadj := F_adj_snoc hT hdeg v0 (xs ++ ys) b
      have h1 : T.dist (F hT hdeg v0 (xs ++ ys)) (F hT hdeg v0 ((xs ++ ys) ++ [b])) = 1 :=
        dist_eq_one_iff_adj.mpr hadj
      have := le_trans htri (Nat.add_le_add ih (le_of_eq h1))
      simpa using this

end EmbedAux



def pos (s l : ℕ) : ℕ :=
  let q := s / 2
  if l < q then 2 * l
  else if s % 2 = 1 ∧ l = q then s - 1
  else 2 * (s - l) - 1

lemma pos_bound {s l : ℕ} (hl : l < s) : pos s l + 1 ≤ 2 * min (l + 1) (s - l) := by
  unfold pos
  dsimp
  rw [← min_mul_mul_left]
  by_cases h1 : l < s / 2
  · rw [if_pos h1]
    apply le_min
    · omega
    · omega
  · rw [if_neg h1]
    by_cases h2 : s % 2 = 1 ∧ l = s / 2
    · rw [if_pos h2]
      apply le_min
      · have hs : s = 2 * (s / 2) + 1 := by omega
        omega
      · have hs : s = 2 * (s / 2) + 1 := by omega
        omega
    · rw [if_neg h2]
      apply le_min
      · omega
      · omega

lemma pos_lt {s l : ℕ} (hl : l < s) : pos s l < s := by
  have hdiv := Nat.div_add_mod s 2
  have hmod := Nat.mod_lt s (by norm_num : 0 < 2)
  unfold pos
  dsimp
  by_cases h1 : l < s / 2
  · rw [if_pos h1]
    omega
  · rw [if_neg h1]
    by_cases h2 : s % 2 = 1 ∧ l = s / 2
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      omega

lemma pos_lipschitz {s h m : ℕ} (hmh : h < m) (hm : m < s) :
    pos s m ≤ pos s h + 2 * (m - h) ∧ pos s h ≤ pos s m + 2 * (m - h) := by
  have hdiv := Nat.div_add_mod s 2
  have hmod := Nat.mod_lt s (by norm_num : 0 < 2)
  unfold pos
  dsimp
  by_cases h1 : h < s / 2
  · rw [if_pos h1]
    by_cases m1 : m < s / 2
    · rw [if_pos m1]
      constructor <;> omega
    · rw [if_neg m1]
      by_cases m2 : s % 2 = 1 ∧ m = s / 2
      · rw [if_pos m2]
        constructor <;> omega
      · rw [if_neg m2]
        constructor <;> omega
  · rw [if_neg h1]
    by_cases h2 : s % 2 = 1 ∧ h = s / 2
    · rw [if_pos h2]
      by_cases m1 : m < s / 2
      · rw [if_pos m1]
        constructor <;> omega
      · rw [if_neg m1]
        by_cases m2 : s % 2 = 1 ∧ m = s / 2
        · rw [if_pos m2]
          constructor <;> omega
        · rw [if_neg m2]
          constructor <;> omega
    · rw [if_neg h2]
      by_cases m1 : m < s / 2
      · rw [if_pos m1]
        constructor <;> omega
      · rw [if_neg m1]
        by_cases m2 : s % 2 = 1 ∧ m = s / 2
        · rw [if_pos m2]
          constructor <;> omega
        · rw [if_neg m2]
          constructor <;> omega

def invpos (s i : ℕ) : ℕ :=
  let q := s / 2
  if i < 2 * q then
    if i % 2 = 0 then i / 2 else s - (i + 1) / 2
  else i / 2

lemma invpos_lt {s i : ℕ} (hi : i < s) : invpos s i < s := by
  have hdiv := Nat.div_add_mod s 2
  have hmod := Nat.mod_lt s (by norm_num : 0 < 2)
  unfold invpos
  dsimp
  by_cases h1 : i < 2 * (s / 2)
  · rw [if_pos h1]
    by_cases h2 : i % 2 = 0
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      omega
  · rw [if_neg h1]
    omega

lemma pos_invpos {s i : ℕ} (hi : i < s) : pos s (invpos s i) = i := by
  have hdiv := Nat.div_add_mod s 2
  have hmod := Nat.mod_lt s (by norm_num : 0 < 2)
  unfold pos invpos
  dsimp
  by_cases h1 : i < 2 * (s / 2)
  · rw [if_pos h1]
    by_cases h2 : i % 2 = 0
    · rw [if_pos h2]
      -- pos of i/2
      by_cases h3 : i / 2 < s / 2
      · rw [if_pos h3]
        omega
      · rw [if_neg h3]
        omega
    · rw [if_neg h2]
      by_cases h3 : s - (i + 1) / 2 < s / 2
      · rw [if_pos h3]
        omega
      · rw [if_neg h3]
        by_cases h4 : s % 2 = 1 ∧ s - (i + 1) / 2 = s / 2
        · rw [if_pos h4]
          omega
        · rw [if_neg h4]
          omega
  · rw [if_neg h1]
    -- i = 2q, s odd
    by_cases h3 : i / 2 < s / 2
    · rw [if_pos h3]
      omega
    · rw [if_neg h3]
      by_cases h4 : s % 2 = 1 ∧ i / 2 = s / 2
      · rw [if_pos h4]
        omega
      · rw [if_neg h4]
        omega

noncomputable def depth (A : Finset ℕ) : ℕ :=
  Finset.strongInductionOn A (fun A ih =>
    if hA : A = ∅ then 0
    else
      let s := A.min' (Finset.nonempty_iff_ne_empty.mpr hA)
      let P := A.erase s
      if hP : P = ∅ then s + 1
      else
        let p := P.min' (Finset.nonempty_iff_ne_empty.mpr hP)
        ih P (Finset.erase_ssubset (A.min'_mem _)) + pos p s + 1)

lemma depth_eq (A : Finset ℕ) :
    depth A =
      if hA : A = ∅ then 0
      else
        let s := A.min' (Finset.nonempty_iff_ne_empty.mpr hA)
        let P := A.erase s
        if hP : P = ∅ then s + 1
        else
          let p := P.min' (Finset.nonempty_iff_ne_empty.mpr hP)
          depth P + pos p s + 1 := by
  unfold depth
  rw [Finset.strongInductionOn_eq]

noncomputable def parent (A : Finset ℕ) : Finset ℕ :=
  if hA : A = ∅ then ∅
  else
    let s := A.min' (Finset.nonempty_iff_ne_empty.mpr hA)
    let P := A.erase s
    if hP : P = ∅ then
      if s = 0 then ∅ else {s - 1}
    else
      let p := P.min' (Finset.nonempty_iff_ne_empty.mpr hP)
      let i := pos p s
      if i = 0 then P else insert (invpos p (i - 1)) P

lemma parent_depth (A : Finset ℕ) (hA : A ≠ ∅) : depth (parent A) + 1 = depth A := by
  classical
  unfold parent
  rw [dif_neg hA]
  dsimp
  let s := A.min' (Finset.nonempty_iff_ne_empty.mpr hA)
  let P := A.erase s
  have hsmem : s ∈ A := A.min'_mem _
  have hsP : s ∉ P := by simp [P]
  by_cases hP : P = ∅
  · have hAeq : A = {s} := by
      rcases (Finset.erase_eq_empty_iff A s).mp hP with h | h
      · exact False.elim (hA h)
      · exact h
    have hdepthA : depth A = s + 1 := by
      rw [depth_eq A]
      rw [dif_neg hA]
      dsimp
      rw [dif_pos hP]
    have hparent : (if hP' : P = ∅ then (if s = 0 then ∅ else {s - 1}) else
        let p := P.min' (Finset.nonempty_iff_ne_empty.mpr hP')
        let i := pos p s
        if i = 0 then P else insert (invpos p (i - 1)) P) =
        (if s = 0 then ∅ else {s - 1}) := dif_pos hP
    -- rewrite goal using hAeq? parent already unfolded with A; use hP directly
    rw [dif_pos hP]
    by_cases hs0 : s = 0
    · rw [if_pos hs0]
      have : depth (∅ : Finset ℕ) = 0 := by rw [depth_eq]; simp
      rw [this]
      omega
    · rw [if_neg hs0]
      have hd : depth ({s - 1} : Finset ℕ) = (s - 1) + 1 := by
        rw [depth_eq]
        have hne : ({s - 1} : Finset ℕ) ≠ ∅ := by simp
        rw [dif_neg hne]
        dsimp
        have herase : ({s - 1} : Finset ℕ).erase (({s - 1} : Finset ℕ).min' (Finset.nonempty_iff_ne_empty.mpr hne)) = ∅ := by
          simp
        rw [dif_pos herase]
        simp
      rw [hd]
      omega
  · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
    let p := P.min' hPne
    have hpmem : p ∈ P := P.min'_mem _
    have hsp : s < p := by
      have hsin : s ∈ A := hsmem
      have hpA : p ∈ A := Finset.mem_of_mem_erase hpmem
      have hle : s ≤ p := A.min'_le p hpA
      exact lt_of_le_of_ne hle (by intro h; exact hsP (h ▸ hpmem))
    let i := pos p s
    have hi : i < p := pos_lt hsp
    have hdepthA : depth A = depth P + i + 1 := by
      rw [depth_eq A]
      rw [dif_neg hA]
      dsimp
      rw [dif_neg hP]
    rw [dif_neg hP]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, hdepthA, hi0]
    · rw [if_neg hi0, hdepthA]
      let prev := invpos p (i - 1)
      have hprevlt : prev < p := invpos_lt (by omega)
      have hprevnot : prev ∉ P := by
        intro hmem
        exact not_lt_of_ge (P.min'_le prev hmem) hprevlt
      have hmin : (insert prev P).min' (Finset.insert_nonempty prev P) = prev := by
        rw [Finset.min'_insert prev P hPne]
        exact min_eq_left (le_of_lt hprevlt)
      have herase : (insert prev P).erase prev = P := Finset.erase_insert hprevnot
      have hdepthparent : depth (insert prev P) = depth P + (i - 1) + 1 := by
        rw [depth_eq (insert prev P)]
        have hne : insert prev P ≠ ∅ := by simp
        rw [dif_neg hne]
        dsimp
        -- min and erase rewrite
        have hmin' : (insert prev P).min' (Finset.nonempty_iff_ne_empty.mpr hne) = prev := by
          exact hmin
        -- use simp with hmin', herase
        have hpos : pos p prev = i - 1 := pos_invpos (by omega)
        simp [hmin', herase, hP, hpos, p]
      rw [hdepthparent]
      omega

noncomputable def C (A : Finset ℕ) : List Bool :=
  if h : A = ∅ then []
  else C (parent A) ++ [decide (0 ∈ A)]
termination_by depth A
decreasing_by
  have := parent_depth A h
  omega

lemma C_nil : C ∅ = [] := by
  rw [C]
  simp

lemma C_nonempty (A : Finset ℕ) (hA : A ≠ ∅) : C A = C (parent A) ++ [decide (0 ∈ A)] := by
  rw [C]
  simp [hA]


lemma depth_nil : depth (∅ : Finset ℕ) = 0 := by
  rw [depth_eq]
  simp

lemma C_length (A : Finset ℕ) : (C A).length = depth A := by
  induction A using C.induct with
  | case1 => simp [C_nil, depth_nil]
  | case2 A hA ih =>
      rw [C_nonempty A hA]
      simp [ih]
      have := parent_depth A hA
      omega

lemma invpos_pos {s l : ℕ} (hl : l < s) : invpos s (pos s l) = l := by
  have hdiv := Nat.div_add_mod s 2
  have hmod := Nat.mod_lt s (by norm_num : 0 < 2)
  unfold pos invpos
  dsimp
  by_cases h1 : l < s / 2
  · rw [if_pos h1]
    have hi : 2 * l < 2 * (s / 2) := by omega
    rw [if_pos hi]
    have hmod2 : (2 * l) % 2 = 0 := by omega
    rw [if_pos hmod2]
    omega
  · rw [if_neg h1]
    by_cases h2 : s % 2 = 1 ∧ l = s / 2
    · rw [if_pos h2]
      have hs : s = 2 * (s / 2) + 1 := by omega
      have hi : ¬ s - 1 < 2 * (s / 2) := by omega
      rw [if_neg hi]
      omega
    · rw [if_neg h2]
      have hi : 2 * (s - l) - 1 < 2 * (s / 2) := by omega
      rw [if_pos hi]
      have hmod2 : (2 * (s - l) - 1) % 2 = 1 := by omega
      rw [if_neg (by omega : ¬ (2 * (s - l) - 1) % 2 = 0)]
      omega

lemma pos_injective {s l l' : ℕ} (hl : l < s) (hl' : l' < s) (h : pos s l = pos s l') : l = l' := by
  have := congrArg (invpos s) h
  rwa [invpos_pos hl, invpos_pos hl'] at this

lemma pos_zero (s : ℕ) : pos s 0 = 0 := by
  unfold pos
  dsimp
  by_cases h : 0 < s / 2
  · rw [if_pos h]
  · rw [if_neg h]
    by_cases h2 : s % 2 = 1 ∧ 0 = s / 2
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      omega

lemma pos_pos {s l : ℕ} (hl : 0 < l) (hls : l < s) : 0 < pos s l := by
  have hdiv := Nat.div_add_mod s 2
  have hmod := Nat.mod_lt s (by norm_num : 0 < 2)
  unfold pos
  dsimp
  by_cases h1 : l < s / 2
  · rw [if_pos h1]
    omega
  · rw [if_neg h1]
    by_cases h2 : s % 2 = 1 ∧ l = s / 2
    · rw [if_pos h2]
      omega
    · rw [if_neg h2]
      omega

lemma parent_of_mem_zero (A : Finset ℕ) (h : 0 ∈ A) : parent A = A.erase 0 := by
  classical
  let P := A.erase 0
  have hAeq : A = insert 0 P := (Finset.insert_erase h).symm
  have hnot : 0 ∉ P := by simp [P]
  have herase : (insert 0 P).erase 0 = P := Finset.erase_insert hnot
  rw [hAeq, herase]
  unfold parent
  have hne : insert 0 P ≠ ∅ := by simp
  have hmin : (insert 0 P).min' (Finset.nonempty_iff_ne_empty.mpr hne) = 0 := by
    by_cases hP : P = ∅
    · simp [hP]
    · have hPne := Finset.nonempty_iff_ne_empty.mpr hP
      rw [Finset.min'_insert 0 P hPne]
      exact min_eq_left (Nat.zero_le _)
  by_cases hP : P = ∅
  · simp [hne, hmin, herase, hP]
  · simp [hne, hmin, herase, hP, pos_zero]

lemma parent_nonempty (A : Finset ℕ) (hA : A ≠ ∅) (h0 : 0 ∉ A) : parent A ≠ ∅ := by
  classical
  unfold parent
  rw [dif_neg hA]
  dsimp
  let s := A.min' (Finset.nonempty_iff_ne_empty.mpr hA)
  have hspos : 0 < s := by
    have hsmem := A.min'_mem (Finset.nonempty_iff_ne_empty.mpr hA)
    exact Nat.pos_of_ne_zero (by intro h; exact h0 (h ▸ hsmem))
  by_cases hP : A.erase s = ∅
  · rw [dif_pos hP]
    have hsne : s ≠ 0 := by omega
    rw [if_neg hsne]
    simp
  · rw [dif_neg hP]
    dsimp
    let p := (A.erase s).min' (Finset.nonempty_iff_ne_empty.mpr hP)
    have hsp : s < p := by
      have hpmem := (A.erase s).min'_mem (Finset.nonempty_iff_ne_empty.mpr hP)
      have hpA := Finset.mem_of_mem_erase hpmem
      have hle : s ≤ p := A.min'_le p hpA
      have hne : s ≠ p := by
        intro heq
        exact (Finset.mem_erase.mp hpmem).1 heq.symm
      exact lt_of_le_of_ne hle hne
    have hpos : 0 < pos p s := pos_pos hspos hsp
    rw [if_neg (by omega : pos p s ≠ 0)]
    simp

lemma parent_erase_min (A : Finset ℕ) (hA : A ≠ ∅) (h0 : 0 ∉ A) :
    (parent A).erase ((parent A).min' (Finset.nonempty_iff_ne_empty.mpr (parent_nonempty A hA h0))) =
      A.erase (A.min' (Finset.nonempty_iff_ne_empty.mpr hA)) := by
  classical
  let s := A.min' (Finset.nonempty_iff_ne_empty.mpr hA)
  let P := A.erase s
  have hspos : 0 < s := by
    have hsmem := A.min'_mem (Finset.nonempty_iff_ne_empty.mpr hA)
    exact Nat.pos_of_ne_zero (by intro h; exact h0 (h ▸ hsmem))
  by_cases hP : P = ∅
  · have hAeq : A = {s} := by
      rcases (Finset.erase_eq_empty_iff A s).mp hP with h | h
      · exact False.elim (hA h)
      · exact h
    have hpA : parent A = {s - 1} := by
      unfold parent
      rw [dif_neg hA]
      dsimp
      rw [dif_pos hP]
      have hsne : s ≠ 0 := by omega
      rw [if_neg hsne]
    simp only [hpA]
    simp
    exact hP.symm
  · have hPne := Finset.nonempty_iff_ne_empty.mpr hP
    let p := P.min' hPne
    have hsp : s < p := by
      have hpmem := P.min'_mem hPne
      have hpA := Finset.mem_of_mem_erase hpmem
      have hle : s ≤ p := A.min'_le p hpA
      have hne : s ≠ p := by
        intro heq
        exact (Finset.mem_erase.mp hpmem).1 heq.symm
      exact lt_of_le_of_ne hle hne
    let i := pos p s
    have hi : i < p := pos_lt hsp
    have hpos : 0 < i := pos_pos hspos hsp
    let prev := invpos p (i - 1)
    have hprevlt : prev < p := invpos_lt (by omega)
    have hprevnot : prev ∉ P := by
      intro hmem
      exact not_lt_of_ge (P.min'_le prev hmem) hprevlt
    have hpA : parent A = insert prev P := by
      unfold parent
      rw [dif_neg hA]
      dsimp
      rw [dif_neg hP]
      have : i ≠ 0 := by omega
      rw [if_neg this]
    simp only [hpA]
    have hmin : (insert prev P).min' (Finset.insert_nonempty prev P) = prev := by
      rw [Finset.min'_insert prev P hPne]
      exact min_eq_left (le_of_lt hprevlt)
    rw [hmin]
    exact Finset.erase_insert hprevnot

lemma parent_of_erase_empty (A : Finset ℕ) (hA : A ≠ ∅) (h0 : 0 ∉ A)
    (hP : A.erase (A.min' (Finset.nonempty_iff_ne_empty.mpr hA)) = ∅) :
    parent A = {A.min' (Finset.nonempty_iff_ne_empty.mpr hA) - 1} := by
  classical
  unfold parent
  rw [dif_neg hA]
  dsimp
  rw [dif_pos hP]
  have hspos : 0 < A.min' (Finset.nonempty_iff_ne_empty.mpr hA) := by
    have hsmem := A.min'_mem (Finset.nonempty_iff_ne_empty.mpr hA)
    exact Nat.pos_of_ne_zero (by intro h; exact h0 (h ▸ hsmem))
  rw [if_neg (by omega)]

lemma parent_decompose (A : Finset ℕ) (hA : A ≠ ∅) (h0 : 0 ∉ A)
    (hP : A.erase (A.min' (Finset.nonempty_iff_ne_empty.mpr hA)) ≠ ∅) :
    parent A = insert (invpos ((A.erase (A.min' (Finset.nonempty_iff_ne_empty.mpr hA))).min'
        (Finset.nonempty_iff_ne_empty.mpr hP))
        (pos ((A.erase (A.min' (Finset.nonempty_iff_ne_empty.mpr hA))).min'
        (Finset.nonempty_iff_ne_empty.mpr hP)) (A.min' (Finset.nonempty_iff_ne_empty.mpr hA)) - 1))
      (A.erase (A.min' (Finset.nonempty_iff_ne_empty.mpr hA))) := by
  classical
  unfold parent
  rw [dif_neg hA]
  dsimp
  rw [dif_neg hP]
  have hspos : 0 < A.min' (Finset.nonempty_iff_ne_empty.mpr hA) := by
    have hsmem := A.min'_mem (Finset.nonempty_iff_ne_empty.mpr hA)
    exact Nat.pos_of_ne_zero (by intro h; exact h0 (h ▸ hsmem))
  have hsp : A.min' (Finset.nonempty_iff_ne_empty.mpr hA) <
      (A.erase (A.min' (Finset.nonempty_iff_ne_empty.mpr hA))).min'
        (Finset.nonempty_iff_ne_empty.mpr hP) := by
    let s := A.min' (Finset.nonempty_iff_ne_empty.mpr hA)
    let P := A.erase s
    have hpmem := P.min'_mem (Finset.nonempty_iff_ne_empty.mpr hP)
    have hpA := Finset.mem_of_mem_erase hpmem
    have hle : s ≤ P.min' (Finset.nonempty_iff_ne_empty.mpr hP) := A.min'_le _ hpA
    have hne : s ≠ P.min' (Finset.nonempty_iff_ne_empty.mpr hP) := by
      intro heq
      exact (Finset.mem_erase.mp hpmem).1 heq.symm
    exact lt_of_le_of_ne hle hne
  have hpos : 0 < pos _ _ := pos_pos hspos hsp
  rw [if_neg (by omega)]

lemma parent_slot_injective {A B : Finset ℕ} (hp : parent A = parent B)
    (hs : (0 ∈ A) ↔ (0 ∈ B)) : A = B := by
  classical
  by_cases h0A : 0 ∈ A
  · have h0B := hs.mp h0A
    have hpa := parent_of_mem_zero A h0A
    have hpb := parent_of_mem_zero B h0B
    have herase : A.erase 0 = B.erase 0 := by rw [← hpa, ← hpb, hp]
    rw [← Finset.insert_erase h0A, ← Finset.insert_erase h0B, herase]
  · have h0B : 0 ∉ B := by
      intro h
      exact h0A (hs.mpr h)
    by_cases hAe : A = ∅
    · have hpa : parent A = ∅ := by
        rw [hAe]
        unfold parent
        simp
      have hpb : parent B = ∅ := by rw [← hp, hpa]
      by_cases hBe : B = ∅
      · exact hAe.trans hBe.symm
      · exact False.elim (parent_nonempty B hBe h0B hpb)
    · have hAne : A ≠ ∅ := hAe
      have hpAnon := parent_nonempty A hAne h0A
      have hBne : B ≠ ∅ := by
        intro hBe
        have hpb : parent B = ∅ := by
          rw [hBe]
          unfold parent
          simp
        exact hpAnon (hp.trans hpb)
      let sA := A.min' (Finset.nonempty_iff_ne_empty.mpr hAne)
      let sB := B.min' (Finset.nonempty_iff_ne_empty.mpr hBne)
      let P := A.erase sA
      have hPA := parent_erase_min A hAne h0A
      have hPB := parent_erase_min B hBne h0B
      -- P_A = P_B via parent equality; need rewrite parents in hPA/hPB
      have hPeq : P = B.erase sB := by
        simp only [hp] at hPA
        exact hPA.symm.trans hPB
      have hsApos : 0 < sA := by
        have hsmem := A.min'_mem (Finset.nonempty_iff_ne_empty.mpr hAne)
        exact Nat.pos_of_ne_zero (by intro h; exact h0A (h ▸ hsmem))
      have hsBpos : 0 < sB := by
        have hsmem := B.min'_mem (Finset.nonempty_iff_ne_empty.mpr hBne)
        exact Nat.pos_of_ne_zero (by intro h; exact h0B (h ▸ hsmem))
      by_cases hPempty : P = ∅
      · have hPBempty : B.erase sB = ∅ := by rw [← hPeq, hPempty]
        have hAeq : A = {sA} := by
          rcases (Finset.erase_eq_empty_iff A sA).mp hPempty with h | h
          · exact False.elim (hAne h)
          · exact h
        have hBeq : B = {sB} := by
          rcases (Finset.erase_eq_empty_iff B sB).mp hPBempty with h | h
          · exact False.elim (hBne h)
          · exact h
        have hpa := parent_of_erase_empty A hAne h0A hPempty
        have hpb := parent_of_erase_empty B hBne h0B hPBempty
        have hsing : {sA - 1} = ({sB - 1} : Finset ℕ) := by rw [← hpa, ← hpb, hp]
        have hsub : sA - 1 = sB - 1 := Finset.singleton_inj.mp hsing
        have hseq : sA = sB := by omega
        rw [hAeq, hBeq, hseq]
      · have hPBne : B.erase sB ≠ ∅ := by rw [← hPeq]; exact hPempty
        have hpa := parent_decompose A hAne h0A hPempty
        have hpb := parent_decompose B hBne h0B hPBne
        let p := P.min' (Finset.nonempty_iff_ne_empty.mpr hPempty)
        let iA := pos p sA
        let iB := pos p sB
        let prevA := invpos p (iA - 1)
        let prevB := invpos p (iB - 1)
        have hspA : sA < p := by
          have hpmem := P.min'_mem (Finset.nonempty_iff_ne_empty.mpr hPempty)
          have hpA := Finset.mem_of_mem_erase hpmem
          have hle : sA ≤ p := A.min'_le p hpA
          have hne : sA ≠ p := by
            intro heq
            exact (Finset.mem_erase.mp hpmem).1 heq.symm
          exact lt_of_le_of_ne hle hne
        have hspB : sB < p := by
          have hpmem : p ∈ B.erase sB := by rw [← hPeq]; exact P.min'_mem _
          have hpB := Finset.mem_of_mem_erase hpmem
          have hle : sB ≤ p := B.min'_le p hpB
          have hne : sB ≠ p := by
            intro heq
            exact (Finset.mem_erase.mp hpmem).1 heq.symm
          exact lt_of_le_of_ne hle hne
        have hiA : iA < p := pos_lt hspA
        have hiB : iB < p := pos_lt hspB
        have hiApos : 0 < iA := pos_pos hsApos hspA
        have hiBpos : 0 < iB := pos_pos hsBpos hspB
        have hprevAlt : prevA < p := invpos_lt (by omega)
        have hprevBlt : prevB < p := invpos_lt (by omega)
        have hprevAnot : prevA ∉ P := by
          intro hmem
          exact not_lt_of_ge (P.min'_le prevA hmem) hprevAlt
        have hins : insert prevA P = insert prevB P := by
          have h := hp
          rw [hpa, hpb] at h
          simpa [P, hPeq, p, iA, iB, prevA, prevB, sA, sB] using h
        have hprev : prevA = prevB := (Finset.insert_inj hprevAnot).mp hins
        have hposA : pos p prevA = iA - 1 := pos_invpos (by omega)
        have hposB : pos p prevB = iB - 1 := pos_invpos (by omega)
        have hi_eq : iA = iB := by
          have := congrArg (pos p) hprev
          rw [hposA, hposB] at this
          omega
        have hseq : sA = sB := pos_injective hspA hspB hi_eq
        have hsAmem : sA ∈ A := A.min'_mem _
        have hsBmem : sB ∈ B := B.min'_mem _
        have hAins : A = insert sA P := (Finset.insert_erase hsAmem).symm
        have hBins : B = insert sB (B.erase sB) := (Finset.insert_erase hsBmem).symm
        rw [hAins, hBins, ← hPeq, hseq]


lemma C_injective : Function.Injective C := by
  intro A
  induction A using C.induct with
  | case1 =>
      intro B h
      by_cases hB : B = ∅
      · exact hB.symm
      · have := congrArg List.length h
        rw [C_nil, C_nonempty B hB] at this
        simp at this
  | case2 A hA ih =>
      intro B h
      by_cases hB : B = ∅
      · subst hB
        have := congrArg List.length h
        rw [C_nil, C_nonempty A hA] at this
        simp at this
      · have hA' := C_nonempty A hA
        have hB' := C_nonempty B hB
        rw [hA', hB'] at h
        have hlen : (C (parent A)).length = (C (parent B)).length := by
          have := congrArg List.length h
          simpa using this
        have happend := List.append_inj h hlen
        have hparent : parent A = parent B := ih happend.1
        have hslot : decide (0 ∈ A) = decide (0 ∈ B) := by
          have := happend.2
          exact List.singleton_inj.mp this
        have hiff : (0 ∈ A) ↔ (0 ∈ B) := by
          have := congrArg (fun b => b = true) hslot
          simpa using this
        exact parent_slot_injective hparent hiff

lemma parent_child_zero (B : Finset ℕ) (hB : B ≠ ∅) {h : ℕ}
    (hh : h < B.min' (Finset.nonempty_iff_ne_empty.mpr hB))
    (hi : pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) h = 0) :
    parent (insert h B) = B := by
  classical
  have hnot : h ∉ B := by
    intro hmem
    exact not_lt_of_ge (B.min'_le h hmem) hh
  have hA : insert h B ≠ ∅ := by simp
  have hmin : (insert h B).min' (Finset.nonempty_iff_ne_empty.mpr hA) = h := by
    rw [Finset.min'_insert h B (Finset.nonempty_iff_ne_empty.mpr hB)]
    exact min_eq_left (le_of_lt hh)
  have herase : (insert h B).erase h = B := Finset.erase_insert hnot
  unfold parent
  simp [hA, hmin, herase, hB, hi]

lemma parent_child_succ (B : Finset ℕ) (hB : B ≠ ∅) {h : ℕ}
    (hh : h < B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) {k : ℕ}
    (hi : pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) h = k + 1) :
    parent (insert h B) = insert (invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) k) B := by
  classical
  have hnot : h ∉ B := by
    intro hmem
    exact not_lt_of_ge (B.min'_le h hmem) hh
  have hA : insert h B ≠ ∅ := by simp
  have hmin : (insert h B).min' (Finset.nonempty_iff_ne_empty.mpr hA) = h := by
    rw [Finset.min'_insert h B (Finset.nonempty_iff_ne_empty.mpr hB)]
    exact min_eq_left (le_of_lt hh)
  have herase : (insert h B).erase h = B := Finset.erase_insert hnot
  unfold parent
  simp [hA, hmin, herase, hB, hi]

lemma parent_iterate_child (B : Finset ℕ) (hB : B ≠ ∅) (i : ℕ) :
    ∀ {h : ℕ}, h < B.min' (Finset.nonempty_iff_ne_empty.mpr hB) →
      pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) h = i →
      parent^[i + 1] (insert h B) = B := by
  induction i with
  | zero =>
      intro h hh hi
      rw [Function.iterate_succ_apply, Function.iterate_zero_apply]
      exact parent_child_zero B hB hh hi
  | succ k ih =>
      intro h hh hi
      have hparent := parent_child_succ B hB hh hi
      have hklt : k < B.min' (Finset.nonempty_iff_ne_empty.mpr hB) := by
        have := pos_lt hh
        omega
      have hprevlt : invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) k <
          B.min' (Finset.nonempty_iff_ne_empty.mpr hB) := invpos_lt hklt
      have hposprev : pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB))
          (invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) k) = k := pos_invpos hklt
      rw [Function.iterate_succ_apply, hparent]
      exact ih hprevlt hposprev

lemma parent_iterate_between (B : Finset ℕ) (hB : B ≠ ∅) {i j : ℕ} (hij : i ≤ j) :
    j < B.min' (Finset.nonempty_iff_ne_empty.mpr hB) →
      parent^[j - i] (insert (invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) j) B) =
        insert (invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) i) B := by
  induction j, hij using Nat.le_induction with
  | base =>
      intro hj
      simp
  | succ n hin ih =>
      intro hj
      have hnlt : n < B.min' (Finset.nonempty_iff_ne_empty.mpr hB) := by omega
      have hpos : pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB))
          (invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) (n + 1)) = n + 1 := pos_invpos hj
      have hparent := parent_child_succ B hB (invpos_lt hj) hpos
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply, hparent]
      exact ih hnlt

lemma parent_iterate_child_le (B : Finset ℕ) (hB : B ≠ ∅) {h l : ℕ}
    (hh : h < B.min' (Finset.nonempty_iff_ne_empty.mpr hB))
    (hl : l < B.min' (Finset.nonempty_iff_ne_empty.mpr hB))
    (hij : pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) h ≤
      pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) l) :
    parent^[pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) l -
        pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) h] (insert l B) = insert h B := by
  have hheq : h = invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB))
      (pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) h) := (invpos_pos hh).symm
  have hleq : l = invpos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB))
      (pos (B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) l) := (invpos_pos hl).symm
  have h := parent_iterate_between B hB hij (pos_lt hl)
  rwa [← hleq, ← hheq] at h

lemma parent_singleton_succ (n : ℕ) : parent ({n + 1} : Finset ℕ) = {n} := by
  unfold parent
  have hne : ({n + 1} : Finset ℕ) ≠ ∅ := by simp
  rw [dif_neg hne]
  dsimp
  have hmin : ({n + 1} : Finset ℕ).min' (Finset.nonempty_iff_ne_empty.mpr hne) = n + 1 := by simp
  have herase : ({n + 1} : Finset ℕ).erase (n + 1) = ∅ := by simp
  simp [hmin, herase]

lemma parent_iterate_singleton {h m : ℕ} (hle : h ≤ m) :
    parent^[m - h] ({m} : Finset ℕ) = {h} := by
  induction m, hle using Nat.le_induction with
  | base => simp
  | succ n hin ih =>
      have hsub : n + 1 - h = (n - h) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply, parent_singleton_succ]
      exact ih

lemma parent_zero_singleton : parent ({0} : Finset ℕ) = ∅ := by
  unfold parent
  simp

lemma parent_iterate_singleton_zero (m : ℕ) : parent^[m + 1] ({m} : Finset ℕ) = ∅ := by
  rw [Function.iterate_succ_apply']
  have h := parent_iterate_singleton (Nat.zero_le m)
  simp at h
  rw [h]
  exact parent_zero_singleton


lemma ruler_ancestor_iterate (B : Finset ℕ) (hB : B ≠ ∅) (D : Finset ℕ) :
    (∀ x ∈ D, x < B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) →
      ∃ k, parent^[k] (B ∪ D) = B ∧
        k ≤ 2 * B.min' (Finset.nonempty_iff_ne_empty.mpr hB) ∧
        (∀ hDne : D.Nonempty, k ≤ 4 * (D.max' hDne + 1)) := by
  induction D using Finset.strongInductionOn generalizing B hB with
  | _ D ih =>
      intro hD
      by_cases hDne : D.Nonempty
      · let h := D.max' hDne
        have hhmem : h ∈ D := D.max'_mem hDne
        have hhlt : h < B.min' (Finset.nonempty_iff_ne_empty.mpr hB) := hD h hhmem
        let D' := D.erase h
        have hD'sub : D' ⊂ D := Finset.erase_ssubset hhmem
        let C := insert h B
        have hCne : C ≠ ∅ := by simp [C]
        have hCmin : C.min' (Finset.nonempty_iff_ne_empty.mpr hCne) = h := by
          rw [Finset.min'_insert h B (Finset.nonempty_iff_ne_empty.mpr hB)]
          exact min_eq_left (le_of_lt hhlt)
        have hD' : ∀ x ∈ D', x < C.min' (Finset.nonempty_iff_ne_empty.mpr hCne) := by
          intro x hx
          rw [hCmin]
          have hxD : x ∈ D := Finset.mem_of_mem_erase hx
          have hxne : x ≠ h := (Finset.mem_erase.mp hx).1
          have hxle : x ≤ h := D.le_max' x hxD
          exact lt_of_le_of_ne hxle hxne
        have hCD' : C ∪ D' = B ∪ D := by
          ext x
          simp only [C, D', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hx
            rcases hx with (rfl | hx) | ⟨_, hx⟩
            · exact Or.inr hhmem
            · exact Or.inl hx
            · exact Or.inr hx
          · intro hx
            rcases hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · by_cases hxh : x = h
              · exact Or.inl (Or.inl hxh)
              · exact Or.inr ⟨hxh, hx⟩
        obtain ⟨k1, hk1, hk1le, _⟩ := ih D' hD'sub C hCne hD'
        rw [hCD'] at hk1
        rw [hCmin] at hk1le
        let p := B.min' (Finset.nonempty_iff_ne_empty.mpr hB)
        let i := pos p h
        have hiter := parent_iterate_child B hB i hhlt rfl
        let k2 := i + 1
        have hk2bound := pos_bound hhlt
        have hk2le1 : k2 ≤ 2 * (p - h) := by
          dsimp [p, i, k2] at hk2bound ⊢
          have : min (h + 1) (B.min' (Finset.nonempty_iff_ne_empty.mpr hB) - h) ≤
              B.min' (Finset.nonempty_iff_ne_empty.mpr hB) - h := min_le_right _ _
          omega
        have hk2le2 : k2 ≤ 2 * (h + 1) := by
          dsimp [p, i, k2] at hk2bound ⊢
          have : min (h + 1) (B.min' (Finset.nonempty_iff_ne_empty.mpr hB) - h) ≤ h + 1 := min_le_left _ _
          omega
        refine ⟨k2 + k1, ?_, ?_, ?_⟩
        · rw [Function.iterate_add_apply, hk1]
          exact hiter
        · dsimp [p, i, k2] at hk1le hk2le1 ⊢
          have hp : h ≤ B.min' (Finset.nonempty_iff_ne_empty.mpr hB) := le_of_lt hhlt
          omega
        · intro hne
          have hmax : D.max' hne = h := rfl
          rw [hmax]
          dsimp [p, i, k2] at hk1le hk2le2 ⊢
          omega
      · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDne
        refine ⟨0, ?_, by simp, ?_⟩
        · simp [hDe]
        · intro hne
          exact False.elim (hDne hne)

lemma pos_pred_le {p : ℕ} (hp : 0 < p) : pos p (p - 1) + 1 ≤ 2 := by
  have h := pos_bound (show p - 1 < p by omega)
  have hmin : min (p - 1 + 1) (p - (p - 1)) ≤ 1 := by
    have : p - (p - 1) = 1 := by omega
    rw [this]
    exact min_le_right _ _
  omega

lemma union_erase_max (B D : Finset ℕ) {h : ℕ} (hhmem : h ∈ D) :
    insert h B ∪ D.erase h = B ∪ D := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hx
    rcases hx with (rfl | hx) | ⟨_, hx⟩
    · exact Or.inr hhmem
    · exact Or.inl hx
    · exact Or.inr hx
  · intro hx
    rcases hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · by_cases hxh : x = h
      · exact Or.inl (Or.inl hxh)
      · exact Or.inr ⟨hxh, hx⟩

lemma vertical_iterate (B : Finset ℕ) (hB : B ≠ ∅) (D : Finset ℕ)
    (hD : ∀ x ∈ D, x < B.min' (Finset.nonempty_iff_ne_empty.mpr hB)) :
    ∃ k, parent^[k] (B ∪ D) = B ∧
      (∀ hDne : D.Nonempty, D.max' hDne + 1 < B.min' (Finset.nonempty_iff_ne_empty.mpr hB) →
        k ≤ 4 * (D.max' hDne + 1)) ∧
      (∀ hDne : D.Nonempty, D.max' hDne + 1 = B.min' (Finset.nonempty_iff_ne_empty.mpr hB) →
        (∀ hD'ne : (D.erase (D.max' hDne)).Nonempty,
          k ≤ 2 + 4 * ((D.erase (D.max' hDne)).max' hD'ne + 1)) ∧
        ((D.erase (D.max' hDne)) = ∅ → k ≤ 2)) := by
  classical
  by_cases hDne : D.Nonempty
  · let h := D.max' hDne
    let p := B.min' (Finset.nonempty_iff_ne_empty.mpr hB)
    have hhmem : h ∈ D := D.max'_mem hDne
    have hhlt : h < p := hD h hhmem
    by_cases hlt : h + 1 < p
    · obtain ⟨k, hk, _, hsecond⟩ := ruler_ancestor_iterate B hB D hD
      refine ⟨k, hk, ?_, ?_⟩
      · intro hne _
        have hmax : D.max' hne = h := rfl
        rw [hmax]
        exact hsecond hne
      · intro hne heq
        have hmax : D.max' hne = h := rfl
        rw [hmax] at heq
        exact False.elim (ne_of_lt hlt heq)
    · have heq : h + 1 = p := by omega
      let D' := D.erase h
      let C := insert h B
      have hCne : C ≠ ∅ := by simp [C]
      have hCmin : C.min' (Finset.nonempty_iff_ne_empty.mpr hCne) = h := by
        rw [Finset.min'_insert h B (Finset.nonempty_iff_ne_empty.mpr hB)]
        exact min_eq_left (le_of_lt hhlt)
      have hCD : C ∪ D' = B ∪ D := union_erase_max B D hhmem
      have hD' : ∀ x ∈ D', x < C.min' (Finset.nonempty_iff_ne_empty.mpr hCne) := by
        intro x hx
        rw [hCmin]
        have hxD : x ∈ D := Finset.mem_of_mem_erase hx
        have hxne : x ≠ h := (Finset.mem_erase.mp hx).1
        have hxle : x ≤ h := D.le_max' x hxD
        exact lt_of_le_of_ne hxle hxne
      have hhp : h = p - 1 := by omega
      have hiter := parent_iterate_child B hB (pos p h) hhlt rfl
      have hk2 : pos p h + 1 ≤ 2 := by
        rw [hhp]
        exact pos_pred_le (by omega)
      by_cases hD'empty : D' = ∅
      · refine ⟨pos p h + 1, ?_, ?_, ?_⟩
        · have hA : B ∪ D = C := by
            rw [← hCD, hD'empty]
            simp [C]
          rw [hA]
          exact hiter
        · intro hne hlt'
          have hmax : D.max' hne = h := rfl
          rw [hmax] at hlt'
          exact False.elim (hlt hlt')
        · intro hne heq'
          constructor
          · intro hD'ne
            have : D.erase (D.max' hne) = D' := by
              have hmax : D.max' hne = h := rfl
              rw [hmax]
            rw [this] at hD'ne
            exact False.elim (Finset.nonempty_iff_ne_empty.mp hD'ne hD'empty)
          · intro _
            exact hk2
      · have hD'ne : D'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD'empty
        obtain ⟨k1, hk1, _, hsecond1⟩ := ruler_ancestor_iterate C hCne D' hD'
        rw [hCD] at hk1
        refine ⟨pos p h + 1 + k1, ?_, ?_, ?_⟩
        · rw [Function.iterate_add_apply, hk1]
          exact hiter
        · intro hne hlt'
          have hmax : D.max' hne = h := rfl
          rw [hmax] at hlt'
          exact False.elim (hlt hlt')
        · intro hne heq'
          have hmax : D.max' hne = h := rfl
          have hDerase : D.erase (D.max' hne) = D' := by rw [hmax]
          constructor
          · intro hD''ne
            have hbound := hsecond1 hD''ne
            -- hD''ne : (D.erase (D.max' hne)).Nonempty; rewrite to D'
            -- max' proof irrelevance should align after hDerase
            have hmax' : (D.erase (D.max' hne)).max' hD''ne = D'.max' (hDerase ▸ hD''ne) := by
              cases hDerase
              rfl
            rw [hmax']
            omega
          · intro hEmpty
            exact False.elim (hD'empty (hDerase ▸ hEmpty))
  · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDne
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [hDe]
    · intro hne
      exact False.elim (hDne hne)
    · intro hne
      exact False.elim (hDne hne)

variable {V : Type*} [Infinite V] {T : SimpleGraph V}

lemma parent_nil : parent (∅ : Finset ℕ) = ∅ := by
  unfold parent
  simp

lemma dist_parent_iterate (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (A B : Finset ℕ) (k : ℕ) (h : parent^[k] A = B) :
    T.dist (EmbedAux.F hT hdeg v0 (C A)) (EmbedAux.F hT hdeg v0 (C B)) ≤ k := by
  classical
  induction k generalizing A with
  | zero =>
      simp at h
      subst h
      simp
  | succ k ih =>
      by_cases hA : A = ∅
      · have hfixed : parent^[k + 1] (∅ : Finset ℕ) = ∅ := Function.iterate_fixed parent_nil _
        have hB : B = ∅ := by
          rw [← h, hA, hfixed]
        subst hB
        subst hA
        simp
      · have h' : parent^[k] (parent A) = B := by
          rwa [Function.iterate_succ_apply] at h
        have hih := ih (parent A) h'
        have hpref : C A = C (parent A) ++ [decide (0 ∈ A)] := C_nonempty A hA
        have hdist : T.dist (EmbedAux.F hT hdeg v0 (C (parent A))) (EmbedAux.F hT hdeg v0 (C A)) ≤ 1 := by
          rw [hpref]
          simpa using EmbedAux.embed_dist_append hT hdeg v0 (C (parent A)) [decide (0 ∈ A)]
        have htri := hT.connected.dist_triangle (u := EmbedAux.F hT hdeg v0 (C A))
          (v := EmbedAux.F hT hdeg v0 (C (parent A))) (w := EmbedAux.F hT hdeg v0 (C B))
        have hdistcomm : T.dist (EmbedAux.F hT hdeg v0 (C A)) (EmbedAux.F hT hdeg v0 (C (parent A))) ≤ 1 := by
          rwa [SimpleGraph.dist_comm]
        omega




lemma size_eq_msb {n i : ℕ} (hi : n.testBit i = true) (higher : ∀ j, i < j → n.testBit j = false) :
    n.size = i + 1 := by
  have hge : 2 ^ i ≤ n := Nat.ge_two_pow_of_testBit hi
  have hlt : n < 2 ^ (i + 1) := by
    apply Nat.lt_of_testBit (i + 1)
    · exact higher (i + 1) (Nat.lt_succ_self i)
    · exact Nat.testBit_two_pow_self
    · intro j hj
      rw [higher j (lt_trans (Nat.lt_succ_self i) hj), Nat.testBit_two_pow]
      simp [ne_of_lt hj]
  have h1 : n.size ≤ i + 1 := Nat.size_le.2 hlt
  have h2 : i < n.size := Nat.lt_size.2 hge
  omega

def R (n : ℕ) : Finset ℕ :=
  (Finset.range n.size).filter (fun k => n.testBit k ≠ n.testBit (k + 1))

lemma R_mem {n k : ℕ} : k ∈ R n ↔ n.testBit k ≠ n.testBit (k + 1) := by
  unfold R
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hk
    have hsize : n.size ≤ k := Nat.le_of_not_gt hk
    have hnlt : n < 2 ^ k := Nat.lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) hsize)
    have hnlt2 : n < 2 ^ (k + 1) := Nat.lt_of_lt_of_le (Nat.lt_size_self n)
      (Nat.pow_le_pow_right (by norm_num) (le_trans hsize (Nat.le_succ k)))
    have h1 := Nat.testBit_eq_false_of_lt hnlt
    have h2 := Nat.testBit_eq_false_of_lt hnlt2
    exact h (h1.trans h2.symm)

lemma R_nonempty {n : ℕ} (hn : n ≠ 0) : (R n).Nonempty := by
  obtain ⟨i, hi, higher⟩ := Nat.exists_most_significant_bit hn
  refine ⟨i, R_mem.mpr ?_⟩
  rw [hi, higher (i + 1) (Nat.lt_succ_self i)]
  simp

lemma R_max {n : ℕ} (hn : n ≠ 0) :
    (R n).max' (R_nonempty hn) = n.size - 1 := by
  obtain ⟨i, hi, higher⟩ := Nat.exists_most_significant_bit hn
  have hsize := size_eq_msb hi higher
  have hM : n.size - 1 = i := by omega
  rw [hM]
  apply (Finset.max'_eq_iff (R n) _ _).mpr
  refine ⟨R_mem.mpr ?_, ?_⟩
  · rw [hi, higher (i + 1) (Nat.lt_succ_self i)]
    simp
  · intro k hk
    have := R_mem.mp hk
    -- need k < size
    unfold R at hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    omega

lemma R_symmDiff_mem {m n k : ℕ} :
    k ∈ symmDiff (R m) (R n) ↔ k ∈ R (m ^^^ n) := by
  rw [Finset.mem_symmDiff, R_mem, R_mem, R_mem]
  cases hmk : m.testBit k <;> cases hmk1 : m.testBit (k + 1) <;>
    cases hnk : n.testBit k <;> cases hnk1 : n.testBit (k + 1) <;>
    simp [hmk, hmk1, hnk, hnk1, Nat.testBit_xor]

lemma R_symmDiff {m n : ℕ} : symmDiff (R m) (R n) = R (m ^^^ n) := by
  ext k
  exact R_symmDiff_mem

lemma R_symmDiff_nonempty {m n : ℕ} (h : m ≠ n) : (symmDiff (R m) (R n)).Nonempty := by
  rw [R_symmDiff]
  exact R_nonempty ((fun hx => h (xor_eq_zero_iff.mp hx)))

lemma R_symmDiff_max {m n : ℕ} (h : m ≠ n) :
    (symmDiff (R m) (R n)).max' (R_symmDiff_nonempty h) = (m ^^^ n).size - 1 := by
  simp only [R_symmDiff]
  exact R_max ((fun hx => h (xor_eq_zero_iff.mp hx)))

lemma bits_eq_of_lt_size_xor {m n k : ℕ} (h : (m ^^^ n).size ≤ k) :
    m.testBit k = n.testBit k := by
  have hlt : m ^^^ n < 2 ^ k := Nat.lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) h)
  have hbit := Nat.testBit_eq_false_of_lt hlt
  have hx := Nat.testBit_xor m n k
  rw [hbit] at hx
  cases hm : m.testBit k <;> cases hn : n.testBit k <;> simp [hm, hn] at hx ⊢

lemma R_filter_eq {m n : ℕ} :
    (R m).filter (fun k => (m ^^^ n).size - 1 < k) =
      (R n).filter (fun k => (m ^^^ n).size - 1 < k) := by
  ext k
  simp only [Finset.mem_filter, R_mem]
  by_cases hk : (m ^^^ n).size - 1 < k
  · have hsize : (m ^^^ n).size ≤ k := by omega
    have hsize1 : (m ^^^ n).size ≤ k + 1 := by omega
    have h0 := bits_eq_of_lt_size_xor hsize
    have h1 := bits_eq_of_lt_size_xor hsize1
    simp [hk, h0, h1]
  · simp [hk]

lemma add_one_bits {q d : ℕ} (hd : 2 ≤ d)
    (hbit : q.testBit d ≠ (q + 1).testBit d) :
    q.testBit 0 = true ∧ q.testBit 1 = true ∧
      (q + 1).testBit 0 = false ∧ (q + 1).testBit 1 = false := by
  let r := q / 4
  let s := q % 4
  have hq : q = 4 * r + s := (Nat.div_add_mod q 4).symm
  have hs : s < 4 := Nat.mod_lt q (by norm_num)
  have hd2 : d = (d - 2) + 2 := by omega
  have hbitdiv : ∀ x : ℕ, x.testBit d = (x / 4).testBit (d - 2) := by
    intro x
    have h := Nat.testBit_add x (d - 2) 2
    rw [← hd2] at h
    exact h
  by_cases hs3 : s = 3
  · have hq3 : q = 4 * r + 3 := by omega
    have hq1 : q + 1 = 4 * (r + 1) := by omega
    constructor
    · rw [Nat.testBit_zero]
      have : q % 2 = 1 := by omega
      simp [this]
    · constructor
      · rw [Nat.testBit_add_one]
        rw [Nat.testBit_zero]
        have : (q / 2) % 2 = 1 := by omega
        simp [this]
      · constructor
        · rw [Nat.testBit_zero]
          have : (q + 1) % 2 = 0 := by omega
          simp [this]
        · rw [Nat.testBit_add_one]
          rw [Nat.testBit_zero]
          have : ((q + 1) / 2) % 2 = 0 := by omega
          simp [this]
  · -- s<3, then (q+1)/4=r, higher bits equal
    have hdiv : (q + 1) / 4 = r := by omega
    have hhigh : q.testBit d = (q + 1).testBit d := by
      rw [hbitdiv q, hbitdiv (q + 1), hdiv]
    exact False.elim (hbit hhigh)

lemma bits_ne_of_msb {m n i : ℕ} (hi : (m ^^^ n).testBit i = true) :
    m.testBit i ≠ n.testBit i := by
  have hx := Nat.testBit_xor m n i
  rw [hi] at hx
  cases hm : m.testBit i <;> cases hn : n.testBit i <;> simp [hm, hn] at hx ⊢

lemma lower_bits {m n k M : ℕ} (hmn : m < n) (hM : (m ^^^ n).testBit M = true)
    (hk : k + 1 < M) (hL : n - m < 2 ^ k) :
    m.testBit k = true ∧ m.testBit (k + 1) = true ∧
      n.testBit k = false ∧ n.testBit (k + 1) = false := by
  let q := m / 2 ^ k
  let q' := n / 2 ^ k
  have hpow : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2) (n := k)
  have hqle : q ≤ q' := Nat.div_le_div_right (le_of_lt hmn)
  have hmlt : m < (q + 1) * 2 ^ k := (Nat.div_lt_iff_lt_mul hpow).mp (Nat.lt_succ_self q)
  have hnlt : n < (q + 2) * 2 ^ k := by
    have h1 : n = m + (n - m) := (Nat.add_sub_of_le (le_of_lt hmn)).symm
    have hexp : (q + 2) * 2 ^ k = (q + 1) * 2 ^ k + 2 ^ k := by ring
    rw [hexp]
    omega
  have hqlt : q' < q + 2 := (Nat.div_lt_iff_lt_mul hpow).mpr hnlt
  have hqle' : q' ≤ q + 1 := by omega
  have hqne : q' ≠ q := by
    intro heq
    have hbits : m.testBit M = n.testBit M := by
      have h := Nat.testBit_add m (M - k) k
      have h' := Nat.testBit_add n (M - k) k
      have hMkk : M - k + k = M := by omega
      rw [hMkk] at h h'
      change m.testBit M = (m / 2 ^ k).testBit (M - k) at h
      change n.testBit M = (n / 2 ^ k).testBit (M - k) at h'
      rw [h, h']
      exact congrArg (fun x => x.testBit (M - k)) heq.symm
    exact bits_ne_of_msb hM hbits
  have hqq : q' = q + 1 := by omega
  have hd : 2 ≤ M - k := by omega
  have hbitdiv : ∀ x : ℕ, x.testBit M = (x / 2 ^ k).testBit (M - k) := by
    intro x
    have h := Nat.testBit_add x (M - k) k
    have hMkk : M - k + k = M := by omega
    rw [hMkk] at h
    exact h
  have hbit : q.testBit (M - k) ≠ (q + 1).testBit (M - k) := by
    have hne := bits_ne_of_msb hM
    intro h
    apply hne
    rw [hbitdiv m, hbitdiv n]
    change q.testBit (M - k) = q'.testBit (M - k)
    rw [hqq]
    exact h
  have hbits := add_one_bits hd hbit
  have hbit0m : m.testBit k = q.testBit 0 := by
    have h := Nat.testBit_add m 0 k
    simpa using h
  have hbit1m : m.testBit (k + 1) = q.testBit 1 := by
    have h := Nat.testBit_add m 1 k
    simpa [Nat.add_comm] using h
  have hbit0n : n.testBit k = q'.testBit 0 := by
    have h := Nat.testBit_add n 0 k
    simpa using h
  have hbit1n : n.testBit (k + 1) = q'.testBit 1 := by
    have h := Nat.testBit_add n 1 k
    simpa [Nat.add_comm] using h
  rw [hbit0m, hbit1m, hbit0n, hbit1n, hqq]
  exact hbits

lemma lower_transition {m n k M : ℕ} (hmn : m < n) (hM : (m ^^^ n).testBit M = true)
    (hk : k + 1 < M) (hmem : k ∈ R m ∨ k ∈ R n) : 2 ^ k ≤ n - m := by
  by_contra hL
  have hL' : n - m < 2 ^ k := Nat.lt_of_not_ge hL
  have hbits := lower_bits hmn hM hk hL'
  rcases hmem with hm | hn
  · have := R_mem.mp hm
    rw [hbits.1, hbits.2.1] at this
    exact this rfl
  · have := R_mem.mp hn
    rw [hbits.2.2.1, hbits.2.2.2] at this
    exact this rfl

lemma log_gap_bound {L k : ℕ} (hL : 0 < L) (h : 2 ^ k ≤ L) :
    (k : ℝ) + 1 ≤ 2 * (1 + Real.log (1 + L)) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hle : (2 : ℝ) ^ k ≤ (L : ℝ) := by exact_mod_cast h
  have hlog : Real.log ((2 : ℝ) ^ k) ≤ Real.log (L : ℝ) := Real.log_le_log hpow hle
  rw [Real.log_pow] at hlog
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlogL : Real.log (L : ℝ) ≤ Real.log (1 + (L : ℝ)) := by
    apply Real.log_le_log hLpos
    linarith
  have hlog1 : 0 ≤ Real.log (1 + (L : ℝ)) := Real.log_nonneg (by linarith)
  have hln2 := Real.log_two_gt_d9
  have hk : (k : ℝ) * (1 / 2) ≤ Real.log (1 + (L : ℝ)) := by nlinarith
  linarith

lemma bits_chain {m h M j : ℕ} (hh : h < j) (hj : j ≤ M + 1)
    (hno : ∀ k, h < k → k ≤ M → m.testBit k = m.testBit (k + 1)) :
    m.testBit j = m.testBit (h + 1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hh)
  have hjd : j = h + 1 + d := by omega
  clear hh
  induction d generalizing j with
  | zero =>
      have : j = h + 1 := by omega
      rw [this]
  | succ d ih =>
      have hprev : h + 1 + d ≤ M := by omega
      have hstep := hno (h + 1 + d) (by omega) hprev
      have hih := ih (j := h + 1 + d) (by omega) (by omega) (by omega)
      have : j = (h + 1 + d) + 1 := by omega
      rw [this, ← hstep]
      exact hih

lemma bits_at_msb {m n M : ℕ} (hmn : m < n) (hM : (m ^^^ n).testBit M = true)
    (hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j) :
    m.testBit M = false ∧ n.testBit M = true := by
  have hne := bits_ne_of_msb hM
  cases hm : m.testBit M <;> cases hn : n.testBit M
  · exact False.elim (hne (hm.trans hn.symm))
  · exact ⟨rfl, rfl⟩
  · have hlt : n < m := Nat.lt_of_testBit M hn hm (fun j hj =>
      (bits_eq_of_lt_size_xor (hhigh j hj)).symm)
    omega
  · exact False.elim (hne (hm.trans hn.symm))

lemma div_eq_of_msb {m n M : ℕ} (hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j) :
    m / 2 ^ (M + 1) = n / 2 ^ (M + 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hbit := bits_eq_of_lt_size_xor (hhigh (M + 1 + j) (by omega))
  have h := Nat.testBit_add m j (M + 1)
  have h' := Nat.testBit_add n j (M + 1)
  have hadd : j + (M + 1) = M + 1 + j := by omega
  rw [hadd] at h h'
  rw [← h, ← h']
  exact hbit

lemma testBit_mod_two_pow_of_lt (x j i : ℕ) (h : i < j) :
    (x % 2 ^ j).testBit i = x.testBit i := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]

lemma max_difference {m n M h : ℕ} (hmn : m < n)
    (hmM : m.testBit M = false) (hnM : n.testBit M = true)
    (hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j)
    (hhM : h < M)
    (hno : ∀ k, h < k → k ≤ M → m.testBit k = m.testBit (k + 1)) :
    2 ^ M - 2 ^ (h + 1) + 1 ≤ n - m := by
  have hchain : ∀ j, h < j → j ≤ M + 1 → m.testBit j = m.testBit (h + 1) := by
    intro j hj hjle
    exact bits_chain hj hjle hno
  have hh1M : m.testBit (h + 1) = false := by
    have := hchain M hhM (by omega)
    exact this.symm.trans hmM
  have hrlt : m % 2 ^ (M + 1) < 2 ^ (h + 1) := by
    apply Nat.lt_of_testBit (h + 1)
    · have hmod := testBit_mod_two_pow_of_lt m (M + 1) (h + 1) (by omega)
      rw [hmod]
      exact hh1M
    · exact Nat.testBit_two_pow_self
    · intro j hj
      by_cases hjM : j < M + 1
      · have hmod := testBit_mod_two_pow_of_lt m (M + 1) j hjM
        rw [hmod, hchain j (lt_trans (Nat.lt_succ_self h) hj) (le_of_lt hjM), hh1M, Nat.testBit_two_pow]
        simp [ne_of_lt hj]
      · have hrlt' : m % 2 ^ (M + 1) < 2 ^ j := by
          apply Nat.lt_of_lt_of_le (Nat.mod_lt m (Nat.pow_pos (by norm_num : 0 < 2) (n := M + 1)))
          exact Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hjM)
        rw [Nat.testBit_eq_false_of_lt hrlt', Nat.testBit_two_pow]
        simp [ne_of_lt hj]
  let H := m / 2 ^ (M + 1)
  let r := m % 2 ^ (M + 1)
  let s := n % 2 ^ (M + 1)
  have hdiv := div_eq_of_msb hhigh
  have hmdecomp : m = 2 ^ (M + 1) * H + r := by
    have := Nat.div_add_mod m (2 ^ (M + 1))
    -- div_add_mod: m / d * d + m % d = m? check orientation
    dsimp [H, r]
    omega
  have hndecomp : n = 2 ^ (M + 1) * H + s := by
    have := Nat.div_add_mod n (2 ^ (M + 1))
    have hdiv' : n / 2 ^ (M + 1) = H := by dsimp [H]; exact hdiv.symm
    rw [hdiv'] at this
    dsimp [s]
    omega
  have hsm : n.testBit M = s.testBit M := by
    have hmod := testBit_mod_two_pow_of_lt n (M + 1) M (by omega)
    exact hmod.symm
  have hsle : 2 ^ M ≤ s := Nat.ge_two_pow_of_testBit (by rwa [← hsm])
  have hpowle : 2 ^ (h + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hhM
  have hrle : r ≤ 2 ^ (h + 1) - 1 := by omega
  -- m<n gives r<s perhaps; use decomps and omega
  omega

lemma max_difference_log {L M h : ℕ} (hL : 0 < L) (hhM : h < M)
    (hineq : 2 ^ M - 2 ^ (h + 1) + 1 ≤ L) :
    ((M - h : ℕ) : ℝ) ≤ 2 * (1 + Real.log (1 + L)) := by
  have hlog1 : 0 ≤ Real.log (1 + (L : ℝ)) := Real.log_nonneg (by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    linarith)
  by_cases hd : h + 1 = M
  · have hd' : M - h = 1 := by omega
    rw [hd']
    norm_num
    linarith
  · have hdlt : h + 1 < M := by omega
    have hpowle : 2 ^ (h + 1) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpowpos : 0 < 2 ^ (M - 1) := Nat.pow_pos (by norm_num : 0 < 2) (n := M - 1)
    have hM : 2 ^ M = 2 ^ (M - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ M)]
      rw [pow_succ]
    have hineq' : 2 ^ (M - 1) < L := by omega
    have hbound := log_gap_bound hL (le_of_lt hineq')
    have hMsub : M - 1 + 1 = M := by omega
    -- log_gap_bound gives ((M-1:ℕ):ℝ)+1 ≤ ...
    have hMle : (M : ℝ) ≤ 2 * (1 + Real.log (1 + (L : ℝ))) := by
      have := hbound
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hMsub
      rwa [hcast] at this
    have hdsub : M - h ≤ M := Nat.sub_le M h
    have : ((M - h : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdsub
    linarith

lemma bits_eq_msb_of_no_low {m M j : ℕ}
    (hno : ∀ k, k ≤ M → m.testBit k = m.testBit (k + 1)) (hj : j ≤ M) :
    m.testBit j = m.testBit M := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  have hjd : M = j + d := by omega
  clear hj
  induction d generalizing j with
  | zero =>
      have : j = M := by omega
      rw [this]
  | succ d ih =>
      have hjM : j ≤ M := by omega
      have hstep := hno j hjM
      have hih := ih (j := j + 1) (by omega) (by omega)
      rw [hstep]
      exact hih

lemma r_zero_of_no_low {m M : ℕ}
    (hno : ∀ k, k ≤ M → m.testBit k = m.testBit (k + 1))
    (hmM : m.testBit M = false) : m % 2 ^ (M + 1) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < M + 1
  · rw [testBit_mod_two_pow_of_lt m (M + 1) j hj]
    rw [bits_eq_msb_of_no_low hno (by omega), hmM]
    simp
  · have hrlt : m % 2 ^ (M + 1) < 2 ^ j := by
      apply Nat.lt_of_lt_of_le (Nat.mod_lt m (Nat.pow_pos (by norm_num : 0 < 2) (n := M + 1)))
      exact Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hj)
    rw [Nat.testBit_eq_false_of_lt hrlt, Nat.zero_testBit]

lemma max_difference' {m n M h : ℕ} (hmn : m < n)
    (hmM : m.testBit M = false) (hnM : n.testBit M = true)
    (hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j)
    (hhM : h < M)
    (hno : ∀ k, h < k → k ≤ M → n.testBit k = n.testBit (k + 1)) :
    2 ^ M - 2 ^ (h + 1) + 1 ≤ n - m := by
  have hchain : ∀ j, h < j → j ≤ M + 1 → n.testBit j = n.testBit (h + 1) := by
    intro j hj hjle
    exact bits_chain hj hjle hno
  have hh1M : n.testBit (h + 1) = true := by
    have := hchain M hhM (by omega)
    exact this.symm.trans hnM
  let H := m / 2 ^ (M + 1)
  let r := m % 2 ^ (M + 1)
  let s := n % 2 ^ (M + 1)
  have hdiv := div_eq_of_msb hhigh
  have hrlt : r < 2 ^ M := by
    apply Nat.lt_of_testBit M
    · have hmod := testBit_mod_two_pow_of_lt m (M + 1) M (by omega)
      change (m % 2 ^ (M + 1)).testBit M = false
      rw [hmod]
      exact hmM
    · exact Nat.testBit_two_pow_self
    · intro j hj
      have hrlt' : r < 2 ^ j := by
        apply Nat.lt_of_lt_of_le (Nat.mod_lt m (Nat.pow_pos (by norm_num : 0 < 2) (n := M + 1)))
        exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hj)
      rw [Nat.testBit_eq_false_of_lt hrlt', Nat.testBit_two_pow]
      simp [ne_of_lt hj]
  have hsbound : 2 ^ (M + 1) - 2 ^ (h + 1) ≤ s := by
    let q := s / 2 ^ (h + 1)
    have hqbits : ∀ i, q.testBit i = decide (i < M - h) := by
      intro i
      have hbit := Nat.testBit_add s i (h + 1)
      by_cases hi : i < M - h
      · have hjle : i + (h + 1) ≤ M := by omega
        have hjgt : h < i + (h + 1) := by omega
        have hmod := testBit_mod_two_pow_of_lt n (M + 1) (i + (h + 1)) (by omega)
        change (n % 2 ^ (M + 1)).testBit (i + (h + 1)) = n.testBit (i + (h + 1)) at hmod
        have hchain' := hchain (i + (h + 1)) hjgt (by omega)
        have hsbit : s.testBit (i + (h + 1)) = n.testBit (i + (h + 1)) := hmod
        rw [hsbit, hchain', hh1M] at hbit
        rw [← hbit]
        simp [hi]
      · have hjgt : M + 1 ≤ i + (h + 1) := by omega
        have hslt : s < 2 ^ (i + (h + 1)) := by
          apply Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.pow_pos (by norm_num : 0 < 2) (n := M + 1)))
          exact Nat.pow_le_pow_right (by norm_num) hjgt
        rw [Nat.testBit_eq_false_of_lt hslt] at hbit
        rw [← hbit]
        simp [hi]
    have hq : q = 2 ^ (M - h) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [hqbits i, Nat.testBit_two_pow_sub_one]
    have hdecomp : s = 2 ^ (h + 1) * q + s % 2 ^ (h + 1) := by
      have := Nat.div_add_mod s (2 ^ (h + 1))
      exact this.symm
    have hqmul : 2 ^ (h + 1) * q = 2 ^ (M + 1) - 2 ^ (h + 1) := by
      rw [hq]
      have hMsub : h + 1 + (M - h) = M + 1 := by omega
      have hpow : 2 ^ (h + 1) * 2 ^ (M - h) = 2 ^ (M + 1) := by rw [← pow_add, hMsub]
      rw [Nat.mul_sub_one, hpow]
    rw [hdecomp, hqmul]
    exact Nat.le_add_right _ _
  have hmdecomp : m = 2 ^ (M + 1) * H + r := by
    have := Nat.div_add_mod m (2 ^ (M + 1))
    have hH : m / 2 ^ (M + 1) = H := rfl
    rw [hH] at this
    -- this : 2^{M+1} * (m/...) + m%... = m ; mul comm maybe
    have : 2 ^ (M + 1) * H + r = m := this
    exact this.symm
  have hndecomp : n = 2 ^ (M + 1) * H + s := by
    have := Nat.div_add_mod n (2 ^ (M + 1))
    have hH : n / 2 ^ (M + 1) = H := hdiv.symm
    rw [hH] at this
    have : 2 ^ (M + 1) * H + s = n := this
    exact this.symm
  have hpowle : 2 ^ (h + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hhM
  have hpowpos : 0 < 2 ^ (M + 1) := Nat.pow_pos (by norm_num : 0 < 2) (n := M + 1)
  have hM : 2 ^ (M + 1) = 2 ^ M * 2 := by rw [pow_succ]
  have hrle : r ≤ 2 ^ M - 1 := by omega
  omega

lemma gap_of_no_low' {m n M : ℕ} (hmn : m < n)
    (hmM : m.testBit M = false) (hnM : n.testBit M = true)
    (hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j)
    (hno : ∀ k, k ≤ M → n.testBit k = n.testBit (k + 1)) :
    2 ^ M ≤ n - m := by
  let H := m / 2 ^ (M + 1)
  let r := m % 2 ^ (M + 1)
  let s := n % 2 ^ (M + 1)
  have hdiv := div_eq_of_msb hhigh
  have hrlt : r < 2 ^ M := by
    apply Nat.lt_of_testBit M
    · have hmod := testBit_mod_two_pow_of_lt m (M + 1) M (by omega)
      change (m % 2 ^ (M + 1)).testBit M = false
      rw [hmod]
      exact hmM
    · exact Nat.testBit_two_pow_self
    · intro j hj
      have hrlt' : r < 2 ^ j := by
        apply Nat.lt_of_lt_of_le (Nat.mod_lt m (Nat.pow_pos (by norm_num : 0 < 2) (n := M + 1)))
        exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hj)
      rw [Nat.testBit_eq_false_of_lt hrlt', Nat.testBit_two_pow]
      simp [ne_of_lt hj]
  have hs : s = 2 ^ (M + 1) - 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < M + 1
    · have hmod := testBit_mod_two_pow_of_lt n (M + 1) j hj
      change (n % 2 ^ (M + 1)).testBit j = n.testBit j at hmod
      rw [hmod, bits_eq_msb_of_no_low hno (by omega), hnM, Nat.testBit_two_pow_sub_one]
      simp [hj]
    · have hslt : s < 2 ^ j := by
        apply Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.pow_pos (by norm_num : 0 < 2) (n := M + 1)))
        exact Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hj)
      rw [Nat.testBit_eq_false_of_lt hslt, Nat.testBit_two_pow_sub_one]
      simp [hj]
  have hmdecomp : m = 2 ^ (M + 1) * H + r := by
    have := Nat.div_add_mod m (2 ^ (M + 1))
    have hH : m / 2 ^ (M + 1) = H := rfl
    rw [hH] at this
    exact this.symm
  have hndecomp : n = 2 ^ (M + 1) * H + s := by
    have := Nat.div_add_mod n (2 ^ (M + 1))
    have hH : n / 2 ^ (M + 1) = H := hdiv.symm
    rw [hH] at this
    exact this.symm
  have hM : 2 ^ (M + 1) = 2 ^ M * 2 := by rw [pow_succ]
  have hpowpos : 0 < 2 ^ M := Nat.pow_pos (by norm_num : 0 < 2) (n := M)
  omega

lemma gap_of_no_low {m n M : ℕ} (hmn : m < n)
    (hmM : m.testBit M = false) (hnM : n.testBit M = true)
    (hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j)
    (hno : ∀ k, k ≤ M → m.testBit k = m.testBit (k + 1)) :
    2 ^ M ≤ n - m := by
  let H := m / 2 ^ (M + 1)
  let r := m % 2 ^ (M + 1)
  let s := n % 2 ^ (M + 1)
  have hdiv := div_eq_of_msb hhigh
  have hr : r = 0 := r_zero_of_no_low hno hmM
  have hmdecomp : m = 2 ^ (M + 1) * H + r := by
    have := Nat.div_add_mod m (2 ^ (M + 1))
    dsimp [H, r]
    omega
  have hndecomp : n = 2 ^ (M + 1) * H + s := by
    have := Nat.div_add_mod n (2 ^ (M + 1))
    have hdiv' : n / 2 ^ (M + 1) = H := by dsimp [H]; exact hdiv.symm
    rw [hdiv'] at this
    dsimp [s]
    omega
  have hsm : n.testBit M = s.testBit M := by
    have hmod := testBit_mod_two_pow_of_lt n (M + 1) M (by omega)
    exact hmod.symm
  have hsle : 2 ^ M ≤ s := Nat.ge_two_pow_of_testBit (by rwa [← hsm])
  omega

lemma port_distance (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (A : Finset ℕ) {h M : ℕ} (hhM : h < M) (hAhi : ∀ a ∈ A, M < a) :
    T.dist (EmbedAux.F hT hdeg v0 (C (insert h A))) (EmbedAux.F hT hdeg v0 (C (insert M A))) ≤
      2 * (M - h) := by
  classical
  by_cases hAempty : A = ∅
  · subst hAempty
    have hiter := parent_iterate_singleton (le_of_lt hhM)
    have hdist := dist_parent_iterate hT hdeg v0 ({M} : Finset ℕ) ({h} : Finset ℕ) (M - h) hiter
    rw [SimpleGraph.dist_comm]
    have : M - h ≤ 2 * (M - h) := by omega
    exact le_trans hdist this
  · have hAne := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hminA := A.min'_mem hAne
    have hMminA : M < A.min' hAne := hAhi _ hminA
    have hhA : h < A.min' hAne := lt_trans hhM hMminA
    have hlip := pos_lipschitz hhM hMminA
    by_cases hpos : pos (A.min' hAne) h ≤ pos (A.min' hAne) M
    · have hiter := parent_iterate_child_le A hAempty hhA hMminA hpos
      have hdist := dist_parent_iterate hT hdeg v0 (insert M A) (insert h A)
        (pos (A.min' hAne) M - pos (A.min' hAne) h) hiter
      rw [SimpleGraph.dist_comm]
      exact le_trans hdist (by omega)
    · have hpos' : pos (A.min' hAne) M ≤ pos (A.min' hAne) h := le_of_not_ge hpos
      have hiter := parent_iterate_child_le A hAempty hMminA hhA hpos'
      have hdist := dist_parent_iterate hT hdeg v0 (insert h A) (insert M A)
        (pos (A.min' hAne) h - pos (A.min' hAne) M) hiter
      exact le_trans hdist (by omega)

lemma segment_Cn (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    {n M : ℕ} {A Y : Finset ℕ} {G : ℝ} (hG : 1 ≤ G)
    (hAeq : A = (R n).filter (fun k => M < k))
    (hY : Y = R n \ A)
    (hMmemY : M ∈ Y)
    (hsmall : ∀ k, k + 1 < M → k ∈ R n → ((k : ℝ) + 1) ≤ 2 * G) :
    (T.dist (EmbedAux.F hT hdeg v0 (C (insert M A))) (EmbedAux.F hT hdeg v0 (C (R n))) : ℝ) ≤ 2 + 8 * G := by
  classical
  have hAsub : A ⊆ R n := by rw [hAeq]; exact Finset.filter_subset _ _
  have hAY : A ∪ Y = R n := by rw [hY]; exact Finset.union_sdiff_of_subset hAsub
  have hAhi : ∀ a ∈ A, M < a := by intro a ha; rw [hAeq] at ha; exact Finset.mem_filter.mp ha |>.2
  have hYle : ∀ x ∈ Y, x ≤ M := by
    intro x hx
    by_contra hlt
    have hxR : x ∈ R n := (Finset.mem_sdiff.mp (hY ▸ hx)).1
    have hxA : x ∈ A := by rw [hAeq]; exact Finset.mem_filter.mpr ⟨hxR, Nat.lt_of_not_ge hlt⟩
    exact (Finset.mem_sdiff.mp (hY ▸ hx)).2 hxA
  let C0 := insert M A
  let D2 := Y.erase M
  have hD2union : C0 ∪ D2 = R n := by rw [← hAY]; exact union_erase_max A Y hMmemY
  have hC0ne : C0 ≠ ∅ := by simp [C0]
  have hC0min : C0.min' (Finset.nonempty_iff_ne_empty.mpr hC0ne) = M := by
    by_cases hAempty : A = ∅
    · simp [C0, hAempty]
    · have hAne := Finset.nonempty_iff_ne_empty.mpr hAempty
      have hminA := A.min'_mem hAne
      have hMminA : M < A.min' hAne := hAhi _ hminA
      rw [Finset.min'_insert M A hAne]
      exact min_eq_left (le_of_lt hMminA)
  have hD2 : ∀ x ∈ D2, x < C0.min' (Finset.nonempty_iff_ne_empty.mpr hC0ne) := by
    intro x hx
    rw [hC0min]
    have hxY : x ∈ Y := Finset.mem_of_mem_erase hx
    have hxne : x ≠ M := (Finset.mem_erase.mp hx).1
    have hxle : x ≤ M := hYle x hxY
    exact lt_of_le_of_ne hxle hxne
  obtain ⟨k2, hk2, hfirst, hsecond⟩ := vertical_iterate C0 hC0ne D2 hD2
  rw [hD2union] at hk2
  have hdist := dist_parent_iterate hT hdeg v0 (R n) C0 k2 hk2
  rw [SimpleGraph.dist_comm] at hdist
  have hdistcast : (T.dist (EmbedAux.F hT hdeg v0 (C C0)) (EmbedAux.F hT hdeg v0 (C (R n))) : ℝ) ≤ k2 := by
    exact_mod_cast hdist
  by_cases hD2empty : D2 = ∅
  · have hset : insert M A = R n := by simpa [C0, hD2empty] using hD2union
    rw [← hset]
    simp
    nlinarith [hG]
  · have hD2ne := Finset.nonempty_iff_ne_empty.mpr hD2empty
    let k' := D2.max' hD2ne
    have hk'mem : k' ∈ D2 := D2.max'_mem hD2ne
    have hk'Y : k' ∈ Y := Finset.mem_of_mem_erase hk'mem
    have hk'ne : k' ≠ M := (Finset.mem_erase.mp hk'mem).1
    have hk'le : k' ≤ M := hYle k' hk'Y
    have hk'lt : k' < M := lt_of_le_of_ne hk'le hk'ne
    have hk'R : k' ∈ R n := (Finset.mem_sdiff.mp (hY ▸ hk'Y)).1
    by_cases hlt : k' + 1 < M
    · have hminlt : D2.max' hD2ne + 1 < C0.min' (Finset.nonempty_iff_ne_empty.mpr hC0ne) := by rw [hC0min]; exact hlt
      have hnat := hfirst hD2ne hminlt
      have hlog := hsmall k' hlt hk'R
      have hk2cast : (k2 : ℝ) ≤ 4 * ((k' : ℝ) + 1) := by exact_mod_cast hnat
      nlinarith
    · have heq : k' + 1 = M := by omega
      have hminEq : D2.max' hD2ne + 1 = C0.min' (Finset.nonempty_iff_ne_empty.mpr hC0ne) := by rw [hC0min]; exact heq
      obtain ⟨hbound, hrem⟩ := hsecond hD2ne hminEq
      by_cases hreme : D2.erase (D2.max' hD2ne) = ∅
      · have hnat := hrem hreme
        have hk2cast : (k2 : ℝ) ≤ 2 := by exact_mod_cast hnat
        nlinarith
      · have hremne := Finset.nonempty_iff_ne_empty.mpr hreme
        have hnat := hbound hremne
        let k'' := (D2.erase (D2.max' hD2ne)).max' hremne
        have hk''mem : k'' ∈ D2.erase (D2.max' hD2ne) := (D2.erase (D2.max' hD2ne)).max'_mem hremne
        have hk''D2 : k'' ∈ D2 := Finset.mem_of_mem_erase hk''mem
        have hk''le : k'' ≤ k' := D2.le_max' k'' hk''D2
        have hk''ne : k'' ≠ k' := (Finset.mem_erase.mp hk''mem).1
        have hk''lt : k'' < k' := lt_of_le_of_ne hk''le hk''ne
        have hk''M : k'' + 1 < M := by omega
        have hk''Y : k'' ∈ Y := Finset.mem_of_mem_erase hk''D2
        have hk''R : k'' ∈ R n := (Finset.mem_sdiff.mp (hY ▸ hk''Y)).1
        have hlog := hsmall k'' hk''M hk''R
        have hk2cast : (k2 : ℝ) ≤ 2 + 4 * ((k'' : ℝ) + 1) := by exact_mod_cast hnat
        nlinarith

lemma layout_bound_core (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    {M L : ℕ} {A : Finset ℕ} {G : ℝ} {p q : ℕ}
    (hL : 0 < L) (hG : 1 ≤ G) (hGdef : G = 1 + Real.log (1 + (L : ℝ)))
    (hAeqP : A = (R p).filter (fun k => M < k))
    (hAeqQ : A = (R q).filter (fun k => M < k))
    (hMnot : M ∉ R p) (hMmem : M ∈ R q)
    (hgap : (∀ k, k ≤ M → p.testBit k = p.testBit (k + 1)) → 2 ^ M ≤ L)
    (hmaxdiff : ∀ {h : ℕ}, h < M →
      (∀ k, h < k → k ≤ M → p.testBit k = p.testBit (k + 1)) → 2 ^ M - 2 ^ (h + 1) + 1 ≤ L)
    (hsmallP : ∀ k, k + 1 < M → k ∈ R p → ((k : ℝ) + 1) ≤ 2 * G)
    (hsmallQ : ∀ k, k + 1 < M → k ∈ R q → ((k : ℝ) + 1) ≤ 2 * G) :
    (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) ≤ 22 * G := by
  classical
  let X := R p \ A
  let Y := R q \ A
  -- all low elements ≤ M
  have hXle : ∀ x ∈ X, x ≤ M := by
    intro x hx
    by_contra h
    have hxR : x ∈ R p := Finset.mem_sdiff.mp hx |>.1
    have : x ∈ A := by
      rw [hAeqP]
      exact Finset.mem_filter.mpr ⟨hxR, Nat.lt_of_not_ge h⟩
    exact (Finset.mem_sdiff.mp hx).2 this
  have hYle : ∀ x ∈ Y, x ≤ M := by
    intro x hx
    by_contra h
    have hxR : x ∈ R q := Finset.mem_sdiff.mp hx |>.1
    have : x ∈ A := by
      rw [hAeqQ]
      exact Finset.mem_filter.mpr ⟨hxR, Nat.lt_of_not_ge h⟩
    exact (Finset.mem_sdiff.mp hx).2 this
  -- distance split via cases on X empty or not
  by_cases hXempty : X = ∅
  · have hAsub : A ⊆ R p := by
      rw [hAeqP]
      exact Finset.filter_subset _ _
    have hAX : A ∪ X = R p := Finset.union_sdiff_of_subset hAsub
    have hAeqQRm : A = R p := by rw [← hAX, hXempty]; simp
    have hAhi : ∀ a ∈ A, M < a := by
      intro a ha
      rw [hAeqP] at ha
      exact Finset.mem_filter.mp ha |>.2
    have hno : ∀ k, k ≤ M → p.testBit k = p.testBit (k + 1) := by
      intro k hk
      by_contra hne
      have hkR : k ∈ R p := R_mem.mpr hne
      have hkA : k ∈ A := hAeqQRm.symm ▸ hkR
      have := hAhi k hkA
      omega
    have hgap := hgap hno
    have hMlog : (M : ℝ) + 1 ≤ 2 * G := by
      rw [hGdef]
      exact log_gap_bound hL hgap
    let C0 := insert M A
    have hseg1 : (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C C0)) : ℝ) ≤ 8 * G := by
      rw [← hAeqQRm]
      by_cases hAempty : A = ∅
      · rw [hAempty]
        have hiter := parent_iterate_singleton_zero M
        have hdist := dist_parent_iterate hT hdeg v0 ({M} : Finset ℕ) (∅ : Finset ℕ) (M + 1) hiter
        rw [SimpleGraph.dist_comm] at hdist
        have hdistcast : (T.dist (EmbedAux.F hT hdeg v0 (C (∅ : Finset ℕ))) (EmbedAux.F hT hdeg v0 (C ({M} : Finset ℕ))) : ℝ) ≤ M + 1 := by exact_mod_cast hdist
        have hM1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
        rw [show C0 = insert M A from rfl, hAempty, insert_empty_eq]
        nlinarith
      · have hAne := Finset.nonempty_iff_ne_empty.mpr hAempty
        have hminA := A.min'_mem hAne
        have hMminA : M < A.min' hAne := hAhi _ hminA
        have hD : ∀ x ∈ ({M} : Finset ℕ), x < A.min' hAne := by
          intro x hx
          have : x = M := by simpa using hx
          rw [this]
          exact hMminA
        obtain ⟨k1, hk1, _, hsecond⟩ := ruler_ancestor_iterate A hAempty ({M} : Finset ℕ) hD
        have hunion : A ∪ ({M} : Finset ℕ) = insert M A := by simp
        rw [hunion] at hk1
        have hdist := dist_parent_iterate hT hdeg v0 C0 A k1 hk1
        rw [SimpleGraph.dist_comm] at hdist
        have hmax : ({M} : Finset ℕ).max' (Finset.singleton_nonempty M) = M := by simp
        have hnat := hsecond (Finset.singleton_nonempty M)
        rw [hmax] at hnat
        have hdistcast : (T.dist (EmbedAux.F hT hdeg v0 (C A)) (EmbedAux.F hT hdeg v0 (C C0)) : ℝ) ≤ k1 := by exact_mod_cast hdist
        have hk1cast : (k1 : ℝ) ≤ 4 * ((M : ℝ) + 1) := by exact_mod_cast hnat
        nlinarith
    have hMnotA : M ∉ A := by intro ha; have := hAhi M ha; exact lt_irrefl M this
    have hMmemY : M ∈ Y := Finset.mem_sdiff.mpr ⟨hMmem, hMnotA⟩
    have hseg3 : (T.dist (EmbedAux.F hT hdeg v0 (C C0)) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) ≤ 2 + 8 * G :=
      segment_Cn hT hdeg v0 hG hAeqQ rfl hMmemY hsmallQ
    have htri := hT.connected.dist_triangle (u := EmbedAux.F hT hdeg v0 (C (R p)))
      (v := EmbedAux.F hT hdeg v0 (C C0)) (w := EmbedAux.F hT hdeg v0 (C (R q)))
    have hcast : (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) ≤
        (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C C0)) : ℝ) +
        (T.dist (EmbedAux.F hT hdeg v0 (C C0)) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) := by exact_mod_cast htri
    change (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) ≤ 22 * G
    nlinarith
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    let h := X.max' hXne
    have hhmemX : h ∈ X := X.max'_mem hXne
    have hhR : h ∈ R p := (Finset.mem_sdiff.mp hhmemX).1
    have hhle : h ≤ M := hXle h hhmemX
    have hhM : h < M := by
      apply lt_of_le_of_ne hhle
      intro heq
      rw [heq] at hhR
      exact hMnot hhR
    -- no transitions above h up to M in R p
    have hno : ∀ k, h < k → k ≤ M → p.testBit k = p.testBit (k + 1) := by
      intro k hk hkM
      by_contra hne
      have hkR : k ∈ R p := R_mem.mpr hne
      have hkX : k ∈ X := by
        dsimp [X]
        apply Finset.mem_sdiff.mpr
        refine ⟨hkR, ?_⟩
        intro hkA
        rw [hAeqP] at hkA
        have : M < k := Finset.mem_filter.mp hkA |>.2
        omega
      have := X.le_max' k hkX
      exact not_lt_of_ge this hk
    -- max-difference bound
    have hmaxdiff := hmaxdiff hhM hno
    have hportlog : ((M - h : ℕ) : ℝ) ≤ 2 * G := by
      rw [hGdef]
      exact max_difference_log hL hhM hmaxdiff
    let B_h := insert h A
    let D1 := X.erase h
    have hAsub : A ⊆ R p := by
      rw [hAeqP]
      exact Finset.filter_subset _ _
    have hAX : A ∪ X = R p := Finset.union_sdiff_of_subset hAsub
    have hB_hne : B_h ≠ ∅ := by simp [B_h]
    have hAhi : ∀ a ∈ A, M < a := by
      intro a ha
      rw [hAeqP] at ha
      exact Finset.mem_filter.mp ha |>.2
    have hB_hmin : B_h.min' (Finset.nonempty_iff_ne_empty.mpr hB_hne) = h := by
      by_cases hAempty : A = ∅
      · simp [B_h, hAempty]
      · have hAne := Finset.nonempty_iff_ne_empty.mpr hAempty
        have hminA := A.min'_mem hAne
        have hMminA : M < A.min' hAne := hAhi _ hminA
        rw [Finset.min'_insert h A hAne]
        exact min_eq_left (le_of_lt (lt_trans hhM hMminA))
    have hD1 : ∀ x ∈ D1, x < B_h.min' (Finset.nonempty_iff_ne_empty.mpr hB_hne) := by
      intro x hx
      rw [hB_hmin]
      have hxX : x ∈ X := Finset.mem_of_mem_erase hx
      have hxne : x ≠ h := (Finset.mem_erase.mp hx).1
      have hxle : x ≤ h := X.le_max' x hxX
      exact lt_of_le_of_ne hxle hxne
    have hBD1 : B_h ∪ D1 = R p := by
      rw [← hAX]
      exact union_erase_max A X hhmemX
    have hseg1 : (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C B_h)) : ℝ) ≤ 8 * G := by
      by_cases hD1empty : D1 = ∅
      · have hset : R p = B_h := by
          rw [← hBD1, hD1empty]
          simp
        rw [hset]
        simp
        linarith [hG]
      · have hD1ne := Finset.nonempty_iff_ne_empty.mpr hD1empty
        obtain ⟨k1, hk1, _, hsecond⟩ := ruler_ancestor_iterate B_h hB_hne D1 hD1
        rw [hBD1] at hk1
        let k := D1.max' hD1ne
        have hkmem : k ∈ D1 := D1.max'_mem hD1ne
        have hkX : k ∈ X := Finset.mem_of_mem_erase hkmem
        have hkR : k ∈ R p := (Finset.mem_sdiff.mp hkX).1
        have hklt : k < h := by
          have hle : k ≤ h := X.le_max' k hkX
          have hne : k ≠ h := (Finset.mem_erase.mp hkmem).1
          exact lt_of_le_of_ne hle hne
        have hkM : k + 1 < M := by omega
        have hlog := hsmallP k hkM hkR
        have hnat := hsecond hD1ne
        have hdist := dist_parent_iterate hT hdeg v0 (R p) B_h k1 hk1
        have hk1cast : (k1 : ℝ) ≤ 4 * ((k : ℝ) + 1) := by exact_mod_cast hnat
        have hdistcast : (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C B_h)) : ℝ) ≤ k1 := by
          exact_mod_cast hdist
        nlinarith
    let C0 := insert M A
    have hport := port_distance hT hdeg v0 A hhM hAhi
    have hportG : (T.dist (EmbedAux.F hT hdeg v0 (C B_h)) (EmbedAux.F hT hdeg v0 (C C0)) : ℝ) ≤ 4 * G := by
      have hcast : (T.dist (EmbedAux.F hT hdeg v0 (C B_h)) (EmbedAux.F hT hdeg v0 (C C0)) : ℝ) ≤
          2 * ((M - h : ℕ) : ℝ) := by exact_mod_cast hport
      nlinarith [hportlog]
    have hMnotA : M ∉ A := by
      intro ha
      have := hAhi M ha
      exact lt_irrefl M this
    have hMmemY : M ∈ Y := Finset.mem_sdiff.mpr ⟨hMmem, hMnotA⟩
    have hseg3 : (T.dist (EmbedAux.F hT hdeg v0 (C C0)) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) ≤ 2 + 8 * G :=
      segment_Cn hT hdeg v0 hG hAeqQ rfl hMmemY hsmallQ
    have htri1 := hT.connected.dist_triangle (u := EmbedAux.F hT hdeg v0 (C (R p)))
      (v := EmbedAux.F hT hdeg v0 (C B_h)) (w := EmbedAux.F hT hdeg v0 (C C0))
    have htri2 := hT.connected.dist_triangle (u := EmbedAux.F hT hdeg v0 (C (R p)))
      (v := EmbedAux.F hT hdeg v0 (C C0)) (w := EmbedAux.F hT hdeg v0 (C (R q)))
    have hdistnat : T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C (R q))) ≤
        T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C B_h)) +
        T.dist (EmbedAux.F hT hdeg v0 (C B_h)) (EmbedAux.F hT hdeg v0 (C C0)) +
        T.dist (EmbedAux.F hT hdeg v0 (C C0)) (EmbedAux.F hT hdeg v0 (C (R q))) := by omega
    have hcast : (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) ≤
        (T.dist (EmbedAux.F hT hdeg v0 (C (R p))) (EmbedAux.F hT hdeg v0 (C B_h)) : ℝ) +
        (T.dist (EmbedAux.F hT hdeg v0 (C B_h)) (EmbedAux.F hT hdeg v0 (C C0)) : ℝ) +
        (T.dist (EmbedAux.F hT hdeg v0 (C C0)) (EmbedAux.F hT hdeg v0 (C (R q))) : ℝ) := by exact_mod_cast hdistnat
    nlinarith


lemma layout_bound_ordered (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    {m n : ℕ} (hmn : m < n)
    (hMmem : ((m ^^^ n).size - 1) ∈ R n) (hMnot : ((m ^^^ n).size - 1) ∉ R m) :
    (T.dist (EmbedAux.F hT hdeg v0 (C (R m))) (EmbedAux.F hT hdeg v0 (C (R n))) : ℝ) ≤
      22 * (1 + Real.log (1 + ((n - m : ℕ) : ℝ))) := by
  classical
  let M := (m ^^^ n).size - 1
  let A := (R m).filter (fun k => M < k)
  let L := n - m
  let G := 1 + Real.log (1 + (L : ℝ))
  have hL : 0 < L := Nat.sub_pos_of_lt hmn
  have hG : 1 ≤ G := by
    have : 0 ≤ Real.log (1 + (L : ℝ)) := Real.log_nonneg (by
      have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      linarith)
    dsimp [G]
    linarith
  have hxor : m ^^^ n ≠ 0 := fun h => ne_of_lt hmn (xor_eq_zero_iff.mp h)
  obtain ⟨i, hi, higher⟩ := Nat.exists_most_significant_bit hxor
  have hsize := size_eq_msb hi higher
  have hMi : M = i := by dsimp [M]; omega
  have hMbit : (m ^^^ n).testBit M = true := by rwa [hMi]
  have hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j := by
    intro j hj
    dsimp [M] at hj
    omega
  have hbits := bits_at_msb hmn hMbit hhigh
  have hAeqN : A = (R n).filter (fun k => M < k) := by
    dsimp [A, M]
    exact R_filter_eq
  have hAeqM : A = (R m).filter (fun k => M < k) := rfl
  have hgap : (∀ k, k ≤ M → m.testBit k = m.testBit (k + 1)) → 2 ^ M ≤ L :=
    fun hno => gap_of_no_low hmn hbits.1 hbits.2 hhigh hno
  have hmaxdiff : ∀ {h : ℕ}, h < M →
      (∀ k, h < k → k ≤ M → m.testBit k = m.testBit (k + 1)) → 2 ^ M - 2 ^ (h + 1) + 1 ≤ L :=
    fun {h} hhM hno => max_difference hmn hbits.1 hbits.2 hhigh hhM hno
  have hsmallP : ∀ k, k + 1 < M → k ∈ R m → ((k : ℝ) + 1) ≤ 2 * G := by
    intro k hk hR
    have := lower_transition hmn hMbit hk (Or.inl hR)
    exact log_gap_bound hL this
  have hsmallQ : ∀ k, k + 1 < M → k ∈ R n → ((k : ℝ) + 1) ≤ 2 * G := by
    intro k hk hR
    have := lower_transition hmn hMbit hk (Or.inr hR)
    exact log_gap_bound hL this
  exact layout_bound_core hT hdeg v0 hL hG rfl hAeqM hAeqN hMnot hMmem hgap hmaxdiff hsmallP hsmallQ

lemma layout_bound_mirror (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    {m n : ℕ} (hmn : m < n)
    (hMmem : ((m ^^^ n).size - 1) ∈ R m) (hMnot : ((m ^^^ n).size - 1) ∉ R n) :
    (T.dist (EmbedAux.F hT hdeg v0 (C (R m))) (EmbedAux.F hT hdeg v0 (C (R n))) : ℝ) ≤
      22 * (1 + Real.log (1 + ((n - m : ℕ) : ℝ))) := by
  classical
  let M := (m ^^^ n).size - 1
  let A := (R m).filter (fun k => M < k)
  let L := n - m
  let G := 1 + Real.log (1 + (L : ℝ))
  have hL : 0 < L := Nat.sub_pos_of_lt hmn
  have hG : 1 ≤ G := by
    have : 0 ≤ Real.log (1 + (L : ℝ)) := Real.log_nonneg (by
      have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      linarith)
    dsimp [G]
    linarith
  have hxor : m ^^^ n ≠ 0 := fun h => ne_of_lt hmn (xor_eq_zero_iff.mp h)
  obtain ⟨i, hi, higher⟩ := Nat.exists_most_significant_bit hxor
  have hsize := size_eq_msb hi higher
  have hMi : M = i := by dsimp [M]; omega
  have hMbit : (m ^^^ n).testBit M = true := by rwa [hMi]
  have hhigh : ∀ j, M < j → (m ^^^ n).size ≤ j := by
    intro j hj
    dsimp [M] at hj
    omega
  have hbits := bits_at_msb hmn hMbit hhigh
  have hAeqN : A = (R n).filter (fun k => M < k) := by
    dsimp [A, M]
    exact R_filter_eq
  have hAeqM : A = (R m).filter (fun k => M < k) := rfl
  have hgap : (∀ k, k ≤ M → n.testBit k = n.testBit (k + 1)) → 2 ^ M ≤ L :=
    fun hno => gap_of_no_low' hmn hbits.1 hbits.2 hhigh hno
  have hmaxdiff : ∀ {h : ℕ}, h < M →
      (∀ k, h < k → k ≤ M → n.testBit k = n.testBit (k + 1)) → 2 ^ M - 2 ^ (h + 1) + 1 ≤ L :=
    fun {h} hhM hno => max_difference' hmn hbits.1 hbits.2 hhigh hhM hno
  have hsmallP : ∀ k, k + 1 < M → k ∈ R n → ((k : ℝ) + 1) ≤ 2 * G := by
    intro k hk hR
    have := lower_transition hmn hMbit hk (Or.inr hR)
    exact log_gap_bound hL this
  have hsmallQ : ∀ k, k + 1 < M → k ∈ R m → ((k : ℝ) + 1) ≤ 2 * G := by
    intro k hk hR
    have := lower_transition hmn hMbit hk (Or.inl hR)
    exact log_gap_bound hL this
  have hcore := layout_bound_core hT hdeg v0 hL hG rfl hAeqN hAeqM hMnot hMmem hgap hmaxdiff hsmallP hsmallQ
  rw [SimpleGraph.dist_comm]
  exact hcore

lemma R_injective : Function.Injective R := by
  intro m n hR
  by_contra hne
  have hsymm : symmDiff (R m) (R n) = ∅ := by
    rw [hR]
    simp
  have hne' := R_symmDiff_nonempty hne
  rw [hsymm] at hne'
  exact Finset.not_nonempty_empty hne'

lemma layout_bound_lt (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    {m n : ℕ} (hmn : m < n) :
    (T.dist (EmbedAux.F hT hdeg v0 (C (R m))) (EmbedAux.F hT hdeg v0 (C (R n))) : ℝ) ≤
      22 * (1 + Real.log (1 + ((n - m : ℕ) : ℝ))) := by
  classical
  let M := (m ^^^ n).size - 1
  have hsymmne := R_symmDiff_nonempty (ne_of_lt hmn)
  have hMmax : (symmDiff (R m) (R n)).max' hsymmne = M := R_symmDiff_max (ne_of_lt hmn)
  have hMmem : M ∈ symmDiff (R m) (R n) := by
    rw [← hMmax]
    exact Finset.max'_mem _ _
  rcases Finset.mem_symmDiff.mp hMmem with h | h
  · exact layout_bound_mirror hT hdeg v0 hmn h.1 h.2
  · exact layout_bound_ordered hT hdeg v0 hmn h.1 h.2

lemma layout_bound (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (m n : ℕ) :
    (T.dist (EmbedAux.F hT hdeg v0 (C (R m))) (EmbedAux.F hT hdeg v0 (C (R n))) : ℝ) ≤
      22 * (1 + Real.log (1 + |(m : ℝ) - (n : ℝ)|)) := by
  classical
  by_cases heq : m = n
  · subst heq
    simp
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hbound := layout_bound_lt hT hdeg v0 hlt
      have habs : |(m : ℝ) - (n : ℝ)| = ((n - m : ℕ) : ℝ) := by
        have hle : (m : ℝ) ≤ n := by exact_mod_cast le_of_lt hlt
        rw [abs_of_nonpos (sub_nonpos.mpr hle), Nat.cast_sub (le_of_lt hlt)]
        ring
      rw [habs]
      exact hbound
    · have hbound := layout_bound_lt hT hdeg v0 hgt
      have habs : |(m : ℝ) - (n : ℝ)| = ((m - n : ℕ) : ℝ) := by
        have hle : (n : ℝ) ≤ m := by exact_mod_cast le_of_lt hgt
        rw [abs_of_nonneg (sub_nonneg.mpr hle), Nat.cast_sub (le_of_lt hgt)]
      rw [SimpleGraph.dist_comm, habs]
      exact hbound

lemma consecutive_distance (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    ∃ D : ℕ, ∀ n : ℕ,
      T.dist (EmbedAux.F hT hdeg v0 (C (R n))) (EmbedAux.F hT hdeg v0 (C (R (n + 1)))) ≤ D := by
  classical
  refine ⟨Nat.ceil (22 * (1 + Real.log 2)), fun n => ?_⟩
  have h := layout_bound hT hdeg v0 n (n + 1)
  have habs : |(n : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by
    have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [this]
    have hneg : (n : ℝ) - ((n : ℝ) + 1) < 0 := by linarith
    rw [abs_of_neg hneg]
    ring
  rw [habs] at h
  have hlog : (1 : ℝ) + 1 = 2 := by norm_num
  rw [hlog] at h
  have hceil := Nat.le_ceil (22 * (1 + Real.log 2))
  have hle : (T.dist (EmbedAux.F hT hdeg v0 (C (R n))) (EmbedAux.F hT hdeg v0 (C (R (n + 1)))) : ℝ) ≤
      (Nat.ceil (22 * (1 + Real.log 2)) : ℝ) := le_trans h hceil
  exact_mod_cast hle

lemma layout_injective (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V) :
    Function.Injective (fun n => EmbedAux.F hT hdeg v0 (C (R n))) := by
  intro m n h
  dsimp at h
  exact R_injective (C_injective (EmbedAux.F_injective hT hdeg v0 h))

noncomputable def nbhdF {V : Type*} {T : SimpleGraph V}
    (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v : V) : Finset V :=
  (Set.finite_of_encard_eq_coe (hdeg v)).toFinset

lemma nbhdF_mem {V : Type*} {T : SimpleGraph V}
    (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v x : V) :
    x ∈ nbhdF hdeg v ↔ T.Adj v x := by
  unfold nbhdF
  rw [Set.Finite.mem_toFinset]
  exact SimpleGraph.mem_neighborSet T v x

lemma nbhdF_card {V : Type*} {T : SimpleGraph V}
    (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v : V) :
    (nbhdF hdeg v).card = 3 := by
  unfold nbhdF
  have hf := Set.finite_of_encard_eq_coe (hdeg v)
  have := hf.encard_eq_coe_toFinset_card
  rw [hdeg v] at this
  exact_mod_cast this.symm

noncomputable def ballF {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v : V) : ℕ → Finset V
  | 0 => {v}
  | d + 1 => insert v ((ballF hdeg v d).biUnion (fun p => nbhdF hdeg p))

lemma ballF_mem {V : Type*} [Infinite V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v x : V) (d : ℕ) :
    x ∈ ballF hdeg v d ↔ T.dist v x ≤ d := by
  classical
  induction d generalizing x with
  | zero =>
    simp only [ballF, Finset.mem_singleton]
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      have hdist : T.dist v x = 0 := Nat.eq_zero_of_le_zero h
      exact ((hT.connected.preconnected v x).dist_eq_zero_iff.mp hdist).symm
  | succ d ih =>
    simp only [ballF, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro h
      rcases h with h | ⟨p, hp, hpx⟩
      · rw [h]
        simp
      · have hpd : T.dist v p ≤ d := ih p |>.mp hp
        have hadj : T.Adj p x := (nbhdF_mem hdeg p x).mp hpx
        have hdist1 : T.dist p x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have htri := hT.connected.dist_triangle (u := v) (v := p) (w := x)
        omega
    · intro h
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        obtain ⟨p, hp, -⟩ := EmbedAux.unique_closer hT v x hxv
        have hpd : T.dist v p ≤ d := by
          have := hp.2
          omega
        refine ⟨p, ih p |>.mpr hpd, ?_⟩
        exact (nbhdF_mem hdeg p x).mpr hp.1.symm

lemma ballF_card {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v : V) (d : ℕ) :
    (ballF hdeg v d).card ≤ Nat.rec 1 (fun _ K => 1 + 3 * K) d := by
  classical
  induction d with
  | zero => simp [ballF]
  | succ d ih =>
    simp only [ballF]
    calc
      (insert v ((ballF hdeg v d).biUnion (fun p => nbhdF hdeg p))).card
          ≤ 1 + ((ballF hdeg v d).biUnion (fun p => nbhdF hdeg p)).card := by
            have := Finset.card_insert_le v ((ballF hdeg v d).biUnion (fun p => nbhdF hdeg p))
            omega
      _ ≤ 1 + ∑ p ∈ ballF hdeg v d, (nbhdF hdeg p).card := by
            exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ = 1 + 3 * (ballF hdeg v d).card := by
            congr 1
            simp [nbhdF_card, mul_comm]
      _ ≤ 1 + 3 * Nat.rec 1 (fun _ K => 1 + 3 * K) d := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 ih) _

lemma dist_getVert_le {V : Type*} [Infinite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v w : V} (p : T.Walk v w) (i : ℕ) :
    T.dist v (p.getVert i) ≤ i := by
  classical
  induction p generalizing i with
  | nil => simp
  | cons h q ih =>
    rename_i u v w
    cases i with
    | zero => simp
    | succ i =>
      have htri := hT.connected.dist_triangle (u := u) (v := v) (w := q.getVert i)
      have hdist1 : T.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
      have := ih i
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      omega

lemma div_abs_sub_le {Q : ℕ} (hQ : 0 < Q) (t u : ℕ) :
    |((t / Q : ℕ) : ℝ) - ((u / Q : ℕ) : ℝ)| ≤ |(t : ℝ) - (u : ℝ)| := by
  classical
  have hquot : ∀ {t u : ℕ}, t ≤ u → u / Q ≤ t / Q + (u - t) := by
    intro t u htu
    have ht := Nat.lt_mul_div_succ t hQ
    have hmul := Nat.le_mul_of_pos_right (u - t) hQ
    have hadd : t + (u - t) = u := Nat.add_sub_of_le htu
    have hexpand : (t / Q + (u - t)) * Q = (t / Q) * Q + (u - t) * Q := Nat.add_mul _ _ _
    rw [Nat.div_le_iff_le_mul hQ]
    rw [hexpand]
    have htmul : Q * (t / Q + 1) = Q * (t / Q) + Q := by rw [Nat.mul_add, Nat.mul_one]
    have hcomm : Q * (t / Q) = (t / Q) * Q := Nat.mul_comm _ _
    omega
  rcases le_total t u with htu | hut
  · have hab : t / Q ≤ u / Q := Nat.div_le_div_right htu
    have hreal : ((t / Q : ℕ) : ℝ) ≤ (u / Q : ℕ) := by exact_mod_cast hab
    have htureal : (t : ℝ) ≤ u := by exact_mod_cast htu
    rw [abs_of_nonpos (sub_nonpos.mpr hreal), abs_of_nonpos (sub_nonpos.mpr htureal)]
    have hq := hquot htu
    have hcast : ((u / Q : ℕ) : ℝ) ≤ (t / Q : ℕ) + ((u : ℝ) - (t : ℝ)) := by
      exact_mod_cast hq
    linarith
  · have hab : u / Q ≤ t / Q := Nat.div_le_div_right hut
    have hreal : ((u / Q : ℕ) : ℝ) ≤ (t / Q : ℕ) := by exact_mod_cast hab
    have htureal : (u : ℝ) ≤ t := by exact_mod_cast hut
    rw [abs_of_nonneg (sub_nonneg.mpr hreal), abs_of_nonneg (sub_nonneg.mpr htureal)]
    have hq := hquot hut
    have hcast : ((t / Q : ℕ) : ℝ) ≤ (u / Q : ℕ) + ((t : ℝ) - (u : ℝ)) := by
      exact_mod_cast hq
    linarith

lemma interpolation (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).encard = 3) (v0 : V)
    (D : ℕ) (hD : ∀ n : ℕ,
      T.dist (EmbedAux.F hT hdeg v0 (C (R n))) (EmbedAux.F hT hdeg v0 (C (R (n + 1)))) ≤ D) :
    ∃ f : ℕ → V,
      (∀ a : ℕ, T.dist (f a) (f (a + 1)) ≤ 1) ∧
      (∃ C : ℝ, ∀ a b : ℕ,
        (T.dist (f a) (f b) : ℝ) ≤
          C * (1 + Real.log (1 + |(a : ℝ) - (b : ℝ)|))) ∧
      (∃ M : ℕ, ∀ (v : V) (R : ℕ), Src.S_mo_432145.prefixVisits f v R ≤ M) := by
  classical
  let g : ℕ → V := fun a => EmbedAux.F hT hdeg v0 (C (R a))
  have hg_inj : Function.Injective g := layout_injective hT hdeg v0
  have hlayout : ∀ a b : ℕ,
      (T.dist (g a) (g b) : ℝ) ≤
        22 * (1 + Real.log (1 + |(a : ℝ) - (b : ℝ)|)) := layout_bound hT hdeg v0
  let Q := D + 1
  have hQeq : Q = D + 1 := rfl
  have hQpos : 0 < Q := by omega
  have hcomm : ∀ a : ℕ, Q * a = a * Q := fun a => Nat.mul_comm _ _
  let P : ∀ a : ℕ, T.Walk (g a) (g (a + 1)) := fun a =>
    Classical.choose (hT.connected.exists_path_of_dist (g a) (g (a + 1)))
  have hP : ∀ a : ℕ, (P a).length = T.dist (g a) (g (a + 1)) := fun a =>
    (Classical.choose_spec (hT.connected.exists_path_of_dist (g a) (g (a + 1)))).2
  let f : ℕ → V := fun t => (P (t / Q)).getVert (t % Q)
  refine ⟨f, ?_, ⟨22 + 2 * (D : ℝ), ?_⟩, ?_⟩
  · -- step property
    intro t
    have hdm := Nat.div_add_mod t Q
    have hrlt := Nat.mod_lt t hQpos
    by_cases hr : t % Q + 1 < Q
    · have ht1 : t + 1 = Q * (t / Q) + (t % Q + 1) := by omega
      have hdiv : (t + 1) / Q = t / Q := by
        apply Nat.div_eq_of_lt_le
        · have := hcomm (t / Q)
          omega
        · have hadd : (t / Q + 1) * Q = Q * (t / Q) + Q := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
      have hmod : (t + 1) % Q = t % Q + 1 := by
        rw [ht1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
      dsimp [f]
      rw [hdiv, hmod]
      by_cases hrlen : t % Q < (P (t / Q)).length
      · have hadj := (P (t / Q)).adj_getVert_succ hrlen
        have hdist : T.dist ((P (t / Q)).getVert (t % Q)) ((P (t / Q)).getVert (t % Q + 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        exact le_of_eq hdist
      · have hlen : (P (t / Q)).length ≤ t % Q := le_of_not_gt hrlen
        have h1 := (P (t / Q)).getVert_of_length_le hlen
        have h2 := (P (t / Q)).getVert_of_length_le (le_trans hlen (Nat.le_succ _))
        rw [h1, h2]
        simp
    · have hrQ : t % Q + 1 = Q := by omega
      have ht1 : t + 1 = Q * (t / Q + 1) := by
        have := hcomm (t / Q)
        rw [Nat.mul_add, Nat.mul_one] at *
        omega
      have hdiv : (t + 1) / Q = t / Q + 1 := by rw [ht1, Nat.mul_div_cancel_left _ hQpos]
      have hmod : (t + 1) % Q = 0 := by rw [ht1, Nat.mul_mod_right]
      dsimp [f]
      rw [hdiv, hmod]
      have hlen : (P (t / Q)).length ≤ t % Q := by
        rw [hP]
        have hDg : T.dist (g (t / Q)) (g (t / Q + 1)) ≤ D := hD (t / Q)
        have hQr : t % Q = D := by omega
        omega
      have hfin := (P (t / Q)).getVert_of_length_le hlen
      have hstart : (P (t / Q + 1)).getVert 0 = g (t / Q + 1) := SimpleGraph.Walk.getVert_zero _
      rw [hfin, hstart]
      simp
  · -- log-speed
    intro t u
    let a := t / Q
    let b := u / Q
    have hfta : T.dist (f t) (g a) ≤ D := by
      dsimp [f, a]
      have hd := dist_getVert_le hT (P (t / Q)) (t % Q)
      rw [SimpleGraph.dist_comm]
      exact le_trans hd (by have hr := Nat.mod_lt t hQpos; omega)
    have hfub : T.dist (f u) (g b) ≤ D := by
      dsimp [f, b]
      have hd := dist_getVert_le hT (P (u / Q)) (u % Q)
      rw [SimpleGraph.dist_comm]
      exact le_trans hd (by have hr := Nat.mod_lt u hQpos; omega)
    have hgb : T.dist (g b) (f u) ≤ D := by
      rw [SimpleGraph.dist_comm]
      exact hfub
    have hlayout' := hlayout a b
    have habs := div_abs_sub_le hQpos t u
    have hlogmono : Real.log (1 + |(a : ℝ) - (b : ℝ)|) ≤ Real.log (1 + |(t : ℝ) - (u : ℝ)|) := by
      apply Real.log_le_log (by have := abs_nonneg ((a : ℝ) - (b : ℝ)); linarith)
      dsimp [a, b]
      linarith
    have hGnonneg : 0 ≤ Real.log (1 + |(t : ℝ) - (u : ℝ)|) :=
      Real.log_nonneg (by have := abs_nonneg ((t : ℝ) - (u : ℝ)); linarith)
    have hGge1 : 1 ≤ 1 + Real.log (1 + |(t : ℝ) - (u : ℝ)|) := by linarith
    have hlayout2 : (T.dist (g a) (g b) : ℝ) ≤
        22 * (1 + Real.log (1 + |(t : ℝ) - (u : ℝ)|)) := by
      have h22 : (0 : ℝ) ≤ 22 := by norm_num
      have hle : 1 + Real.log (1 + |(a : ℝ) - (b : ℝ)|) ≤
          1 + Real.log (1 + |(t : ℝ) - (u : ℝ)|) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle h22
      exact le_trans hlayout' hmul
    have htri1 := hT.connected.dist_triangle (u := f t) (v := g a) (w := g b)
    have htri2 := hT.connected.dist_triangle (u := f t) (v := g b) (w := f u)
    have hdistnat : T.dist (f t) (f u) ≤
        T.dist (f t) (g a) + T.dist (g a) (g b) + T.dist (g b) (f u) := by omega
    have hcast : (T.dist (f t) (f u) : ℝ) ≤
        (T.dist (f t) (g a) : ℝ) + (T.dist (g a) (g b) : ℝ) + (T.dist (g b) (f u) : ℝ) := by
      exact_mod_cast hdistnat
    have hftaC : (T.dist (f t) (g a) : ℝ) ≤ D := by exact_mod_cast hfta
    have hgbC : (T.dist (g b) (f u) : ℝ) ≤ D := by exact_mod_cast hgb
    have hDnonneg : (0 : ℝ) ≤ D := by exact_mod_cast Nat.zero_le D
    have hDG : (D : ℝ) ≤ D * (1 + Real.log (1 + |(t : ℝ) - (u : ℝ)|)) := by
      have := mul_le_mul_of_nonneg_left hGge1 hDnonneg
      simpa using this
    nlinarith
  · -- visits
    refine ⟨(Nat.rec 1 (fun _ K => 1 + 3 * K) D) * Q, ?_⟩
    intro v R
    let S := (Finset.range R).filter (fun a => T.dist (g a) v ≤ D)
    have hScard : S.card ≤ Nat.rec 1 (fun _ K => 1 + 3 * K) D := by
      apply le_trans ?_ (ballF_card hdeg v D)
      apply Finset.card_le_card_of_injOn (fun a => g a)
      · intro a ha
        change g a ∈ ballF hdeg v D
        have hd := (Finset.mem_filter.mp ha).2
        rw [ballF_mem hT hdeg v (g a) D]
        rwa [SimpleGraph.dist_comm]
      · intro a ha b hb hab
        exact hg_inj hab
    let Tset := (Finset.range R).filter (fun t => f t = v)
    have hTcard : Tset.card ≤ (S ×ˢ (Finset.univ : Finset (Fin Q))).card := by
      apply Finset.card_le_card_of_injOn (fun t => (t / Q, (⟨t % Q, Nat.mod_lt t hQpos⟩ : Fin Q)))
      · intro t ht
        have htR : t < R := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
        have hf : f t = v := (Finset.mem_filter.mp ht).2
        have haR : t / Q < R := lt_of_le_of_lt (Nat.div_le_self t Q) htR
        have hdist : T.dist (g (t / Q)) v ≤ D := by
          dsimp [f] at hf
          have hd := dist_getVert_le hT (P (t / Q)) (t % Q)
          have hlen : (P (t / Q)).length ≤ D := by rw [hP]; exact hD _
          have hr : t % Q ≤ D := by have := Nat.mod_lt t hQpos; omega
          rw [hf] at hd
          exact le_trans hd hr
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haR, hdist⟩, Finset.mem_univ _⟩
      · intro t ht u hu htu
        have hdiv := congrArg Prod.fst htu
        have hmod := congrArg (fun p => (p.2 : ℕ)) htu
        dsimp at hdiv hmod
        have hdm_t := Nat.div_add_mod t Q
        have hdm_u := Nat.div_add_mod u Q
        rw [← hdm_t, ← hdm_u, hdiv, hmod]
    have hprod : (S ×ˢ (Finset.univ : Finset (Fin Q))).card = S.card * Q := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hprod] at hTcard
    have hfinal : Tset.card ≤ (Nat.rec 1 (fun _ K => 1 + 3 * K) D) * Q :=
      le_trans hTcard (Nat.mul_le_mul_right Q hScard)
    unfold Src.S_mo_432145.prefixVisits
    exact hfinal

theorem Task.claim_holds : Src.S_mo_432145.Claim := by
  intro V _ T hT hdeg
  classical
  let v0 := Classical.choice (Infinite.nonempty V)
  obtain ⟨D, hD⟩ := consecutive_distance hT hdeg v0
  obtain ⟨f, hstep, ⟨C, hlog⟩, ⟨M, hvisits⟩⟩ := interpolation hT hdeg v0 D hD
  exact ⟨f, hstep, ⟨C, hlog⟩, ⟨M, hvisits⟩⟩

namespace Src.S_mo_432145.Bridge

open OMA.S_mo_432145

lemma vext {u v : Vtx} (h : u.1 = v.1) : u = v := Subtype.ext h

lemma tree_adj (u v : Vtx) :
    tree.Adj u v ↔ (∃ x, v.1 = u.1 ++ [x]) ∨ (∃ x, u.1 = v.1 ++ [x]) := by
  unfold tree
  rw [SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simpa using congrArg List.length hx

lemma chain_append_iff (l : List (Fin 3)) (hl : l.IsChain (· ≠ ·)) (x : Fin 3) :
    (l ++ [x]).IsChain (· ≠ ·) ↔ l.getLast? ≠ some x := by
  rw [List.isChain_append]
  simp only [hl, List.isChain_singleton, List.head?_cons, Option.mem_def, Option.some.injEq,
    true_and]
  constructor
  · intro h h'
    exact h x h' x rfl rfl
  · rintro h y hy z rfl rfl
    exact h hy

def root : Vtx := ⟨[], List.isChain_nil⟩

def up (v : Vtx) : Vtx := ⟨v.1.dropLast, v.2.dropLast⟩

def down (v : Vtx) (i : Fin 3) (h : v.1.getLast? ≠ some i) : Vtx :=
  ⟨v.1 ++ [i], (chain_append_iff _ v.2 i).2 h⟩

def nb (v : Vtx) (i : Fin 3) : Vtx :=
  if h : v.1.getLast? = some i then up v else down v i h

lemma adj_iff_nb (v w : Vtx) : tree.Adj v w ↔ ∃ i, nb v i = w := by
  rw [tree_adj]
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · have hlast : v.1.getLast? ≠ some x := (chain_append_iff _ v.2 x).1 (hx ▸ w.2)
      refine ⟨x, ?_⟩
      unfold nb
      rw [dif_neg hlast]
      exact vext hx.symm
    · have hlast : v.1.getLast? = some x := by rw [hx]; exact List.getLast?_concat
      refine ⟨x, ?_⟩
      unfold nb
      rw [dif_pos hlast]
      apply vext
      change v.1.dropLast = w.1
      rw [hx, List.dropLast_concat]
  · rintro ⟨i, rfl⟩
    unfold nb
    split_ifs with h
    · right
      exact ⟨i, (List.dropLast_append_getLast? i h).symm⟩
    · left
      exact ⟨i, rfl⟩

lemma nb_inj (v : Vtx) : Function.Injective (nb v) := by
  intro i j hij
  unfold nb at hij
  split_ifs at hij with h1 h2 h2
  · rw [h1] at h2
    exact Option.some_inj.1 h2
  · have := congrArg (fun w : Vtx => w.1.length) hij
    simp only [up, down, List.length_dropLast, List.length_append, List.length_singleton] at this
    omega
  · have := congrArg (fun w : Vtx => w.1.length) hij
    simp only [up, down, List.length_dropLast, List.length_append, List.length_singleton] at this
    omega
  · have := congrArg (fun w : Vtx => w.1) hij
    simpa [down] using this

lemma tree_deg (v : Vtx) : (tree.neighborSet v).encard = 3 := by
  have hset : tree.neighborSet v = Set.range (nb v) := by
    ext w
    rw [SimpleGraph.mem_neighborSet, adj_iff_nb, Set.mem_range]
  rw [hset, ← Set.image_univ, (nb_inj v).encard_image, Set.encard_univ]
  simp

lemma reach_root : ∀ (n : ℕ) (v : Vtx), v.1.length = n → tree.Reachable root v
  | 0, v, h => by
    have : v = root := vext (List.length_eq_zero_iff.1 h)
    subst this
    rfl
  | n + 1, v, h => by
    have hne : v.1.getLast? ≠ none := by
      rw [ne_eq, List.getLast?_eq_none_iff]
      intro h'
      simp [h'] at h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    have hadj : tree.Adj (up v) v := by
      rw [tree_adj]
      left
      exact ⟨x, (List.dropLast_append_getLast? x hx).symm⟩
    have hlen : (up v).1.length = n := by
      change v.1.dropLast.length = n
      rw [List.length_dropLast, h]
      rfl
    exact (reach_root n (up v) hlen).trans hadj.reachable

lemma reach_pres {H : SimpleGraph Vtx} (P : Vtx → Prop) (hP : ∀ a b, H.Adj a b → P a → P b) :
    ∀ {a b : Vtx}, H.Reachable a b → P a → P b := by
  rintro a b ⟨p⟩
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (hP _ _ h ha)

lemma not_reach (u v : Vtx) (x : Fin 3) (hx : v.1 = u.1 ++ [x]) :
    ¬ (tree.deleteEdges {s(u, v)}).Reachable u v := by
  intro hr
  have key := reach_pres (H := tree.deleteEdges {s(u, v)}) (fun w => v.1 <+: w.1) ?_ hr.symm
    (List.prefix_refl _)
  · have := key.length_le
    rw [hx, List.length_append] at this
    simp at this
  · intro a b hab ha
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
    obtain ⟨hab, hne⟩ := hab
    rcases (tree_adj a b).1 hab with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [hy]
      exact ha.trans (List.prefix_append _ _)
    · rw [hy, List.prefix_concat_iff] at ha
      rcases ha with ha | ha
      · exfalso
        have hav : a = v := vext (hy.trans ha.symm)
        have hbu : b = u := by
          apply vext
          have h2 : b.1 ++ [y] = u.1 ++ [x] := ha.symm.trans hx
          have := congrArg List.dropLast h2
          simpa using this
        apply hne
        rw [hav, hbu, Sym2.eq_swap]
      · exact ha

lemma tree_isTree : tree.IsTree where
  connected :=
    { preconnected := fun u v => (reach_root _ u rfl).symm.trans (reach_root _ v rfl)
      nonempty := ⟨root⟩ }
  isAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro v w hvw
    rw [SimpleGraph.isBridge_iff]
    rcases (tree_adj v w).1 hvw with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact not_reach v w x hx
    · intro hr
      rw [Sym2.eq_swap] at hr
      exact not_reach w v x hx hr.symm

def pick (v : Vtx) : Fin 3 := if v.1.getLast? = some 0 then 1 else 0

lemma pick_ne (v : Vtx) : v.1.getLast? ≠ some (pick v) := by
  unfold pick
  split_ifs with h
  · rw [h]
    simp
  · exact h

def grow : ℕ → Vtx
  | 0 => root
  | n + 1 => down (grow n) (pick (grow n)) (pick_ne (grow n))

lemma grow_length (n : ℕ) : (grow n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((grow n).1 ++ [pick (grow n)]).length = n + 1
    rw [List.length_append, ih]
    rfl

lemma vtx_infinite : Infinite Vtx :=
  Infinite.of_injective grow fun m n h => by
    have := congrArg (fun w : Vtx => w.1.length) h
    simpa [grow_length] using this

lemma encard_le_of_prefix {f : ℕ → Vtx} (v : Vtx) (M : ℕ)
    (hM : ∀ R, Src.S_mo_432145.prefixVisits f v R ≤ M) : (f ⁻¹' {v}).encard ≤ M := by
  classical
  by_contra hlt
  push_neg at hlt
  have hle : ((M + 1 : ℕ) : ℕ∞) ≤ (f ⁻¹' {v}).encard := by
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq hle
  have htf : t.Finite := Set.finite_of_encard_eq_coe htc
  have hcard : htf.toFinset.card = M + 1 := by
    have := htf.encard_eq_coe_toFinset_card
    rw [htc] at this
    exact_mod_cast this.symm
  have hsub : htf.toFinset ⊆
      (Finset.range (htf.toFinset.sup id + 1)).filter (fun a => f a = v) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) ha), ?_⟩
    exact hts (htf.mem_toFinset.1 ha)
  have h1 := Finset.card_le_card hsub
  have h2 := hM (htf.toFinset.sup id + 1)
  unfold Src.S_mo_432145.prefixVisits at h2
  have h3 : ((Finset.range (htf.toFinset.sup id + 1)).filter (fun a => f a = v)).card ≤ M := by
    convert h2
  omega

end Src.S_mo_432145.Bridge

open Src.S_mo_432145.Bridge in
theorem OMA.solution : type_of% @OMA.S_mo_432145.main := by
  haveI : Infinite OMA.S_mo_432145.Vtx := vtx_infinite
  obtain ⟨f, hstep, hlog, M, hM⟩ :=
    Task.claim_holds (V := OMA.S_mo_432145.Vtx) OMA.S_mo_432145.tree tree_isTree tree_deg
  exact ⟨f, hstep, hlog, M, fun v => encard_le_of_prefix v M (fun R => hM v R)⟩
