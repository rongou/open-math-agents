import OMAStatements.S_mo_46930
import Mathlib

section

open Classical
open OMA.S_mo_46930

namespace OMA_mo_46930_aux

lemma straight_symm {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : StraightlyConnected G x y) : StraightlyConnected G y x := by
  rcases h with ⟨p, hp⟩
  refine ⟨p.reverse, fun q hq => ?_⟩
  have h1 : q.reverse.length ≤ p.length := by
    simpa [SimpleGraph.Walk.length_reverse] using hq
  have h2 : q.reverse = p := hp q.reverse h1
  simpa using congrArg SimpleGraph.Walk.reverse h2

lemma hex_adj_x_diff {u v : ℤ × ℤ} (h : hexGraph.Adj u v) :
    v.1 - u.1 ≤ 1 ∧ u.1 - v.1 ≤ 1 := by
  rcases h with ⟨_, hx | hx⟩ | ⟨hx, _⟩ <;> omega

lemma hex_walk_x_diff {u v : ℤ × ℤ} (w : hexGraph.Walk u v) :
    v.1 - u.1 ≤ w.length ∧ u.1 - v.1 ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj w' ih =>
    have h1 := hex_adj_x_diff hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma hex_horiz_adj (x y : ℤ) : hexGraph.Adj (x, y) (x + 1, y) :=
  Or.inl ⟨rfl, Or.inl rfl⟩

def hexHorizWalk (y : ℤ) : ∀ (x : ℤ) (n : ℕ), hexGraph.Walk (x, y) (x + n, y)
  | x, 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | x, n + 1 =>
    SimpleGraph.Walk.cons (hex_horiz_adj x y)
      ((hexHorizWalk y (x + 1) n).copy rfl (by ext <;> [omega; rfl]))

lemma hexHorizWalk_length (y x : ℤ) (n : ℕ) : (hexHorizWalk y x n).length = n := by
  induction n generalizing x with
  | zero => simp [hexHorizWalk]
  | succ n ih => simp [hexHorizWalk, ih]

lemma hexHorizWalk_unique (y : ℤ) :
    ∀ (n : ℕ) (x : ℤ) (v : ℤ × ℤ) (hv : v = (x + n, y)) (q : hexGraph.Walk (x, y) v),
      q.length ≤ n → q = (hexHorizWalk y x n).copy rfl hv.symm
  | 0, x, v, hv, q, hlen => by
    cases q with
    | nil =>
      simp [hexHorizWalk]
    | cons _ _ =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
  | n + 1, x, v, hv, q, hlen => by
    cases q with
    | nil =>
      have : x = x + ((n + 1 : ℕ) : ℤ) := congrArg Prod.fst hv
      omega
    | @cons _ w _ hadj q' =>
      have hlen' : q'.length ≤ n := by
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
      have hdiff := hex_walk_x_diff q'
      have hv1 : v.1 = x + ((n + 1 : ℕ) : ℤ) := congrArg Prod.fst hv
      have hw : w = (x + 1, y) := by
        rcases w with ⟨wx, wy⟩
        rcases hadj with ⟨hy, hx | hx⟩ | ⟨hx, _⟩
        · simp only at hy hx hdiff ⊢; ext <;> omega
        · simp only at hy hx hdiff ⊢; ext <;> omega
        · simp only at hx hdiff ⊢; ext <;> omega
      subst hw
      have hv' : v = (x + 1 + (n : ℤ), y) := by
        rw [hv]; ext
        · push_cast; ring
        · rfl
      have hrec := hexHorizWalk_unique y n (x + 1) v hv' q' hlen'
      subst hv
      rw [hrec]
      rfl

lemma hex_horiz_straight (y x₁ x₂ : ℤ) :
    StraightlyConnected hexGraph (x₁, y) (x₂, y) := by
  by_cases hle : x₁ ≤ x₂
  · set n : ℕ := (x₂ - x₁).toNat
    have hn : (x₂, y) = (x₁ + (n : ℤ), y) := by ext <;> [omega; rfl]
    refine ⟨(hexHorizWalk y x₁ n).copy rfl hn.symm, fun q hq => ?_⟩
    have hq' : q.length ≤ n := by
      simpa [hexHorizWalk_length] using hq
    exact hexHorizWalk_unique y n x₁ (x₂, y) hn q hq'
  · have hlt : x₂ < x₁ := by omega
    apply straight_symm
    set n : ℕ := (x₁ - x₂).toNat
    have hn : (x₁, y) = (x₂ + (n : ℤ), y) := by ext <;> [omega; rfl]
    refine ⟨(hexHorizWalk y x₂ n).copy rfl hn.symm, fun q hq => ?_⟩
    have hq' : q.length ≤ n := by
      simpa [hexHorizWalk_length] using hq
    exact hexHorizWalk_unique y n x₂ (x₁, y) hn q hq'

lemma hex_adj_sum_diff {u v : ℤ × ℤ} (h : hexGraph.Adj u v) :
    (v.1 + v.2) - (u.1 + u.2) ≤ 1 := by
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, ⟨_, hy⟩ | ⟨_, hy⟩⟩ <;> omega

lemma hex_walk_sum_diff {u v : ℤ × ℤ} (w : hexGraph.Walk u v) :
    (v.1 + v.2) - (u.1 + u.2) ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj w' ih =>
    have h1 := hex_adj_sum_diff hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

def onZigzag (u : ℤ × ℤ) : Prop := u.2 = u.1 ∨ u.2 = u.1 + 1

def zigzagStep (u : ℤ × ℤ) : ℤ × ℤ :=
  if u.2 = u.1 then (u.1, u.2 + 1) else (u.1 + 1, u.2)

lemma zigzagStep_on {u : ℤ × ℤ} (hu : onZigzag u) : onZigzag (zigzagStep u) := by
  unfold onZigzag zigzagStep at *
  split_ifs with h
  · right; simp [h]
  · left; rcases hu with h1 | h2
    · exact absurd h1 h
    · simp [h2]

lemma zigzagStep_adj {u : ℤ × ℤ} : hexGraph.Adj u (zigzagStep u) := by
  unfold zigzagStep
  split_ifs with h
  · right
    refine ⟨rfl, Or.inl ⟨?_, rfl⟩⟩
    exact ⟨u.1, by omega⟩
  · left
    exact ⟨rfl, Or.inl rfl⟩

lemma zigzagStep_sum {u : ℤ × ℤ} :
    (zigzagStep u).1 + (zigzagStep u).2 = u.1 + u.2 + 1 := by
  unfold zigzagStep
  split_ifs <;> simp <;> omega

lemma zigzagStep_iter_on {u : ℤ × ℤ} (hu : onZigzag u) (n : ℕ) :
    onZigzag (zigzagStep^[n] u) := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (zigzagStep_on hu)

lemma zigzagStep_iter_sum (u : ℤ × ℤ) (n : ℕ) :
    (zigzagStep^[n] u).1 + (zigzagStep^[n] u).2 = u.1 + u.2 + n := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, zigzagStep_sum]
    push_cast
    omega

def isBad (u : ℤ × ℤ) : Prop :=
  (Odd (u.1 + u.2) ∧ 1 ≤ u.1 - u.2) ∨ (Even (u.1 + u.2) ∧ 2 ≤ u.1 - u.2)

lemma isBad_not_onZigzag {u : ℤ × ℤ} (hb : isBad u) : ¬ onZigzag u := by
  rintro (h | h) <;> rcases hb with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega

lemma isBad_step {u v : ℤ × ℤ} (hu : isBad u) (hadj : hexGraph.Adj u v)
    (hinc : v.1 + v.2 = u.1 + u.2 + 1) : isBad v := by
  rcases hadj with ⟨hy, hx | hx⟩ | ⟨hx, ⟨he, hy⟩ | ⟨ho, hy⟩⟩
  · rcases hu with ⟨⟨k, hk⟩, hdiff⟩ | ⟨⟨k, hk⟩, hdiff⟩
    · right; exact ⟨⟨k + 1, by omega⟩, by omega⟩
    · left; exact ⟨⟨k, by omega⟩, by omega⟩
  · omega
  · rcases hu with ⟨⟨k, hk⟩, hdiff⟩ | ⟨⟨k, hk⟩, hdiff⟩
    · rcases he with ⟨m, hm⟩; omega
    · left; exact ⟨⟨k, by omega⟩, by omega⟩
  · omega

lemma isBad_walk {u v : ℤ × ℤ} (w : hexGraph.Walk u v) (hu : isBad u)
    (hlen : (v.1 + v.2) - (u.1 + u.2) = w.length) : isBad v := by
  induction w with
  | nil => exact hu
  | @cons a b c hadj w' ih =>
    have h1 := hex_adj_sum_diff hadj
    have h2 := hex_walk_sum_diff w'
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hlen
    have hinc : b.1 + b.2 = a.1 + a.2 + 1 := by omega
    have hlen' : (c.1 + c.2) - (b.1 + b.2) = w'.length := by omega
    exact ih (isBad_step hu hadj hinc) hlen'

def hexZigzagWalk : ∀ (n : ℕ) (u : ℤ × ℤ), hexGraph.Walk u (zigzagStep^[n] u)
  | 0, _ => SimpleGraph.Walk.nil
  | n + 1, u =>
    SimpleGraph.Walk.cons zigzagStep_adj
      ((hexZigzagWalk n (zigzagStep u)).copy rfl (by rw [Function.iterate_succ_apply]))

lemma hexZigzagWalk_length (n : ℕ) (u : ℤ × ℤ) :
    (hexZigzagWalk n u).length = n := by
  induction n generalizing u with
  | zero => simp [hexZigzagWalk]
  | succ n ih => simp [hexZigzagWalk, ih]

lemma hexZigzagWalk_unique :
    ∀ (n : ℕ) (u : ℤ × ℤ) (hu : onZigzag u) (v : ℤ × ℤ) (hv : v = zigzagStep^[n] u)
      (q : hexGraph.Walk u v),
      q.length ≤ n → q = (hexZigzagWalk n u).copy rfl hv.symm
  | 0, u, _, v, hv, q, hlen => by
    cases q with
    | nil =>
      simp [hexZigzagWalk]
    | cons _ _ =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
  | n + 1, u, hu, v, hv, q, hlen => by
    cases q with
    | nil =>
      have hsum := zigzagStep_iter_sum u (n + 1)
      have h0 : u.1 + u.2 = (zigzagStep^[n + 1] u).1 + (zigzagStep^[n + 1] u).2 :=
        congrArg (fun p : ℤ × ℤ => p.1 + p.2) hv
      omega
    | @cons _ w _ hadj q' =>
      have hlen' : q'.length ≤ n := by
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
      have hsum := zigzagStep_iter_sum u (n + 1)
      have h1 := hex_adj_sum_diff hadj
      have h2 := hex_walk_sum_diff q'
      have hvsum : v.1 + v.2 = u.1 + u.2 + (n + 1 : ℕ) := by
        rw [hv, hsum]
      have hinc : w.1 + w.2 = u.1 + u.2 + 1 := by omega
      have hq'len : (v.1 + v.2) - (w.1 + w.2) = q'.length := by omega
      have hw : w = zigzagStep u := by
        by_contra hne
        have hbad : isBad w := by
          unfold zigzagStep at hne
          rcases hadj with ⟨hy, hx | hx⟩ | ⟨hx, ⟨he, hy⟩ | ⟨ho, hy⟩⟩
          · split_ifs at hne with hdiag
            · left
              refine ⟨⟨u.1, by omega⟩, by omega⟩
            · exfalso; apply hne; ext <;> omega
          · omega
          · split_ifs at hne with hdiag
            · exfalso; apply hne; ext <;> omega
            · rcases hu with h1 | h2
              · exact absurd h1 hdiag
              · rcases he with ⟨k, hk⟩; omega
          · omega
        have hbad_end := isBad_walk q' hbad hq'len
        rw [hv] at hbad_end
        exact isBad_not_onZigzag hbad_end (zigzagStep_iter_on hu (n + 1))
      subst hw
      have hv' : v = zigzagStep^[n] (zigzagStep u) := by
        rw [hv, Function.iterate_succ_apply]
      have hrec := hexZigzagWalk_unique n (zigzagStep u) (zigzagStep_on hu) v hv' q' hlen'
      subst hv
      rw [hrec]
      simp [hexZigzagWalk]

lemma zigzag_eq_iter {u v : ℤ × ℤ} (hu : onZigzag u) (hv : onZigzag v)
    (hle : u.1 + u.2 ≤ v.1 + v.2) :
    zigzagStep^[(v.1 + v.2 - (u.1 + u.2)).toNat] u = v := by
  set n := (v.1 + v.2 - (u.1 + u.2)).toNat
  have h1 := zigzagStep_iter_on hu n
  have h2 := zigzagStep_iter_sum u n
  have hsum : (zigzagStep^[n] u).1 + (zigzagStep^[n] u).2 = v.1 + v.2 := by omega
  rcases h1 with h1 | h1 <;> rcases hv with hv | hv <;> ext <;> omega

lemma hex_zigzag_straight {u v : ℤ × ℤ} (hu : onZigzag u) (hv : onZigzag v) :
    StraightlyConnected hexGraph u v := by
  by_cases hle : u.1 + u.2 ≤ v.1 + v.2
  · set n := (v.1 + v.2 - (u.1 + u.2)).toNat
    have heq : v = zigzagStep^[n] u := (zigzag_eq_iter hu hv hle).symm
    refine ⟨(hexZigzagWalk n u).copy rfl heq.symm, fun q hq => ?_⟩
    have hq' : q.length ≤ n := by
      simpa [hexZigzagWalk_length] using hq
    exact hexZigzagWalk_unique n u hu v heq q hq'
  · have hlt : v.1 + v.2 < u.1 + u.2 := by omega
    apply straight_symm
    set n := (u.1 + u.2 - (v.1 + v.2)).toNat
    have heq : u = zigzagStep^[n] v := (zigzag_eq_iter hv hu (by omega)).symm
    refine ⟨(hexZigzagWalk n v).copy rfl heq.symm, fun q hq => ?_⟩
    have hq' : q.length ≤ n := by
      simpa [hexZigzagWalk_length] using hq
    exact hexZigzagWalk_unique n v hv u heq q hq'

lemma exists_inf_straight_line_superset (T : Set (ℤ × ℤ)) (hinf : T.Infinite)
    (hsc : ∀ x ∈ T, ∀ y ∈ T, StraightlyConnected hexGraph x y) :
    ∃ S : Set (ℤ × ℤ), T ⊆ S ∧ IsInfiniteStraightLine hexGraph S := by
  let C : Set (Set (ℤ × ℤ)) :=
    {U | T ⊆ U ∧ ∀ x ∈ U, ∀ y ∈ U, StraightlyConnected hexGraph x y}
  have hzorn : ∃ M, T ⊆ M ∧ Maximal (fun U => U ∈ C) M := by
    apply zorn_subset_nonempty C
    · intro c hc hchain hne
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rcases hne with ⟨s, hs⟩
        exact (hc hs).1.trans (Set.subset_sUnion_of_mem hs)
      · intro x hx y hy
        rcases Set.mem_sUnion.mp hx with ⟨s, hs, hxs⟩
        rcases Set.mem_sUnion.mp hy with ⟨t, ht, hyt⟩
        rcases hchain.total hs ht with hst | hts
        · exact (hc ht).2 x (hst hxs) y hyt
        · exact (hc hs).2 x hxs y (hts hyt)
    · exact ⟨Set.Subset.rfl, hsc⟩
  rcases hzorn with ⟨M, hTM, hMmax⟩
  refine ⟨M, hTM, hinf.mono hTM, hMmax.prop.2, fun U hUsc hMU => ?_⟩
  exact hMmax.le_of_ge ⟨hTM.trans hMU, hUsc⟩ hMU

def onLineThrough (a b q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, q = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

lemma onLineThrough_of_onGeometricLine {A : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) (hA : OnGeometricLine A) :
    ∀ q ∈ A, onLineThrough a b q := by
  rcases hA with ⟨p, v, _, hline⟩
  rcases hline a ha with ⟨ta, hta⟩
  rcases hline b hb with ⟨tb, htb⟩
  have hne : tb - ta ≠ 0 := by
    intro h0
    have hteq : ta = tb := by linarith
    apply hab
    rw [hta, htb, hteq]
  intro q hq
  rcases hline q hq with ⟨tq, htq⟩
  refine ⟨(tq - ta) / (tb - ta), ?_⟩
  ext
  · simp only [htq, hta, htb]
    field_simp [hne]
    ring
  · simp only [htq, hta, htb]
    field_simp [hne]
    ring

lemma onLineThrough_trans {a b c d q : ℝ × ℝ}
    (hc : onLineThrough a b c) (hd : onLineThrough a b d)
    (hq : onLineThrough c d q) : onLineThrough a b q := by
  rcases hc with ⟨tc, htc⟩
  rcases hd with ⟨td, htd⟩
  rcases hq with ⟨t, ht⟩
  refine ⟨tc + t * (td - tc), ?_⟩
  ext <;> simp only [ht, htc, htd] <;> ring

end OMA_mo_46930_aux

open OMA_mo_46930_aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_46930.main) := by
  rintro ⟨f, hinj, hnotcol, hlines⟩
  let a := f (-1, 0)
  let b := f (0, 0)
  have hab : a ≠ b := fun h => by
    have := hinj h
    simp at this
  have hZ_inf : {u : ℤ × ℤ | onZigzag u}.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℤ => (k, k))
    · intro k₁ k₂ h; simpa using h
    · intro k; exact Or.inl rfl
  rcases exists_inf_straight_line_superset {u | onZigzag u} hZ_inf
    (fun x hx y hy => hex_zigzag_straight hx hy) with ⟨SZ, hZSZ, hSZ_line⟩
  have hSZ_geo : OnGeometricLine (f '' SZ) := hlines SZ hSZ_line
  have hZ_on : ∀ u : ℤ × ℤ, onZigzag u → onLineThrough a b (f u) := by
    intro u hu
    exact onLineThrough_of_onGeometricLine hab
      (Set.mem_image_of_mem f (hZSZ (Or.inr (by norm_num))))
      (Set.mem_image_of_mem f (hZSZ (Or.inl rfl)))
      hSZ_geo (f u) (Set.mem_image_of_mem f (hZSZ hu))
  have hall : ∀ u : ℤ × ℤ, onLineThrough a b (f u) := by
    rintro ⟨x, y⟩
    let Hy : Set (ℤ × ℤ) := {u | u.2 = y}
    have hHy_inf : Hy.Infinite := by
      apply Set.infinite_of_injective_forall_mem (f := fun k : ℤ => (k, y))
      · intro k₁ k₂ h; simpa using h
      · intro k; rfl
    rcases exists_inf_straight_line_superset Hy hHy_inf
      (fun u hu v hv => by
        rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
        change uy = y at hu
        change vy = y at hv
        rw [hu, hv]
        exact hex_horiz_straight y ux vx) with ⟨SH, hHySH, hSH_line⟩
    have hSH_geo : OnGeometricLine (f '' SH) := hlines SH hSH_line
    have hcd : f (y - 1, y) ≠ f (y, y) := fun h => by
      have := hinj h
      simp at this
    have hq_cd : onLineThrough (f (y - 1, y)) (f (y, y)) (f (x, y)) :=
      onLineThrough_of_onGeometricLine hcd
        (Set.mem_image_of_mem f (hHySH rfl))
        (Set.mem_image_of_mem f (hHySH rfl))
        hSH_geo (f (x, y)) (Set.mem_image_of_mem f (hHySH rfl))
    exact onLineThrough_trans
      (hZ_on (y - 1, y) (Or.inr (by ring)))
      (hZ_on (y, y) (Or.inl rfl))
      hq_cd
  apply hnotcol
  refine ⟨a, (b.1 - a.1, b.2 - a.2), ?_, ?_⟩
  · intro h0
    apply hab
    ext <;> linarith [congrArg Prod.fst h0, congrArg Prod.snd h0]
  · rintro q ⟨u, rfl⟩
    exact hall u

end
