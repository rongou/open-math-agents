import OMAStatements.S_mo_100099
import Mathlib

open OMA.S_mo_100099 SimpleGraph

private lemma A {a p t} {P : ℕ → Fin p → Sym2 (Mathematician a)} {u v} :
    (collab P t).Adj u v ↔ u ≠ v ∧ ∃ y ≤ t, ∃ j, P y j = s(u, v) := by
  simp only [collab, fromRel_adj, Sym2.eq_swap (a := v), or_self]

private lemma W {a p L t T} {P : ℕ → Fin p → Sym2 (Mathematician a)} (H : Admissible L P)
    {u v} (w : (collab P t).Walk u v) (hb : u.1 + w.length * L ≤ T) :
    ∃ w' : (collab P T).Walk u v, w'.length = w.length ∧ v.1 ≤ T := by
  induction w with
  | nil => exact ⟨.nil, rfl, by simpa using hb⟩
  | @cons u x v h w ih =>
    simp only [Walk.length_cons, Nat.add_mul, one_mul] at hb
    obtain ⟨ne, y, -, j, hj⟩ := A.1 h
    obtain ⟨-, hu⟩ := (H y j).2 u (hj ▸ Sym2.mem_mk_left u x)
    obtain ⟨hx, -⟩ := (H y j).2 x (hj ▸ Sym2.mem_mk_right u x)
    obtain ⟨w', l, hv⟩ := ih (by omega)
    exact ⟨.cons (A.2 ⟨ne, y, by omega, j, hj⟩) w', by simp [l], hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_100099.main := by
  intro a p L e P H n _
  let G := collab P
  let T := e.1 + n * L
  obtain ⟨c, hc⟩ := (((Set.finite_Iic T).prod Set.finite_univ).subset fun v (hv : (G T).edist e v = n) => by
    obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hv
    exact ⟨(W (T := T) H w (by simp [T, hw])).choose_spec.2, trivial⟩ :
      {v : Mathematician a | (G T).edist e v = n}.Finite).exists_encard_eq_coe
  refine ⟨T, c, fun t ht => (congrArg Set.encard (Set.ext fun v => ?_)).trans hc⟩
  change _ = (n : ℕ∞) ↔ _ = (n : ℕ∞)
  have hm : (G t).edist e v ≤ (G T).edist e v :=
    edist_anti fun _ _ h => by obtain ⟨ne, y, hy, j, hj⟩ := A.1 h; exact A.2 ⟨ne, y, hy.trans ht.le, j, hj⟩
  have eqd (hle : (G t).edist e v ≤ n) : (G t).edist e v = (G T).edist e v := by
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top ((hle.trans_lt (ENat.natCast_lt_top n)).ne)
    obtain ⟨w', l, -⟩ := W (T := T) H w (by dsimp [T]; gcongr; exact_mod_cast hw.le.trans hle)
    exact hm.antisymm (by simpa [l, hw] using w'.edist_le)
  exact ⟨fun h => eqd h.le ▸ h, fun h => (eqd (hm.trans h.le)).trans h⟩
