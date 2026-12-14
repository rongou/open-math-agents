import OMAStatements.S_mo_218258

open OMA.S_mo_218258

namespace OMA.P_mo_218258

def cB (a b : Fin 8) : Bool :=
  (a.val ^^^ b.val == 1) || (a.val ^^^ b.val == 2) || (a.val ^^^ b.val == 4)

def hB (a b : Fin 8) : Bool :=
  (b == a + 1) || (a == b + 1) || (b == a + 4)

def cG : SimpleGraph (Fin 8) where
  Adj a b := cB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def hG : SimpleGraph (Fin 8) where
  Adj a b := hB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cG.Adj := fun a b => inferInstanceAs (Decidable (cB a b = true))
instance : DecidableRel hG.Adj := fun a b => inferInstanceAs (Decidable (hB a b = true))

abbrev cf (w : Fin 8) : ℕ :=
  match w.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | _ => 3
abbrev hf (w : Fin 8) : ℕ :=
  match w.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | _ => 1

theorem key {V : Type} (G : SimpleGraph V) (v : V) (f : V → ℕ) (hv : f v = 0)
    (h0 : ∀ w, f w = 0 → w = v) (hlip : ∀ a b, G.Adj a b → f b ≤ f a + 1)
    (hdown : ∀ w, f w ≠ 0 → ∃ u, G.Adj u w ∧ f u + 1 = f w) (w : V) :
    G.edist v w = f w := by
  have low : ∀ a b (p : G.Walk a b), f b ≤ f a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  have up : ∀ n w, f w = n → ∃ p : G.Walk v w, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro w hw
      obtain rfl := h0 w hw
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ n ih =>
      intro w hw
      obtain ⟨u, hu, hfu⟩ := hdown w (by omega)
      obtain ⟨p, hp⟩ := ih u (by omega)
      exact ⟨p.concat hu, by simp [hp]⟩
  obtain ⟨p, hp⟩ := up _ w rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_edist
  apply le_antisymm
  · rw [← hp]; exact G.edist_le p
  · rw [← hq]
    have := low _ _ q
    rw [hv] at this
    exact_mod_cast (by omega : f w ≤ q.length)

theorem conn {V : Type} [Nonempty V] (G : SimpleGraph V) (v : V) (f : V → ℕ)
    (hk : ∀ w, G.edist v w = f w) : G.Connected := by
  have r : ∀ w, G.Reachable v w := fun w =>
    SimpleGraph.reachable_of_edist_ne_top (by rw [hk w]; exact ENat.natCast_ne_top _)
  exact { preconnected := fun a b => (r a).symm.trans (r b), nonempty := ⟨v⟩ }

theorem layer_eq (G : SimpleGraph (Fin 8)) (f : Fin 8 → ℕ) (hk : ∀ w, G.edist 0 w = f w)
    (k : ℕ) : layerSize G 0 k = (Finset.univ.filter (fun w => f w = k)).card := by
  unfold layerSize
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [hk]

theorem nb_eq (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (v : Fin 8) :
    (G.neighborSet v).ncard = (Finset.univ.filter (fun w => G.Adj v w)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

theorem cK : ∀ w, cG.edist 0 w = cf w :=
  key cG 0 cf (by decide) (by decide) (by decide) (by decide)

theorem hK : ∀ w, hG.edist 0 w = hf w :=
  key hG 0 hf (by decide) (by decide) (by decide) (by decide)

theorem bound (f : Fin 8 → ℕ) (m : ℕ) (h3 : ∀ w, f w ≤ 3)
    (hs : ∀ k, k ≤ 3 → (Finset.univ.filter (fun w => f w = k)).card ≤ m) (k : ℕ) :
    (Finset.univ.filter (fun w => f w = k)).card ≤ m := by
  rcases Nat.lt_or_ge 3 k with h | h
  · have : Finset.univ.filter (fun w => f w = k) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := h3 w
      omega
    rw [this]
    simp
  · exact hs k h

end OMA.P_mo_218258

open OMA.P_mo_218258 in
theorem OMA.solution : type_of% @OMA.S_mo_218258.main := by
  refine ⟨cG, hG, conn cG 0 cf cK, conn hG 0 hf hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [nb_eq]; revert v; decide
  · intro v; rw [nb_eq]; revert v; decide
  · rw [layer_eq cG cf cK]; decide
  · rw [layer_eq hG hf hK]; decide
  · intro k; rw [layer_eq cG cf cK]
    exact bound cf 3 (by decide) (by decide) k
  · intro k; rw [layer_eq hG hf hK]
    exact bound hf 4 (by decide) (by decide) k
