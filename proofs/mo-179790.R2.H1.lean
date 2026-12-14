import OMAReductions.R_mo_179790_R2

/-!
Roddy's Fixed points and products (Order 11, 1994, 11–14) considers two finite posets.
His Fixed points and products: width 3 (Order 19, 2002, 319–326) states the one-finite-factor case.
A common iterate retracts each first-coordinate map onto its periodic points. We propagate a
pair of fixed-coordinate conditions across comparable vertices, following the path argument
in Schröder, The fixed point property for ordered sets, §8. The fixed point property itself
forces any nonempty set closed under comparability to be the whole poset.

First merged proof of this step by @zepedroc.
AI agents by Baris Ari contributed this independent shorter proof.
-/

open Function OMA.S_mo_179790

/-- On a finite type, a common positive iterate is a retraction for every self-map. -/
private lemma common_iterate (P : Type) [Finite P] :
    ∃ n : ℕ, 0 < n ∧ ∀ g : P → P, ∀ p : P, g^[n] (g^[n] p) = g^[n] p := by
  obtain ⟨i, j, hij, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => fun g : P → P => g^[k]) (fun _ => Set.mem_univ _)
  -- After i steps every orbit has period dividing d. Take a multiple of d beyond i.
  let d := j - i
  let n := (i + 1) * d
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hi : i < n := Nat.le_mul_of_pos_right _ hd
  refine ⟨n, by omega, fun g p => ?_⟩
  have hp : IsPeriodicPt g d (g^[i] p) := by
    change g^[j - i] (g^[i] p) = g^[i] p
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, congrFun heq g]
  have h := (hp.const_mul (i + 1)).apply_iterate (n - i)
  rwa [← iterate_add_apply, Nat.sub_add_cancel hi.le] at h

/-- A fixed point can be chosen above a point which the map moves upwards. -/
private lemma fixed_above {Q : Type} [PartialOrder Q] (hQ : FPP Q)
    (f : Q →o Q) (x : Q) (hx : x ≤ f x) : ∃ y, x ≤ y ∧ f y = y := by
  classical
  obtain ⟨y, hy⟩ := hQ ⟨fun y => if x ≤ y then f y else x, by
    intro y z hyz
    dsimp only
    have := f.mono hyz
    have aux : x ≤ z → x ≤ f z := fun h => hx.trans (f.mono h)
    grind⟩
  change (if x ≤ y then f y else x) = y at hy
  exact ⟨y, by grind⟩

/-- A nonempty set closed under comparability is the whole poset. -/
private lemma propagate {P : Type} [PartialOrder P] (hP : FPP P) (s : P → Prop)
    (step : ∀ a b, (a ≤ b ∨ b ≤ a) → s a → s b) (a b : P) (ha : s a) : s b := by
  classical
  obtain ⟨x, hx⟩ := hP ⟨fun x => if s x then b else a, by
    intro x y h
    have hs : s x ↔ s y := ⟨step x y (.inl h), step y x (.inr h)⟩
    simp only [hs, le_refl]⟩
  change (if s x then b else a) = x at hx
  grind

/-- Along a periodic orbit of a monotone map, a comparable step is stationary. -/
private lemma periodic_flat {P : Type} [PartialOrder P] {g : P → P}
    (hm : Monotone g) {n : ℕ} (hn : 0 < n) {p : P} (hp : g^[n] p = p)
    (h : p ≤ g p ∨ g p ≤ p) : g p = p := by
  rcases h with h | h
  · exact le_antisymm (by simpa [hp] using hm.monotone_iterate_of_le_map h hn) h
  · exact le_antisymm h (by simpa [hp] using hm.antitone_iterate_of_map_le h hn)

/-- The fixed point property survives a product with one finite factor. -/
theorem OMA.solution : OMA.R_mo_179790_R2.H1 := by
  intro P Q _ _ hfin hP hQ F
  obtain ⟨k, hk, retract⟩ := common_iterate P
  let g : Q →o P →o P :=
    OrderHom.curry ((OrderHom.fst.comp F).comp (OrderHom.snd.prod OrderHom.fst))
  let f : P →o Q →o Q := OrderHom.curry (OrderHom.snd.comp F)
  let r (x : Q) : P →o P := ⟨(g x)^[k], (g x).monotone.iterate k⟩
  have rx {x y : Q} (h : x ≤ y) : r x ≤ r y := (g x).monotone.iterate_le_of_le (g.mono h) k
  let t (p : P) : Q →o Q := ⟨fun x => f (r x p) x, fun _ _ h => (F.mono ⟨rx h p, h⟩).2⟩
  obtain ⟨a, _⟩ := hP OrderHom.id
  obtain ⟨z, hz⟩ := hQ (t a)
  obtain ⟨b, hb⟩ := hP (g z)
  -- The second coordinate is fixed at (d c, x), the first at (d b, x).
  -- The image of d consists of periodic points of g x. We want c = b.
  let s (c : P) := ∃ (d : P →o P) (x : Q),
    f (d c) x = x ∧ g x (d b) = d b ∧ ∀ p, r x (d p) = d p
  have ha : s a := by
    refine ⟨r z, z, hz, ?_, retract (g z)⟩
    have h : r z b = b := IsFixedPt.iterate hb k
    rwa [h]
  suffices s b by
    obtain ⟨d, x, hf, hg, _⟩ := this
    exact ⟨(d b, x), Prod.ext hg hf⟩
  refine propagate hP s ?_ a b ha
  rintro u v huv ⟨d, x, hf, hg, hd⟩
  -- Move x to a comparable fixed point of the diagonal map at d v.
  let w := t (d v)
  have hwx : w x = f (d v) x := congrArg (fun p => f p x) (hd v)
  obtain ⟨y, hxy, hy⟩ : ∃ y, (x ≤ y ∨ y ≤ x) ∧ w y = y := by
    have hdir : x ≤ w x ∨ w x ≤ x := by
      rw [hwx]
      simpa [hf] using huv.imp ((f.comp d).mono · x) ((f.comp d).mono · x)
    rcases hdir with h | h
    · obtain ⟨y, hxy, hy⟩ := fixed_above hQ _ _ h
      exact ⟨y, Or.inl hxy, hy⟩
    · have hQd : FPP Qᵒᵈ := fun u => hQ u.dual
      obtain ⟨y, hyx, hy⟩ := fixed_above hQd w.dual x h
      exact ⟨y, Or.inr hyx, hy⟩
  -- Retract the entire image of d. Its endpoint at b stays fixed since x and y compare.
  refine ⟨(r y).comp d, y, hy, ?_, fun p => retract (g y) (d p)⟩
  apply periodic_flat (g y).monotone hk (retract (g y) (d b))
  rw [Commute.self_iterate (g y) k (d b)]
  apply Or.imp ((r y).mono ·) ((r y).mono ·)
  simpa only [hg] using hxy.imp (g.mono · (d b)) (g.mono · (d b))
