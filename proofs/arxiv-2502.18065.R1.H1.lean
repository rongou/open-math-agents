import OMAReductions.R_arxiv_2502_18065_R1

/-!
# Proof of H1 for arXiv:2502.18065 (Merge-width implies Flip-width)

Credit: @bigdegenenergy

We prove the quantitative implication from §7.3 of Jan Dreier and Szymon
Toruńczyk, *Merge-width and First-Order Model Checking*
(https://arxiv.org/abs/2502.18065): every finite graph with radius-`2 * r`
merge-width at most `k` has radius-`r` flip-width at most `k + 2 ^ k`.
-/

namespace OMA.P_arxiv_2502_18065_R1_H1

open OMA.S_arxiv_2502_18065

lemma within_mono_radius {V : Type} {H : SimpleGraph V} {r₁ r₂ : ℕ} {v w : V}
    (h : r₁ ≤ r₂) (hw : Within H r₁ v w) : Within H r₂ v w := by
  rcases hw with ⟨p, hp⟩
  exact ⟨p, hp.trans h⟩

lemma walk_map_le {V : Type} {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    ∀ {v w : V} (p : H₁.Walk v w), ∃ q : H₂.Walk v w, q.length = p.length
  | _, _, .nil => ⟨.nil, rfl⟩
  | _, _, .cons h p =>
    let ⟨q, hq⟩ := walk_map_le hle p
    ⟨.cons (hle h) q, by simp [hq]⟩

lemma within_mono_graph {V : Type} {H₁ H₂ : SimpleGraph V} {r : ℕ} {v w : V}
    (hle : H₁ ≤ H₂) (hw : Within H₁ r v w) : Within H₂ r v w := by
  rcases hw with ⟨p, hp⟩
  rcases walk_map_le hle p with ⟨q, hq⟩
  exact ⟨q, hq.le.trans hp⟩

lemma within_append_edge {V : Type} {H : SimpleGraph V} {r : ℕ} {v w u : V}
    (hw : Within H r v w) (hadj : H.Adj w u) : Within H (r + 1) v u := by
  rcases hw with ⟨p, hp⟩
  refine ⟨p.concat hadj, ?_⟩
  rw [SimpleGraph.Walk.length_concat]
  omega

lemma walk_lift_local {V : Type} {R_old R_new next : SimpleGraph V} {r : ℕ} {v : V}
    (hle : R_old ≤ R_new)
    (hloc : ∀ x y, Within R_new (2 * r) v x → next.Adj x y → R_old.Adj x y) :
    ∀ {a b : ℕ} {w u : V} (p : next.Walk w u),
      a + b ≤ 2 * r → Within R_new a v w → p.length ≤ b → Within R_old b w u
  | _, _, _, _, .nil, _, _, _ => ⟨.nil, Nat.zero_le _⟩
  | a, b, w, u, .cons hadj p, hab, hvw, hlen => by
    have hlen' : p.length + 1 ≤ b := hlen
    have hv_w2r : Within R_new (2 * r) v w := within_mono_radius (by omega) hvw
    have hold : R_old.Adj w _ := hloc _ _ hv_w2r hadj
    have hnew : R_new.Adj w _ := hle hold
    have hvw' : Within R_new (a + 1) v _ := within_append_edge hvw hnew
    rcases walk_lift_local hle hloc p (a := a + 1) (b := b - 1)
      (by omega) hvw' (by omega) with ⟨q, hq⟩
    exact ⟨.cons hold q, by simp; omega⟩

lemma within_lift_local {V : Type} {R_old R_new next : SimpleGraph V} {r : ℕ} {v w : V}
    (hle : R_old ≤ R_new)
    (hloc : ∀ x y, Within R_new (2 * r) v x → next.Adj x y → R_old.Adj x y)
    (hvw : Within R_new r v w) :
    ∀ u, Within next r w u → Within R_old r w u := by
  intro u ⟨p, hp⟩
  exact walk_lift_local hle hloc p (a := r) (b := r) (by omega) hvw hp

lemma exists_sym_defaultAdj {V : Type} {G R : SimpleGraph V} {P : V → V}
    (h : UniformUnresolved G R P) :
    ∃ symAdj : V → V → Bool,
      (∀ a b, symAdj a b = symAdj b a) ∧
      (∀ v w, v ≠ w → ¬ R.Adj v w → (G.Adj v w ↔ symAdj (P v) (P w) = true)) := by
  rcases h with ⟨d, hd⟩
  refine ⟨fun a b => d a b && d b a, fun a b => Bool.and_comm _ _, ?_⟩
  intro v w hne hnr
  have h1 := hd v w hne hnr
  have h2 := hd w v hne.symm (fun hr => hnr hr.symm)
  have hsym : G.Adj v w ↔ G.Adj w v := ⟨fun h => h.symm, fun h => h.symm⟩
  cases h1b : d (P v) (P w) <;> cases h2b : d (P w) (P v) <;> simp_all

lemma uniformUnresolved_bot_of_injective {V : Type} [Nonempty V]
    {G : SimpleGraph V} {P : V → V} (hInj : Function.Injective P) :
    UniformUnresolved G ⊥ P := by
  classical
  let inv : V → V := Function.invFun P
  have hinv : ∀ v, inv (P v) = v := Function.leftInverse_invFun hInj
  refine ⟨fun a b => decide (G.Adj (inv a) (inv b)), ?_⟩
  intro v w _ _
  simp [hinv]

def flipGraph {V α : Type} (G : SimpleGraph V) (f : V → α) (flip : α → α → Bool)
    (hflip : ∀ a b, flip a b = flip b a) : SimpleGraph V where
  Adj v w := v ≠ w ∧ if flip (f v) (f w) then ¬ G.Adj v w else G.Adj v w
  symm := ⟨by
    intro v w ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rw [hflip (f w) (f v)]
    have hsym : G.Adj v w ↔ G.Adj w v := ⟨fun h => h.symm, fun h => h.symm⟩
    cases hf : flip (f v) (f w) <;> simp_all⟩
  loopless := ⟨fun v ⟨hne, _⟩ => hne rfl⟩

lemma isFlip_flipGraph {V α : Type} [Nonempty V] [Fintype α]
    (G : SimpleGraph V) (f : V → α) (flip : α → α → Bool)
    (hflip : ∀ a b, flip a b = flip b a) {K : ℕ} (hcard : Fintype.card α ≤ K) :
    IsFlip G (flipGraph G f flip hflip) K := by
  classical
  let v₀ : V := Classical.arbitrary V
  let rep : α → V := fun a => if h : ∃ u : V, f u = a then Classical.choose h else v₀
  have hfrep : ∀ v : V, f (rep (f v)) = f v := by
    intro v
    have hex : ∃ u : V, f u = f v := ⟨v, rfl⟩
    dsimp only [rep]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  refine ⟨fun v => rep (f v), fun x y => flip (f x) (f y), ?_, ?_⟩
  · have hsub : Set.range (fun v => rep (f v)) ⊆ Set.range rep := by
      rintro _ ⟨v, rfl⟩
      exact ⟨f v, rfl⟩
    calc (Set.range (fun v => rep (f v))).ncard
        ≤ (Set.range rep).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set α).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card α := by simp
      _ ≤ K := hcard
  · intro v w hne
    simp [flipGraph, hne, hfrep]

lemma exists_initial_flip {V : Type} [Nonempty V] {G R_last : SimpleGraph V}
    {P_last : V → V} {k : ℕ}
    (hconst : ∀ v w, P_last v = P_last w)
    (hunif : UniformUnresolved G R_last P_last) :
    ∃ next : SimpleGraph V, IsFlip G next (k + 2 ^ k) ∧ next ≤ R_last := by
  rcases exists_sym_defaultAdj hunif with ⟨symAdj, hsym, hdef⟩
  let v₀ : V := Classical.arbitrary V
  let c : Bool := symAdj (P_last v₀) (P_last v₀)
  let flip : Unit → Unit → Bool := fun _ _ => c
  have hflip : ∀ a b, flip a b = flip b a := fun _ _ => rfl
  refine ⟨flipGraph G (fun _ => ()) flip hflip, ?_, ?_⟩
  · refine isFlip_flipGraph G (fun _ => ()) flip hflip ?_
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp
    omega
  · intro v w hadj
    by_contra hnr
    rcases hadj with ⟨hne, hcond⟩
    have hG := hdef v w hne hnr
    have hPv : P_last v = P_last v₀ := hconst v v₀
    have hPw : P_last w = P_last v₀ := hconst w v₀
    have hfc : flip () () = symAdj (P_last v) (P_last w) := by
      simp [flip, c, hPv, hPw]
    rw [hfc] at hcond
    cases hs : symAdj (P_last v) (P_last w) <;> simp_all

lemma exists_step_flip {V : Type} [Fintype V] [Nonempty V]
    {G R_old R_new : SimpleGraph V} {P_old : V → V} {r k : ℕ} (v : V)
    (hunif : UniformUnresolved G R_old P_old)
    (hwidth : (P_old '' {w | Within R_new (2 * r) v w}).ncard ≤ k) :
    ∃ next : SimpleGraph V,
      IsFlip G next (k + 2 ^ k) ∧
      ∀ x y, Within R_new (2 * r) v x → next.Adj x y → R_old.Adj x y := by
  classical
  rcases exists_sym_defaultAdj hunif with ⟨symAdj, hsym, hdef⟩
  let Sset : Set V := P_old '' {w | Within R_new (2 * r) v w}
  let S : Finset V := Sset.toFinset
  have hScard : S.card ≤ k := by
    have hcoe : (S : Set V) = Sset := Set.coe_toFinset Sset
    rw [← Set.ncard_coe_finset S, hcoe]
    exact hwidth
  let α := S ⊕ (S → Bool)
  let f : V → α := fun x =>
    if hx : P_old x ∈ S then
      Sum.inl ⟨P_old x, hx⟩
    else
      Sum.inr (fun b => symAdj (P_old x) b.1)
  let flip : α → α → Bool := fun a b =>
    match a, b with
    | Sum.inl x, Sum.inl y => symAdj x.1 y.1
    | Sum.inl x, Sum.inr g => g x
    | Sum.inr g, Sum.inl y => g y
    | Sum.inr _, Sum.inr _ => false
  have hflip : ∀ a b, flip a b = flip b a := by
    intro a b
    cases a <;> cases b <;> simp [flip, hsym]
  have hcard : Fintype.card α ≤ k + 2 ^ k := by
    have hα : Fintype.card α = S.card + 2 ^ S.card := by
      simp [α]
    rw [hα]
    exact Nat.add_le_add hScard (Nat.pow_le_pow_right (by norm_num) hScard)
  refine ⟨flipGraph G f flip hflip, isFlip_flipGraph G f flip hflip hcard, ?_⟩
  intro x y hxv hadj
  by_contra hnr
  rcases hadj with ⟨hne, hcond⟩
  have hG := hdef x y hne hnr
  have hxS : P_old x ∈ S := by
    simp only [S, Set.mem_toFinset, Sset]
    exact ⟨x, hxv, rfl⟩
  have hflip_eq : flip (f x) (f y) = symAdj (P_old x) (P_old y) := by
    by_cases hyS : P_old y ∈ S
    · simp [f, flip, hxS, hyS]
    · simp [f, flip, hxS, hyS, hsym]
  rw [hflip_eq] at hcond
  cases hs : symAdj (P_old x) (P_old y) <;> simp_all

lemma descent_wins {V : Type} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r k t : ℕ}
    (P : Fin (t + 1) → V → V) (R : Fin (t + 1) → SimpleGraph V)
    (hR0 : R 0 = ⊥)
    (hunif : ∀ i, UniformUnresolved G (R i) (P i))
    (hstep : ∀ i : Fin t,
      R i.castSucc ≤ R i.succ ∧
      ∀ v, (P i.castSucc '' {w | Within (R i.succ) (2 * r) v w}).ncard ≤ k) :
    ∀ (j : ℕ) (hj : j ≤ t), 1 ≤ j →
      ∀ (previous : SimpleGraph V) (v : V),
        (∀ w, Within previous r v w → Within (R ⟨j, Nat.lt_succ_of_le hj⟩) r v w) →
        WinsIn G r (k + 2 ^ k) j previous v := by
  intro j
  induction j with
  | zero =>
    intro _ h1
    omega
  | succ m ih =>
    intro hj _ previous v hinv
    let i : Fin t := ⟨m, Nat.lt_of_succ_le hj⟩
    have hcast : i.castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ := rfl
    have hsucc : i.succ = ⟨m + 1, Nat.lt_succ_of_le hj⟩ := rfl
    rcases exists_step_flip (G := G) (R_old := R i.castSucc) (R_new := R i.succ)
        (P_old := P i.castSucc) v (hunif i.castSucc) ((hstep i).2 v) with
      ⟨next, hflip, hloc⟩
    refine ⟨next, hflip, ?_⟩
    intro w hvw
    have hvw_R : Within (R i.succ) r v w := by
      simpa [hsucc] using hinv w hvw
    cases m with
    | zero =>
      left
      intro z hadj
      have hvw2r : Within (R i.succ) (2 * r) v w := within_mono_radius (by omega) hvw_R
      have hbot : R i.castSucc = ⊥ := by
        have hi0 : i.castSucc = 0 := by ext; rfl
        rw [hi0, hR0]
      have h0 := hloc w z hvw2r hadj
      rw [hbot] at h0
      exact h0
    | succ m' =>
      right
      refine ih (Nat.le_of_succ_le hj) (Nat.succ_le_succ (Nat.zero_le m')) next w ?_
      have hlift := within_lift_local (hstep i).1 hloc hvw_R
      simpa [hcast] using hlift

lemma h1_proof : OMA.R_arxiv_2502_18065_R1.H1 := by
  intro n G r k hmw
  rcases hmw with ⟨t, P, R, hInj, hConst, hUnif, hStep⟩
  let V := Fin (n + 1)
  let R' : Fin (t + 1) → SimpleGraph V := fun j => if j = 0 then ⊥ else R j
  have hR'0 : R' 0 = ⊥ := by simp [R']
  have hR'succ : ∀ i : Fin t, R' i.succ = R i.succ := by
    intro i
    simp [R', Fin.succ_ne_zero]
  have hUnif' : ∀ j : Fin (t + 1), UniformUnresolved G (R' j) (P j) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simpa [R'] using uniformUnresolved_bot_of_injective (G := G) hInj
    · simpa [R', hj] using hUnif j
  have hStep' : ∀ i : Fin t,
      R' i.castSucc ≤ R' i.succ ∧
      ∀ v, (P i.castSucc '' {w | Within (R' i.succ) (2 * r) v w}).ncard ≤ k := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [hR'succ]
      by_cases hi : i.castSucc = 0
      · simp [R', hi]
      · simpa [R', hi] using (hStep i).1
    · intro v
      simpa [hR'succ] using (hStep i).2.2 v
  intro v₀
  refine ⟨t + 1, ?_⟩
  rcases exists_initial_flip (G := G) (R_last := R' (Fin.last t))
      (P_last := P (Fin.last t)) (k := k) hConst (hUnif' (Fin.last t)) with
    ⟨G₁, hflip₁, hle₁⟩
  refine ⟨G₁, hflip₁, ?_⟩
  intro w _
  cases t with
  | zero =>
    left
    intro z hadj
    have h0 := hle₁ hadj
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast, hR'0] at h0
    exact h0
  | succ t' =>
    right
    refine descent_wins P R' hR'0 hUnif' hStep' (t' + 1) le_rfl (Nat.succ_le_succ (Nat.zero_le t'))
      G₁ w ?_
    intro u hu
    have hlast : (⟨t' + 1, Nat.lt_succ_of_le (le_refl (t' + 1))⟩ : Fin (t' + 2)) =
        Fin.last (t' + 1) := rfl
    rw [hlast]
    exact within_mono_graph hle₁ hu

end OMA.P_arxiv_2502_18065_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_18065_R1.H1 :=
  OMA.P_arxiv_2502_18065_R1_H1.h1_proof
