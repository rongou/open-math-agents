import OMAStatements.S_arxiv_2611_20267

-- Problem: arxiv-2611.20267
-- Credit: @apullin
-- Counterexample in dimension three. The marker code follows Wang, arXiv:2612.00611, Section 4.
-- The square obstruction follows Bursics--Imolay-Kocsis--Lyons--Vidnyánszky, arXiv:2612.04544.

namespace OMA.Arxiv261120267

open OMA.S_arxiv_2611_20267

abbrev Array₂ := ℕ → ℕ → ℕ

def PlanarEq (x y : Array₂) : Prop :=
  ∃ a b c d : ℕ, ∀ i j : ℕ, x (i + a) (j + b) = y (i + c) (j + d)

-- The binary marker encoding is from Wang, arXiv:2612.00611, Section 4.
def marker (x : Array₂) (p q t : ℕ) : Bool :=
  if t < p then decide (x t q = p - t - 1) else decide (t = p)

def binaryCode (x : Array₂) (k : Fin 3 → ℕ) : Bool := marker x (k 0) (k 1) (k 2)

theorem measurable_binaryCode : Measurable binaryCode := by
  apply measurable_pi_lambda
  intro k
  unfold binaryCode marker
  split
  · rename_i h
    exact (measurable_of_countable (α := ℕ) (fun n => decide (n = k 0 - k 2 - 1))).comp
      ((measurable_pi_apply (k 1)).comp (measurable_pi_apply (k 2)))
  · exact measurable_const

theorem marker_diag (x : Array₂) (p q : ℕ) : marker x p q p = true := by
  simp [marker]

theorem marker_le {x : Array₂} {p q t : ℕ} (h : marker x p q t = true) : t ≤ p := by
  by_cases ht : t ≤ p
  · exact ht
  · have hp : p < t := by omega
    simp [marker, Nat.not_lt.mpr hp.le, hp.ne.symm] at h

theorem planarEq_binaryCode (x y : Array₂) :
    ShiftEquivalent (binaryCode x) (binaryCode y) ↔ PlanarEq x y := by
  constructor
  · rintro ⟨a, b, h⟩
    have h' (p q t : ℕ) :
        marker x (p + a 0) (q + a 1) (t + a 2) =
          marker y (p + b 0) (q + b 1) (t + b 2) := by
      simpa [binaryCode, Pi.add_apply] using h (![p, q, t] : Fin 3 → ℕ)
    let p := a 2 + b 2
    have h₁ : p + a 0 - a 2 + b 2 ≤ p + b 0 := by
      have he := h' p 0 (p + a 0 - a 2)
      have ha : p + a 0 - a 2 + a 2 = p + a 0 := by dsimp [p]; omega
      rw [ha, marker_diag] at he
      exact marker_le he.symm
    have h₂ : p + b 0 - b 2 + a 2 ≤ p + a 0 := by
      have he := h' p 0 (p + b 0 - b 2)
      have hb : p + b 0 - b 2 + b 2 = p + b 0 := by dsimp [p]; omega
      rw [hb, marker_diag] at he
      exact marker_le he
    have hab : a 0 + b 2 = b 0 + a 2 := by dsimp [p] at h₁ h₂; omega
    refine ⟨a 0 + b 0 + a 2, a 1, a 0 + b 0 + b 2, b 1, ?_⟩
    intro i j
    let t := i + (a 0 + b 0)
    let l := x (i + (a 0 + b 0 + a 2)) (j + a 1)
    let u := t + a 2 + l + 1 - a 0
    have hau : u + a 0 = t + a 2 + l + 1 := by dsimp [u, t]; omega
    have hbu : u + b 0 = t + b 2 + l + 1 := by omega
    have he := h' u j t
    rw [hau, hbu] at he
    have hx : x (t + a 2) (j + a 1) = l := by simp [t, l, Nat.add_assoc]
    have hy : y (t + b 2) (j + b 1) = l := by
      simpa [marker, show t + a 2 < t + a 2 + l + 1 by omega,
        show t + b 2 < t + b 2 + l + 1 by omega,
        show t + a 2 + l + 1 - (t + a 2) - 1 = l by omega,
        show t + b 2 + l + 1 - (t + b 2) - 1 = l by omega, hx, eq_comm] using he
    simpa [l, t, Nat.add_assoc] using hy.symm
  · rintro ⟨a, b, c, d, h⟩
    refine ⟨![a, b, a], ![c, d, c], ?_⟩
    intro k
    change marker x (k 0 + a) (k 1 + b) (k 2 + a) =
      marker y (k 0 + c) (k 1 + d) (k 2 + c)
    unfold marker
    by_cases ht : k 2 < k 0
    · rw [if_pos (by omega), if_pos (by omega), h (k 2) (k 1)]
      congr 2; omega
    · rw [if_neg (by omega), if_neg (by omega)]
      simp

end OMA.Arxiv261120267

namespace OMA.Arxiv261120267

open Set

abbrev InfNat := {L : Set ℕ // L.Infinite}

def Thin (P : Set ℕ → Prop) : Prop :=
  ∀ L : Set ℕ, L.Infinite → ∃ M : Set ℕ, M.Infinite ∧ M ⊆ L ∧ P M

theorem thin_finset {ι : Type*} {P : ι → Set ℕ → Prop}
    (hmono : ∀ i, Antitone (P i)) (hdense : ∀ i, Thin (P i)) (s : Finset ι) :
    Thin (fun L => ∀ i ∈ s, P i L) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun L hL => ⟨L, hL, Subset.rfl, by simp⟩
  | @insert i s hi ih =>
    intro L hL
    obtain ⟨M, hM, hML, hMs⟩ := ih L hL
    obtain ⟨N, hN, hNM, hNi⟩ := hdense i M hM
    refine ⟨N, hN, hNM.trans hML, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hNi
    · exact hmono j hNM (hMs _ hj)

def headSet (b : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Finset.range n).image b

def rest (b : ℕ → ℕ) (n : ℕ) : Set ℕ := b '' Ici n

theorem mem_prefix {b : ℕ → ℕ} {n j : ℕ} : j ∈ headSet b n ↔ ∃ m < n, b m = j := by
  simp [headSet, Finset.mem_image]

theorem mem_rest {b : ℕ → ℕ} {n j : ℕ} : j ∈ rest b n ↔ ∃ m ≥ n, b m = j := Iff.rfl

theorem infinite_rest {b : ℕ → ℕ} (hb : StrictMono b) (n : ℕ) : (rest b n).Infinite := by
  have H : Function.Injective (fun k : ℕ => b (n + k)) := fun i j h => by
    have := hb.injective h
    omega
  apply (infinite_range_of_injective H).mono
  rintro _ ⟨i, rfl⟩
  exact mem_rest.mpr ⟨n + i, by omega, rfl⟩

theorem rest_anti (b : ℕ → ℕ) : Antitone (rest b) :=
  fun _ _ h => image_mono (Ici_subset_Ici.mpr h)

-- The finite-head fusion used in the Galvin--Prikry argument.
theorem fuse (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n u, Antitone (P n u)) (hdense : ∀ n u, Thin (P n u))
    {L : Set ℕ} (hL : L.Infinite) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ range b ⊆ L ∧
      ∀ n u, u ⊆ headSet b n → P n u (rest b n) := by
  classical
  have step (n : ℕ) (s : Finset ℕ) (A : InfNat) :
      ∃ R : InfNat, R.1 ⊆ A.1 ∧ ∀ u ⊆ s, P n u R.1 := by
    obtain ⟨R, hR, hRA, hP⟩ := thin_finset (hmono n) (hdense n) s.powerset A.1 A.2
    exact ⟨⟨R, hR⟩, hRA, fun u hu => hP u (Finset.mem_powerset.mpr hu)⟩
  choose R hR hP using step
  let shrink (n : ℕ) (s : Finset ℕ × InfNat) := R n s.1 s.2
  let pick (n : ℕ) (s : Finset ℕ × InfNat) := (shrink n s).2.nonempty.choose
  have hp (n : ℕ) (s : Finset ℕ × InfNat) : pick n s ∈ (shrink n s).1 :=
    (shrink n s).2.nonempty.choose_spec
  let st : ℕ → Finset ℕ × InfNat :=
    Nat.rec (∅, ⟨L, hL⟩) fun n s =>
      (insert (pick n s) s.1,
        ⟨(shrink n s).1 \ Iic (pick n s), (shrink n s).2.sdiff (finite_le_nat _)⟩)
  let b (n : ℕ) := pick n (st n)
  have hsub (n : ℕ) : (st (n + 1)).2.1 ⊆ (shrink n (st n)).1 := sdiff_subset
  have hst : Antitone (fun n => (st n).2.1) :=
    antitone_nat_of_succ_le fun n => (hsub n).trans (hR n (st n).1 (st n).2)
  have hs (n : ℕ) : b n ∈ (st n).2.1 :=
    hR n (st n).1 (st n).2 (hp n (st n))
  have hpre (n : ℕ) : (st n).1 = headSet b n := by
    induction n with
    | zero => simp [st, headSet]
    | succ n ih =>
      change insert (b n) (st n).1 = headSet b (n + 1)
      simp [ih, headSet, Finset.range_add_one]
  refine ⟨b, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have hc : b (n + 1) ∈ (shrink n (st n)).1 \ Iic (b n) := hs (n + 1)
    exact lt_of_not_ge hc.2
  · rintro _ ⟨n, rfl⟩
    exact hst (Nat.zero_le n) (hs n)
  · intro n u hu
    apply hmono n u _ (hP n (st n).1 (st n).2 u (by rwa [hpre]))
    rintro _ ⟨m, hnm, rfl⟩
    rcases eq_or_lt_of_le (show n ≤ m from hnm) with rfl | hlt
    · exact hp _ _
    · exact hsub n (hst hlt (hs m))

def block (a : Finset ℕ) (L : Set ℕ) : Set InfNat :=
  {x | (↑a : Set ℕ) ⊆ x.1 ∧ x.1 ⊆ (↑a : Set ℕ) ∪ L}

theorem block_mono {a : Finset ℕ} {L M : Set ℕ} (h : L ⊆ M) :
    block a L ⊆ block a M := fun _ hx => ⟨hx.1, hx.2.trans (union_subset_union_right _ h)⟩

theorem block_split {b : ℕ → ℕ} {a : Finset ℕ} {x : InfNat} (n : ℕ)
    (hx : x ∈ block a (range b)) :
    ∃ u ⊆ headSet b n, x ∈ block (a ∪ u) (rest b n) := by
  classical
  let u := (headSet b n).filter (· ∈ x.1)
  refine ⟨u, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact union_subset hx.1 (fun _ hk => (Finset.mem_filter.mp hk).2)
  · intro k hk
    simp only [Finset.coe_union, mem_union, Finset.mem_coe]
    rcases hx.2 hk with ha | ⟨m, rfl⟩
    · exact Or.inl (Or.inl ha)
    · by_cases hm : m < n
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨mem_prefix.mpr ⟨m, hm, rfl⟩, hk⟩))
      · exact Or.inr ⟨m, Nat.le_of_not_lt hm, rfl⟩

end OMA.Arxiv261120267

namespace OMA.Arxiv261120267

open Set

theorem headSet_mono (b : ℕ → ℕ) : Monotone (headSet b) :=
  fun _ _ h _ hk => mem_prefix.mpr <| by
    obtain ⟨i, hi, rfl⟩ := mem_prefix.mp hk
    exact ⟨i, hi.trans_le h, rfl⟩

theorem rest_zero (b : ℕ → ℕ) : rest b 0 = range b := by simp [rest]

theorem not_mem_rest_of_mem_head {b : ℕ → ℕ} (hb : StrictMono b) {n k : ℕ}
    (h : k ∈ headSet b n) : k ∉ rest b n := by
  obtain ⟨i, hi, rfl⟩ := mem_prefix.mp h
  rintro ⟨j, hj, h⟩
  have := hb.injective h
  change n ≤ j at hj
  omega

def EllOpen (S : Set InfNat) : Prop :=
  ∀ x ∈ S, ∃ a : Finset ℕ, (↑a : Set ℕ) ⊆ x.1 ∧ block a x.1 ⊆ S

def Accept (S : Set InfNat) (a : Finset ℕ) (L : Set ℕ) : Prop := block a L ⊆ S

def Reject (S : Set InfNat) (a : Finset ℕ) (L : Set ℕ) : Prop :=
  ¬ ∃ M : Set ℕ, M.Infinite ∧ M ⊆ L ∧ Accept S a M

theorem accept_anti (S : Set InfNat) (a : Finset ℕ) : Antitone (Accept S a) :=
  fun _ _ h hS => (block_mono h).trans hS

theorem reject_anti (S : Set InfNat) (a : Finset ℕ) : Antitone (Reject S a) :=
  fun _ _ h hS ⟨M, hM, hML, hMS⟩ => hS ⟨M, hM, hML.trans h, hMS⟩

theorem decide_thin (S : Set InfNat) (a : Finset ℕ) :
    Thin (fun L => Accept S a L ∨ Reject S a L) := by
  intro L hL
  by_cases h : Reject S a L
  · exact ⟨L, hL, Subset.rfl, Or.inr h⟩
  · rw [Reject, not_not] at h
    obtain ⟨M, hM, hML, hMS⟩ := h
    exact ⟨M, hM, hML, Or.inl hMS⟩

theorem finite_accept_extensions {S : Set InfNat} {b : ℕ → ℕ} (hb : StrictMono b)
    {a : Finset ℕ} {N : ℕ} (hr : Reject S a (rest b N)) :
    {m | N ≤ m ∧ Accept S (insert (b m) a) (rest b (m + 1))}.Finite := by
  classical
  by_contra hinf
  let I := {m | N ≤ m ∧ Accept S (insert (b m) a) (rest b (m + 1))}
  have hI : I.Infinite := hinf
  apply hr
  refine ⟨b '' I, hI.image hb.injective.injOn, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact mem_rest.mpr ⟨m, hm.1, rfl⟩
  · intro x hx
    have hex : ∃ m, m ∈ I ∧ b m ∈ x.1 \ (↑a : Set ℕ) := by
      obtain ⟨k, hk, hka⟩ := x.2.exists_notMem_finset a
      rcases hx.2 hk with ha | ⟨m, hm, rfl⟩
      · exact (hka ha).elim
      · exact ⟨m, hm, hk, hka⟩
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    apply hm.1.2
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | ha
      · exact hm.2.1
      · exact hx.1 ha
    · intro k hk
      rcases hx.2 hk with ha | ⟨j, hj, rfl⟩
      · exact Or.inl (Finset.mem_insert_of_mem ha)
      · by_cases haj : b j ∈ a
        · exact Or.inl (Finset.mem_insert_of_mem haj)
        · have h := Nat.find_min' hex (show j ∈ I ∧ b j ∈ x.1 \ (↑a : Set ℕ) from ⟨hj, hk, haj⟩)
          rcases eq_or_lt_of_le h with he | hv
          · subst j
            exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr (mem_rest.mpr ⟨j, hv, rfl⟩)

structure RejectState (S : Set InfNat) (a : Finset ℕ) (b : ℕ → ℕ) where
  used : Finset ℕ
  cut : ℕ
  subset : used ⊆ headSet b cut
  rejects : ∀ u ⊆ used, Reject S (a ∪ u) (rest b cut)

theorem reject_extend {S : Set InfNat} {a : Finset ℕ} {b : ℕ → ℕ}
    (hb : StrictMono b)
    (hdec : ∀ n u, u ⊆ headSet b n →
      Accept S (a ∪ u) (rest b n) ∨ Reject S (a ∪ u) (rest b n))
    (s : RejectState S a b) :
    ∃ m : ℕ, s.cut ≤ m ∧ ∀ u ⊆ insert (b m) s.used,
      Reject S (a ∪ u) (rest b (m + 1)) := by
  classical
  let bad (v : Finset ℕ) := {m | s.cut ≤ m ∧ Accept S (insert (b m) (a ∪ v)) (rest b (m + 1))}
  have hd (v : {v : Finset ℕ // v ⊆ s.used}) : Thin (fun L => L ⊆ (bad v.1)ᶜ) :=
    fun L hL => ⟨L \ bad v.1, hL.sdiff (finite_accept_extensions hb (s.rejects _ v.2)),
      sdiff_subset, fun _ h => h.2⟩
  let V := s.used.powerset.attach
  have hg : ∀ (v : {v : Finset ℕ // v ∈ s.used.powerset}), Thin (fun L => L ⊆ (bad v.1)ᶜ) :=
    fun v => hd ⟨v.1, Finset.mem_powerset.mp v.2⟩
  have hI : (Ici s.cut).Infinite := by
    have h := infinite_rest (b := id) strictMono_id s.cut
    simpa [rest] using h
  have hmP (v : {v : Finset ℕ // v ∈ s.used.powerset}) :
      Antitone (fun L : Set ℕ => L ⊆ (bad v.1)ᶜ) := fun _ _ h h' => h.trans h'
  obtain ⟨M, hM, hMI, hMgood⟩ := thin_finset hmP hg V _ hI
  obtain ⟨m, hm⟩ := hM.nonempty
  have hmc : s.cut ≤ m := hMI hm
  refine ⟨m, hmc, ?_⟩
  intro u hu
  by_cases he : b m ∈ u
  · let v := u.erase (b m)
    have hv : v ⊆ s.used := by
      intro k hk
      exact (Finset.mem_insert.mp (hu (Finset.mem_of_mem_erase hk))).resolve_left
        (Finset.ne_of_mem_erase hk)
    have hvi : v ∈ s.used.powerset := Finset.mem_powerset.mpr hv
    have hmnot : m ∉ bad v := hMgood ⟨v, hvi⟩ (Finset.mem_attach _ _) hm
    have hu' : u ⊆ headSet b (m + 1) := by
      intro k hk
      rcases Finset.mem_insert.mp (hu hk) with rfl | hk
      · exact mem_prefix.mpr ⟨m, Nat.lt_succ_self _, rfl⟩
      · exact headSet_mono b (by omega) (s.subset hk)
    rcases hdec _ _ hu' with ha | hr
    · exfalso
      apply hmnot
      refine ⟨hmc, ?_⟩
      simpa only [← Finset.union_insert, show insert (b m) v = u from Finset.insert_erase he] using ha
    · exact hr
  · have hu' : u ⊆ s.used := fun k hk =>
      (Finset.mem_insert.mp (hu hk)).resolve_left fun heq => he (heq ▸ hk)
    exact reject_anti S _ (rest_anti b (by omega)) (s.rejects _ hu')

def Ramsey (S : Set InfNat) : Prop :=
  ∀ a : Finset ℕ, Thin (fun L => Accept S a L ∨ Accept Sᶜ a L)

theorem ellOpen_ramsey {S : Set InfNat} (ho : EllOpen S) : Ramsey S := by
  classical
  intro a L hL
  obtain ⟨b, hb, hbL, hdec⟩ := fuse
    (fun _ u M => Accept S (a ∪ u) M ∨ Reject S (a ∪ u) M)
    (fun _ u _ _ h H => H.imp (accept_anti S _ h) (reject_anti S _ h))
    (fun _ u => decide_thin S (a ∪ u)) hL
  have h0 := hdec 0 ∅ (Finset.empty_subset _)
  simp only [Finset.union_empty] at h0
  rcases h0 with hA | hR
  · exact ⟨range b, infinite_range_of_injective hb.injective, hbL,
      Or.inl (by simpa only [rest_zero] using hA)⟩
  have hn (s : RejectState S a b) :
      ∃ m : ℕ, s.cut ≤ m ∧ ∀ u ⊆ insert (b m) s.used,
        Reject S (a ∪ u) (rest b (m + 1)) := reject_extend hb hdec s
  choose m hm hmR using hn
  let next (s : RejectState S a b) : RejectState S a b :=
    ⟨insert (b (m s)) s.used, m s + 1, by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact mem_prefix.mpr ⟨m s, Nat.lt_succ_self _, rfl⟩
      · exact headSet_mono b (Nat.le_succ_of_le (hm s)) (s.subset hk),
      hmR s⟩
  let st : ℕ → RejectState S a b := Nat.rec
    ⟨∅, 0, Finset.empty_subset _, fun u hu => by simpa [Finset.subset_empty.mp hu] using hR⟩
    (fun _ s => next s)
  let c (n : ℕ) := b (m (st n))
  have hc : StrictMono c := strictMono_nat_of_lt_succ fun n =>
    hb (show m (st n) < m (st (n + 1)) from hm (st (n + 1)))
  have hcut : Monotone (fun n => (st n).cut) := monotone_nat_of_le_succ fun n =>
    Nat.le_succ_of_le (hm (st n))
  have hused (n : ℕ) : (st n).used = headSet c n := by
    induction n with
    | zero => simp [st, headSet]
    | succ n ih =>
      change insert (c n) (st n).used = headSet c (n + 1)
      simp [ih, headSet, Finset.range_add_one]
  refine ⟨range c, infinite_range_of_injective hc.injective, ?_, Or.inr ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hbL ⟨m (st n), rfl⟩
  · intro x hx hxS
    obtain ⟨v, hv, hfull⟩ := ho x hxS
    have hy : ∀ k ∈ v, ∃ i, k ∈ a ∨ k ∈ headSet c i := by
      intro k hk
      rcases hx.2 (hv hk) with ha | ⟨i, rfl⟩
      · exact ⟨0, Or.inl ha⟩
      · exact ⟨i+1, Or.inr (mem_prefix.mpr ⟨i, Nat.lt_succ_self _, rfl⟩)⟩
    choose I hI using hy
    let n := v.attach.sup (fun k => I k.1 k.2)
    obtain ⟨u, hu, hx'⟩ := block_split n hx
    have hv' : v ⊆ a ∪ u := by
      intro k hk
      rcases hx'.2 (hv hk) with H | H
      · exact H
      · rcases hI k hk with ha | hck
        · exact Finset.mem_union_left _ ha
        · have hh := headSet_mono c (show I k hk ≤ n from Finset.le_sup (f := fun j : {i // i ∈ v} =>
            I j.1 j.2) (Finset.mem_attach v ⟨k, hk⟩)) hck
          exact (not_mem_rest_of_mem_head hc hh H).elim
    apply (st n).rejects u (by rwa [hused])
    let D := x.1 \ (↑(a ∪ u) : Set ℕ)
    refine ⟨D, x.2.sdiff (Finset.finite_toSet _), ?_, ?_⟩
    · intro k hk
      rcases hx'.2 hk.1 with ha | ⟨i, hi, rfl⟩
      · exact (hk.2 ha).elim
      · exact mem_rest.mpr ⟨m (st i), (hcut (show n ≤ i from hi)).trans (hm (st i)), rfl⟩
    · intro y hy'
      apply hfull
      exact ⟨(show (↑v : Set ℕ) ⊆ ↑(a ∪ u) from hv').trans hy'.1,
        fun k hk => Or.inr <| (hy'.2 hk).elim (fun h => hx'.1 h) (fun h => h.1)⟩

end OMA.Arxiv261120267

namespace OMA.Arxiv261120267

open Set MeasurableSpace

-- Galvin--Prikry, Borel sets and Ramsey's theorem (1973), via completely Ramsey sets.
def RamseyNull (S : Set InfNat) : Prop := ∀ a, Thin (Accept Sᶜ a)

theorem null_iUnion {S : ℕ → Set InfNat} (h : ∀ n, RamseyNull (S n)) :
    RamseyNull (⋃ n, S n) := by
  intro a L hL
  obtain ⟨b, hb, hbL, hB⟩ := fuse (fun n u M => Accept (S n)ᶜ (a ∪ u) M)
    (fun n u => accept_anti (S n)ᶜ (a ∪ u)) (fun n u => h n (a ∪ u)) hL
  refine ⟨range b, infinite_range_of_injective hb.injective, hbL, ?_⟩
  intro x hx hx'
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
  obtain ⟨u, hu, hxu⟩ := block_split n hx
  exact hB n u hu hxu hn

def ellCore (S : Set InfNat) : Set InfNat :=
  {x | ∃ a L, x ∈ block a L ∧ Accept S a L}

theorem ellCore_sub (S : Set InfNat) : ellCore S ⊆ S :=
  fun _ ⟨_, _, hx, h⟩ => h hx

theorem ellOpen_ellCore (S : Set InfNat) : EllOpen (ellCore S) := by
  rintro x ⟨a, L, hx, hS⟩
  refine ⟨a, hx.1, fun y hy => ⟨a, L, ⟨hy.1, ?_⟩, hS⟩⟩
  exact hy.2.trans (union_subset (subset_union_left) hx.2)

theorem null_ellCore_diff {S : Set InfNat} (hS : Ramsey S) : RamseyNull (S \ ellCore S) := by
  intro a L hL
  obtain ⟨M, hM, hML, hMS | hMS⟩ := hS a L hL
  · exact ⟨M, hM, hML, fun x hx h => h.2 ⟨a, M, hx, hMS⟩⟩
  · exact ⟨M, hM, hML, fun x hx h => hMS hx h.1⟩

theorem ellOpen_iUnion {S : ℕ → Set InfNat} (h : ∀ n, EllOpen (S n)) :
    EllOpen (⋃ n, S n) := by
  intro x hx
  obtain ⟨n, hx⟩ := mem_iUnion.mp hx
  obtain ⟨a, ha, hsub⟩ := h n x hx
  exact ⟨a, ha, hsub.trans (subset_iUnion S n)⟩

theorem ramsey_iUnion {S : ℕ → Set InfNat} (hS : ∀ n, Ramsey (S n)) :
    Ramsey (⋃ n, S n) := by
  intro a L hL
  have ho := ellOpen_ramsey (ellOpen_iUnion fun n => ellOpen_ellCore (S n))
  obtain ⟨M, hM, hML, hcore | hcore⟩ := ho a L hL
  · refine ⟨M, hM, hML, Or.inl ?_⟩
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcore hx)
    exact mem_iUnion.mpr ⟨n, ellCore_sub _ hn⟩
  · obtain ⟨N, hN, hNM, hnull⟩ := null_iUnion (fun n => null_ellCore_diff (hS n)) a M hM
    refine ⟨N, hN, hNM.trans hML, Or.inr ?_⟩
    intro x hx hxU
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
    have hnc : x ∉ ellCore (S n) := fun h => hcore (block_mono hNM hx) (mem_iUnion.mpr ⟨n, h⟩)
    exact hnull hx (mem_iUnion.mpr ⟨n, hn, hnc⟩)

theorem ramsey_compl {S : Set InfNat} (hS : Ramsey S) : Ramsey Sᶜ := by
  intro a L hL
  obtain ⟨M, hM, hML, h | h⟩ := hS a L hL
  · exact ⟨M, hM, hML, Or.inr (by rwa [compl_compl])⟩
  · exact ⟨M, hM, hML, Or.inl h⟩

def query (k : ℕ) : Set InfNat := {x | k ∈ x.1}

instance instMeasurableInfNat : MeasurableSpace InfNat := generateFrom (range query)

theorem measurableSet_query (k : ℕ) : MeasurableSet (query k) :=
  measurableSet_generateFrom (mem_range_self k)

theorem measurable_infNat {α : Type*} [MeasurableSpace α] {f : α → InfNat}
    (h : ∀ k, MeasurableSet {x | k ∈ (f x).1}) : Measurable f :=
  measurable_generateFrom (by rintro _ ⟨k, rfl⟩; exact h k)

theorem measurable_ramsey {S : Set InfNat} (hS : MeasurableSet S) : Ramsey S := by
  induction S, hS using generateFrom_induction with
  | hC U hU _ =>
    obtain ⟨k, rfl⟩ := hU
    apply ellOpen_ramsey
    intro x hx
    exact ⟨{k}, (by simpa only [Finset.coe_singleton] using
      (singleton_subset_iff.mpr (show k ∈ x.1 from hx))), fun _ hy => hy.1 (Finset.mem_singleton_self k)⟩
  | empty => exact ellOpen_ramsey (by simp [EllOpen])
  | compl _ _ ih => exact ramsey_compl ih
  | iUnion _ _ ih => exact ramsey_iUnion ih

theorem ramsey_homogeneous {S : Set InfNat} (hS : MeasurableSet S) {L : Set ℕ} (hL : L.Infinite) :
    ∃ M : Set ℕ, M.Infinite ∧ M ⊆ L ∧
      ((∀ x : InfNat, x.1 ⊆ M → x ∈ S) ∨ (∀ x : InfNat, x.1 ⊆ M → x ∉ S)) := by
  obtain ⟨M, hM, hML, h | h⟩ := measurable_ramsey hS ∅ L hL
  · exact ⟨M, hM, hML, Or.inl (fun x hx => h ⟨by simp, by simpa using hx⟩)⟩
  · exact ⟨M, hM, hML, Or.inr (fun x hx => h ⟨by simp, by simpa using hx⟩)⟩

end OMA.Arxiv261120267

namespace OMA.Arxiv261120267

open Set

noncomputable section

theorem measurable_exists {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : ι → α → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∃ i, P i x} := by
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion h

theorem measurable_forall {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {P : ι → α → Prop} (h : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∀ i, P i x} := by
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter h

abbrev Cantor := ℕ → Bool

def bits (R : Set ℕ) : Cantor := by classical exact fun n => decide (n ∈ R)

def support (z : Cantor) : Set ℕ := {n | z n = true}

@[simp] theorem support_bits (R : Set ℕ) : support (bits R) = R := by
  classical
  ext n
  simp [support, bits]

@[simp] theorem bits_support (z : Cantor) : bits (support z) = z := by
  classical
  funext n
  cases h : z n <;> simp [bits, support, h]

def topInf : InfNat := ⟨univ, infinite_univ⟩

def thinEmbed (b : ℕ → ℕ) (hb : Function.Injective b) (x : InfNat) : InfNat :=
  ⟨b '' x.1, x.2.image hb.injOn⟩

theorem measurable_thinEmbed (b : ℕ → ℕ) (hb : Function.Injective b) :
    Measurable (thinEmbed b hb) := by
  apply measurable_infNat
  intro k
  change MeasurableSet {x : InfNat | ∃ n, n ∈ x.1 ∧ b n = k}
  exact measurable_exists fun n => (measurableSet_query n).inter (MeasurableSet.const _)

theorem thinEmbed_range (b : ℕ → ℕ) (hb : Function.Injective b) {x : InfNat}
    (hx : x.1 ⊆ range b) : ∃ z, thinEmbed b hb z = x := by
  have h : b '' (b ⁻¹' x.1) = x.1 := image_preimage_eq_of_subset hx
  have hi : (b ⁻¹' x.1).Infinite := fun hf => x.2 (h ▸ hf.image b)
  exact ⟨⟨b ⁻¹' x.1, hi⟩, Subtype.ext h⟩

def supportedInf (z : Cantor) : InfNat := by
  classical
  exact if h : (support z).Infinite then ⟨support z, h⟩ else topInf

theorem measurable_supportedInf : Measurable supportedInf := by
  classical
  have h : MeasurableSet {z : Cantor | (support z).Infinite} := by
    have he : {z : Cantor | (support z).Infinite} = {z | ∀ n : ℕ, ∃ m : ℕ, m > n ∧ z m = true} := by
      ext z
      constructor
      · intro hi n
        obtain ⟨m, hm, hn⟩ := hi.exists_gt n
        exact ⟨m, hn, hm⟩
      · intro hq hfin
        obtain ⟨n, hn⟩ := hfin.bddAbove
        obtain ⟨m, hm, hz⟩ := hq n
        exact (not_lt_of_ge (hn hz)) hm
    rw [he]
    exact measurable_forall fun n => measurable_exists fun m =>
      (MeasurableSet.const (m > n)).inter
        (measurableSet_eq_fun (measurable_pi_apply m) measurable_const)
  have hm : Measurable (fun z : {w : Cantor | (support w).Infinite} =>
      (⟨support z.1, z.2⟩ : InfNat)) := by
    apply measurable_infNat
    intro k
    exact (measurableSet_eq_fun (measurable_pi_apply k) measurable_const).preimage measurable_subtype_coe
  exact Measurable.dite hm (measurable_const (a := topInf)) h

def finHead (b : ℕ → ℕ) {n : ℕ} (z : Fin n → Bool) : Finset ℕ :=
  (Finset.univ.filter fun i => z i = true).image fun i => b i.1

def completeHead (b : ℕ → ℕ) (hb : StrictMono b) {n : ℕ} (z : Fin n → Bool) : InfNat :=
  ⟨(↑(finHead b z) : Set ℕ) ∪ rest b n, (infinite_rest hb n).mono subset_union_right⟩

-- Louveau--Simpson finite-bit dependence, by the preceding fusion argument.
theorem ramsey_extend (f : InfNat → Cantor) (hf : Measurable f)
    {L : Set ℕ} (hL : L.Infinite) :
    ∃ (b : ℕ → ℕ) (hb : StrictMono b), range b ⊆ L ∧
      ∃ g : Cantor → Cantor, Continuous g ∧
        ∀ z : InfNat, g (bits z.1) = f (thinEmbed b hb.injective z) := by
  let U (n : ℕ) := {x : InfNat | f x n = true}
  have hU (n) : MeasurableSet (U n) :=
    measurableSet_eq_fun ((measurable_pi_apply n).comp hf) measurable_const
  obtain ⟨b, hb, hbL, hhom⟩ := fuse
    (fun n u M => Accept (U n) u M ∨ Accept (U n)ᶜ u M)
    (fun n u _ _ h K => K.imp (accept_anti _ _ h) (accept_anti _ _ h))
    (fun n u => measurable_ramsey (hU n) u) hL
  let g (z : Cantor) (n : ℕ) := f (completeHead b hb (fun i : Fin n => z i.1)) n
  refine ⟨b, hb, hbL, g, ?_, ?_⟩
  · apply continuous_pi
    intro n
    have hcont : Continuous (fun w : Fin n → Bool => f (completeHead b hb w) n) :=
      continuous_of_discreteTopology
    exact hcont.comp (continuous_pi fun i : Fin n => continuous_apply i.1)
  · intro z
    funext n
    let w : Fin n → Bool := fun i => bits z.1 i.1
    let u := finHead b w
    have hu : u ⊆ headSet b n := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact mem_prefix.mpr ⟨i.1, i.2, rfl⟩
    have hx : thinEmbed b hb.injective z ∈ block u (rest b n) := by
      constructor
      · intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        exact ⟨i, show i.1 ∈ z.1 from (support_bits z.1 ▸ (Finset.mem_filter.mp hi).2), rfl⟩
      · rintro k ⟨i, hi, rfl⟩
        by_cases h : i < n
        · exact Or.inl (Finset.mem_image.mpr ⟨⟨i, h⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by classical simpa [w, bits] using hi⟩, rfl⟩)
        · exact Or.inr (mem_rest.mpr ⟨i, Nat.le_of_not_lt h, rfl⟩)
    have hc : completeHead b hb w ∈ block u (rest b n) := ⟨subset_union_left, Subset.rfl⟩
    rcases hhom n u hu with h | h
    · exact (h hc).trans (h hx).symm
    · have he (v : InfNat) (hv : v ∈ block u (rest b n)) : f v n = false :=
        Bool.eq_false_of_not_eq_true (h hv)
      exact (he _ hc).trans (he _ hx).symm

end

end OMA.Arxiv261120267

namespace OMA.Arxiv261120267

open Set

theorem compact_selector {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (F : Cantor → Y) (hF : Continuous F) :
    ∃ sel : Y → Cantor, Measurable sel ∧ ∀ y ∈ range F, F (sel y) = y := by
  classical
  let H := cantorSetHomeomorphNatToBool
  let e (c : Cantor) : ℝ := (H.symm c).1
  have he : Continuous e := continuous_subtype_val.comp H.symm.continuous
  let z₀ : Cantor := fun _ => false
  have hs (y : Y) : ∃ z : Cantor,
      (y ∈ range F → F z = y ∧ ∀ w, F w = y → e z ≤ e w) ∧
      (y ∉ range F → z = z₀) := by
    by_cases hy : y ∈ range F
    · have hc : IsCompact (F ⁻¹' {y}) := (isClosed_singleton.preimage hF).isCompact
      obtain ⟨z, hz, hzmin⟩ := hc.exists_isMinOn hy he.continuousOn
      exact ⟨z, fun _ => ⟨hz, fun w hw => hzmin hw⟩, fun hh => (hh hy).elim⟩
    · exact ⟨z₀, fun hh => (hy hh).elim, fun _ => rfl⟩
  choose sel hsel hd using hs
  refine ⟨sel, ?_, fun y hy => (hsel y hy).1⟩
  have hreal : Measurable (fun y => e (sel y)) := by
    apply measurable_of_Iic
    intro r
    have hclosed : IsClosed {c : Cantor | e c ≤ r} := isClosed_le he continuous_const
    have hsub : MeasurableSet (F '' {c : Cantor | e c ≤ r}) :=
      (hclosed.isCompact.image hF).isClosed.measurableSet
    have hrange : MeasurableSet (range F) :=
      (isCompact_range hF).isClosed.measurableSet
    have hEq : (fun y => e (sel y)) ⁻¹' Iic r =
        F '' {c : Cantor | e c ≤ r} ∪ {y | y ∉ range F ∧ e z₀ ≤ r} := by
      ext y
      by_cases hy : y ∈ range F
      · constructor
        · intro hh
          exact Or.inl ⟨sel y, hh, (hsel y hy).1⟩
        · rintro (⟨w, hw, hwy⟩ | ⟨hn, _⟩)
          · exact ((hsel y hy).2 w hwy).trans hw
          · exact (hn hy).elim
      · constructor
        · intro hh
          exact Or.inr ⟨hy, by rw [← hd y hy]; exact hh⟩
        · rintro (⟨w, _, rfl⟩ | ⟨_, hz⟩)
          · exact (hy (mem_range_self _)).elim
          · change e (sel y) ≤ r
            rwa [hd y hy]
    rw [hEq]
    exact hsub.union (hrange.compl.inter (MeasurableSet.const _))
  have hm : Measurable (fun y => H.symm (sel y)) := hreal.subtype_mk
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using H.continuous.measurable.comp hm

theorem countable_finite_support : {z : Cantor | (support z).Finite}.Countable := by
  apply (countable_range (fun v : Finset ℕ => bits (↑v : Set ℕ))).mono
  intro z hz
  exact ⟨hz.toFinset, by simp⟩

-- Compact uniformization with a countable modification, as in
-- Bursics--Imolay-Kocsis--Lyons--Vidnyánszky, arXiv:2612.04544, Lemma 2.8.
theorem section_on_cube {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSingletonClass Y] (b : ℕ → ℕ)
    (hb : Function.Injective b) (F : Cantor → Y) (hF : Continuous F)
    (k : InfNat → Y) (hk : ∀ z : InfNat, F (bits z.1) = k (thinEmbed b hb z)) :
    ∃ sel : Y → InfNat, Measurable sel ∧
      (∀ y, (sel y).1 ⊆ range b) ∧ ∀ x : InfNat, x.1 ⊆ range b → k (sel (k x)) = k x := by
  classical
  obtain ⟨s, hs, hspec⟩ := compact_selector F hF
  let bad := F '' {z : Cantor | (support z).Finite}
  have hbad : bad.Countable := countable_finite_support.image F
  have hex (y : Y) :
      ∃ z : InfNat, (∃ w : InfNat, F (bits w.1) = y) → F (bits z.1) = y := by
    by_cases hy : ∃ w : InfNat, F (bits w.1) = y
    · obtain ⟨w, hw⟩ := hy
      exact ⟨w, fun _ => hw⟩
    · exact ⟨topInf, fun h => (hy h).elim⟩
  choose t ht using hex
  let r (y : Y) : InfNat := if y ∈ bad then t y else supportedInf (s y)
  have hr : Measurable r := by
    apply measurable_of_measurable_on_compl_countable bad hbad
    have hh := measurable_supportedInf.comp (hs.comp (measurable_subtype_coe (p := (· ∈ badᶜ))))
    convert hh using 1
    funext y
    exact if_neg y.2
  refine ⟨thinEmbed b hb ∘ r, (measurable_thinEmbed b hb).comp hr,
    fun y _ ⟨i, _, hi⟩ => ⟨i, hi⟩, ?_⟩
  intro x hx
  obtain ⟨z, rfl⟩ := thinEmbed_range b hb hx
  let y := k (thinEmbed b hb z)
  have hy : F (bits z.1) = y := hk z
  change k (thinEmbed b hb (r y)) = y
  rw [← hk]
  by_cases hv : y ∈ bad
  · simpa only [r, if_pos hv] using ht y ⟨z, hy⟩
  · have hsy := hspec y ⟨bits z.1, hy⟩
    have hi : (support (s y)).Infinite := fun hf => hv ⟨s y, hf, hsy⟩
    simpa only [r, if_neg hv, supportedInf, dif_pos hi, bits_support] using hsy

abbrev TailCode := ℕ → Cantor

def tailMap {X : Type*} (f : X → TailCode) (n : ℕ) (x : X) : TailCode :=
  fun i => f x (n + i)

theorem measurable_tailMap {X : Type*} [MeasurableSpace X] {f : X → TailCode}
    (hf : Measurable f) (n : ℕ) : Measurable (tailMap f n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply (n + i)).comp hf

theorem tail_selectors (f : InfNat → TailCode) (hf : Measurable f) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∃ r : ℕ → InfNat → InfNat,
      (∀ n, Measurable (r n)) ∧
      (∀ n x, (r n x).1 ⊆ range b) ∧
      (∀ n x, x.1 ⊆ range b → tailMap f n (r n x) = tailMap f n x) ∧
      ∀ n x y, tailMap f n x = tailMap f n y → r n x = r n y := by
  let H := cantorSpaceHomeomorphNatToCantorSpace
  obtain ⟨b, hb, _, F, hF, hspec⟩ :=
    ramsey_extend (H.symm ∘ f) (H.symm.continuous.measurable.comp hf) (L := univ) infinite_univ
  have h (n : ℕ) : ∃ S : TailCode → InfNat, Measurable S ∧
      (∀ y, (S y).1 ⊆ range b) ∧
      ∀ x : InfNat, x.1 ⊆ range b → tailMap f n (S (tailMap f n x)) = tailMap f n x := by
    apply section_on_cube b hb.injective
      (fun z k => H (F z) (n + k)) (continuous_pi fun k =>
        (continuous_apply (n + k)).comp (H.continuous.comp hF)) (tailMap f n)
    intro z
    simp only [hspec z, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl
  choose S hS hSB htail using h
  exact ⟨b, hb, fun n x => S n (tailMap f n x),
    fun n => (hS n).comp (measurable_tailMap hf n),
    fun n x => hSB n _, htail, fun n x y h => congrArg (S n) h⟩

end OMA.Arxiv261120267

namespace OMA.Arxiv261120267

open Set Function
open OMA.S_arxiv_2611_20267

noncomputable section

def enum (x : InfNat) : ℕ → ℕ := Nat.nth (· ∈ x.1)

theorem enum_strict (x : InfNat) : StrictMono (enum x) := Nat.nth_strictMono x.2

theorem range_enum (x : InfNat) : range (enum x) = x.1 := Nat.range_nth_of_infinite x.2

theorem enum_mem (x : InfNat) (n : ℕ) : enum x n ∈ x.1 := Nat.nth_mem_of_infinite x.2 n

theorem enum_injective : Injective enum := by
  intro x y h
  exact Subtype.ext ((range_enum x).symm.trans (h ▸ range_enum y))

def rank (x : InfNat) (k : ℕ) : ℕ := by classical exact Nat.count (· ∈ x.1) k

theorem measurable_rank (k : ℕ) : Measurable (fun x => rank x k) := by
  classical
  induction k with
  | zero => simp [rank, measurable_const]
  | succ k ih =>
    simp only [rank, Nat.count_succ] at *
    exact ih.add (Measurable.ite (measurableSet_query k) measurable_const measurable_const)

theorem measurable_enum_apply (n : ℕ) : Measurable fun x : InfNat => enum x n := by
  classical
  apply measurable_to_countable'
  intro k
  have he : {x : InfNat | enum x n = k} = {x | k ∈ x.1 ∧ rank x k = n} := by
    ext x
    constructor
    · intro h
      change enum x n = k at h
      subst k
      refine ⟨enum_mem x n, ?_⟩
      change Nat.count (fun k => k ∈ x.1) (enum x n) = n
      exact Nat.count_nth_of_infinite (p := fun k => k ∈ x.1) x.2 n
    · rintro ⟨hk, hr⟩
      change enum x n = k
      change (Nat.count (· ∈ x.1) k) = n at hr
      rw [← hr]
      exact Nat.nth_count hk
  change MeasurableSet {x : InfNat | enum x n = k}
  rw [he]
  exact (measurableSet_query k).inter (measurableSet_eq_fun (measurable_rank k) measurable_const)

def incRange (u : ℕ → ℕ) (hu : StrictMono u) : InfNat :=
  ⟨range u, infinite_range_of_injective hu.injective⟩

theorem enum_incRange (u : ℕ → ℕ) (hu : StrictMono u) : enum (incRange u hu) = u :=
  ((enum_strict _).range_inj hu).mp (range_enum _)

theorem measurable_incRange {X : Type*} [MeasurableSpace X] {u : X → ℕ → ℕ}
    (hu : ∀ x, StrictMono (u x)) (hm : ∀ n, Measurable (fun x => u x n)) :
    Measurable fun x => incRange (u x) (hu x) := by
  apply measurable_infNat
  intro k
  change MeasurableSet {x | ∃ n, u x n = k}
  exact measurable_exists fun n => measurableSet_eq_fun (hm n) measurable_const

-- Two commuting internal maps from Bursics--Imolay-Kocsis--Lyons--Vidnyánszky,
-- arXiv:2612.04544, Example 3.3. We add one to the accelerated index.
def step (x : InfNat) : InfNat :=
  incRange (fun n => enum x (n+1)) (fun _ _ h => enum_strict x (Nat.add_lt_add_right h 1))

theorem accel_index_strict (x : InfNat) : StrictMono fun n : ℕ => n + enum x n + 1 := by
  intro m n h
  have h' := enum_strict x h
  change m + enum x m + 1 < n + enum x n + 1
  omega

def accel (x : InfNat) : InfNat :=
  incRange (fun n => enum x (n + enum x n + 1)) ((enum_strict x).comp (accel_index_strict x))

@[simp] theorem enum_step (x : InfNat) (n : ℕ) : enum (step x) n = enum x (n+1) :=
  congrFun (enum_incRange _ _) n

@[simp] theorem enum_accel (x : InfNat) (n : ℕ) :
    enum (accel x) n = enum x (n + enum x n + 1) :=
  congrFun (enum_incRange _ _) n

theorem step_sub (x : InfNat) : (step x).1 ⊆ x.1 := by
  rintro _ ⟨n, rfl⟩
  exact enum_mem x (n+1)

theorem accel_sub (x : InfNat) : (accel x).1 ⊆ x.1 := by
  rintro _ ⟨n, rfl⟩
  exact enum_mem x _

theorem measurable_step : Measurable step :=
  measurable_incRange _ fun n => measurable_enum_apply (n+1)

theorem measurable_accel : Measurable accel := by
  apply measurable_incRange
  intro n
  exact measurable_to_countable' (fun k => by
    change MeasurableSet {x : InfNat | enum x (n + enum x n + 1) = k}
    have he : {x : InfNat | enum x (n + enum x n + 1) = k} =
        {x | ∃ m : ℕ, enum x n = m ∧ enum x (n+m+1) = k} := by
      ext x
      simp
    rw [he]
    exact measurable_exists fun m => (measurableSet_eq_fun (measurable_enum_apply n) measurable_const).inter
      (measurableSet_eq_fun (measurable_enum_apply (n+m+1)) measurable_const))

theorem step_accel : Function.Commute step accel := by
  intro x
  apply enum_injective
  funext n
  simp only [enum_step, enum_accel]
  congr 1
  omega

theorem enum_step_iterate (a : ℕ) (x : InfNat) (n : ℕ) :
    enum (step^[a] x) n = enum x (n+a) := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [iterate_succ_apply', enum_step, ih]
    congr 1
    omega

theorem orbit_strict_second (x : InfNat) {a b c d : ℕ} (hbd : b < d) :
    step^[a] (accel^[b] x) ≠ step^[c] (accel^[d] x) := by
  intro he
  let z := accel^[b] x
  have hz : accel^[d] x = accel^[d-b] z := by rw [← iterate_add_apply, Nat.sub_add_cancel hbd.le]
  have hmono : Monotone (fun j => enum (accel^[j] z) (a+c)) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [iterate_succ_apply', enum_accel]
    exact (enum_strict _).monotone (by omega)
  have hle : enum (accel z) (a+c) ≤ enum (accel^[d] x) (a+c) := by
    rw [hz]
    simpa using hmono (show 1 ≤ d - b by omega)
  have hlt : enum z (a+a) < enum (accel z) (a+c) := by
    rw [enum_accel]
    have hg : a+c ≤ enum z (a+c) := (enum_strict z).le_apply
    exact enum_strict z (by omega)
  have h := congrArg (fun y => enum y a) he
  simp only [enum_step_iterate] at h
  exact (not_lt_of_ge h.ge) (hlt.trans_le hle)

def orbit (x : InfNat) (a b : ℕ) := step^[a] (accel^[b] x)

theorem orbit_free {x : InfNat} {a b c d : ℕ} (h : orbit x a b = orbit x c d) :
    a = c ∧ b = d := by
  have hbd : b = d := le_antisymm (le_of_not_gt (fun hlt => orbit_strict_second x hlt h.symm))
    (le_of_not_gt (fun hlt => orbit_strict_second x hlt h))
  subst d
  have h0 := congrArg (fun y => enum y 0) h
  simp only [orbit, enum_step_iterate, zero_add] at h0
  exact ⟨(enum_strict _).injective h0, rfl⟩

theorem orbit_add (x : InfNat) (a b c d : ℕ) :
    orbit (orbit x a b) c d = orbit x (a+c) (b+d) := by
  unfold orbit
  rw [← (step_accel.iterate_iterate a d) (accel^[b] x), ← iterate_add_apply, ← iterate_add_apply]
  simp only [Nat.add_comm]

theorem measurable_iteration {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) (n : ℕ) : Measurable f^[n] := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => rw [iterate_succ']; exact hf.comp ih

theorem measurable_orbit (a b : ℕ) : Measurable (fun x => orbit x a b) :=
  (measurable_iteration measurable_step a).comp (measurable_iteration measurable_accel b)

def arrayOf (x : InfNat) (i j : ℕ) : ℕ := enum (accel^[j] x) i

theorem arrayOf_inj : Injective arrayOf := by
  intro x y h
  apply enum_injective
  funext i
  exact congrFun (congrFun h i) 0

theorem measurable_arrayOf : Measurable arrayOf := by
  apply measurable_pi_lambda
  intro i
  exact measurable_pi_lambda _ fun j =>
    (measurable_enum_apply i).comp (measurable_iteration measurable_accel j)

theorem arrayOf_orbit (x : InfNat) (a b i j : ℕ) :
    arrayOf (orbit x a b) i j = arrayOf x (i+a) (j+b) := by
  unfold arrayOf orbit
  rw [← (step_accel.iterate_iterate a j) (accel^[b] x), ← iterate_add_apply, enum_step_iterate]

def Witness (x y : InfNat) (w : ℕ × ℕ × ℕ × ℕ) : Prop :=
  orbit x w.1 w.2.1 = orbit y w.2.2.1 w.2.2.2

def Related (x y : InfNat) : Prop := ∃ w, Witness x y w

theorem planar_arrayOf (x y : InfNat) : PlanarEq (arrayOf x) (arrayOf y) ↔ Related x y := by
  constructor
  · rintro ⟨a,b,c,d,h⟩
    refine ⟨(a,b,c,d), arrayOf_inj ?_⟩
    funext i j
    simpa only [arrayOf_orbit] using h i j
  · rintro ⟨⟨a,b,c,d⟩, h⟩
    exact ⟨a,b,c,d, fun i j => by
      simpa only [arrayOf_orbit] using congrArg (fun z => arrayOf z i j) h⟩

end

end OMA.Arxiv261120267

namespace OMA.Arxiv261120267

open Set Function

noncomputable section

abbrev Crop := ℕ × ℕ × ℕ × ℕ
abbrev Bit := ZMod 2

local instance : MeasurableSpace Bit := ⊤
local instance : MeasurableSingletonClass Bit := ⟨fun _ => trivial⟩
local instance : MeasurableAdd₂ Bit := ⟨measurable_of_countable _⟩
local instance : MeasurableMul₂ Bit := ⟨measurable_of_countable _⟩

def displacement (w : Crop) : Bit × Bit :=
  ((w.1 : Bit) - w.2.2.1, (w.2.1 : Bit) - w.2.2.2)

theorem displacement_unique {x y : InfNat} {u v : Crop}
    (hu : Witness x y u) (hv : Witness x y v) : displacement u = displacement v := by
  rcases u with ⟨a,b,c,d⟩
  rcases v with ⟨a',b',c',d'⟩
  change orbit x a b = orbit y c d at hu
  change orbit x a' b' = orbit y c' d' at hv
  have H1 : orbit x (a+c') (b+d') = orbit y (c+c') (d+d') := by
    simpa only [orbit_add] using congrArg (fun z => orbit z c' d') hu
  have H2 : orbit x (a'+c) (b'+d) = orbit y (c'+c) (d'+d) := by
    simpa only [orbit_add] using congrArg (fun z => orbit z c d) hv
  rw [Nat.add_comm c' c, Nat.add_comm d' d] at H2
  obtain ⟨h₁, h₂⟩ := orbit_free (H1.trans H2.symm)
  have h₁' : (a : Bit) + c' = (a' : Bit) + c := by
    simpa only [Nat.cast_add] using congrArg (fun k : ℕ => (k : Bit)) h₁
  have h₂' : (b : Bit) + d' = (b' : Bit) + d := by
    simpa only [Nat.cast_add] using congrArg (fun k : ℕ => (k : Bit)) h₂
  apply Prod.ext
  · change (a : Bit) - c = (a' : Bit) - c'
    linear_combination h₁'
  · change (b : Bit) - d = (b' : Bit) - d'
    linear_combination h₂'

def delta (x y : InfNat) : Bit × Bit := by
  classical
  exact if h : Related x y then displacement h.choose else 0

theorem delta_of_witness {x y : InfNat} {w : Crop} (h : Witness x y w) :
    delta x y = displacement w := by
  have hr : Related x y := ⟨w, h⟩
  rw [delta, dif_pos hr]
  exact displacement_unique hr.choose_spec h

theorem measurableSet_witness (w : Crop) : MeasurableSet {p : InfNat × InfNat | Witness p.1 p.2 w} := by
  have he : {p : InfNat × InfNat | Witness p.1 p.2 w} =
      {p | ∀ n, enum (orbit p.1 w.1 w.2.1) n = enum (orbit p.2 w.2.2.1 w.2.2.2) n} := by
    ext p
    exact ⟨fun h n => congrArg (fun z => enum z n) h, fun h => enum_injective (funext h)⟩
  rw [he]
  exact measurable_forall fun n => measurableSet_eq_fun
    ((measurable_enum_apply n).comp ((measurable_orbit _ _).comp measurable_fst))
    ((measurable_enum_apply n).comp ((measurable_orbit _ _).comp measurable_snd))

theorem measurable_delta : Measurable (fun p : InfNat × InfNat => delta p.1 p.2) := by
  classical
  apply measurable_to_countable'
  intro v
  change MeasurableSet {p : InfNat × InfNat | delta p.1 p.2 = v}
  have H : {p : InfNat × InfNat | delta p.1 p.2 = v} =
      {p | ∃ w, Witness p.1 p.2 w ∧ displacement w = v} ∪
      {p | ¬ Related p.1 p.2 ∧ (0 : Bit × Bit) = v} := by
    ext p
    by_cases hr : Related p.1 p.2
    · change delta p.1 p.2 = v ↔ _
      constructor
      · intro hv
        exact Or.inl ⟨hr.choose, hr.choose_spec, (delta_of_witness hr.choose_spec).symm.trans hv⟩
      · rintro (⟨w, hw, he⟩ | ⟨hn, _⟩)
        · exact (delta_of_witness hw).trans he
        · exact (hn hr).elim
    · have h : delta p.1 p.2 = 0 := by rw [delta, dif_neg hr]
      change delta p.1 p.2 = v ↔ _
      rw [h]
      constructor
      · exact fun hv => Or.inr ⟨hr, hv⟩
      · rintro (⟨w, hw, _⟩ | ⟨_, he⟩)
        · exact (hr ⟨w, hw⟩).elim
        · exact he
  rw [H]
  exact (measurable_exists fun w => (measurableSet_witness w).inter (MeasurableSet.const _)).union
    ((measurable_exists measurableSet_witness).compl.inter (MeasurableSet.const _))

theorem delta_add {x y z : InfNat} (hxy : Related x y) (hyz : Related y z) :
    delta x z = delta x y + delta y z := by
  obtain ⟨⟨a,b,c,d⟩, h₁⟩ := hxy
  obtain ⟨⟨e,f,g,h⟩, h₂⟩ := hyz
  change orbit x a b = orbit y c d at h₁
  change orbit y e f = orbit z g h at h₂
  have h₃ : Witness x z (a+e,b+f,g+c,h+d) := by
    change orbit x (a+e) (b+f) = orbit z (g+c) (h+d)
    calc
      _ = orbit y (c+e) (d+f) := by
        simpa only [orbit_add] using congrArg (fun q => orbit q e f) h₁
      _ = orbit y (e+c) (f+d) := by rw [Nat.add_comm c, Nat.add_comm d]
      _ = _ := by
        simpa only [orbit_add] using congrArg (fun q => orbit q c d) h₂
  have H₁ := delta_of_witness (w := (a,b,c,d)) h₁
  have H₂ := delta_of_witness (w := (e,f,g,h)) h₂
  rw [delta_of_witness h₃, H₁, H₂]
  apply Prod.ext <;> simp only [displacement, Prod.fst_add, Prod.snd_add, Nat.cast_add] <;> ring

theorem witness_step (x : InfNat) : Witness x (step x) (1,0,0,0) := by
  simp [Witness, orbit]

theorem witness_accel (x : InfNat) : Witness x (accel x) (0,1,0,0) := by
  simp [Witness, orbit]

theorem tailMap_mono {X : Type*} {f : X → TailCode} {x y : X} {n m : ℕ} (h : n ≤ m)
    (he : tailMap f n x = tailMap f n y) : tailMap f m x = tailMap f m y := by
  funext k
  have hn : n + (m - n + k) = m + k := by omega
  simpa only [tailMap, hn] using congrFun he (m - n + k)

theorem measurable_switch {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {j : X → ℕ} (hj : Measurable j) {F : ℕ → X → Y} (hF : ∀ n, Measurable (F n)) :
    Measurable fun x => F (j x) x := by
  intro U hU
  have he : (fun x => F (j x) x) ⁻¹' U = {x | ∃ n, j x = n ∧ F n x ∈ U} := by
    ext x
    constructor
    · exact fun h => ⟨j x, rfl, h⟩
    · rintro ⟨n, hn, hx⟩
      change F (j x) x ∈ U
      rwa [hn]
  rw [he]
  exact measurable_exists fun n => (measurableSet_eq_fun hj measurable_const).inter (hU.preimage (hF n))

theorem add_vertex_terms (a b c u v w : Bit) :
    (a+(u+v))+(b+(v+w))+(c+(u+w)) = a+b+c := by
  calc
    _ = a+b+c + (u+u) + (v+v) + (w+w) := by ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

def curvature (x y z : InfNat) : Bit := (delta x y).1 * (delta y z).2

-- The degree-two cocycle argument of Bursics--Imolay-Kocsis--Lyons--Vidnyánszky,
-- arXiv:2612.04544, Proposition 4.11 and Theorem 4.12, specialized to two maps.
theorem edge_labels_of_tail (f : InfNat → TailCode) (hf : Measurable f)
    (hred : ∀ x y, Related x y ↔ OMA.S_arxiv_2611_20267.TailEquivalent (f x) (f y)) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∃ edge : InfNat × InfNat → Bit, Measurable edge ∧
      ∀ x y z : InfNat, x.1 ⊆ range b → y.1 ⊆ range b → z.1 ⊆ range b →
        Related x y → Related y z →
        edge (x,y) + edge (y,z) + edge (x,z) = curvature x y z := by
  classical
  obtain ⟨b, hb, r, hr, hsub, hcls, hsame⟩ := tail_selectors f hf
  let lev (n : ℕ) (x y : InfNat) := tailMap f n x = tailMap f n y
  have lev_mono {n m : ℕ} {x y : InfNat} (h : n ≤ m) (he : lev n x y) : lev m x y :=
    tailMap_mono h he
  have rel_of_lev {n : ℕ} {x y : InfNat} (h : lev n x y) : Related x y :=
    (hred x y).mpr ⟨n, congrFun h⟩
  let A (n : ℕ) (p : InfNat × InfNat) : Bit := (delta (r n p.1) p.1).1 * (delta p.1 p.2).2
  have hAmeas (n : ℕ) : Measurable (A n) := by
    have h₁ : Measurable (fun p : InfNat × InfNat => (delta (r n p.1) p.1).1) :=
      measurable_fst.comp (measurable_delta.comp (((hr n).comp measurable_fst).prodMk measurable_fst))
    have h₂ : Measurable (fun p : InfNat × InfNat => (delta p.1 p.2).2) :=
      measurable_snd.comp measurable_delta
    exact h₁.mul h₂
  have Atri (n : ℕ) {x y z : InfNat} (hx : x.1 ⊆ range b) (hxy : lev n x y)
      (hyz : lev n y z) : A n (x,y) + A n (y,z) + A n (x,z) = curvature x y z := by
    have e := hsame n x y hxy
    have h₁ := congrArg Prod.fst (delta_add (rel_of_lev (hcls n x hx)) (rel_of_lev hxy))
    change (delta (r n x) y).1 = (delta (r n x) x).1 + (delta x y).1 at h₁
    have h₂ := congrArg Prod.snd (delta_add (rel_of_lev hxy) (rel_of_lev hyz))
    change (delta x z).2 = (delta x y).2 + (delta y z).2 at h₂
    dsimp only [A, curvature]
    rw [← e, h₁, h₂]
    calc
      _ = (delta x y).1 * (delta y z).2 +
          ((delta (r n x) x).1 * (delta x y).2 + (delta (r n x) x).1 * (delta x y).2) +
          ((delta (r n x) x).1 * (delta y z).2 + (delta (r n x) x).1 * (delta y z).2) := by ring
      _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]
  let corr (n : ℕ) (q : InfNat × InfNat → Bit) (x : InfNat) : Bit := q (r n x,x) + A (n+1) (r n x,x)
  let B : ℕ → (InfNat × InfNat → Bit) := Nat.rec (A 0)
    (fun n q p => A (n+1) p + (corr n q p.1 + corr n q p.2))
  have Bs (n : ℕ) (p : InfNat × InfNat) :
      B (n+1) p = A (n+1) p + (corr n (B n) p.1 + corr n (B n) p.2) := rfl
  have Bmeas (n : ℕ) : Measurable (B n) := by
    induction n with
    | zero => exact hAmeas 0
    | succ n ih =>
      have hc : Measurable (corr n (B n)) := by
        have he : Measurable (fun x : InfNat => (r n x,x)) := (hr n).prodMk measurable_id
        exact (ih.comp he).add ((hAmeas (n+1)).comp he)
      have H : Measurable (fun p : InfNat × InfNat =>
          A (n+1) p + (corr n (B n) p.1 + corr n (B n) p.2)) :=
        (hAmeas (n+1)).add ((hc.comp measurable_fst).add (hc.comp measurable_snd))
      rw [show B (n+1) = (fun p => A (n+1) p +
        (corr n (B n) p.1 + corr n (B n) p.2)) from funext (Bs n)]
      exact H
  have Btri (n : ℕ) {x y z : InfNat} (hx : x.1 ⊆ range b) (hxy : lev n x y)
      (hyz : lev n y z) : B n (x,y) + B n (y,z) + B n (x,z) = curvature x y z := by
    cases n with
    | zero => exact Atri 0 hx hxy hyz
    | succ n => rw [Bs, Bs, Bs, add_vertex_terms, Atri (n+1) hx hxy hyz]
  have compat (n : ℕ) {x y : InfNat} (hx : x.1 ⊆ range b)
      (hxy : lev n x y) : B (n+1) (x,y) = B n (x,y) := by
    have he := hsame n x y hxy
    have hRx : lev n (r n x) x := hcls n x hx
    have hB := Btri n (hsub n x) hRx hxy
    have hA := Atri (n+1) (hsub n x) (lev_mono n.le_succ hRx) (lev_mono n.le_succ hxy)
    calc
      _ = B n (r n x,x) + B n (r n x,y) +
          (A (n+1) (r n x,x) + A (n+1) (x,y) + A (n+1) (r n x,y)) := by
        simp only [Bs, corr, ← he]
        ring
      _ = B n (x,y) + (B n (r n x,x) + B n (r n x,x)) +
          (B n (r n x,y) + B n (r n x,y)) := by
        rw [hA, ← hB]
        ring
      _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]
  have Bstab {n m : ℕ} {x y : InfNat} (hx : x.1 ⊆ range b)
      (hxy : lev n x y) (hm : n ≤ m) : B m (x,y) = B n (x,y) := by
    induction hm with
    | refl => rfl
    | step hn ih => exact (compat _ hx (lev_mono hn hxy)).trans ih
  let valid (p : InfNat × InfNat) : Prop := ∃ n, lev n p.1 p.2
  have hlev (n : ℕ) : MeasurableSet {p : InfNat × InfNat | lev n p.1 p.2} :=
    measurableSet_eq_fun ((measurable_tailMap hf n).comp measurable_fst)
      ((measurable_tailMap hf n).comp measurable_snd)
  have hvalid : MeasurableSet {p | valid p} := measurable_exists hlev
  let ok (p : InfNat × InfNat) (n : ℕ) : Prop := lev n p.1 p.2 ∨ (¬ valid p ∧ n = 0)
  have hex (p : InfNat × InfNat) : ∃ n, ok p n := by
    by_cases h : valid p
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  let j (p : InfNat × InfNat) := Nat.find (hex p)
  have hj : Measurable j :=
    measurable_find hex fun n => (hlev n).union (hvalid.compl.inter (MeasurableSet.const _))
  let edge (p : InfNat × InfNat) := B (j p) p
  have edge_eq {n : ℕ} {x y : InfNat} (hx : x.1 ⊆ range b) (h : lev n x y) :
      edge (x,y) = B n (x,y) := by
    have hspec : lev (j (x,y)) x y :=
      (Nat.find_spec (hex (x,y))).resolve_right fun hn => hn.1 ⟨n, h⟩
    have hle : j (x,y) ≤ n := Nat.find_min' (hex (x,y)) (Or.inl h)
    exact (Bstab hx hspec hle).symm
  refine ⟨b, hb, edge, measurable_switch hj Bmeas, ?_⟩
  intro x y z hx hy _ hxy hyz
  obtain ⟨n, hn⟩ := (hred x y).mp hxy
  obtain ⟨m, hm⟩ := (hred y z).mp hyz
  have H₁ : lev (max n m) x y := lev_mono (le_max_left ..) (funext hn)
  have H₂ : lev (max n m) y z := lev_mono (le_max_right ..) (funext hm)
  rw [edge_eq hx H₁, edge_eq hy H₂, edge_eq hx (H₁.trans H₂)]
  exact Btri _ hx H₁ H₂

theorem ramsey_bit (f : InfNat → Bit) (hf : Measurable f) {L : Set ℕ} (hL : L.Infinite) :
    ∃ M : Set ℕ, M.Infinite ∧ M ⊆ L ∧ ∃ c : Bit, ∀ x : InfNat, x.1 ⊆ M → f x = c := by
  have h : MeasurableSet {x | f x = 0} := measurableSet_eq_fun hf measurable_const
  obtain ⟨M, hM, hML, he | he⟩ := ramsey_homogeneous h hL
  · exact ⟨M, hM, hML, 0, he⟩
  · refine ⟨M, hM, hML, 1, fun x hx => ?_⟩
    have hb : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
    exact (hb (f x)).resolve_left (he x hx)

theorem no_measurable_tail (f : InfNat → TailCode) (hf : Measurable f)
    (hred : ∀ x y, Related x y ↔ OMA.S_arxiv_2611_20267.TailEquivalent (f x) (f y)) : False := by
  obtain ⟨b, hb, E, hE, htri⟩ := edge_labels_of_tail f hf hred
  obtain ⟨M, hM, hMb, c, hc⟩ := ramsey_bit (fun x => E (x,step x))
    (hE.comp (measurable_id.prodMk measurable_step)) (infinite_range_of_injective hb.injective)
  obtain ⟨L, hL, hLM, d, hd⟩ := ramsey_bit (fun x => E (x,accel x))
    (hE.comp (measurable_id.prodMk measurable_accel)) hM
  let x : InfNat := ⟨L, hL⟩
  have hx : x.1 ⊆ range b := hLM.trans hMb
  have hs : (step x).1 ⊆ range b := (step_sub x).trans hx
  have ha : (accel x).1 ⊆ range b := (accel_sub x).trans hx
  have hsa : (accel (step x)).1 ⊆ range b := (accel_sub (step x)).trans hs
  have has : (step (accel x)).1 ⊆ range b := (step_sub (accel x)).trans ha
  have e₁ := htri x (step x) (accel (step x)) hx hs hsa
    ⟨_, witness_step x⟩ ⟨_, witness_accel (step x)⟩
  have e₂ := htri x (accel x) (step (accel x)) hx ha has
    ⟨_, witness_accel x⟩ ⟨_, witness_step (accel x)⟩
  rw [curvature, delta_of_witness (witness_step x), delta_of_witness (witness_accel (step x))] at e₁
  rw [curvature, delta_of_witness (witness_accel x), delta_of_witness (witness_step (accel x))] at e₂
  have h₁ : E (x,step x) + E (step x,accel (step x)) + E (x,accel (step x)) = 1 := by
    simpa [displacement] using e₁
  have h₂ : E (x,accel x) + E (accel x,step (accel x)) + E (x,step (accel x)) = 0 := by
    simpa [displacement] using e₂
  rw [hc x hLM, hd (step x) (step_sub x)] at h₁
  rw [hd x Subset.rfl, hc (accel x) ((accel_sub x).trans hLM), step_accel x] at h₂
  rw [add_comm d c] at h₂
  exact one_ne_zero (h₁.symm.trans h₂)

end

end OMA.Arxiv261120267

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_20267.main) := by
  intro h
  obtain ⟨f, hf, hred⟩ := h 3 (by decide)
  let g (x : OMA.Arxiv261120267.InfNat) :=
    f (OMA.Arxiv261120267.binaryCode (OMA.Arxiv261120267.arrayOf x))
  have hg : Measurable g :=
    hf.comp (OMA.Arxiv261120267.measurable_binaryCode.comp OMA.Arxiv261120267.measurable_arrayOf)
  apply OMA.Arxiv261120267.no_measurable_tail g hg
  intro x y
  let u := OMA.Arxiv261120267.arrayOf x
  let v := OMA.Arxiv261120267.arrayOf y
  exact ((OMA.Arxiv261120267.planarEq_binaryCode u v).trans
    (OMA.Arxiv261120267.planar_arrayOf x y)).symm.trans
      (hred (OMA.Arxiv261120267.binaryCode u) (OMA.Arxiv261120267.binaryCode v))
