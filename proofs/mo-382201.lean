import OMAStatements.S_mo_382201

/-!
# Proof of MathOverflow 382201: Finite-Dimensional Representations of an Affine Group Scheme and Quasicoherent Sheaves on BG

We prove all parts of `OMA.S_mo_382201.main`:
1. Fundamental Theorem of Comodules (every element lies in a finitely generated subcomodule).
2. Question 1: `IsCompactComodule C ↔ IsFinGenModule k V`.
3. Question 2: Canonical fpqc descent equivalence `ComoduleStr A V ≃ DescentStr A V` for
   arbitrary (not necessarily algebraic) Hopf algebras `A`, preserving morphisms.
4. Question 3: Degreewise lift to bounded cochain complexes preserving coherence/compactness.
-/

namespace OMA

open OMA.S_mo_382201

/-! ### Part 1: List Sum, Deduplication, and Finite-Support Helpers -/

private lemma listSum_map_zero {α V : Type} [AddCommGroup V] (L : List α) :
    listSum (L.map (fun _ => (0 : V))) = 0 := by
  induction L with
  | nil => rfl
  | cons _ as ih => simp [listSum, ih]

private lemma listSum_map_add {α V : Type} [AddCommGroup V] (L : List α) (f g : α → V) :
    listSum (L.map fun i => f i + g i) = listSum (L.map f) + listSum (L.map g) := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih =>
    simp only [List.map_cons, listSum, ih]
    rw [add_assoc (f a), ← add_assoc (g a), add_comm (g a) (listSum (as.map f)),
        add_assoc (listSum (as.map f)), ← add_assoc (f a)]

private lemma listSum_map_smul {k α V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (L : List α) (c : k) (f : α → V) :
    listSum (L.map fun i => c • f i) = c • listSum (L.map f) := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, smul_add]

private lemma listSum_map_smul_right {k α V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (L : List α) (c : α → k) (v : V) :
    listSum (L.map fun i => c i • v) = (listSum (L.map c)) • v := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, add_smul]

private lemma listSum_map_mul_right {H α : Type} [CommRing H] (L : List α) (f : α → H) (h : H) :
    listSum (L.map fun i => f i * h) = listSum (L.map f) * h := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, add_mul]

private lemma listSum_map_mul_left {H α : Type} [CommRing H] (L : List α) (h : H) (f : α → H) :
    listSum (L.map fun i => h * f i) = h * listSum (L.map f) := by
  induction L with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, mul_add]

private lemma listSum_map_add_hom {α V W : Type} [AddCommGroup V] [AddCommGroup W]
    (φ : V → W) (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (L : List α) (f : α → V) :
    φ (listSum (L.map f)) = listSum (L.map fun i => φ (f i)) := by
  induction L with
  | nil => simpa [listSum] using h0
  | cons a as ih => simp [listSum, hadd, ih]

private lemma listSum_swap {α β V : Type} [AddCommGroup V]
    (L₁ : List α) (L₂ : List β) (f : α → β → V) :
    listSum (L₁.map fun i => listSum (L₂.map fun j => f i j)) =
    listSum (L₂.map fun j => listSum (L₁.map fun i => f i j)) := by
  induction L₁ with
  | nil => simp [listSum, listSum_map_zero]
  | cons a as ih =>
    simp only [List.map_cons, listSum, ih]
    rw [← listSum_map_add]

private lemma listSum_map_congr {α V : Type} [AddCommGroup V]
    (L : List α) (f g : α → V) (h : ∀ a, a ∈ L → f a = g a) :
    listSum (L.map f) = listSum (L.map g) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private lemma listSum_map_eq_zero {α V : Type} [AddCommGroup V]
    (L : List α) (f : α → V) (h : ∀ a, a ∈ L → f a = 0) :
    listSum (L.map f) = 0 := by
  rw [listSum_map_congr L f (fun _ => 0) h, listSum_map_zero]

private lemma listSum_map_ite_eq {α V : Type} [DecidableEq α] [AddCommGroup V]
    (L : List α) (hnd : L.Nodup) (a : α) (v : V) :
    listSum (L.map fun i => if i = a then v else 0) = if a ∈ L then v else 0 := by
  induction L with
  | nil => simp [listSum]
  | cons b bs ih =>
    have ⟨hbnot, hbsnd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, listSum, ih hbsnd]
    by_cases hba : b = a
    · subst hba
      simp [hbnot]
    · have hab : a ≠ b := fun h => hba h.symm
      simp [hba, hab]

private lemma listSum_erase_nodup {α V : Type} [DecidableEq α] [AddCommGroup V]
    (L : List α) (hnd : L.Nodup) (a : α) (ha : a ∈ L) (f : α → V) :
    listSum (L.map f) = f a + listSum ((L.erase a).map f) := by
  induction L with
  | nil => cases ha
  | cons b bs ih =>
    have ⟨_, hbsnd⟩ := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head, listSum]
    · have ha' : a ∈ bs := (List.mem_cons.mp ha).resolve_left (fun h => hba h.symm)
      have hne : (b == a) = false := beq_false_of_ne hba
      rw [List.erase_cons, hne]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum]
      rw [ih hbsnd ha', ← add_assoc, add_comm (f b) (f a), add_assoc]

private lemma listSum_nodup_eq {α V : Type} [DecidableEq α] [AddCommGroup V]
    (L₁ L₂ : List α) (h1 : L₁.Nodup) (h2 : L₂.Nodup) (f : α → V)
    (hf1 : ∀ i, f i ≠ 0 → i ∈ L₁) (hf2 : ∀ i, f i ≠ 0 → i ∈ L₂) :
    listSum (L₁.map f) = listSum (L₂.map f) := by
  induction L₁ generalizing L₂ f with
  | nil =>
    have hzero : ∀ i, f i = 0 := fun i =>
      Classical.byContradiction (fun hne => by cases hf1 i hne)
    rw [listSum_map_eq_zero L₂ f (fun i _ => hzero i)]
    rfl
  | cons a as ih =>
    have ⟨hanot, hasnd⟩ := List.nodup_cons.mp h1
    by_cases hfa : f a = 0
    · simp only [List.map_cons, listSum, hfa, zero_add]
      apply ih L₂ hasnd h2 f
      · intro i hi
        rcases List.mem_cons.mp (hf1 i hi) with rfl | hmem
        · exact absurd hfa hi
        · exact hmem
      · exact hf2
    · have ha2 : a ∈ L₂ := hf2 a hfa
      rw [listSum_erase_nodup L₂ h2 a ha2 f]
      simp only [List.map_cons, listSum]
      congr 1
      let g : α → V := fun i => if i = a then 0 else f i
      have hLeft : listSum (as.map f) = listSum (as.map g) :=
        listSum_map_congr as f g (fun i hi => by
          have hia : i ≠ a := fun e => hanot (e ▸ hi)
          simp [g, hia])
      have hRight : listSum ((L₂.erase a).map f) = listSum ((L₂.erase a).map g) :=
        listSum_map_congr (L₂.erase a) f g (fun i hi => by
          have hia : i ≠ a := fun e => by
            subst e
            exact (List.Nodup.not_mem_erase h2) hi
          simp [g, hia])
      rw [hLeft, hRight]
      apply ih (L₂.erase a) hasnd (List.Nodup.erase a h2) g
      · intro i hi
        have hia : i ≠ a := fun e => by simp [g, e] at hi
        have hfi : f i ≠ 0 := by simpa [g, hia] using hi
        exact (List.mem_cons.mp (hf1 i hfi)).resolve_left hia
      · intro i hi
        have hia : i ≠ a := fun e => by simp [g, e] at hi
        have hfi : f i ≠ 0 := by simpa [g, hia] using hi
        exact (List.mem_erase_of_ne hia).mpr (hf2 i hfi)

private def listDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then listDedup as else a :: listDedup as

private lemma mem_listDedup {α : Type} [DecidableEq α] (L : List α) (x : α) :
    x ∈ listDedup L ↔ x ∈ L := by
  induction L with
  | nil => simp [listDedup]
  | cons a as ih =>
    simp only [listDedup]
    by_cases ha : a ∈ as
    · simp only [ha, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ ha) id⟩
    · simp [ha, ih]

private lemma listDedup_nodup {α : Type} [DecidableEq α] (L : List α) :
    (listDedup L).Nodup := by
  induction L with
  | nil => simp [listDedup]
  | cons a as ih =>
    simp only [listDedup]
    by_cases ha : a ∈ as
    · simp [ha, ih]
    · simp [ha, List.nodup_cons, mem_listDedup, ih]

private lemma exists_common_supp {α ι W : Type} [DecidableEq ι] [Zero W]
    (L : List α) (F : α → ι → W) (hF : ∀ a, a ∈ L → HasFinSupp (F a)) :
    ∃ U : List ι, U.Nodup ∧ ∀ a, a ∈ L → ∀ r, F a r ≠ 0 → r ∈ U := by
  induction L with
  | nil => exact ⟨[], List.nodup_nil, fun _ h => by cases h⟩
  | cons a as ih =>
    rcases ih (fun b hb => hF b (List.mem_cons_of_mem a hb)) with ⟨U, _, hU⟩
    rcases hF a List.mem_cons_self with ⟨La, _, hLa⟩
    refine ⟨listDedup (U ++ La), listDedup_nodup _, fun b hb r hr => ?_⟩
    rw [mem_listDedup, List.mem_append]
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact Or.inr (hLa r hr)
    · exact Or.inl (hU b hmem r hr)

private lemma exists_union_nodup {ι : Type} [DecidableEq ι] (L₁ L₂ : List ι) :
    ∃ U : List ι, U.Nodup ∧ (∀ x, x ∈ L₁ → x ∈ U) ∧ (∀ x, x ∈ L₂ → x ∈ U) := by
  refine ⟨listDedup (L₁ ++ L₂), listDedup_nodup _, ?_, ?_⟩
  · intro x hx; exact (mem_listDedup _ x).mpr (List.mem_append.mpr (Or.inl hx))
  · intro x hx; exact (mem_listDedup _ x).mpr (List.mem_append.mpr (Or.inr hx))

private lemma hasFinSupp_zero {ι V : Type} [Zero V] :
    HasFinSupp (fun _ : ι => (0 : V)) :=
  ⟨[], List.nodup_nil, fun _ h => absurd rfl h⟩

private lemma hasFinSupp_add {ι V : Type} [DecidableEq ι] [AddCommGroup V]
    {f g : ι → V} (hf : HasFinSupp f) (hg : HasFinSupp g) :
    HasFinSupp (fun i => f i + g i) := by
  rcases hf with ⟨L₁, _, h1⟩
  rcases hg with ⟨L₂, _, h2⟩
  refine ⟨listDedup (L₁ ++ L₂), listDedup_nodup _, fun i hi => ?_⟩
  rw [mem_listDedup, List.mem_append]
  by_cases hfi : f i = 0
  · exact Or.inr (h2 i (fun hgi => hi (by simp [hfi, hgi])))
  · exact Or.inl (h1 i hfi)

private lemma hasFinSupp_comp_zero {ι V W : Type} [Zero V] [Zero W]
    (φ : V → W) (h0 : φ 0 = 0) {f : ι → V} (hf : HasFinSupp f) :
    HasFinSupp (fun i => φ (f i)) := by
  rcases hf with ⟨L, hnd, hL⟩
  refine ⟨L, hnd, fun i hi => hL i (fun h => hi (by dsimp only; rw [h, h0]))⟩

private lemma hasFinSupp_listSum {α ι V : Type} [DecidableEq ι] [AddCommGroup V]
    (L : List α) (F : α → ι → V) (hF : ∀ a, a ∈ L → HasFinSupp (F a)) :
    HasFinSupp (fun j => listSum (L.map fun a => F a j)) := by
  induction L with
  | nil => simpa [listSum] using hasFinSupp_zero
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    exact hasFinSupp_add (hF a List.mem_cons_self)
      (ih (fun b hb => hF b (List.mem_cons_of_mem a hb)))

private lemma add_hom_zero {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (φ : V → W) (hadd : ∀ x y, φ (x + y) = φ x + φ y) : φ 0 = 0 := by
  have h : φ 0 + φ 0 = φ 0 + 0 := by rw [← hadd, zero_add, add_zero]
  exact add_left_cancel h

private lemma listSum_zipWith_add {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (cs₁ cs₂ : List k) (gens : List V)
    (h1 : cs₁.length = gens.length) (h2 : cs₂.length = gens.length) :
    listSum (List.zipWith (· • ·) (List.zipWith (· + ·) cs₁ cs₂) gens) =
    listSum (List.zipWith (· • ·) cs₁ gens) + listSum (List.zipWith (· • ·) cs₂ gens) := by
  induction gens generalizing cs₁ cs₂ with
  | nil => simp [listSum]
  | cons g gs ih =>
    cases cs₁ with
    | nil => cases h1
    | cons c₁ cs₁' =>
    cases cs₂ with
    | nil => cases h2
    | cons c₂ cs₂' =>
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp only [List.zipWith_cons_cons, listSum, add_smul, ih cs₁' cs₂' h1 h2]
    rw [add_assoc (c₁ • g), ← add_assoc (c₂ • g),
        add_comm (c₂ • g) (listSum (List.zipWith (· • ·) cs₁' gs)),
        add_assoc (listSum (List.zipWith (· • ·) cs₁' gs)), ← add_assoc (c₁ • g)]

private lemma listSum_zipWith_smul {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (c : k) (cs : List k) (gens : List V) :
    listSum (List.zipWith (· • ·) (cs.map (c * ·)) gens) =
    c • listSum (List.zipWith (· • ·) cs gens) := by
  induction gens generalizing cs with
  | nil => simp [listSum]
  | cons g gs ih =>
    cases cs with
    | nil => simp [listSum]
    | cons c₁ cs' =>
    simp only [List.map_cons, List.zipWith_cons_cons, listSum, ih, smul_add, mul_smul]

private lemma listSum_zipWith_append {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (cs₁ cs₂ : List k) (gs₁ gs₂ : List V) (h1 : cs₁.length = gs₁.length) :
    listSum (List.zipWith (· • ·) (cs₁ ++ cs₂) (gs₁ ++ gs₂)) =
    listSum (List.zipWith (· • ·) cs₁ gs₁) + listSum (List.zipWith (· • ·) cs₂ gs₂) := by
  induction gs₁ generalizing cs₁ with
  | nil =>
    cases cs₁ with
    | nil => simp [listSum]
    | cons _ _ => cases h1
  | cons g gs₁' ih =>
    cases cs₁ with
    | nil => cases h1
    | cons c cs₁' =>
    simp only [List.length_cons, Nat.succ.injEq] at h1
    simp only [List.cons_append, List.zipWith_cons_cons, listSum, ih cs₁' h1, add_assoc]

private lemma listSum_zipWith_zero {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (gens : List V) :
    listSum (List.zipWith (· • ·) (List.replicate gens.length (0 : k)) gens) = 0 := by
  induction gens with
  | nil => rfl
  | cons g gs ih => simp [List.replicate, listSum, ih]

private lemma listSum_zipWith_map {k α V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (L : List α) (c : α → k) (f : α → V) :
    listSum (List.zipWith (· • ·) (L.map c) (L.map f)) =
    listSum (L.map fun i => c i • f i) := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [listSum]

private lemma mem_span_of_mem {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (gens : List V) (g : V) (hg : g ∈ gens) :
    ∃ cs : List k, cs.length = gens.length ∧ listSum (List.zipWith (· • ·) cs gens) = g := by
  induction gens with
  | nil => cases hg
  | cons a as ih =>
    rcases List.mem_cons.mp hg with rfl | hmem
    · refine ⟨(1 : k) :: List.replicate as.length (0 : k), by simp, ?_⟩
      simp [listSum, listSum_zipWith_zero]
    · rcases ih hmem with ⟨cs, hlen, hsum⟩
      refine ⟨(0 : k) :: cs, by simp [hlen], ?_⟩
      simp [listSum, hsum]

/-! ### Part 2: Fundamental Theorem of Comodules -/

private theorem fundamental_theorem_comodules
    {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι)
    {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (v : V) :
    ∃ W : V → Prop, IsSubcomodule C W ∧ IsFinSpanned (k := k) W ∧ W v := by
  rcases C.coact_fin v with ⟨L, hLnd, hL⟩
  let gens : List V := L.map (C.coact v)
  let W : V → Prop := fun x => ∃ cs : List k,
    cs.length = gens.length ∧ listSum (List.zipWith (· • ·) cs gens) = x
  have hW0 : W 0 := ⟨List.replicate gens.length 0, by simp, listSum_zipWith_zero gens⟩
  have hWadd : ∀ x y, W x → W y → W (x + y) := by
    rintro x y ⟨cs₁, h1, rfl⟩ ⟨cs₂, h2, rfl⟩
    refine ⟨List.zipWith (· + ·) cs₁ cs₂, by simp [h1, h2], ?_⟩
    exact listSum_zipWith_add cs₁ cs₂ gens h1 h2
  have hWsmul : ∀ (c : k) (x : V), W x → W (c • x) := by
    rintro c x ⟨cs, hlen, rfl⟩
    refine ⟨cs.map (c * ·), by simp [hlen], ?_⟩
    exact listSum_zipWith_smul c cs gens
  have hWcoact : ∀ x j, W x → W (C.coact x j) := by
    rintro x j ⟨cs, hlen, rfl⟩
    have hcoact0 : C.coact 0 j = 0 :=
      add_hom_zero (fun u => C.coact u j) (fun u w => C.coact_add u w j)
    have hgen : ∀ (cs' : List k) (L' : List ι), cs'.length = L'.length →
        W (C.coact (listSum (List.zipWith (· • ·) cs' (L'.map (C.coact v)))) j) := by
      intro cs' L' hlen'
      induction L' generalizing cs' with
      | nil =>
        cases cs' with
        | nil => simpa [listSum, hcoact0] using hW0
        | cons _ _ => cases hlen'
      | cons l ls ih =>
        cases cs' with
        | nil => cases hlen'
        | cons c cs'' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen'
        simp only [List.map_cons, List.zipWith_cons_cons, listSum, C.coact_add, C.coact_smul]
        apply hWadd
        · apply hWsmul
          rw [C.coact_coassoc v L hLnd hL j l]
          refine ⟨L.map (fun i => A.coord (A.comul (A.e i) l) j), by simp [gens], ?_⟩
          exact listSum_zipWith_map L (fun i => A.coord (A.comul (A.e i) l) j) (C.coact v)
        · exact ih cs'' hlen'
    have hlen' : cs.length = L.length := by simpa [gens] using hlen
    exact hgen cs L hlen'
  have hWfin : IsFinSpanned (k := k) W :=
    ⟨gens, fun g hg => mem_span_of_mem gens g hg, fun _ hx => hx⟩
  have hWv : W v := by
    refine ⟨L.map (fun i => A.counit (A.e i)), by simp [gens], ?_⟩
    rw [listSum_zipWith_map L (fun i => A.counit (A.e i)) (C.coact v)]
    exact C.coact_counit v L hLnd hL
  exact ⟨W, ⟨hW0, hWadd, hWsmul, hWcoact⟩, hWfin, hWv⟩

/-! ### Part 3: Compactness Characterization (`Rep_f(G)` = Compact Objects) -/

private theorem compact_iff_fingen
    {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι)
    {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) :
    IsCompactComodule C ↔ IsFinGenModule k V := by
  constructor
  · intro hcomp
    let J : Type := { W : V → Prop // IsSubcomodule C W ∧ IsFinSpanned (k := k) W }
    have hJne : Nonempty J := by
      rcases fundamental_theorem_comodules A C 0 with ⟨W, hsub, hfin, _⟩
      exact ⟨⟨W, hsub, hfin⟩⟩
    have hJsub : ∀ j : J, IsSubcomodule C j.1 := fun j => j.2.1
    have hJdir : ∀ j₁ j₂ : J, ∃ j₃ : J,
        (∀ v, j₁.1 v → j₃.1 v) ∧ (∀ v, j₂.1 v → j₃.1 v) := by
      intro j₁ j₂
      let W₃ : V → Prop := fun x => ∃ x₁ x₂, j₁.1 x₁ ∧ j₂.1 x₂ ∧ x = x₁ + x₂
      have hsub₃ : IsSubcomodule C W₃ := by
        refine ⟨⟨0, 0, j₁.2.1.1, j₂.2.1.1, by simp⟩, ?_, ?_, ?_⟩
        · rintro x y ⟨x₁, x₂, hx₁, hx₂, rfl⟩ ⟨y₁, y₂, hy₁, hy₂, rfl⟩
          refine ⟨x₁ + y₁, x₂ + y₂, j₁.2.1.2.1 x₁ y₁ hx₁ hy₁, j₂.2.1.2.1 x₂ y₂ hx₂ hy₂, ?_⟩
          rw [add_assoc x₁, ← add_assoc x₂, add_comm x₂ y₁, add_assoc y₁, ← add_assoc x₁]
        · rintro c x ⟨x₁, x₂, hx₁, hx₂, rfl⟩
          exact ⟨c • x₁, c • x₂, j₁.2.1.2.2.1 c x₁ hx₁, j₂.2.1.2.2.1 c x₂ hx₂, smul_add c x₁ x₂⟩
        · rintro x i ⟨x₁, x₂, hx₁, hx₂, rfl⟩
          exact ⟨C.coact x₁ i, C.coact x₂ i, j₁.2.1.2.2.2 x₁ i hx₁, j₂.2.1.2.2.2 x₂ i hx₂,
            C.coact_add x₁ x₂ i⟩
      have hfin₃ : IsFinSpanned (k := k) W₃ := by
        rcases j₁.2.2 with ⟨g₁, hg₁mem, hg₁span⟩
        rcases j₂.2.2 with ⟨g₂, hg₂mem, hg₂span⟩
        refine ⟨g₁ ++ g₂, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h | h
          · exact ⟨g, 0, hg₁mem g h, j₂.2.1.1, by simp⟩
          · exact ⟨0, g, j₁.2.1.1, hg₂mem g h, by simp⟩
        · rintro x ⟨x₁, x₂, hx₁, hx₂, rfl⟩
          rcases hg₁span x₁ hx₁ with ⟨cs₁, hl₁, hs₁⟩
          rcases hg₂span x₂ hx₂ with ⟨cs₂, hl₂, hs₂⟩
          refine ⟨cs₁ ++ cs₂, by simp [hl₁, hl₂], ?_⟩
          rw [listSum_zipWith_append cs₁ cs₂ g₁ g₂ hl₁, hs₁, hs₂]
      refine ⟨⟨W₃, hsub₃, hfin₃⟩, ?_, ?_⟩
      · intro v hv; exact ⟨v, 0, hv, j₂.2.1.1, by simp⟩
      · intro v hv; exact ⟨0, v, j₁.2.1.1, hv, by simp⟩
    have hJcov : ∀ v : V, ∃ j : J, j.1 v := by
      intro v
      rcases fundamental_theorem_comodules A C v with ⟨W, hsub, hfin, hv⟩
      exact ⟨⟨W, hsub, hfin⟩, hv⟩
    have hid : IsComoduleHom C C (fun v => v) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rcases hcomp V C J hJne (fun j => j.1) hJsub hJdir hJcov (fun v => v) hid with ⟨j, hj⟩
    rcases j.2.2 with ⟨gens, _, hspan⟩
    exact ⟨gens, fun v => hspan v (hj v)⟩
  · rintro ⟨gens, hgens⟩ W _ _ CW J hJne sub hsub hdir hcov f ⟨hfadd, hfsmul, _⟩
    have hlist : ∀ (L : List V), ∃ j : J, ∀ g, g ∈ L → sub j (f g) := by
      intro L
      induction L with
      | nil =>
        rcases hJne with ⟨j₀⟩
        exact ⟨j₀, fun _ h => by cases h⟩
      | cons a as ih =>
        rcases hcov (f a) with ⟨j₁, hj₁⟩
        rcases ih with ⟨j₂, hj₂⟩
        rcases hdir j₁ j₂ with ⟨j₃, h13, h23⟩
        refine ⟨j₃, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact h13 (f g) hj₁
        · exact h23 (f g) (hj₂ g hmem)
    rcases hlist gens with ⟨j, hj⟩
    refine ⟨j, fun v => ?_⟩
    rcases hgens v with ⟨cs, _, rfl⟩
    have hf0 : f 0 = 0 := add_hom_zero f hfadd
    have hcomb : ∀ (cs' : List k) (gs' : List V),
        (∀ g, g ∈ gs' → sub j (f g)) →
        sub j (f (listSum (List.zipWith (· • ·) cs' gs'))) := by
      intro cs' gs' hgs'
      induction gs' generalizing cs' with
      | nil => simpa [listSum, hf0] using (hsub j).1
      | cons g gs'' ih =>
        cases cs' with
        | nil => simpa [listSum, hf0] using (hsub j).1
        | cons c cs'' =>
        simp only [List.zipWith_cons_cons, listSum, hfadd, hfsmul]
        exact (hsub j).2.1 _ _
          ((hsub j).2.2.1 c (f g) (hgs' g List.mem_cons_self))
          (ih cs'' (fun b hb => hgs' b (List.mem_cons_of_mem g hb)))
    exact hcomb cs gens hj

/-! ### Part 4: Hopf Basis Calculus & Right `H`-Action -/

private lemma coord_zero {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι) (i : ι) : A.coord 0 i = 0 :=
  add_hom_zero (fun h => A.coord h i) (fun x y => A.coord_add x y i)

private lemma coord_listSum {k H ι α : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) (L : List α) (f : α → H) (i : ι) :
    A.coord (listSum (L.map f)) i = listSum (L.map fun a => A.coord (f a) i) :=
  listSum_map_add_hom (fun h => A.coord h i) (coord_zero A i) (fun x y => A.coord_add x y i) L f

private lemma antipode_zero {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
    (A : FreeHopfAlgebra k H ι) : A.antipode 0 = 0 :=
  add_hom_zero A.antipode A.antipode_add

private lemma antipode_listSum {k H ι α : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) (L : List α) (f : α → H) :
    A.antipode (listSum (L.map f)) = listSum (L.map fun a => A.antipode (f a)) :=
  listSum_map_add_hom A.antipode (antipode_zero A) A.antipode_add L f

private lemma coord_mul_basis_left {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) (x y : H) (L : List ι) (hnd : L.Nodup)
    (hL : ∀ r, A.coord x r ≠ 0 → r ∈ L) (j : ι) :
    listSum (L.map fun r => A.coord x r * A.coord (A.e r * y) j) = A.coord (x * y) j := by
  have hrepr : listSum (L.map fun r => A.coord x r • A.e r) = x := A.basis_repr x L hnd hL
  have hmul : listSum (L.map fun r => A.coord x r • (A.e r * y)) = x * y := by
    have h1 := congrArg (· * y) hrepr
    rw [← listSum_map_mul_right] at h1
    rw [← h1]
    apply listSum_map_congr L
    intro r _
    exact (A.smul_mul (A.coord x r) (A.e r) y).symm
  rw [← hmul, coord_listSum]
  apply listSum_map_congr L
  intro r _
  exact (A.coord_smul (A.coord x r) (A.e r * y) j).symm

private lemma coord_mul_basis_right {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) (x y : H) (L : List ι) (hnd : L.Nodup)
    (hL : ∀ r, A.coord y r ≠ 0 → r ∈ L) (j : ι) :
    listSum (L.map fun r => A.coord y r * A.coord (x * A.e r) j) = A.coord (x * y) j := by
  have hcongr : listSum (L.map fun r => A.coord y r * A.coord (x * A.e r) j) =
      listSum (L.map fun r => A.coord y r * A.coord (A.e r * x) j) :=
    listSum_map_congr L _ _ (fun r _ => by rw [mul_comm x (A.e r)])
  rw [hcongr, coord_mul_basis_left A y x L hnd hL j, mul_comm]

private lemma coord_antipode_mul_basis {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) (x y : H) (L : List ι) (hnd : L.Nodup)
    (hL : ∀ r, A.coord x r ≠ 0 → r ∈ L) (j : ι) :
    listSum (L.map fun r => A.coord x r * A.coord (A.antipode (A.e r) * y) j) =
    A.coord (A.antipode x * y) j := by
  have hrepr : listSum (L.map fun r => A.coord x r • A.e r) = x := A.basis_repr x L hnd hL
  have hanti : listSum (L.map fun r => A.coord x r • A.antipode (A.e r)) = A.antipode x := by
    have h1 := congrArg A.antipode hrepr
    rw [antipode_listSum] at h1
    rw [← h1]
    apply listSum_map_congr L
    intro r _
    exact (A.antipode_smul (A.coord x r) (A.e r)).symm
  have hmul : listSum (L.map fun r => A.coord x r • (A.antipode (A.e r) * y)) =
      A.antipode x * y := by
    have h1 := congrArg (· * y) hanti
    rw [← listSum_map_mul_right] at h1
    rw [← h1]
    apply listSum_map_congr L
    intro r _
    exact (A.smul_mul (A.coord x r) (A.antipode (A.e r)) y).symm
  rw [← hmul, coord_listSum]
  apply listSum_map_congr L
  intro r _
  exact (A.coord_smul (A.coord x r) (A.antipode (A.e r) * y) j).symm

private lemma rightActWith_nodup_eq {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (L₁ L₂ : List ι) (h1 : L₁.Nodup) (h2 : L₂.Nodup) (f : ι → V)
    (hf1 : ∀ i, f i ≠ 0 → i ∈ L₁) (hf2 : ∀ i, f i ≠ 0 → i ∈ L₂) (h : H) (j : ι) :
    rightActWith A L₁ f h j = rightActWith A L₂ f h j := by
  apply listSum_nodup_eq L₁ L₂ h1 h2 (fun i => A.coord (A.e i * h) j • f i)
  · intro i hi; exact hf1 i (fun h0 => hi (by simp [h0]))
  · intro i hi; exact hf2 i (fun h0 => hi (by simp [h0]))

private lemma rightActWith_fin {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (L : List ι) (f : ι → V) (h : H) :
    HasFinSupp (rightActWith A L f h) := by
  apply hasFinSupp_listSum L (fun i j => A.coord (A.e i * h) j • f i)
  intro i _
  rcases A.coord_fin (A.e i * h) with ⟨Li, hLind, hLi⟩
  refine ⟨Li, hLind, fun j hj => hLi j (fun h0 => hj (by simp [h0]))⟩

private lemma rightActWith_one {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (L : List ι) (hnd : L.Nodup) (f : ι → V) (hf : ∀ i, f i ≠ 0 → i ∈ L) (j : ι) :
    rightActWith A L f 1 j = f j := by
  unfold rightActWith
  have hcongr : listSum (L.map fun i => A.coord (A.e i * 1) j • f i) =
      listSum (L.map fun i => if i = j then f j else 0) := by
    apply listSum_map_congr L
    intro i _
    rw [mul_one, A.coord_e i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hcongr, listSum_map_ite_eq L hnd j (f j)]
  by_cases hj : j ∈ L
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    exact (Classical.byContradiction fun hne => hj (hf j hne)).symm

private lemma rightActWith_mul {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (L L' : List ι) (hnd' : L'.Nodup) (f : ι → V) (h₁ h₂ : H)
    (hL' : ∀ r, rightActWith A L f h₁ r ≠ 0 → r ∈ L') (j : ι) :
    rightActWith A L' (rightActWith A L f h₁) h₂ j = rightActWith A L f (h₁ * h₂) j := by
  rcases exists_common_supp L (fun i => A.coord (A.e i * h₁))
    (fun i _ => A.coord_fin (A.e i * h₁)) with ⟨U₀, _, hU₀⟩
  rcases exists_union_nodup L' U₀ with ⟨U, hUnd, hL'U, hU₀U⟩
  rw [rightActWith_nodup_eq A L' U hnd' hUnd (rightActWith A L f h₁) hL'
        (fun r hr => hL'U r (hL' r hr)) h₂ j]
  unfold rightActWith
  have h1 : listSum (U.map fun r => A.coord (A.e r * h₂) j •
      listSum (L.map fun i => A.coord (A.e i * h₁) r • f i)) =
      listSum (U.map fun r => listSum (L.map fun i =>
        (A.coord (A.e i * h₁) r * A.coord (A.e r * h₂) j) • f i)) := by
    apply listSum_map_congr U
    intro r _
    rw [← listSum_map_smul]
    apply listSum_map_congr L
    intro i _
    rw [← mul_smul, mul_comm]
  rw [h1, listSum_swap U L]
  apply listSum_map_congr L
  intro i hi
  rw [listSum_map_smul_right U (fun r => A.coord (A.e i * h₁) r * A.coord (A.e r * h₂) j) (f i)]
  rw [coord_mul_basis_left A (A.e i * h₁) h₂ U hUnd (fun r hr => hU₀U r (hU₀ i hi r hr)) j,
      mul_assoc]

private lemma tensorOne_fin {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (v : V) : HasFinSupp (tensorOne A v) := by
  rcases A.coord_fin 1 with ⟨L, hnd, hL⟩
  exact ⟨L, hnd, fun i hi => hL i (fun h0 => hi (by simp [tensorOne, h0]))⟩

private lemma rightActWith_tensorOne {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (L1 : List ι) (hnd1 : L1.Nodup) (hL1 : ∀ i, A.coord 1 i ≠ 0 → i ∈ L1)
    (v : V) (h : H) (j : ι) :
    rightActWith A L1 (tensorOne A v) h j = A.coord h j • v := by
  unfold rightActWith tensorOne
  have h1 : listSum (L1.map fun i => A.coord (A.e i * h) j • (A.coord 1 i • v)) =
      listSum (L1.map fun i => (A.coord 1 i * A.coord (A.e i * h) j) • v) :=
    listSum_map_congr L1 _ _ (fun i _ => by rw [← mul_smul, mul_comm])
  rw [h1, listSum_map_smul_right L1 _ v, coord_mul_basis_left A 1 h L1 hnd1 hL1 j, one_mul]

private lemma decomp_finSupp {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (L1 L : List ι) (hnd1 : L1.Nodup) (hL1 : ∀ i, A.coord 1 i ≠ 0 → i ∈ L1)
    (hnd : L.Nodup) (f : ι → V) (hf : ∀ i, f i ≠ 0 → i ∈ L) (j : ι) :
    f j = listSum (L.map fun i => rightActWith A L1 (tensorOne A (f i)) (A.e i) j) := by
  have hcongr : listSum (L.map fun i => rightActWith A L1 (tensorOne A (f i)) (A.e i) j) =
      listSum (L.map fun i => if i = j then f j else 0) := by
    apply listSum_map_congr L
    intro i _
    rw [rightActWith_tensorOne A L1 hnd1 hL1 (f i) (A.e i) j, A.coord_e i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hcongr, listSum_map_ite_eq L hnd j (f j)]
  by_cases hj : j ∈ L
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    exact Classical.byContradiction (fun hne => hj (hf j hne))

private lemma rightHLinear_listSum {k H ι α : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    {φ : (ι → V) → (ι → V)} (hφ : IsRightHLinear A φ)
    (L : List α) (F : α → ι → V) (hF : ∀ a, a ∈ L → HasFinSupp (F a)) (j : ι) :
    φ (fun r => listSum (L.map fun a => F a r)) j =
    listSum (L.map fun a => φ (F a) j) := by
  induction L with
  | nil =>
    have h0 : φ (fun _ => 0) j = 0 := by
      have h := hφ.1 (fun _ => 0) (fun _ => 0) hasFinSupp_zero hasFinSupp_zero j
      have h' : φ (fun _ => 0) j + φ (fun _ => 0) j = φ (fun _ => 0) j + 0 := by
        simpa [add_zero] using h.symm
      exact add_left_cancel h'
    simpa [listSum] using h0
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    have ha := hF a List.mem_cons_self
    have has := hasFinSupp_listSum as F (fun b hb => hF b (List.mem_cons_of_mem a hb))
    rw [hφ.1 (F a) (fun r => listSum (as.map fun b => F b r)) ha has j,
        ih (fun b hb => hF b (List.mem_cons_of_mem a hb))]

private lemma rightHLinear_eq_formula {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    {φ : (ι → V) → (ι → V)} (hφ : IsRightHLinear A φ)
    (hφfin : ∀ f, HasFinSupp f → HasFinSupp (φ f))
    (f : ι → V) (L : List ι) (hnd : L.Nodup) (hL : ∀ i, f i ≠ 0 → i ∈ L) (j : ι) :
    φ f j = listSum (L.map fun i =>
      rightActWith A (hφfin (tensorOne A (f i)) (tensorOne_fin A (f i))).choose
        (φ (tensorOne A (f i))) (A.e i) j) := by
  rcases A.coord_fin 1 with ⟨L1, hnd1, hL1⟩
  have hfEq : f = fun r => listSum (L.map fun i => rightActWith A L1 (tensorOne A (f i)) (A.e i) r) :=
    funext fun r => decomp_finSupp A L1 L hnd1 hL1 hnd f hL r
  conv_lhs => rw [hfEq]
  rw [rightHLinear_listSum A hφ L
    (fun i => rightActWith A L1 (tensorOne A (f i)) (A.e i))
    (fun i _ => rightActWith_fin A L1 (tensorOne A (f i)) (A.e i)) j]
  apply listSum_map_congr L
  intro i _
  have hsupp := (hφfin (tensorOne A (f i)) (tensorOne_fin A (f i))).choose_spec
  exact hφ.2.2 (tensorOne A (f i)) L1
    (hφfin (tensorOne A (f i)) (tensorOne_fin A (f i))).choose
    hnd1 (fun r hr => hL1 r (fun h0 => hr (by simp [tensorOne, h0])))
    hsupp.1 hsupp.2 (A.e i) j

/-! ### Part 5: Constructing `DescentStr` from `ComoduleStr` and Vice Versa -/

private noncomputable def comoduleToFun {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (f : ι → V) (j : ι) : V :=
  open Classical in
  if hf : HasFinSupp f then
    listSum (hf.choose.map fun i =>
      rightActWith A (C.coact_fin (f i)).choose (C.coact (f i)) (A.e i) j)
  else 0

private noncomputable def comoduleInvFun {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (f : ι → V) (j : ι) : V :=
  open Classical in
  if hf : HasFinSupp f then
    listSum (hf.choose.map fun i =>
      listSum ((C.coact_fin (f i)).choose.map fun s =>
        A.coord (A.antipode (A.e s) * A.e i) j • C.coact (f i) s))
  else 0

private lemma comoduleToFun_eq {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (f : ι → V) (L : List ι) (hnd : L.Nodup)
    (hL : ∀ i, f i ≠ 0 → i ∈ L) (j : ι) :
    comoduleToFun A C f j =
    listSum (L.map fun i =>
      rightActWith A (C.coact_fin (f i)).choose (C.coact (f i)) (A.e i) j) := by
  have hf : HasFinSupp f := ⟨L, hnd, hL⟩
  simp only [comoduleToFun, hf, ↓reduceDIte]
  have hcoact0 : ∀ r, C.coact 0 r = 0 := fun r =>
    add_hom_zero (fun v => C.coact v r) (fun u w => C.coact_add u w r)
  apply listSum_nodup_eq hf.choose L hf.choose_spec.1 hnd
  · intro i hi
    apply hf.choose_spec.2 i
    intro h0; apply hi; unfold rightActWith
    exact listSum_map_eq_zero _ _ (fun s _ => by simp [h0, hcoact0])
  · intro i hi
    apply hL i
    intro h0; apply hi; unfold rightActWith
    exact listSum_map_eq_zero _ _ (fun s _ => by simp [h0, hcoact0])

private lemma comoduleInvFun_eq {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (f : ι → V) (L : List ι) (hnd : L.Nodup)
    (hL : ∀ i, f i ≠ 0 → i ∈ L) (j : ι) :
    comoduleInvFun A C f j =
    listSum (L.map fun i =>
      listSum ((C.coact_fin (f i)).choose.map fun s =>
        A.coord (A.antipode (A.e s) * A.e i) j • C.coact (f i) s)) := by
  have hf : HasFinSupp f := ⟨L, hnd, hL⟩
  simp only [comoduleInvFun, hf, ↓reduceDIte]
  have hcoact0 : ∀ r, C.coact 0 r = 0 := fun r =>
    add_hom_zero (fun v => C.coact v r) (fun u w => C.coact_add u w r)
  apply listSum_nodup_eq hf.choose L hf.choose_spec.1 hnd
  · intro i hi
    apply hf.choose_spec.2 i
    intro h0; apply hi
    exact listSum_map_eq_zero _ _ (fun s _ => by simp [h0, hcoact0])
  · intro i hi
    apply hL i
    intro h0; apply hi
    exact listSum_map_eq_zero _ _ (fun s _ => by simp [h0, hcoact0])

private lemma comoduleToFun_fin {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (f : ι → V) (hf : HasFinSupp f) :
    HasFinSupp (comoduleToFun A C f) := by
  rcases hf with ⟨L, hnd, hL⟩
  have hEq : comoduleToFun A C f = fun j =>
      listSum (L.map fun i => rightActWith A (C.coact_fin (f i)).choose (C.coact (f i)) (A.e i) j) :=
    funext fun j => comoduleToFun_eq A C f L hnd hL j
  rw [hEq]
  exact hasFinSupp_listSum L _ (fun i _ => rightActWith_fin A _ (C.coact (f i)) (A.e i))

private lemma comoduleInvFun_fin {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (f : ι → V) (hf : HasFinSupp f) :
    HasFinSupp (comoduleInvFun A C f) := by
  rcases hf with ⟨L, hnd, hL⟩
  have hEq : comoduleInvFun A C f = fun j =>
      listSum (L.map fun i =>
        listSum ((C.coact_fin (f i)).choose.map fun s =>
          A.coord (A.antipode (A.e s) * A.e i) j • C.coact (f i) s)) :=
    funext fun j => comoduleInvFun_eq A C f L hnd hL j
  rw [hEq]
  apply hasFinSupp_listSum L
  intro i _
  apply hasFinSupp_listSum (C.coact_fin (f i)).choose
  intro s _
  rcases A.coord_fin (A.antipode (A.e s) * A.e i) with ⟨Ls, hLsnd, hLs⟩
  exact ⟨Ls, hLsnd, fun j hj => hLs j (fun h0 => hj (by simp [h0]))⟩

private lemma comoduleToFun_tensorOne {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (v : V) :
    comoduleToFun A C (tensorOne A v) = C.coact v := by
  funext j
  rcases A.coord_fin 1 with ⟨L1, hnd1, hL1⟩
  rw [comoduleToFun_eq A C (tensorOne A v) L1 hnd1
    (fun i hi => hL1 i (fun h0 => hi (by simp [tensorOne, h0]))) j]
  let Lv := (C.coact_fin v).choose
  have hLv := (C.coact_fin v).choose_spec
  have hcongr : listSum (L1.map fun i =>
      rightActWith A (C.coact_fin (tensorOne A v i)).choose (C.coact (tensorOne A v i)) (A.e i) j) =
      listSum (L1.map fun i =>
        listSum (Lv.map fun s => (A.coord 1 i * A.coord (A.e s * A.e i) j) • C.coact v s)) := by
    apply listSum_map_congr L1
    intro i _
    rw [rightActWith_nodup_eq A (C.coact_fin (tensorOne A v i)).choose Lv
      (C.coact_fin (tensorOne A v i)).choose_spec.1 hLv.1 (C.coact (tensorOne A v i))
      (C.coact_fin (tensorOne A v i)).choose_spec.2
      (fun s hs => hLv.2 s (fun h0 => hs (by simp [tensorOne, C.coact_smul, h0]))) (A.e i) j]
    unfold rightActWith
    apply listSum_map_congr Lv
    intro s _
    simp only [tensorOne, C.coact_smul, ← mul_smul, mul_comm]
  rw [hcongr, listSum_swap L1 Lv]
  have hstep : listSum (Lv.map fun s =>
      listSum (L1.map fun i => (A.coord 1 i * A.coord (A.e s * A.e i) j) • C.coact v s)) =
      listSum (Lv.map fun s => A.coord (A.e s * 1) j • C.coact v s) := by
    apply listSum_map_congr Lv
    intro s _
    rw [listSum_map_smul_right L1 _ (C.coact v s), coord_mul_basis_right A (A.e s) 1 L1 hnd1 hL1 j]
  rw [hstep]
  exact rightActWith_one A Lv hLv.1 (C.coact v) hLv.2 j

private lemma comoduleToFun_right_linear {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) :
    IsRightHLinear A (comoduleToFun A C) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Additivity
    intro f g hf hg j
    rcases hf with ⟨L₁, _, hL₁⟩
    rcases hg with ⟨L₂, _, hL₂⟩
    rcases exists_union_nodup L₁ L₂ with ⟨U, hUnd, hL₁U, hL₂U⟩
    have hU₁ : ∀ i, f i ≠ 0 → i ∈ U := fun i hi => hL₁U i (hL₁ i hi)
    have hU₂ : ∀ i, g i ≠ 0 → i ∈ U := fun i hi => hL₂U i (hL₂ i hi)
    have hU12 : ∀ i, f i + g i ≠ 0 → i ∈ U := fun i hi => by
      by_cases hfi : f i = 0
      · exact hU₂ i (fun hgi => hi (by simp [hfi, hgi]))
      · exact hU₁ i hfi
    rw [comoduleToFun_eq A C (fun r => f r + g r) U hUnd hU12 j,
        comoduleToFun_eq A C f U hUnd hU₁ j,
        comoduleToFun_eq A C g U hUnd hU₂ j,
        ← listSum_map_add]
    apply listSum_map_congr U
    intro i _
    rcases exists_union_nodup (C.coact_fin (f i)).choose (C.coact_fin (g i)).choose with
      ⟨M, hMnd, hM₁', hM₂'⟩
    have hM₁ : ∀ r, C.coact (f i) r ≠ 0 → r ∈ M := fun r hr =>
      hM₁' r ((C.coact_fin (f i)).choose_spec.2 r hr)
    have hM₂ : ∀ r, C.coact (g i) r ≠ 0 → r ∈ M := fun r hr =>
      hM₂' r ((C.coact_fin (g i)).choose_spec.2 r hr)
    have hM12 : ∀ r, C.coact (f i + g i) r ≠ 0 → r ∈ M := fun r hr => by
      rw [C.coact_add] at hr
      by_cases h1 : C.coact (f i) r = 0
      · exact hM₂ r (fun h2 => hr (by simp [h1, h2]))
      · exact hM₁ r h1
    rw [rightActWith_nodup_eq A _ M (C.coact_fin (f i + g i)).choose_spec.1 hMnd _
          (C.coact_fin (f i + g i)).choose_spec.2 hM12,
        rightActWith_nodup_eq A _ M (C.coact_fin (f i)).choose_spec.1 hMnd _
          (C.coact_fin (f i)).choose_spec.2 hM₁,
        rightActWith_nodup_eq A _ M (C.coact_fin (g i)).choose_spec.1 hMnd _
          (C.coact_fin (g i)).choose_spec.2 hM₂]
    unfold rightActWith
    rw [← listSum_map_add]
    apply listSum_map_congr M
    intro r _
    rw [C.coact_add, smul_add]
  · -- k-linearity
    intro c f hf j
    rcases hf with ⟨L, hnd, hL⟩
    have hL' : ∀ i, c • f i ≠ 0 → i ∈ L := fun i hi => hL i (fun h0 => hi (by simp [h0]))
    rw [comoduleToFun_eq A C (fun r => c • f r) L hnd hL' j,
        comoduleToFun_eq A C f L hnd hL j,
        ← listSum_map_smul]
    apply listSum_map_congr L
    intro i _
    let M := (C.coact_fin (f i)).choose
    have hM := (C.coact_fin (f i)).choose_spec
    rw [rightActWith_nodup_eq A _ M (C.coact_fin (c • f i)).choose_spec.1 hM.1 _
          (C.coact_fin (c • f i)).choose_spec.2
          (fun r hr => hM.2 r (fun h0 => hr (by simp [C.coact_smul, h0])))]
    unfold rightActWith
    rw [← listSum_map_smul]
    apply listSum_map_congr M
    intro r _
    rw [C.coact_smul, smul_comm]
  · -- Right H-linearity
    intro f L L' hnd hL hnd' hL' h j
    rcases rightActWith_fin A L f h with ⟨M, _, hM⟩
    rcases exists_common_supp L (fun i => A.coord (A.e i * h))
      (fun i _ => A.coord_fin (A.e i * h)) with ⟨U₀, _, hU₀⟩
    rcases exists_union_nodup M U₀ with ⟨U, hUnd, hMU, hU₀U⟩
    rw [comoduleToFun_eq A C (rightActWith A L f h) U hUnd (fun r hr => hMU r (hM r hr)) j]
    -- Expand RHS
    rcases exists_common_supp L
      (fun i => rightActWith A (C.coact_fin (f i)).choose (C.coact (f i)) (A.e i))
      (fun i _ => rightActWith_fin A _ (C.coact (f i)) (A.e i)) with ⟨W₀, _, hW₀⟩
    rcases exists_union_nodup L' W₀ with ⟨W, hWnd, hL'W, hW₀W⟩
    have hRHS : rightActWith A L' (comoduleToFun A C f) h j =
        listSum (L.map fun i =>
          rightActWith A (C.coact_fin (f i)).choose (C.coact (f i)) (A.e i * h) j) := by
      rw [rightActWith_nodup_eq A L' W hnd' hWnd (comoduleToFun A C f) hL'
            (fun r hr => hL'W r (hL' r hr)) h j]
      unfold rightActWith
      have h1 : listSum (W.map fun r => A.coord (A.e r * h) j • comoduleToFun A C f r) =
          listSum (W.map fun r => listSum (L.map fun i =>
            A.coord (A.e r * h) j •
              rightActWith A (C.coact_fin (f i)).choose (C.coact (f i)) (A.e i) r)) := by
        apply listSum_map_congr W
        intro r _
        rw [comoduleToFun_eq A C f L hnd hL r, ← listSum_map_smul]
      rw [h1, listSum_swap W L]
      apply listSum_map_congr L
      intro i hi
      exact rightActWith_mul A (C.coact_fin (f i)).choose W hWnd (C.coact (f i))
        (A.e i) h (fun r hr => hW₀W r (hW₀ i hi r hr)) j
    rw [hRHS]
    -- Expand LHS
    rcases exists_common_supp L (fun i => C.coact (f i)) (fun i _ => C.coact_fin (f i)) with
      ⟨S, hSnd, hLS⟩
    have hLHS : listSum (U.map fun r =>
        rightActWith A (C.coact_fin (rightActWith A L f h r)).choose
          (C.coact (rightActWith A L f h r)) (A.e r) j) =
        listSum (U.map fun r => listSum (L.map fun i =>
          A.coord (A.e i * h) r •
            rightActWith A (C.coact_fin (f i)).choose (C.coact (f i)) (A.e r) j)) := by
      apply listSum_map_congr U
      intro r _
      have hcoact_rw : ∀ s, C.coact (rightActWith A L f h r) s =
          listSum (L.map fun i => A.coord (A.e i * h) r • C.coact (f i) s) := by
        intro s
        unfold rightActWith
        have h0 : C.coact 0 s = 0 :=
          add_hom_zero (fun v => C.coact v s) (fun u w => C.coact_add u w s)
        rw [listSum_map_add_hom (fun v => C.coact v s) h0 (fun u w => C.coact_add u w s)]
        apply listSum_map_congr L
        intro i _
        exact C.coact_smul _ _ _
      have hS_act : ∀ s, C.coact (rightActWith A L f h r) s ≠ 0 → s ∈ S := by
        intro s hs
        rw [hcoact_rw s] at hs
        exact Classical.byContradiction fun hns =>
          hs (listSum_map_eq_zero L _ fun i hi => by
            have h0 : C.coact (f i) s = 0 :=
              Classical.byContradiction fun hne => hns (hLS i hi s hne)
            simp [h0])
      rw [rightActWith_nodup_eq A _ S (C.coact_fin _).choose_spec.1 hSnd _
            (C.coact_fin _).choose_spec.2 hS_act]
      have h1 : rightActWith A S (C.coact (rightActWith A L f h r)) (A.e r) j =
          listSum (S.map fun s => listSum (L.map fun i =>
            A.coord (A.e i * h) r • (A.coord (A.e s * A.e r) j • C.coact (f i) s))) := by
        change listSum (S.map fun s => A.coord (A.e s * A.e r) j • C.coact (rightActWith A L f h r) s) = _
        apply listSum_map_congr S
        intro s _
        rw [hcoact_rw s, ← listSum_map_smul]
        apply listSum_map_congr L
        intro i _
        rw [smul_comm]
      rw [h1, listSum_swap S L]
      apply listSum_map_congr L
      intro i hi
      rw [listSum_map_smul S (A.coord (A.e i * h) r) (fun s => A.coord (A.e s * A.e r) j • C.coact (f i) s)]
      congr 1
      exact rightActWith_nodup_eq A S (C.coact_fin (f i)).choose hSnd
        (C.coact_fin (f i)).choose_spec.1 (C.coact (f i))
        (hLS i hi) (C.coact_fin (f i)).choose_spec.2 (A.e r) j
    rw [hLHS, listSum_swap U L]
    apply listSum_map_congr L
    intro i hi
    let Lv := (C.coact_fin (f i)).choose
    have h1 : listSum (U.map fun r => A.coord (A.e i * h) r •
        rightActWith A Lv (C.coact (f i)) (A.e r) j) =
        listSum (U.map fun r => listSum (Lv.map fun s =>
          (A.coord (A.e i * h) r * A.coord (A.e s * A.e r) j) • C.coact (f i) s)) := by
      apply listSum_map_congr U
      intro r _
      unfold rightActWith
      rw [← listSum_map_smul]
      apply listSum_map_congr Lv
      intro s _
      rw [← mul_smul]
    rw [h1, listSum_swap U Lv]
    unfold rightActWith
    apply listSum_map_congr Lv
    intro s _
    rw [listSum_map_smul_right U _ (C.coact (f i) s),
        coord_mul_basis_right A (A.e s) (A.e i * h) U hUnd
          (fun r hr => hU₀U r (hU₀ i hi r hr)) j]

private lemma comoduleInvFun_add {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (f g : ι → V) (hf : HasFinSupp f) (hg : HasFinSupp g) (j : ι) :
    comoduleInvFun A C (fun r => f r + g r) j = comoduleInvFun A C f j + comoduleInvFun A C g j := by
  rcases hf with ⟨L₁, _, hL₁⟩
  rcases hg with ⟨L₂, _, hL₂⟩
  rcases exists_union_nodup L₁ L₂ with ⟨U, hUnd, hL₁U, hL₂U⟩
  have hU₁ : ∀ i, f i ≠ 0 → i ∈ U := fun i hi => hL₁U i (hL₁ i hi)
  have hU₂ : ∀ i, g i ≠ 0 → i ∈ U := fun i hi => hL₂U i (hL₂ i hi)
  have hU12 : ∀ i, f i + g i ≠ 0 → i ∈ U := fun i hi => by
    by_cases hfi : f i = 0
    · exact hU₂ i (fun hgi => hi (by simp [hfi, hgi]))
    · exact hU₁ i hfi
  rw [comoduleInvFun_eq A C (fun r => f r + g r) U hUnd hU12 j,
      comoduleInvFun_eq A C f U hUnd hU₁ j,
      comoduleInvFun_eq A C g U hUnd hU₂ j,
      ← listSum_map_add]
  apply listSum_map_congr U
  intro i _
  rcases exists_union_nodup (C.coact_fin (f i)).choose (C.coact_fin (g i)).choose with
    ⟨M, hMnd, hM₁', hM₂'⟩
  have hM₁ : ∀ r, C.coact (f i) r ≠ 0 → r ∈ M := fun r hr =>
    hM₁' r ((C.coact_fin (f i)).choose_spec.2 r hr)
  have hM₂ : ∀ r, C.coact (g i) r ≠ 0 → r ∈ M := fun r hr =>
    hM₂' r ((C.coact_fin (g i)).choose_spec.2 r hr)
  have hM12 : ∀ r, C.coact (f i + g i) r ≠ 0 → r ∈ M := fun r hr => by
    rw [C.coact_add] at hr
    by_cases h1 : C.coact (f i) r = 0
    · exact hM₂ r (fun h2 => hr (by simp [h1, h2]))
    · exact hM₁ r h1
  rw [listSum_nodup_eq _ M (C.coact_fin (f i + g i)).choose_spec.1 hMnd _
        (fun s hs => (C.coact_fin (f i + g i)).choose_spec.2 s (fun h0 => hs (by simp [h0])))
        (fun s hs => hM12 s (fun h0 => hs (by simp [h0]))),
      listSum_nodup_eq _ M (C.coact_fin (f i)).choose_spec.1 hMnd _
        (fun s hs => (C.coact_fin (f i)).choose_spec.2 s (fun h0 => hs (by simp [h0])))
        (fun s hs => hM₁ s (fun h0 => hs (by simp [h0]))),
      listSum_nodup_eq _ M (C.coact_fin (g i)).choose_spec.1 hMnd _
        (fun s hs => (C.coact_fin (g i)).choose_spec.2 s (fun h0 => hs (by simp [h0])))
        (fun s hs => hM₂ s (fun h0 => hs (by simp [h0]))),
      ← listSum_map_add]
  apply listSum_map_congr M
  intro s _
  rw [C.coact_add, smul_add]

private lemma comoduleInvFun_listSum {k H ι α : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (L : List α) (F : α → ι → V) (hF : ∀ a, a ∈ L → HasFinSupp (F a))
    (j : ι) :
    comoduleInvFun A C (fun r => listSum (L.map fun a => F a r)) j =
    listSum (L.map fun a => comoduleInvFun A C (F a) j) := by
  induction L with
  | nil =>
    simp only [List.map_nil, listSum]
    rw [comoduleInvFun_eq A C (fun _ => 0) [] List.nodup_nil (fun _ h => absurd rfl h) j]
    rfl
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    have ha := hF a List.mem_cons_self
    have has := hasFinSupp_listSum as F (fun b hb => hF b (List.mem_cons_of_mem a hb))
    rw [comoduleInvFun_add A C (F a) (fun r => listSum (as.map fun b => F b r)) ha has j,
        ih (fun b hb => hF b (List.mem_cons_of_mem a hb))]

private lemma comoduleInvFun_left_inv_basis {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (v : V) (m j : ι) :
    comoduleInvFun A C (rightActWith A (C.coact_fin v).choose (C.coact v) (A.e m)) j =
    if m = j then v else 0 := by
  let Lv := (C.coact_fin v).choose
  have hLv := (C.coact_fin v).choose_spec
  rcases exists_common_supp Lv (fun s => A.coord (A.e s * A.e m))
    (fun s _ => A.coord_fin (A.e s * A.e m)) with ⟨U₁, _, hU₁⟩
  rcases exists_common_supp Lv (fun s => A.comul (A.e s))
    (fun s _ => A.comul_fin (A.e s)) with ⟨U₂, _, hU₂⟩
  rcases exists_union_nodup U₁ U₂ with ⟨U₁₂, _, h1_12, h2_12⟩
  rcases exists_union_nodup Lv U₁₂ with ⟨U, hUnd, hLvU, h12U⟩
  have hU1 : ∀ s, s ∈ Lv → ∀ r, A.coord (A.e s * A.e m) r ≠ 0 → r ∈ U :=
    fun s hs r hr => h12U r (h1_12 r (hU₁ s hs r hr))
  have hU2 : ∀ s, s ∈ Lv → ∀ r, A.comul (A.e s) r ≠ 0 → r ∈ U :=
    fun s hs r hr => h12U r (h2_12 r (hU₂ s hs r hr))
  have hact_supp : ∀ r, rightActWith A Lv (C.coact v) (A.e m) r ≠ 0 → r ∈ U := fun r hr =>
    Classical.byContradiction fun hnr =>
      hr (listSum_map_eq_zero Lv _ fun s hs => by
        have h0 : A.coord (A.e s * A.e m) r = 0 :=
          Classical.byContradiction fun hne => hnr (hU1 s hs r hne)
        simp [h0])
  rw [comoduleInvFun_eq A C _ U hUnd hact_supp j]
  -- Common support S for C.coact (C.coact v s) (s ∈ Lv) and A.coord (A.comul (A.e i) s) (i ∈ Lv, s ∈ U)
  rcases exists_common_supp Lv (fun s => C.coact (C.coact v s))
    (fun s _ => C.coact_fin (C.coact v s)) with ⟨S₁, _, hS₁⟩
  rcases exists_common_supp (Lv.flatMap fun i => U.map fun s => (i, s))
    (fun p => A.coord (A.comul (A.e p.1) p.2))
    (fun p _ => A.coord_fin (A.comul (A.e p.1) p.2)) with ⟨S₂, _, hS₂⟩
  rcases exists_union_nodup S₁ S₂ with ⟨S, hSnd, hS₁S, hS₂S⟩
  have hS1 : ∀ s, s ∈ Lv → ∀ t, C.coact (C.coact v s) t ≠ 0 → t ∈ S :=
    fun s hs t ht => hS₁S t (hS₁ s hs t ht)
  have hS2 : ∀ i, i ∈ Lv → ∀ s, s ∈ U → ∀ t, A.coord (A.comul (A.e i) s) t ≠ 0 → t ∈ S :=
    fun i hi s hs t ht => hS₂S t (hS₂ (i, s) (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨s, hs, rfl⟩⟩) t ht)
  -- Step 1: expand C.coact (rightActWith ...) over U, S, Lv
  have hStep1 : listSum (U.map fun r =>
      listSum ((C.coact_fin (rightActWith A Lv (C.coact v) (A.e m) r)).choose.map fun t =>
        A.coord (A.antipode (A.e t) * A.e r) j •
          C.coact (rightActWith A Lv (C.coact v) (A.e m) r) t)) =
      listSum (U.map fun r => listSum (S.map fun t => listSum (Lv.map fun s =>
        (A.coord (A.e s * A.e m) r * A.coord (A.antipode (A.e t) * A.e r) j) •
          C.coact (C.coact v s) t))) := by
    apply listSum_map_congr U
    intro r _
    have hcoact_rw : ∀ t, C.coact (rightActWith A Lv (C.coact v) (A.e m) r) t =
        listSum (Lv.map fun s => A.coord (A.e s * A.e m) r • C.coact (C.coact v s) t) := by
      intro t; unfold rightActWith
      have h0 : C.coact 0 t = 0 := add_hom_zero (fun w => C.coact w t) (fun u w => C.coact_add u w t)
      rw [listSum_map_add_hom (fun w => C.coact w t) h0 (fun u w => C.coact_add u w t)]
      exact listSum_map_congr Lv _ _ (fun s _ => C.coact_smul _ _ _)
    have hS_cov : ∀ t, C.coact (rightActWith A Lv (C.coact v) (A.e m) r) t ≠ 0 → t ∈ S := by
      intro t ht; rw [hcoact_rw t] at ht
      exact Classical.byContradiction fun hnt =>
        ht (listSum_map_eq_zero Lv _ fun s hs => by
          have h0 : C.coact (C.coact v s) t = 0 :=
            Classical.byContradiction fun hne => hnt (hS1 s hs t hne)
          simp [h0])
    rw [listSum_nodup_eq _ S (C.coact_fin _).choose_spec.1 hSnd _
      (fun t ht => (C.coact_fin _).choose_spec.2 t (fun h0 => ht (by simp [h0])))
      (fun t ht => hS_cov t (fun h0 => ht (by simp [h0])))]
    apply listSum_map_congr S
    intro t _
    rw [hcoact_rw t, ← listSum_map_smul]
    exact listSum_map_congr Lv _ _ (fun s _ => by rw [← mul_smul, mul_comm])
  rw [hStep1]
  -- Step 2: collapse the U-sum using coord_mul_basis_right
  have hStep2 : listSum (U.map fun r => listSum (S.map fun t => listSum (Lv.map fun s =>
      (A.coord (A.e s * A.e m) r * A.coord (A.antipode (A.e t) * A.e r) j) •
        C.coact (C.coact v s) t))) =
      listSum (Lv.map fun s => listSum (S.map fun t =>
        A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j • C.coact (C.coact v s) t)) := by
    have hA := listSum_map_congr U _ _ (fun r _ => listSum_swap S Lv
      (fun t s => (A.coord (A.e s * A.e m) r * A.coord (A.antipode (A.e t) * A.e r) j) •
        C.coact (C.coact v s) t))
    rw [hA, listSum_swap U Lv]
    apply listSum_map_congr Lv
    intro s hs
    rw [listSum_swap U S]
    apply listSum_map_congr S
    intro t _
    rw [listSum_map_smul_right U _ (C.coact (C.coact v s) t),
        coord_mul_basis_right A (A.antipode (A.e t)) (A.e s * A.e m) U hUnd (hU1 s hs) j]
  rw [hStep2]
  -- Step 3: widen s from Lv to U (since C.coact v s = 0 outside Lv), then apply coassoc
  have hcoact0 : ∀ t, C.coact 0 t = 0 := fun t =>
    add_hom_zero (fun w => C.coact w t) (fun u w => C.coact_add u w t)
  have hWiden : listSum (Lv.map fun s => listSum (S.map fun t =>
      A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j • C.coact (C.coact v s) t)) =
      listSum (U.map fun s => listSum (S.map fun t =>
        A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j • C.coact (C.coact v s) t)) := by
    apply listSum_nodup_eq Lv U hLv.1 hUnd
    · intro s hs
      exact hLv.2 s (fun h0 => hs (listSum_map_eq_zero S _ fun t _ => by simp [h0, hcoact0]))
    · intro s hs
      exact hLvU s (hLv.2 s (fun h0 => hs (listSum_map_eq_zero S _ fun t _ => by simp [h0, hcoact0])))
  rw [hWiden]
  -- Expand C.coact (C.coact v s) t via coassoc, swap to outer i ∈ Lv
  have hStep3 : listSum (U.map fun s => listSum (S.map fun t =>
      A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j • C.coact (C.coact v s) t)) =
      listSum (Lv.map fun i => listSum (U.map fun s => listSum (S.map fun t =>
        (A.coord (A.comul (A.e i) s) t * A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j) •
          C.coact v i))) := by
    have hA : listSum (U.map fun s => listSum (S.map fun t =>
        A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j • C.coact (C.coact v s) t)) =
        listSum (U.map fun s => listSum (Lv.map fun i => listSum (S.map fun t =>
          (A.coord (A.comul (A.e i) s) t * A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j) •
            C.coact v i))) := by
      apply listSum_map_congr U
      intro s _
      have hB : listSum (S.map fun t =>
          A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j • C.coact (C.coact v s) t) =
          listSum (S.map fun t => listSum (Lv.map fun i =>
            (A.coord (A.comul (A.e i) s) t * A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j) •
              C.coact v i)) := by
        apply listSum_map_congr S
        intro t _
        rw [C.coact_coassoc v Lv hLv.1 hLv.2 t s, ← listSum_map_smul]
        exact listSum_map_congr Lv _ _ (fun i _ => by rw [← mul_smul, mul_comm])
      rw [hB, listSum_swap S Lv]
    rw [hA, listSum_swap U Lv]
  rw [hStep3]
  -- Step 4: collapse S-sum via coord_antipode_mul_basis, then U-sum via A.antipode_left
  have hStep4 : listSum (Lv.map fun i => listSum (U.map fun s => listSum (S.map fun t =>
      (A.coord (A.comul (A.e i) s) t * A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j) •
        C.coact v i))) =
      A.coord (A.e m) j • listSum (Lv.map fun i => A.counit (A.e i) • C.coact v i) := by
    rw [← listSum_map_smul]
    apply listSum_map_congr Lv
    intro i hi
    have hInner : listSum (U.map fun s => listSum (S.map fun t =>
        (A.coord (A.comul (A.e i) s) t * A.coord (A.antipode (A.e t) * (A.e s * A.e m)) j) •
          C.coact v i)) =
        listSum (U.map fun s =>
          A.coord (A.antipode (A.comul (A.e i) s) * A.e s * A.e m) j • C.coact v i) := by
      apply listSum_map_congr U
      intro s hs
      rw [listSum_map_smul_right S _ (C.coact v i),
          coord_antipode_mul_basis A (A.comul (A.e i) s) (A.e s * A.e m) S hSnd (hS2 i hi s hs) j,
          mul_assoc]
    rw [hInner, listSum_map_smul_right U _ (C.coact v i)]
    rw [← coord_listSum A U (fun s => A.antipode (A.comul (A.e i) s) * A.e s * A.e m) j,
        listSum_map_mul_right U (fun s => A.antipode (A.comul (A.e i) s) * A.e s) (A.e m),
        A.antipode_left (A.e i) U hUnd (hU2 i hi),
        A.smul_mul, one_mul, A.coord_smul, mul_comm, mul_smul]
  rw [hStep4, C.coact_counit v Lv hLv.1 hLv.2, A.coord_e m j]
  by_cases hmj : m = j
  · subst hmj; simp
  · simp [hmj]

private lemma comoduleInvFun_right_inv_basis {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) (v : V) (m j : ι) :
    comoduleToFun A C (fun r => listSum ((C.coact_fin v).choose.map fun s =>
      A.coord (A.antipode (A.e s) * A.e m) r • C.coact v s)) j =
    if m = j then v else 0 := by
  let Lv := (C.coact_fin v).choose
  have hLv := (C.coact_fin v).choose_spec
  rcases exists_common_supp Lv (fun s => A.coord (A.antipode (A.e s) * A.e m))
    (fun s _ => A.coord_fin (A.antipode (A.e s) * A.e m)) with ⟨U₁, _, hU₁⟩
  rcases exists_common_supp Lv (fun s => A.comul (A.e s))
    (fun s _ => A.comul_fin (A.e s)) with ⟨U₂, _, hU₂⟩
  rcases exists_union_nodup U₁ U₂ with ⟨U₁₂, _, h1_12, h2_12⟩
  rcases exists_union_nodup Lv U₁₂ with ⟨U, hUnd, hLvU, h12U⟩
  have hU1 : ∀ s, s ∈ Lv → ∀ r, A.coord (A.antipode (A.e s) * A.e m) r ≠ 0 → r ∈ U :=
    fun s hs r hr => h12U r (h1_12 r (hU₁ s hs r hr))
  have hU2 : ∀ s, s ∈ Lv → ∀ r, A.comul (A.e s) r ≠ 0 → r ∈ U :=
    fun s hs r hr => h12U r (h2_12 r (hU₂ s hs r hr))
  let g : ι → V := fun r => listSum (Lv.map fun s => A.coord (A.antipode (A.e s) * A.e m) r • C.coact v s)
  have hg_supp : ∀ r, g r ≠ 0 → r ∈ U := fun r hr =>
    Classical.byContradiction fun hnr =>
      hr (listSum_map_eq_zero Lv _ fun s hs => by
        have h0 : A.coord (A.antipode (A.e s) * A.e m) r = 0 :=
          Classical.byContradiction fun hne => hnr (hU1 s hs r hne)
        simp [h0])
  change comoduleToFun A C g j = _
  rw [comoduleToFun_eq A C g U hUnd hg_supp j]
  rcases exists_common_supp Lv (fun s => C.coact (C.coact v s))
    (fun s _ => C.coact_fin (C.coact v s)) with ⟨S₁, _, hS₁⟩
  rcases exists_common_supp (Lv.flatMap fun i => U.map fun s => (i, s))
    (fun p => A.coord (A.comul (A.e p.1) p.2))
    (fun p _ => A.coord_fin (A.comul (A.e p.1) p.2)) with ⟨S₂, _, hS₂⟩
  rcases exists_union_nodup S₁ S₂ with ⟨S, hSnd, hS₁S, hS₂S⟩
  have hS1 : ∀ s, s ∈ Lv → ∀ t, C.coact (C.coact v s) t ≠ 0 → t ∈ S :=
    fun s hs t ht => hS₁S t (hS₁ s hs t ht)
  have hS2 : ∀ i, i ∈ Lv → ∀ s, s ∈ U → ∀ t, A.coord (A.comul (A.e i) s) t ≠ 0 → t ∈ S :=
    fun i hi s hs t ht => hS₂S t (hS₂ (i, s) (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨s, hs, rfl⟩⟩) t ht)
  -- Step 1: expand C.coact (g r)
  have hStep1 : listSum (U.map fun r =>
      rightActWith A (C.coact_fin (g r)).choose (C.coact (g r)) (A.e r) j) =
      listSum (U.map fun r => listSum (S.map fun t => listSum (Lv.map fun s =>
        (A.coord (A.antipode (A.e s) * A.e m) r * A.coord (A.e t * A.e r) j) •
          C.coact (C.coact v s) t))) := by
    apply listSum_map_congr U
    intro r _
    have hcoact_rw : ∀ t, C.coact (g r) t =
        listSum (Lv.map fun s => A.coord (A.antipode (A.e s) * A.e m) r • C.coact (C.coact v s) t) := by
      intro t
      have h0 : C.coact 0 t = 0 := add_hom_zero (fun w => C.coact w t) (fun u w => C.coact_add u w t)
      rw [listSum_map_add_hom (fun w => C.coact w t) h0 (fun u w => C.coact_add u w t)]
      exact listSum_map_congr Lv _ _ (fun s _ => C.coact_smul _ _ _)
    have hS_cov : ∀ t, C.coact (g r) t ≠ 0 → t ∈ S := by
      intro t ht; rw [hcoact_rw t] at ht
      exact Classical.byContradiction fun hnt =>
        ht (listSum_map_eq_zero Lv _ fun s hs => by
          have h0 : C.coact (C.coact v s) t = 0 :=
            Classical.byContradiction fun hne => hnt (hS1 s hs t hne)
          simp [h0])
    rw [rightActWith_nodup_eq A _ S (C.coact_fin _).choose_spec.1 hSnd _
          (C.coact_fin _).choose_spec.2 hS_cov]
    unfold rightActWith
    apply listSum_map_congr S
    intro t _
    rw [hcoact_rw t, ← listSum_map_smul]
    exact listSum_map_congr Lv _ _ (fun s _ => by rw [← mul_smul, mul_comm])
  rw [hStep1]
  -- Step 2: collapse U-sum via coord_mul_basis_right
  have hStep2 : listSum (U.map fun r => listSum (S.map fun t => listSum (Lv.map fun s =>
      (A.coord (A.antipode (A.e s) * A.e m) r * A.coord (A.e t * A.e r) j) •
        C.coact (C.coact v s) t))) =
      listSum (Lv.map fun s => listSum (S.map fun t =>
        A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j • C.coact (C.coact v s) t)) := by
    have hA := listSum_map_congr U _ _ (fun r _ => listSum_swap S Lv
      (fun t s => (A.coord (A.antipode (A.e s) * A.e m) r * A.coord (A.e t * A.e r) j) •
        C.coact (C.coact v s) t))
    rw [hA, listSum_swap U Lv]
    apply listSum_map_congr Lv
    intro s hs
    rw [listSum_swap U S]
    apply listSum_map_congr S
    intro t _
    rw [listSum_map_smul_right U _ (C.coact (C.coact v s) t),
        coord_mul_basis_right A (A.e t) (A.antipode (A.e s) * A.e m) U hUnd (hU1 s hs) j]
  rw [hStep2]
  -- Step 3: widen s from Lv to U, then apply coassoc
  have hcoact0 : ∀ t, C.coact 0 t = 0 := fun t =>
    add_hom_zero (fun w => C.coact w t) (fun u w => C.coact_add u w t)
  have hWiden : listSum (Lv.map fun s => listSum (S.map fun t =>
      A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j • C.coact (C.coact v s) t)) =
      listSum (U.map fun s => listSum (S.map fun t =>
        A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j • C.coact (C.coact v s) t)) := by
    apply listSum_nodup_eq Lv U hLv.1 hUnd
    · intro s hs
      exact hLv.2 s (fun h0 => hs (listSum_map_eq_zero S _ fun t _ => by simp [h0, hcoact0]))
    · intro s hs
      exact hLvU s (hLv.2 s (fun h0 => hs (listSum_map_eq_zero S _ fun t _ => by simp [h0, hcoact0])))
  rw [hWiden]
  have hStep3 : listSum (U.map fun s => listSum (S.map fun t =>
      A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j • C.coact (C.coact v s) t)) =
      listSum (Lv.map fun i => listSum (U.map fun s => listSum (S.map fun t =>
        (A.coord (A.comul (A.e i) s) t * A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j) •
          C.coact v i))) := by
    have hA : listSum (U.map fun s => listSum (S.map fun t =>
        A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j • C.coact (C.coact v s) t)) =
        listSum (U.map fun s => listSum (Lv.map fun i => listSum (S.map fun t =>
          (A.coord (A.comul (A.e i) s) t * A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j) •
            C.coact v i))) := by
      apply listSum_map_congr U
      intro s _
      have hB : listSum (S.map fun t =>
          A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j • C.coact (C.coact v s) t) =
          listSum (S.map fun t => listSum (Lv.map fun i =>
            (A.coord (A.comul (A.e i) s) t * A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j) •
              C.coact v i)) := by
        apply listSum_map_congr S
        intro t _
        rw [C.coact_coassoc v Lv hLv.1 hLv.2 t s, ← listSum_map_smul]
        exact listSum_map_congr Lv _ _ (fun i _ => by rw [← mul_smul, mul_comm])
      rw [hB, listSum_swap S Lv]
    rw [hA, listSum_swap U Lv]
  rw [hStep3]
  -- Step 4: collapse S-sum via coord_mul_basis_left, then U-sum via A.antipode_right
  have hStep4 : listSum (Lv.map fun i => listSum (U.map fun s => listSum (S.map fun t =>
      (A.coord (A.comul (A.e i) s) t * A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j) •
        C.coact v i))) =
      A.coord (A.e m) j • listSum (Lv.map fun i => A.counit (A.e i) • C.coact v i) := by
    rw [← listSum_map_smul]
    apply listSum_map_congr Lv
    intro i hi
    have hInner : listSum (U.map fun s => listSum (S.map fun t =>
        (A.coord (A.comul (A.e i) s) t * A.coord (A.e t * (A.antipode (A.e s) * A.e m)) j) •
          C.coact v i)) =
        listSum (U.map fun s =>
          A.coord (A.comul (A.e i) s * A.antipode (A.e s) * A.e m) j • C.coact v i) := by
      apply listSum_map_congr U
      intro s hs
      rw [listSum_map_smul_right S _ (C.coact v i),
          coord_mul_basis_left A (A.comul (A.e i) s) (A.antipode (A.e s) * A.e m) S hSnd
            (hS2 i hi s hs) j, mul_assoc]
    rw [hInner, listSum_map_smul_right U _ (C.coact v i)]
    rw [← coord_listSum A U (fun s => A.comul (A.e i) s * A.antipode (A.e s) * A.e m) j,
        listSum_map_mul_right U (fun s => A.comul (A.e i) s * A.antipode (A.e s)) (A.e m),
        A.antipode_right (A.e i) U hUnd (hU2 i hi),
        A.smul_mul, one_mul, A.coord_smul, mul_comm, mul_smul]
  rw [hStep4, C.coact_counit v Lv hLv.1 hLv.2, A.coord_e m j]
  by_cases hmj : m = j
  · subst hmj; simp
  · simp [hmj]

private lemma comodule_to_descent {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (C : ComoduleStr A V) :
    ∃ D : DescentStr A V, ∀ v, D.toFun (tensorOne A v) = C.coact v := by
  refine ⟨⟨comoduleToFun A C, comoduleInvFun A C,
    comoduleToFun_fin A C, comoduleInvFun_fin A C, ?_, ?_,
    comoduleToFun_right_linear A C, ?_, ?_⟩, comoduleToFun_tensorOne A C⟩
  · -- left_inv
    intro f hf
    funext j
    rcases hf with ⟨L, hnd, hL⟩
    have htf : comoduleToFun A C f = fun r => listSum (L.map fun m =>
        rightActWith A (C.coact_fin (f m)).choose (C.coact (f m)) (A.e m) r) :=
      funext fun r => comoduleToFun_eq A C f L hnd hL r
    rw [htf, comoduleInvFun_listSum A C L _ (fun m _ => rightActWith_fin A _ (C.coact (f m)) (A.e m)) j]
    have hcongr : listSum (L.map fun m =>
        comoduleInvFun A C (rightActWith A (C.coact_fin (f m)).choose (C.coact (f m)) (A.e m)) j) =
        listSum (L.map fun m => if m = j then f j else 0) :=
      listSum_map_congr L _ _ (fun m _ => by
        rw [comoduleInvFun_left_inv_basis A C (f m) m j]
        by_cases hmj : m = j
        · subst hmj; simp
        · simp [hmj])
    rw [hcongr, listSum_map_ite_eq L hnd j (f j)]
    by_cases hj : j ∈ L
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact (Classical.byContradiction fun hne => hj (hL j hne)).symm
  · -- right_inv
    intro f hf
    funext j
    rcases hf with ⟨L, hnd, hL⟩
    have hif : comoduleInvFun A C f = fun r => listSum (L.map fun m =>
        listSum ((C.coact_fin (f m)).choose.map fun s =>
          A.coord (A.antipode (A.e s) * A.e m) r • C.coact (f m) s)) :=
      funext fun r => comoduleInvFun_eq A C f L hnd hL r
    rw [hif, rightHLinear_listSum A (comoduleToFun_right_linear A C) L _ (fun m _ => by
      apply hasFinSupp_listSum (C.coact_fin (f m)).choose
      intro s _
      rcases A.coord_fin (A.antipode (A.e s) * A.e m) with ⟨Ls, hLsnd, hLs⟩
      exact ⟨Ls, hLsnd, fun r hr => hLs r (fun h0 => hr (by simp [h0]))⟩) j]
    have hcongr : listSum (L.map fun m => comoduleToFun A C
        (fun r => listSum ((C.coact_fin (f m)).choose.map fun s =>
          A.coord (A.antipode (A.e s) * A.e m) r • C.coact (f m) s)) j) =
        listSum (L.map fun m => if m = j then f j else 0) :=
      listSum_map_congr L _ _ (fun m _ => by
        rw [comoduleInvFun_right_inv_basis A C (f m) m j]
        by_cases hmj : m = j
        · subst hmj; simp
        · simp [hmj])
    rw [hcongr, listSum_map_ite_eq L hnd j (f j)]
    by_cases hj : j ∈ L
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact (Classical.byContradiction fun hne => hj (hL j hne)).symm
  · -- counit
    intro v L hnd hL
    rw [comoduleToFun_tensorOne A C v] at hL ⊢
    exact C.coact_counit v L hnd hL
  · -- cocycle
    intro v L hnd hL j l
    rw [comoduleToFun_tensorOne A C v] at hL ⊢
    rw [comoduleToFun_tensorOne A C (C.coact v l)]
    exact C.coact_coassoc v L hnd hL j l

private lemma descent_to_comodule {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (D : DescentStr A V) :
    ∃ C : ComoduleStr A V, ∀ v, C.coact v = D.toFun (tensorOne A v) := by
  refine ⟨⟨fun v => D.toFun (tensorOne A v),
    fun v => D.fin (tensorOne A v) (tensorOne_fin A v), ?_, ?_, D.counit, D.cocycle⟩,
    fun _ => rfl⟩
  · intro v w i
    have hEq : tensorOne A (v + w) = fun j => tensorOne A v j + tensorOne A w j :=
      funext fun j => smul_add (A.coord 1 j) v w
    rw [hEq]
    exact D.right_linear.1 (tensorOne A v) (tensorOne A w) (tensorOne_fin A v) (tensorOne_fin A w) i
  · intro c v i
    have hEq : tensorOne A (c • v) = fun j => c • tensorOne A v j :=
      funext fun j => smul_comm (A.coord 1 j) c v
    rw [hEq]
    exact D.right_linear.2.1 c (tensorOne A v) (tensorOne_fin A v) i

private lemma descent_unique {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι) {V : Type} [AddCommGroup V] [Module k V]
    (D₁ D₂ : DescentStr A V)
    (hagree : ∀ v, D₁.toFun (tensorOne A v) = D₂.toFun (tensorOne A v))
    (f : ι → V) (hf : HasFinSupp f) :
    D₁.toFun f = D₂.toFun f ∧ D₁.invFun f = D₂.invFun f := by
  have hto : ∀ g, HasFinSupp g → D₁.toFun g = D₂.toFun g := by
    intro g ⟨L, hnd, hL⟩
    funext j
    rw [rightHLinear_eq_formula A D₁.right_linear D₁.fin g L hnd hL j,
        rightHLinear_eq_formula A D₂.right_linear D₂.fin g L hnd hL j]
    apply listSum_map_congr L
    intro i _
    have h1 := (D₁.fin (tensorOne A (g i)) (tensorOne_fin A (g i))).choose_spec
    have h2 := (D₂.fin (tensorOne A (g i)) (tensorOne_fin A (g i))).choose_spec
    generalize (D₁.fin (tensorOne A (g i)) (tensorOne_fin A (g i))).choose = L1 at h1 ⊢
    generalize (D₂.fin (tensorOne A (g i)) (tensorOne_fin A (g i))).choose = L2 at h2 ⊢
    rw [hagree (g i)] at h1 ⊢
    exact rightActWith_nodup_eq A L1 L2 h1.1 h2.1 _ h1.2 h2.2 (A.e i) j
  refine ⟨hto f hf, ?_⟩
  have h1 : D₁.toFun (D₂.invFun f) = f := by
    rw [hto (D₂.invFun f) (D₂.inv_fin f hf), D₂.right_inv f hf]
  have h2 := congrArg D₁.invFun h1
  rw [D₁.left_inv (D₂.invFun f) (D₂.inv_fin f hf)] at h2
  exact h2.symm

private lemma hom_iff {k H ι : Type} [CommRing k] [CommRing H] [Module k H]
    [DecidableEq ι] (A : FreeHopfAlgebra k H ι)
    {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (CV : ComoduleStr A V) (CW : ComoduleStr A W)
    (DV : DescentStr A V) (DW : DescentStr A W)
    (hV : ∀ v, DV.toFun (tensorOne A v) = CV.coact v)
    (hW : ∀ w, DW.toFun (tensorOne A w) = CW.coact w)
    (f : V → W) :
    IsComoduleHom CV CW f ↔ IsDescentHom DV DW f := by
  constructor
  · rintro ⟨hfadd, hfsmul, hfco⟩
    refine ⟨hfadd, hfsmul, fun g hg j => ?_⟩
    have hf0 : f 0 = 0 := add_hom_zero f hfadd
    rcases hg with ⟨L, hnd, hL⟩
    have hL' : ∀ i, f (g i) ≠ 0 → i ∈ L := fun i hi => hL i (fun h0 => hi (by rw [h0, hf0]))
    rw [rightHLinear_eq_formula A DW.right_linear DW.fin (fun r => f (g r)) L hnd hL' j,
        rightHLinear_eq_formula A DV.right_linear DV.fin g L hnd hL j,
        listSum_map_add_hom f hf0 hfadd L]
    apply listSum_map_congr L
    intro i _
    have h1 := (DW.fin (tensorOne A (f (g i))) (tensorOne_fin A (f (g i)))).choose_spec
    have h2 := (DV.fin (tensorOne A (g i)) (tensorOne_fin A (g i))).choose_spec
    generalize (DW.fin (tensorOne A (f (g i))) (tensorOne_fin A (f (g i)))).choose = L1 at h1 ⊢
    generalize (DV.fin (tensorOne A (g i)) (tensorOne_fin A (g i))).choose = L2 at h2 ⊢
    rw [hW (f (g i))] at h1 ⊢
    rw [hV (g i)] at h2 ⊢
    have hco' : ∀ s, CW.coact (f (g i)) s = f (CV.coact (g i) s) := fun s => hfco (g i) s
    have hsupp2 : ∀ s, CW.coact (f (g i)) s ≠ 0 → s ∈ L2 :=
      fun s hs => h2.2 s (fun h0 => hs (by rw [hco' s, h0, hf0]))
    rw [rightActWith_nodup_eq A L1 L2 h1.1 h2.1 _ h1.2 hsupp2 (A.e i) j]
    unfold rightActWith
    rw [listSum_map_add_hom f hf0 hfadd]
    apply listSum_map_congr
    intro s _
    rw [hfsmul, hco' s]
  · rintro ⟨hfadd, hfsmul, hfdesc⟩
    refine ⟨hfadd, hfsmul, fun x i => ?_⟩
    rw [← hW (f x), ← hV x]
    have hEq : tensorOne A (f x) = fun r => f (tensorOne A x r) :=
      funext fun r => (hfsmul (A.coord 1 r) x).symm
    rw [hEq]
    exact hfdesc (tensorOne A x) (tensorOne_fin A x) i

/-! ### Part 6: Main Theorem -/

private theorem solution_aux :
    ∀ (k H ι : Type) [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
      (A : FreeHopfAlgebra k H ι),
      (∀ (V : Type) [AddCommGroup V] [Module k V] (C : ComoduleStr A V) (v : V),
        ∃ W : V → Prop, IsSubcomodule C W ∧ IsFinSpanned (k := k) W ∧ W v) ∧
      (∀ (V : Type) [AddCommGroup V] [Module k V] (C : ComoduleStr A V),
        IsCompactComodule C ↔ IsFinGenModule k V) ∧
      (∀ (V : Type) [AddCommGroup V] [Module k V],
        (∀ C : ComoduleStr A V, ∃ D : DescentStr A V,
          ∀ v, D.toFun (tensorOne A v) = C.coact v) ∧
        (∀ D : DescentStr A V, ∃ C : ComoduleStr A V,
          ∀ v, C.coact v = D.toFun (tensorOne A v)) ∧
        (∀ D₁ D₂ : DescentStr A V,
          (∀ v, D₁.toFun (tensorOne A v) = D₂.toFun (tensorOne A v)) →
          ∀ f, HasFinSupp f → D₁.toFun f = D₂.toFun f ∧ D₁.invFun f = D₂.invFun f)) ∧
      (∀ (V W : Type) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        (CV : ComoduleStr A V) (CW : ComoduleStr A W)
        (DV : DescentStr A V) (DW : DescentStr A W),
        (∀ v, DV.toFun (tensorOne A v) = CV.coact v) →
        (∀ w, DW.toFun (tensorOne A w) = CW.coact w) →
        ∀ f : V → W, IsComoduleHom CV CW f ↔ IsDescentHom DV DW f) ∧
      (∀ (V : ℤ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
        (d : ∀ n, V n → V (n + 1)) (lo hi : ℤ),
        (∀ n x, d (n + 1) (d n x) = 0) →
        (∀ n, n < lo ∨ hi < n → ∀ x : V n, x = 0) →
        (∀ (C : ∀ n, ComoduleStr A (V n)),
          (∀ n, IsComoduleHom (C n) (C (n + 1)) (d n)) →
          ∃ D : ∀ n, DescentStr A (V n),
            (∀ n v, (D n).toFun (tensorOne A v) = (C n).coact v) ∧
            (∀ n, IsDescentHom (D n) (D (n + 1)) (d n)) ∧
            ((∀ n, IsCompactComodule (C n)) ↔ (∀ n, IsFinGenModule k (V n)))) ∧
        (∀ (D : ∀ n, DescentStr A (V n)),
          (∀ n, IsDescentHom (D n) (D (n + 1)) (d n)) →
          ∃ C : ∀ n, ComoduleStr A (V n),
            (∀ n v, (C n).coact v = (D n).toFun (tensorOne A v)) ∧
            (∀ n, IsComoduleHom (C n) (C (n + 1)) (d n)) ∧
            ((∀ n, IsCompactComodule (C n)) ↔ (∀ n, IsFinGenModule k (V n))))) := by
  intro k H ι _ _ _ _ A
  refine ⟨fun V _ _ C v => fundamental_theorem_comodules A C v,
    fun V _ _ C => compact_iff_fingen A C,
    fun V _ _ => ⟨comodule_to_descent A, descent_to_comodule A, descent_unique A⟩,
    fun V W _ _ _ _ CV CW DV DW hV hW f => hom_iff A CV CW DV DW hV hW f, ?_⟩
  intro V _ _ d lo hi _ _
  constructor
  · intro C hC
    let D : ∀ n, DescentStr A (V n) := fun n => (comodule_to_descent A (C n)).choose
    have hD : ∀ n v, (D n).toFun (tensorOne A v) = (C n).coact v :=
      fun n => (comodule_to_descent A (C n)).choose_spec
    refine ⟨D, hD, fun n => (hom_iff A (C n) (C (n + 1)) (D n) (D (n + 1)) (hD n) (hD (n + 1)) (d n)).mp (hC n), ?_⟩
    exact ⟨fun h n => (compact_iff_fingen A (C n)).mp (h n),
           fun h n => (compact_iff_fingen A (C n)).mpr (h n)⟩
  · intro D hD
    let C : ∀ n, ComoduleStr A (V n) := fun n => (descent_to_comodule A (D n)).choose
    have hC : ∀ n v, (C n).coact v = (D n).toFun (tensorOne A v) :=
      fun n => (descent_to_comodule A (D n)).choose_spec
    refine ⟨C, hC, fun n => (hom_iff A (C n) (C (n + 1)) (D n) (D (n + 1))
      (fun v => (hC n v).symm) (fun v => (hC (n + 1) v).symm) (d n)).mpr (hD n), ?_⟩
    exact ⟨fun h n => (compact_iff_fingen A (C n)).mp (h n),
           fun h n => (compact_iff_fingen A (C n)).mpr (h n)⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_382201.main := @OMA.solution_aux
