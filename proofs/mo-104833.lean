import OMAStatements.S_mo_104833

open OMA.S_mo_104833

namespace OMA.P_mo_104833

/-! ### Section 1: Basic Induced Subgraph Algebra and Pigeonhole -/

private theorem hasInduced_refl {n : Nat} (G : SimpleGraph n) : HasInduced G G :=
  ⟨fun i => i, fun _ _ h => h, fun _ _ => Iff.rfl⟩

private theorem hasInduced_trans {n m k : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    {K : SimpleGraph k} (hGH : HasInduced G H) (hHK : HasInduced H K) : HasInduced G K := by
  rcases hGH with ⟨f, hfinj, hfadj⟩
  rcases hHK with ⟨g, hginj, hgadj⟩
  exact ⟨fun i => f (g i), fun _ _ h => hginj _ _ (hfinj _ _ h),
    fun i j => (hfadj (g i) (g j)).trans (hgadj i j)⟩

private theorem hasInduced_compl {n m : Nat} {G : SimpleGraph n} {H : SimpleGraph m} :
    HasInduced (complGraph G) (complGraph H) ↔ HasInduced G H := by
  constructor
  · rintro ⟨f, hfinj, hfadj⟩
    refine ⟨f, hfinj, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne : i ≠ j := fun heq => by subst heq; exact G.loopless _ hadj
      exact Classical.byContradiction fun hnot =>
        ((hfadj i j).mpr ⟨hne, hnot⟩).2 hadj
    · intro hadj
      have hne : f i ≠ f j := fun heq => H.loopless j (by rw [hfinj _ _ heq] at hadj; exact hadj)
      exact Classical.byContradiction fun hnot =>
        ((hfadj i j).mp ⟨hne, hnot⟩).2 hadj
  · rintro ⟨f, hfinj, hfadj⟩
    refine ⟨f, hfinj, fun i j => ?_⟩
    constructor
    · rintro ⟨hne, hnot⟩
      exact ⟨fun heq => hne (congrArg f heq), fun hadj => hnot ((hfadj i j).mpr hadj)⟩
    · rintro ⟨hne, hnot⟩
      exact ⟨fun heq => hne (hfinj _ _ heq), fun hadj => hnot ((hfadj i j).mp hadj)⟩

private theorem hasInduced_compl_left {n m : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    (h : HasInduced (complGraph G) H) : HasInduced G (complGraph H) := by
  rcases h with ⟨f, hfinj, hfadj⟩
  refine ⟨f, hfinj, fun i j => ?_⟩
  constructor
  · intro hadj
    have hne : i ≠ j := fun heq => by subst heq; exact G.loopless _ hadj
    exact ⟨hne, fun hH => ((hfadj i j).mpr hH).2 hadj⟩
  · rintro ⟨hne, hnot⟩
    have hfne : f i ≠ f j := fun heq => hne (hfinj _ _ heq)
    exact Classical.byContradiction fun hG => hnot ((hfadj i j).mp ⟨hfne, hG⟩)

private theorem no_inj_gt : ∀ {n m : Nat}, m > n →
    ∀ f : Fin m → Fin n, ¬ (∀ i j, f i = f j → i = j)
  | 0, m, hm, f, _ => by
      have h := (f ⟨0, by omega⟩).isLt
      omega
  | n + 1, m, hm, f, hfinj => by
      let p : Fin (n + 1) := f ⟨m - 1, by omega⟩
      let g : Fin (m - 1) → Fin n := fun i =>
        let y := f ⟨i.val, by omega⟩
        if hlt : y.val < p.val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by
          have hne : y ≠ p := fun heq => by
            have := hfinj ⟨i.val, by omega⟩ ⟨m - 1, by omega⟩ heq
            have hval : i.val = m - 1 := congrArg Fin.val this
            omega
          have hvalne : y.val ≠ p.val := fun hv => hne (Fin.ext hv)
          omega⟩
      have hginj : ∀ i j : Fin (m - 1), g i = g j → i = j := by
        intro i j hij
        have hval : (g i).val = (g j).val := congrArg Fin.val hij
        have hi_ne : (f ⟨i.val, by omega⟩).val ≠ p.val := fun hv => by
          have := hfinj ⟨i.val, by omega⟩ ⟨m - 1, by omega⟩ (Fin.ext hv)
          have : i.val = m - 1 := congrArg Fin.val this
          omega
        have hj_ne : (f ⟨j.val, by omega⟩).val ≠ p.val := fun hv => by
          have := hfinj ⟨j.val, by omega⟩ ⟨m - 1, by omega⟩ (Fin.ext hv)
          have : j.val = m - 1 := congrArg Fin.val this
          omega
        have hfeq : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val := by
          dsimp only [g] at hval
          split at hval <;> split at hval <;> simp only at hval <;> omega
        have := hfinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.ext hfeq)
        exact Fin.ext (congrArg (fun x : Fin m => x.val) this)
      exact no_inj_gt (n := n) (m := m - 1) (by omega) g hginj

private theorem not_hasInduced_of_gt {n m : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    (hgt : m > n) : ¬ HasInduced G H := by
  rintro ⟨f, hfinj, _⟩
  exact no_inj_gt hgt f hfinj

private theorem inj_fin_surj {n : Nat} (f : Fin n → Fin n)
    (hfinj : ∀ i j, f i = f j → i = j) (y : Fin n) : ∃ x : Fin n, f x = y := by
  refine Classical.byContradiction fun hno => ?_
  have hne : ∀ x : Fin n, (f x).val ≠ y.val := fun x hv => hno ⟨x, Fin.ext hv⟩
  cases n with
  | zero => exact Nat.not_lt_zero y.val y.isLt
  | succ k =>
    let g : Fin (k + 1) → Fin k := fun x =>
      if hlt : (f x).val < y.val then ⟨(f x).val, by omega⟩
      else ⟨(f x).val - 1, by have := hne x; omega⟩
    have hginj : ∀ i j, g i = g j → i = j := by
      intro i j hij
      have hval : (g i).val = (g j).val := congrArg Fin.val hij
      have hi := hne i
      have hj := hne j
      have hfeq : (f i).val = (f j).val := by
        dsimp only [g] at hval
        split at hval <;> split at hval <;> simp only at hval <;> omega
      exact hfinj i j (Fin.ext hfeq)
    exact no_inj_gt (n := k) (m := k + 1) (by omega) g hginj

/-! ### Section 2: Core Embeddings Among Paths, Cycles, and Antiholes -/

private theorem cycle_has_path6 {k : Nat} (hk : k ≥ 7) :
    HasInduced (cycleGraph k) (pathGraph 6) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (fun x : Fin k => x.val) h), ?_⟩
  intro i j
  simp only [cycleGraph, pathGraph]
  constructor
  · rintro ⟨_, h⟩
    omega
  · intro h
    exact ⟨by omega, by omega⟩

private theorem antihole5_has_cycle5 : HasInduced (antiholeGraph 5) (cycleGraph 5) := by
  refine ⟨fun i => ⟨(2 * i.val) % 5, by omega⟩, ?_, ?_⟩
  · intro i j h
    have hv : (2 * i.val) % 5 = (2 * j.val) % 5 := congrArg Fin.val h
    exact Fin.ext (by omega)
  · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩
    simp only [antiholeGraph, complGraph, cycleGraph]
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by omega
    have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 := by omega
    constructor
    · rintro ⟨hne, hnot⟩
      have hnv : (2 * iv) % 5 ≠ (2 * jv) % 5 := fun hv => hne (Fin.ext hv)
      refine ⟨by omega, ?_⟩
      apply Classical.byContradiction; intro h
      apply hnot
      refine ⟨by omega, ?_⟩
      rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl | rfl <;>
        (try exact False.elim (hnv rfl)) <;>
        exact False.elim (h (by omega))
    · rintro ⟨_, h⟩
      refine ⟨fun heq => by
        have hv : (2 * iv) % 5 = (2 * jv) % 5 := congrArg Fin.val heq
        omega, ?_⟩
      rintro ⟨_, hc⟩
      change (2 * iv) % 5 + 1 = (2 * jv) % 5 ∨
        (2 * jv) % 5 + 1 = (2 * iv) % 5 ∨
        ((2 * iv) % 5 = 0 ∧ (2 * jv) % 5 + 1 = 5) ∨
        ((2 * jv) % 5 = 0 ∧ (2 * iv) % 5 + 1 = 5) at hc
      omega

private theorem path6_has_path4 : HasInduced (pathGraph 6) (pathGraph 4) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (fun x : Fin 6 => x.val) h), ?_⟩
  intro i j
  simp only [pathGraph]

private theorem cycle5_has_path4 : HasInduced (cycleGraph 5) (pathGraph 4) := by
  refine ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (fun x : Fin 5 => x.val) h), ?_⟩
  intro i j
  simp only [cycleGraph, pathGraph]
  constructor
  · rintro ⟨_, h⟩
    omega
  · intro h
    exact ⟨by omega, by omega⟩

private theorem antihole_has_path4 {k : Nat} (hk : k ≥ 5) :
    HasInduced (antiholeGraph k) (pathGraph 4) := by
  let f : Fin 4 → Fin k := fun i =>
    if i.val = 0 then ⟨1, by omega⟩
    else if i.val = 1 then ⟨3, by omega⟩
    else if i.val = 2 then ⟨0, by omega⟩
    else ⟨2, by omega⟩
  have hfval : ∀ i : Fin 4,
      (i.val = 0 ∧ (f i).val = 1) ∨ (i.val = 1 ∧ (f i).val = 3) ∨
      (i.val = 2 ∧ (f i).val = 0) ∨ (i.val = 3 ∧ (f i).val = 2) := by
    intro i
    dsimp only [f]
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · by_cases h2 : i.val = 2
        · simp [h2]
        · have h3 : i.val = 3 := by omega
          simp [h3]
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have hv : (f i).val = (f j).val := congrArg Fin.val h
    rcases hfval i with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hfval j with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact Fin.ext (by omega)
  · intro i j
    simp only [antiholeGraph, complGraph, cycleGraph, pathGraph]
    have hi := hfval i
    have hj := hfval j
    constructor
    · rintro ⟨hne, hnot⟩
      have hnv : (f i).val ≠ (f j).val := fun hv => hne (Fin.ext hv)
      apply Classical.byContradiction; intro h
      apply hnot
      refine ⟨by omega, ?_⟩
      rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · intro h
      refine ⟨fun heq => by
        have hv := congrArg Fin.val heq
        rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega, ?_⟩
      rintro ⟨_, hc⟩
      rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem antihole_has_cycle4 {k : Nat} (hk : k ≥ 6) :
    HasInduced (antiholeGraph k) (cycleGraph 4) := by
  let f : Fin 4 → Fin k := fun i =>
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val = 1 then ⟨3, by omega⟩
    else if i.val = 2 then ⟨1, by omega⟩
    else ⟨4, by omega⟩
  have hfval : ∀ i : Fin 4,
      (i.val = 0 ∧ (f i).val = 0) ∨ (i.val = 1 ∧ (f i).val = 3) ∨
      (i.val = 2 ∧ (f i).val = 1) ∨ (i.val = 3 ∧ (f i).val = 4) := by
    intro i
    dsimp only [f]
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · by_cases h2 : i.val = 2
        · simp [h2]
        · have h3 : i.val = 3 := by omega
          simp [h3]
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    have hv : (f i).val = (f j).val := congrArg Fin.val h
    rcases hfval i with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hfval j with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact Fin.ext (by omega)
  · intro i j
    simp only [antiholeGraph, complGraph, cycleGraph]
    have hi := hfval i
    have hj := hfval j
    constructor
    · rintro ⟨hne, hnot⟩
      have hnv : (f i).val ≠ (f j).val := fun hv => hne (Fin.ext hv)
      refine ⟨by omega, ?_⟩
      apply Classical.byContradiction; intro h
      apply hnot
      refine ⟨by omega, ?_⟩
      rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rintro ⟨_, h⟩
      refine ⟨fun heq => by
        have hv := congrArg Fin.val heq
        rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega, ?_⟩
      rintro ⟨_, hc⟩
      rcases hi with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-! ### Section 3: Exact Minimal Characterization (Part 1) -/

private theorem mo104833_iff {n : Nat} (G : SimpleGraph n) :
    IsMO104833 G ↔
      ¬ HasInduced G (pathGraph 6) ∧
      ¬ HasInduced G (cycleGraph 5) ∧
      (∀ k, k ≥ 6 → ¬ HasInduced G (antiholeGraph k)) := by
  constructor
  · rintro ⟨hBerge, hA6, hEven, hP6⟩
    refine ⟨hP6, (hBerge 5 (by omega) (by omega)).1, fun k hk => ?_⟩
    by_cases h6 : k = 6
    · subst h6; exact hA6
    · by_cases hodd : k % 2 = 1
      · exact (hBerge k (by omega) hodd).2
      · exact (hEven k (by omega) (by omega)).2
  · rintro ⟨hP6, hC5, hAnti⟩
    refine ⟨?_, hAnti 6 (by omega), ?_, hP6⟩
    · intro k hk hodd
      by_cases h5 : k = 5
      · subst h5
        exact ⟨hC5, fun hA5 => hC5 (hasInduced_trans hA5 antihole5_has_cycle5)⟩
      · exact ⟨fun hCk => hP6 (hasInduced_trans hCk (cycle_has_path6 (by omega))),
          hAnti k (by omega)⟩
    · intro k hk _
      exact ⟨fun hCk => hP6 (hasInduced_trans hCk (cycle_has_path6 (by omega))),
        hAnti k (by omega)⟩

/-! ### Section 4: Cut-Connectedness, No-Universal-Vertex, and Closure Laws (Parts 2 & 3) -/

private def IsCutConnected {m : Nat} (H : SimpleGraph m) : Prop :=
  ∀ S : Fin m → Prop, (∃ i, S i) → (∃ j, ¬ S j) → ∃ i j, S i ∧ ¬ S j ∧ H.adj i j

private def HasNoUniversal {m : Nat} (H : SimpleGraph m) : Prop :=
  ∀ i : Fin m, ∃ j : Fin m, i ≠ j ∧ ¬ H.adj i j

private theorem nat_step_flip (P : Nat → Prop) (a b : Nat) (hab : a < b)
    (ha : P a) (hb : ¬ P b) : ∃ r, a ≤ r ∧ r < b ∧ P r ∧ ¬ P (r + 1) := by
  induction b with
  | zero => omega
  | succ k ih =>
      by_cases hpk : P k
      · exact ⟨k, by omega, by omega, hpk, hb⟩
      · have hlt : a < k := by
          apply Classical.byContradiction; intro hge
          have heq : a = k := by omega
          subst heq
          exact hpk ha
        rcases ih hlt hpk with ⟨r, hr1, hr2, hr3, hr4⟩
        exact ⟨r, hr1, by omega, hr3, hr4⟩

private theorem path6_cutConnected : IsCutConnected (pathGraph 6) := by
  intro S ⟨i, hSi⟩ ⟨j, hSj⟩
  by_cases hlt : i.val < j.val
  · let P : Nat → Prop := fun t => if ht : t < 6 then S ⟨t, ht⟩ else False
    have hPi : P i.val := by simp only [P, i.isLt, dite_true]; exact hSi
    have hPj : ¬ P j.val := by simp only [P, j.isLt, dite_true]; exact hSj
    rcases nat_step_flip P i.val j.val hlt hPi hPj with ⟨r, _, hrb, hPr, hPr1⟩
    have hr6 : r < 6 := by omega
    have hr16 : r + 1 < 6 := by omega
    simp only [P, hr6, hr16, dite_true] at hPr hPr1
    exact ⟨⟨r, hr6⟩, ⟨r + 1, hr16⟩, hPr, hPr1, Or.inl rfl⟩
  · have hlt' : j.val < i.val := by
      apply Classical.byContradiction; intro hge
      have heq : i = j := Fin.ext (by omega)
      subst heq
      exact hSj hSi
    let Q : Nat → Prop := fun t => if ht : t < 6 then ¬ S ⟨t, ht⟩ else False
    have hQj : Q j.val := by simp only [Q, j.isLt, dite_true]; exact hSj
    have hQi : ¬ Q i.val := by simp only [Q, i.isLt, dite_true]; exact fun h => h hSi
    rcases nat_step_flip Q j.val i.val hlt' hQj hQi with ⟨r, _, hrb, hQr, hQr1⟩
    have hr6 : r < 6 := by omega
    have hr16 : r + 1 < 6 := by omega
    simp only [Q, hr6, hr16, dite_true] at hQr hQr1
    exact ⟨⟨r + 1, hr16⟩, ⟨r, hr6⟩, Classical.byContradiction hQr1, hQr, Or.inr rfl⟩

private theorem cycle5_cutConnected : IsCutConnected (cycleGraph 5) := by
  intro S ⟨i, hSi⟩ ⟨j, hSj⟩
  by_cases hlt : i.val < j.val
  · let P : Nat → Prop := fun t => if ht : t < 5 then S ⟨t, ht⟩ else False
    have hPi : P i.val := by simp only [P, i.isLt, dite_true]; exact hSi
    have hPj : ¬ P j.val := by simp only [P, j.isLt, dite_true]; exact hSj
    rcases nat_step_flip P i.val j.val hlt hPi hPj with ⟨r, _, hrb, hPr, hPr1⟩
    have hr5 : r < 5 := by omega
    have hr15 : r + 1 < 5 := by omega
    simp only [P, hr5, hr15, dite_true] at hPr hPr1
    exact ⟨⟨r, hr5⟩, ⟨r + 1, hr15⟩, hPr, hPr1, ⟨by omega, Or.inl rfl⟩⟩
  · have hlt' : j.val < i.val := by
      apply Classical.byContradiction; intro hge
      have heq : i = j := Fin.ext (by omega)
      subst heq
      exact hSj hSi
    let Q : Nat → Prop := fun t => if ht : t < 5 then ¬ S ⟨t, ht⟩ else False
    have hQj : Q j.val := by simp only [Q, j.isLt, dite_true]; exact hSj
    have hQi : ¬ Q i.val := by simp only [Q, i.isLt, dite_true]; exact fun h => h hSi
    rcases nat_step_flip Q j.val i.val hlt' hQj hQi with ⟨r, _, hrb, hQr, hQr1⟩
    have hr5 : r < 5 := by omega
    have hr15 : r + 1 < 5 := by omega
    simp only [Q, hr5, hr15, dite_true] at hQr hQr1
    exact ⟨⟨r + 1, hr15⟩, ⟨r, hr5⟩, Classical.byContradiction hQr1, hQr,
      ⟨by omega, Or.inr (Or.inl rfl)⟩⟩

private theorem antihole_cutConnected {k : Nat} (hk : k ≥ 6) :
    IsCutConnected (antiholeGraph k) := by
  intro S ⟨i, hSi⟩ ⟨j, hSj⟩
  by_cases hadj : (antiholeGraph k).adj i j
  · exact ⟨i, j, hSi, hSj, hadj⟩
  · have hij : i ≠ j := fun heq => by subst heq; exact hSj hSi
    have hcyc : (cycleGraph k).adj i j :=
      Classical.byContradiction fun hnc => hadj ⟨hij, hnc⟩
    let w : Fin k := if h3 : i.val + 3 < k then ⟨i.val + 3, h3⟩ else ⟨i.val + 3 - k, by omega⟩
    have hwval : (i.val + 3 < k ∧ w.val = i.val + 3) ∨ (k ≤ i.val + 3 ∧ w.val = i.val + 3 - k) := by
      dsimp only [w]
      by_cases h3 : i.val + 3 < k
      · left; exact ⟨h3, by simp [h3]⟩
      · right; exact ⟨by omega, by simp [h3]⟩
    have hiw : (antiholeGraph k).adj i w := by
      refine ⟨fun heq => by
        have hv := congrArg Fin.val heq
        rcases hwval with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, ?_⟩
      rintro ⟨_, hc⟩
      rcases hwval with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hwj : (antiholeGraph k).adj w j := by
      rcases hcyc with ⟨_, hcij⟩
      refine ⟨fun heq => by
        have hv := congrArg Fin.val heq
        rcases hwval with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, ?_⟩
      rintro ⟨_, hc⟩
      rcases hwval with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    by_cases hSw : S w
    · exact ⟨w, j, hSw, hSj, hwj⟩
    · exact ⟨i, w, hSi, hSw, hiw⟩

private theorem path6_noUniversal : HasNoUniversal (pathGraph 6) := by
  intro i
  by_cases h : i.val < 3
  · refine ⟨⟨5, by omega⟩, fun heq => by have hv : i.val = 5 := congrArg Fin.val heq; omega, ?_⟩
    simp only [pathGraph]; omega
  · refine ⟨⟨0, by omega⟩, fun heq => by have hv : i.val = 0 := congrArg Fin.val heq; omega, ?_⟩
    simp only [pathGraph]; omega

private theorem cycle5_noUniversal : HasNoUniversal (cycleGraph 5) := by
  intro i
  refine ⟨⟨(i.val + 2) % 5, by omega⟩,
    fun heq => by have hv : i.val = (i.val + 2) % 5 := congrArg Fin.val heq; omega, ?_⟩
  simp only [cycleGraph]
  rintro ⟨_, h⟩
  omega

private theorem antihole_noUniversal {k : Nat} (hk : k ≥ 6) :
    HasNoUniversal (antiholeGraph k) := by
  intro i
  by_cases h1 : i.val + 1 < k
  · refine ⟨⟨i.val + 1, h1⟩,
      fun heq => by have hv : i.val = i.val + 1 := congrArg Fin.val heq; omega, ?_⟩
    simp only [antiholeGraph, complGraph, cycleGraph]
    rintro ⟨_, hnot⟩
    exact hnot ⟨by omega, Or.inl trivial⟩
  · refine ⟨⟨0, by omega⟩,
      fun heq => by have hv : i.val = 0 := congrArg Fin.val heq; omega, ?_⟩
    simp only [antiholeGraph, complGraph, cycleGraph]
    rintro ⟨_, hnot⟩
    exact hnot ⟨by omega, Or.inr (Or.inr (Or.inr ⟨trivial, by omega⟩))⟩

private theorem hasInduced_disjointUnion {n m k : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    {K : SimpleGraph k} (hconn : IsCutConnected K)
    (h : HasInduced (disjointUnion G H) K) : HasInduced G K ∨ HasInduced H K := by
  rcases h with ⟨f, hfinj, hfadj⟩
  let S : Fin k → Prop := fun i => (f i).val < n
  by_cases hall : ∀ i, S i
  · left
    refine ⟨fun i => ⟨(f i).val, hall i⟩,
      fun i j hij => hfinj i j (Fin.ext (congrArg (fun x : Fin n => x.val) hij)), fun i j => ?_⟩
    rw [← hfadj i j]
    simp only [disjointUnion]
    constructor
    · intro hadj; exact Or.inl ⟨hall i, hall j, hadj⟩
    · rintro (⟨_, _, hadj⟩ | ⟨hu, _, _⟩)
      · exact hadj
      · have := hall i; omega
  · by_cases hnone : ∀ i, ¬ S i
    · right
      refine ⟨fun i => ⟨(f i).val - n, by have := hnone i; dsimp only [S] at this; omega⟩,
        fun i j hij => ?_, fun i j => ?_⟩
      · have hi := hnone i; have hj := hnone j; dsimp only [S] at hi hj
        have hv : (f i).val - n = (f j).val - n := congrArg Fin.val hij
        exact hfinj i j (Fin.ext (by omega))
      · rw [← hfadj i j]
        have hi := hnone i; have hj := hnone j; dsimp only [S] at hi hj
        simp only [disjointUnion]
        constructor
        · intro hadj; exact Or.inr ⟨by omega, by omega, hadj⟩
        · rintro (⟨hu, _, _⟩ | ⟨_, _, hadj⟩)
          · omega
          · exact hadj
    · exfalso
      have hex1 : ∃ i, S i := Classical.byContradiction fun hno =>
        hnone (fun i hSi => hno ⟨i, hSi⟩)
      have hex2 : ∃ j, ¬ S j := Classical.byContradiction fun hno =>
        hall (fun j => Classical.byContradiction fun hSj => hno ⟨j, hSj⟩)
      rcases hconn S hex1 hex2 with ⟨i, j, hSi, hSj, hadj⟩
      have hdu := (hfadj i j).mpr hadj
      dsimp only [S] at hSi hSj
      rcases hdu with ⟨_, hv, _⟩ | ⟨hu, _, _⟩ <;> omega

private theorem hasInduced_addUniversal {n k : Nat} {G : SimpleGraph n} {K : SimpleGraph k}
    (hnu : HasNoUniversal K) (h : HasInduced (addUniversal G) K) : HasInduced G K := by
  rcases h with ⟨f, hfinj, hfadj⟩
  have hlt : ∀ i, (f i).val < n := by
    intro i
    apply Classical.byContradiction; intro hge
    have hfi : (f i).val = n := by omega
    rcases hnu i with ⟨j, hij, hnadj⟩
    have hfjne : (f j).val ≠ n := fun hv => hij (hfinj i j (Fin.ext (by omega)))
    have hfj : (f j).val < n := by omega
    have hadj : (addUniversal G).adj (f i) (f j) := Or.inr (Or.inl ⟨hfi, hfj⟩)
    exact hnadj ((hfadj i j).mp hadj)
  refine ⟨fun i => ⟨(f i).val, hlt i⟩,
    fun i j hij => hfinj i j (Fin.ext (congrArg (fun x : Fin n => x.val) hij)), fun i j => ?_⟩
  rw [← hfadj i j]
  simp only [addUniversal]
  constructor
  · intro hadj; exact Or.inl ⟨hlt i, hlt j, hadj⟩
  · rintro (⟨_, _, hadj⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hadj
    · have := hlt i; omega
    · have := hlt j; omega

private theorem not_hasInduced_friendship {m k : Nat} {K : SimpleGraph k} (hk : k ≥ 3)
    (hconn : IsCutConnected K) (hnu : HasNoUniversal K) :
    ¬ HasInduced (friendshipGraph m) K := by
  rintro ⟨f, hfinj, hfadj⟩
  have hlt : ∀ i, (f i).val < 2 * m := by
    intro i
    apply Classical.byContradiction; intro hge
    have hfi : (f i).val = 2 * m := by omega
    rcases hnu i with ⟨j, hij, hnadj⟩
    have hfjne : (f j).val ≠ 2 * m := fun hv => hij (hfinj i j (Fin.ext (by omega)))
    have hfj : (f j).val < 2 * m := by omega
    have hadj : (friendshipGraph m).adj (f i) (f j) := Or.inl ⟨hfi, hfj⟩
    exact hnadj ((hfadj i j).mp hadj)
  let c : Nat := (f ⟨0, by omega⟩).val / 2
  let S : Fin k → Prop := fun i => (f i).val / 2 = c
  have hex1 : ∃ i, S i := ⟨⟨0, by omega⟩, rfl⟩
  have hex2 : ∃ j, ¬ S j := by
    apply Classical.byContradiction; intro hno
    have hall : ∀ i : Fin k, (f i).val / 2 = c := fun i =>
      Classical.byContradiction fun hni => hno ⟨i, hni⟩
    let g : Fin k → Fin 2 := fun i => ⟨(f i).val % 2, by omega⟩
    have hginj : ∀ i j, g i = g j → i = j := by
      intro i j hij
      have hmod : (f i).val % 2 = (f j).val % 2 := congrArg Fin.val hij
      have hdi := hall i
      have hdj := hall j
      exact hfinj i j (Fin.ext (by omega))
    exact no_inj_gt (n := 2) (m := k) (by omega) g hginj
  rcases hconn S hex1 hex2 with ⟨i, j, hSi, hSj, hadj⟩
  have hfij := (hfadj i j).mpr hadj
  have hi := hlt i
  have hj := hlt j
  dsimp only [S] at hSi hSj
  rcases hfij with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, ⟨hmod, hsucc⟩ | ⟨hmod, hsucc⟩⟩ <;> omega

/-! ### Section 5: Classical Subclasses (Cographs & Split Graphs, Part 4) -/

private theorem split_no_path6 {n : Nat} {G : SimpleGraph n} (hsp : IsSplit G) :
    ¬ HasInduced G (pathGraph 6) := by
  rcases hsp with ⟨inC, hcliq, hind⟩
  rintro ⟨f, hfinj, hfadj⟩
  have h01 : G.adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := (hfadj _ _).mpr (Or.inl rfl)
  have h34 : G.adj (f ⟨3, by omega⟩) (f ⟨4, by omega⟩) := (hfadj _ _).mpr (Or.inl rfl)
  have ha : inC (f ⟨0, by omega⟩) ∨ inC (f ⟨1, by omega⟩) := by
    by_cases h0 : inC (f ⟨0, by omega⟩)
    · exact Or.inl h0
    · exact Or.inr (Classical.byContradiction fun h1 => hind _ _ h0 h1 h01)
  have hb : inC (f ⟨3, by omega⟩) ∨ inC (f ⟨4, by omega⟩) := by
    by_cases h3 : inC (f ⟨3, by omega⟩)
    · exact Or.inl h3
    · exact Or.inr (Classical.byContradiction fun h4 => hind _ _ h3 h4 h34)
  rcases ha with h0 | h1 <;> rcases hb with h3 | h4
  · have hadj := hcliq _ _ (fun heq => by have := congrArg Fin.val (hfinj _ _ heq); simp only at this; omega) h0 h3
    have hp := (hfadj _ _).mp hadj; simp only [pathGraph] at hp; omega
  · have hadj := hcliq _ _ (fun heq => by have := congrArg Fin.val (hfinj _ _ heq); simp only at this; omega) h0 h4
    have hp := (hfadj _ _).mp hadj; simp only [pathGraph] at hp; omega
  · have hadj := hcliq _ _ (fun heq => by have := congrArg Fin.val (hfinj _ _ heq); simp only at this; omega) h1 h3
    have hp := (hfadj _ _).mp hadj; simp only [pathGraph] at hp; omega
  · have hadj := hcliq _ _ (fun heq => by have := congrArg Fin.val (hfinj _ _ heq); simp only at this; omega) h1 h4
    have hp := (hfadj _ _).mp hadj; simp only [pathGraph] at hp; omega

private theorem split_no_cycle4 {n : Nat} {G : SimpleGraph n} (hsp : IsSplit G) :
    ¬ HasInduced G (cycleGraph 4) := by
  rcases hsp with ⟨inC, hcliq, hind⟩
  rintro ⟨f, hfinj, hfadj⟩
  have hn02 : ¬ G.adj (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) := by
    intro hadj; have hc := (hfadj _ _).mp hadj; simp only [cycleGraph] at hc; omega
  have hn13 : ¬ G.adj (f ⟨1, by omega⟩) (f ⟨3, by omega⟩) := by
    intro hadj; have hc := (hfadj _ _).mp hadj; simp only [cycleGraph] at hc; omega
  have ha : ¬ inC (f ⟨0, by omega⟩) ∨ ¬ inC (f ⟨2, by omega⟩) := by
    by_cases h0 : inC (f ⟨0, by omega⟩)
    · right; intro h2
      exact hn02 (hcliq _ _ (fun heq => by have := congrArg Fin.val (hfinj _ _ heq); simp only at this; omega) h0 h2)
    · exact Or.inl h0
  have hb : ¬ inC (f ⟨1, by omega⟩) ∨ ¬ inC (f ⟨3, by omega⟩) := by
    by_cases h1 : inC (f ⟨1, by omega⟩)
    · right; intro h3
      exact hn13 (hcliq _ _ (fun heq => by have := congrArg Fin.val (hfinj _ _ heq); simp only at this; omega) h1 h3)
    · exact Or.inl h1
  rcases ha with h0 | h2 <;> rcases hb with h1 | h3
  · exact hind _ _ h0 h1 ((hfadj _ _).mpr ⟨by omega, Or.inl rfl⟩)
  · exact hind _ _ h0 h3 ((hfadj _ _).mpr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  · exact hind _ _ h2 h1 ((hfadj _ _).mpr ⟨by omega, Or.inr (Or.inl rfl)⟩)
  · exact hind _ _ h2 h3 ((hfadj _ _).mpr ⟨by omega, Or.inl rfl⟩)

private theorem split_no_cycle5 {n : Nat} {G : SimpleGraph n} (hsp : IsSplit G) :
    ¬ HasInduced G (cycleGraph 5) := by
  rcases hsp with ⟨inC, hcliq, hind⟩
  rintro ⟨f, hfinj, hfadj⟩
  have hne : ∀ i j : Fin 5, i.val ≠ j.val → f i ≠ f j := fun i j hv heq =>
    hv (congrArg Fin.val (hfinj i j heq))
  have hadj5 : ∀ i j : Fin 5, (i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 4)) →
      G.adj (f i) (f j) := fun i j h => (hfadj i j).mpr ⟨by omega, by omega⟩
  have hnadj5 : ∀ i j : Fin 5, (i.val + 2 = j.val ∨ i.val + 3 = j.val) →
      ¬ G.adj (f i) (f j) := fun i j h hadj => by
    have hc := (hfadj i j).mp hadj; simp only [cycleGraph] at hc; omega
  by_cases h0 : inC (f ⟨0, by omega⟩)
  · have h2 : ¬ inC (f ⟨2, by omega⟩) := fun hc2 =>
      hnadj5 ⟨0, by omega⟩ ⟨2, by omega⟩ (Or.inl rfl) (hcliq _ _ (hne _ _ (by simp only; omega)) h0 hc2)
    have h3 : ¬ inC (f ⟨3, by omega⟩) := fun hc3 =>
      hnadj5 ⟨0, by omega⟩ ⟨3, by omega⟩ (Or.inr rfl) (hcliq _ _ (hne _ _ (by simp only; omega)) h0 hc3)
    exact hind _ _ h2 h3 (hadj5 ⟨2, by omega⟩ ⟨3, by omega⟩ (Or.inl rfl))
  · have h1 : inC (f ⟨1, by omega⟩) := Classical.byContradiction fun hn1 =>
      hind _ _ h0 hn1 (hadj5 ⟨0, by omega⟩ ⟨1, by omega⟩ (Or.inl rfl))
    have h4 : inC (f ⟨4, by omega⟩) := Classical.byContradiction fun hn4 =>
      hind _ _ h0 hn4 (hadj5 ⟨0, by omega⟩ ⟨4, by omega⟩ (Or.inr ⟨rfl, rfl⟩))
    exact hnadj5 ⟨1, by omega⟩ ⟨4, by omega⟩ (Or.inr rfl)
      (hcliq _ _ (hne _ _ (by simp only; omega)) h1 h4)

/-! ### Section 6: Bipartiteness, Triangles, Allowed Holes, and Four-Way Separation -/

private def IsBipartite {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ col : Fin n → Bool, ∀ u v, G.adj u v → col u ≠ col v

private theorem bipartite_no_odd_cycle {n k : Nat} {G : SimpleGraph n}
    (hbip : IsBipartite G) (hk : k ≥ 3) (hodd : k % 2 = 1) :
    ¬ HasInduced G (cycleGraph k) := by
  rcases hbip with ⟨col, hcol⟩
  rintro ⟨f, _, hfadj⟩
  have hstep : ∀ t (ht : t < k),
      col (f ⟨t, ht⟩) = if t % 2 = 0 then col (f ⟨0, by omega⟩) else !col (f ⟨0, by omega⟩) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ r ih =>
        intro hr1
        have hr : r < k := by omega
        have hadj : G.adj (f ⟨r, hr⟩) (f ⟨r + 1, hr1⟩) :=
          (hfadj _ _).mpr ⟨hk, Or.inl rfl⟩
        have hne := hcol _ _ hadj
        have hprev := ih hr
        rw [hprev] at hne
        by_cases hpar : r % 2 = 0
        · have hpar1 : (r + 1) % 2 ≠ 0 := by omega
          simp only [hpar, ite_true] at hne
          simp only [hpar1, ite_false]
          cases hc0 : col (f ⟨0, by omega⟩) <;> cases hcr1 : col (f ⟨r + 1, hr1⟩) <;>
            simp only [hc0, hcr1, Bool.not_true, Bool.not_false] at hne ⊢
          · exact absurd rfl hne
          · exact absurd rfl hne
        · have hpar1 : (r + 1) % 2 = 0 := by omega
          simp only [hpar, ite_false] at hne
          simp only [hpar1, ite_true]
          cases hc0 : col (f ⟨0, by omega⟩) <;> cases hcr1 : col (f ⟨r + 1, hr1⟩) <;>
            simp only [hc0, hcr1, Bool.not_true, Bool.not_false] at hne ⊢
          · exact absurd rfl hne
          · exact absurd rfl hne
  have hlast := hstep (k - 1) (by omega)
  have heven : (k - 1) % 2 = 0 := by omega
  simp only [heven, ite_true] at hlast
  have hwrap : G.adj (f ⟨0, by omega⟩) (f ⟨k - 1, by omega⟩) :=
    (hfadj _ _).mpr ⟨hk, Or.inr (Or.inr (Or.inl ⟨rfl, by simp only; omega⟩))⟩
  exact hcol _ _ hwrap hlast.symm

private theorem bipartite_no_triangle {n m : Nat} {G : SimpleGraph n} {H : SimpleGraph m}
    (hbip : IsBipartite G) (a b c : Fin m)
    (hab : H.adj a b) (hbc : H.adj b c) (hca : H.adj c a) : ¬ HasInduced G H := by
  rcases hbip with ⟨col, hcol⟩
  rintro ⟨f, _, hfadj⟩
  have h1 := hcol _ _ ((hfadj a b).mpr hab)
  have h2 := hcol _ _ ((hfadj b c).mpr hbc)
  have h3 := hcol _ _ ((hfadj c a).mpr hca)
  cases ha : col (f a) <;> cases hb : col (f b) <;> cases hc : col (f c) <;>
    first | exact h1 (ha.trans hb.symm) | exact h2 (hb.trans hc.symm) | exact h3 (hc.trans ha.symm)

private theorem antihole_has_triangle {k : Nat} (hk : k ≥ 6) :
    (antiholeGraph k).adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
    (antiholeGraph k).adj ⟨2, by omega⟩ ⟨4, by omega⟩ ∧
    (antiholeGraph k).adj ⟨4, by omega⟩ ⟨0, by omega⟩ := by
  simp only [antiholeGraph, complGraph, cycleGraph]
  refine ⟨⟨fun h => by have := congrArg Fin.val h; simp only at this; omega,
            fun ⟨_, hc⟩ => by rcases hc with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩,
          ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega,
            fun ⟨_, hc⟩ => by rcases hc with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩,
          ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega,
            fun ⟨_, hc⟩ => by rcases hc with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩⟩

private theorem compl_path6_has_triangle :
    (complGraph (pathGraph 6)).adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
    (complGraph (pathGraph 6)).adj ⟨2, by omega⟩ ⟨4, by omega⟩ ∧
    (complGraph (pathGraph 6)).adj ⟨4, by omega⟩ ⟨0, by omega⟩ := by
  simp only [complGraph, pathGraph]
  refine ⟨⟨fun h => by have := congrArg Fin.val h; simp only at this; omega,
            fun hc => by rcases hc with h | h <;> omega⟩,
          ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega,
            fun hc => by rcases hc with h | h <;> omega⟩,
          ⟨fun h => by have := congrArg Fin.val h; simp only at this; omega,
            fun hc => by rcases hc with h | h <;> omega⟩⟩

private theorem path6_bipartite : IsBipartite (pathGraph 6) := by
  refine ⟨fun i => i.val % 2 == 0, fun u v hadj heq => ?_⟩
  simp only [pathGraph] at hadj
  have hmod : u.val % 2 = 0 ↔ v.val % 2 = 0 := by
    have h1 := congrArg (fun b => b = true) heq
    simp only [beq_iff_eq] at h1
    exact iff_of_eq h1
  omega

private theorem even_cycle_bipartite {k : Nat} (heven : k % 2 = 0) :
    IsBipartite (cycleGraph k) := by
  refine ⟨fun i => i.val % 2 == 0, fun u v hadj heq => ?_⟩
  simp only [cycleGraph] at hadj
  have hmod : u.val % 2 = 0 ↔ v.val % 2 = 0 := by
    have h1 := congrArg (fun b => b = true) heq
    simp only [beq_iff_eq] at h1
    exact iff_of_eq h1
  omega

private theorem cycle6_no_path6 : ¬ HasInduced (cycleGraph 6) (pathGraph 6) := by
  rintro ⟨f, hfinj, hfadj⟩
  let u1 : Fin 6 := ⟨((f ⟨0, by omega⟩).val + 1) % 6, by omega⟩
  let u2 : Fin 6 := ⟨((f ⟨0, by omega⟩).val + 5) % 6, by omega⟩
  rcases inj_fin_surj f hfinj u1 with ⟨x1, hx1⟩
  rcases inj_fin_surj f hfinj u2 with ⟨x2, hx2⟩
  have hne_u : u1 ≠ u2 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [u1, u2] at hv
    omega
  have hne_x : x1 ≠ x2 := fun h => hne_u (by rw [← hx1, ← hx2, h])
  have hadj1 : (cycleGraph 6).adj (f ⟨0, by omega⟩) (f x1) := by
    rw [hx1]; simp only [cycleGraph, u1]; exact ⟨by omega, by omega⟩
  have hadj2 : (cycleGraph 6).adj (f ⟨0, by omega⟩) (f x2) := by
    rw [hx2]; simp only [cycleGraph, u2]; exact ⟨by omega, by omega⟩
  have hp1 := (hfadj _ _).mp hadj1
  have hp2 := (hfadj _ _).mp hadj2
  simp only [pathGraph] at hp1 hp2
  exact hne_x (Fin.ext (by omega))

private theorem cycle8_no_cycle6 : ¬ HasInduced (cycleGraph 8) (cycleGraph 6) := by
  rintro ⟨f, hfinj, hfadj⟩
  have hclosed : ∀ v : Fin 8, (∃ i : Fin 6, f i = v) →
      ∀ w : Fin 8, (cycleGraph 8).adj v w → ∃ j : Fin 6, f j = w := by
    rintro v ⟨i, rfl⟩ w hvw
    let i1 : Fin 6 := ⟨(i.val + 1) % 6, by omega⟩
    let i2 : Fin 6 := ⟨(i.val + 5) % 6, by omega⟩
    have hi12 : i1 ≠ i2 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [i1, i2] at hv; omega
    have hf12 : f i1 ≠ f i2 := fun h => hi12 (hfinj _ _ h)
    have hadj1 : (cycleGraph 8).adj (f i) (f i1) :=
      (hfadj i i1).mpr ⟨by omega, by dsimp only [i1]; omega⟩
    have hadj2 : (cycleGraph 8).adj (f i) (f i2) :=
      (hfadj i i2).mpr ⟨by omega, by dsimp only [i2]; omega⟩
    simp only [cycleGraph] at hvw hadj1 hadj2
    have hval12 : (f i1).val ≠ (f i2).val := fun hv => hf12 (Fin.ext hv)
    by_cases hw1 : w.val = (f i1).val
    · exact ⟨i1, Fin.ext hw1.symm⟩
    · have hw2 : w.val = (f i2).val := by omega
      exact ⟨i2, Fin.ext hw2.symm⟩
  have hreach : ∀ t : Nat, ∃ i : Fin 6, f i = ⟨((f ⟨0, by omega⟩).val + t) % 8, by omega⟩ := by
    intro t
    induction t with
    | zero =>
        refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
        simp only
        have := (f ⟨0, by omega⟩).isLt
        omega
    | succ r ih =>
        apply hclosed _ ih
        simp only [cycleGraph]
        exact ⟨by omega, by omega⟩
  have hsurj : ∀ y : Fin 8, ∃ i : Fin 6, f i = y := by
    intro y
    let t := (y.val + 8 - (f ⟨0, by omega⟩).val) % 8
    rcases hreach t with ⟨i, hi⟩
    refine ⟨i, hi.trans (Fin.ext ?_)⟩
    have hy := y.isLt
    have hf0 := (f ⟨0, by omega⟩).isLt
    dsimp only [t]
    omega
  let g : Fin 8 → Fin 6 := fun y => Classical.choose (hsurj y)
  have hg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hsurj y)
  have hginj : ∀ y1 y2, g y1 = g y2 → y1 = y2 := fun y1 y2 heq => by
    rw [← hg y1, ← hg y2, heq]
  exact no_inj_gt (n := 6) (m := 8) (by omega) g hginj

end OMA.P_mo_104833

open OMA.S_mo_104833 OMA.P_mo_104833

theorem OMA.solution : type_of% @OMA.S_mo_104833.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact minimal characterization
    intro n G
    exact mo104833_iff G
  · -- Part 2a: Hereditary closure
    intro n m G H hG hGH
    rw [mo104833_iff] at hG ⊢
    exact ⟨fun h => hG.1 (hasInduced_trans hGH h),
           fun h => hG.2.1 (hasInduced_trans hGH h),
           fun k hk h => hG.2.2 k hk (hasInduced_trans hGH h)⟩
  · -- Part 2b: Disjoint union closure
    intro n m G H hG hH
    rw [mo104833_iff] at hG hH ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rcases hasInduced_disjointUnion path6_cutConnected h with h1 | h2
      · exact hG.1 h1
      · exact hH.1 h2
    · intro h
      rcases hasInduced_disjointUnion cycle5_cutConnected h with h1 | h2
      · exact hG.2.1 h1
      · exact hH.2.1 h2
    · intro k hk h
      rcases hasInduced_disjointUnion (antihole_cutConnected hk) h with h1 | h2
      · exact hG.2.2 k hk h1
      · exact hH.2.2 k hk h2
  · -- Part 2c: Universal vertex (apex join) closure
    intro n G hG
    rw [mo104833_iff] at hG ⊢
    exact ⟨fun h => hG.1 (hasInduced_addUniversal path6_noUniversal h),
           fun h => hG.2.1 (hasInduced_addUniversal cycle5_noUniversal h),
           fun k hk h => hG.2.2 k hk (hasInduced_addUniversal (antihole_noUniversal hk) h)⟩
  · -- Part 3: Friendship graphs F_m belong to the class
    intro m
    rw [mo104833_iff]
    exact ⟨not_hasInduced_friendship (by omega) path6_cutConnected path6_noUniversal,
           not_hasInduced_friendship (by omega) cycle5_cutConnected cycle5_noUniversal,
           fun k hk => not_hasInduced_friendship (by omega) (antihole_cutConnected hk)
             (antihole_noUniversal hk)⟩
  · -- Part 4a: Cographs (P_4-free graphs) belong to the class
    intro n G hP4
    rw [mo104833_iff]
    exact ⟨fun h => hP4 (hasInduced_trans h path6_has_path4),
           fun h => hP4 (hasInduced_trans h cycle5_has_path4),
           fun k hk h => hP4 (hasInduced_trans h (antihole_has_path4 (by omega)))⟩
  · -- Part 4b: Split graphs belong to the class
    intro n G hsp
    rw [mo104833_iff]
    exact ⟨split_no_path6 hsp,
           split_no_cycle5 hsp,
           fun k hk h => split_no_cycle4 hsp (hasInduced_trans h (antihole_has_cycle4 hk))⟩
  · -- Part 5: C_4 and C_6 belong to the class
    constructor
    · rw [mo104833_iff]
      exact ⟨not_hasInduced_of_gt (by omega),
             not_hasInduced_of_gt (by omega),
             fun k hk => not_hasInduced_of_gt (by omega)⟩
    · rw [mo104833_iff]
      have hbip6 := even_cycle_bipartite (k := 6) rfl
      refine ⟨cycle6_no_path6,
              bipartite_no_odd_cycle hbip6 (by omega) rfl,
              fun k hk => ?_⟩
      rcases antihole_has_triangle hk with ⟨h1, h2, h3⟩
      exact bipartite_no_triangle hbip6 _ _ _ h1 h2 h3
  · -- Part 6: Four-way sharp separation (P_6, C_5, C̄_6, C̄_8)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Witness 1: P_6 is Berge and antihole-free (k ≥ 5), yet not in MO104833
      have hanti : ∀ k, k ≥ 5 → ¬ HasInduced (pathGraph 6) (antiholeGraph k) := by
        intro k hk
        by_cases h5 : k = 5
        · subst h5
          intro h
          exact bipartite_no_odd_cycle path6_bipartite (by omega) rfl
            (hasInduced_trans h antihole5_has_cycle5)
        · rcases antihole_has_triangle (k := k) (by omega) with ⟨h1, h2, h3⟩
          exact bipartite_no_triangle path6_bipartite _ _ _ h1 h2 h3
      refine ⟨fun k hk hodd => ⟨bipartite_no_odd_cycle path6_bipartite (by omega) hodd,
                hanti k hk⟩,
              hanti,
              fun h => h.2.2.2 (hasInduced_refl (pathGraph 6))⟩
    · -- Witness 2: C_5 is P_6-free and C̄_k-free (k ≥ 6), yet not in MO104833
      exact ⟨not_hasInduced_of_gt (by omega),
             fun k hk => not_hasInduced_of_gt (by omega),
             fun h => (h.1 5 (by omega) rfl).1 (hasInduced_refl (cycleGraph 5))⟩
    · -- Witness 3: C̄_6 is Berge and P_6-free, yet not in MO104833
      have hbip6 := even_cycle_bipartite (k := 6) rfl
      refine ⟨fun k hk hodd => ?_, ?_, fun h => h.2.1 (hasInduced_refl (antiholeGraph 6))⟩
      · by_cases h5 : k = 5
        · subst h5
          exact ⟨fun h => bipartite_no_odd_cycle hbip6 (by omega) rfl
                   (hasInduced_trans (hasInduced_compl_left h) antihole5_has_cycle5),
                 fun h => bipartite_no_odd_cycle hbip6 (by omega) rfl
                   (hasInduced_compl.mp h)⟩
        · exact ⟨not_hasInduced_of_gt (by omega), not_hasInduced_of_gt (by omega)⟩
      · intro h
        rcases compl_path6_has_triangle with ⟨h1, h2, h3⟩
        exact bipartite_no_triangle hbip6 _ _ _ h1 h2 h3 (hasInduced_compl_left h)
    · -- Witness 4: C̄_8 is Berge, P_6-free, and C̄_6-free, yet not in MO104833
      have hbip8 := even_cycle_bipartite (k := 8) rfl
      refine ⟨fun k hk hodd => ?_, ?_, ?_,
              fun h => (h.2.2.1 8 (by omega) rfl).2 (hasInduced_refl (antiholeGraph 8))⟩
      · constructor
        · intro h
          have hc := hasInduced_compl_left h
          by_cases h5 : k = 5
          · subst h5
            exact bipartite_no_odd_cycle hbip8 (by omega) rfl
              (hasInduced_trans hc antihole5_has_cycle5)
          · rcases antihole_has_triangle (k := k) (by omega) with ⟨h1, h2, h3⟩
            exact bipartite_no_triangle hbip8 _ _ _ h1 h2 h3 hc
        · intro h
          exact bipartite_no_odd_cycle hbip8 (by omega) hodd (hasInduced_compl.mp h)
      · intro h
        rcases compl_path6_has_triangle with ⟨h1, h2, h3⟩
        exact bipartite_no_triangle hbip8 _ _ _ h1 h2 h3 (hasInduced_compl_left h)
      · intro h
        exact cycle8_no_cycle6 (hasInduced_compl.mp h)
