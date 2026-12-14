import OMAStatements.S_mo_427797

open OMA.S_mo_427797

namespace OMA.P_mo_427797

variable {V : IntegralQuantale}

theorem extD {p q : Dist V} (h : ∀ t, p.val t = q.val t) : p = q := by
  cases p; cases q; congr; exact funext h

theorem eqbot {x : V.Carrier} (h : V.le x V.bot) : x = V.bot :=
  V.le_antisymm h (V.bot_le _)

theorem jle {x y z : V.Carrier} : V.le (V.join x y) z ↔ V.le x z ∧ V.le y z :=
  ⟨fun h => ⟨V.le_trans (V.le_join_left _ _) h, V.le_trans (V.le_join_right _ _) h⟩,
    fun h => V.join_le h.1 h.2⟩

theorem fjle (n : Nat) (f : Nat → V.Carrier) (z : V.Carrier) :
    V.le (finJoin V n f) z ↔ ∀ i, i < n → V.le (f i) z := by
  induction n with
  | zero => simp [finJoin, V.bot_le]
  | succ n ih =>
    rw [finJoin, jle, ih]
    constructor
    · rintro ⟨h, hn⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact h i hi
      · exact hn
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem fjmul (n : Nat) (f : Nat → V.Carrier) (z : V.Carrier) :
    V.mul (finJoin V n f) z = finJoin V n (fun i => V.mul (f i) z) := by
  induction n with
  | zero => exact V.bot_mul _
  | succ n ih => rw [finJoin, V.join_mul, ih]; rfl

theorem cvle (p q : Dist V) (u : Nat) (z : V.Carrier) :
    V.le ((conv V p q).val u) z ↔
    ∀ i j : Nat, i + j = u → V.le (V.mul (p.val i) (q.val j)) z := by
  change V.le (finJoin V (u+1) _) z ↔ _
  rw [fjle]
  constructor
  · intro h i j hij
    have h' := h i (by omega)
    rwa [show u-i=j by omega] at h'
  · intro h i hi
    exact h i (u-i) (by omega)

theorem cvterm (p q : Dist V) (i j : Nat) :
    V.le (V.mul (p.val i) (q.val j)) ((conv V p q).val (i+j)) :=
  (cvle p q _ _).mp (V.le_refl _) i j rfl

theorem commC (p q : Dist V) : conv V p q = conv V q p := by
  apply extD
  intro u
  apply V.le_antisymm <;> rw [cvle] <;> intro i j h <;> rw [V.mul_comm, ← h, Nat.add_comm] <;> apply cvterm

theorem assocC (p q r : Dist V) : conv V (conv V p q) r = conv V p (conv V q r) := by
  apply extD
  intro u
  apply V.le_antisymm
  · rw [cvle]
    intro i j hij
    change V.le (V.mul (finJoin V (i+1) _) (r.val j)) _
    rw [fjmul, fjle]
    intro k hk
    rw [V.mul_assoc, ← hij]
    have he : k + (i-k+j) = i+j := by omega
    rw [← he]
    apply V.le_trans _ (cvterm p (conv V q r) k (i-k+j))
    have h := cvterm q r (i-k) j
    have hj : V.join (V.mul (q.val (i-k)) (r.val j)) ((conv V q r).val (i-k+j)) = _ :=
      V.le_antisymm (V.join_le h (V.le_refl _)) (V.le_join_right _ _)
    rw [V.mul_comm (p.val k) _, V.mul_comm (p.val k) _, ← hj, V.join_mul]
    exact V.le_join_left _ _
  · rw [cvle]
    intro i j hij
    rw [V.mul_comm]
    change V.le (V.mul (finJoin V (j+1) _) (p.val i)) _
    rw [fjmul, fjle]
    intro k hk
    rw [V.mul_comm _ (p.val i), ← V.mul_assoc, ← hij]
    have he : i+k+(j-k)=i+j := by omega
    rw [← he]
    apply V.le_trans _ (cvterm (conv V p q) r (i+k) (j-k))
    have h := cvterm p q i k
    have hj : V.join (V.mul (p.val i) (q.val k)) ((conv V p q).val (i+k)) = _ :=
      V.le_antisymm (V.join_le h (V.le_refl _)) (V.le_join_right _ _)
    rw [← hj, V.join_mul]
    exact V.le_join_left _ _

theorem unitC (p : Dist V) : conv V (dirac V (some 0)) p = p := by
  apply extD
  intro u
  apply V.le_antisymm
  · rw [cvle]
    intro i j h
    simp only [dirac, Nat.zero_le, if_true, V.top_mul]
    exact p.mono (by omega)
  · simpa [dirac, V.top_mul] using cvterm (dirac V (some 0)) p 0 u

theorem botC (p : Dist V) : conv V (Dist.bot V) p = Dist.bot V := by
  apply extD
  intro u
  apply eqbot
  rw [cvle]
  intro i j _
  exact (V.bot_mul _).symm ▸ V.le_refl _

theorem joinC (p q r : Dist V) : conv V (Dist.join p q) r = Dist.join (conv V p r) (conv V q r) := by
  apply extD
  intro u
  apply V.le_antisymm
  · rw [cvle]
    intro i j h
    change V.le (V.mul (V.join (p.val i) (q.val i)) (r.val j)) _
    rw [V.join_mul]
    exact V.join_le (V.le_trans (h ▸ cvterm p r i j) (V.le_join_left _ _))
      (V.le_trans (h ▸ cvterm q r i j) (V.le_join_right _ _))
  · apply V.join_le <;> rw [cvle] <;> intro i j h
    · apply V.le_trans _ (h ▸ cvterm (Dist.join p q) r i j)
      change V.le _ (V.mul (V.join _ _) _)
      rw [V.join_mul]; exact V.le_join_left _ _
    · apply V.le_trans _ (h ▸ cvterm (Dist.join p q) r i j)
      change V.le _ (V.mul (V.join _ _) _)
      rw [V.join_mul]; exact V.le_join_right _ _

theorem dirC (a b : ENat) : dirac V (ENat.add a b) = conv V (dirac V a) (dirac V b) := by
  cases a with
  | none => cases b <;> exact (botC _).symm
  | some a =>
    cases b with
    | none => rw [commC]; exact (botC _).symm
    | some b =>
      apply extD
      intro u
      apply V.le_antisymm
      · change V.le (if a+b≤u then V.top else V.bot) _
        split
        · rename_i h
          simpa [dirac, V.top_mul, show b ≤ u-a by omega, show a+(u-a)=u by omega] using cvterm (dirac V (some a)) (dirac V (some b)) a (u-a)
        · exact V.bot_le _
      · rw [cvle]
        intro i j hij
        change V.le (V.mul (if a≤i then V.top else V.bot) (if b≤j then V.top else V.bot)) (if a+b≤u then V.top else V.bot)
        by_cases h : a+b≤u
        · simp only [h, if_true]; exact V.le_top _
        · by_cases ha : a≤i
          · simp [ha, h, show ¬ b≤j by omega, V.top_mul, V.le_refl]
          · simp [ha, h, V.bot_mul, V.le_refl]

theorem dirorder (hV : V.bot ≠ V.top) (a b : ENat) :
    ENat.le a b ↔ Dist.le (dirac V b) (dirac V a) := by
  cases a <;> cases b <;> simp only [ENat.le, dirac, Dist.le, Dist.bot]
  · simp [V.le_refl]
  · rename_i b
    constructor
    · intro hf; exact False.elim hf
    · intro h
      exact hV (eqbot (by simpa using h b)).symm
  · simp [V.bot_le]
  · rename_i a b
    constructor
    · intro h t
      by_cases ht : b≤t
      · simp [ht, show a≤t by omega, V.le_refl]
      · simp [ht, V.bot_le]
    · intro h
      by_contra hn
      exact hV (eqbot (by simpa [hn] using h b)).symm

theorem adj (p : Dist V) (d : ENat) :
    IsLeftAdjointVal V p d ↔ ∀ t : Nat, p.val t = V.bot ↔ ¬ ENat.le d (some t) := by
  have hcut (t : Nat) : Dist.le p (dirac V (some (t+1))) ↔ p.val t = V.bot := by
    constructor
    · intro h; apply eqbot; simpa [dirac, show ¬ t+1≤t by omega] using h t
    · intro h i
      by_cases hi : t+1≤i
      · simpa [dirac, hi] using V.le_top (p.val i)
      · simp only [dirac, hi, if_false]; simpa [h] using p.mono (show i≤t by omega)
  constructor
  · intro h t; rw [← hcut, ← h]; cases d <;> simp [ENat.le] <;> omega
  · intro h e
    cases e with
    | none =>
      cases d with
      | none =>
        constructor
        · intro _ t
          have hb := (h t).mpr (fun hf => hf)
          change V.le (p.val t) V.bot
          rw [hb]; exact V.le_refl _
        · intro _; trivial
      | some d =>
        constructor
        · intro hf; exact False.elim hf
        · intro hb
          exact (h d).mp (eqbot (hb d)) (Nat.le_refl _)
    | some e =>
      cases e with
      | zero =>
        constructor
        · intro _ t; simpa [dirac] using V.le_top (p.val t)
        · intro _; cases d <;> simp [ENat.le]
      | succ e =>
        rw [hcut, h]; cases d <;> simp [ENat.le] <;> omega

theorem cvbot (p q : Dist V) (u : Nat) :
    (conv V p q).val u = V.bot ↔ ∀ i j, i+j=u → V.mul (p.val i) (q.val j) = V.bot := by
  constructor
  · intro h i j hij; apply eqbot
    simpa [hij, h] using cvterm p q i j
  · intro h; apply eqbot; rw [cvle]; intro i j hij; rw [h i j hij]; exact V.le_refl _

theorem adjC (nz : NoZeroDivisors V) (p q : Dist V) (a b : ENat)
    (ha : IsLeftAdjointVal V p a) (hb : IsLeftAdjointVal V q b) :
    IsLeftAdjointVal V (conv V p q) (ENat.add a b) := by
  rw [adj] at ha hb ⊢
  intro u
  rw [cvbot]
  constructor
  · intro h hle
    cases a <;> cases b <;> simp [ENat.add, ENat.le] at hle
    rename_i a b
    rcases nz _ _ (h a (u-a) (by omega)) with h' | h'
    · exact (ha a).mp h' (Nat.le_refl _)
    · exact (hb (u-a)).mp h' (by change b≤u-a; omega)
  · intro h i j hij
    by_cases hi : ENat.le a (some i)
    · have hj : ¬ ENat.le b (some j) := by
        intro hj
        apply h
        cases a <;> cases b <;> simp [ENat.le, ENat.add] at hi hj ⊢ <;> omega
      rw [(hb j).mpr hj, V.mul_comm, V.bot_mul]
    · rw [(ha i).mpr hi, V.bot_mul]

end OMA.P_mo_427797

open OMA.P_mo_427797

theorem OMA.solution : type_of% @OMA.S_mo_427797.main := by
  refine ⟨fun V => ⟨assocC, commC, unitC, joinC, botC, dirC⟩, ?_, ?_, ?_, ?_⟩
  · intro V hv
    let P (M : LawvereMet) : ProbMet V := {
      X := M.X
      prob := fun x y => dirac V (M.dist x y)
      prob_self := fun x => by rw [M.dist_self]
      prob_triangle := fun x y z => by rw [← dirC]; exact (dirorder hv _ _).mp (M.dist_triangle x y z) }
    refine ⟨P, fun M => Equiv.refl _, ?_, ?_⟩
    · intros; rfl
    · intro M N f; exact ⟨fun h x y => (dirorder hv _ _).mp (h x y), fun h x y => (dirorder hv _ _).mpr (h x y)⟩
  · intro V hv
    refine ⟨?_, fun d e => dirorder hv e d, adjC⟩
    intro p a b ha hb
    have hab := (ha a).mp (by cases a <;> simp [ENat.le])
    have hba := (hb b).mp (by cases b <;> simp [ENat.le])
    have h1 := (ha b).mpr hba
    have h2 := (hb a).mpr hab
    cases a <;> cases b <;> simp [ENat.le] at h1 h2 ⊢
    omega
  · refine ⟨by change false ≠ true; decide, ?_, rfl, ?_⟩
    · intro x y; cases x <;> cases y <;> simp [boolQuantale]
    · intro h
      have hh := congrArg (fun p : Dist boolQuantale => p.val 0) h
      contradiction
  · refine ⟨by change (0 : Fin 3) ≠ 2; decide, ?_, ?_, ?_, ?_⟩
    · intro h
      have hh := h ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
      exact hh.elim (by change (1 : Fin 3) ≠ 0; decide) (by change (1 : Fin 3) ≠ 0; decide)
    · rw [adj]; intro t; change (1 : Fin 3) = 0 ↔ ¬ 0≤t; simp
    · rw [adj]; intro t; rw [cvbot]; exact ⟨fun _ hf => hf, fun _ i j _ => rfl⟩
    · let P : ProbMet luk3Quantale := {
        X := Bool
        prob := fun x y => if x=y then dirac luk3Quantale (some 0) else halfConst
        prob_self := fun x => if_pos rfl
        prob_triangle := fun x y z => by
          by_cases h : x=z
          · subst z; simp only [if_pos rfl]; intro t; exact luk3Quantale.le_top _
          · have hh : x=y ∨ y=z := by cases x <;> cases y <;> cases z <;> simp_all
            rcases hh with rfl | rfl
            · simp only [if_pos rfl, if_neg h, if_true, unitC]; exact fun _ => luk3Quantale.le_refl _
            · simp only [if_pos rfl, if_neg h, if_true, commC halfConst _, unitC]; exact fun _ => luk3Quantale.le_refl _ }
      refine ⟨P, Equiv.refl _, ?_⟩
      intro d h
      have hh := congrArg (fun p : Dist luk3Quantale => p.val 0) h
      change halfConst.val 0 = (dirac luk3Quantale d).val 0 at hh
      cases d with
      | none => change (1 : Fin 3) = 0 at hh; exact (by decide : (1 : Fin 3) ≠ 0) hh
      | some d =>
        cases d with
        | zero => change (1 : Fin 3) = 2 at hh; exact (by decide : (1 : Fin 3) ≠ 2) hh
        | succ d =>
          change (1 : Fin 3) = (if d+1 ≤ 0 then 2 else 0) at hh
          simp at hh
