import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
Extends the fifteen-label table by a sixteenth label. A triple ending at the new
label is positive exactly when its first two labels form a terminal pair reachable
from the end of a negative five-chain. If the step failed, the extended table would
satisfy the packet rule, have no positive five-chain, no negative six-chain and no
joined chain pairs, and keep the central quartet. The four obligations rule out such
a sixteen-label table, split by two further turns.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

private theorem pkt_of (x : Bool) (y z w : Prop) [Decidable y] [Decidable z] [Decidable w]
    (ht : x = true → (w → z) ∧ (z → y)) (hf : x = false → (y → z) ∧ (z → w)) :
    (x = decide y ∧ decide y = decide z) ∨ (x = decide y ∧ decide z = decide w) ∨
    (decide y = decide z ∧ decide z = decide w) := by
  cases x <;> by_cases hy : y <;> by_cases hz : z <;> by_cases hw : w <;> simp_all

private theorem mk2 {h : Fin 15 → Fin 15 → Fin 15 → Bool} {s : Bool} {a b : Fin 15}
    (h0 : a < b)  :
    ∃ f : ℕ → Fin 15, f 0 = a ∧ f (2-2) = a ∧ f (2-1) = b ∧
      (∀ i, i+1 < 2 → f i < f (i+1)) ∧ ∀ i, i+2 < 2 → h (f i) (f (i+1)) (f (i+2)) = s := by
  refine ⟨fun i => if i = 0 then a else b, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi' : i < 2 := by omega
    interval_cases i <;> simp_all
  · intro i hi
    omega

private theorem mk3 {h : Fin 15 → Fin 15 → Fin 15 → Bool} {s : Bool} {a b c : Fin 15}
    (h0 : a < b) (h1 : b < c) (t0 : h a b c = s) :
    ∃ f : ℕ → Fin 15, f 0 = a ∧ f (3-2) = b ∧ f (3-1) = c ∧
      (∀ i, i+1 < 3 → f i < f (i+1)) ∧ ∀ i, i+2 < 3 → h (f i) (f (i+1)) (f (i+2)) = s := by
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all

private theorem mk4 {h : Fin 15 → Fin 15 → Fin 15 → Bool} {s : Bool} {a b c d : Fin 15}
    (h0 : a < b) (h1 : b < c) (h2 : c < d) (t0 : h a b c = s) (t1 : h b c d = s) :
    ∃ f : ℕ → Fin 15, f 0 = a ∧ f (4-2) = c ∧ f (4-1) = d ∧
      (∀ i, i+1 < 4 → f i < f (i+1)) ∧ ∀ i, i+2 < 4 → h (f i) (f (i+1)) (f (i+2)) = s := by
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all

private theorem mk5 {h : Fin 15 → Fin 15 → Fin 15 → Bool} {s : Bool} {a b c d e : Fin 15}
    (h0 : a < b) (h1 : b < c) (h2 : c < d) (h3 : d < e) (t0 : h a b c = s) (t1 : h b c d = s) (t2 : h c d e = s) :
    ∃ f : ℕ → Fin 15, f 0 = a ∧ f (5-2) = d ∧ f (5-1) = e ∧
      (∀ i, i+1 < 5 → f i < f (i+1)) ∧ ∀ i, i+2 < 5 → h (f i) (f (i+1)) (f (i+2)) = s := by
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all

private theorem mk6 {h : Fin 15 → Fin 15 → Fin 15 → Bool} {s : Bool} {a b c d e k : Fin 15}
    (h0 : a < b) (h1 : b < c) (h2 : c < d) (h3 : d < e) (h4 : e < k) (t0 : h a b c = s) (t1 : h b c d = s) (t2 : h c d e = s) (t3 : h d e k = s) :
    ∃ f : ℕ → Fin 15, f 0 = a ∧ f (6-2) = e ∧ f (6-1) = k ∧
      (∀ i, i+1 < 6 → f i < f (i+1)) ∧ ∀ i, i+2 < 6 → h (f i) (f (i+1)) (f (i+2)) = s := by
  refine ⟨fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else k, rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all
  · intro i hi
    have hi' : i < 6 := by omega
    interval_cases i <;> simp_all

/-- No sixteen-label table with the central quartet and two prescribed turns. -/
def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = true → g 5 6 8 = true → False

/-- No sixteen-label table with the central quartet and two prescribed turns. -/
def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = true → g 5 6 8 = false → False

/-- No sixteen-label table with the central quartet and two prescribed turns. -/
def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = false → g 8 9 10 = true → False

/-- No sixteen-label table with the central quartet and two prescribed turns. -/
def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)) →
  g 6 7 8 = true → g 6 7 9 = true → g 6 8 9 = false → g 7 8 9 = false →
  g 6 9 10 = false → g 8 9 10 = false → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro q1 q2 q3 q4 h C K M L hK p1 p2 p3 p4 n5 n6 m44 m35 _
  by_contra NC
  classical
  let R : Fin 15 × Fin 15 → Prop := fun q => ∃ a p, C false 5 a p ∧ Relation.ReflTransGen L p q
  have Rstep : ∀ p q, L p q → R p → R q := fun p q l ⟨a, p0, c, r⟩ => ⟨a, p0, c, r.tail l⟩
  have Rseed : ∀ a p, C false 5 a p → R p := fun a p c => ⟨a, p, c, .refl⟩
  have Rexcl : ∀ b q, R q → C true 4 b q → False :=
    fun b q ⟨a, p, c, r⟩ c4 => NC ⟨a, b, p, q, c, r, c4⟩
  let cl : Fin 16 → Fin 15 := fun x => ⟨min x.val 14, by omega⟩
  let g : Fin 16 → Fin 16 → Fin 16 → Bool := fun x y z =>
    if z.val = 15 then decide (R (cl x, cl y)) else h (cl x) (cl y) (cl z)
  have gL : ∀ x y z : Fin 16, z.val ≠ 15 → g x y z = h (cl x) (cl y) (cl z) := by
    intro x y z hz
    show (if z.val = 15 then _ else _) = _
    rw [if_neg hz]
  have gR : ∀ x y z : Fin 16, z.val = 15 → g x y z = decide (R (cl x, cl y)) := by
    intro x y z hz
    show (if z.val = 15 then _ else _) = _
    rw [if_pos hz]
  have clt : ∀ x y : Fin 16, x < y → y.val < 15 → cl x < cl y := by
    intro x y hxy hy
    rw [Fin.lt_def] at hxy ⊢
    show min x.val 14 < min y.val 14
    omega
  have Pk : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨ (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d) := by
    intro a b c d hab hbc hcd
    have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; have := Fin.lt_def.mp hcd; have := d.isLt
    by_cases hd : d.val = 15
    · rw [gR a b d hd, gR a c d hd, gR b c d hd, gL a b c (by omega)]
      have ab := clt a b hab (by omega); have bc := clt b c hbc (by omega)
      apply pkt_of
      · intro hx
        refine ⟨Rstep _ _ (Or.inl ⟨cl a, cl b, cl c, ab, bc, ?_⟩),
          Rstep _ _ (Or.inl ⟨cl a, cl b, cl c, ab, bc, ?_⟩)⟩ <;> simp [hx]
      · intro hx
        refine ⟨Rstep _ _ (Or.inl ⟨cl a, cl b, cl c, ab, bc, ?_⟩),
          Rstep _ _ (Or.inl ⟨cl a, cl b, cl c, ab, bc, ?_⟩)⟩ <;> simp [hx]
    · rw [gL a b c (by omega), gL a b d hd, gL a c d hd, gL b c d hd]
      exact hK _ _ _ _ (clt a b hab (by omega)) (clt b c hbc (by omega)) (clt c d hcd (by omega))
  have N5 : ∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true) := by
    intro a b c d e hab hbc hcd hde ⟨t1, t2, t3⟩
    have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; have := Fin.lt_def.mp hcd
    have := Fin.lt_def.mp hde; have := e.isLt
    rw [gL a b c (by omega)] at t1
    rw [gL b c d (by omega)] at t2
    by_cases he : e.val = 15
    · rw [gR c d e he] at t3
      exact Rexcl _ _ (of_decide_eq_true t3)
        (mk4 (clt a b hab (by omega)) (clt b c hbc (by omega)) (clt c d hcd (by omega)) t1 t2)
    · rw [gL c d e he] at t3
      exact n5 ⟨cl a, (cl d, cl e), mk5 (clt a b hab (by omega)) (clt b c hbc (by omega))
        (clt c d hcd (by omega)) (clt d e hde (by omega)) t1 t2 t3⟩
  have N6 : ∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false) := by
    intro a b c d e f hab hbc hcd hde hef ⟨t1, t2, t3, t4⟩
    have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; have := Fin.lt_def.mp hcd
    have := Fin.lt_def.mp hde; have := Fin.lt_def.mp hef; have := f.isLt
    rw [gL a b c (by omega)] at t1
    rw [gL b c d (by omega)] at t2
    rw [gL c d e (by omega)] at t3
    by_cases hf : f.val = 15
    · rw [gR d e f hf] at t4
      exact (of_decide_eq_false t4) (Rseed _ _ (mk5 (clt a b hab (by omega))
        (clt b c hbc (by omega)) (clt c d hcd (by omega)) (clt d e hde (by omega)) t1 t2 t3))
    · rw [gL d e f hf] at t4
      exact n6 ⟨cl a, (cl e, cl f), mk6 (clt a b hab (by omega)) (clt b c hbc (by omega))
        (clt c d hcd (by omega)) (clt d e hde (by omega)) (clt e f hef (by omega)) t1 t2 t3 t4⟩
  have J44 : ∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
      ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false) := by
    intro a b c d e f hac hcd hdb hae hef hfb ⟨t1, t2, t3, t4⟩
    have := Fin.lt_def.mp hac; have := Fin.lt_def.mp hcd; have := Fin.lt_def.mp hdb
    have := Fin.lt_def.mp hae; have := Fin.lt_def.mp hef; have := Fin.lt_def.mp hfb; have := b.isLt
    rw [gL a c d (by omega)] at t1
    rw [gL a e f (by omega)] at t3
    by_cases hb : b.val = 15
    · rw [gR c d b hb] at t2
      rw [gR e f b hb] at t4
      exact (of_decide_eq_false t4) (Rstep _ _ (Or.inr (Or.inl ⟨cl a,
        mk3 (clt a c hac (by omega)) (clt c d hcd (by omega)) t1,
        mk3 (clt a e hae (by omega)) (clt e f hef (by omega)) t3⟩)) (of_decide_eq_true t2))
    · rw [gL c d b hb] at t2
      rw [gL e f b hb] at t4
      exact m44 (cl a) (cl d, cl b) (cl f, cl b)
        (mk4 (clt a c hac (by omega)) (clt c d hcd (by omega)) (clt d b hdb (by omega)) t1 t2)
        (mk4 (clt a e hae (by omega)) (clt e f hef (by omega)) (clt f b hfb (by omega)) t3 t4) rfl
  have J53 : ∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
      ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false) := by
    intro a b x d e f hax hxb had hde hef hfb ⟨t1, t2, t3, t4⟩
    have := Fin.lt_def.mp hax; have := Fin.lt_def.mp hxb; have := Fin.lt_def.mp had
    have := Fin.lt_def.mp hde; have := Fin.lt_def.mp hef; have := Fin.lt_def.mp hfb; have := b.isLt
    rw [gL a d e (by omega)] at t2
    rw [gL d e f (by omega)] at t3
    by_cases hb : b.val = 15
    · rw [gR a x b hb] at t1
      rw [gR e f b hb] at t4
      exact (of_decide_eq_false t4) (Rstep _ _ (Or.inr (Or.inr ⟨cl a,
        mk2 (clt a x hax (by omega)),
        mk4 (clt a d had (by omega)) (clt d e hde (by omega)) (clt e f hef (by omega)) t2 t3⟩))
        (of_decide_eq_true t1))
    · rw [gL a x b hb] at t1
      rw [gL e f b hb] at t4
      exact m35 (cl a) (cl x, cl b) (cl f, cl b) (mk3 (clt a x hax (by omega)) (clt x b hxb (by omega)) t1)
        (mk5 (clt a d had (by omega)) (clt d e hde (by omega)) (clt e f hef (by omega))
          (clt f b hfb (by omega)) t2 t3 t4) rfl
  have e6 : cl 6 = 6 := rfl
  have e7 : cl 7 = 7 := rfl
  have e8 : cl 8 = 8 := rfl
  have e9 : cl 9 = 9 := rfl
  have s1 : g 6 7 8 = true := by rw [gL _ _ _ (by decide), e6, e7, e8]; exact p1
  have s2 : g 6 7 9 = true := by rw [gL _ _ _ (by decide), e6, e7, e9]; exact p2
  have s3 : g 6 8 9 = false := by rw [gL _ _ _ (by decide), e6, e8, e9]; exact p3
  have s4 : g 7 8 9 = false := by rw [gL _ _ _ (by decide), e7, e8, e9]; exact p4
  cases c1 : g 6 9 10
  · cases c2 : g 8 9 10
    · exact q4 g Pk N5 N6 J44 J53 s1 s2 s3 s4 c1 c2
    · exact q3 g Pk N5 N6 J44 J53 s1 s2 s3 s4 c1 c2
  · cases c2 : g 5 6 8
    · exact q2 g Pk N5 N6 J44 J53 s1 s2 s3 s4 c1 c2
    · exact q1 g Pk N5 N6 J44 J53 s1 s2 s3 s4 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
