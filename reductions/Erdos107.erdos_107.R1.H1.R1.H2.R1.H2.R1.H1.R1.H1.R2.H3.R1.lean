import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
Turns the signature-level step into the plain sixteen-label problem. If the step failed,
one could read a full sixteen-label table off the reachable set: the two outer label rows
are filled by reachability, the middle by the given signature. That table would obey every
rule, keep the long chord at a single value and the central quartet, so it is ruled out by
the two obligations, split by one more turn.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1

private theorem window {S : Finset (Fin 16)} (hS : S.card ≤ 6) :
    ∃ e : Fin 6 ↪o Fin 16, ∀ x ∈ S, ∃ j, e j = x := by
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hS (by simp)
  refine ⟨T.orderEmbOfFin hT, fun x hx => ?_⟩
  have hx' : x ∈ Set.range (T.orderEmbOfFin hT) := by
    rw [Finset.range_orderEmbOfFin]; exact hST hx
  exact hx'

private theorem wP {F : Fin 16 → Fin 16 → Fin 16 → Bool} {e : Fin 6 ↪o Fin 16}
    (hg : ∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F (e a) (e b) (e c) = F (e a) (e b) (e d) ∧ F (e a) (e b) (e d) = F (e a) (e c) (e d)) ∨
      (F (e a) (e b) (e c) = F (e a) (e b) (e d) ∧ F (e a) (e c) (e d) = F (e b) (e c) (e d)) ∨
      (F (e a) (e b) (e d) = F (e a) (e c) (e d) ∧ F (e a) (e c) (e d) = F (e b) (e c) (e d)))
    {a b c d : Fin 16} (ha : ∃ j, e j = a) (hb : ∃ j, e j = b) (hc : ∃ j, e j = c)
    (hd : ∃ j, e j = d) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    (F a b c = F a b d ∧ F a b d = F a c d) ∨ (F a b c = F a b d ∧ F a c d = F b c d) ∨
      (F a b d = F a c d ∧ F a c d = F b c d) := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc; obtain ⟨d, rfl⟩ := hd
  exact hg a b c d (e.lt_iff_lt.mp h1) (e.lt_iff_lt.mp h2) (e.lt_iff_lt.mp h3)

private theorem w5 {F : Fin 16 → Fin 16 → Fin 16 → Bool} {e : Fin 6 ↪o Fin 16}
    (hg : ¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F (e a) (e b) (e c) = true ∧
      F (e b) (e c) (e d) = true ∧ F (e c) (e d) (e x) = true)
    {a b c d x : Fin 16} (ha : ∃ j, e j = a) (hb : ∃ j, e j = b) (hc : ∃ j, e j = c)
    (hd : ∃ j, e j = d) (hx : ∃ j, e j = x) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < x)
    (t1 : F a b c = true) (t2 : F b c d = true) (t3 : F c d x = true) : False := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc; obtain ⟨d, rfl⟩ := hd
  obtain ⟨x, rfl⟩ := hx
  exact hg ⟨a, b, c, d, x, e.lt_iff_lt.mp h1, e.lt_iff_lt.mp h2, e.lt_iff_lt.mp h3,
    e.lt_iff_lt.mp h4, t1, t2, t3⟩

private theorem w6 {F : Fin 16 → Fin 16 → Fin 16 → Bool} {e : Fin 6 ↪o Fin 16}
    (hg : ¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F (e a) (e b) (e c) = false ∧ F (e b) (e c) (e d) = false ∧ F (e c) (e d) (e x) = false ∧
      F (e d) (e x) (e y) = false)
    {a b c d x y : Fin 16} (ha : ∃ j, e j = a) (hb : ∃ j, e j = b) (hc : ∃ j, e j = c)
    (hd : ∃ j, e j = d) (hx : ∃ j, e j = x) (hy : ∃ j, e j = y) (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < x) (h5 : x < y) (t1 : F a b c = false) (t2 : F b c d = false)
    (t3 : F c d x = false) (t4 : F d x y = false) : False := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc; obtain ⟨d, rfl⟩ := hd
  obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
  exact hg ⟨a, b, c, d, x, y, e.lt_iff_lt.mp h1, e.lt_iff_lt.mp h2, e.lt_iff_lt.mp h3,
    e.lt_iff_lt.mp h4, e.lt_iff_lt.mp h5, t1, t2, t3, t4⟩

private theorem wM {F : Fin 16 → Fin 16 → Fin 16 → Bool} {e : Fin 6 ↪o Fin 16}
    (hg : ¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F (e a) (e x) (e y) = true ∧ F (e x) (e y) (e b) = true ∧ F (e a) (e u) (e v) = false ∧
      F (e u) (e v) (e b) = false)
    {a x y b u v : Fin 16} (ha : ∃ j, e j = a) (hx : ∃ j, e j = x) (hy : ∃ j, e j = y)
    (hb : ∃ j, e j = b) (hu : ∃ j, e j = u) (hv : ∃ j, e j = v) (h1 : a < x) (h2 : x < y)
    (h3 : y < b) (h4 : a < u) (h5 : u < v) (h6 : v < b) (t1 : F a x y = true) (t2 : F x y b = true)
    (t3 : F a u v = false) (t4 : F u v b = false) : False := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy; obtain ⟨b, rfl⟩ := hb
  obtain ⟨u, rfl⟩ := hu; obtain ⟨v, rfl⟩ := hv
  exact hg ⟨a, x, y, b, u, v, e.lt_iff_lt.mp h1, e.lt_iff_lt.mp h2, e.lt_iff_lt.mp h3,
    e.lt_iff_lt.mp h4, e.lt_iff_lt.mp h5, e.lt_iff_lt.mp h6, t1, t2, t3, t4⟩

private theorem wT {F : Fin 16 → Fin 16 → Fin 16 → Bool} {e : Fin 6 ↪o Fin 16}
    (hg : ¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F (e a) (e x) (e b) = true ∧ F (e a) (e u) (e v) = false ∧ F (e u) (e v) (e w) = false ∧
      F (e v) (e w) (e b) = false)
    {a x b u v w : Fin 16} (ha : ∃ j, e j = a) (hx : ∃ j, e j = x) (hb : ∃ j, e j = b)
    (hu : ∃ j, e j = u) (hv : ∃ j, e j = v) (hw : ∃ j, e j = w) (h1 : a < x) (h2 : x < b)
    (h3 : a < u) (h4 : u < v) (h5 : v < w) (h6 : w < b) (t1 : F a x b = true) (t2 : F a u v = false)
    (t3 : F u v w = false) (t4 : F v w b = false) : False := by
  obtain ⟨a, rfl⟩ := ha; obtain ⟨x, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hb; obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv; obtain ⟨w, rfl⟩ := hw
  exact hg ⟨a, x, b, u, v, w, e.lt_iff_lt.mp h1, e.lt_iff_lt.mp h2, e.lt_iff_lt.mp h3,
    e.lt_iff_lt.mp h4, e.lt_iff_lt.mp h5, e.lt_iff_lt.mp h6, t1, t2, t3, t4⟩

private theorem pkC : ∀ x s w : Bool, ¬ ((x = s ∧ s = s) ∨ (x = s ∧ s = w) ∨ (s = s ∧ s = w)) →
    x = !s ∧ w = !s := by decide

private theorem pk3L : ∀ p1 p2 p3 m : Bool,
    ¬ ((p1 = p2 ∧ p2 = p3) ∨ (p1 = p2 ∧ p3 = m) ∨ (p2 = p3 ∧ p3 = m)) →
    (p1 ≠ p2 ∧ ∀ q : Bool, ¬ ((p1 = p2 ∧ p2 = q) ∨ (p1 = p2 ∧ q = m) ∨ (p2 = q ∧ q = m))) ∨
    (p2 ≠ p3 ∧ ∀ q : Bool, ¬ ((q = p2 ∧ p2 = p3) ∨ (q = p2 ∧ p3 = m) ∨ (p2 = p3 ∧ p3 = m))) := by
  decide

private theorem pk3R : ∀ m p1 p2 p3 : Bool,
    ¬ ((m = p1 ∧ p1 = p2) ∨ (m = p1 ∧ p2 = p3) ∨ (p1 = p2 ∧ p2 = p3)) →
    (p1 ≠ p2 ∧ ∀ q : Bool, ¬ ((m = p1 ∧ p1 = p2) ∨ (m = p1 ∧ p2 = q) ∨ (p1 = p2 ∧ p2 = q))) ∨
    (p2 ≠ p3 ∧ ∀ q : Bool, ¬ ((m = q ∧ q = p2) ∨ (m = q ∧ p2 = p3) ∨ (q = p2 ∧ p2 = p3))) := by
  decide

private theorem bits {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : Bool}
    (h : ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19].foldr (fun b n => b.toNat + 2*n) 0 : Nat) ∈ ([524289, 524291, 524295, 524303, 524307, 524311, 524319, 524343, 524351, 524415, 524927, 525183, 525311, 786435, 786439, 786447, 786451, 786455, 786463, 786959, 786975, 787039, 787071, 787295, 787327, 787455, 819219, 819731, 819739, 819743, 819803, 819807, 819839, 820059, 820063, 820095, 820223, 918367, 918399, 918527, 951135, 951167, 951295, 967551, 967679, 971775] : List Nat)) :
    b0 = true ∧ b10 = false ∧ b16 = false ∧ b19 = true := by
  have hL : ∀ n ∈ ([524289, 524291, 524295, 524303, 524307, 524311, 524319, 524343, 524351, 524415, 524927, 525183, 525311, 786435, 786439, 786447, 786451, 786455, 786463, 786959, 786975, 787039, 787071, 787295, 787327, 787455, 819219, 819731, 819739, 819743, 819803, 819807, 819839, 820059, 820063, 820095, 820223, 918367, 918399, 918527, 951135, 951167, 951295, 967551, 967679, 971775] : List Nat),
      n % 2 = 1 ∧ n / 1024 % 2 = 0 ∧ n / 65536 % 2 = 0 ∧ 524288 ≤ n := by decide
  obtain ⟨h1, h2, h3, h4⟩ := hL _ h
  simp only [List.foldr] at h1 h2 h3 h4
  have := Bool.toNat_le b1
  have := Bool.toNat_le b2
  have := Bool.toNat_le b3
  have := Bool.toNat_le b4
  have := Bool.toNat_le b5
  have := Bool.toNat_le b6
  have := Bool.toNat_le b7
  have := Bool.toNat_le b8
  have := Bool.toNat_le b9
  have := Bool.toNat_le b11
  have := Bool.toNat_le b12
  have := Bool.toNat_le b13
  have := Bool.toNat_le b14
  have := Bool.toNat_le b15
  have := Bool.toNat_le b17
  have := Bool.toNat_le b18
  cases b0 <;> cases b10 <;> cases b16 <;> cases b19 <;>
    simp only [Bool.toNat_true, Bool.toNat_false] at h1 h2 h3 h4 <;>
    first | exact ⟨rfl, rfl, rfl, rfl⟩ | omega

private theorem bff : ∀ x y : Bool, (x = false ↔ y = false) → x = y := by decide

private theorem btf : ∀ x y : Bool, (x = true ↔ y = false) → x = !y := by decide

set_option maxHeartbeats 8000000 in
private theorem core (s : Bool) (g : Fin 14 → Fin 14 → Fin 14 → Bool)
    (c1 : g 4 5 6 = true) (c2 : g 5 6 7 = false) (c3 : g 6 7 8 = false) (c4 : g 7 8 9 = true)
    (val : (Fin 16 → Fin 16 → Fin 16 → Bool) → Bool ⊕ (Bool × Fin 14 × Fin 14) → Bool)
    (vX : ∀ f i j, val f (.inr (true, i, j)) = f 0 i.succ.castSucc j.succ.castSucc)
    (vY : ∀ f i j, val f (.inr (false, i, j)) = !(f i.succ.castSucc j.succ.castSucc 15))
    (Good : (Fin 6 → Fin 6 → Fin 6 → Bool) → Prop)
    (hG : ∀ h, Good h → (∀ a b c d, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) ∧
      ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
      ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
      ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
      ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false))
    (E : Bool ⊕ (Bool × Fin 14 × Fin 14) → Bool ⊕ (Bool × Fin 14 × Fin 14) → Prop)
    (hE : ∀ u v, (∃ e : Fin 6 ↪o Fin 16, ∀ f : Fin 16 → Fin 16 → Fin 16 → Bool,
      (∀ i j k : Fin 14, i < j → j < k → f i.succ.castSucc j.succ.castSucc k.succ.castSucc = g i j k) →
      (∀ i : Fin 14, f 0 i.succ.castSucc 15 = s) →
      Good (fun i j k => f (e i) (e j) (e k)) → val f u = true → val f v = true) → E u v)
    (Q : ∀ t : Fin 16 → Fin 16 → Fin 16 → Bool,
  (∀ a b c d : Fin 16, a < b → b < c → c < d →
    (t a b c = t a b d ∧ t a b d = t a c d) ∨ (t a b c = t a b d ∧ t a c d = t b c d) ∨
    (t a b d = t a c d ∧ t a c d = t b c d)) →
  (∀ a b c d e : Fin 16, a < b → b < c → c < d → d < e →
    ¬ (t a b c = true ∧ t b c d = true ∧ t c d e = true)) →
  (∀ a b c d e f : Fin 16, a < b → b < c → c < d → d < e → e < f →
    ¬ (t a b c = false ∧ t b c d = false ∧ t c d e = false ∧ t d e f = false)) →
  (∀ a b c d e f : Fin 16, a < c → c < d → d < b → a < e → e < f → f < b →
    ¬ (t a c d = true ∧ t c d b = true ∧ t a e f = false ∧ t e f b = false)) →
  (∀ a b x d e f : Fin 16, a < x → x < b → a < d → d < e → e < f → f < b →
    ¬ (t a x b = true ∧ t a d e = false ∧ t d e f = false ∧ t e f b = false)) →
  (∀ i : Fin 16, 0 < i → i < 15 → t 0 i 15 = s) →
  t 5 6 7 = true → t 6 7 8 = false → t 7 8 9 = false → t 8 9 10 = true → False) :
    Relation.ReflTransGen E (.inl true) (.inl false) := by
  by_contra hne
  classical
  have L : ∀ {x y : Fin 16}, x < y → x.val < y.val := fun h => h
  let ix : Fin 16 → Fin 14 := fun a => ⟨min (a.val - 1) 13, by omega⟩
  have mx : ∀ a : Fin 16, 0 < a.val → a.val < 15 → (ix a).succ.castSucc = a := by
    intro a h1 h2; ext; show min (a.val - 1) 13 + 1 = a.val; omega
  let R : Bool ⊕ (Bool × Fin 14 × Fin 14) → Prop := fun v => Relation.ReflTransGen E (.inl true) v
  let f : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c =>
    if a.val = 0 then (if c.val = 15 then s else decide (R (.inr (true, ix b, ix c))))
    else if c.val = 15 then !decide (R (.inr (false, ix a, ix b))) else g (ix a) (ix b) (ix c)
  have fC : ∀ b : Fin 16, f 0 b 15 = s := by intro b; simp [f]
  have fX : ∀ b c : Fin 16, c.val < 15 → (f 0 b c = true ↔ R (.inr (true, ix b, ix c))) := by
    intro b c hc; simp [f, show c.val ≠ 15 by omega]
  have fY : ∀ a b : Fin 16, 0 < a.val → (f a b 15 = false ↔ R (.inr (false, ix a, ix b))) := by
    intro a b ha
    have ha' : a ≠ 0 := by rintro rfl; simp at ha
    simp [f, ha']
  have fM : ∀ a b c : Fin 16, 0 < a.val → c.val < 15 → f a b c = g (ix a) (ix b) (ix c) := by
    intro a b c ha hc
    have ha' : a ≠ 0 := by rintro rfl; simp at ha
    simp [f, ha', show c.val ≠ 15 by omega]
  clear_value f
  have hXR : ∀ b c : Fin 16, c.val < 15 → f 0 b c = true → R (.inr (true, ix b, ix c)) :=
    fun b c hc h => (fX b c hc).mp h
  have hXN : ∀ b c : Fin 16, c.val < 15 → f 0 b c = false → ¬ R (.inr (true, ix b, ix c)) := by
    intro b c hc h hr; rw [(fX b c hc).mpr hr] at h; exact Bool.noConfusion h
  have hYR : ∀ a b : Fin 16, 0 < a.val → f a b 15 = false → R (.inr (false, ix a, ix b)) :=
    fun a b ha h => (fY a b ha).mp h
  have hYN : ∀ a b : Fin 16, 0 < a.val → f a b 15 = true → ¬ R (.inr (false, ix a, ix b)) := by
    intro a b ha h hr; rw [(fY a b ha).mpr hr] at h; exact Bool.noConfusion h
  have vX' : ∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (b c : Fin 16), 0 < b.val → b.val < c.val → c.val < 15 →
      val F' (.inr (true, ix b, ix c)) = F' 0 b c := by
    intro F' b c h1 h2 h3; rw [vX, mx b h1 (by omega), mx c (by omega) h3]
  have vY' : ∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (a b : Fin 16), 0 < a.val → a.val < b.val → b.val < 15 →
      val F' (.inr (false, ix a, ix b)) = !(F' a b 15) := by
    intro F' a b h1 h2 h3; rw [vY, mx a h1 (by omega), mx b (by omega) h3]
  have agf : ∀ F' : Fin 16 → Fin 16 → Fin 16 → Bool,
      (∀ i j k : Fin 14, i < j → j < k → F' i.succ.castSucc j.succ.castSucc k.succ.castSucc = g i j k) →
      ∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c := by
    intro F' ag a b c h1 h2 h3 h4
    have i1 : ix a < ix b := by show min (a.val - 1) 13 < min (b.val - 1) 13; omega
    have i2 : ix b < ix c := by show min (b.val - 1) 13 < min (c.val - 1) 13; omega
    rw [fM a b c h1 h4, ← ag _ _ _ i1 i2, mx a h1 (by omega), mx b (by omega) (by omega),
      mx c (by omega) h4]
  have chf : ∀ F' : Fin 16 → Fin 16 → Fin 16 → Bool, (∀ i : Fin 14, F' 0 i.succ.castSucc 15 = s) →
      ∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s := by
    intro F' ch b h1 h2; have := ch (ix b); rwa [mx b h1 h2] at this
  have edge : ∀ (u v : Bool ⊕ (Bool × Fin 14 × Fin 14)) (S : Finset (Fin 16)), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) → Good (fun i j k => F' (e i) (e j) (e k)) →
        val F' u = true → val F' v = false → False) → R u → R v := by
    intro u v S hS H hu
    obtain ⟨e, he⟩ := window hS
    refine hu.tail (hE u v ⟨e, fun F' ag ch gd vu => ?_⟩)
    cases hv : val F' v
    · exact (H F' e (agf F' ag) (chf F' ch) he gd vu hv).elim
    · rfl
  have R0 : R (.inl true) := .refl

  have R0 : R (.inl true) := .refl
  have hne' : ¬ R (.inl false) := hne
  have edge : ∀ (u v : Bool ⊕ (Bool × Fin 14 × Fin 14)) (S : Finset (Fin 16)), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        val F' u = true → val F' v = false → False) → R u → R v := by
    intro u v S hS H hu
    obtain ⟨e, he⟩ := window hS
    refine hu.tail (hE u v ⟨e, fun F' ag ch gd vu => ?_⟩)
    obtain ⟨gP, g5, g6, gM, gT⟩ := hG _ gd
    cases hv : val F' v
    · exact (H F' e (agf F' ag) (chf F' ch) he gP g5 g6 gM gT vu hv).elim
    · rfl
  clear_value R
  have same : ∀ (u v : Bool ⊕ (Bool × Fin 14 × Fin 14)) (S : Finset (Fin 16)), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        (val F' u = true ↔ R u) → (val F' v = true ↔ R v) → False) → (R u ↔ R v) := by
    intro u v S hS H
    constructor
    · intro ru
      by_contra nv
      exact nv (edge u v S hS (fun F' e ag ch he gP g5 g6 gM gT vu vv => H F' e ag ch he gP g5 g6 gM gT
        (iff_of_true vu ru) (iff_of_false (by simp [vv]) nv)) ru)
    · intro rv
      by_contra nu
      exact nu (edge v u S hS (fun F' e ag ch he gP g5 g6 gM gT vv vu => H F' e ag ch he gP g5 g6 gM gT
        (iff_of_false (by simp [vu]) nu) (iff_of_true vv rv)) rv)
  have cX : ∀ b c : Fin 16, 0 < b.val → b.val < c.val → c.val < 15 → ∀ F' : Fin 16 → Fin 16 → Fin 16 → Bool,
      (val F' (.inr (true, ix b, ix c)) = true ↔ R (.inr (true, ix b, ix c))) → F' 0 b c = f 0 b c := by
    intro b c h1 h2 h3 F' h
    rw [vX' F' b c h1 h2 h3, ← fX b c h3] at h
    exact Bool.eq_iff_iff.mpr h
  have cY : ∀ a b : Fin 16, 0 < a.val → a.val < b.val → b.val < 15 → ∀ F' : Fin 16 → Fin 16 → Fin 16 → Bool,
      (val F' (.inr (false, ix a, ix b)) = true ↔ R (.inr (false, ix a, ix b))) → F' a b 15 = f a b 15 := by
    intro a b h1 h2 h3 F' h
    rw [vY' F' a b h1 h2 h3, ← fY a b h1] at h
    revert h; cases F' a b 15 <;> cases f a b 15 <;> simp
  have t0 : ∀ S : Finset (Fin 16), S.card ≤ 6 → (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        False) → False := by
    intro S hS H
    exact hne' ((same (.inl true) (.inl false) S hS (fun F' e ag ch he gP g5 g6 gM gT _ _ => H F' e ag ch he gP g5 g6 gM gT)).mp R0)
  have t1 : ∀ (u : Bool ⊕ (Bool × Fin 14 × Fin 14)) (S : Finset (Fin 16)), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        (val F' u = true ↔ R u) → False) → False := by
    intro u S hS H
    by_cases ru : R u
    · exact hne' ((same u (.inl false) S hS (fun F' e ag ch he gP g5 g6 gM gT k _ => H F' e ag ch he gP g5 g6 gM gT k)).mp ru)
    · exact ru ((same (.inl true) u S hS (fun F' e ag ch he gP g5 g6 gM gT _ k => H F' e ag ch he gP g5 g6 gM gT k)).mp R0)
  have tX1 : ∀ b c : Fin 16, 0 < b.val → b.val < c.val → c.val < 15 → ∀ S : Finset (Fin 16), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        F' 0 b c = f 0 b c → False) → False := by
    intro b c h1 h2 h3 S hS H
    exact t1 _ S hS (fun F' e ag ch he gP g5 g6 gM gT k => H F' e ag ch he gP g5 g6 gM gT (cX b c h1 h2 h3 F' k))
  have tY1 : ∀ a b : Fin 16, 0 < a.val → a.val < b.val → b.val < 15 → ∀ S : Finset (Fin 16), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        F' a b 15 = f a b 15 → False) → False := by
    intro a b h1 h2 h3 S hS H
    exact t1 _ S hS (fun F' e ag ch he gP g5 g6 gM gT k => H F' e ag ch he gP g5 g6 gM gT (cY a b h1 h2 h3 F' k))
  have tXX : ∀ b c b' c' : Fin 16, 0 < b.val → b.val < c.val → c.val < 15 →
      0 < b'.val → b'.val < c'.val → c'.val < 15 → ∀ S : Finset (Fin 16), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        F' 0 b c = f 0 b c → F' 0 b' c' = f 0 b' c' → False) → f 0 b c = f 0 b' c' := by
    intro b c b' c' h1 h2 h3 h1' h2' h3' S hS H
    exact Bool.eq_iff_iff.mpr ((fX b c h3).trans ((same _ _ S hS (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
      H F' e ag ch he gP g5 g6 gM gT (cX b c h1 h2 h3 F' k1) (cX b' c' h1' h2' h3' F' k2))).trans (fX b' c' h3').symm))
  have tYY : ∀ a b a' b' : Fin 16, 0 < a.val → a.val < b.val → b.val < 15 →
      0 < a'.val → a'.val < b'.val → b'.val < 15 → ∀ S : Finset (Fin 16), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        F' a b 15 = f a b 15 → F' a' b' 15 = f a' b' 15 → False) → f a b 15 = f a' b' 15 := by
    intro a b a' b' h1 h2 h3 h1' h2' h3' S hS H
    exact bff _ _ ((fY a b h1).trans ((same _ _ S hS (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
      H F' e ag ch he gP g5 g6 gM gT (cY a b h1 h2 h3 F' k1) (cY a' b' h1' h2' h3' F' k2))).trans (fY a' b' h1').symm))
  have tXY : ∀ b c a' b' : Fin 16, 0 < b.val → b.val < c.val → c.val < 15 →
      0 < a'.val → a'.val < b'.val → b'.val < 15 → ∀ S : Finset (Fin 16), S.card ≤ 6 →
      (∀ (F' : Fin 16 → Fin 16 → Fin 16 → Bool) (e : Fin 6 ↪o Fin 16),
        (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 → F' a b c = f a b c) →
        (∀ b : Fin 16, 0 < b.val → b.val < 15 → F' 0 b 15 = s) →
        (∀ x ∈ S, ∃ j, e j = x) →
        (∀ a b c d : Fin 6, a < b → b < c → c < d →
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e b) (e d) = F' (e a) (e c) (e d)) ∨
      (F' (e a) (e b) (e c) = F' (e a) (e b) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d)) ∨
      (F' (e a) (e b) (e d) = F' (e a) (e c) (e d) ∧ F' (e a) (e c) (e d) = F' (e b) (e c) (e d))) →
        (¬ ∃ a b c d x : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ F' (e a) (e b) (e c) = true ∧
      F' (e b) (e c) (e d) = true ∧ F' (e c) (e d) (e x) = true) →
        (¬ ∃ a b c d x y : Fin 6, a < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧
      F' (e a) (e b) (e c) = false ∧ F' (e b) (e c) (e d) = false ∧ F' (e c) (e d) (e x) = false ∧
      F' (e d) (e x) (e y) = false) →
        (¬ ∃ a x y b u v : Fin 6, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      F' (e a) (e x) (e y) = true ∧ F' (e x) (e y) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧
      F' (e u) (e v) (e b) = false) →
        (¬ ∃ a x b u v w : Fin 6, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      F' (e a) (e x) (e b) = true ∧ F' (e a) (e u) (e v) = false ∧ F' (e u) (e v) (e w) = false ∧
      F' (e v) (e w) (e b) = false) →
        F' 0 b c = f 0 b c → F' a' b' 15 = f a' b' 15 → False) → f 0 b c = !f a' b' 15 := by
    intro b c a' b' h1 h2 h3 h1' h2' h3' S hS H
    exact btf _ _ ((fX b c h3).trans ((same _ _ S hS (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
      H F' e ag ch he gP g5 g6 gM gT (cX b c h1 h2 h3 F' k1) (cY a' b' h1' h2' h3' F' k2))).trans (fY a' b' h1').symm))
  -- packet rule
  have hPk : ∀ a b c d : Fin 16, a < b → b < c → c < d →
      (f a b c = f a b d ∧ f a b d = f a c d) ∨ (f a b c = f a b d ∧ f a c d = f b c d) ∨
      (f a b d = f a c d ∧ f a c d = f b c d) := by
    intro a b c d l1 l2 l3
    have m1 := L l1; have m2 := L l2; have m3 := L l3
    by_contra hp
    rcases Nat.eq_zero_or_pos a.val with ha | ha <;>
      rcases (show d.val = 15 ∨ d.val < 15 by omega) with hd | hd
    · obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : d = 15 := Fin.ext hd
      rw [fC b, fC c] at hp
      obtain ⟨hx, hw⟩ := pkC _ _ _ hp
      have := tXY b c b c (by omega) m2 (by omega) (by omega) m2 (by omega) {0, b, c, 15, 15, 15}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 => by
        have := wP (F := F') (e := e) gP (he 0 (by simp)) (he b (by simp)) (he c (by simp)) (he 15 (by simp)) l1 l2 l3
        rw [k1, k2, ch b (by omega) (by omega), ch c (by omega) (by omega)] at this
        exact hp this)
      rw [hx, hw] at this
      cases s <;> simp at this
    · obtain rfl : a = 0 := Fin.ext ha
      rcases pk3L _ _ _ _ hp with ⟨hn, hq⟩ | ⟨hn, hq⟩
      · exact hn (tXX b c b d (by omega) m2 (by omega) (by omega) (by omega) hd {0, b, c, d, d, d}
          Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 => by
          have := wP (F := F') (e := e) gP (he 0 (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) l1 l2 l3
          rw [k1, k2, ag b c d (by omega) m2 m3 hd] at this
          exact hq _ this))
      · exact hn (tXX b d c d (by omega) (by omega) hd (by omega) m3 hd {0, b, c, d, d, d}
          Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 => by
          have := wP (F := F') (e := e) gP (he 0 (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) l1 l2 l3
          rw [k1, k2, ag b c d (by omega) m2 m3 hd] at this
          exact hq _ this))
    · obtain rfl : d = 15 := Fin.ext hd
      rcases pk3R _ _ _ _ hp with ⟨hn, hq⟩ | ⟨hn, hq⟩
      · exact hn (tYY a b a c ha m1 (by omega) ha (by omega) (by omega) {a, b, c, 15, 15, 15}
          Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 => by
          have := wP (F := F') (e := e) gP (he a (by simp)) (he b (by simp)) (he c (by simp)) (he 15 (by simp)) l1 l2 l3
          rw [k1, k2, ag a b c ha m1 m2 (by omega)] at this
          exact hq _ this))
      · exact hn (tYY a c b c ha (by omega) (by omega) (by omega) m2 (by omega) {a, b, c, 15, 15, 15}
          Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 => by
          have := wP (F := F') (e := e) gP (he a (by simp)) (he b (by simp)) (he c (by simp)) (he 15 (by simp)) l1 l2 l3
          rw [k1, k2, ag a b c ha m1 m2 (by omega)] at this
          exact hq _ this))
    · exact t0 {a, b, c, d, d, d} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT => by
        have := wP (F := F') (e := e) gP (he a (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) l1 l2 l3
        rw [ag a b c ha m1 m2 (by omega), ag a b d ha (by omega) (by omega) hd,
          ag a c d ha (by omega) m3 hd, ag b c d (by omega) m2 m3 hd] at this
        exact hp this)
  -- no positive five-chain
  have hN5 : ∀ a b c d x : Fin 16, a < b → b < c → c < d → d < x →
      ¬ (f a b c = true ∧ f b c d = true ∧ f c d x = true) := by
    intro a b c d x l1 l2 l3 l4 ⟨u1, u2, u3⟩
    have m1 := L l1; have m2 := L l2; have m3 := L l3; have m4 := L l4
    have i2 : ∀ F' : Fin 16 → Fin 16 → Fin 16 → Bool, (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 →
        F' a b c = f a b c) → F' b c d = true := fun F' ag => by
      rw [ag b c d (by omega) m2 m3 (by omega)]; exact u2
    rcases Nat.eq_zero_or_pos a.val with ha | ha <;>
      rcases (show x.val = 15 ∨ x.val < 15 by omega) with hd | hd
    · obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : x = 15 := Fin.ext hd
      have := tXY b c c d (by omega) m2 (by omega) (by omega) m3 (by omega) {0, b, c, d, 15, 15}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
        w5 (F := F') (e := e) g5 (he 0 (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he 15 (by simp)) l1 l2 l3 l4
          (by rw [k1]; exact u1) (i2 F' ag) (by rw [k2]; exact u3))
      rw [u1, u3] at this; exact absurd this (by decide)
    · obtain rfl : a = 0 := Fin.ext ha
      exact tX1 b c (by omega) m2 (by omega) {0, b, c, d, x, x} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 =>
        w5 (F := F') (e := e) g5 (he 0 (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he x (by simp)) l1 l2 l3 l4
          (by rw [k1]; exact u1) (i2 F' ag) (by rw [ag c d x (by omega) m3 m4 hd]; exact u3))
    · obtain rfl : x = 15 := Fin.ext hd
      exact tY1 c d (by omega) m3 (by omega) {a, b, c, d, 15, 15} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k2 =>
        w5 (F := F') (e := e) g5 (he a (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he 15 (by simp)) l1 l2 l3 l4
          (by rw [ag a b c ha m1 m2 (by omega)]; exact u1) (i2 F' ag) (by rw [k2]; exact u3))
    · exact t0 {a, b, c, d, x, x} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT =>
        w5 (F := F') (e := e) g5 (he a (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he x (by simp)) l1 l2 l3 l4
          (by rw [ag a b c ha m1 m2 (by omega)]; exact u1) (i2 F' ag)
          (by rw [ag c d x (by omega) m3 m4 hd]; exact u3))
  -- no negative six-chain
  have hN6 : ∀ a b c d x y : Fin 16, a < b → b < c → c < d → d < x → x < y →
      ¬ (f a b c = false ∧ f b c d = false ∧ f c d x = false ∧ f d x y = false) := by
    intro a b c d x y l1 l2 l3 l4 l5 ⟨u1, u2, u3, u4⟩
    have m1 := L l1; have m2 := L l2; have m3 := L l3; have m4 := L l4; have m5 := L l5
    have i2 : ∀ F' : Fin 16 → Fin 16 → Fin 16 → Bool, (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 →
        F' a b c = f a b c) → F' b c d = false ∧ F' c d x = false := fun F' ag => by
      rw [ag b c d (by omega) m2 m3 (by omega), ag c d x (by omega) m3 m4 (by omega)]; exact ⟨u2, u3⟩
    rcases Nat.eq_zero_or_pos a.val with ha | ha <;>
      rcases (show y.val = 15 ∨ y.val < 15 by omega) with hd | hd
    · obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : y = 15 := Fin.ext hd
      have := tXY b c d x (by omega) m2 (by omega) (by omega) m4 (by omega) {0, b, c, d, x, 15}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
        w6 (F := F') (e := e) g6 (he 0 (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he x (by simp)) (he 15 (by simp)) l1 l2 l3 l4 l5
          (by rw [k1]; exact u1) (i2 F' ag).1 (i2 F' ag).2 (by rw [k2]; exact u4))
      rw [u1, u4] at this; exact absurd this (by decide)
    · obtain rfl : a = 0 := Fin.ext ha
      exact tX1 b c (by omega) m2 (by omega) {0, b, c, d, x, y} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 =>
        w6 (F := F') (e := e) g6 (he 0 (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he x (by simp)) (he y (by simp)) l1 l2 l3 l4 l5
          (by rw [k1]; exact u1) (i2 F' ag).1 (i2 F' ag).2 (by rw [ag d x y (by omega) m4 m5 hd]; exact u4))
    · obtain rfl : y = 15 := Fin.ext hd
      exact tY1 d x (by omega) m4 (by omega) {a, b, c, d, x, 15} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k2 =>
        w6 (F := F') (e := e) g6 (he a (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he x (by simp)) (he 15 (by simp)) l1 l2 l3 l4 l5
          (by rw [ag a b c ha m1 m2 (by omega)]; exact u1) (i2 F' ag).1 (i2 F' ag).2 (by rw [k2]; exact u4))
    · exact t0 {a, b, c, d, x, y} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT =>
        w6 (F := F') (e := e) g6 (he a (by simp)) (he b (by simp)) (he c (by simp)) (he d (by simp)) (he x (by simp)) (he y (by simp)) l1 l2 l3 l4 l5
          (by rw [ag a b c ha m1 m2 (by omega)]; exact u1) (i2 F' ag).1 (i2 F' ag).2
          (by rw [ag d x y (by omega) m4 m5 hd]; exact u4))
  -- no joined pair of four-chains (mix)
  have hJ44 : ∀ a b c d x y : Fin 16, a < c → c < d → d < b → a < x → x < y → y < b →
      ¬ (f a c d = true ∧ f c d b = true ∧ f a x y = false ∧ f x y b = false) := by
    intro a b c d x y l1 l2 l3 l4 l5 l6 ⟨u1, u2, u3, u4⟩
    have m1 := L l1; have m2 := L l2; have m3 := L l3; have m4 := L l4; have m5 := L l5; have m6 := L l6
    rcases Nat.eq_zero_or_pos a.val with ha | ha <;>
      rcases (show b.val = 15 ∨ b.val < 15 by omega) with hd | hd
    · obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : b = 15 := Fin.ext hd
      cases s
      · have := hPk 0 c d 15 l1 l2 l3
        rw [fC c, fC d, u1, u2] at this
        simp at this
      · have := hPk 0 x y 15 l4 l5 l6
        rw [fC x, fC y, u3, u4] at this
        simp at this
    · obtain rfl : a = 0 := Fin.ext ha
      have := tXX c d x y (by omega) m2 (by omega) (by omega) m5 (by omega) {0, c, d, b, x, y}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
        wM (F := F') (e := e) gM (he 0 (by simp)) (he c (by simp)) (he d (by simp)) (he b (by simp)) (he x (by simp)) (he y (by simp)) l1 l2 l3 l4 l5 l6
          (by rw [k1]; exact u1) (by rw [ag c d b (by omega) m2 m3 hd]; exact u2)
          (by rw [k2]; exact u3) (by rw [ag x y b (by omega) m5 m6 hd]; exact u4))
      rw [u1, u3] at this; exact absurd this (by decide)
    · obtain rfl : b = 15 := Fin.ext hd
      have := tYY c d x y (by omega) m2 (by omega) (by omega) m5 (by omega) {a, c, d, 15, x, y}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
        wM (F := F') (e := e) gM (he a (by simp)) (he c (by simp)) (he d (by simp)) (he 15 (by simp)) (he x (by simp)) (he y (by simp)) l1 l2 l3 l4 l5 l6
          (by rw [ag a c d ha m1 m2 (by omega)]; exact u1) (by rw [k1]; exact u2)
          (by rw [ag a x y ha m4 m5 (by omega)]; exact u3) (by rw [k2]; exact u4))
      rw [u2, u4] at this; exact absurd this (by decide)
    · exact t0 {a, c, d, b, x, y} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT =>
        wM (F := F') (e := e) gM (he a (by simp)) (he c (by simp)) (he d (by simp)) (he b (by simp)) (he x (by simp)) (he y (by simp)) l1 l2 l3 l4 l5 l6
          (by rw [ag a c d ha m1 m2 (by omega)]; exact u1) (by rw [ag c d b (by omega) m2 m3 hd]; exact u2)
          (by rw [ag a x y ha m4 m5 (by omega)]; exact u3) (by rw [ag x y b (by omega) m5 m6 hd]; exact u4))
  -- no joined three/five pair (tip)
  have hJ53 : ∀ a b x d u v : Fin 16, a < x → x < b → a < d → d < u → u < v → v < b →
      ¬ (f a x b = true ∧ f a d u = false ∧ f d u v = false ∧ f u v b = false) := by
    intro a b x d u v l1 l2 l3 l4 l5 l6 ⟨u1, u2, u3, u4⟩
    have m1 := L l1; have m2 := L l2; have m3 := L l3; have m4 := L l4; have m5 := L l5; have m6 := L l6
    have i3 : ∀ F' : Fin 16 → Fin 16 → Fin 16 → Bool, (∀ a b c : Fin 16, 0 < a.val → a.val < b.val → b.val < c.val → c.val < 15 →
        F' a b c = f a b c) → F' d u v = false := fun F' ag => by
      rw [ag d u v (by omega) m4 m5 (by omega)]; exact u3
    rcases Nat.eq_zero_or_pos a.val with ha | ha <;>
      rcases (show b.val = 15 ∨ b.val < 15 by omega) with hd | hd
    · obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : b = 15 := Fin.ext hd
      rw [fC x] at u1
      have := tXY d u u v (by omega) m4 (by omega) (by omega) m5 (by omega) {0, x, 15, d, u, v}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
        wT (F := F') (e := e) gT (he 0 (by simp)) (he x (by simp)) (he 15 (by simp)) (he d (by simp)) (he u (by simp)) (he v (by simp)) l1 l2 l3 l4 l5 l6
          (by rw [ch x (by omega) (by omega)]; exact u1) (by rw [k1]; exact u2) (i3 F' ag)
          (by rw [k2]; exact u4))
      rw [u2, u4] at this; exact absurd this (by decide)
    · obtain rfl : a = 0 := Fin.ext ha
      have := tXX x b d u (by omega) m2 hd (by omega) m4 (by omega) {0, x, b, d, u, v}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
        wT (F := F') (e := e) gT (he 0 (by simp)) (he x (by simp)) (he b (by simp)) (he d (by simp)) (he u (by simp)) (he v (by simp)) l1 l2 l3 l4 l5 l6
          (by rw [k1]; exact u1) (by rw [k2]; exact u2) (i3 F' ag)
          (by rw [ag u v b (by omega) m5 m6 hd]; exact u4))
      rw [u1, u2] at this; exact absurd this (by decide)
    · obtain rfl : b = 15 := Fin.ext hd
      have := tYY a x u v ha m1 (by omega) (by omega) m5 (by omega) {a, x, 15, d, u, v}
        Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT k1 k2 =>
        wT (F := F') (e := e) gT (he a (by simp)) (he x (by simp)) (he 15 (by simp)) (he d (by simp)) (he u (by simp)) (he v (by simp)) l1 l2 l3 l4 l5 l6
          (by rw [k1]; exact u1) (by rw [ag a d u ha m3 m4 (by omega)]; exact u2) (i3 F' ag)
          (by rw [k2]; exact u4))
      rw [u1, u4] at this; exact absurd this (by decide)
    · exact t0 {a, x, b, d, u, v} Finset.card_le_six (fun F' e ag ch he gP g5 g6 gM gT =>
        wT (F := F') (e := e) gT (he a (by simp)) (he x (by simp)) (he b (by simp)) (he d (by simp)) (he u (by simp)) (he v (by simp)) l1 l2 l3 l4 l5 l6
          (by rw [ag a x b ha m1 m2 hd]; exact u1) (by rw [ag a d u ha m3 m4 (by omega)]; exact u2)
          (i3 F' ag) (by rw [ag u v b (by omega) m5 m6 hd]; exact u4))

  exact Q f hPk hN5 hN6 hJ44 hJ53 (fun i _ _ => fC i)
    (by rw [fM 5 6 7 (by decide) (by decide)]; exact c1)
    (by rw [fM 6 7 8 (by decide) (by decide)]; exact c2)
    (by rw [fM 7 8 9 (by decide) (by decide)]; exact c3)
    (by rw [fM 8 9 10 (by decide) (by decide)]; exact c4)

/-- No sixteen-label table with the given turn on the long chord, the central quartet and one more
turn up. -/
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
  (∀ i : Fin 16, 0 < i → i < 15 → g 0 i 15 = false) →
  g 5 6 7 = true → g 6 7 8 = false → g 7 8 9 = false → g 8 9 10 = true → g 5 6 9 = true → False

/-- No sixteen-label table with the given turn on the long chord, the central quartet and one more
turn down. -/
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
  (∀ i : Fin 16, 0 < i → i < 15 → g 0 i 15 = false) →
  g 5 6 7 = true → g 6 7 8 = false → g 7 8 9 = false → g 8 9 10 = true → g 5 6 9 = false → False

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2.H3 := by
  intro q1 q2 g sig E
  obtain ⟨c1, c2, c3, c4⟩ := bits sig
  exact core false g c1 c2 c3 c4 (fun f => Sum.elim id fun x => match x with | (t, i, j) => if t = true then f 0 i.succ.castSucc j.succ.castSucc else !f i.succ.castSucc j.succ.castSucc 15) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun h => (∀ a b c d, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) ∧
      ¬ (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = true ∧ h b c d = true ∧ h c d e = true) ∧
      ¬ (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∧
      ¬ (∃ a x y b u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧ h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∧
      ¬ (∃ a x b u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧ h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false))
    (fun _ h => h) E (fun _ _ h => h) (fun t p n5 n6 j4 j5 hc k1 k2 k3 k4 => by
      cases h : t 5 6 9
      · exact q2 t p n5 n6 j4 j5 hc k1 k2 k3 k4 h
      · exact q1 t p n5 n6 j4 j5 hc k1 k2 k3 k4 h)

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1
