import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (4478 original clauses, 831
learned clauses, 27750 unit-propagation hints, max 89 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `joined 4 4 ∨ joined 5 3`.
Uses pure zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`,
zero `sorry`, standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H4

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def MonoSet (fn : C) (t : Bool) (n : Nat) : Prop :=
  ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → fn a b c = t

private def ChainSet (fn : C) (S : Finset (Fin 16)) (t : Bool) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
    (∀ x ∈ S, a < x → x < c → x = b) → fn a b c = t

private def JoinedSet (fn : C) (n m : Nat) : Prop :=
  ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    ChainSet fn A false ∧ ChainSet fn B true ∧ A.card = n ∧ B.card = m

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private lemma mono5_of_chain {fn : C} (hm : Mono fn) {t : Bool} {a b c d e : Fin 16}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : fn a b c = t) (h2 : fn b c d = t) (h3 : fn c d e = t) : MonoSet fn t 5 := by
  have h_abd : fn a b d = t := by have := (hm a b c d hab hbc hcd).2.2 (h1.trans h2.symm); rw [h1] at this; exact this
  have h_acd : fn a c d = t := by have := (hm a b c d hab hbc hcd).2.1 (h_abd.trans h2.symm); rw [h_abd] at this; exact this
  have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
  have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
  have h_abe : fn a b e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.2 (h_abd.trans h_bde.symm); rw [h_abd] at this; exact this
  have h_ade : fn a d e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.1 (h_abe.trans h_bde.symm); rw [h_abe] at this; exact this
  have h_ace : fn a c e = t := by have := (hm a c d e (lt_trans hab hbc) hcd hde).2.2 (h_acd.trans h3.symm); rw [h_acd] at this; exact this
  refine ⟨{a, b, c, d, e}, ?_, ?_⟩
  · have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e :=
      ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans (lt_trans hab hbc) hcd),
       ne_of_lt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde),
       ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd), ne_of_lt (lt_trans (lt_trans hbc hcd) hde),
       ne_of_lt hcd, ne_of_lt (lt_trans hcd hde), ne_of_lt hde⟩
    simp [Finset.card_insert_of_notMem, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2]
  · intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h_abd | exact h_acd | exact h_bce | exact h_bde | exact h_abe | exact h_ade | exact h_ace | omega

private lemma mono6_of_chain {fn : C} (hm : Mono fn) {t : Bool} {a b c d e f : Fin 16}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : fn a b c = t) (h2 : fn b c d = t) (h3 : fn c d e = t) (h4 : fn d e f = t) : MonoSet fn t 6 := by
  have h5a := mono5_of_chain hm hab hbc hcd hde h1 h2 h3
  have h5b := mono5_of_chain hm hbc hcd hde hef h2 h3 h4
  have get5a : ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 16)), ∀ y ∈ ({a, b, c, d, e} : Finset (Fin 16)), ∀ z ∈ ({a, b, c, d, e} : Finset (Fin 16)), x < y → y < z → fn x y z = t := by
    have h_abd : fn a b d = t := by have := (hm a b c d hab hbc hcd).2.2 (h1.trans h2.symm); rw [h1] at this; exact this
    have h_acd : fn a c d = t := by have := (hm a b c d hab hbc hcd).2.1 (h_abd.trans h2.symm); rw [h_abd] at this; exact this
    have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
    have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
    have h_abe : fn a b e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.2 (h_abd.trans h_bde.symm); rw [h_abd] at this; exact this
    have h_ade : fn a d e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.1 (h_abe.trans h_bde.symm); rw [h_abe] at this; exact this
    have h_ace : fn a c e = t := by have := (hm a c d e (lt_trans hab hbc) hcd hde).2.2 (h_acd.trans h3.symm); rw [h_acd] at this; exact this
    intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h_abd | exact h_acd | exact h_bce | exact h_bde | exact h_abe | exact h_ade | exact h_ace | omega
  have get5b : ∀ x ∈ ({b, c, d, e, f} : Finset (Fin 16)), ∀ y ∈ ({b, c, d, e, f} : Finset (Fin 16)), ∀ z ∈ ({b, c, d, e, f} : Finset (Fin 16)), x < y → y < z → fn x y z = t := by
    have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
    have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
    have h_cdf : fn c d f = t := by have := (hm c d e f hcd hde hef).2.2 (h3.trans h4.symm); rw [h3] at this; exact this
    have h_cef : fn c e f = t := by have := (hm c d e f hcd hde hef).2.1 (h_cdf.trans h4.symm); rw [h_cdf] at this; exact this
    have h_bcf : fn b c f = t := by have := (hm b c e f hbc (lt_trans hcd hde) hef).2.2 (h_bce.trans h_cef.symm); rw [h_bce] at this; exact this
    have h_bef : fn b e f = t := by have := (hm b c e f hbc (lt_trans hcd hde) hef).2.1 (h_bcf.trans h_cef.symm); rw [h_bcf] at this; exact this
    have h_bdf : fn b d f = t := by have := (hm b d e f (lt_trans hbc hcd) hde hef).2.2 (h_bde.trans h4.symm); rw [h_bde] at this; exact this
    intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h2 | exact h3 | exact h4 | exact h_bce | exact h_bde | exact h_cdf | exact h_cef | exact h_bcf | exact h_bef | exact h_bdf | omega
  have h_bcf : fn b c f = t := get5b b (by simp) c (by simp) f (by simp) hbc (lt_trans (lt_trans hcd hde) hef)
  have h_abf : fn a b f = t := by have := (hm a b c f hab hbc (lt_trans (lt_trans hcd hde) hef)).2.2 (h1.trans h_bcf.symm); rw [h1] at this; exact this
  have h_acf : fn a c f = t := by have := (hm a b c f hab hbc (lt_trans (lt_trans hcd hde) hef)).2.1 (h_abf.trans h_bcf.symm); rw [h_abf] at this; exact this
  have h_cdf : fn c d f = t := get5b c (by simp) d (by simp) f (by simp) hcd (lt_trans hde hef)
  have h_adf : fn a d f = t := by have := (hm a c d f (lt_trans hab hbc) hcd (lt_trans hde hef)).2.1 (h_acf.trans h_cdf.symm); rw [h_acf] at this; exact this
  have h_aef : fn a e f = t := by have := (hm a d e f (lt_trans (lt_trans hab hbc) hcd) hde hef).2.1 (h_adf.trans h4.symm); rw [h_adf] at this; exact this
  refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
  · have hca : a ∉ ({b, c, d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcb : b ∉ ({c, d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcc : c ∉ ({d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcd' : d ∉ ({e, f} : Finset (Fin 16)) := by simp; omega
    have hce : e ≠ f := ne_of_lt hef
    simp [Finset.card_insert_of_notMem, hca, hcb, hcc, hcd', hce]
  · intro x hx y hy z hz hxy hyz
    have hle_f : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≤ f := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hge_a : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), a ≤ u := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hmem5a : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≠ f → u ∈ ({a, b, c, d, e} : Finset (Fin 16)) := by
      intro u hu huf; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd rfl huf
    have hmem5b : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≠ a → u ∈ ({b, c, d, e, f} : Finset (Fin 16)) := by
      intro u hu hua; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | h
      · exact absurd rfl hua
      · exact h
    by_cases hzf : z = f
    · by_cases hxa : x = a
      · rw [hxa, hzf]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · exact h_abf
        · exact h_acf
        · exact h_adf
        · exact h_aef
        · omega
      · have hya : y ≠ a := by have := hge_a x hx; omega
        have hza : z ≠ a := by have := hge_a x hx; omega
        exact get5b x (hmem5b x hx hxa) y (hmem5b y hy hya) z (hmem5b z hz hza) hxy hyz
    · have hxf : x ≠ f := by have := hle_f z hz; omega
      have hyf : y ≠ f := by have := hle_f z hz; omega
      exact get5a x (hmem5a x hx hxf) y (hmem5a y hy hyf) z (hmem5a z hz hzf) hxy hyz

private lemma chain4_of_triples {fn : C} {t : Bool} {a u v b : Fin 16}
    (hau : a < u) (huv : u < v) (hvb : v < b)
    (h1 : fn a u v = t) (h2 : fn u v b = t) : ChainSet fn {a, u, v, b} t := by
  intro x hx y hy z hz hxy hyz hcon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | omega
    | (have := hcon u (by simp) hau (lt_trans huv hvb); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) hvb; omega)

private lemma chain5_of_triples {fn : C} {t : Bool} {a u v w b : Fin 16}
    (hau : a < u) (huv : u < v) (hvw : v < w) (hwb : w < b)
    (h1 : fn a u v = t) (h2 : fn u v w = t) (h3 : fn v w b = t) : ChainSet fn {a, u, v, w, b} t := by
  intro x hx y hy z hz hxy hyz hcon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | exact h3
    | omega
    | (have := hcon u (by simp) hau (lt_trans huv (lt_trans hvw hwb)); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) (lt_trans hvw hwb); omega)
    | (have := hcon u (by simp) hau (lt_trans huv hvw); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) hvw; omega)
    | (have := hcon v (by simp) huv (lt_trans hvw hwb); omega)
    | (have := hcon w (by simp) (lt_trans huv hvw) hwb; omega)

private lemma chain3_of_triple {fn : C} {t : Bool} {a x b : Fin 16}
    (hax : a < x) (hxb : x < b) (h1 : fn a x b = t) : ChainSet fn {a, x, b} t := by
  intro p hp q hq r hr hpq hqr _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
  first | exact h1 | omega

private lemma not_cupCap6_of_hyps {fn : C} (hm : Mono fn)
    (hm5 : ¬ MonoSet fn true 5) (hm6 : ¬ MonoSet fn false 6)
    (hj : ¬ (JoinedSet fn 4 4 ∨ JoinedSet fn 5 3)) : ¬ CupCap6 fn := by
  intro hc
  rcases hc with ⟨a, b, c, d, e, hab, hbc, hcd, hde, h1, h2, h3⟩
    | ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, h1, h2, h3, h4⟩
    | ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, h1, h2, h3, h4⟩
    | ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, h1, h2, h3, h4⟩
  · exact hm5 (mono5_of_chain hm hab hbc hcd hde h1 h2 h3)
  · exact hm6 (mono6_of_chain hm hab hbc hcd hde hef h1 h2 h3 h4)
  · apply hj; left
    refine ⟨a, b, {a, u, v, b}, {a, x, y, b}, lt_trans hax (lt_trans hxy hyb), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
    · exact chain4_of_triples hau huv hvb h3 h4
    · exact chain4_of_triples hax hxy hyb h1 h2
    · have h1' : a ∉ ({u, v, b} : Finset (Fin 16)) := by simp; omega
      have h2' : u ∉ ({v, b} : Finset (Fin 16)) := by simp; omega
      have h3' : v ≠ b := ne_of_lt hvb
      simp [Finset.card_insert_of_notMem, h1', h2', h3']
    · have h1' : a ∉ ({x, y, b} : Finset (Fin 16)) := by simp; omega
      have h2' : x ∉ ({y, b} : Finset (Fin 16)) := by simp; omega
      have h3' : y ≠ b := ne_of_lt hyb
      simp [Finset.card_insert_of_notMem, h1', h2', h3']
  · apply hj; right
    refine ⟨a, b, {a, u, v, w, b}, {a, x, b}, lt_trans hax hxb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
    · exact chain5_of_triples hau huv hvw hwb h2 h3 h4
    · exact chain3_of_triple hax hxb h1
    · have h1' : a ∉ ({u, v, w, b} : Finset (Fin 16)) := by simp; omega
      have h2' : u ∉ ({v, w, b} : Finset (Fin 16)) := by simp; omega
      have h3' : v ∉ ({w, b} : Finset (Fin 16)) := by simp; omega
      have h4' : w ≠ b := ne_of_lt hwb
      simp [Finset.card_insert_of_notMem, h1', h2', h3', h4']
    · have h1' : a ∉ ({x, b} : Finset (Fin 16)) := by simp; omega
      have h2' : x ≠ b := ne_of_lt hxb
      simp [Finset.card_insert_of_notMem, h1', h2']

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private abbrev a (y z : H) : Cid := .k .A y z
private abbrev b (y z : H) : Cid := .k .B y z
private abbrev c (y z : H) : Cid := .k .D y z
private abbrev d (y z : H) : Cid := .k .E y z
private abbrev e (y z : H) : Cid := .k .F y z
private abbrev f (y z : H) : Cid := .k .G y z
private abbrev g (y z : H) : Cid := .k .I y z
private abbrev h (y z : H) : Cid := .k .J y z
private abbrev i (y z : H) : Cid := .k .K y z
private abbrev j (y z : H) : Cid := .k .L y z
private abbrev l (y z : H) : Cid := .k .M y z
private abbrev m (y z : H) : Cid := .k .O y z
private abbrev n (y z : H) : Cid := .k .Q y z
private abbrev o (y z : H) : Cid := .k .R y z
private abbrev q (y z : H) : Cid := .k .S y z
private abbrev w (y z : H) : Cid := .k .T y z
private abbrev a0 : Cid := a A K
private abbrev a1 : Cid := a A L
private abbrev a2 : Cid := a A G
private abbrev a3 : Cid := a A I
private abbrev a4 : Cid := a A F
private abbrev a5 : Cid := a A J
private abbrev a6 : Cid := a A B
private abbrev a7 : Cid := a A M
private abbrev a8 : Cid := a A A
private abbrev a9 : Cid := d Q B
private abbrev b0 : Cid := c G J
private abbrev b1 : Cid := c M F
private abbrev b2 : Cid := d G J
private abbrev b3 : Cid := j S T
private abbrev b4 : Cid := j I M
private abbrev b5 : Cid := b M L
private abbrev b6 : Cid := b F I
private abbrev b7 : Cid := a A E
private abbrev b8 : Cid := c Q T
private abbrev b9 : Cid := d E S
private abbrev c0 : Cid := d I A
private abbrev c1 : Cid := d E A
private abbrev c2 : Cid := d E I
private abbrev c3 : Cid := b L D
private abbrev c4 : Cid := b L B
private abbrev c5 : Cid := c R A
private abbrev c6 : Cid := i D J
private abbrev c7 : Cid := i J T
private abbrev c8 : Cid := c B R
private abbrev c9 : Cid := h Q D
private abbrev d0 : Cid := b S E
private abbrev d1 : Cid := c O E
private abbrev d2 : Cid := d G B
private abbrev d3 : Cid := d Q T
private abbrev d4 : Cid := c J G
private abbrev d5 : Cid := j Q M
private abbrev d6 : Cid := c Q J
private abbrev d7 : Cid := d F E
private abbrev d8 : Cid := b Q A
private abbrev d9 : Cid := c S F
private abbrev e0 : Cid := c R K
private abbrev e1 : Cid := f D L
private abbrev e2 : Cid := b K M
private abbrev e3 : Cid := b S I
private abbrev e4 : Cid := a R D
private abbrev e5 : Cid := g R G
private abbrev e6 : Cid := b B G
private abbrev e7 : Cid := f G T
private abbrev e8 : Cid := c I T
private abbrev e9 : Cid := d E R
private abbrev f0 : Cid := c I B
private abbrev f1 : Cid := c D D
private abbrev f2 : Cid := c B O
private abbrev f3 : Cid := d G A
private abbrev f4 : Cid := c L D
private abbrev f5 : Cid := j B I
private abbrev f6 : Cid := c G D
private abbrev f7 : Cid := l B F
private abbrev f8 : Cid := d G D
private abbrev f9 : Cid := d E O
private abbrev g0 : Cid := d D M
private abbrev g1 : Cid := c J T
private abbrev g2 : Cid := a Q F
private abbrev g3 : Cid := h F S
private abbrev g4 : Cid := d Q Q
private abbrev g5 : Cid := d F I
private abbrev g6 : Cid := b B I
private abbrev g7 : Cid := h Q I
private abbrev g8 : Cid := e R D
private abbrev g9 : Cid := b G E
private abbrev h0 : Cid := d J I
private abbrev h1 : Cid := b Q L
private abbrev h2 : Cid := d F A
private abbrev h3 : Cid := b Q F
private abbrev h4 : Cid := a L Q
private abbrev h5 : Cid := d M B
private abbrev h6 : Cid := a Q G
private abbrev h7 : Cid := c L Q
private abbrev h8 : Cid := d B A
private abbrev h9 : Cid := a M E
private abbrev i0 : Cid := l K I
private abbrev i1 : Cid := d R A
private abbrev i2 : Cid := d Q F
private abbrev i3 : Cid := i Q J
private abbrev i4 : Cid := i E K
private abbrev i5 : Cid := g S F
private abbrev i6 : Cid := g B S
private abbrev i7 : Cid := d D R
private abbrev i8 : Cid := c B A
private abbrev i9 : Cid := b R J
private abbrev j0 : Cid := c I E
private abbrev j1 : Cid := b Q D
private abbrev j2 : Cid := c M J
private abbrev j3 : Cid := j S E
private abbrev j4 : Cid := e M A
private abbrev j5 : Cid := b S D
private abbrev j6 : Cid := a T Q
private abbrev j7 : Cid := c B F
private abbrev j8 : Cid := b D A
private abbrev j9 : Cid := d F F
private abbrev l0 : Cid := b B T
private abbrev l1 : Cid := d Q E
private abbrev l2 : Cid := a R E
private abbrev l3 : Cid := f K S
private abbrev l4 : Cid := e I F
private abbrev l5 : Cid := a A D
private abbrev l6 : Cid := g R F
private abbrev l7 : Cid := c J R
private abbrev l8 : Cid := b K Q
private abbrev l9 : Cid := i Q R
private abbrev m0 : Cid := c A J
private abbrev m1 : Cid := c A D
private abbrev m2 : Cid := d S J
private abbrev m3 : Cid := c I K
private abbrev m4 : Cid := i M I
private abbrev m5 : Cid := d Q K
private abbrev m6 : Cid := c E R
private abbrev m7 : Cid := h F T
private abbrev m8 : Cid := b Q Q
private abbrev m9 : Cid := g A J
private abbrev n0 : Cid := a M F
private abbrev n1 : Cid := f L K
private abbrev n2 : Cid := d J B
private abbrev n3 : Cid := i K A
private abbrev n4 : Cid := b F E
private abbrev n5 : Cid := b O Q
private abbrev n6 : Cid := g A O
private abbrev n7 : Cid := d I D
private abbrev n8 : Cid := a B Q
private abbrev n9 : Cid := c F T
private abbrev o0 : Cid := a M A
private abbrev o1 : Cid := b T L
private abbrev o2 : Cid := b A E
private abbrev o3 : Cid := c T G
private abbrev o4 : Cid := c I S
private abbrev o5 : Cid := d J L
private abbrev o6 : Cid := e R B
private abbrev o7 : Cid := d I E
private abbrev o8 : Cid := a E D
private abbrev o9 : Cid := b I D
private abbrev q0 : Cid := e M B
private abbrev q1 : Cid := i K K
private abbrev q2 : Cid := c E E
private abbrev q3 : Cid := j D G
private abbrev q4 : Cid := b M R
private abbrev q5 : Cid := d G T
private abbrev q6 : Cid := i J Q
private abbrev q7 : Cid := i J R
private abbrev q8 : Cid := c G T
private abbrev q9 : Cid := c K G
private abbrev t0 : Cid := a L T
private abbrev t1 : Cid := e J T
private abbrev t2 : Cid := i E I
private abbrev t3 : Cid := h Q Q
private abbrev t4 : Cid := b R K
private abbrev t5 : Cid := c A B
private abbrev t6 : Cid := d Q D
private abbrev t7 : Cid := f B O
private abbrev t8 : Cid := d Q L
private abbrev t9 : Cid := b R B
private abbrev u0 : Cid := i L D
private abbrev u1 : Cid := d J E
private abbrev u2 : Cid := f K Q
private abbrev u3 : Cid := g D I
private abbrev u4 : Cid := d F O
private abbrev u5 : Cid := g M O
private abbrev u6 : Cid := i G E
private abbrev u7 : Cid := d D E
private abbrev u8 : Cid := c E J
private abbrev u9 : Cid := b R R
private abbrev v0 : Cid := d E Q
private abbrev v1 : Cid := c O K
private abbrev v2 : Cid := a T D
private abbrev v3 : Cid := b B A
private abbrev v4 : Cid := h F E
private abbrev v5 : Cid := c G R
private abbrev v6 : Cid := h F A
private abbrev v7 : Cid := d G G
private abbrev v8 : Cid := d A E
private abbrev v9 : Cid := a J O
private abbrev w0 : Cid := i J D
private abbrev w1 : Cid := e M E
private abbrev w2 : Cid := g D M
private abbrev w3 : Cid := f L F
private abbrev w4 : Cid := g D E
private abbrev w5 : Cid := d J J
private abbrev w6 : Cid := i F I
private abbrev w7 : Cid := h K I
private abbrev w8 : Cid := i R O
private abbrev w9 : Cid := c M T
private abbrev x0 : Cid := d M I
private abbrev x1 : Cid := c D K
private abbrev x2 : Cid := f K T
private abbrev x3 : Cid := d J A
private abbrev x4 : Cid := d F D
private abbrev x5 : Cid := b L F
private abbrev x6 : Cid := c E M
private abbrev x7 : Cid := l A L
private abbrev x8 : Cid := g S G
private abbrev x9 : Cid := c L B
private abbrev y0 : Cid := a E R
private abbrev y1 : Cid := a L O
private abbrev y2 : Cid := c D Q
private abbrev y3 : Cid := i E J
private abbrev y4 : Cid := g B Q
private abbrev y5 : Cid := f B S
private abbrev y6 : Cid := a T R
private abbrev y7 : Cid := d R G
private abbrev y8 : Cid := i E D
private abbrev y9 : Cid := c K M
private abbrev z0 : Cid := c B M
private abbrev z1 : Cid := h F R
private abbrev z2 : Cid := j G B
private abbrev z3 : Cid := i K G
private abbrev z4 : Cid := c I R
private abbrev z5 : Cid := f L R
private abbrev z6 : Cid := e G S
private abbrev z7 : Cid := i F O
private abbrev z8 : Cid := d O B
private abbrev z9 : Cid := e R G

private def initClausesT : List (List Lit) := [[P I J K], [P J K L], [N G I J], [N K L M], [P D E F], [P O Q R], [N F G J], [N K M O], [P F G I], [P L M O], [P I L O]]
private def initClausesF : List (List Lit) := [[P I J K], [P J K L], [N G I J], [N K L M], [P D E F], [P O Q R], [N F G J], [N K M O], [P F G I], [P L M O], [N I L O]]

private def spT0 : List (OrigSpec) := [
  .m1F A B D E, .m2F A B D E, .m3F A B D E, .m1F A B D F, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1T A B E F,
  .m3T A B E F, .m1F A B E J, .m3F A B E J, .m1F A B E K, .m3F A B E K, .m1F A B F J, .m3F A B F J, .m3F A B J K,
  .m2T A D E F, .m3T A D E F, .m1T A D E J, .m2F A D E J, .m3F A D E J, .m3F A D E K, .m1T A D F I, .m3T A D F I,
  .m1T A D F L, .m3T A D G I, .m1F A D G J, .m2T A E F I, .m3T A E F I, .m2T A E F L, .m1F A E G J, .m3F A E G J
]
private def spT1 : List (OrigSpec) := [
  .m1F A E I J, .m2F A E J K, .m3F A E J K, .m3T A E J L, .m3F A E J M, .m3F A E J Q, .m1T A F G I, .m3T A F G I,
  .m1F A F G J, .m3F A F G J, .m1T A F G L, .m3T A F G L, .m3F A J K Q, .m3F A J L M, .m3F A K L M, .m1F B D E F,
  .m1T B D E F, .m2T B D E F, .m3T B D E F, .m3F B D E I, .m1T B D E J, .m2F B D E J, .m3F B D E J, .m1F B D E K,
  .m3F B D E K, .m2F B D F G, .m2T B D F G, .m3F B D F G, .m3T B D F G, .m1T B D F I, .m2F B D F I, .m2T B D F I
]
private def spT2 : List (OrigSpec) := [
  .m3F B D F I, .m1T B D G I, .m3T B D G I, .m1F B D G J, .m1T B D G L, .m1F B D I L, .m3T B D J L, .m1F B E F G,
  .m2T B E F I, .m2T B E F J, .m1F B E G J, .m3F B E G J, .m2F B E G K, .m1F B E I J, .m2F B E J K, .m3F B E J K,
  .m3T B E J L, .m1F B E J Q, .m2T B F G I, .m3T B F G I, .m1F B F G J, .m2F B F G J, .m3F B F G J, .m1F B F G L,
  .m3T B F G L, .m1F B F I J, .m3F B F I L, .m3T B F I O, .m2F B G J K, .m2T B G J K, .m3T B G J K, .m1T B G K L
]
private def spT3 : List (OrigSpec) := [
  .m2T B J K L, .m3T B J K L, .m1T B J K M, .m3F B J K Q, .m3F B K L M, .m3F B K L Q, .m3F B K Q R, .m1T D E F G,
  .m3T D E F G, .m1T D E F I, .m2T D E F I, .m3T D E F I, .m1T D E F J, .m3T D E F J, .m2T D E F O, .m1F D E G I,
  .m1T D E G I, .m2T D E G I, .m1F D E G J, .m2T D E G J, .m3F D E G J, .m2F D E G K, .m3F D E G K, .m1T D E G L,
  .m3F D E G L, .m2F D E G M, .m3F D E G M, .m1F D E I J, .m1F D E I L, .m1F D E J K, .m2F D E J K, .m3F D E J K
]
private def spT4 : List (OrigSpec) := [
  .m3T D E J K, .m1T D E J L, .m3T D E J L, .m2F D E J M, .m3F D E J M, .m3T D E J M, .m3F D E J Q, .m3T D E J Q,
  .m3F D E J R, .m1T D E K L, .m3T D E K L, .m2F D E K Q, .m3F D E K Q, .m3F D E L M, .m3F D E Q R, .m1F D F G I,
  .m2T D F G I, .m3T D F G I, .m1F D F G J, .m1T D F G J, .m2F D F G J, .m3F D F G J, .m1F D F G K, .m3T D F G K,
  .m1T D F G L, .m3F D F G L, .m3T D F G L, .m1T D F G M, .m2T D F G O, .m3T D F G O, .m1F D F I J, .m1T D F J L
]
private def spT5 : List (OrigSpec) := [
  .m3T D F J L, .m3T D F L O, .m1F D G I L, .m3F D G I L, .m2F D G J K, .m1F D G J L, .m1T D G J L, .m3F D G J L,
  .m1T D G K L, .m2T D G L O, .m3F D G L O, .m2T D I L O, .m3T D I L O, .m3F D J K Q, .m2F D J L M, .m3F D J L M,
  .m3F D K L M, .m3F D K M O, .m3F D K M Q, .m3F D K Q R, .m2F D K R S, .m3F D K R S, .m2T E F G I, .m3T E F G I,
  .m1F E F G J, .m2F E F G J, .m3F E F G J, .m3F E F G K, .m1F E F G L, .m2F E F G L, .m2T E F G L, .m3F E F G L
]
private def spT6 : List (OrigSpec) := [
  .m2F E F G M, .m1F E F I J, .m3F E F I L, .m3T E F I O, .m1F E F J K, .m2F E F J K, .m1F E F J Q, .m3F E F L Q,
  .m2T E G I O, .m3T E G I O, .m1F E G J K, .m2F E G J K, .m2T E G J K, .m2F E G K Q, .m2F E G K R, .m3F E G K R,
  .m2F E G K S, .m3F E G K S, .m2T E I L O, .m3T E I L O, .m1F E J K L, .m2T E J K L, .m3T E J K L, .m1T E J K Q,
  .m2F E J K Q, .m3F E J K Q, .m1T E J K R, .m2F E J K R, .m3F E J K R, .m2F E J K S, .m3F E J K S, .m1F E J L M
]
private def spT7 : List (OrigSpec) := [
  .m2F E J L M, .m3F E J L M, .m1T E J L Q, .m3F E J L Q, .m3F E J M Q, .m3F E J Q R, .m1F E K L M, .m3F E K L M,
  .m3F E K L R, .m3F E K M O, .m3F E K M Q, .m3F E K Q R, .m2F E K R S, .m3F E K R S, .m1F E L M Q, .m3F E M Q R,
  .m1T F G I L, .m2T F G I O, .m3T F G I O, .m1F F G J K, .m2F F G J K, .m3F F G J K, .m3F F G J M, .m3F F G J R,
  .m1T F G K L, .m2T F G K L, .m1T F G K M, .m2F F G K R, .m2T F G L O, .m3T F G L O, .m3T F G L R, .m2T F G M O
]
private def spT8 : List (OrigSpec) := [
  .m3T F G M O, .m2T F G O R, .m3T F I K L, .m1T F I L O, .m2T F I L O, .m3T F I L O, .m2T F I M O, .m3T F I O R,
  .m2T F J K L, .m2F F K M O, .m3T F K Q R, .m2T F L M O, .m3T F L M O, .m3T F O Q R, .m1T G I K L, .m2F G I K R,
  .m2F G I L M, .m1F G I L O, .m2T G I L O, .m3T G I L O, .m2T G J K L, .m3T G J K L, .m2T G J K M, .m3F G J K M,
  .m3T G J K M, .m1F G J K Q, .m3F G J K Q, .m3T G J K Q, .m3F G J K R, .m2F G J L M, .m2T G J L M, .m2T G J M O
]
private def spT9 : List (OrigSpec) := [
  .m3F G J M O, .m2T G J M Q, .m3T G J M Q, .m3F G J O Q, .m2T G J O R, .m3T G J O R, .m3F G K L M, .m2F G K M O,
  .m2T G K O R, .m2T G K Q R, .m2T G L M O, .m3T G L M O, .m2F G L M Q, .m3F G L M Q, .m2F G L M R, .m3F G L M R,
  .m2F G L O Q, .m2F G M O Q, .m3F G M O Q, .m2T G M O R, .m2T G M O S, .m2F G M Q R, .m2T G M Q R, .m3F G M Q R,
  .m2T G M Q S, .m3T G O Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K Q, .m3T I J K Q
]
private def spT10 : List (OrigSpec) := [
  .m1T I J K R, .m3T I J K R, .m1T I J L O, .m1T I J L Q, .m2F I K L O, .m3F I K M O, .m3F I K Q R, .m1F I L M O,
  .m2T I L M O, .m1T I L M Q, .m3T I L M Q, .m1T I L M R, .m2T I L M R, .m3T I L M R, .m2T I L O Q, .m1T I L O R,
  .m2T I L O R, .m3T I L O R, .m1T I L Q R, .m2F I M O Q, .m2T I M O Q, .m3F I M Q R, .m3T I M Q R, .m2T I M R S,
  .m3T I M R S, .m1T I O Q R, .m3T I O Q R, .m2T I Q R S, .m1T J K L Q, .m1T J K L R, .m2F J K M O, .m3F J K M O
]
private def spT11 : List (OrigSpec) := [
  .m3F J K M Q, .m1F J K Q R, .m2F J K Q R, .m2T J K Q R, .m3F J K Q R, .m2F J K Q S, .m3F J K Q S, .m2F J K R S,
  .m3F J K R S, .m1F J L M Q, .m3F J L M Q, .m1F J L M R, .m3F J L M R, .m1F J L Q R, .m1F J M O Q, .m3F J M O Q,
  .m3F J M O R, .m1F J M Q R, .m2T J M Q R, .m3F J M Q R, .m3T J M Q R, .m3F J M Q S, .m3T J M Q S, .m2F J M R S,
  .m2T J M R S, .m3F J Q R T, .m2F J Q S T, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m1F K M O Q, .m3F K M O Q
]
private def spT12 : List (OrigSpec) := [
  .m1F K M O R, .m3F K M O R, .m3F K M O S, .m3F K M O T, .m2F K M Q R, .m3F K M Q R, .m2F K M Q S, .m3F K M Q S,
  .m2F K M R S, .m2F K M R T, .m2F K M S T, .m1T K Q R S, .m2F K Q R S, .m2T K Q R S, .m3F K Q R S, .m3T K Q R S,
  .m2F K Q S T, .m2F K R S T, .m3F K R S T, .m1T L M O Q, .m3T L M O Q, .m2T L M O R, .m3T L M O R, .m2T L M O S,
  .m3T L M O S, .m1F L M Q R, .m1T L M Q R, .m2T L M Q R, .m3F L M Q R, .m3T L M Q R, .m1T L M Q S, .m2T L M Q S
]
private def spT13 : List (OrigSpec) := [
  .m3T L M Q S, .m2T L M R S, .m2T M O Q R, .m3T M O Q R, .m1T M O R S, .m2F M O R S, .m1F M Q R S, .m2F M Q R S,
  .m2T M Q R S, .m3F M Q R S, .m2T M Q R T, .m2T M Q S T, .m3T M Q S T, .m3F M R S T, .m2T O Q R S, .m3T O Q R S,
  .m3T O Q R T, .m2T O Q S T, .m3T O Q S T, .m2T O R S T, .m3T O R S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T,
  .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D F G, .k5 A B D F I, .k5 A B D F L
]
private def spT14 : List (OrigSpec) := [
  .k5 A B D F O, .k5 A B D G I, .k5 A B D I O, .k5 A B D J L, .k5 A B D K L, .k5 A B D L O, .k5 A B E F I, .k5 A B E F O,
  .k5 A B E G I, .k5 A B E G L, .k5 A B E I O, .k5 A B E J L, .k5 A B F G I, .k5 A B F I O, .k5 A B F K L, .k5 A B F L O,
  .k5 A B J K L, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E F L, .k5 A D E F O, .k5 A D E G I, .k5 A D E G O,
  .k5 A D E J L, .k5 A D E K L, .k5 A D E K M, .k5 A D F G I, .k5 A D F I O, .k5 A D F L O, .k5 A D G I O, .k5 A D G K L
]
private def spT15 : List (OrigSpec) := [
  .k5 A D G L O, .k5 A D I L O, .k5 A D I M O, .k5 A D J K L, .k5 A D J L O, .k5 A D L M O, .k5 A D L O R, .k5 A E F G I,
  .k5 A E F I O, .k5 A E F K L, .k5 A E F L O, .k5 A E G I O, .k5 A E G L O, .k5 A E G M O, .k5 A E I Q S, .k5 A E J K L,
  .k5 A E J K M, .k5 A E J K Q, .k5 A E J L O, .k5 A E J M Q, .k5 A E L M O, .k5 A E L O R, .k5 A F G I L, .k5 A F G I O,
  .k5 A F G K L, .k5 A F G L O, .k5 A F G M O, .k5 A F I L O, .k5 A F I M O, .k5 A F I O R, .k5 A F I O S, .k5 A F I R S
]
private def spT16 : List (OrigSpec) := [
  .k5 A F J K L, .k5 A F L M O, .k5 A G J K L, .k5 A I J K L, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K,
  .k5 B D E F L, .k5 B D E F O, .k5 B D E G I, .k5 B D E G O, .k5 B D E J L, .k5 B D E K L, .k5 B D E K M, .k5 B D E L O,
  .k5 B D F G I, .k5 B D F I O, .k5 B D F L O, .k5 B D F M O, .k5 B D G I O, .k5 B D G I R, .k5 B D G K L, .k5 B D G K M,
  .k5 B D G L O, .k5 B D G L R, .k5 B D G M O, .k5 B D G O R, .k5 B D I L O, .k5 B D I M O, .k5 B D I O S, .k5 B D J K L
]
private def spT17 : List (OrigSpec) := [
  .k5 B D J L O, .k5 B D L M O, .k5 B D L O R, .k5 B E F G I, .k5 B E F I O, .k5 B E F K O, .k5 B E F L O, .k5 B E G I O,
  .k5 B E G L M, .k5 B E G L O, .k5 B E G M O, .k5 B E I L O, .k5 B E J K L, .k5 B E J K S, .k5 B E J L O, .k5 B E J M O,
  .k5 B E L M O, .k5 B E L O R, .k5 B F G I O, .k5 B F G I R, .k5 B F G K L, .k5 B F G L O, .k5 B F G M O, .k5 B F I L M,
  .k5 B F I L O, .k5 B F I M O, .k5 B F I O R, .k5 B F I R S, .k5 B F J K L, .k5 B F J L O, .k5 B F L M O, .k5 B F L O R
]
private def spT18 : List (OrigSpec) := [
  .k5 B F O R S, .k5 B G I M O, .k5 B G J K L, .k5 B G J M O, .k5 B G L M O, .k5 B I J K R, .k5 B I L M O, .k5 B I L O R,
  .k5 B J K L Q, .k5 B J K Q R, .k5 B J L M O, .k5 B K M Q R, .k5 D E F G I, .k5 D E F G L, .k5 D E F G M, .k5 D E F G O,
  .k5 D E F I L, .k5 D E F I M, .k5 D E F I O, .k5 D E F J L, .k5 D E F K L, .k5 D E F L O, .k5 D E F M O, .k5 D E F O R,
  .k5 D E G I O, .k5 D E G I Q, .k5 D E G I R, .k5 D E G K L, .k5 D E G L M, .k5 D E G L O, .k5 D E G L R, .k5 D E G O R
]
private def spT19 : List (OrigSpec) := [
  .k5 D E G Q R, .k5 D E I L O, .k5 D E I M O, .k5 D E I O R, .k5 D E J K L, .k5 D E J K S, .k5 D E J L O, .k5 D E J L Q,
  .k5 D E J L R, .k5 D E J M O, .k5 D E J M Q, .k5 D E J M R, .k5 D E J Q R, .k5 D E K Q S, .k5 D E K R T, .k5 D E L M O,
  .k5 D E L O R, .k5 D E M Q R, .k5 D F G I L, .k5 D F G I M, .k5 D F G I O, .k5 D F G I R, .k5 D F G K L, .k5 D F G K M,
  .k5 D F G K O, .k5 D F G L M, .k5 D F G L O, .k5 D F G L Q, .k5 D F G L R, .k5 D F G M O, .k5 D F G M Q, .k5 D F G M R
]
private def spT20 : List (OrigSpec) := [
  .k5 D F G O R, .k5 D F G O S, .k5 D F G Q R, .k5 D F G Q S, .k5 D F G R S, .k5 D F I K L, .k5 D F I L O, .k5 D F I M O,
  .k5 D F I O Q, .k5 D F I O R, .k5 D F I O S, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K L, .k5 D F J L O, .k5 D F J M O,
  .k5 D F K R T, .k5 D F L M O, .k5 D F L O R, .k5 D F L Q R, .k5 D F M Q S, .k5 D F O Q R, .k5 D F Q R S, .k5 D G I L O,
  .k5 D G J K L, .k5 D G J K R, .k5 D G J L O, .k5 D G J M O, .k5 D G J M Q, .k5 D G J Q R, .k5 D G L M O, .k5 D G L Q R
]
private def spT21 : List (OrigSpec) := [
  .k5 D G M O T, .k5 D G M Q R, .k5 D G O Q R, .k5 D I J K L, .k5 D I L M O, .k5 D I L M Q, .k5 D I L O R, .k5 D I L O S,
  .k5 D I L O T, .k5 D I L Q S, .k5 D I M Q S, .k5 D I O R T, .k5 D I O S T, .k5 D J L M O, .k5 D J L O R, .k5 D L M Q R,
  .k5 D L M R S, .k5 E F J K M, .k5 E G I L O, .k5 E G I Q S, .k5 E G I R S, .k5 E G J K L, .k5 E G J K M, .k5 E G J Q R,
  .k5 E G L M O, .k5 E I J K L, .k5 E I L M O, .k5 E I L M Q, .k5 E I L O S, .k5 E J K L O, .k5 E J L M O, .k5 E J M R S
]
private def spT22 : List (OrigSpec) := [
  .k5 E J Q R S, .k5 E K R S T, .k5 E O Q R T, .k5 F G I L M, .k5 F G I L O, .k5 F G I M O, .k5 F G I O R, .k5 F G I O S,
  .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G K M R, .k5 F G K Q R, .k5 F G L M O, .k5 F G L M Q, .k5 F G L M R,
  .k5 F G L O R, .k5 F G L Q R, .k5 F G L R S, .k5 F G M Q R, .k5 F G M Q S, .k5 F G O Q R, .k5 F G O R S, .k5 F G O S T,
  .k5 F I J K L, .k5 F I L M O, .k5 F I L M Q, .k5 F I L M R, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R
]
private def spT23 : List (OrigSpec) := [
  .k5 F I L Q S, .k5 F I L R S, .k5 F I M Q R, .k5 F I M Q S, .k5 F I M S T, .k5 F I O Q R, .k5 F I O R S, .k5 F I O R T,
  .k5 F I O S T, .k5 F I Q R S, .k5 F I R S T, .k5 F J K M R, .k5 F J L O R, .k5 F J L Q S, .k5 F K R S T, .k5 F L M O R,
  .k5 F L M Q R, .k5 F L M Q S, .k5 F L M R S, .k5 F L O Q R, .k5 F L O S T, .k5 F M O S T, .k5 F M Q R S, .k5 F O Q R S,
  .k5 F O Q R T, .k5 F O R S T, .k5 G J K L O, .k5 G J K L Q, .k5 G J K L R, .k5 G J K M Q, .k5 G J K M R, .k5 G J K M S
]
private def spT24 : List (OrigSpec) := [
  .k5 G J K M T, .k5 G J K Q R, .k5 G J K Q T, .k5 G J K R S, .k5 G J K R T, .k5 G J L M O, .k5 G J L O R, .k5 G J M Q R,
  .k5 G J M Q S, .k5 G J Q R S, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O Q, .k5 G L M O R, .k5 G L M Q R, .k5 G L M Q S,
  .k5 G L M R S, .k5 G M O Q R, .k5 G M Q R S, .k5 G M Q R T, .k5 G M Q S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O R S T,
  .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M T, .k5 I J K O R, .k5 I J K Q R
]
private def spT25 : List (OrigSpec) := [
  .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L Q R, .k5 I J M O R,
  .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S, .k5 I J O Q R, .k5 I J Q R S, .k5 I J R S T, .k5 I K O R S, .k5 I L M O Q,
  .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M R S, .k5 I L M R T, .k5 I L M S T,
  .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T
]
private def spT26 : List (OrigSpec) := [
  .k5 I M O R S, .k5 I M O S T, .k5 I M Q R S, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O R S T,
  .k5 J O Q R S, .k5 J Q R S T, .k5 K O Q R S, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L M Q R S, .k5 L M Q R T,
  .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 M O Q R S, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E G J, .k6 A B D E I J,
  .k6 A B D E J K, .k6 A B D E J L, .k6 A B D E J Q, .k6 A B D E J R, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E K Q, .k6 A B D E K R
]
private def spT27 : List (OrigSpec) := [
  .k6 A B D E K S, .k6 A B D E K T, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E R S, .k6 A B D E R T, .k6 A B D E S T,
  .k6 A B D F G J, .k6 A B D F I J, .k6 A B D F J K, .k6 A B D G J K, .k6 A B D J K Q, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T,
  .k6 A B D J R S, .k6 A B D J S T, .k6 A B D K Q R, .k6 A B D K R S, .k6 A B D K S T, .k6 A B D L M R, .k6 A B D Q R S, .k6 A B D Q S T,
  .k6 A B D R S T, .k6 A B E F I J, .k6 A B E G J K, .k6 A B E G J R, .k6 A B E J K Q, .k6 A B E J K R, .k6 A B E J K S, .k6 A B E J K T
]
private def spT28 : List (OrigSpec) := [
  .k6 A B E J Q S, .k6 A B E J Q T, .k6 A B E J S T, .k6 A B E K L M, .k6 A B E K Q R, .k6 A B E K Q S, .k6 A B E K Q T, .k6 A B E K R S,
  .k6 A B E K S T, .k6 A B E Q R S, .k6 A B E Q S T, .k6 A B E R S T, .k6 A B F G J K, .k6 A B J K Q R, .k6 A B J K Q S, .k6 A B J K Q T,
  .k6 A B J K R S, .k6 A B J K S T, .k6 A B J L M Q, .k6 A B J M O Q, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B J R S T, .k6 A B K L M Q,
  .k6 A B K L M R, .k6 A B K M O Q, .k6 A B K Q R S, .k6 A B K R S T, .k6 A B Q R S T, .k6 A D E G J K, .k6 A D E G J R, .k6 A D E G J T
]
private def spT29 : List (OrigSpec) := [
  .k6 A D E J K Q, .k6 A D E J K R, .k6 A D E J K S, .k6 A D E J K T, .k6 A D E J M Q, .k6 A D E J O Q, .k6 A D E J Q R, .k6 A D E J R S,
  .k6 A D E J R T, .k6 A D E J S T, .k6 A D E K M O, .k6 A D E K Q R, .k6 A D E K Q S, .k6 A D E K Q T, .k6 A D E K R S, .k6 A D E K R T,
  .k6 A D E K S T, .k6 A D E L M R, .k6 A D E Q R S, .k6 A D E Q S T, .k6 A D E R S T, .k6 A D F G J K, .k6 A D F G J Q, .k6 A D F G J R,
  .k6 A D F G J T, .k6 A D G M Q R, .k6 A D J K M O, .k6 A D J K Q R, .k6 A D J K S T, .k6 A D J L M Q, .k6 A D J L M R, .k6 A D J Q R S
]
private def spT30 : List (OrigSpec) := [
  .k6 A D J Q S T, .k6 A D K L O Q, .k6 A D K M O Q, .k6 A D K Q R S, .k6 A D K Q S T, .k6 A D K R S T, .k6 A D Q R S T, .k6 A E F G J K,
  .k6 A E F J K S, .k6 A E J K M O, .k6 A E J K Q R, .k6 A E J K Q S, .k6 A E J K Q T, .k6 A E J K R S, .k6 A E J K S T, .k6 A E J L M Q,
  .k6 A E J L M R, .k6 A E J Q R S, .k6 A E J Q S T, .k6 A E J R S T, .k6 A E K L O Q, .k6 A E K M O Q, .k6 A E K M O R, .k6 A E K Q R S,
  .k6 A E K Q S T, .k6 A E K R S T, .k6 A E L M Q R, .k6 A E M Q R S, .k6 A E Q R S T, .k6 A F G J K Q, .k6 A F G J K R, .k6 A F G J K S
]
private def spT31 : List (OrigSpec) := [
  .k6 A F G J K T, .k6 A F G J Q R, .k6 A F G J R S, .k6 A F J K S T, .k6 A G J Q R S, .k6 A G J Q S T, .k6 A G J R S T, .k6 A G L M Q R,
  .k6 A J K M O Q, .k6 A J K M O S, .k6 A J K Q R S, .k6 A J K Q R T, .k6 A J K Q S T, .k6 A J K R S T, .k6 A J M O R S, .k6 A J Q R S T,
  .k6 A K L M Q R, .k6 A K M O R S, .k6 A K M Q R S, .k6 A K M Q S T, .k6 A K M R S T, .k6 A K Q R S T, .k6 B D E G J K, .k6 B D E G J Q,
  .k6 B D E G J R, .k6 B D E G J S, .k6 B D E J K M, .k6 B D E J K Q, .k6 B D E J K R, .k6 B D E J K S, .k6 B D E J K T, .k6 B D E J L M
]
private def spT32 : List (OrigSpec) := [
  .k6 B D E J M Q, .k6 B D E J Q R, .k6 B D E J Q S, .k6 B D E J S T, .k6 B D E K M O, .k6 B D E K Q R, .k6 B D E K Q S, .k6 B D E K Q T,
  .k6 B D E K R S, .k6 B D E K R T, .k6 B D E K S T, .k6 B D E L M Q, .k6 B D E L M R, .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D E R S T,
  .k6 B D F G J K, .k6 B D F G J Q, .k6 B D F G J R, .k6 B D F G J S, .k6 B D F G J T, .k6 B D F G K Q, .k6 B D F G K R, .k6 B D F G M Q,
  .k6 B D F G M R, .k6 B D F G O Q, .k6 B D F J K Q, .k6 B D F J K R, .k6 B D F J L Q, .k6 B D F K O Q, .k6 B D G J K S, .k6 B D G J S T
]
private def spT33 : List (OrigSpec) := [
  .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J L M Q, .k6 B D J L M R, .k6 B D K M O Q, .k6 B D K Q R S,
  .k6 B D K R S T, .k6 B D Q R S T, .k6 B E F G J K, .k6 B E F G J Q, .k6 B E F G J R, .k6 B E F G K R, .k6 B E F G O Q, .k6 B E F K Q T,
  .k6 B E G K Q R, .k6 B E G K Q S, .k6 B E G K R S, .k6 B E G L M Q, .k6 B E G L M R, .k6 B E J K M O, .k6 B E J K Q R, .k6 B E J K Q S,
  .k6 B E J K Q T, .k6 B E J K R S, .k6 B E J K S T, .k6 B E J L M Q, .k6 B E J L M R, .k6 B E J Q R S, .k6 B E J R S T, .k6 B E K L O Q
]
private def spT34 : List (OrigSpec) := [
  .k6 B E K M O Q, .k6 B E K M O R, .k6 B E K Q R S, .k6 B E K R S T, .k6 B E L M Q S, .k6 B E Q R S T, .k6 B F G J K M, .k6 B F G J K Q,
  .k6 B F G J K R, .k6 B F G J K S, .k6 B F G J K T, .k6 B F G J L M, .k6 B F G J L Q, .k6 B F G K Q R, .k6 B F G K R S, .k6 B F G L M Q,
  .k6 B F J K Q R, .k6 B F J K Q T, .k6 B G K L O Q, .k6 B J K M O Q, .k6 B J K M O R, .k6 B J K M O S, .k6 B J K Q R S, .k6 B J K Q R T,
  .k6 B J K Q S T, .k6 B J K R S T, .k6 B J Q R S T, .k6 B K M O R S, .k6 B K M Q R S, .k6 B K M Q S T, .k6 B K M R S T, .k6 B K Q R S T
]
private def spT35 : List (OrigSpec) := [
  .k6 D E G L M S, .k6 D E J K M O, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J K Q T, .k6 D E J K R S, .k6 D E J K R T, .k6 D E J K S T,
  .k6 D E J L M Q, .k6 D E J L M R, .k6 D E J Q R S, .k6 D E J R S T, .k6 D E K L M Q, .k6 D E K M O Q, .k6 D E K M O R, .k6 D E K Q R S,
  .k6 D E K Q S T, .k6 D E K R S T, .k6 D E M R S T, .k6 D E Q R S T, .k6 D F G J K Q, .k6 D F G J K R, .k6 D F G J K S, .k6 D F G J K T,
  .k6 D F G J L M, .k6 D F G J L Q, .k6 D F G J Q R, .k6 D F G J Q S, .k6 D F G J R T, .k6 D F G J S T, .k6 D F I L M R, .k6 D F I L R S
]
private def spT36 : List (OrigSpec) := [
  .k6 D F J K Q R, .k6 D F J K Q T, .k6 D F J K R S, .k6 D G J K Q R, .k6 D G J K Q S, .k6 D G L M Q R, .k6 D J K M O Q, .k6 D J K Q R S,
  .k6 D J K Q S T, .k6 D J K R S T, .k6 D J L M Q R, .k6 D J L M Q S, .k6 D J L Q R S, .k6 D J Q R S T, .k6 D K M O R S, .k6 D K M Q R S,
  .k6 D K M Q S T, .k6 D K M R S T, .k6 D K O R S T, .k6 D K Q R S T, .k6 E F G J K O, .k6 E F G J K Q, .k6 E F G J K R, .k6 E F G J K S,
  .k6 E F G J K T, .k6 E F G J L M, .k6 E F G J L Q, .k6 E F G J L R, .k6 E F G J M Q, .k6 E F G J M R, .k6 E F G J O Q, .k6 E F G J Q R
]
private def spT37 : List (OrigSpec) := [
  .k6 E F G J Q T, .k6 E F G J R S, .k6 E F G J R T, .k6 E F G K Q R, .k6 E F G K Q S, .k6 E F G K Q T, .k6 E F G K R S, .k6 E F G K S T,
  .k6 E F G L M Q, .k6 E F G L M R, .k6 E F G L O Q, .k6 E F G M O Q, .k6 E F G M Q R, .k6 E F G M Q S, .k6 E F G M R S, .k6 E F G Q R S,
  .k6 E F I K Q R, .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J K Q T, .k6 E F J K R S, .k6 E F J K S T, .k6 E F J L M Q, .k6 E F J L M R,
  .k6 E F J L O Q, .k6 E F J M O Q, .k6 E F J M Q R, .k6 E F J R S T, .k6 E F K L M R, .k6 E F K M O Q, .k6 E F K Q R S, .k6 E F K Q S T
]
private def spT38 : List (OrigSpec) := [
  .k6 E F K R S T, .k6 E F L M Q R, .k6 E F L M Q S, .k6 E F Q R S T, .k6 E G K L M R, .k6 E G L M Q R, .k6 E G M Q R S, .k6 E J K M O Q,
  .k6 E J K M O R, .k6 E J K M O S, .k6 E J K Q R S, .k6 E J K Q R T, .k6 E J K Q S T, .k6 E J K R S T, .k6 E J L M Q R, .k6 E J L M R S,
  .k6 E J L Q R S, .k6 E J M Q R S, .k6 E J M Q R T, .k6 E J M R S T, .k6 E J Q R S T, .k6 E K M O Q T, .k6 E K M O R S, .k6 E K M Q R S,
  .k6 E K M Q S T, .k6 E K M R S T, .k6 E K O R S T, .k6 E K Q R S T, .k6 E L M R S T, .k6 F G J K M O, .k6 F G J K Q R, .k6 F G J K Q S
]
private def spT39 : List (OrigSpec) := [
  .k6 F G J K Q T, .k6 F I M R S T, .k6 F J Q R S T, .k6 F K L M Q R, .k6 F K M O R S, .k6 G I K Q S T, .k6 G I L M Q R, .k6 G I L Q S T,
  .k6 G J Q R S T, .k6 G K M O R S, .k6 G L M Q R S, .k6 J K M O R S, .k6 J K M O R T, .k6 J K M O S T, .k6 J K M Q R S, .k6 J K M Q S T,
  .k6 J K M R S T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J L M Q R S, .k6 J L M Q S T, .k6 J L Q R S T, .k6 K L M Q R S, .k6 K L M Q R T,
  .k6 K L M Q S T, .k6 K L M R S T, .k6 K L O R S T, .k6 K L Q R S T, .k6 K M O R S T, .k6 K M Q R S T, .k6 L M Q R S T, .j44 A G B D D F
]
private def spT40 : List (OrigSpec) := [
  .j44 A G B E B F, .j44 A G B E D F, .j44 A G D E B F, .j44 A I B E D F, .j44 A I D E B F, .j44 A I E F B D, .j44 A I E G B F, .j44 A I F G B D,
  .j44 A J B D F G, .j44 A J B E D F, .j44 A J B E F G, .j44 A J D E B F, .j44 A J D E F G, .j35 A J B D E G, .j35 A J B D F G, .j35 A J B E F G,
  .j35 A J D B F G, .j35 A J D D F G, .j35 A J E B D F, .j35 A J E B D G, .j35 A J E B D I, .j35 A J E B F G, .j35 A J E D F G, .j35 A K B B D E,
  .j35 A K B D E J, .j35 A K B D F J, .j35 A K B F G J, .j35 A K D B E J, .j35 A K D B F G, .j35 A K D E G J, .j35 A K D F G J, .j35 A K E B D F
]
private def spT41 : List (OrigSpec) := [
  .j35 A K E B D J, .j35 A K E B F J, .j35 A K E D F J, .j35 A K E F G J, .j35 A K J B D E, .j35 A K J B D G, .j35 A K J B D I, .j35 A K J B E G,
  .j35 A K J B E I, .j35 A K J D E G, .j35 A K J D F G, .j35 A K J E F G, .j44 A L B D F G, .j44 A L B E D F, .j44 A L B E F G, .j44 A L B J D F,
  .j44 A L B K D F, .j44 A L B K F I, .j44 A L D E B F, .j44 A L D E F G, .j44 A L D J B F, .j44 A L D K B F, .j44 A L D K E G, .j44 A L E F B D,
  .j44 A L E J B D, .j44 A L E J B F, .j44 A L E J D F, .j44 A L E J F G, .j44 A L E J F I, .j44 A L E K B D, .j44 A L E K F G, .j44 A L F G B D
]
private def spT42 : List (OrigSpec) := [
  .j44 A L F J B D, .j44 A L J K B D, .j44 A L J K B E, .j44 A L J K D E, .j44 A L J K D F, .j44 A L J K D I, .j44 A L J K G I, .j35 A L J B D F,
  .j35 A L J B D G, .j35 A L J D E G, .j35 A L K B D E, .j35 A L K B D F, .j35 A L K B D G, .j35 A L K B F G, .j35 A L K B F I, .j35 A L K D E G,
  .j35 A L K D F G, .j35 A L K E F I, .j44 A M D K E J, .j44 A M E F D I, .j44 A M E K D L, .j44 A M F G D I, .j35 A M K B D E, .j35 A M K B D G,
  .j35 A M K B D J, .j35 A M K B E G, .j35 A M K B E J, .j35 A M K B E L, .j35 A M K B F L, .j35 A M K B J L, .j35 A M K D E G, .j35 A M K D E J
]
private def spT43 : List (OrigSpec) := [
  .j35 A M K D E L, .j35 A M K D G L, .j35 A M K E G L, .j35 A M K E J L, .j35 A M K F G J, .j35 A M K F J L, .j44 A Q B E G J, .j35 A Q B E J K,
  .j35 A Q D E J K, .j35 A Q D F G J, .j35 A Q E B D F, .j35 A Q E B J K, .j35 A Q E D F J, .j35 A Q E D G J, .j35 A Q E D J K, .j35 A Q E F J K,
  .j35 A Q J B D E, .j35 A Q J B E K, .j35 A Q J D E G, .j35 A Q J D E K, .j35 A Q J D F G, .j35 A Q K B D E, .j35 A Q K B D J, .j35 A Q K B E J,
  .j35 A Q K B E L, .j35 A Q K D E J, .j35 A Q K D E L, .j35 A Q K J L M, .j35 A Q K K L M, .j44 B I E G D F, .j44 B J D E F G, .j44 B J D E F I
]
private def spT44 : List (OrigSpec) := [
  .j44 B J D F F G, .j35 B J E D F G, .j35 B K D F G J, .j35 B K E D G J, .j35 B K E F G J, .j35 B K J D E G, .j35 B K J D E I, .j35 B K J D E J,
  .j35 B K J D F G, .j35 B K J D F J, .j35 B K J E F G, .j44 B L D E F G, .j44 B L D E F I, .j44 B L D G F I, .j44 B L D J E G, .j44 B L D J E I,
  .j44 B L D J F G, .j44 B L D J F I, .j44 B L D K F G, .j44 B L D K F I, .j44 B L E F D I, .j44 B L E F F I, .j44 B L E G D F, .j44 B L E G D I,
  .j44 B L E G G J, .j44 B L E J D F, .j44 B L E J D G, .j44 B L E J D I, .j44 B L E J F G, .j44 B L E J F I, .j44 B L E K D F, .j44 B L E K D G
]
private def spT45 : List (OrigSpec) := [
  .j44 B L E K F G, .j44 B L E K F I, .j44 B L F G D I, .j44 B L F J D G, .j44 B L F J D I, .j44 B L J K D F, .j44 B L J K D G, .j44 B L J K D I,
  .j44 B L J K E F, .j44 B L J K E I, .j44 B L J K F G, .j44 B L J K F I, .j35 B L J D E G, .j35 B L J D F G, .j35 B L J E G I, .j35 B L K D E G,
  .j35 B L K D E I, .j35 B L K D F G, .j35 B L K D F I, .j35 B L K E G I, .j44 B M D G E I, .j44 B M D G F I, .j44 B M D G F L, .j44 B M D K E J,
  .j44 B M E G D I, .j44 B M E G D L, .j44 B M E G F L, .j44 B M E G I L, .j44 B M E J F L, .j44 B M E J I L, .j44 B M E K D G, .j44 B M E K D L
]
private def spT46 : List (OrigSpec) := [
  .j44 B M E K F G, .j44 B M E K F L, .j44 B M E K G L, .j44 B M F J D L, .j44 B M J K E F, .j44 B M J K F L, .j35 B M J D E G, .j35 B M J D F I,
  .j35 B M J G I L, .j35 B M K D E J, .j35 B M K D E L, .j35 B M K D F G, .j35 B M K D G L, .j35 B M K D J L, .j35 B M K E F G, .j35 B M K E G I,
  .j35 B M K E G L, .j35 B M K E J L, .j35 B M K F G J, .j35 B M K F I L, .j35 B M K G I L, .j44 B O E L D G, .j44 B O G I D E, .j44 B O J L D F,
  .j35 B Q D E J K, .j35 B Q D E L M, .j35 B Q D F G J, .j35 B Q E D F K, .j35 B Q E D G J, .j35 B Q E D G K, .j35 B Q E D G L, .j35 B Q E D J K
]
private def spT47 : List (OrigSpec) := [
  .j35 B Q E D L M, .j35 B Q E F G K, .j35 B Q E F G M, .j35 B Q E F J K, .j35 B Q E F L M, .j35 B Q E J L M, .j35 B Q J D E K, .j35 B Q J D F G,
  .j35 B Q J D F K, .j35 B Q J D G M, .j35 B Q J E F K, .j35 B Q J E G K, .j35 B Q J K M O, .j35 B Q K D E J, .j35 B Q K D E O, .j35 B Q K D G L,
  .j35 B Q K D G M, .j35 B Q K D J M, .j35 B Q K D L M, .j35 B Q K E J M, .j35 B Q K E L M, .j35 B Q K E L O, .j35 B Q K F G L, .j35 B Q K F I O,
  .j35 B Q K G L M, .j35 B Q K J L M, .j35 B Q K J M O, .j35 B Q K K L M, .j35 B Q K K M O, .j35 B R D E J K, .j35 B R D E L M, .j35 B R E D G K
]
private def spT48 : List (OrigSpec) := [
  .j35 B R E D J K, .j35 B R E D L M, .j35 B R E F K Q, .j35 B R E J K Q, .j35 B R J D F K, .j35 B R J D G M, .j35 B R J E G M, .j35 B R K D E J,
  .j35 B R K D G L, .j35 B R K D G M, .j35 B R K D L M, .j35 B R K E G Q, .j35 B R K E J Q, .j35 B R K F G L, .j35 B R K F L M, .j35 B R K G L M,
  .j35 B R Q E L M, .j44 D J E F F G, .j44 D J E F F I, .j35 D K E F G J, .j44 D L E F F G, .j44 D L E F F J, .j44 D L E G F I, .j44 D L E J F G,
  .j44 D L E J F I, .j44 D L E J G I, .j44 D L E K F G, .j44 D L E K F I, .j44 D L E K G I, .j44 D L J K E I, .j44 D L J K F G, .j44 D L J K F I
]
private def spT49 : List (OrigSpec) := [
  .j44 D L J K G I, .j35 D L J E G I, .j35 D L K E G I, .j35 D L K F G J, .j44 D M E F F G, .j44 D M E G F I, .j44 D M E G F L, .j44 D M E G I L,
  .j44 D M E J F L, .j44 D M E J G L, .j44 D M E J I L, .j44 D M E K F G, .j44 D M E K F K, .j44 D M E K F L, .j44 D M E K G I, .j44 D M E K G L,
  .j44 D M E K I L, .j44 D M E K J L, .j44 D M F G I L, .j44 D M F G K L, .j44 D M F J I L, .j44 D M F K I L, .j44 D M G J F L, .j44 D M G J I L,
  .j44 D M G K F L, .j44 D M I K F L, .j44 D M J K E L, .j44 D M J K F G, .j44 D M J K G L, .j35 D M E F G L, .j35 D M J F I L, .j35 D M K E G I
]
private def spT50 : List (OrigSpec) := [
  .j35 D M K E G L, .j35 D M K E J L, .j35 D M K F G J, .j35 D M K F G L, .j35 D M K F I L, .j35 D M K F J L, .j35 D M K G I L, .j44 D O E G F I,
  .j44 D O E L F I, .j44 D O E M F G, .j44 D O G L F I, .j44 D O L M K L, .j44 D Q E G F O, .j44 D Q E J G L, .j44 D Q E J I M, .j44 D Q E J I O,
  .j44 D Q E J L M, .j44 D Q E K F M, .j44 D Q E K I M, .j44 D Q E K I O, .j44 D Q E K L M, .j44 D Q E L G I, .j44 D Q E M F L, .j44 D Q E M G I,
  .j44 D Q E M G L, .j44 D Q E M G O, .j44 D Q E M L O, .j44 D Q F G I M, .j44 D Q F G I O, .j44 D Q F G L O, .j44 D Q F J I O, .j44 D Q F K G M
]
private def spT51 : List (OrigSpec) := [
  .j44 D Q F K I M, .j44 D Q F K I O, .j44 D Q F K L M, .j44 D Q F K L O, .j44 D Q G J I M, .j44 D Q G J I O, .j44 D Q G K I O, .j44 D Q G M F O,
  .j44 D Q J L F O, .j44 D Q J M F I, .j44 D Q J M G I, .j44 D Q L M F O, .j44 D Q L M I O, .j35 D Q E E J K, .j35 D Q E F G J, .j35 D Q E F G K,
  .j35 D Q E F G L, .j35 D Q E F G M, .j35 D Q E F G O, .j35 D Q E F I O, .j35 D Q E F L M, .j35 D Q E G L M, .j35 D Q E J L M, .j35 D Q J E G K,
  .j35 D Q J E G M, .j35 D Q J E I M, .j35 D Q J F G M, .j35 D Q J F I O, .j35 D Q K E G L, .j35 D Q K E G M, .j35 D Q K E J M, .j35 D Q K E L M
]
private def spT52 : List (OrigSpec) := [
  .j35 D Q K E L O, .j35 D Q K F G J, .j35 D Q K F G L, .j35 D Q K F G M, .j35 D Q K F G O, .j35 D Q K F I L, .j35 D Q K F I O, .j35 D Q K F L M,
  .j35 D Q K G I M, .j35 D Q K G I O, .j35 D Q K G L M, .j35 D Q K G M O, .j35 D Q K I L M, .j35 D Q K J L M, .j35 D Q K J L O, .j35 D Q K K M O,
  .j44 D R E J L M, .j44 D R E K L M, .j44 D R E M G I, .j44 D R E Q G L, .j44 D R E Q L M, .j44 D R F G I O, .j44 D R F J L M, .j44 D R F K I O,
  .j44 D R F K L M, .j44 D R F Q G K, .j44 D R F Q L M, .j44 D R G J I O, .j44 D R G K I O, .j44 D R G L F O, .j44 D R G M F O, .j44 D R J L F O
]
private def spT53 : List (OrigSpec) := [
  .j44 D R J M E L, .j44 D R J M G I, .j44 D R J Q G I, .j44 D R L M F O, .j35 D R E F G J, .j35 D R E F G K, .j35 D R E G K Q, .j35 D R E J K Q,
  .j35 D R E J L M, .j35 D R J E G M, .j35 D R J F G K, .j35 D R J G M Q, .j35 D R K E G M, .j35 D R K E L M, .j35 D R K E L Q, .j35 D R K G L M,
  .j35 D R K G L Q, .j35 D R K G M Q, .j35 D R K I L Q, .j35 D R K J L Q, .j35 D R K J M Q, .j35 D R Q E J K, .j35 D R Q E L M, .j35 D R Q J L M,
  .j35 D R Q J L O, .j35 D S E F G J, .j35 D S E G K R, .j35 D S E J K R, .j35 D S E L M Q, .j35 D S J G M R, .j35 D S J I M R, .j35 D S K E G J
]
private def spT54 : List (OrigSpec) := [
  .j35 D S K G M R, .j35 D S K J L R, .j35 D S Q J L R, .j35 D S Q K Q R, .j35 D S R J L Q, .j35 E K F F G J, .j35 E K G F G J, .j35 E K J F G J,
  .j44 E L G K F I, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K G I, .j35 E L J F G J, .j35 E L K F G J, .j44 E M G K F I, .j44 E M G K F L,
  .j44 E M G K I L, .j44 E M I K F L, .j44 E M J K F G, .j44 E M J K F L, .j44 E M J K G L, .j44 E M J K I L, .j35 E M J F G J, .j35 E M J F G L,
  .j35 E M J F I L, .j35 E M K F G J, .j35 E M K F G L, .j35 E M K F I L, .j35 E M K F J L, .j35 E M K G I L, .j44 E O J L F I, .j44 E O J M F G
]
private def spT55 : List (OrigSpec) := [
  .j44 E O J M F I, .j44 E O J M G I, .j44 E O L M F G, .j44 E O L M F I, .j44 E Q G I F O, .j44 E Q G J J K, .j44 E Q G K L M, .j44 E Q G L F O,
  .j44 E Q G M F O, .j44 E Q I M F O, .j44 E Q J L F I, .j44 E Q J L F O, .j44 E Q J M F G, .j44 E Q J M F I, .j44 E Q J M F O, .j44 E Q J M G I,
  .j44 E Q J M G O, .j44 E Q J M I O, .j44 E Q L M F O, .j35 E Q J F G J, .j35 E Q J F G K, .j35 E Q J F G L, .j35 E Q J F G M, .j35 E Q J F G O,
  .j35 E Q J F L M, .j35 E Q J F L O, .j35 E Q J G I M, .j35 E Q J G I O, .j35 E Q J G L M, .j35 E Q J G L O, .j35 E Q J G M O, .j35 E Q J J L M
]
private def spT56 : List (OrigSpec) := [
  .j35 E Q J K L M, .j35 E Q J K M O, .j35 E Q K F G J, .j35 E Q K F G L, .j35 E Q K F G M, .j35 E Q K F G O, .j35 E Q K F I L, .j35 E Q K F I M,
  .j35 E Q K F I O, .j35 E Q K F J M, .j35 E Q K F L M, .j35 E Q K F L O, .j35 E Q K G I L, .j35 E Q K G I M, .j35 E Q K G I O, .j35 E Q K G L M,
  .j35 E Q K G L O, .j35 E Q K G M O, .j35 E Q K J L M, .j35 E Q K J L O, .j35 E Q K J M O, .j35 E Q K K L O, .j35 E Q K K M O, .j35 E Q M F I O,
  .j44 E R G M F O, .j44 E R G Q L M, .j44 E R I M F O, .j44 E R J K K Q, .j44 E R J L F O, .j44 E R J L G I, .j44 E R J M F I, .j44 E R J M F O
]
private def spT57 : List (OrigSpec) := [
  .j44 E R J M G I, .j44 E R J M G O, .j44 E R J O F G, .j44 E R J Q F G, .j44 E R J Q G I, .j44 E R J Q G O, .j44 E R J Q L M, .j44 E R K Q I L,
  .j44 E R K Q I M, .j44 E R K Q L M, .j44 E R L M F O, .j44 E R L Q F G, .j44 E R L Q F I, .j35 E R J F G J, .j35 E R J F G K, .j35 E R J F G L,
  .j35 E R J F G Q, .j35 E R J F K Q, .j35 E R J F L M, .j35 E R J G K Q, .j35 E R J G L M, .j35 E R J G M Q, .j35 E R J I L M, .j35 E R J K M O,
  .j35 E R K F G J, .j35 E R K F G L, .j35 E R K F G M, .j35 E R K F G Q, .j35 E R K F I J, .j35 E R K F I L, .j35 E R K F I M, .j35 E R K F J Q
]
private def spT58 : List (OrigSpec) := [
  .j35 E R K F L M, .j35 E R K F L O, .j35 E R K F M Q, .j35 E R K G I Q, .j35 E R K G L M, .j35 E R K G L Q, .j35 E R K G M Q, .j35 E R K I M O,
  .j35 E R K J K Q, .j35 E R K J L M, .j35 E R K J L O, .j35 E R K J L Q, .j35 E R K J M Q, .j35 E R Q F G J, .j35 E R Q F G K, .j35 E R Q F L M,
  .j35 E R Q G I O, .j35 E R Q G L M, .j35 E R Q J K Q, .j35 E R Q J L M, .j35 E R Q K L O, .j35 E R Q K M O, .j44 E S J K K R, .j44 E S K Q G M,
  .j44 E S L Q G O, .j44 E S L R G O, .j35 E S J F G J, .j35 E S J F G M, .j35 E S J F G Q, .j35 E S J F G R, .j35 E S J F K R, .j35 E S J G K R
]
private def spT59 : List (OrigSpec) := [
  .j35 E S J G M R, .j35 E S J K Q R, .j35 E S J L M Q, .j35 E S J M Q R, .j35 E S K F G J, .j35 E S K F G M, .j35 E S K F G R, .j35 E S K G M Q,
  .j35 E S K G M R, .j35 E S K I L Q, .j35 E S K J K Q, .j35 E S K J L M, .j35 E S K J L R, .j35 E S K J M Q, .j35 E S K J Q R, .j35 E S K L O R,
  .j35 E S K L Q R, .j35 E S K M O R, .j35 E S K M Q R, .j35 E S Q F G R, .j35 E S Q J K R, .j35 E S Q J L R, .j35 E S Q K L O, .j35 E S R F G Q,
  .j35 E S R F L O, .j35 E S R J K Q, .j35 E S R J L Q, .j35 E S R K L O, .j35 E S R K M O, .j44 E T R S K M, .j35 E T J F G J, .j35 E T J G K Q
]
private def spT60 : List (OrigSpec) := [
  .j35 E T J G K S, .j35 E T J K Q R, .j35 E T J K Q S, .j35 E T J K R S, .j35 E T J Q R S, .j35 E T K I Q S, .j35 E T K J L M, .j35 E T K J M Q,
  .j35 E T K J M S, .j35 E T K J Q R, .j35 E T K J Q S, .j35 E T K J R S, .j35 E T K L Q S, .j35 E T K M R S, .j35 E T K Q R S, .j35 E T Q G K Q,
  .j35 E T Q J R S, .j35 E T R F K R, .j35 E T R J Q S, .j35 E T R K R S, .j35 E T S J K Q, .j35 E T S J Q R, .j35 E T S K M O, .j44 F M G K I L,
  .j44 F M J K I L, .j44 F O G I K M, .j44 F Q G K I M, .j44 F Q G K I O, .j44 F Q G K L M, .j44 F Q G K L O, .j44 F Q G L I O, .j44 F Q G M I O
]
private def spT61 : List (OrigSpec) := [
  .j44 F Q G M L O, .j44 F Q J K I O, .j44 F Q J K L M, .j44 F Q L M I O, .j35 F Q J K L O, .j35 F Q K G J K, .j44 F R G K I M, .j44 F R G K I O,
  .j44 F R G K L M, .j44 F R G M L O, .j44 F R G Q I O, .j44 F R G Q L M, .j44 F R G Q L O, .j44 F R J K I O, .j44 F R J Q L M, .j44 F R K O G K,
  .j44 F R K Q I O, .j44 F R K Q L O, .j44 F R L M I O, .j44 F R L Q I O, .j44 F S J K O R, .j44 F S K Q L O, .j44 F S K R L O, .j44 G M J K I L,
  .j44 G M J K K L, .j44 G Q J K I L, .j44 G Q J K I M, .j44 G Q J K I O, .j44 G Q J K L M, .j44 G Q J K L O, .j44 G Q J K M O, .j44 G Q J L I O
]
private def spT62 : List (OrigSpec) := [
  .j44 G Q J M I L, .j44 G Q J M I O, .j44 G Q J M L O, .j44 G Q J M M O, .j44 G Q L M I O, .j35 G Q J I L M, .j35 G Q J K L M, .j35 G Q J K M O,
  .j44 G R J K I K, .j44 G R J K I L, .j44 G R J K I M, .j44 G R J K I O, .j44 G R J K I Q, .j44 G R J K L M, .j44 G R J K L O, .j44 G R J K L Q,
  .j44 G R J K M O, .j44 G R J K M Q, .j44 G R J M I O, .j44 G R J Q I L, .j44 G R J Q I O, .j44 G R J Q L M, .j44 G R J Q L O, .j44 G R J Q M O,
  .j44 G R K Q I L, .j44 G R K Q I M, .j44 G R K Q I O, .j44 G R K Q L M, .j44 G R K Q L O, .j44 G R K Q M O, .j44 G R L M I O, .j44 G R L Q I M
]
private def spT63 : List (OrigSpec) := [
  .j44 G R L Q I O, .j44 G R M Q I O, .j44 G R M Q L O, .j44 G R O Q I O, .j35 G R J I K Q, .j35 G R J I L M, .j35 G R J I M Q, .j35 G R J K L M,
  .j35 G R J K M O, .j35 G R J L M Q, .j35 G R K I L M, .j35 G R K I L Q, .j35 G R K L M Q, .j44 G S J K I Q, .j44 G S J K L R, .j44 G S J K O R,
  .j44 G S J M O R, .j44 G S J Q L O, .j44 G S J Q L R, .j44 G S J R I O, .j44 G S J R K Q, .j44 G S J R L O, .j44 G S K Q L O, .j44 G S K Q L R,
  .j44 G S K Q M O, .j44 G S K R L M, .j44 G S K R L O, .j44 G S K R M O, .j44 G S K R M Q, .j44 G S L M O R, .j44 G S L Q I O, .j44 G S L Q I R
]
private def spT64 : List (OrigSpec) := [
  .j44 G S L R I M, .j44 G S L R I O, .j44 G S M O L R, .j44 G S M Q I O, .j44 G S M Q I R, .j44 G S M Q L O, .j44 G S M Q L R, .j44 G S M Q O R,
  .j44 G S M R I O, .j44 G S M R L O, .j44 G S Q R I O, .j44 G S Q R L O, .j44 G S Q R M O, .j35 G S J I L M, .j35 G S J I M Q, .j35 G S J I M R,
  .j35 G S J I O R, .j35 G S J I Q R, .j35 G S J K Q R, .j35 G S J L M Q, .j35 G S J L M R, .j35 G S J L O R, .j35 G S J M O R, .j35 G S J M Q R,
  .j35 G S K L M Q, .j35 G S K L O R, .j35 G S K M O R, .j44 G T J K R S, .j44 G T J S K R, .j44 G T J S O R, .j44 G T J S Q R, .j44 G T M O R S
]
private def spT65 : List (OrigSpec) := [
  .j44 G T M Q R S, .j44 G T M S Q R, .j44 G T Q R M O, .j44 G T Q R O S, .j44 G T Q S M O, .j44 G T Q S O R, .j44 G T R S M O, .j35 G T J K Q R,
  .j35 G T J K Q S, .j35 G T J K R S, .j35 G T J M Q S, .j35 G T J M R S, .j35 G T J Q R S, .j44 I Q J K L M, .j35 I Q J K M O, .j44 I R J K L M,
  .j44 I R J K L Q, .j44 I R J K M Q, .j44 I R L M L Q, .j44 I S J K L M, .j44 I S J K L Q, .j44 I S J K O R, .j44 I S J K Q R, .j44 I T J K O Q,
  .j44 I T J K O R, .j44 I T J K O S, .j44 I T J K Q S, .j44 I T J K R S, .j44 I T L M Q S, .j44 I T L M R S, .j35 J Q K K M O, .j35 J R K L M Q
]
private def spT66 : List (OrigSpec) := [
  .j35 J R Q K M O, .j35 J R Q K M Q, .j35 J R Q L M Q, .j35 J S K L M Q, .j35 J S K L M R, .j35 J S K L O R, .j35 J S K L Q R, .j35 J S K M O R,
  .j35 J S K M Q R, .j35 J S Q K M O, .j35 J S Q M O R, .j35 J S R K M O, .j44 J T Q S M O, .j44 J T R S M O, .j35 J T K L M Q, .j35 J T K L M S,
  .j35 J T K L Q R, .j35 J T K L Q S, .j35 J T K L R S, .j35 J T K M Q R, .j35 J T K M Q S, .j35 J T K M R S, .j35 J T K O R S, .j35 J T K Q R S,
  .j35 J T Q K M O, .j35 J T Q K Q S, .j35 J T Q K R S, .j35 J T Q O R S, .j35 J T R K Q S, .j35 J T R Q R S, .j35 J T S K M O, .j35 J T S K Q R
]
private def spT67 : List (OrigSpec) := [
  .j35 J T S K Q S, .j35 J T S M O R, .j35 J T S Q R S, .j35 K R Q L M Q, .j44 K S Q R L O, .j44 K S Q R M O, .j44 K S Q R M Q, .j35 K S Q M O R,
  .j35 K S R M O R, .j35 K S R M Q R, .j44 K T Q R L O, .j44 K T Q R M O, .j44 K T Q R M Q, .j44 K T Q R R S, .j44 K T Q S M O, .j44 K T Q S R S,
  .j44 K T R S L O, .j44 K T R S M O, .j35 K T Q M O R, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T R M O S, .j35 K T R M Q S, .j35 K T R M R S,
  .j35 K T S M O R, .j35 K T S M Q R, .j44 L S M Q O R, .j44 L T M Q R S, .j44 L T M S Q R, .j44 L T Q R O S, .j44 L T Q S O R, .j44 M T Q R O S
]
private def spT68 : List (OrigSpec) := [
  .j44 M T Q R R S, .j44 M T Q S O R, .j44 M T Q S R S, .j44 O T Q R R S
]

private def origSpecsT : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spT0) (.leaf spT1)) (.node (.leaf spT2) (.leaf spT3))) (.node (.node (.leaf spT4) (.leaf spT5)) (.node (.leaf spT6) (.leaf spT7)))) (.node (.node (.node (.leaf spT8) (.leaf spT9)) (.node (.leaf spT10) (.leaf spT11))) (.node (.node (.leaf spT12) (.leaf spT13)) (.node (.leaf spT14) (.node (.leaf spT15) (.leaf spT16)))))) (.node (.node (.node (.node (.leaf spT17) (.leaf spT18)) (.node (.leaf spT19) (.leaf spT20))) (.node (.node (.leaf spT21) (.leaf spT22)) (.node (.leaf spT23) (.leaf spT24)))) (.node (.node (.node (.leaf spT25) (.leaf spT26)) (.node (.leaf spT27) (.leaf spT28))) (.node (.node (.leaf spT29) (.leaf spT30)) (.node (.leaf spT31) (.node (.leaf spT32) (.leaf spT33))))))) (.node (.node (.node (.node (.node (.leaf spT34) (.leaf spT35)) (.node (.leaf spT36) (.leaf spT37))) (.node (.node (.leaf spT38) (.leaf spT39)) (.node (.leaf spT40) (.leaf spT41)))) (.node (.node (.node (.leaf spT42) (.leaf spT43)) (.node (.leaf spT44) (.leaf spT45))) (.node (.node (.leaf spT46) (.leaf spT47)) (.node (.leaf spT48) (.node (.leaf spT49) (.leaf spT50)))))) (.node (.node (.node (.node (.leaf spT51) (.leaf spT52)) (.node (.leaf spT53) (.leaf spT54))) (.node (.node (.leaf spT55) (.leaf spT56)) (.node (.leaf spT57) (.node (.leaf spT58) (.leaf spT59))))) (.node (.node (.node (.leaf spT60) (.leaf spT61)) (.node (.leaf spT62) (.leaf spT63))) (.node (.node (.leaf spT64) (.leaf spT65)) (.node (.leaf spT66) (.node (.leaf spT67) (.leaf spT68)))))))

private def rsT0 : List (List Lit × List Cid) := [
  ([P G J K,P O R S,P R S T,P Q R S],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b6,u7,d D F,e S K,f A J,b0,b2,d7,b F R,f A G,f A I,b F K,d B K,f9,e L T,j4,w1,g R D,c2,c O B,c S J,d E D,d D L,g0,i I B,e M L,e L R,e S G,e S I,b E A,a O Q,a T F,h B T,b D T,g F T,x8,g S I,g E G,c R Q,i8,b E O,o7,h B A,h1,c K O,e B O]), ([P A B D,P D I L,P I L M,N A J K,P B D E,P D E J],[a2,a5,a1,f D T,d I G,b2,g E O,h A Q]),
  ([P D F G,P F I L,P I L M,N B J K,P B D F],[a2,a3,a5,a1,f L E,e B Q,b2,h M D,h R D]), ([P O R S,P Q R S,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,i K T,b6,u7,d D F,f A J,b0,b2,b8,d7,j8,b F R,f A G,f A I,f9,h6,b K I,c2,c O B,c S J,d B B,c9,e Q E,b I M,d T E,z6,e L B,g8,b B E,e T Q,w2,u8,e8,l6,e5,q8,c R Q,u9,i8,e Q K,b E O,d O A,i L A,g F A,h1,e D K,i L B,a M D,g E R,f L G,h O M,e O I,t9,b E E,c K O,h A D,d K Q,i I E,i I I,i D M,h D R,c K T]),
  ([P D E J,N B J K,P R S T,N D F G,P I L M,P Q R S],[a6,a4,a2,a3,a5,a0,a1,a7,u0,a I Q,a J J,h4,e3,f2,b0,b2,j9,d G K,c G G,x9,n8,y0,w3,e2,e M F,f L D,h M E,l0,l6,b I O,z7,c K B,q9,e T R,z8,h S J,g T T]), ([P G J K,P G L M,N D F G,P Q R S,P R S T],[a8,a4,a3,a5,a0,a7,i K T,e S K,b0,j9,d D I,j4,w1,g0,i I D,e S I,a T G,h A R,x8,h S B,q9]),
  ([P I L M,N D F G,P R S T,P Q R S],[a6,a2,a5,a0,a1,l7,c J S,b2,b B O,i L F,c9,z6,g8,i L E,e8]), ([P G L M,P E J K,P R S T,P Q R S,N G J K,N D F G],[a6,a4,a2,a5,a0,a1,a7,u0,i L G,j8,c M E,c Q A,h4,f2,b0,b2,j9,v0,l0,y1,a Q E,e2,c K B,f A K,b9,e O E,h Q J,q9,a S F,z9,h R L,a R B,e R T,h S J,e R K,e Q S,h S B,e O A,i J S,g5,i A G,h G L,m2,e G A,f J K,f S J,b S M,m8,g M F,f J G]),
  ([N A E Q,N F Q R,N I L M,P A B D,N F J L,P K M R,P R S T,P J K Q,P B D F,P E J Q],[a6,a4,a3,a0,a1,f J G,a E A,c G S,u1,b0,c M B,b T M,f B R,j4,c L K,i L I,e O S,f J M,c7,f F O,d B O,y2,g M G]), ([P E J K,N G J K,P Q R S,N B J K,P R S T,N D F G],[a6,a4,a2,a5,a0,a1,u0,i L G,i L I,a I Q,c G E,c Q A,h4,f2,b0,b2,d G K,c K F,c M L,c G G,f A I,y1,f O A,a Q E,e2,l8,a Q M,f O B,h7,c L S,f A K,m8,e4,d B L,e Q S,e Q B,h A E,h B G,e S I,c G F,i L J,m2,h G M,d B O,c7,d R J,e O S,f B R,c L K]),
  ([N G J K,N B J K,P Q R S,N D F G,P R S T],[a6,a4,a2,a5,a0,a1,a7,u0,i L G,i L K,j8,b0,d7,j9,d9,v0,b T M,u8,l0,l6,e5,c K B,q9,f L G,h Q K,h R L,t9,e T R,h S J,e O A,g T T,i J S,a E A,d K Q,g5,m2,i I G,h G L,i A G]), ([N B J K,N D F G,P Q R S,P R S T],[a6,a1,i L L,a I Q,a I J,i L F,a I O,n9,a I M]),
  ([P G J K,N D F G,P R S T,P Q R S],[a8,a6,a4,a3,a5,a0,a1,i L F,b6,d D F,e S K,e3,f2,b0,b E I,c K F,c1,f A I,d D I,n8,j4,w1,b E G,a Q M,f A K,g0,i I D,c K K,d B L,e A A,e I M,e S I,i G L,h A T,h B G,h B R,i D O,h7,c K T,f M F,h D S,h E I,f K D,f K G,f E K,c J M,f T T]), ([P E J Q,N B K Q,P L M Q,P A D F,P D F L,N A K Q,P B E J,N E J L],[a4,a1,f K D,a S R,n8,f E K,f K G,f T T,c J M]),
  ([N A B E,N B K Q,P L M Q,P F I O,P A D F,P D F L,N B E F],[a1,f E K,t9,f T T,g S S]), ([N J K Q,N D F G,P R S T,P Q R S],[a8,a6,a4,a2,a5,a0,a1,a7,i L G,i L M,i L O,g0,b6,a J D,h4,e3,f2,b0,g1,b2,d7,e A A,e I M,e S I,c1,g7,e2,z6,h Q L,h Q K,m9,c L E,f A K,c K K,m3,b9,f R L,g R R,a Q J,h B R,h B G,h7,f M F,i L R,i L Q,d K M,i D I,i I D,c K T,h D S])
]
private def rsT1 : List (List Lit × List Cid) := [
  ([N E J K,P A B E,P Q R S,P R S T,N D F G],[a6,a4,a2,a5,a0,a1,a7,u0,i L G,i L M,i L O,i L S,b T M,u8,c Q K,b0,b2,d7,j9,v0,a I K,a I S,a B F,l6,z6,e G R,a G Q,q9,g R R,c K B,d L F,h R L,c K K,h G L,d L O,i A I]), ([P K Q T,N E K L,P F G L,P E K Q,P A B E,P B J K,P J K Q],[a6,a4,a3,a0,d L B,d L M,b0,f M O,h6,i9,e O S,a B K,c A O]),
  ([N E Q R,N B E J,P B D F,P E F L,N I L M,P K M R,P R S T,P F G L,P E K Q,P A B E,P B J K,P J K Q,P L O R],[a8,a6,a4,a5,a0,a1,b6,u7,b0,f9,c1,h G T,h I A,i M A,x8,c7,d B O,h G M,h G S,h7,f M F]), ([P A B E,N D F G,P Q R S,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,u0,i L G,i L M,i L O,i L S,i L T,b6,a J D,h4,e3,f2,b0,b2,j9,d G K,a S F,d K J,i L I,c1,y1,h6,e2,l8,a S E,n9,c I J,c K F,c M L,a R B,f A K,a Q J,e Q S,d B L,i M B,e Q B,d L F,m2,f T A,f J I,i L J,f E M,m8,h7,f M S,f S T,a B L,a I D,i9]),
  ([P F L M,P L M R,P B F J,P A D F,P Q R S,P R S T,P J K Q,N J Q R,P E F L],[a6,h O L,h G M,m2,e G A,f J J,f S S,c L K]), ([P L M R,P E J K,P J K Q,P A D F,P Q R S,P R S T,P L M Q,N A B E,N D J L,P B F J,N J Q R,P E F L],[a4,a1,i M E,n8,v1,h7,d M O,a M M,f E K,a K Q,f B F,c J M,e F I,g B O,f F G,d M J,f J D]),
  ([P F G L,P A D F,N A B E,P J K Q,P R S T,P Q R S,P L M Q,N D J L,N J Q R,P B D G],[a6,a4,a3,a5,a0,a1,u0,b0,v1,d G K,h6,a Q M,e O E,l6,l8,e Q B,c M L,f M S,i M F,d B O,c7,e F E,e G Q,f B F,c L K]), ([N D F G,P Q R S,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,u0,i L G,i L M,i L O,i L S,i M D,b6,h4,e3,b0,b2,j9,d9,c F R,a I S,c1,y1,n8,e2,e I G,a A O,f A K,m8,b9,a F S,e D T,i M G,c K F,q9,i L I,h S B,e5,e E I,t9]),
  ([N J Q R,N E J K,P A B J,P J K Q,N A B E,P R S T,N F G O,N G J Q,P L O R,P M O R],[a6,a4,a5,a0,a1,a7,b D G,h S B,c G M,l8,z7,b8,b A J,l6,c9,c I A,e0,d9,g R S,h S A,e5,c T R,t9,c7,f O E,d L M]), ([P J Q R,P B E G,P A D F,P J K Q,P Q R S,P R S T],[a6,a4,a2,a3,a5,a1,a7,d T M,e I G,e T E,e T R,u0,m4,b2,a E J,j9,l1,f J T,h R D,f E G,f F T,y3,c R J,h7,h O J,f T I,c I A,g R M]),
  ([P A D F,N A B E,P J K Q,P R S T,P Q R S],[a8,a6,a4,a2,a3,a5,a0,a1,a7,u0,m4,b6,n8,b2,b8,j9,d G K,o0,d Q A,a9,f A Q,f B L,f B Q,c1,a A O,e2,t0,i M K,f A M,f A K,h S B,z7,c9,b9,m5,i M G,b A K,e0,i M J,e E S,d M O,m3,a J R]), ([P M R S,P E J K,P L O R,N A B E,N F G L,P R S T,P J K Q,P K M S,P K M R],[a3,b L E,c7,e R K,e F E,e S O,f B G,h R L,c A F]),
  ([P E J K,N F G L,P Q R S,P R S T,N J Q R,N A B E,P J K Q],[a8,a6,a4,a2,a3,a5,a0,a1,a7,u0,m4,i M L,b6,e0,b2,b8,j9,d G K,t1,a B O,c1,g8,l8,c A R,a B D,d A M,c9,i9,i M M,d9,h2,h R K,h S A,e B Q,f J B,f S G,e G A,e E F,h G S,g Q A,d0,w4,a A O,h1]), ([N F G L,N J Q R,N A B E,P R S T,P J K Q,P Q R S],[a6,a4,a2,a3,a5,a0,a1,a7,u0,m4,i M O,b I J,c G K,e0,b8,d7,j9,d G K,t1,f A A,z7,c Q A,c R Q,g R T,c9,b E O,d9,e5,t9,u9,e E I,e E L,h S B,i M J,m3,f B K]),
  ([P M R S,P F G L,P D F G,P B F G,P J K Q,P K M R,P R S T],[a6,b7,a4,a3,a0,e S F,c7,b0,v2,l6,g D G,a S F,e I T,a S E,f K L,e B D]), ([P E J L,P L M Q,P J K Q,P D J K,N A B E,P Q R S,P R S T,P L M R],[a8,a6,a4,a0,a1,a O K,i M L,a S B,b6,e L K,a B O,c1,i M O,a B D,h G S,i9,e G A,e J S,f S M,g K B,f L O])
]
private def rsT2 : List (List Lit × List Cid) := [
  ([N J Q R,N A B E,P Q R S,P R S T,P J K Q],[a8,a6,a4,a2,a3,a5,a0,a1,a7,u0,m4,i M L,i M Q,b6,b0,b2,b8,d G K,t1,a B O,g D L,c1,l6,e2,l8,z7,a B D,f A K,c9,i9,b9,i M R,h2,i M S,b R I,g D D,f S E,e A I,e E F,h3,g Q D,w5,f L O]), ([P L M R,N A J K,P R S T,P Q R S,N A J Q,N E J K,N B J Q,P B E G,P G L M,N K Q R,N G J R],[a6,b7,a4,a3,a0,a1,a7,m4,h S I,h T D,b8,y4,f T I,h T A,g2,c I I,d9,g R E,u9,d M M,f F S,f J R,y3,c J M,h D F]),
  ([N I L M,N A E F,P M O R,N K Q R,P E F K,N B J K,N A B E,P R S T,N E J K,N L M R],[a6,a5,a7,c S I,h2,l8,f A J,e5,c7,j9,t9,e E M,f O E,h O Q,b T G]), ([P F I L,N A B E,N E J K,P D F G,N B J K,P I L M],[a6,a4,i L B,e5,a E Q,t9]),
  ([N A B E,P J K Q,P Q R S,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,e T R,u0,m4,i M L,i M T,u7,b2,b8,d7,d G K,t1,a B O,d T M,e I G,e K G,e L K,e R T,e S R,i I K,i I R,e2,l8,a E J,a I S,h R D,a O K,a S F,h M T,e K J,e K K,f A K,g D L,g R I,b T F,e0,b R E,i O A,i O B,c9,h R A,i B K,i O D,e T O,c T O,v3,b M Q,b A T,c S Q,b T G,h S E,g R M,f T I]), ([N F I L,N E G I,N K Q R,P A B E,P Q R S,P R S T,P Q S T,N G J K],[a8,a6,a4,a2,a3,a5,a0,a1,a7,u0,c S E,d A G,d A I,c G O,d9,b2,v3,c A I,x9,c O R,d G K,b F T,f A I,d K F,e2,b A T,o8,c9,l8,b G A,c S M,f A K,c E B,d T E,z7,e T O,e T D,d S Q,d T M,e L K,e R T,h R A,h R D,h A Q,b5,c T O,b M Q,g R M,g R Q,c S Q,f E D,f E E,h S E,f K K,c E I,g K D,c8,h E D,b S B,g E K,f J S]),
  ([P I L M,P B D E,P D E J,N D F I,P D F G,P F I L,N G J K],[a6,a2,a5,a0,a1,a7,b2,b8,c9,d T E,z6,f O I,i L B,a F K,h1,c D J,i L A]), ([P A B D,N I L M,P B D E,P J K Q,P R S T,P Q R S,P G L M,P D E J],[a6,a4,a3,a5,a0,a1,a7,e T R,u0,m4,d I G,d I K,b I J,a J K,b0,d E M,f9,j9,h K T,e K F,g2,g T S,e2,l8,l0,d I B,f A K,c I I,b9,h A J,m3,h S B,h S J,d T M,h K M,a E J,f J O,c7,f F Q,h2,y2,g L T]),
  ([P L M R,P E L M,P B D F,P A B E,P Q R S,P R S T,N E K L,N K Q R,P G L M],[a3,a1,i M D,h E F,e B Q,e B T,h S A,y3,d T M,e I G,f J Q,f T D,f M L,h O I,h7]), ([P M R S,N E J K,P B D F,N F G M,P L O R,P A B J,P J K Q,N G J T,P R S T,P K M R],[a6,a4,a1,t2,e T O,c7,h O F,d L M,c I A,f O A,g R S,h7]),
  ([N E J K,P J K Q,P Q R S,P R S T,P Q S T],[a6,a4,a2,a3,a5,a0,a1,a7,e T R,u0,m4,i O E,a S B,b I J,b T M,e8,b0,b2,b8,j9,d G K,t1,a S A,f A A,a B F,l6,e2,g R I,l8,e0,c R Q,f A K,i O F,e5,a J I,i8,a J G,i O G,b9,i O I,b E J,h1,e B Q,e B T,e D D,i O K,h2,h S A,i O J,d T M,c E O,a E J,f F R]), ([N D E J,P D E Q,P J K Q,P E J K,N B E G,P R S T,N E Q R,P L M R,N B D F,P D F G],[a8,a6,a4,a3,a5,a0,a1,a7,h G R,b6,t1,b0,b8,c1,a R J,h G K,h G S,h T A,c B J,g D D,d9,v0,e0,w4,h G Q,h R K,h S I,h1,c E F,a S J,d I T,h L M,h L O,i J S,i A A,g5]),
  ([N F G L,P D E J,P R S T,P E J K,P Q R S,P L M R,N G J K,N J Q R,P A F L],[a3,a1,a E I,e0,h R K,h S A,g Q A,f J F,d R B]), ([P D E J,P L M R,P R S T,P Q R S,P J K Q,P E J K],[a8,a6,a4,a3,a0,a1,m4,i O E,a S F,d M O,g J K,b6,t1,d K J,e J G,b R T,e J S,c1,h G M,e J F,c A Q,c F L,a G O,i O O,c E O,f M J,i9,f E R,f F F,g Q B,f J E,d R B]),
  ([P F G L,P L M R,P J K Q,P Q R S,P R S T,P L M Q,N D E J],[a8,a6,a0,a1,m4,i O E,b6,n0,g D D,g D L,c1,h G S,d L F,m2,e J S,f S M,f J L,g J T,g K B,c F L,f L O,f E T,i9]), ([P L M R,P J K Q,P E J K,P R S T,P Q R S],[a6,a3,a1,a S F,m4,i O E,i O Q,b I J,e R T,t1,d K J,f A A,c F R,u2,b M G,a G G,i O R,e0,h S A,g J L,e J S,i O M])
]
private def rsT3 : List (List Lit × List Cid) := [
  ([N F G L,N A E J,P D G J,N B D F,N G L O,P F I L,N E K M,P E K Q,P K Q T,N D E J],[b7,a3,a1,c A F,v2,e0,f B J,d O K,u3,g E M,h1,c D E,y5]), ([P J K Q,P Q R S,P R S T,P Q S T],[a6,b7,a2,a3,a5,a0,a1,a7,u0,m4,i O E,i O L,b2,b8,j9,d G K,o0,t1,a S F,d K J,i O S,g8,l8,t0,a S E,u2,d A M,c9,d9,h2,b L E,e S F,c7,e R K,v2,d L B,d R J,e I T,e K Q,h R L,c F J,i O T,f M O,g D G,i9,d O K,f B I]),
  ([N B F G,P M R S,P D E J,P B F L,P E J K,P R S T,N D K Q,P L M Q,N E J M,N M Q S,N O R S,P D F G,N G L Q,N L Q R,N A D F,N G M O],[b7,a4,a0,a1,b E K,c F B,f A F,a G S,i9,m6,c E S,g K S,a A T,h S L,i A T,o7,c F G,c F I,i8,g S S,h D L,g K M,i I A,f E R,d M S]), ([P A D E,P M R S,N G L Q,P E J K,P D E J,N E J M,N B D F,P R S T,P Q R S,N A K Q,N A J L,P E G L],[a8,a4,a3,a0,a1,d M S,u0,f G F,b0,w6,i I A,d G K,g S B,c R G,b J O,h D O,g S M,c B G,j0,c S B,o7,h R R,h D Q,h1,c T B,g G D]),
  ([P B D E,N A D E,P Q R S,P R S T,N B K Q,P D E J,P E J K,N B J L,P E G L],[a8,a0,f T K,e A L,f O J,w6,i I D,b S B,c R G,h D T]), ([P M R S,N G L Q,P R S T,N D K Q,P L M Q,P F G L,P Q R S,N B K Q,P D E J,N A K Q,N M Q S],[a8,a6,b7,a4,a0,a1,b E K,f A L,u0,m4,b6,d D F,f K J,g A I,b0,b E I,c M L,c Q E,n0,g D L,c1,f A I,f G O,f O Q,l6,b E G,g L D,b D K,f K I,g A F,g L K,c F L,d B D,g K L,i Q B,i Q D,f L O,u9,i Q E,f T Q,h3,f L I,d J M,f G E,g K M,w6,i I A,g S S,c R G,c T B,g M Q,h R R,c B T]),
  ([P B F G,P E F I,N G L Q,P G I R,P Q R S,P R S T,N D K Q,P L M Q,N A K Q,N B D E,P F G L],[a8,a6,b7,a4,a1,u0,m4,b E K,f L I,b6,d D F,f K J,h3,g D L,c M L,g K M,c1,f A I,f G J,g S S,g L K,c T B,f L O,h S O,d J M,f K B,c B T,i I D,g M R]), ([N A D E,P L M Q,N D K Q,N A K Q,N I R S,N G L Q,P Q R S,P R S T,P F G L,N B K Q,P D E J],[a8,a6,a4,a0,a1,b E K,m4,b6,d D F,n8,b R Q,u9,c R G,c Q E,n0,c1,f A I,a B O,l6,g L D,g A F,c F L,i Q E,i Q G,a G S,i9,c F I,a B D,f E R,h E J,g K M,f K E,c E O]),
  ([P F G L,P Q R S,P R S T,P Q S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,u0,m4,i Q A,b6,d D F,b0,b2,g9,n0,g B T,g0,c1,f A I,l6,e2,c5,a Q K,e A A,e I M,e L S,e S I,f A K,a J A,a O R,g K Q,g K R,f O Q,g F S,h S M,d B L,e T T,f K I,g L D,h B R,g D D,i Q F,b I E,c T R,o9,c R G,i Q I,d M S,f G F,f K F,i I D,h D T,h E B,c B G,j0,g S R,o7,h R T,c S B,h1,c T B,h E A,g G D]), ([P L M Q,P A D E,N G L O,N E K Q,P G L M,N J K Q],[a4,a3,a0,h B M,h Q J,b0,m3,h6,d M K,g2]),
  ([P A D E,N J Q R,N O R S,N G J Q,P G L M,N B K M,N A B D,N E G I,P D F G,N D K M,N M Q R,N E K Q,N J K Q],[a3,a7,c Q D,c G I,c O R,j9,b I O,h S B,i Q K,b9,g G B,c9,m8,d M K,e B O,f R J,j0,h1,h R T,g G G,c T B]), ([N G J K,N M Q R,N J K Q,P G L M],[a2,a5,a0,a1,a7,h Q J,b2,b8,b9,i F L,c9]),
  ([N A D E,N D G I,N J Q R,N G J Q,P G J K,P D G J,N O R S,P I L M,N E K M],[a4,a7,c Q D,u9,c M D,g S I,g S K,v3,b S B,c T B,e A B,h R T,h3,c B T,h0]), ([N L M Q,N F G L,P R S T,P Q R S,N J K Q],[a8,a6,a4,a2,a3,a5,a0,a1,a7,c R L,u0,m4,b F M,g0,d D F,c G K,b2,b8,d7,j9,o0,y4,e A A,e I M,e L S,e S I,f A I,e2,i E L,t0,g2,m9,g K Q,g L M,h D B,c R Q,f A K,b F J,b E O,c T O,b9,i Q M,d E E,g K T,g G B,g S K,d Q A,e K D,i6,g R D,i I D,h S B,i Q O,b A J,d M K,i Q L,b S K,c B G,h0,o7,d I Q,f K A,c D E,g E E,h L L,h L D,g L S,i K I,c R R]),
  ([P Q R S,P Q S T,P R S T],[a8,a4,a3,a1,a7,u0,m4,i Q A,i3,j9,o0,y4,g0,e0,i Q Q,t0,g2,e L S,e S I,h Q J,g K Q,g L G,h B M,e K D,i I D,h S B,c D E,m3,h0,e A B,h3]), ([P L M Q,P G J K,P R S T,N A D E,P Q S T],[a8,a6,a4,a2,a3,a0,a1,a7,l9,b6,n8,b R Q,u9,b R S,g9,f3,c1,e3,j4,q0,w1,g2,c5,b J G,o0,i6,d D O,i4,i7,i F M,i G Q,t0,e J O,d9,v0,d F R,h B E,h B B,h B D,h B K,d F J,m0,c F F,b S B,i G O,o8,e A B,i K M,e1,h3,c T E,d3,i1,h0,g L E,n1,c B T,g O O,i A L])
]
private def rsT4 : List (List Lit × List Cid) := [
  ([N I L M,P D E J,P R S T,P G J K,N B D G,P E F O,N G J M,P A B D,P D E G,P Q S T,N L M Q],[a8,a6,a4,a2,a3,a0,a1,a7,b D D,l9,b G G,c Q I,d E T,b6,a J D,a J K,g9,d D I,d A D,f3,d F J,c1,e K A,e K D,g2,c5,d T S,e L O,i7,i G T,g F M,g F Q,g T L,t3,g T I,a K T,a R F,b T I,c E D,a K S,l2,f D K,d K G,f I E,i1,b R G,g O S,f L M]), ([P D E G,P A B D,P Q S T,P R S T,P E F O,N F L O,P G J K,P E F I,N E K M,N G J R,N F I O,N L M Q,P D G J],[a8,a6,a4,a2,a3,a5,a0,a1,a7,l9,b D J,a J R,h0,b6,a J D,a J E,c T A,b2,b8,d A D,d G L,i7,c1,e K D,i5,i E Q,i Q T,g S I,c A I,c F E,c S K,o8,f D G,e1,d M F,d Q R,i1,f R T,g F Q,g G B,a F Q,g T I,c B T,c D J,i G Q,t3,c S O,i G S,i G T,g O R,c S S,q1,f Q A,c T E,g O Q,i A S]),
  ([P A B D,P G J K,P R S T,N A D E,P Q S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,l9,i Q S,b6,n8,b R Q,u9,b R T,b S A,e S K,b2,b8,d7,f3,c1,e3,j4,q0,w1,d D I,o0,i6,d D O,i7,i F G,t0,e J K,e J O,e J Q,c R F,h B E,h B I,v4,b S J,i R A,b S B,g S K,h B J,h B L,g3,d9,d E T,d F J,m1,m6,c T F,d T S,e L O,i G T,f B J,e1,d L J,g J F,g F Q,i1,t4,f I E,g T G,f L Q,g O S]), ([P G J K,N A D E,P Q S T,P R S T],[a8,a4,a2,a3,a5,a0,a7,l9,i Q S,i R B,n8,b R Q,u9,b R S,e S K,b8,f3,h3,e3,j4,q0,w1,g2,d D I,i6,g0,i7,i F G,e A B,e A T,e B A,e B E,c R F,b S B,g S K,h B L,g3,d E T,m1,c T F,e I K,i G T,f B J,g T K,f R F]),
  ([P E J K,P B D E,P F O Q,P Q S T,N A D E,P I O Q,N G J K,N L M Q],[a4,a2,a3,a5,a0,a1,a7,b S A,b2,b8,e2,g8,d A M,c9,d E T,c4,e I K,e R J,g7,m1,f B J,e A L,f R F,i G T,g T L]), ([P B D E,P M Q R,P Q S T,N G J K,N A D E,P F O Q,P I O Q,N L M Q],[a6,a4,a2,a5,a0,a1,a7,i R E,c Q A,u9,b2,g9,b8,e5,e2,c5,g R I,d9,b S B,c9,e A D,e A E,z6,e T M,h R D,h T B,f L A,c S S,g R L]),
  ([P J K M,N L M Q,N A D E,P R S T,P Q S T],[a6,a4,a2,a3,a5,a0,a1,a7,l9,i R D,n8,u9,b R T,b2,g9,b8,d A D,f3,d G L,e3,e2,d T E,e L B,g8,c5,i R F,e T M,i F Q,f G B,c D M,g D O,a S B,e5,h3,b M O,c T Q,e K G,a S A,v3,c A I,c F E,c S K,h R D,b S F,a E B,b M D,g R M,e T K,i G I,a K A,c T E,d J O,d S R,f E A,h T B,c B T,c S S,i A S,f Q A,g O I]), ([P D E G,P L Q R,P R S T,P D J K,P A B D,N A K M,N I L M,P E L M,P J L Q,N F I O,N Q R S,P E G M,N D K M,N G I O,N G J K,N J K R,P E F O],[a6,b7,a2,a0,a1,a K G,b1,d A S,d A T,h R M,a Q S,a O O,d A D,c Q S,d9,a K F,a J R,b L Q,g T D,g D R,e5,f I D,a K E,g F O,b T I,c E D,g S T,e J D,c B T,f F B,h T K,i1,b I I,g O K,g O S,c O T,d B O,f L L,d J M,f I E,i I A,g M Q]),
  ([N L M Q,N A D E,P R S T,P Q S T],[a8,a6,b7,a4,a2,a3,a0,a1,a7,l9,i R D,i R G,b6,u9,b S A,b8,d A D,f3,d G L,d A K,d A M,c1,c9,g T R,i R F,b G G,d9,d E T,h3,d F J,e5,c4,d T S,e L O,e S E,i K B,e R J,a O O,b S G,g7,a K L,e J O,y6,m1,m6,c R D,h B E,f B J,e J B,g F Q,d A S,h R Q,g T I,g T E,i R I,j5,f A R,t4,f L J,f L S,d J S,g O L,g O S,f L Q,d J M,i F F,i G Q,c S D,h I E]), ([N I L M,P B F G,P D E J,P L M Q,N Q R S,N G J K,P D F I,P E F I],[a6,a4,a5,a0,a1,a7,j8,d9,v0,g9,h8,w2,e5,i J A,c5,e I R,h Q G,h Q J,d F R,e0,e L G,i F M,f L O,e A J,d J K,h3]),
  ([N G I O,P L M Q,P M O R,N G J K,N Q R S,N A D E],[a4,a3,a5,a0,a7,n8,u9,y6,m1,m6,b8,j6,f B J,b S J,i R K,c9,h R A,z7,d S Q]), ([P I L M,P D F G,P M O R,P L M Q,N G J K],[a3,a5,a0,a7,b8,c9,h R A,z7,e K G]),
  ([N A D E,P Q S T,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,l9,i R D,i R J,b6,u7,n8,u9,g9,b O M,f3,c M E,c1,e3,b O L,a L R,u4,i R L,i R M,g7,d9,v0,e5,i J A,a S F,y7,e I R,e K O,e R I,a S E,a B R,d0,c F J,b S S,e R L,f B I,g O D,i K M,i9,g5,f K L,e B A,e B M,b S F,w7]), ([P D J K,P F G L,N D E K,P A D E,P R S T,P B F G,P M O S,P J K Q,P K Q R],[a8,a6,a5,a1,e D O,g O D,b6,f L O,d O T,c1,h K J,g E Q]),
  ([N A F G,P L O S,P B F G,P E K Q,P Q S T,N B E J,P R S T,P M O S,P J K Q,P G M Q,N K Q S],[a8,a6,a3,a5,a0,a1,l9,w8,b I J,u8,u7,a I B,e G D,b K R,t5,i J A,e G J,e R F,c4,d O I,e G O,l0,c9,c L K,c A E,d E T,e G K,i A B,i A E,c A F,c A G,e G M,i R Q,f S R,c M L,g D L,a F G,e3,f B F,d K T,d L G,f M M,h K B]), ([P F G L,P A B E,P R S T,P L O S,P J K Q,P K Q R,P B F G,N B E K],[a8,a6,f M O,u7,f O G,w7,g A S,d L I])
]
private def rsT5 : List (List Lit × List Cid) := [
  ([P E K L,N D G L,P L O S,P K Q R,N K Q S,N A E J,P D G J,N D F I,P L M Q,N A B F,P J K Q,P R S T,P A B E,P Q S T],[a8,a6,b7,a5,a0,a1,a O D,w8,b T M,u7,d K S,i9,b L T,l0,w7,i R S,g8,d L I,d O T,b A F,g A S,b R L,g A R,h Q A,b R M,f R A,h7,f O A,h1,y5,c D B,c D E,g O B,i A B]), ([P E R S,N D G L,P L O S,P K Q R,N K Q S,N A E J,P D G J,N D F I,N E K L,N B E K,P L M Q,N A B F,P A B E,P Q S T,P R S T],[a8,a6,a5,a0,a1,a O D,d L I,w8,d D O,b T M,i9,b L T,l0,d O T,g A S,f M O,g8,b A F,b R L,g A R,h Q A,b R M,f R A,h7,f M L,h1,y5,c D B,c D E,g O B,i A B]),
  ([N D J K,P L O S,P E J Q,P Q S T,N G J Q,P B D E,N K Q S,N A E J,P D G J,N A B F,P M O S,P E F L,P L M Q,P A B E,P R S T,P J K Q,N J K M,P G L M,P F I L],[a6,b7,a5,a1,l9,a S E,g F J,w2,h R B,i J A,d K T,i R T,i S A,h K E,h K J,b R M,f Q Q,h7,f M L,h1,y5,c D B,c D E,h T Q,i A B,h L R,g O B,n2]), ([N M Q R,P B D E,P L M Q,P E J Q,P Q S T,N G J Q,P E Q R,P B G J,P J K Q,N K Q S,N A E J,P D G J,P M O S,P E F L,P R S T,N J K M,P F I L,P B F G,N B E J,N Q R T],[a6,a3,a5,a1,a7,a S E,b D G,i Q A,d B S,i K M,f D A,c A R,i J A,g5,i R R,f B G,d K T,i R S,e0,i S B,d Q I,e D O,g O D,a D G,f B E,d I R,n2,g K A,h L R,b S O,h T Q]),
  ([P B F G,P E J Q,P M O S,N G J Q,P Q S T,P D G J,P L M Q,N B E J,N D E J,P F I L,P E F L,P E Q R,P B G J,P J K Q,N K Q S,N A E J,P R S T,N J K M,N Q R T],[a8,a6,a3,a5,a1,a J S,a G T,b T O,b6,f K L,a D M,a G F,c1,i S D,a Q T,e Q Q,e R L,b B J,h7,f M J,w4,f M F,a M G,e0,h1,e R A,h T F,h T J,b T J,b A D,g M T,b A I,n2,h L Q,h L R,n3,h T Q,c T T]), ([P M Q R,N A E J,P A B F,P E F L,P L M Q],[a8,a6,a1,e Q Q,b6,c F L,c1,f F F,e R L]),
  ([P D F G,P L O S,P Q S T,P A D E,P F G M,P G M Q,N D E K,P F G L],[a8,a6,g J Q,g D G,u7,d O S,h K B]), ([P J K Q,P E F L,P L M R,P M O S,P Q S T,P L M Q,N G J Q,P D G J,P F I L,P B G J,P R S T,P E J K],[a6,b7,a4,a5,a0,a1,a7,i Q A,w8,a S F,e R J,g T A,h R B,e R F,b0,i J A,d M O,a S E,a Q E,y7,e F B,e R I,h G R,d O I,e O Q,i S E,c A O,c L K,i9,c E T,a B K,i S F,e M S,d L K,d B R,i K M,i A E,g5,c F B,i A B,c F A,e O E,i S G,c M L,h4,f2,f O B,y1,f B R,m8]),
  ([P E F I,P L M R,N G J K,P L M Q,P M O S,P Q S T,P F I L,P R S T],[a8,a6,a2,a3,a5,a0,a1,a7,a Q R,l9,w8,j8,b6,c F R,c M E,e5,a Q D,g9,f3,i J A,h8,b F G,c5,b A R,e O O,b F L,d E J,e M M,i S I,h Q G,g7,h Q J,d F R,g1,e0,e R L,i F M,g D D,d M Q]), ([P F G L,N A K L,N G J K,P L M R,P M O S,P Q S T,P L M Q,N G J Q,P F I L,P R S T],[a6,a4,a2,a0,i3,w8,i S J,c F R,c M E,b0,f3,a Q B,a Q M,l6,a Q K,i S I,f G M,g7,j0]),
  ([P E F L,N E G L,N D F I,N B E G,P E J R,P B D E,P M Q R,P L M Q,P L M R,P M O S,P Q S T,P D G J,P F I L,P B G J,P R S T,P J K Q],[a6,a3,a1,q2,e Q Q,f M E,d T D,c A Q,h7,h8,a E G,f M B,i F R,h1,d S Q,d I I,i S I,e8]), ([N D F G,N K Q S,P M O S,P K Q R,N F G M],[a8,a6,a4,a3,c K K,d D O,c G L,i A E,b I J,e M S,e M G,c K B,l0]),
  ([P M Q R,P M O S,P Q S T,P L M Q,P L M R,P F I L,P R S T,N G J K],[a6,b7,a4,a2,a3,a5,a0,a1,a7,f A L,w8,i S J,j8,c F R,c M E,c Q A,d T O,e S S,i I S,b0,f3,a J I,i8,v5,h8,q8,a J G,i F R,e M M,i S K,e0,h M L,e L A,e R A,h Q J,h T F,h T J,b E J,b A D,d M L,e E J,e M R,h E K,e O J,b A I,a K D,m3,t9,i I J,c J M,d K I,i S M,d S G,i S L,t6,e B R,g M T,a D K,h1,a D E,d I I,n2,b T A,h L Q,g G O,n3,h L R,g5,h T Q]), ([P E J K,N E G L,P Q S T,P K Q R,P D G J,N D F I,P B D E,N M Q R,P M O S,P D F G,P J K Q],[b7,a3,a5,a7,a S F,b I T,y7,e A I,e F B,e K S,e R I,e R J,e R F,b I R,a J R,u2,i K M,h Q E,e K G,m3,h1,g5,y5,h T Q,i A B,c D B,h L R,g O B,n2]),
  ([P A B D,N K Q S,P B D E,P K Q R,P J K Q,N M Q R,P M O S,P F L O,P E F K,P D E J],[a7,d I I,d I K,h E Q,h Q A,g5,i K M,d T I,h K Q,f D T,c J K]), ([P Q R T,P B D F,P I O Q,P D F G,P F I O,P K Q R,P J K Q],[a3,e I D,e B T,f L E,y8,h M I])
]
private def rsT6 : List (List Lit × List Cid) := [
  ([N K Q S,P B E J,P R S T,P E F K,P K Q R,P G L O,P F L O,N M Q R,P M O S,P I O Q,P D F G,P F I O,P J K Q,N D F I,P B D E,P D E J],[a6,a4,a3,a7,e F B,i S R,v3,h1,e5,e B R,i S S,u9,i K M,g5,h Q A,i A A,h E Q,d O D]), ([P B D F,P K Q S,P F I M,P I M Q,P Q S T,P D F G,N B J K],[a3,f L E,e B T,h M G,i E E]),
  ([N E F L,P D F G,P Q S T,P B D E,N D F I,P F I M,P L M Q,P J K Q,P R S T,N M Q R,P M O S,P F I O,P D G J],[a6,b7,a4,a2,a3,a5,a0,a1,a7,i Q A,w8,a L R,f A E,c I A,g B T,t1,b0,g9,d D A,d F R,f3,i J A,g D A,b O E,a Q L,b I T,b B E,b M T,i S Q,b I R,q8,i R M,u8,e8,w9,z8,h A D,b A J,i S T,d T J,e I E,f G A,i T A,b S R,h1,d I K,f D T,h K R,g G R]), ([P K Q S,P D F M,P F M Q,P B D E,P A B D,N E J T,P Q S T,P J K Q],[h K R,d T J,g G Q,f D T]),
  ([N B D F,N E G L,P K Q R,P J K Q,N M Q R,P M O S,P F M Q,P Q S T,P B D E,P D E J,N F M O,N D F I],[a6,a4,a3,a5,a E M,c B S,h1,a J K,e S L,b B F,d I I,d I K,g2,j8,c E A,i T D,d I B,l0,i S R,m3,c I I,h E S,i A B,c T T,i K M,d T I,h K Q,f D T,c J K]), ([P D F G,N M Q R,P M O S,P J K Q,P Q S T,P F I O,P B D E,N D F I,P L M Q,P L M R,P D G J,P F I L,P B G J,P R S T,P F I M],[a6,a4,a2,a3,a5,a0,a1,i Q A,w8,i T B,b I J,t1,b0,b L S,d A B,f3,i J A,e K F,c Q A,b I T,l0,b I R,e K G,i S I,e8,l6,z8,e0,h A E,h A F,h A J,h7,g6,i T E,f M B,f O A,i S S,d L K,e I E,i K M,f B K,c T T,c I I,m3,e E O,i A B]),
  ([N K Q S,N M Q R,P M O S,P A G J,P J K Q,P L M R,P Q S T,P L M Q,P D G J,P F I L,P B G J,P R S T,N D F G],[a8,a6,a4,a3,a5,a0,a7,i Q A,w8,b I J,b0,b L K,d B R,i J A,e M G,i7,i S M,l0,b I R,h A B,c K B,e M M,z8,e M S,e8,y7,e R I,i S I,a D L,i K M,a Q J,g5,b T J,i A B]), ([N I L M,P L M Q,P Q S T,P R S T,N G J K],[a6,b7,a4,a0,a1,a7,l9,w8,c A R,c F R,c M E,f A E,b0,w9,d9,v0,g9,b O E,c5,h2,i S J,i S O,a J I,i8,c G Q,v5,d B R,d F R,a J G,h Q G,i T F,i T G,b J B,d T J,e R J,i I J,b J A,f G A,b T M,e8,b S R,d R R,d O E,g I I,h A B,h E O,c K K,i B J]),
  ([P L M Q,N G J K,P Q S T,P R S T],[a4,a2,a3,a5,a0,a1,a7,l9,i T I,b0,g9,b8,b O M,c9,h R A,b O L,e M M,u4,z7]), ([N I L M,N D I O,P B D E,P D E J,P G M Q,P Q S T,N B J K,N L M Q],[a6,a4,a3,a0,c O A,d E T,b0,f O D,i E G,b Q R,h K L,d I K]),
  ([N F G M,N B E G,N I M Q,P Q S T,N D F G,N G J K,P B D E,P D E J,N B J K,N L M Q,P I O Q,N E J R,P M Q R,P F I O],[a4,a5,a0,a7,c K L,y9,f L D,b G T,a J D,c G L,h4,v6,b F A,e2,a J F,h E O,c I Q,g I J,i T K,g E D,g S A,c D J,e T M,f Q E,c O G]), ([N D F G,P M O S,P R S T,N E J R,N E J K,N I M Q,P Q S T,N G J K,N B J K,N A J K],[a6,a4,a2,a5,a0,a1,a7,m4,i T J,j8,e8,a J D,h4,f2,b0,b2,d F R,f3,l0,x9,y0,l6,e2,c I I,c K B,e5,q9,f L G,v5,t9,f E D,i T L,e O J,g R R,e T K,e T M,g5,i B A]),
  ([P F G M,P B D E,P I O Q,N E G I,N D J Q,N A J K,P M O S,P Q S T,N B J K,P D F G,N D J K,N B K M,N E J Q,N G K M],[a4,a2,a5,a1,g K G,g F I,a I R,f R I,g D T,b2,e T K,a Q O,e2,h A Q,f R B,e T M,g E I,j0,f D T,i A S,h1,c T E,g K I]), ([P F I O,P B D E,P D E J,P D F G,N D J K,P Q S T,N L M Q,N G J K,N F G M,P I O Q,N D J Q],[a4,a3,a7,h M M,g K I,c G L,v3,i O G,d E T,i E G,e B T,h K L,h1,d I K]),
  ([P B D E,P M O S,N E J R,N G K M,P R S T,P Q S T,N G J R,N G J K,N E J K,N D J K,N D J Q,N A J K,N B J K,N B K M,N E J Q],[a6,a4,a2,a5,a0,a1,a7,l9,w8,i T J,e8,b2,g9,b8,f3,d G L,e2,c5,g R I,h T B,i T M,i T O,i T Q,v5,e5,x9,d9,c9,e T M,c R T,c S S,v6,g R L,g E A,f E F]), ([N B D E,N A J K,P A D E,N G K M,P F O Q,N I K Q,N E J K],[a6,a4,a0,a1,a7,f F S,i8,b8,z0,e5,g R I,a R R,d9,c B G,a R S,f E F,g R O])
]
private def rsT7 : List (List Lit × List Cid) := [
  ([P J K Q,P K Q S,P R S T,P Q S T,N G J K],[a6,a4,a2,a3,a5,a0,a1,a7,b J B,d T J,e I E,e L E,e R J,i I F,i I J,i I O,i Q A,w8,j8,b0,b2,b8,b J A,b R O,b S S,b T M,e8,d A D,d D A,l0,e M O,e M R,d M A,d Q O,d R R,d O E,d O F,b B L,h R D,f T J,h A D,e T A,i T S,i T R,b M E,v0,b M D,c O D,c S K,w2,i O G,c K Q,g E R,b E T,h I I]), ([P D E J,P E G I,P M Q S,P Q S T,P E J K,P B D E,P A D E],[a8,a2,a5,a0,a1,e A L,f D E,b2,i F G,i G T,d M F,c R F,f R F,g T M]),
  ([P A B D,N D E L,N G I O,P E I Q,P Q S T,P L Q S,P D G M,N A K M,P B D E,P D E K],[a0,f I D,d I Q,c B T,h L A,h L J,c R F,g I A]), ([P D F I,N D J L,P F O Q,P L Q R,P A D E,P K R T,N A B D,N D E J,P F I L,N E K L,N B K L],[w4,u3,f O R,d O M,b Q O,h G I,g J E]),
  ([N A B D,N D E J,P Q S T,P M Q S,P D F G,N B E G,N F I O,P F O Q,P L Q R,P A D E,P F I L,P A F G],[a8,a6,b7,a2,a3,a5,a1,b6,e8,f B E,b2,c1,e2,d T S,e I K,e S E,i K B,a I T,f R K,v2,j A D,h1,b S J,u2,f A Q,d K M,f I G,i G T,d4]), ([N D E J,P B D E,P Q S T,N G I O,N G M O,N I L M,P D G J,P L Q R,P A D E,P M Q S,P F O Q],[a8,a6,b7,a2,a3,a5,a0,a1,a7,a J R,b6,c A S,d B Q,y6,m1,g1,d9,g9,j0,c1,e2,j6,a E F,c5,d T S,e I K,e S E,a E L,f J A,f R M,v2,j A E,u1,f G G,c B Q,w4,u3,f I S,d I M,d I Q,a D O,y5,h G I,h L B,c D G,c T K,i F J,j A B,o1]),
  ([P B D E,P M Q S,N G J K,N Q R S,P Q S T,P A D E,N G I O,N G M O,N I L M,P L Q R],[a8,a6,a4,a2,a5,a0,a1,c M E,d A D,d B Q,y6,d9,j A F,e2,j6,d T S,v5,f I M,e5,d M Q,d M S,j A A,i F G,i G T,c O S,g T K,h R J,c T F]), ([N J K Q,N G J K,P A D E,P Q S T,N Q R S,N L M Q],[a6,a4,a2,a3,a5,a0,a1,a7,d A D,f3,v7,d G S,b8,g7,b K L,h Q L,i F L,h Q F,y6,m6,c9,d F J,j6,d9,d E T,v5,d T S,j A G,e5,j7,f K L,d M S,f I M,i G T,g T L]),
  ([N B D E,N E J K,N G K M,P F O Q,P A D E,N G J K,P K Q R],[a6,b7,a4,a2,a5,a0,a1,a7,c Q A,b E B,i8,b2,b8,e5,b B L,g R I,d9,c B G,c9,d M L,d T E,h S T,i T S]), ([P M O S,P J K M,P R S T,P Q S T,N G J K,N E J Q,P A D J,N E J K],[a6,a2,a5,a1,l9,w8,c A R,e8,d Q G,d T F,e I A,i G F,i G I,b2,d A D,i J A,b R O,d Q O,d T A,d O D,d T B,d M A,h R D,f T J,j A J,i T R]),
  ([P I L M,P D E J,N G J K,P R S T,P Q S T],[a6,a4,a2,a3,a5,a0,a1,a7,l9,w8,i T J,b0,b2,b8,d A D,d D A,a B T,d G L,j A I,e2,c9,d M O,i T T,b L A,d Q G,d T E,e T M,i F Q,b K T,b M O,z8,e M M,h A D,h A Q,j A K,h R D,b M D,j A J,c O D,d6,c S K,g E O,g R O,w2,d O I,f E F,i O G,g E D,c K Q,h I D,b E T]), ([N I L M,N K Q S,N L M Q],[a5,a1,d E T,v0,c4,b K R]),
  ([N G J K,P Q S T,P R S T],[a6,a2,a5,a0,a1,a7,l9,w8,i T J,b2,b8,j A I,i T T,j A M,c9,j A L,g8,e8]), ([N D I L,N D F G,P M Q R,P G J K,N M Q S,P R S T,N L Q S],[a8,a4,a3,a5,a0,a7,c O F,e S K,h4,b0,g1,a O J,b S Q,c O D,b F K,y1,d R D,q0,w1,d E F,a D F,i7,i E O,i E Q,i G S,c O G,q1,f G S,c O J,i A S,i2,e O J,a M I,f I A,c L T,f D S,z1,d S F]),
  ([N D F G,N M Q S,P M Q R,P I L M,N D E J,P G J K,P R S T],[a8,a4,a3,a5,a0,b A A,e S K,e3,b0,a T T,b F K,h6,q0,e M D,d E F,i7,i E S,e Q G,b M M,j A Q,g E G,g E T,h G J,f D R,d S F]), ([P M Q S,P I L M,P I O Q,N D E G,N J K T,P Q S T],[a4,a2,a3,a5,a0,a1,a7,i G T,b0,b2,b8,e2,e S E,i5,g S K,t3,j0])
]
private def rsT8 : List (List Lit × List Cid) := [
  ([N D I L,N M Q S,N D E G,P M Q R,P I L M,P R S T,P G J K],[a8,a4,a3,a5,a0,a7,b A A,e S K,b0,a O J,b S Q,c O D,b8,b F K,q0,e M D,w1,e T B,d E F,i7,i E Q,i E S,d G O,i G S,e O B,c S S,b M M,i R D,c O F,j A Q,h T I,d Q A,i6,q1,a D D,d O G,d O L,c O J,g E A,g S K,h G B,j0,i A S]), ([P D F G,P I L M,P R S T,P Q S T],[a8,a4,a2,a3,a5,a0,a7,l9,w8,j A O,y4,b0,b8,f3,e B O,t1,e K A,e K B,e K D,i6,g2,g R D,d D O,i4,i7,i E S,a D A,d O G,d M K,d G L,d O L,d3,i1,i5,g S K,j A S,c B G,j0,b M M,d B E,j A T,g O T,h G J,i G S,g E D,g E G,h G B,o7,i A S,h1,g F L,g L B,c S K,c S O,c T E,g O R,q1]),
  ([P I L M,P Q S T,P R S T],[a8,a4,a2,a3,a5,a0,a7,l9,w8,j A O,j B A,b0,d D A,f3,e S K,a J D,f2,c J S,j4,q0,e M D,w1,g R D,b F K,y0,b B O,b F M,i4,i7,d D T,j A S,d E J,d G L,d E F,j A R,j A T,i G S,a K M,d M T,z8,f D E,g E R,d O O,g S D,h A D,x0,e O J,h J A,q9,c K Q,g B D,n4,i B A,c K S,g5,h E O,i D S]), ([N E K R,N D F G,P I M Q,P D I L,P G J K,N Q R S,P M O S,P G M Q],[a4,a2,a3,a5,a0,a1,a7,d G R,i J A,h4,b0,g9,a T I,h6,e E G,f4,h A T,g2,h B D,c K K,t9,b E G,i B J,d K G,h B O,h F I,f M D,g I I,x1]),
  ([N D F G,P I M Q,P G J K,N F K Q,P D I L,N F J L,P R S T,N Q R S,P M O S,P G M Q],[a8,a4,a3,a0,a1,a7,j B D,b A A,h O A,h4,f2,b0,g9,a T T,b F M,y1,q0,d E J,i7,e M M,d S F,e F S,x2,i9,f D Q,f M T,x1,g I O,g I T,f D M,l3,m8]), ([N D F I,N G J R,P A D E,P L M Q,N J K Q,N M Q R,P M O S,P R S T,P J Q R,P D F G,P I M Q,P E J K,P B D E,P D E K,N B D F,N A D F],[a8,a6,a1,a7,h1,a D D,b6,g9,o7,d I L,d I Q,c1,b S R,h B R,g G L,g D D,a T A,h L F,e0,h L I,i K M,i Q K,g5,i A A]),
  ([N M Q S,P Q S T,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,l9,w8,j A O,j B B,b6,b0,g9,f3,w9,d9,v0,d E T,c1,h6,j4,q0,w1,g R A,g R D,c5,i J A,b J G,g2,e Q B,b F M,d D O,i7,i F M,i G Q,d M K,d E J,e Q M,d B R,d F R,j B E,d Q A,e B O,i6,a D A,d O I,d O L,d3,h B K,v4,c B G,j0,j B F,g D B,g L A,g L B,d F J,h G A,i G O,i A L,i K M,c T E]), ([P Q S T,P R S T],[a8,b7,a4,a2,a3,a5,a0,a1,l9,w8,j A O,j B B,j B G,b0,b2,d A D,f3,d G E,f A E,h6,w1,e2,e M L,b G G,g2,i F G,i G T,d T S,e S E,d F J,d M K,c R F,b J L,i5,b D M,c M I,t3,m6,j0,g T M,f I M,f K L,j A F]),
  ([P A D E,N I L M,P R S T,N B D E,P G J K],[a8,a6,a4,a2,a3,a5,a0,a1,a7,f5,b6,y0,c A T,i8,c B B,j7,e S K,d9,e9,g9,d8,c1,f2,q0,g2,d D J,c5,j1,v8,d2,i J I,i6,d M K,d O I,c B G,h B E,h B K,h B L,d F R,m6,i F M,d L J,g T R,t4,f L J,d O Q,f I O,h2,d T T]), ([N D E G,P E L M,N I L M,P R S T,N B D E,P G J K],[a8,a6,a4,a2,a3,a5,a0,a1,f5,b Q G,c B G,c B I,j B J,b6,y0,c A T,i8,j7,e S K,d9,d E M,e9,d8,c1,f2,q0,w1,d D J,b O O,j1,v8,d D B,d2,i J I,i6,i7,w6,n5,e J Q,c R G,a T I,h B A,h B B,h B E,h B L,c S D,d F J,m1,m6,f B J,e1,d L J,d Q R,i1,t4,g F Q,f L J,g T I,h D K,g O K,g O S,i G R,h2,f L Q,h I F,d T T,i I A,f I E,u5]),
  ([N G I O,P D E J,P L Q R,P R S T,P E F O,N I L M,P A B D,P E L M,N F I O,P D E G,P G J K,N B D G],[a8,a6,a4,a2,a3,a5,a0,a1,a7,f5,c B T,b6,u7,a J D,e S K,m1,m6,c Q S,w9,d E M,d7,d8,a J M,c1,e K A,e K D,d D J,e1,f K R,a M S,v8,a K J,i7,w6,g4,d Q R,d J S,c R G,g D R,g F Q,g O K,g O O,c E D,g T I,h2,g T D,g O S,d T T,i I A,f L L,g M Q,f I E]), ([N L M Q,N I L M,P R S T,P G J K,N B D E],[a8,a4,a2,a3,a5,a0,a1,b G G,c S G,j A M,f5,y0,h3,c A T,i8,c B E,j7,d E M,f9,e S M,d8,f2,q0,w1,f A J,g0,b O O,v8,d F K,d2,o0,i6,i7,n5,g T R,t0,e J K,e J Q,j B K,h0,i5,a T I,v4,a J R,h B E,c T B,c T E,j B L,h Q T,h R R,h T S,x8,i I A,e J I,h2,h E R,c A Q,c F L,a E I,a I E,e1,d L J,i1,t4,g O K,f L J]),
  ([N I L M,P G J K,P R S T,N B D E],[a8,a6,a4,a3,a5,a0,a1,a7,f5,j B M,b6,y0,h3,c A T,i8,d9,e9,g9,d8,c1,f2,j4,q0,w1,c5,j1,i J I,b J G,o0,i6,b F M,i7,i F M,i G L,t0,d E J,e J Q,d F R,i K O,b O I,h0,b J K,a T I,h2,i G R,h B D,m0,c F F,c S T,o8,n1,i A O,e1,h F F,i1,e0,g O M]), ([P G J K,N B D E,P R S T],[a8,a4,a2,a3,a5,a0,a1,a7,f5,j B O,y0,h3,c A T,i8,c B E,j7,b2,b8,d8,f2,j4,q0,w1,b O O,j1,v8,i K S,o0,i6,i4,i7,i E M,n5,j9,t0,e J K,d G L,e J Q,h0,i5,g S I,g S K,h F Q,v3,c A I,c F E,c B G,c T B,c T E,o8,a G S,e1,d L J,d Q R,i1,b R M,g G B,c B T,h R R,i I A,c T R,i B E,f Q B,g O J,g O Q,g T E]),
  ([P I L M,N B D E,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j B B,j B Q,u7,y0,h3,i8,j7,b2,b G D,b8,d8,c A R,b F T,f2,c5,c9,b O O,j1,v8,i K S,d T E,e L B,g8,n5,d E L,u4,c D M,g D O,e5,g R I,g5,d F Q,b K O,z7,i R M,v3,c F E,c B G,i I T,i G I,e T O,e K G,d G L,b A T,c T E,d J O,d T B,h R D,c8,h T A,h T B,j A J,c T R,g T F,g F E,f E A,c B T,i B E,g O F,g T E,g O I,f O T,f Q B,c E I,b R M,g D K,f A T]), ([P B F I,P M R S,P R S T,P L Q R,P E L M,N B D E],[a8,a6,b7,a4,a2,a5,a0,a1,f5,e S J,j B Q,j B R,b6,c S E,d D F,d D G,h3,i8,j7,b2,d8,b M I,d9,f9,v0,i E R,c1,f K M,f A I,b K K,b O O,v8,d2,f L J,f O I,e5,l8,b K R,b F S,n5,a L K,z6,e I R,d T T,e L Q,i K D,b L E,d E J,e J R,g F G,g7,f I O,a O O,g F Q,e J B,a T M,y6,f L S,g T I,h R Q,h D D,c S D,d J S,b J K,g T E,g O S,i R I,f L Q,j5,d J M,f I E,i G R,i I A,h I F,u5])
]
private def rsT9 : List (List Lit × List Cid) := [
  ([N L M R,N B D E,P R S T],[a6,b7,a4,a2,a3,a5,a0,a1,f5,j B Q,j B R,i8,j7,d8,b G K,d9,f9,v0,e9,h2,j1,v8,d2,i K S,b G J,e5,l8,b K R,i J I,i K O,d T T,e L Q,e S F,b L E,b I A,b M J,a E L,c B L,e R K,b G F,g T R,e J Q,b I T,d F J,a T I,g7,h R M,j B S,h B E,m6,g T D,a I I,t4,f K L,c F O,f G K,e0,g F O,f A R,d M S,f I M,i I A,h D M]), ([P K R S,N B F I,P R S T,N B D E],[a8,a6,b7,a4,a2,a0,a1,a7,f5,j B Q,j B T,b6,i8,c B D,j7,a G R,g9,c F E,d8,c1,e Q J,c F Q,e5,j1,v8,d2,i J K,e R K,b I T,h R K,h Q G,g7,e0,d F R,y6,m6,o2,i F M,j6,f L I,g T R,t4,g O K,f D J,i1]),
  ([N G I O,P J K R,P F O Q,P L M R,N G J K,N I L M,N Q R S,N B F I,N B D E],[a6,a4,a3,a0,a1,c F D,j8,c F R,y0,i8,y6,m6,c Q S,h8,a E Q,e5,j6,f K L,t4,d M Q,a B E,t7,f A R,d K K,t8,a G G,g D Q,c E D]), ([P J K Q,N B D E,P R S T],[a6,a4,a3,a5,a0,a1,f5,j B R,i8,c B B,d8,d9,e9,e5,i J I,i J L,e F B,e I R,e O Q,h K F,a E T,f K L,c F J,c D M,i9,g O D,f B I,d O T]),
  ([N B F I,N B D E,P R S T],[a2,f5,j B Q,j B R,j B T,j D A,j D D,d8,d A S,j1,v8,d2,j D B,g7]), ([P J K R,P L Q S,P J L Q,P A B D,P R S T,P B F I,P F I L,P E J K,P B E J,P D J K],[g A K,d J K,d K E,f L Q,g Q T]),
  ([N B D E,P R S T],[a8,a6,a4,a2,a0,a1,a7,f5,j B Q,j B R,j B T,j D D,j D E,b6,c S E,h3,i8,j7,g9,b8,d8,d9,c1,f K M,c5,h Q F,j1,v8,d2,f L J,e5,e J F,h Q G,d F L,g7,a K M,f M K,g T I,d F R,m1,a K L,j D F,d A S,h R K,i F M,e0,g T R,g O K,a Q A,i1,a O T,f D I,d K E,f E L,g A L]), ([P A B K,N A B D,N L M Q,P L M R,P B D L,P D F G,P F G L,P K R S,P R S T],[b7,a2,x0,f5,d M E,g B G,d8,f O Q,v8,b Q O,g J I]),
  ([P L M R,N G J K,P R S T,N J K R,P E J K,P B E J],[a6,a4,a2,a0,a1,a7,j A O,q3,d A S,h R K,j8,g9,d8,i J M,e0,h8,c5,j1,v8,d2,e F D,e F J,h Q G,g7,d F R,m1,g1,i F M,g D D,o7,f E J,j D I,f D E,b S A,f E S,g T R,e B J]), ([N A B K,P M R S,P G O R,P R S T,P E J K,N E J L,P F I L,N F I O,N G L Q,P D F G,P A F G,P B E K],[a8,b7,a4,a2,a3,a5,a1,q3,a G L,v5,f D G,b2,a B M,z6,f B L,d A L,b S J,e I L,w4,a I T,e A L,f R F,f E Q,w6,i I A,c A M,h D L]),
  ([P D E J,P F I L,N D E O,P E F I,P J Q R,P M R S,P R S T,P E J K],[a8,b7,a2,a5,f5,q3,e I Q,d8,o7,e A L,d D J,v8,w6,i I A,e I L,b J Q,a I T,f R F,g T L,h D L,a J L,c L J,b Q O,f O R]), ([N G J K,P B E J,P R S T,P E J K,N J K R],[a6,b7,a4,a2,a5,a0,a1,a7,j A O,q3,a G M,b1,d A S,j D J,j8,e F A,b0,b8,d8,e F S,i J M,h8,d A L,c9,j1,c Q R,d D B,d2,i J K,i K S,e F D,d9,h2,a T I,b D I,h Q F,g7,d T T,e I L,h B A,d B F,d F J,m1,g1,a I T,f R Q,j6,c S B,h R M,v5,j D K,x0,a J B,f T L,j D L,a J R,w4,j0,b S J,f O S,f A Q,d K M,f I G,i I A,c J I]),
  ([P A B K,P F I L,N E K M,P R S T,N J K R,P G J K,P B F I,N D E J,N E K R,P B E J],[a8,a6,a4,a2,a3,a5,a0,a1,a7,f5,a I G,i7,b6,a G S,b0,b2,b8,d8,x0,c1,e G G,i5,d M F,d2,i J K,f R Q,f R S,a J B,c J E,w4,g D F,g A D,i G R,a F M,b S J,c L F,c L G,a F R,d Q A,g1,h R R,i A Q,i I A,g B E,h2,h9,g B L,h7]), ([P F I L,N D E J,P G J K,P B E K,N J K R,P B F I,P R S T,P B E J],[a8,a6,a4,a2,a3,a5,a0,a1,f5,i7,b6,a G S,b0,b2,d8,e F S,c1,e G D,e G G,e E G,e F O,j1,d2,i J K,v4,e G I,b F M,f M A,i5,j D O,a T I,d E J,a B J,f D G,t9,o8,m1,g S I,h B E,h Q M,t3,c A L,b J K,b J Q,h T S,i G R,i I A,e F L,i A Q,h2,h E M,h E R,a E I,c A Q]),
  ([N D E J,P B E J,P R S T,P G J K,N G K R,P B E K,N J K R,P B F I],[a8,a4,a2,a3,a5,a0,a1,a7,f5,j D Q,i7,a G S,b0,b2,b8,d8,v3,c A I,x9,d9,e G D,e G G,h6,e F O,j1,d2,i K S,b A T,o8,h4,h T G,b F M,g2,i5,g S K,c T B,f D G,d Q A,d E J,a J T,x0,b S K,j0,g B J,t3,h R R,a S T,i I A,g E E,c T R]), ([N F I L,P D E J,P R S T,N G J R,N A B D,P K R S,P G J K,N A B F,N G K R,N E K M,N D K M,N G J Q],[a8,a6,a4,a2,a3,a0,a1,a7,f5,q3,b D J,b D G,u7,a J K,i9,b0,d9,v3,c A I,x9,b8,c S J,d8,g2,e G G,i5,i4,i E M,b A T,o8,h4,g G B,g S K,f A G,b O O,j1,v8,e A B,d G M,b R M,f D G,e B O,m8,c T B,n5,j0,x0,b Q O,c T E,h R R,g B D,g G J,i B G,i I A,g B I,c T R,i B E,f Q G,g B F,v6,g J D])
]
private def rsT10 : List (List Lit × List Cid) := [
  ([N F G L,N F I O,N D E G,P F I L,P G J K,N E K R,P L M R,P D F L],[a3,a1,a M G,e0,d Q A,m7,b S J,g D B]), ([P A B K,N J K S,P K R S,P R S T,N E K R,P F I L,P G J K,P D E J,P J Q R,P E J K,P B F I],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b J E,x0,f5,q3,a I G,b6,a J K,a G S,b0,b2,g9,b I S,d8,o7,e A L,e A Q,c1,g2,d R D,d M F,c5,a J B,b O O,j1,c Q R,d2,e A B,f R F,f R S,n5,f T L,g A D,b T E,c T E,j D L,c Q M,h2,b J I,g B L,i G R,h7,j D T,g B K,i A Q,m1,j0,g1,f E J,h A G,j D I,d F R,i F M]),
  ([P B E J,P E J K,P R S T,P B F I,N J K R],[a8,a4,a2,a3,a5,a0,a1,a G M,f5,q3,j D M,i7,a G S,b0,b2,d8,a F D,b A A,e F S,d L J,e G D,e G F,h6,e F O,j1,d2,i J K,e E B,e G L,v4,b F M,g2,a T I,j D R,d E J,e A B,h A R,o7,e A Q,j D S,j E A,f D E,f D G,b S B,m1,h A I]), ([N A B D,N B K M,P F O Q,N D E J,P F I L,P K R T,P D F I,N E K L,P L Q R,P A F G],[a8,a6,b7,a3,a1,b6,a I T,f B E,f B J,c1,j A D,f R K]),
  ([P G J K,P F I L,P R S T,P K R T,P E J L,P E F I,P K R S,P B F G],[a8,a6,a2,a3,a5,a0,a1,a7,f5,j B Q,b6,u7,e G B,e G D,e G G,x2,a Q D,b2,d7,d8,c1,d D J,g0,w6,e F S,e F O,e F M,j1,v8,d2,i K S,a S Q,e A M,e G I,c R G,a T I,h G F,i5,g S I,h B B,h B E,h B S,h2,d F J,c T B,c M G,d T T,e I L,e R S,h R R,m1,g1,d Q A,i6,b S J,j E D,d I Q,h0,f I B,h L K,c B T,g L R]), ([P M R S,P A B D,P R S T,P E J L,N I L M,N G I O,P F I L,P D F I,P D G J],[a8,a6,b7,a5,a0,a1,q3,b6,f9,c1,l8,d T T,e S F,f I B,f I S,v2,y5,u3,c B T,d I Q,h L B,h L K,i F K,g L R,c R G]),
  ([P A B D,P F I L,P B F I,P K R S,P R S T,P E J L,N I L M,N G I O,P D F I,P D G J],[a8,a6,a1,q3,j E F,b6,w2,h2,c1,h G F,d S F,h L S,f D O,n2,f L Q,g O E]), ([P L M R,P D L M,P A B E,P R S T,N A B D,N J K R,N G J K,P E J L],[a6,a2,a0,a1,f5,d A S,h R K,j8,d8,e0,h8,d2,i J K,h G F,b I T,a T K,g7,a T J,m1,d L I,f E J,g A Q]),
  ([P F I L,N B E J,N J K R,P B F I,P R S T],[a8,a6,a2,a3,a5,a0,a1,a7,f M K,f5,q3,c G A,i7,d D S,b6,f O I,a G S,b2,g9,b8,d8,a G K,c1,z6,c5,j1,v8,d2,i J K,a G E,a S Q,e A M,d D J,b I T,j E E,a S O,c M E,c9,h Q F,h Q G,g7,d F J,d F R,y6,m1,g1,e R L,j6,f B G,u2,c B Q,j E G,b Q O,g J I,j E I,h2,e I L,e S F,j E D,a T B]), ([P E J K,N J K R,P R S T,P B F I],[a8,a2,a3,a5,a0,a1,a7,f5,j E B,c G A,i7,a G S,b2,b8,d8,j E J,a I F,g8,j1,d2,i J K,i K S,v3,c A I,d9,a I A,b I T,b A T,c T B,o8,c9,i E M,a G G,i4,d L J,d S O,f D G,f D S,d G L,b R M,d M F,d S A,d S F,f R R,g S K,c E D,t3,h R R,h G J,i I A,f Q J,c T R]),
  ([N J K R,P B F I,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,f5,j E K,i7,b0,b2,b8,d8,g R D,e2,d D B,d2,i J K,b I T,h D I,b I O,g7,h B A,c9,j6,d9,v5,e5]), ([N E J L,P D F G,P E G L,P L M R,P J K R,N F I O,P B F I,P F I L,N D E J],[a6,a1,f M K,g D D,w4,e8,e0,b S J,d K K,e E T,f A Q]),
  ([N A B D,P E J L,P R S T,P J K R,P D J K,P K Q S,P L M R,N B D F,P A F G],[a8,a6,a2,a3,a0,a1,a7,f5,b Q O,b6,d S L,f B E,b8,d8,c1,e D Q,n6,v8,e E A,e F J,h Q F,g J E,f B G,d F L,d L I,h K G]), ([N G I O,P F I L,P B F I,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,f5,q3,j E L,b6,u7,f O I,a G S,y6,m1,g1,b2,b B R,b8,d8,c1,l4,e G E,j6,z6,b A J,b O O,c M E,v5,d A M,c9,n5,e5,b L E,e9,c T T,a S J,e A J,h2,i J L,a S I,a J R,m3,j E M,d R O,e F J,f D B,u2,b S J,w2,j E O,d I M,d J K,u3,f L Q,w7,g O E,x3]),
  ([P E J L,P F I L,P J K Q,P B E R,P R S T,P K Q S,P L M R],[a6,a4,a3,a0,j D D,a S B,b0,e F D,h K F,i O S,h6,d L I,e B M,b L M,e O R,a A R,g O D,c L K,w2,f B F,h1,e3,u2]), ([P F I L,P B F I,P R S T],[a6,b7,a4,a2,a3,a5,a0,a1,a7,f5,j E L,j E Q,f O I,a G S,b0,b2,b8,d8,l4,e G E,z6,b O O,j1,d2,c Q A,d A M,c9,h Q E,n5,g7,b L E,v0,e9,g5,h2,i J A,i J L,d L K,g A S,f B M,j E R,f M K,a B G,e F B,l6,e5,g R I,e0,t9,u9,b T E,b R E,g R T,f B K,c I I,m3,e E O,i A G,h M I,e E K])
]
private def rsT11 : List (List Lit × List Cid) := [
  ([N A B E,P F L M,N D E G,N B J R,P G M R,N F L O,N E G I,P D F I,N B E I],[b R E,f A S,g B B,b S K,g E B]), ([P B F I,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,f5,q3,j E L,j E S,u7,d D G,a G S,b2,g9,b8,d8,v3,c A I,x9,d9,c S J,c S L,b F T,e G E,b O O,j1,v8,i K S,b A T,b B B,o8,h4,b K J,i J G,b G A,c9,n5,u4,c I A,b K O,b I R,d T E,z6,e L B,g8,c T E,d A A,i R M,e T O,d S Q,b R O,g D O,b T M,e8,g R I,i G I,d G L,h R D,e A Q,h5,d R S,d S R,h A Q,h T A,c T R,g R M,g R Q,f L A,f L B,j0,c I Q,i B E,f O F,j E T,f E D,f K K,c8,g E B,g E K,v6,f D T,b Q O,m8,g J D,g B A]),
  ([P J K R,P D J K,N L M R,P R S T],[a4,a2,a3,a5,a0,a1,a7,e L F,b0,b2,b8,q0,e L B,d A M,c9,b L E,h2]), ([N G J K,P D F I,P R S T,N L M R],[a8,a6,a2,a3,a5,a0,a1,a7,j A O,q3,j F A,j8,d A G,b2,b8,d8,a F L,a G R,c F E,l0,h8,b F T,b O O,j1,d2,i K S,a E S,w2,b B L,n5,d E L,a J G,e L B,j F B,g5,b K O,e5,c9,h R E,i I T,h2,b G B,b I T,d T T,b F L,g7,d E J,y6,m6,f S B,j6,j D L,t4,w4,f D A,f I S]),
  ([P D F I,N L M R,P R S T],[a8,a4,a2,a3,a5,a0,a7,f5,j B T,j F A,j F D,h4,b0,d8,a F L,c F E,t1,e K D,i6,d2,a E S,g0,w6,e A T,a J G,e B A,c F I,i5,g S I,h B E,h2,b B D,t4,i I A,d L J,h R R,m6]), ([N G I O,P G J K,N D F I],[a3,a0,y6,g1,j6,d Q A,b S J]),
  ([P E K M,P I L M,P D L M,P G J K,P J M Q,P M Q R],[a4,a2,a3,a5,a0,a7,q4,b A A,b0,d S B,e F Q,e J L,a T T,h6,f D S,x2,i6,e Q G,i9,e3,f D Q,f D R,f Q S,g E T,a O J,c D J,a O I,f B D,b R A]), ([P B D L,N D F G,P G M R,P K R S,P A B E,P K Q S,P D L M,N B E G,N E K M],[a4,a2,a0,a1,f Q F,f Q M,b0,b2,d L A,d L D,h B Q,h F G,c K K]),
  ([N E K R,N B D L,N A E F,N E F I,N D F G,P I L M,P G M R,P G Q R],[a2,a0,a7,b T D,d7,h F G,h F I,g E R,g I K,c D J,b R A,f B A]), ([N D F G,P I L M,P E G K,N E K M,P K R S,P R S T,P K R T,N A E F,P A B E,P K Q S,P D L M,N B E G,N M R S,N F G L],[a2,a7,i L G,j B B,j B R,j F A,q9,b O M,a A Q,c F E,b O R,g S I,n5,g5,i B F,i B I,j F I,j F J,d O L,g E O,a O J,c D J,a O I,f B A,b R A]),
  ([N M R S,P G J K,P R S T,N L M R],[a8,a4,a2,a3,a5,a0,a7,f5,j B Q,j F A,c O O,d B O,h2,j F E,e S K,b0,d8,c F E,j F F,b F K,h6,d R D,e E G,j4,q0,g R B,g R D,j1,d2,d E G,g2,d D O,i4,i7,d D S,e M K,d G L,t3,j F G,x8,g S I,a D J,t9,u9,a D I,d K G,j F K,d Q A,e B O,i6,a D B,h1,d O L,b S Q,o7,h G J,g E G]), ([P G J K,N L M R,P R S T],[a8,a4,a2,a3,a5,a0,f5,j F E,j F L,e S K,b0,d8,j F F,d D J,w1,d2,i K O,e S F,i I A,i5,b J S,t3]),
  ([P A B D,N E K R,P R S T,P M R S,N G J K,N L M Q,N D F I,P D F G],[a6,a4,a2,a3,a5,a0,a1,f5,q3,b O K,u1,b0,b2,d8,c B Q,e2,b O G,d D B,d2,d G M,i J J,b L A,a T I,e T O,h B A,j6,g7,h G E,e8,g R R,d I K,h M M,h K L,b F D,t2]), ([P B D F,P M R S,N G J K,P R S T,P D F G],[a6,a4,a2,a3,a5,a1,a7,j A O,j F A,a F I,e B T,u2,b2,d8,i K R,c F E,a F F,t2,e2,d2,i K O,c3,b F D,b L A,b L E,e I L,f R I,h M M,t4,v5,f D A,e5,d R K,j D M]),
  ([P M R S,P D F G,N E K M,P R S T,N L M R],[a6,b7,a2,a5,a0,a1,a7,f5,q3,j F A,j F E,j F M,v2,b2,g9,b8,d8,i K R,j F Q,e2,c F F,j1,d2,i K O,h1,c B Q,c3,e S Q,b L A,b M J,b L E,b I A,e T O,j F O,c9,d I M,h K S,b G F,g D G,d I K,d F J,h M L,e8,h R M,e R K]), ([P D F G,N E K M,N L M R,P R S T],[a6,a2,a5,a0,a1,a7,j B T,j F A,j F E,j F M,j F R,b2,b8,c F E,h2,c9,i O G,g8,e8])
]
private def rsT12 : List (List Lit × List Cid) := [
  ([N M R S,N E K M,P R S T,N L M R],[a8,a6,a4,a2,a5,a0,a1,a7,f5,j F A,c O O,d B O,h2,j F L,j F S,u7,b0,b2,g9,b8,d8,c F E,j8,a J D,e3,i L G,x8,c9,b O O,g S I,l0,n8,q9,d T E,z6,g8,n5,c I I,c K B,e8,g5,d F Q,f E I,f L G,i I T,i G I,t9,e M S,d O D,f E D,d B G,h E L,i A G,b L R,j F K]), ([N E K M,N L M R,P R S T],[a6,a4,a2,a3,a5,a0,a1,a7,f5,j B T,j F A,j F M,j F S,j F T,b0,b2,d8,c F E,f2,g1,m4,i K R,h6,i5,e2,b O O,d2,i K O,i K S,c3,i J B,n5,g7,t3,b L A,b M J,j9,b L E,g5,b I T,e O Q,b K A,e T O,h Q T,l4,e R K,b K D,h M E,x8,b R O,b T M,e8,g R R,w9,q9,d R S,i O K,f O D,i B I,h K L,h E O,d I K,g I J,b Q R]),
  ([N L M R,P R S T],[a8,a6,a2,a5,a0,a1,a7,f5,j B T,j F M,j G A,u7,b2,g9,b8,d8,b F T,e S A,i K S,n5,d E L,u4,d F Q,b K O,h F D,h K J,e S F,e B M,h2,a L E,c9,e8,g8]), ([N D F G,P E R S,P R S T,N A E J,N B E J,P E J K,N G J K],[a6,b7,a4,a2,a5,a0,a1,a7,m4,f5,z2,a R J,c Q A,h4,e3,f2,b0,l7,g1,b2,b O M,f3,e Q T,y1,a Q E,g8,b O R,g7,c K B,c9,n5,w9,v0,g5,i J A,b I T,e M S,e O Q,e R K,c L K,f B F,f B R,d L I,m8,g A S,f O B,f O D,c M L,b Q R,e O F,g J B,q9,g A M,i A G]),
  ([P D F I,N A E J,P I O Q,N G J K,N B F I,N D E R,P K Q R,N D E Q],[a6,a3,a0,a7,g J S,c F E,t4,w2,f D A,g O D,m6,g7]), ([P E K M,N G J K,P R S T],[a6,a2,a3,a5,a1,a7,j A O,q3,j F A,z2,j8,c M E,d A G,b2,g9,d8,b M B,l0,d S A,e F O,e S A,j1,d D B,d2,h F D,h I A,n5,g5,d F Q,i I T,h K J,e B M,a L E,a L L,e8,a D R,a G M,g8,j G E,j G D,f D B,u2,g J L,g J R,b S J,h1,d B F,j6,y5,g7,c D B,b I Q,g O D,g O B,e R K,g D L,h M I,e0,g O A,g F J,i A G,c D E]),
  ([P J K Q,P F I O,P D F G,N E K L,P R S T,P A B D,P D G J,P E J K,P K Q S],[b7,a2,a1,a7,f5,j D D,z2,d R I,e K T,h J G,h K F,d8,i O S,y5,a R J,j G F,d I O,x3,b O O,d2,b L M,e Q T,g D G,n5,b I T,c D B,e0,g5,e R K,g O B,g E M,h M I,c D E,g O A,i A G]), ([P A B D,P D F G,N G J K,P R S T,P E J K,N D F I],[a6,b7,a2,a3,a5,a0,a1,a7,j A O,j G F,c M E,u1,b2,b8,d8,v2,c B Q,g8,d2,c9,e9,i J L,j G G,g7,j6,y6]),
  ([P D F G,P E J K,N G J K,P R S T,N D F I],[a6,a2,a3,a5,a0,a1,a7,j A O,q3,j F A,z2,a L M,j G I,j8,c M E,o0,b2,b8,d8,h1,m8,h8,g8,b O O,j1,d2,e B R,u2,a F F,c9,n5,e F J,j D J,v0,g5,a S J,d K K,e A J,e D I,i J A,e F L,a J R,g D D,e F B,i A A,e0,h M Q,m3,t4,e E T,f A O]), ([P E J K,N D F I,N G J K,P R S T],[a2,a5,a0,a1,a7,j A O,j G J,b2,b8,d8,g1,m4,g8,d2,c9,g7,v0,e9,i J A,i J L,y7,e F B,h K F,j G D]),
  ([N E J R,N A B D,P J K R,P R S T,N D F G,P G L O,P E I L],[a6,a4,a2,a3,a0,a1,a7,f5,z2,m4,b I K,b0,d8,h F B,f3,e M I,b O O,w9,l0,n5,c K B,g5,h E L,i B I,i A G,h E O,l4,g I J,f O D,b Q R]), ([N A B D,N D F G,N E J K,N G J K,P R S T,P E I L],[a6,a4,a2,a3,a5,a0,a1,a7,m4,j A O,z2,e8,e3,b0,g9,b O M,f3,n8,l6,b O R,a M G,c K F,q9,n5,h7,h R K,g5,d F Q,j G L,a L E,d O D,d O T,i A A,i G I,e E J,g R R,g R S,g S A,c K K,w9,e9,f L T,i D T,b Q R,h K D,g I J]),
  ([N D F G,N E J K,P R S T,N G J K,P E I L],[a6,a4,a2,a0,a1,a7,m4,f5,q3,z2,j G M,j8,e8,b0,g1,b O M,f3,l0,d I G,d I I,d I K,l6,b O R,g7,c K B,c Q O,q9,n5,h E L,b I Q,g5,i A G,d T K,h K S,f D T,f F Q,g L Q,y2]), ([P A B D,P J K R,P R S T,P F I O,P G L M,P D E J],[a8,a6,a4,a2,a3,a0,a1,a7,f5,q3,z2,b I K,c Q F,u7,a J K,b0,d8,a F B,o7,d I I,d I K,n7,g2,q0,e M I,b O O,j1,d2,h E K,h E T,c I Q,d I B,l0,n5,j G O,m3,c I I,g5,i A A,i I T,d J O,h E S,h M I,g O G,i A G,d T K,h K S,f D T,f F Q,g L Q,y2]),
  ([P K R S,P F I O,P D F G,P B D F,P R S T,P J K R],[a6,a3,a1,z2,l4,e B T,f L E,f O A,i E F,h7,h O E]), ([P G K Q,N K R S,P B D F,N A B D,P D I L,P R S T,P J K Q,P A D E,P D E J,P K Q S,N G J R],[a6,b7,a4,a2,a3,a5,a1,a7,f5,z2,b L I,b L J,h T T,b I J,a J J,a J K,d8,b M B,h T D,f3,d O D,e D J,g2,b O O,h T E,h E S,b B E,n5,c I I,q8,g5,f B K,h E Q,d L K,h5,f O A,f O D,h7,b Q R,g R M,g I Q,c I A,g A T,h Q B])
]
private def rsT13 : List (List Lit × List Cid) := [
  ([N D F I,N G J K,P R S T],[a6,a4,a2,a3,a5,a0,a1,a7,j A O,q3,z2,j G K,j8,a J F,b0,x9,d8,e8,l0,c I Q,l6,e5,d2,j G O,b A F,e0,u9,v5,i O G,q8,b E M,h R K,w9,e9,a R A,b E L,j G Q,i J L,h M Q,h1,e B R,e D E,j G R,h M M,j G S,h M I,e D B,i A F,i A J,x4,b O J,b O I]), ([N G J K,P R S T],[a6,b7,a2,a5,a1,a7,j A O,q3,j F A,z2,j G F,j G T,j8,d8,c F E,v2,a F L,h8,j1,d2,e K L,u3,a E S,a F O,v0,a J G,i J A,e5,e B A,h B E,t4,a B B,o7,d I M,w4,h G F]),
  ([N B D F,P A B D,P R S T],[a8,a6,a4,a2,a3,a0,a1,a7,f5,q3,z2,j I A,b6,f2,b0,d8,c1,o0,e K A,i6,g R D,b O O,t0,i7,a F E,d I M,d I Q,f D D,o7,n5,h0,d J S,v4,h G F,x0,g5,g D D,e0,g B M,g O M,a F T,c D E,y2,i A A,g L O,h L I]), ([P B D L,P A B D,P R S T],[a8,a6,a4,a3,a0,a1,z2,j I A,j I B,b6,u7,b0,d K A,b A A,c1,h6,d R D,q0,g G I,a T T,a O L,e Q D,f F D,i7,d J G,a O M,a M O,a G B,h7,h F O,d S F,f D O,f D S,a M T,f F M,a O E,e O F,c M L]),
  ([P A B D,P R S T],[a8,a4,a2,a3,a0,a1,f5,z2,j I A,j I B,j I D,b0,d8,b A A,u1,y2,h6,j4,q0,g R A,j1,d2,a T T,g1,b F M,i7,i E M,d J G,d E J,e Q O,c G B,g M B,g M E,a G A,e Q I,f D M,d S F,v4,h F M,h T S,g I L,c D L]), ([N D F G,N F G O,P L O S,N Q R S,N E K R,P D L O],[a4,a2,a M K,c G M,d G R,a M J,g I K,a O F,h F I,i B I]),
  ([N E K R,P D L O,P R S T,P D L M],[a8,a4,a2,a3,a0,a7,f5,q3,j F A,z2,j I A,j I E,b0,d8,g L Q,j4,q0,b O O,j1,d D B,d2,a F E,g0,i7,n5,a T I,e E E,g5,h B A,a O S,j I F,d Q A,e B O,a A T,h1,t4,g L B]), ([N B D L,P R S T],[a8,a4,a2,a3,a0,a1,a7,f5,q3,j I A,j I E,b0,y2,d8,b R A,j4,q0,j1,d2,a O I,j I G,b F M,i7,d E J,e B E,e F S,e M M,i6,g J A,h4,l3,y1,m8]),
  ([P E K R,P R S T],[a8,a6,a4,a2,a3,a0,a1,f5,q3,z2,j I A,j I E,b6,b0,d8,b A A,c1,h6,j4,q0,j1,d2,a T T,e Q D,b F M,i7,i E M,d E J,d S F,e B E,e F S,w9,e M M,i6,x2,h4,i9,y1,f D Q,m8,f M T,l3,b Q R,g J A]), ([N D I O,N D F G,P L M R,N E K R,N B E F,P D I L,N L R S,N A B D,N O S T],[a0,a1,b Q R,c O J,c D S,g1,f L T,i A Q,h F O,h F F,h7,a M G]),
  ([N D F G,P R S T],[a8,a6,a4,a2,a3,a0,a1,m4,f5,z2,j I A,j I E,j I I,j I J,b6,e3,b0,b O M,f3,b A A,c1,h6,e E G,j4,q0,w1,b O R,a T T,b J J,b F M,g0,i7,i E M,n5,i G R,d E J,a T I,w9,v0,h F M,j I K,g I J,g I L,h F I,f D F,i B J,x0,c K K,g B G,h A T,g J J,d B R,i F M]), ([P R S T],[a8,a2,a3,f5,q3,j F A,j I A,j I E,j I J,j I L,d8,d Q A,e B O,t1,d2,a A T,a F K,h1,g0,t4,a E S,a T I,a J G,h B E]),
  ([P L M R,N E K Q,P D F L,N F I O,N D E G,P G J K,N E K R],[a8,a6,a4,a2,a3,a0,a1,a7,b4,b6,c S E,v5,b0,g9,c0,c1,h F J,q0,e M D,c5,d E K,i E M,i F T,d9,b K E,b O D,d F T,j D T,b K B,h A S,b J F,h S M,i G B]), ([N Q S T,N M Q S,N L M R,N G L M,N E K Q,N F I O,N D E G],[a0,a1,a7,d F S,d B K,g9,i K Q,c5,c T D,h B K,h S L,j0]),
  ([N M Q S,P D L M,P G J K,P F G L,N A B D,P I O S,N L M R,N G L M,N E K Q,N F I O,N I L M],[a8,a6,a4,a2,a3,a0,b4,d B M,b6,c Q F,h3,v5,b0,c0,b M F,a Q Q,j4,w1,h A S,d E B,g2,g0,e A B,j I Q,i G Q,i A L,m1,f D G,f E J,d M G,f T R]), ([N L M Q,P L R S,N E K S,P D F O,P D F I,P F I L,N A B D,N J K S,N D E G,P I O Q,N G L M,N I L M],[a8,a6,a2,a3,a5,a0,a1,b4,b Q G,c R L,d B L,h Q T,b6,h4,d B J,c0,m1,j0,c R B,c1,e2,i F B,u6,f B E,i F A,e I J,c R E,d A F,f R K,g T M,g M M,f R F,h J J,g D D])
]
private def rsT14 : List (List Lit × List Cid) := [
  ([P F G L,P I O S,P D F O,N L M R,P G J K,N A B D,N E K Q,N F I O,N E K S,P D F I,P I O Q,N D K M,N E K R,N E K M],[a8,a6,a4,a3,a0,a1,b4,b6,c S E,h3,v5,h4,a T O,b0,c1,g B R,e K B,e K D,g F S,g F T,h F K,h A S,g2,d F M,e A B,j I S,b J G,i F S,j I Q,j I R,i G Q,g M S,i A L,d A F,c R B,i F A]), ([P L M Q,P G L M,N D E G,P D F I,N E K Q],[a4,a3,a0,a1,a7,h B M,b0,b8,g D B,h A R,d9,h R A]),
  ([N I L M,N F G L,P D F O,P D F I,N J K S,N A B D,N E K S,P I O Q,N G J M,N E K Q,N D E G,N L M R],[a8,a2,a3,a5,a0,a1,a7,b4,b Q G,b G K,c R M,c S I,d E M,d7,c0,d F M,b D L,j J A,g D B,e2,i F B,b9,h B O,c R E,d T R,e I J,u6,c A F,f I R,t3,f B E,b T I,c R B,f R K,g T M,i F A,f R F,d A F,w4,g M M,h J J]), ([N M Q S,N G M R,P D F O,P B D G,N B K Q,P I O S,P G I O,N L M Q,P L O R],[b4,i A S,z3,f T O,d A F,g M L]),
  ([P I O S,N F I O,N E K S,P D F O,P D F L,P G J K,P I O Q,N A B D,N E K M,N D K M,P D F I,N E K Q,N E K R],[a8,a6,b7,a4,a2,a3,a0,a1,a7,b4,c S E,a O O,h3,h4,b8,c0,g B R,t1,e K B,e K D,g D S,g F R,g2,g0,e A B,j I O,d G Q,j I T,e0,j J B,j J A,g F T,g G B,g S K,c A I,c S J,v9,m8,j0,o8,c I Q,h Q M,t3,f D G,i G B,u6,d M G,c S M,c T O,h J F,g E B,h J E,j J D,h J D,i G T,h S Q,i K L,c T D]), ([P G J K,P I O Q,N A B D,P D F G,N E K R],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,b6,h3,d Q A,e B O,t1,e K B,e K D,y4,i6,b0,b2,c0,c1,a A T,h1,b Q M,b Q O,g0,d D T,i F D,g2,a F E,e A T,e K E,i9,a T I,e B G,e A B,e E B,e E D,i5,g L B,t4,j I O,j J E,c A L,c R D,c T E,o8,g L F,h B L,h Q M,t3,n5,b O S,f D G,m8,c I G,i G Q,i G T,b O T,i F E,d M F,d M G,b B D,o3,i A M,f T M,g A B,c M L,j J B,j J A,f R S,z3,c S J]),
  ([P D F O,N E J S,P M R S,P F L M,N D E G,P F O R,N D G M,N F L O],[g M L,a M Q,h I O,g E B]), ([P D F I,N D E G,N A B D,P G I O,P J K M,N L M Q,N M Q S,N L M R],[a6,a2,a3,a5,a1,a7,b4,c T Q,d G O,e S K,b2,b B S,d G Q,c0,b Q B,j8,d T E,z6,e L B,g8,b O B,l0,b R O,w2,g D O,e8,g R I,c I I,v3,c S J,v9,m8,b S B,b A T,b M A,z3,c I Q,z7,c T B,d A F,f O F,b K F,d L T,h S Q,b K G,f T F,d O F,j J G,b Q O,f K K,f O A,f E D,b S K,f A S]),
  ([N D F I,P I L M,P D F G,N G J K,P B D E],[a6,a2,a5,a0,a1,a7,b2,x9,b8,i O G,c9,e8,g8]), ([P B D F,P M Q S,N M Q R,P D F G,N B J M,P D F I],[a3,a0,a1,a7,f R D,e B S,g9,c S R,c5,i B L]),
  ([P I L M,N L M Q,N A B D,P D F G,N E K R,N G J K],[a6,a4,a2,a3,a5,a0,a1,a7,b4,h3,b0,b2,b8,c0,j J J,v4,e2,c9,h T A,b I M,z6,e L B,g8,e T L,d G Q,b I L,b R O,w2,g D O,a S G,e8,g R I,c T O,d L S,v3,c S J,m8,b A T,b M A,c I A,e T I,h T E,z7,c T B,d A F,g R M,a T A,d L T,f L A,b S B,j0,h S Q,j J I,f T F,j J K,b Q M,b Q O,g E B,j J G,h A L,d O F,c M O,i I L]), ([P D E J,P E G I,P M Q R,P B D E,P E J K],[a8,a2,a0,b4,e A G,e A K,c0,d D I,i F B,u6,e I J,c R E,f R F,g T M]),
  ([P F O R,P A D E,P M Q R,N I L Q,P L R S,P F I L,P D F I,P K R T,N D J L,N D E J,N E K L,N A B D],[b7,a2,a5,a1,b4,w4,u3,b B K,b2,c0,e2,e I J,a I T,f O R,j A D,b Q O,d F K,g M M,i K F,h J J,d O O]), ([N D E J,P D F I,P F I L,P K R T,N E K L,N A B D,N I L Q,P M Q R,P I O R,P L R S,P A F G],[a8,a6,b7,a2,a3,a5,a1,b4,w4,u3,b Q J,e K M,b6,w2,f B E,f B J,b2,c0,e B F,b G O,c1,e2,h G G,e I J,a I T,f R K,b S T,j J O,d A F,i F A,d Q J,i K F,v8,d F K,j A D]),
  ([P D F I,N D E I,N G J K,P M Q R,P F I L,N A B D,N I L Q,P K R S,P I O Q,N E K R,P K Q R],[a8,a6,b7,a2,a3,a5,a0,a1,b4,a J G,b Q I,b G L,a T I,d A G,w2,b2,c0,e5,h F K,h D A,e2,e L D,d F M,d T R,e I J,g7,a I T,m1,c R B,f O R,f B E,b Q O,e D R,d A T,j J Q,e A K,j J M,h T L,i F A,a J Q,j0,d A F,b S L,f O M,g M K,c Q E,f I Q]), ([P D E J,P E F I,N D F I,P M Q R,P B D E,P E J K],[a8,a2,b4,e A G,e A K,c0,d D I,i F B,u6,e I J,c L I,f R F,g T K])
]
private def rsT15 : List (List Lit × List Cid) := [
  ([N L M Q,P I O Q,P D F G,N A B D,P K R S,N E K R],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,j J F,b6,h3,b2,b8,c0,c M E,j J L,c1,e2,b G G,c Q G,d9,f9,b9,l8,d T R,e I J,b K T,a I T,f O O,j J R,h1,e B S,u2,f R I,i D D,h M M,b S J,v5,f B L,f D B,e5,f I K,y7,j J S,g7,a J R,j0,f O L,f A Q,d K L,f I G,u6,d4]), ([N D F I,N D E J,P L M Q,N G J K,P D F G,P K R S,N A B D],[a6,a3,a5,a1,a7,b4,b Q J,h1,j8,e8,c M E,o0,j J J,u2,h8,a J R,f9,e F F,e F I,g D D,e0,h Q J,d K J,e D G,e F D,w0,j9,f8,h R L,h O K,m3,b S J,e E S,f A Q]),
  ([N D E J,P L M Q,N A B D,N G J K,P K R S,P D F G,N E K R],[a8,a6,a3,a5,a0,a1,a7,b4,b Q J,j K A,j8,e8,c M S,d A J,b L T,b8,h8,a K I,a T E,g8,a J G,c9,d9,f9,e9,w4,u3,h F K,e F I,h B R,d F M,u2,a L J,e B B,b Q O,w0,i J L,d A F,f8,e B L,h J T,h K A,h R I,g M M,m1,e D T,f B E]), ([N B D F,N L M R,P L M Q,P F O R,P F G L,P A F G,P D E J,P E J K,N A B D],[a8,b7,a4,a2,b4,a K M,b Q O,f E J,a E Q,h3,c0,e J J,g M S,e A I,f F L,f T R,g0,d M G,a B I,f D E,b R D,f E S,h E G,e B I]),
  ([P E J K,P D F I,P D E J,P L M Q,N A B D,N G J K,P I O Q,P K R S],[a8,a6,b7,a4,a0,a1,a7,b4,e J A,j8,h3,h4,g9,h8,e A I,e A K,c5,g7,h Q J,h R G,m1,c R B,e0,d F T,i F A,i F T,d A F,j K D,f O Q,d M D,f D E,b S A,f E S,h E G,e B I]), ([N E F I,P D F I],[a4,a J G,a J I]),
  ([N F I L,P L M Q,N G J K,P D F G,N G J R],[a0,a1,a7,d9,b8,c S J,i R M,h T A,b M A]), ([P D F I,P F I L,P D E J,P L M Q,N A B D,N G J K,P I O Q,P K R S],[a6,j K F,j K E,e5]),
  ([N J K Q,P L M Q,P D F G,P B D F,N D F I,N G J K,P I O Q],[a6,a3,a0,a1,h Q J,g7,j8,e0,y6,h8,f O K,j6,d L R,b S J,f B L]), ([P F G K,P A B J,P G I O,N K Q R,P J K Q,P M O R,P D F G,P B D F],[a5,b4,e D A,f L E,h S G,d L L,f8,w0]),
  ([P O R S,P A B J,P L M Q,N G J S,P B D F,P B D E,P D E J,P M O R,P J K Q,N F G O,P G K Q,N G J Q,N G J T],[a6,a4,a5,a1,a7,i D B,e A I,c G M,e T I,w0,b A M,l6,d L L,i E E,f0,e0,f O A,f Q T,i B S,h7,i K Q,g R S,d F G,c E B,i D A,b A J]), ([P A B J,P K R T,N A B D,P D E J,P A D E,P B D F,P D I L,P K R S,P Q R T,P F I O,N K Q R,N G J K,P L M Q,P M O R,P J K Q,P D F G],[a6,a4,a3,a0,a1,b4,d M O,b I J,d A J,y0,a J J,e B Q,e B S,e B T,b0,b L S,b Q E,b K K,e D G,e D J,l6,b B E,c R Q,q8,b E O,e D F,j6,j K K,c R J,j K L,f8,h O D,h O K,h O O,h R T,c6,d L O,d L T,d O F,f O D,f T E,h I L,b Q R,g M D]),
  ([N O R S,N E J Q,P F I O,N G K R,N K Q R,P G L O],[a4,a0,a7,b4,b0,j9,f8,h S J,h O D,g T T]), ([N K Q R,P J Q R,N E K R,N A B D,P B D F,P D I L,P K R S,N G J K,P L M Q,P M O R,P J K Q,P D F G,P I M R,P F I M,P E I M,P M O T],[a6,a4,a5,a0,b4,j K B,h F L,h E E,h G D,j8,c Q A,y0,i J I,d G I,u9,v5,c5,l0,h S F,e D A,h O B,a R L,a R M,c I I,f B K,d L T,j K M,f T B,c J L]),
  ([P K Q R,P B D F,P D F G,P F I O,P I O Q,P J K Q],[a2,a3,b4,e B S,c0,e I B,i B R,f L E,h M I]), ([P F G K,P M O R,N M Q S,P J K Q,N E J K,P A D E,P G I O,N K Q R,P D F G,P B D F],[a6,a4,a3,a5,a0,a1,a7,b4,e D A,f L E,j K K,e B O,b0,h S G,e G T,c Q A,l6,f8,f B K,e0,w0,g R T,e I E,m3,i K Q,h S J,d F G])
]
private def rsT16 : List (List Lit × List Cid) := [
  ([P O R S,P G K Q,P A D E,P L M Q,N G J S,P B D F,P B D E,P D E J,P M O R,P J K Q,N F G O,N G J Q,N G J T],[a6,b7,a5,a0,a7,a B T,d M O,b D F,j K L,h R B,w0,b8,a B S,c Q A,g R I,a B F,f B K,b R E,c I I,e E Q]), ([P I O Q,N E K R,P K R S,P D F G,N A B D],[a6,a4,a2,a3,a5,a0,a1,a7,b4,j J F,j J T,h3,b0,g9,d7,j8,c Q A,j K B,v4,l0,j K G,j K I,a J F,h1,f4,i O G,z4,e B Q,e B S,e B T,j K J,w9,f9,e9,e A I,b K S,l6,e5,e0,u9,v5,b E K,i B S,j K R,b E O,i J I,e D F,j6,j K S,c R J,j K T,f8,h O D,h R T,a R L,j K Q,a R M,d F T,c I I,i B T,f B K,d F B,j K M,x5]),
  ([N F G K,N G J T,N I M Q,P O R S,N G J S,N K Q R,P F I L,N G K M,N F K L],[a5,a1,c R J,c R I,h M D,o2,b K T,f9,e0,b9,w0,i B S,i E E,d F S]), ([P B D F,N K Q R,P J K Q,P O R S,N I M Q,P D F G,P F I L],[a6,b7,a2,a3,a5,a1,b I J,o0,e B Q,e B S,e B T,b2,e D G,e D J,h R D,b B E,j L B,f L E,z6,c T I,h M E,b K T,f9,b9,e I I,w0,a I T,e I E,f O Q,d F S,e0,i B S]),
  ([N K Q R,P J K Q,P K R S,P D F G,N E K R,N A B D],[a8,a6,a4,a2,a3,a5,a1,a7,b4,j L A,d D G,h3,t1,b2,b I G,c T A,a T E,b G S,f8,v3,j L D,h1,u3,w2,j K F,e A T,e L B,e5,g S I,d A L,e A I,b K T,j K B,b9]), ([P J K Q,N E K R,N A B D,P K R S,P D F G],[a6,a4,a2,a3,a5,a1,a7,b4,j L A,j L E,h3,t1,d7,c0,b I G,c T A,d2,h G E,e I B,e L D,f8,v3,i I M,e8,w2,e K K,h1,i O G,i B R,f L E,f O A,f9,h M K,h7,e T I,c I A,g R S]),
  ([N E J K,N F J K,P M Q R,P O R S,P L O R,P B D F,P K S T,N A K M,N G L O,P E F L,N J K M,P G L M,P F I L,N E K M],[a6,a4,a2,a3,a1,b4,c O Q,g R S,g R T,a S B,e5,y0,c0,g2,h7,m3,c Q L,u9,f O A,e A F,f B K,f I L,i D D,d L Q,f I K,h O T,i G A,c I D,f S D,g T E,c M A]), ([N F J K,P B D F,P G O Q,P B D E,P F I O,P M Q R,P O R S,N G J K,P L O R,P K S T,P B E J,N G L O,P E F L,N J K M,P G L M,N E K M],[a4,a2,a5,a7,b4,b D E,c Q B,q4,v3,c0,b D L,d T Q,e I I,j L G,f R Q,e F G,h O T,h T M,i G A,u6,c I D,c J B,g S L,f R F,u9,g T L,g T O,c M A,c I M,f S D,f B K,f I K]),
  ([P B D F,P F I O,P B D E,P O R S,N E K M,P Q R T,N J K Q,P D F G],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,b6,e B O,e B S,u2,b2,g9,b8,d7,b Q E,c1,c A R,c Q A,e2,h Q L,i F L,c5,h Q K,c9,f9,v0,d T Q,e I I,b O A,a I T,f R I,f R Q,i B M,f O Q,b A O,c A G,b G I,e0,c R O,b A J,c S A,a E E,d F M,i Q M,c I A,i K F,j L I,d S S,h T L,h T M,i G A,u6,b A L,c J B,g S L,b A Q,f R F,u9,c I D,g T O,g T L,c I M,c M A,f B K,f S D,f I K]), ([P M Q R,P E L O,N B K M,P D F I,P F I L,N A B D,N E K Q,N D K Q,P O R S,P D E K,P Q R T],[a8,a6,b7,a4,a2,a5,a0,a1,a7,j K F,b6,c Q F,w2,f A D,h3,q4,h4,b2,d7,c1,a Q Q,e A T,i J E,e2,g S J,e B E,i K F,j J T,e B G,c T A,h J M,c T J,g L L,h B S,b Q S,w4,e D S,f R F,i G D,g S O]),
  ([N E K R,P K R S,P D F G,N A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j L A,j L F,b6,d D G,h3,b0,b2,c0,b I G,c T A,d2,g0,c1,a T E,e2,f8,v3,a T I,a T G,i5,j L J,h1,u3,j K F,a F E,e5,g S I,g S S,e E D,f9,e I I,f R G,g G E,j L K,d B D,b9,h B R,w4,e A K,e A O,i G D,g S O]), ([N F I L,P O R S,N G J K],[a5,a0,a1,a7,d9,b8,c S J,c9,e T I,b M A,b M B]),
  ([P J K M,P O R S,P D F G,N G J K,P B D E],[a6,a2,a5,a1,j L M,e T I,b2,f9,e L B,j J J,w2]), ([P O R S,N M Q R,P D F G,P K R S,N A B D],[a6,b7,a4,a2,a3,a5,a0,a1,a7,j L L,h3,b2,b8,e B E,i6,j L M,j L O,c9,f9,b9,e L L,e S B,w0,a O O,v2,b S G,g E I,a L F,g D G,u3,c R S,c J M,e0,h1,j K A,b E Q,h Q J,e B Q,e B S,e B T,a K M,e D F,i B S,g R T,j K T,g T B,a K B,m3,i D A,d F G,i K Q,e I E,f L E,f O A,h M J,h7]),
  ([P E G K,P B D F,P D F G,P J Q R,P I O R,P F I O,P Q R T,N E G L,P B D E,P D E J,P K R S,P G K R],[a3,b4,e E R,h I M,e B S,u2,b Q E,b R F,e A S,a B G,i D L,d L T,h O G,f T D]), ([P D E J,P F I L,P D F G,N A B D,N M Q R,P K R S],[a8,a6,a4,a2,a3,a5,a1,b4,j L L,j L Q,b6,a J K,h3,q5,d D D,f8,d G K,c1,g2,a F B,e B E,b F F,b I G,e A M,e K E,a F A,a K K,a K M,i6,a S A,l0,g D L,w2,e5,h I B,b S F,b A F,e0,h1,i O G,v5,b J D,q8,i Q M,e B Q,e B S,e D F,w9,e9,b9,d O D,j K R,j6,i B S,h O O,i J I,h R T,j K S,a T A,h O D,h A J,j L R,c I I,f B K,d L T,j K M,f T D,f T E,f T G,h O G,c L O,t9,i D L,h I L,d K R])
]
private def rsT17 : List (List Lit × List Cid) := [
  ([P F I L,N M Q R,N A B D,P K R S,P D F G],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j L L,j L Q,j L S,b6,u7,h3,b2,g9,b8,q5,d A F,j9,f8,e8,c1,e B E,c5,g8,i6,c9,b9,j K A,w4,u3,w2,e F I,h G T,u2,e B K,b Q O,g K B,b Q S,e D R,h R G,h R I,d F T,m1,e R M,f B G,g M S,d L F,f S M,f S O,h Q J,f E J,e0]), ([N M Q R,P K R S,P D F G,N A B D],[a6,a4,a2,a3,a5,a0,a1,a7,b4,j L L,j L Q,j L T,h3,b2,b8,q5,d G K,v3,c A I,x9,d9,e B E,b A T,o8,i6,c I A,c9,i R M,b I M,z6,g8,z7,b M K,c T O,b I L,b R O,b T M,g R I,d S Q,d L S,d R Q,h R D,h A Q,g R M,g E K,a K B,b Q M,j0,j J K,j J I]),
  ([N E J K,N E K M,P B D E,P B D F,P D F G,P K Q R,N L M R,N L M Q,N J K M,P E F L,P F I L],[a6,a4,a2,a1,b4,g R S,e5,c0,h7,v5,f O A,h M S,h O R,e I B,d2,f8,j L J]), ([P K R S,P D F G,N A B D],[b7,a4,a2,a3,a5,a0,a1,a7,b4,j L L,j M A,h3,o0,b2,g9,b8,d7,c0,q4,e B E,t0,e2,c5,b O F,f A B,l8,i6,e I J,e S D,e T L,b O D,b K T,v2,g E I,g E L,c9,g D G,m8,d9,e0,a F F,u3,h1,e B S,u2,i B T,i D D,b E R,h M O,b A O,c I A,j M B,a G M,a K M,e F B,e F F,d L D,e F R,a J R,h Q K,m3,f R O,a G D,f A Q,t9,b S J,j6,h B E,h R I,d2,f8,j L J]),
  ([P D F G,N A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j M D,u7,h3,b2,b8,i7,q6,i J O,e K A,e9,c S L,c9,j J J,e L B,w2]), ([N K R S,P I L M,P B D F,P A B E,P F I K,P F G K],[a8,a6,a4,a2,a5,a0,a1,a7,b4,u7,b0,b2,c T L,d B I,c0,i J O,a Q I,h G L,b L J,d1,e Q K,d L F,b L L,g F A,e6,f S I]),
  ([N M O R,P I L M,N D F G,P J K M,P B D E],[a6,a4,a2,a3,a5,a0,a1,a7,b4,e S K,h4,b0,b M B,b2,d7,j8,x9,b M A,d G Q,z6,g8,l0,b G Q,c O B,u8,l6,e5,c K B,d F M,g E R,c K I,c K J,f L G,e O I,e O L,b E O,t9,i A R,b E S,i G F,c K O,d K O,h A D]), ([P I L M,P J K M,N A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j M E,b6,h3,e S K,b0,b2,b8,c0,a J D,h4,b Q K,g1,b F G,j M G,j8,c A R,e2,d T E,z6,g8,x9,c L A,e T I,e T J,z7,l0,e T L,b T M,l6,e5,f8,b O S,d S T,c I I,c K B,d R Q,q9,h S Q,g5,h R A,f L G,g T T,h A Q,h A B,c O M,t9,i A B,y9,g E R,f E D,j M F,a O J,j F I,a O I,b R A]),
  ([P J K M,N A B D],[a6,a4,a2,a5,a0,a1,b4,j M E,j M I,b0,b2,c0,e3,g1,w9,f9,e9,e2,z6,g8,n8,e T I,z7,i I L,e T L,f O D,b T M,e8,f8,b Q R,d R Q,d O F,h S Q,g M A,h A B,h I K,c K K,i E B]), ([P J K Q,P G M O,P M O T,P K Q R,P D E J,P I O R,N A B D,P D I L],[a6,b7,a4,a2,a3,a0,a7,b4,e I R,j M E,j M J,b I G,e S L,b0,c0,i E B,u8,h4,h Q E,e I B,x9,c K B,f O D,e5,f L G,b Q R,t9,g I J,g M A,e O M,h I K,i D R,d K R,i I M]),
  ([P L M Q,P I O R,N A B D,P D I L,P D E J,P M O T,N E J Q],[a8,a6,b7,a4,a2,a3,a0,a1,b4,j M E,h A O,a J J,b I G,b0,c0,a J D,h4,e3,g1,a L S,g R K,f A B,y1,n8,h S S,l0,h S Q,m8,h A D,c I I,c K B,h A B,a M K,g T T,c K K,a M J,h S G,b E G,i E B,j M K,a O G,g7,h9,a R I,e D L,e E G,h7,a K M,d D T,h A E,d O O,f L T,h J B,b Q R,g M A]), ([P I O R,N E J Q,N A B D,N I L M,P D E J],[a8,a4,a2,a3,a5,a0,a1,b4,j M E,j M J,a J J,b I G,b0,w9,d E M,e9,c0,h4,e3,g1,d D J,a L S,h A Q,j M L,y1,n8,i5,b9,m8,t3,b K T,u6,d M R,e D L,g R R,g7,c K K,j M K]),
  ([P F G M,P O R S,N I L M,N D F G,P B D E,P D E J,N E J Q,N J K M],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,b6,h4,e3,b0,d E M,f9,d7,c0,c1,a J F,n8,g R R,h A B,h A Q,d T Q,a K M,o7,d M R,d M S,i5,f I M,j M M,d D T,i G D,o4,d O O,g S M,h J A,c K O,i B D,i F S,b9,u6,g T J,g T Q,h Q R,c K R,d2,q9,i D Q,g S D,i G M,i A K]), ([N E J Q,P D E J,N I L M,N A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j M E,j M J,j M M,b6,a J J,h3,b0,f9,e9,d7,c0,h4,f8,b F R,a L S,g T S,y1,e T F,w0,j M O,c2,m8,c K D,c K K,b D S,e M T,b E G,i D B,b D M,h S K,e D M,i G D,i I Q,e D L,c O I,h Q K,i I M,d2,i D R,g I J,e O M]),
  ([P G M O,P D E J,N A B D,P D I L,P D E Q,N J Q S,P M O T,P M O R,N J Q R],[a8,a6,b7,a4,a2,a3,a0,a1,a7,b4,j M E,j M J,h S D,b6,b M S,b0,b E G,d7,d G F,i E B,e3,b F R,e E I,e O I,h A R,e O G,n8,c2,g E S,a L I,a M G,e M L,b Q T,h7,b D M,e E D,i G G,i G J,g0,f8,d O S,d M O,h J S,g R S,g M A,f L T,b Q R]), ([P D E J,N I L M,N A B D],[a8,a4,a2,a0,a1,b4,j M E,j M J,j M Q,h3,b0,w9,f9,e9,c0,e3,a L B,e A Q,e A R,f T K,n8,j M R,c K K,g R R,d M O,f D E,g0,d M G])
]
private def rsT18 : List (List Lit × List Cid) := [
  ([P E K Q,P B D I,P D I L,P F J K,P G J K,P B D G,P K Q R],[a8,a6,a4,a2,a3,a0,a1,a7,b4,b6,b0,d7,c0,c1,h6,d S D,e F R,e M F,l3,x2,c M G,i9,e Q E,f D Q,f M T]), ([N E K Q,N J K S,P G I O,P I O R,P F G M],[a4,a2,a3,a5,a0,a1,b4,b I G,b0,b2,c0,h A T,h D B,h S Q,i5,u6,t3]),
  ([P I O R,P K Q R,N A B D,P D I L,N G J R,P F G M,N J K Q],[a4,a2,a3,a0,b4,j M E,b I G,b0,c0,h4,g1,y1,g7,m8,b A A,e M D,a T T,j O A,e F R,j M T,l3,b Q R,g M I]), ([N B E K,P O R S,P M O R,P B D G,N J K Q,N D F G],[b7,a4,a2,a3,a5,a0,a1,a7,e S B,b0,d7,v2,i5,f M M,c M L,x8,q9,h Q K,e M D,l3,i G D,c M I]),
  ([P J M Q,P F J K,P E J M,P K Q R,N E K Q,N G M Q,P A D F,P B D G,N I L M,N J M O,N J K S],[a8,a6,a4,a2,a3,a0,a1,b4,b6,b0,c0,c1,h6,e R Q,b J F,h B F,b9,i G B,c L M,b E J,h B R,f D F,c M M,d M G,f M G,f T S]), ([N B E J,N E K S,P B D G,N A K M,P E L M,N D F G,P O R S,N J M Q,N G L M,N D J L,N F J L,N E K Q,P L R S],[a4,a2,a0,a1,a7,e3,b0,c M L,v1,d7,f M G,h B S,h J I,c L L,c O L,i A K,f B F,h J M,c K O,f I I,h B A,f S A,c M R]),
  ([P B E J,N B K Q,P A D F,N F L O,P O R S,N J K S,N D E J,N A K M,P E J M,N B K M],[a8,a6,a4,a2,a1,f I G,b6,n8,c T S,c1,a S O,f R Q,f I O,c J B,i G A,c J O,c L R,g A A,f E K]), ([N B E J,N J M Q,P K S T,P B E K,N E K Q,P B D G,N A K M,P E L M,N D F G,P O R S,N F J L,N G L M,N D J L,P L R S],[a2,a0,a1,a7,j O F,e3,c M L,d7,d L E,f M G,f B F,h B S,c L L]),
  ([N J M Q,N J K S,P O R S,P K Q R,N D E J,N A K M,P E J M,N B K M,P B E K,P B D G,N D F G,N D J L,P L R S,N E K M],[a8,b7,a4,a2,a3,a0,a1,a7,b4,a K Q,d D T,a I T,a J D,e3,b0,v1,d7,c0,c J M,h6,i5,e F R,g S J,h Q R,m3,q9,a Q J,x8,h B I,j O I,f R Q,j O G,c J B,d M G,i G A,f E O,c L R]), ([N J K S,P K Q R,P B D G,N G M Q,N I L M,P O R S,N D E J,N D F G,P L R S],[a8,a6,b7,a4,a2,a3,a5,a0,a1,b4,c J A,b6,e3,b0,f9,c0,c1,d T Q,e I I,e S B,i G D,z9,a I T,i5,c J F,j O D,c F S,e F R,a F S,f R K,j O J,b J F,e R Q,j O E,i G B,b9,b E J,h B R,h M R,c M M,h7,f M G,f E O,f T S,d M G]),
  ([P B E J,P E F L,P A D F,P E L M,N I L M,N G M Q,P Q R T,P K Q T,P E J K,P J K S],[a8,a5,a1,d K L,e F G,e F A,b L O,d D I,d B T,i K F,b9,e F T,e Q R,f E K,h7]), ([P K Q R,P F G M,N I L M,N A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j M E,j M J,j M S,b6,b0,w9,d E M,f9,e9,d7,c0,a J D,h4,e3,g1,c K A,d D I,e8,c1,h6,e O I,q6,y1,z9,g2,b E D,m8,d D Q,a R G,c K E,e O B,b B M,b F O,d E K,e M Q,j O B,b G M,f8,d F M,d T Q,e I I,e S B,j O D,g S J,a G J,e F R,h A T,j O K,e M D,a I L,g7,h Q K,a F S,d2,m3,q9,f R K,a Q J,x8,a K Q,c M L,c J M,j O L,f M G,a S M,h B R,d B L,e R Q,i K F,j O I]),
  ([P O R S,N B E J,N D F G,P M O R,P F G M,N M Q R,P B D G,N K Q R,P E J K],[a8,a6,b7,a4,a3,a5,a0,a1,a7,g0,e R E,e S B,e S T,w0,e3,b0,l7,a S F,v2,b A G,e R J,e S M,h6,a S E,e M T,c9,e O R,b9,c L K,f B F,d L A,f M M,f Q L,f Q O,c M L,c M Q,e O E,e O K,c F A,i K Q,h S J,d F G]), ([N B E J,P L M Q,N A B D,P D I L,P M O T,P E J K,N K Q R,P M O R,P F G M],[a8,a6,b7,a4,a3,a5,a0,a1,b4,j M E,j M J,g0,d D G,i I S,b0,q6,h4,e3,g1,b K K,h6,j4,y1,h Q E,m8,c K B,j O O,e O B,f8,h R I,h S G,h S O,e O T,h J T,e M T,c L K,i J L,f B F,d L G,f S K,f S L,f S Q,g M J,c M L,b Q R,e O E,f M R]),
  ([P F G M,N I L M,N A B D],[a8,a6,a4,a3,a5,a0,a1,b4,j M E,j M J,j M S,j O M,b0,w9,f9,e9,g1,d D J,e8,g0,q6,b K T,j4,b9,j O Q,e F D,e F F,w0,h R I,f8]), ([P B E J,N I L M,N A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j M E,j M S,j O R,b6,b0,w9,d E M,f9,e9,d7,c0,g1,e8,b A B,c K K,b F R,q6,a G M,b E G,h Q S,c2,e F F,e O G,e M L,h R O,a M G,b D M,e E G,j4,e M D,h7,g0,i F B,i G D,u6,e F R,f8,b9,h A R,b I F,h B G,h R T,f L T,e F K,b Q R,g G M])
]
private def rsT19 : List (List Lit × List Cid) := [
  ([N E K Q,P K S T,P G R S,P I O R,N A B D,N B E J,P D I L,P L M Q],[a8,a6,a4,a2,a3,a0,a1,a7,b4,j M E,b6,b I G,b0,b8,c0,e3,g1,c1,h A R,n8,h B R,h R A,h R T,f M I,j M S,b Q R,g G M,g G S,h J L,d O O]), ([P K Q R,P L M Q,P I O R,N A B D,P D I L,P G R S,N B E J,N G J R,P G L O,P E J K],[a8,a4,a2,a3,a0,a1,a7,b4,j M E,b I G,b0,b E I,b B R,c0,h4,e O E,z9,y1,a M G,g7,m8,h7,e M D,h M R,d D T,j O T,e F R,j M T,l3,b Q R,g M I]),
  ([N K Q R,P I O R,P D I L,N A B D,N B E J,P E J K,P M O T,P G M O,P M O R],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,j M E,j M J,h S K,g0,b0,b E G,d7,q6,h4,e3,g1,h6,j4,e O G,y1,h Q E,h R I,m8,c K B,e O T,h J T,e M T,e O B,c L K,i J L,f B F,d L G,f S K,f S Q,g M J,f M R,b Q R]), ([P I O R,N I L M,N A B D],[a8,a6,a4,a2,a3,a0,a1,a7,b4,j M E,j M S,j O R,j O S,b6,b I G,b0,w9,f9,e9,c0,g1,e8,b A B,c K K,b F R,t3,b E G,i E B,j Q B,c2,z9,e M L,g7,b D M,e M D,i G K,u6,e M Q,b9,j Q A]),
  ([N I L M,N A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j M E,j M J,j M S,j O R,j Q D,b0,f9,d7,c0,e8,b A B,c K K,f8,b D B,b E G,i D G,w0,c K D,e M T,e O D,h S K,d D T,z9,e M D,h Q K]), ([P M O R,N B E J,N B E F,N D F G,P L R S,P I L M,N J K S,P O R S,N J K Q,P B D G],[a8,a2,a3,a5,a0,a7,b4,i G D,a F J,j O D,g0,d D T,d T Q,e I I,e S B,e T F,h4,c D S,c J S,c0,x6,a E O,c K D,x9,i5,b B O,e F R,f R F,e O D,g S I,c M I,f R J,x8,i D G,t9,a O A,c K J,c K K,d L E,j O J,h A T,h J K,i B B]),
  ([N B E J,P L R S,P I L M,N L M R,N B E F,N D F G,P F J K,N J K S,P O R S,N J K Q,P B D G],[a8,a6,a2,a3,a5,a0,a1,a7,b4,c E K,j Q F,g0,b6,c D S,b2,c0,b M A,q4,d B K,b F R,g8,f6,c O B,i Q M,c2,b F K,f Q K,e M L,d E D,b D O,h B T,g F D,e F R,l3]), ([N I O R,N D F G,P B D E,N J K T,P I L M,N J K S,N B E F,P E J K,N L M R,P F J K,N J K Q,P B D G],[a8,a2,a3,a5,a0,a1,a7,b4,g0,d D T,a T S,h4,c D S,l7,c J S,b2,b G M,d7,f8,d G Q,c0,x9,h6,e O D,b B O,g8,d F M,g2,c9,j Q G,a G M,e F O,e F R,i5,x8,g S I,h A R,q9,c K I,c K J,t9,h Q R,i D F,b E O,h T R,d K G,d L E,u6,f6,c O B,d F G,h B A,d K O,h I T,f Q I,g E R,c K O,h J E,h A B,i D K,b F B,i B B,d K R,c K R,i G T,h I J,i E A]),
  ([P B E K,N A B D],[a8,a4,a2,a3,a5,a0,a1,a7,b4,j M E,j M J,j Q E,h3,b0,b2,b8,d7,c0,h4,c J S,g1,h6,e F O,c9,y1,x9,b B O,g2,i5,e E G,j4,q0,e M D,w1,g R D,m8,g S I,h M E,x8,g0,d D O,i4,i7,i E M,t9,q9,e F R,j Q I,d K G,h Q R,j O A,u6,y9,g E R,c O M,a O J,j F I,a O I,b R A]), ([N E K Q,N L M Q,N D F G,N B E K,P B D L,N J K S,P I O R],[a2,a3,a5,a0,a1,b4,b I G,g1,b2,c0,j O A,h D B,b A B,f Q M,t3,c O M,u6]),
  ([N M Q R,N D G J,P B D L,N B F J,N L M Q],[a8,a6,a4,a2,a3,a5,a0,a1,c O M,c M E,b0,b2,f Q S,e S K,h6,b F K,e Q F,d E E,c M I,e M J]), ([N A B D],[a8,a4,a2,a3,a0,a7,b4,j M E,j M J,j Q E,j Q J,h3,b0,b8,c0,h4,d D I,c9,y1,x9,e E G,j4,q0,e M D,w1,x2,g R D,m8,h M E,g0,i4,b F Q,i E M,i9,l3,d E K,j Q I,e M Q,g M I,a O I,b R A,j Q K,d S D,f D Q,j Q L,e S D,u6,i5,j2]),
  ([N J K S,N E K Q,N D F G,P M Q R],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,d5,b6,a J D,e3,f2,b0,g1,b2,d7,c0,c1,a A S,n8,y0,h6,h A R,e2,h D B,i F B,u6,a A O,d T R,e T L,i5,g S J,b D Q,b J M,a E L,t3,h Q R,c K L,f G I,b I F,m3,g R R,h7,f8,a Q J,o7,f I J,h B I,c J F,c F M,f I G,i G A,c E L,c L L,f I S,f B R]), ([P B D L,N D F G,P M Q R],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,d5,b6,q4,f2,b0,g1,b2,d7,c0,f F Q,c1,l8,h6,e2,b K T,e S D,d T G,v2,g S J,f F K,f F O,d S D,j Q O,e M D,g7,h Q K,d2,q9,i K F,l6,d S S,d R L,c L K,f B R]),
  ([P E J K,P J K S,P B D F,P M Q R,P G I O],[a6,a4,a2,a3,a5,a0,a1,b4,d5,q4,b0,b2,c0,l8,h6,e M D,e2,b K T,z9,g7,d2,i K F,d R L,e Q A,f B R,c L K]), ([N E J K,N D F G,P M Q R],[a6,a4,a2,a3,a5,a0,a1,b4,d5,e8,f2,b0,b2,c0,y0,e2,d I J,e T L,h I G,g R R,i D D,c K L])
]
private def rsT20 : List (List Lit × List Cid) := [
  ([N D F G,P M Q R],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j Q Q,j Q S,b6,q4,f2,b0,g1,b2,d7,c0,y2,c1,l8,h6,j Q R,e2,b K T,a Q T,i F B,u6,j Q O,e S D,e Q L,d S D,i5,g S J,a D R,f D M,e7,t3,f B R,g I S,b I F,c L L,b T B,f8,i G A]), ([P E K Q,N G L O,N E K M,N J K M,P E J K,P D F G,P K Q R],[a8,b7,a2,a3,a0,a1,a7,b4,d5,v2,o0,b8,c0,u1,t0,d S D,e J M,z9,a D R,a K M,i6,g D G,d D Q,c9,i O T,d9]),
  ([N F I L,N B D G,N G J M,N J M Q,N D K M],[a2,a0,a1,a7,d9,v3,b8,c T A,g G B,t3,c B T]), ([N G I O,N A E J,P G I Q,P K S T,P M Q R,N J M Q,N I L R],[a8,a6,b7,a2,a3,a5,a0,a1,a7,b4,d5,j Q T,b T S,b6,q4,y6,m1,m6,b2,d7,c0,o0,c1,l8,j6,f D A,e2,t0,a S O,b K T,t4,d T R,e I J,e L M,e S D,y5,f I T,a O O,a T B,c B T,j R B,g J G,f L S,f M Q,f I E,d J R,f L Q,g L L,b T R,f R Q,g F Q,f B G,f K L,d L E,f I B,h J R,g I D]),
  ([N B D E,P L O R,P O R S,P K S T,N A K M,P E L M,P B F J,N D E J,N E K L],[a3,a0,c B K,f K L,i9,f B I,d O O,f I O,h J M,z0]), ([P D E K,P E J L,P E J M,P O R S,N B D G,P D G L,P Q R T,P M Q R,P B D E,P K S T],[a8,a6,a4,a2,a3,a5,a0,a1,b4,d5,j Q T,e B G,b6,q4,e A T,b0,b Q E,d I Q,c1,d T Q,h J Q,i5,h J R,h J I,f I B,g G F,g I E,c S A,g I F,c D I,h T O,i A K,h L E,g F K,i K J,c R Q]),
  ([N D E K,P D G L,N E K M,P D F G],[b7,a1,g E M,v2,e0,g D G]), ([P B D E,P O R S,N J K S,P E J M,N B D G,P Q R T,P M Q R,P E J K],[a8,a2,a3,a5,a7,d5,e R R,j Q T,d D T,q4,d7,a A R,o7,d T Q,e L L,e S B,f I G,g F R,h Q R,c D E,j R G,j R F,c E L,g D D,i G A,c R O]),
  ([N F G L,N A E J,N D K M,N J K S,P O R S,N B D E,N G L O],[a8,a6,a3,a1,c F A,c R O,b6,f K L,i G A,c1,b T R,g F Q]), ([N E J L,N B D E,P K Q R,P F G L,N D K L,N A E J,N F L O,N J K S,P O R S],[a2,a0,d5,a D S,b T R,c T S,i G A,c A A,c F M,f F F,i9,f L I,z5,g K O,d J R]),
  ([N A E J,N J K S,P M Q R,P E J K],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,d5,j Q T,d D T,b6,q4,b0,b2,b8,d7,c0,o0,y4,c1,l8,e R E,e2,i F B,u6,t0,g2,b K T,d T R,e L M,e S D,c R E,b T S,y5,a D M,a O O,g F R,g G A,v2,a S O,h Q O,h Q R,b G R,b T J,j R A,j R D,a Q J,t3,h B I,b I F,d2,f8,j R I,j R J,j R K,g F Q,h B S,c F K,c T J,j R E]), ([P O R S,P E F I,N G J M,P A E J,N A K M,N F L O,P K Q R,N J K S,P D E J,N D K M,N J M Q],[a8,a6,b7,a2,a0,a1,b4,d5,i F A,b6,a E L,c T S,b2,c0,c R B,c1,h Q R,b J M,t3,f I S,c T A,b A S,g S L,g S O,g S S,f G Q,i G A,a K T,f G R,f I M,c F M,c R O,a K S,d Q S,f I E,g L L,f L O,i9,a B D,f E R,f I I,g K O,c E Q]),
  ([N J L O,P J L R,P L R S,P K S T,P E J M,N D K M,N B D J,N E J L],[d5,c D O,c E L,g Q Q,f Q D,d J T]), ([N B D E,P A E J,N A K M,N B E F,P K Q R,N D K M,N J K S,N E K Q,N G J M,N J M Q],[a8,a6,b7,a4,a2,a0,a1,a7,b4,d5,b D R,d D T,b6,a E L,i8,c B E,j7,b8,d7,c0,b D Q,c1,h Q O,h B I,i F B,f I S,b G R,c B J,d F M,j R M,d A F,f8,b B K,h D J,b I F,g T E,g T I,g T L,h B E,t3,i G B,a K T,f G R,f I M,m6,c S M,a K S,d Q S,f G Q,f I E,j R O,g L L,f L Q,t4,a B D,f A R,f I F,g D Q,c E D]),
  ([N J K S,P E J K,P M Q R],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j Q T,j R L,b6,q4,b0,b2,b8,d7,c0,u1,y4,a D R,c1,l8,e2,u6,a E Q,g2,d S A,b K T,d T R,e L M,b J M,i5,d S D,f I S,h Q O,h Q R,j R Q,d I B,o7,f I B,m3,c J B,c J D,c J F,g D D,a Q J,i G B,a D T,c R O,h B I,c S M,d S I,i G A,c8,w4,f8,g I B,c B Q,h O S]), ([N B D E,N D J L,P B F G,P G L M,P M Q R,P E J K,N E J L],[a4,a2,a3,a5,a0,a1,a7,b4,d5,j R R,a R T,c B J,i8,j7,q4,b2,b8,c0,e G F,c B K,d M R,e I Q,e J D,l8,e2,e T G,a K L,d A O,c9,b K T,i J F,i K F,o5,b L G,b G G,d9,e J M,e J A,v8,d2,x4,d F K,f L Q,h B E,h R M,t4,g T D,f A R,e I O])
]
private def rsT21 : List (List Lit × List Cid) := [
  ([P B D E,P G L M,P E J K,P M Q R,N E J L],[a4,a2,a3,a5,a0,a1,a7,b4,d5,j Q T,j R R,q4,b2,b8,d7,c0,a A R,o7,o0,u1,y4,a S L,e K B,l8,e R E,e2,d K L,t0,g2,a S K,b K T,c9,e S D,a G I,d I O,z9,d9,g E I,g E M,h Q K,h Q L,w4,c D E,c E G,c B Q,y5,o6,d R L,h M M,i K F,d2]), ([N F G L,N E J L,P M Q R,P E J K],[a4,a2,a3,a5,a0,a1,a7,b4,j Q T,j R R,q4,e0,b2,b8,d7,c0,e K B,l8,e R E,j R T,e2,e T G,b K T,c9,j7,c B J,z9,b G G,e J D,h Q K,i K F,c F A,v8,d F K,j R S,g T I,e L J]),
  ([N E J L,P E J K,P M Q R],[a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j Q T,j R R,j S A,q4,c Q L,b2,b8,c0,e K B,g D D,g D L,l8,e R E,e2,e T S,o7,e J D,o5,b K T,c9,j7,i K F,e I R,b G G,v8,d2,d F K,g T I,g7,e L J,m6,f L O]), ([P E J K,P M Q R],[a8,a6,a2,a3,a5,a0,a1,a7,b4,d5,j Q T,j R R,j S B,b6,q4,b2,d7,c0,o0,a S L,e K B,c1,l8,e R E,e2,t0,a S K,a S Q,b K T,b D E,d T R,e L M,e S D,e R Q,f I S,g F Q,g G A,h Q R,y5,a J R,j R A,c D E,h B S,j R G,c F K,d I O,c B G,f K L,i9,m6,f B I,h B L,d O O,d2,i K F]),
  ([P M Q R],[a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j Q T,j S D,q4,b0,b2,b8,d7,c0,u1,y4,e8,l8,g R D,l6,e2,g R I,a E Q,g2,b K T,e0,d T R,e T L,g R R,g R T,c9,d9,e5,i8,c D T,d I B,d I J,f I B,c I F,m3,h I G,h I S,h Q K,i B Q,i D D,g I G,d T G,h M M,f F Q,b I F,c D R,f8,i D A]), ([N D E K,P Q S T,P J K Q,N E J T,P O R S,N E K M,P D I L],[a6,a5,a1,d5,j3,g E O,f9,b9,w0,d T J,h K R,f F Q,g G T,y2]),
  ([P D E K,P G L O,P G L R,N G K S,N G K R,N E J K,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,a K O,c Q F,b0,b E I,b2,b8,d7,c0,d I L,d I O,f D T,a J K,n7,g R D,h I T,d T E,g2,c I Q,h Q K,c9,d I B,d T G,f9,b9,b E F,h E D,i B S,c I O,d F M,a R K,h S J,i A D,d F G,d T J,i K Q]), ([P O R S,N M Q S,P M O R,P J K Q,N E J T,N D E K,N E K M,P D I L,P G L O,N G K S],[a7,j S F,i D F,i K Q,d F G]),
  ([N I L M,N D E K,N E J S,N E J Q,P G L O,N G K R,N E J T,N G K S,N E J K],[a6,a4,a2,a3,a5,a0,a1,b4,d5,j3,b0,b E I,w9,d9,d E M,f9,c0,b9,g R D,e5,h A Q,i D E,h Q J,v5,j S I,j K O,d T G,h I Q,f F Q,g G T,y2]), ([N F I O,N D F L,N E J K],[a8,a6,a4,a7,d5,c S E,v5,b A T,e5,c8,x9,d J F]),
  ([N G L O,N E J Q,P B D E,N E J K],[a6,a4,a2,a3,a5,a0,a1,d5,j3,e8,b0,b2,a J K,l6,h A Q,g2,b A K,q9,e0,d I B,b A J,u1,m3,c8,g R T,h A J,d T E,c T O,f D T,g E K]), ([P I L M,N E F I,N A J K,N G K M,P F I L,N E K M,N D E K],[a4,a0,a7,d5,h M D,g E O,b0,c D J,f E I,f B A]),
  ([P F I O,N A J K,N E J Q,N E J S,N E J K,P B D E,N D E K,N E J T],[a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,j S L,a S B,e8,b0,b2,v3,c0,f F Q,a J K,g R J,g T S,h I G,h A Q,e5,y2,g2,l0,h R D,d I B,j S M,c I I,f9,e9,b9,q6,g G T,h I M,h I Q,j S J,j K O,h K O,i D A,i K E,d F G]), ([N F I O,N D E K,N G J R,N E K M,N E J K],[a6,a4,a3,a0,j3,j S K,v5,b0,g E K,e5,g R D,l6,c T O,a M G,j K G]),
  ([N D E K,N E J T,N E J Q,N E J S,N E J K,P B D E,N G J R],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,j S L,a S B,e8,c Q F,b0,b2,d7,c0,a S A,a J K,n7,g R D,g R J,h I G,h A Q,a L G,g2,c I Q,h Q K,l0,j S Q,c J M,d I B,j S O,c I I,d T E,d T G,g S A,w9,f9,e9,b9,q6,h I R,h I M,j K O,i D A,j S F,d F G,i K Q]), ([P D E J,P B D E],[a6,a4,a2,a3,a0,a7,b4,d5,a J K,b0,d7,o7,d I F,d I G,d I I,d I J,d I K,g2,g R J,j S L,h E K,d I B,l0,h A K,j S R,c I I,c I L,d I M,d I O,c Q Q,h I M,j S G,a R O,a R Q])
]
private def rsT22 : List (List Lit × List Cid) := [
  ([P J K Q,N E K Q,P E J K],[a S E,a S F]), ([P L M Q,P O R T,N Q S T,P G L M,N G J S,N D K Q,P D I L],[a1,i B S,g L J,i K Q,f9]),
  ([P G L O,P E J Q,N D K Q,N E K T,N E K S,P A B E,N D E G,N E K Q],[a8,a4,a2,a3,a5,a0,a1,a7,b4,j3,a S D,b0,b E I,b2,b8,d7,c0,h A R,h I T,g8,h B O,h J L,b F K,c I L,h R S,h S B,d E E,d F M,f6,c O B,d F G,h T R,d K O,h L G,j T A,b9,d G O,f Q K,h J K]), ([N L M Q,N J Q R,N D E J,N E K S,N G J Q,N G L O,N D E G,N E K M],[a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,c M K,e8,b0,b2,b8,d B L,b9,i5,g8,x8,g S K,d B D,c9,c R O,j0,h0,h R T,c D E,f8,g E F,z3,h J K]),
  ([P E J Q,N E K Q,N D E J,P A D E,N E K S,N D E G,N E K M,N D K Q,N E K T,P A B E],[a8,a6,b7,a4,a2,a3,a5,a0,a1,b4,d5,j T B,b6,b0,c0,m3,c1,h A R,h J L,a Q J,j T D,h B G,h B M,h B R,h7,c T M,e0,g D D,f2,g1,f G I,h R T,a E L,f8,d T Q]), ([N G L M,N L Q R,N E K Q,N D E J,N E J Q],[a8,a6,a4,a0,a1,b4,d5,j3,c J J,b6,b0,c M L,c Q E,e0,d B K,d B L,b J R,c1,g G K,a Q J,b J T,h A M,h A E,a S T,g D D,h7,c J F,f2,g1,f G D,h S O,a E K,f8,d T L]),
  ([P L M Q,N E K Q,N B K Q,P G L M,N D E J,N E J Q],[a8,a6,a4,a3,a0,a1,d5,g A E,a L D,g G O,b6,e8,b0,y2,c1,a S F,a F T,g K B,h Q J,h0,d R D,t0,f F D,a M M,h A E,h7]), ([P D E K,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,a F E,j S S,b6,c M S,e A T,b0,b2,b8,c0,a A R,d I L,d I M,d I O,d I Q,f D D,a K O,c1,h6,i5,a A Q,c Q Q,b3,g2,d B D,d J S,g0,a J T,b J F,a O S,d M G,j T E,a S S,a S T,a K R,a L A,c J F,c J M,c J Q,g A G,a T L,h J O,j T F,i Q M,j T G,d R D,b9,f R E,g E G,c D J,a F Q,f B A,h0,g S E,t0,x9,a M L]),
  ([N E K M,N A E F,P F I L,P I L M,N D E K],[a7,d5,g S I,g E O,f B A,c D J]), ([P I L M,N F K M,P E J K,N D E K],[a8,a6,a4,a2,a3,a5,a0,a1,a7,d5,c M S,b0,b2,b8,g8,c9,d R D,i6,h4,f2,x9,j T J,d S A,a D R,f D M,f B T,g F A,c D J]),
  ([P G J K,N F G L,N A E K,P E F K,P L M Q,N D E K],[a8,a4,a2,a3,a0,a1,b4,d5,c G K,f D S,i6,c0,j4,f F M,f2,g0,y2,f D M,e Q L,g I R]), ([P G L M,P I O R,N D E Q,N D E S,P L O R,P E J K,N A E K,P E F K,N D E K],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,a D R,b6,c M S,b0,b2,c0,c1,f B T,h6,e Q K,e M F,c D J,j T K,l0,d9,e9,b9,q6,e O E,g K A,j T L,a M R,c M E,h Q J,y5,z9,c B T,c D B,h R I,h S G,g Q G,e O T,g Q I,c L K,w2,f B R,f2,c B Q,g J M,h O D]),
  ([P D F G,N L Q R,P F G L,N A E K,P I O R,N D J L,N D E Q],[a6,a0,d5,g J O,g D L,h S O,f D O,m6,f L O]), ([P J K Q,P I O R,P K R S,P F G L,N A E K,N D J L,N D E Q,P E J K],[a8,a6,a4,a2,a3,a0,b4,d5,a D R,d D G,b0,c0,h6,j4,z9,b K K,j T O,f2,g1,f B R,h R I,c L K,e O T]),
  ([N D F G,P D G M,N F K Q,P I O R,N A E K],[a0,d5,j3,f2,g1,f D M,h S Q,g I M]), ([P E K M,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,j S S,j T I,b6,b0,b2,c0,e8,c1,h6,d S A,g8,a Q T,a D R,b F K,d D K,e Q K,d E E,h K K,j T K,b J F,x3,f9,e9,b9,e S B,h I A,h M B,q6,j9,f8,a L L,d J D,g K B,j T M,b E I,c M L,e0,b E G,a O B,j T Q,y5,g0,c D G,e Q L,j T R,g D D,j T O,e R O])
]
private def rsT23 : List (List Lit × List Cid) := [
  ([P I O R,P D G K,P B D E,P G I O,P D F G],[a6,b7,a2,a3,a5,a1,b4,d5,j S S,j T I,j T S,a M B,b I G,c0,u1,e8,i6,v2,g E J,g7,h R I,j T K,a S F,z9,d9,e9,h S G,u3,i J I,q6,c B Q,h J T,d I S,g J L,g J M,h R T,h O D,h M A,g Q G,d J D]), ([N E S T,P G L O,N G J Q,P M O R,P Q R T,P E J K,P J K Q],[a5,a7,a S F,h L T,h M A,q7,h S B,d F G]),
  ([N A E K,P D F G,P B D E],[a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,j S S,j T I,j T S,o0,b0,b2,b8,c0,e8,i6,v2,j R G,t0,i5,a D R,g8,f F K,g D J,c M L,y5,b D B,c9,y2,i Q M,c B T,c D E,c D F,f1,f9,e9,b9,z9,j T T,i J I,b G M,f8,d F M,w0,h T L,e R J,b J A,e K I,l A A,d J D,g Q F,g Q J,i D A,i K Q,d F G]), ([P O R S,P D F G,P B D E],[a6,a2,a3,a5,a0,a1,a7,b4,d5,j3,j S S,j T I,j T S,l A B,o0,b2,b8,c0,a A R,e8,i6,j R G,t0,a D Q,g8,c M L,c9,i Q M,f9,e9,b9,d T G,b3,w0,i J I,b J B,d L A,d R I,d S E,b J A,f Q R,y5,e K I,a F T,c D E,y2,l A A,d J D,g Q F,g Q J,i D A,i K Q,d F G]),
  ([P G I O,P D F G,P B D E],[a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j S S,j T I,j T S,l A D,o0,b0,b2,b B S,e8,i6,f8,t0,i5,g8,h R I,j T T,b D B,c9,f1,e9,y5,q6,d R K]), ([P D F G,P B D E],[a6,b7,a3,a5,a0,a1,d5,j S S,j T I,j T S,l A E,u1,e8,v2,y6,h M F,j6,j T K,c B Q,d9,u3]),
  ([N E K Q,N A E J,P L M Q,N D E K],[a8,a6,a1,d5,g G T,b6,y2,c1,f F E,h B R]), ([N A E J,P I O R,P B D F,N E K L,N D E K,P E F K,P G I O,P L M Q,P K R S],[a8,a6,a4,a2,a3,a0,a1,b4,d5,l A G,b0,c0,f B R,h6,c L K,e O T,h R I,j4,g0,d S D,e Q L,f D M,f F K,g I R,y2]),
  ([P I O R,N D E K,N D J L,P B D F,P F G K,P G I O,P E J K,N E K L,P E F K],[a8,a4,a2,a3,a5,a0,a1,b4,d5,j3,b0,b2,c0,e Q K,j T K,e9,b9,q6,l A I,a D R,d R K,h R I,a T T,d R D,j4,d J G,g0,a M M,d S D,h7,g G T,h B G,y2,f F D]), ([P A E J,P M O R,P O R S,P L M Q,N D E K,P B D F,P E J K],[a8,b7,a4,a2,a3,a5,a0,a1,b4,d5,j3,a D R,d R F,d T Q,w0,b0,c0,b F K,a E L,d R I,h6,d E E,f G I,g0,h7,d S D,h M R,g G T,h B F,h B G,d J G,y2,c L M,f F D,i G D,d R E]),
  ([P B D E],[a8,a6,b7,a4,a2,a3,a5,a0,a1,b4,d5,j3,j S S,j T I,j T S,l A F,b6,b0,b2,c0,e8,v2,f2,g1,c1,h6,i5,g8,g E Q,a Q T,b D B,e Q K,c K D,j T K,l A J,f9,b9,f8,w0,l A K,f B R,l A G,c L K,e O R,g0,d S D,e Q L,f D M,f F K,g I R,y2]), ([N D E K,N J K Q,P M O R,P E J K],[a4,a2,a3,a5,a0,b4,x7,a K M,y0,c B L,f K L,f2,e S B,m6,i6,f8,g7,b I G]),
  ([P I O R,P G I O,P E L M,P F I L,P K Q R,N A B F,N E K Q,N J K R,P L M Q],[a4,a2,a3,a0,d5,x7,h R I,b I G,i9,i8,f K R,h B E,d J R,t4,g K M,f L J]), ([P G J K,P F I O,P D E J,P K Q R,P M O R,P O R S,P B F G],[a8,a4,a3,d5,j3,x7,e G B,e G F,f K R,i8,b F K,i G D,d J R,d E E,g S O,g K L]),
  ([N I O R,P E L M,P L M Q,P B F G,N J K Q,P D E J,N A F I],[a8,b7,a5,a1,b4,d5,x7,c A K,g0,i4,f8,f9,e L L,l A Q,a O O,h Q J,e0,f L I,z5,g K M,d J R]), ([N J K Q,P L M Q,N A E J],[a8,a6,a4,a2,a3,a0,a1,a7,b4,x7,b T Q,g0,d D O,i4,b6,b8,c0,c B B,c B E,d9,f9,c1,b L J,g2,l A M,a D M,e J M,h B G,h B R,c F L,a D S,c B J,f F J,f F F,b T T,e J A,i9,l A R,l A O,b B Q,m1,b T J,f F I,h B M,e0])
]
private def rsT24 : List (List Lit × List Cid) := [
  ([N G I O,P L M Q,N A E J],[a8,a6,a2,a3,a5,a0,a1,a7,b4,d5,x7,l A S,b6,b T M,y6,m1,m6,b L T,b B R,b8,c0,c1,j6,d S K,f D A,f K L,g8,t4,a B S,e J E,c9,b S S,b T R,f F I,d9,w5,c R O,f M K,f L Q,f S E,g Q E,d K B]), ([P D E J,P G I O,P E J K,P J K Q],[a4,a3,a5,a0,a1,a7,b4,e I S,e I Q,b0,b B S,j4,c9,f9,e9,w0,q6,f8,e J A,h R I]),
  ([P O R S,N D E J,P E K Q,P J K Q,P M O R],[a6,a4,a3,a5,a0,x7,e S B,w0,c B B,f K L,c B L,e O R,i9,d O J,c F J,f B I]), ([P L M Q,N A E J],[a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,x7,l A S,l A T,b T M,b0,b L T,b8,c0,y0,c B B,b3,l B A,j4,g8,z9,f2,g2,f K L,c9,h Q E,o0,a J T,i9,f9,e9,c E T,c B G,l B B,q6,f8,h G O,h R I,h S G,e K R,g J M,c F J,d O R,f B I]),
  ([N A E J],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,x7,l B D,b T M,b2,b8,d7,c0,y0,i8,c B B,c B D,c B E,c T O,d B L,b9,g8,f2,g2,e Q K,c9,o0,a D M,j T K,t1,t0,e J K,g0,h0,g S I,g S K,e J M,c A I,c F E,c S J,c B G,h B I,o8,f B B,e1,b R M,d Q R,d Q S,f Q B,g F O,g L I,b T J,b T K,h S R,g K K]), ([N O R S,P D E G,N D K Q,P G I O,N G M R],[a4,b4,j3,x7,d A F,f8,j7,h S Q,h D E,g K K]),
  ([N L M Q,N F L O,P K Q R,P E G K,N E K M,N J K M],[a8,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,x7,b F K,b0,b2,b8,c0,b M K,c T O,b9,y0,i8,c B B,d E E,i5,b M I,d G Q,g S K,c9,c8,g S I,g2,c B G,e M D,w1,g F B,b A S,c A I,c F E,c S J,c S M,d D T,h0,o8,a G S,i E T,e1,d L J,f K R,d Q R,d Q S,b R M,d J T,g G B,f Q B,g Q M,c B T,g Q O,f7,i B O,z3,c T D,i G T,i K L]), ([P G J K,N A B F,P G I O,P F I L,N E K Q,P K Q R,N I O R,P L M Q,P O R S],[a8,a6,a2,a3,a5,a0,a1,b4,d5,j3,x7,b6,e S L,e S K,i9,a B A,c1,i4,b F K,e G F,e G G,f K L,f K R,f K O,b J G,f9,d E E,i F S,d J R,t0,i G D,l A Q,g K L,h0,b B D,t4,c T A,c T D,g S Q,o3,n1,g L F,i K Q,c B G,g L G,c D A,i G Q,c Q E,i A M,g K J]),
  ([N A B F,N I O R,N J K Q,P G I O,N E K Q,P L M Q,P O R S],[a8,b7,a4,a2,a5,a0,a1,d5,x7,g0,i4,i9,i8,d9,f9,l B I,e L L,g7,h Q J,a O O,c T A,e0,g S S,f L I,z5,g K M,d J R]), ([N I O R,P G I O,P O R S,N J K Q,P E J K],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,b4,j3,x7,l B E,g0,b6,b0,b2,b B S,d7,c0,i8,c B B,c B E,a D R,d R F,c1,g2,d S A,d S D,b F K,a R G,h A R,h B I,d E E,l B G,d R M,h B G,h R A,l B J,c B J,c F L,c T M,d9,d T Q,e L L,a E L,a O O,f G L,f F A,c F G,d Q S,g S S,g K L,g K M,g S O,f E R,i G D,d M R]),
  ([P G I O,P O R S,N J K Q,P E J K],[a8,a4,a2,a3,a0,l B K,b0,b I G,i F A,g7,e M D]), ([P O R S,P E J K,N J K Q],[a8,a6,a4,a2,a3,a5,a0,a1,a7,d5,j3,x7,l B E,l B L,g0,d D Q,b6,u7,b2,g9,d7,c B B,a D R,d R F,y6,b B R,m1,m6,c R B,c1,c5,g2,d R T,d S A,b A J,i F A,a R G,c B K,d R L,d S M,l B G,a K L,b L O,h Q G,i Q M,o5,d F S,e0,e L I,f L O]),
  ([P J K S,N I M Q,P L M Q,P K Q T,P B F G,P F G L,P E J K,P D E J],[a8,a6,a1,d5,a K M,e J D,b6,a K L,b L O,c1,o5,d F S,f L O,e L I]), ([N G J K,P F G L,P A F G,P E J K,P B F G,N J K Q],[a6,a4,a2,a3,a0,a1,a7,b4,d5,j3,x7,l B E,d A Q,d A R,l B M,j8,g9,c0,i Q M,j7,f K L,f L I,d A F,h8,c5,d B L,h Q G,d R M,b I B,l B O,f M J,d F T,i F S,i F T,d F S,h E G,g K M,d Q S,g Q S,f D I,d K D,f E L,f S F]),
  ([P F G L,P B F G,P A F G,P E J K,N J K Q],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,j3,x7,l B E,l B M,l B Q,g0,b6,b0,b2,g9,c0,j7,f L I,a D R,d R F,d A F,d S M,e1,c1,c5,d S A,d S D,b F K,d Q S,x8,h A S,d E E,d B L,b J F,g K M,i G B,h E G,h S M,i F T,d F T]), ([N G I O,P E J K,N J K Q],[a8,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,x7,l B E,g0,y6,m1,m6,g1,b2,b B R,c0,c B B,a D R,d R F,l B R,o0,b A J,g2,d S A,e0,t0,a R G,i Q M,l B G,h0,e1,c D E,d Q S,g L G])
]
private def rsT25 : List (List Lit × List Cid) := [
  ([P E J K,N J K Q],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,x7,l B E,l B M,l B S,g0,b6,b0,b2,b8,d7,c0,y0,i8,c B B,c B E,a D R,d R F,f8,c1,f2,g2,d S A,d S D,b I G,e M F,o0,a R G,h A R,h B I,h B E,g7,h Q M,t0,h R T,l B G,e K B,h0,d R Q,h B G,h R A,i G B,c A Q,c F L,d9,h S O,h A A,a E I,a I E,e0,e1,d L J,d Q S,t4,g L G,n1]), ([N J K Q],[a6,a4,a3,a0,a1,j3,l B T,b0,g R D,l6,i Q M,e0]),
  ([N E J K],[a6,a4,a2,a3,a5,a0,a1,a7,b4,d5,j3,x7,l D A,c Q K,b0,b2,g9,b8,c0,y0,i8,c B E,j7,b F T,j4,g R I,f2,e5,b G A,c B G,v3,c A I,c F E,d9,j L M,b A T,j S K,o8,c9,c T B,d A F,u4,d T E,e L B,z7,i R M,b S S,c D M,g D O,d S Q,b M K,c T O,d G M,d Q M,h R D,d G Q,g F F,g F E,g R M,f E B,f E A,f E F,g K D,x1,c B T,h S G,h S Q,i I M,g K E,d J Q,h D E,g Q L,g Q K,h D G,f Q A,f Q B,c S R,b R M,g K F,f A T]), ([P B F I],[a8,a6,a4,a3,a5,a0,a1,a7,b4,d5,j3,x7,l B E,l D A,l D B,b6,c S E,a G S,b8,j7,d R F,d R I,c1,f K M,e G D,a K M,c9,a K L,d9,f9,e9,b9,w5,w0,i J L,q6,d R M,f L Q,d A F,d R K,f M K,h D J,h R F,f S E,d F M,d K D,g Q R]),
  ([],[a8,a6,a4,a3,a5,a0,a1,a7,b4,j3,x7,l B E,l D A,l D B,l D D,b6,b0,b8,d R F,d R I,c1,j4,c F R,c9,f9,e9,b9,w0,q6,d R M,f8,d R K,c B J,h R I,d M O,y6,m6,n8,j6,a B O,t4,a B D,f A R,t7,d K J,m5,a G G,g D Q,c E D])
]

private def rupStepsT : StepTree := .node (.node (.node (.node (.leaf rsT0) (.node (.leaf rsT1) (.leaf rsT2))) (.node (.leaf rsT3) (.node (.leaf rsT4) (.leaf rsT5)))) (.node (.node (.leaf rsT6) (.node (.leaf rsT7) (.leaf rsT8))) (.node (.node (.leaf rsT9) (.leaf rsT10)) (.node (.leaf rsT11) (.leaf rsT12))))) (.node (.node (.node (.leaf rsT13) (.node (.leaf rsT14) (.leaf rsT15))) (.node (.leaf rsT16) (.node (.leaf rsT17) (.leaf rsT18)))) (.node (.node (.leaf rsT19) (.node (.leaf rsT20) (.leaf rsT21))) (.node (.node (.leaf rsT22) (.leaf rsT23)) (.node (.leaf rsT24) (.leaf rsT25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_T : checkProof initClausesT origSpecsT rupStepsT = true := rfl

private def spF0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D J, .m1T A B D J, .m3F A B D J,
  .m2F A B D K, .m3F A B D K, .m1T A B E F, .m3T A B E F, .m1F A B E J, .m1F A B G J, .m3F A B J K, .m2T A D E F,
  .m3T A D E F, .m1T A D E G, .m3T A D E G, .m3F A D E Q, .m1T A D F I, .m3T A D F I, .m1F A D G J, .m3F A D G K,
  .m3F A D G Q, .m3F A D J K, .m3F A D J Q, .m1F A E F G, .m3F A E F G, .m1F A E G J, .m2F A E G J, .m3F A E J K
]
private def spF1 : List (OrigSpec) := [
  .m3F A E J Q, .m1T A F G I, .m3T A F G I, .m2F A F G J, .m3F A F G J, .m3T A F G L, .m1F A F I J, .m3T A F I L,
  .m1F A I J Q, .m3F A J K Q, .m3F A K M Q, .m1F B D E F, .m2T B D E F, .m3T B D E F, .m1F B D E G, .m1T B D E G,
  .m2F B D E G, .m3F B D E G, .m3T B D E G, .m1F B D E J, .m1T B D E J, .m3F B D E J, .m3F B D E K, .m3T B D E K,
  .m1F B D F G, .m1T B D F G, .m2F B D F G, .m3F B D F G, .m1T B D F I, .m3T B D F L, .m1T B D G I, .m2T B D G I
]
private def spF2 : List (OrigSpec) := [
  .m3T B D G I, .m1F B D G J, .m3F B D G J, .m3F B D G K, .m1T B D G M, .m2T B D G M, .m3T B D G M, .m1F B D I J,
  .m2T B D I L, .m2F B D J K, .m1F B D J Q, .m3F B D J Q, .m3F B D J R, .m3F B D K Q, .m1F B E F G, .m2T B E F I,
  .m3T B E F I, .m1F B E G J, .m3F B E G J, .m1T B E G M, .m3F B E J K, .m3T B E J M, .m3F B E J R, .m1F B F G I,
  .m1T B F G I, .m2T B F G I, .m3T B F G I, .m2F B F G J, .m3F B F G J, .m3T B F G M, .m3T B F I L, .m3T B F J L
]
private def spF3 : List (OrigSpec) := [
  .m3T B F J M, .m3T B J K L, .m3F B J K Q, .m3F B J K R, .m3F B J Q R, .m3F B K M O, .m3F B K M Q, .m3F B K O Q,
  .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F I, .m2T D E F I, .m3T D E F I, .m1T D E F J, .m3T D E F J,
  .m2T D E F L, .m3T D E F L, .m2T D E F O, .m3T D E F O, .m2F D E G I, .m2T D E G I, .m3T D E G I, .m1F D E G J,
  .m1T D E G J, .m2F D E G J, .m3F D E G J, .m2F D E G K, .m3F D E G K, .m2T D E G L, .m3T D E G L, .m1F D E G M
]
private def spF4 : List (OrigSpec) := [
  .m1T D E G M, .m2F D E G M, .m2T D E G M, .m3F D E G M, .m3T D E G M, .m2F D E I K, .m2T D E I L, .m1F D E J K,
  .m2F D E J K, .m3F D E J K, .m3T D E J K, .m1T D E J L, .m2F D E J O, .m2F D E J Q, .m3F D E J Q, .m3T D E K M,
  .m3F D E K O, .m1F D E K Q, .m2F D E K Q, .m3F D E K Q, .m1F D F G I, .m2T D F G I, .m3T D F G I, .m1F D F G J,
  .m2F D F G J, .m3F D F G J, .m2F D F G K, .m2T D F G L, .m1T D F G M, .m3T D F G M, .m1F D F I J, .m2T D F I L
]
private def spF5 : List (OrigSpec) := [
  .m3T D F I L, .m1F D F I M, .m1T D F I M, .m3F D F J L, .m2T D F L O, .m2F D G I K, .m2T D G I L, .m1F D G I M,
  .m1T D G I M, .m3F D G I M, .m1F D G J K, .m3T D G J M, .m3T D G K M, .m3F D G L M, .m2T D G Q R, .m3T D G Q R,
  .m2T D I J K, .m2T D J K L, .m3T D J K L, .m2F D J K M, .m3F D J K M, .m2F D J K Q, .m2T D J K Q, .m3F D J K Q,
  .m3F D J K R, .m1F D J L M, .m3F D J M Q, .m2T D J Q R, .m3F D J Q R, .m3T D J Q R, .m3F D K M Q, .m3F D K M R
]
private def spF6 : List (OrigSpec) := [
  .m3F D K O Q, .m2F D K Q R, .m2T D K Q R, .m1F E F G I, .m1T E F G I, .m2T E F G I, .m3T E F G I, .m2F E F G J,
  .m3F E F G J, .m1F E F G K, .m2F E F G K, .m1F E F G L, .m1F E F G M, .m2F E F G Q, .m1F E F I J, .m1F E F I L,
  .m3F E F I L, .m3T E F I L, .m1F E F I M, .m2F E F I M, .m3T E F I M, .m1F E F J K, .m2F E F J K, .m1F E F J M,
  .m2F E F J Q, .m1F E F K Q, .m3F E F L M, .m2F E G I K, .m3F E G I K, .m2T E G I L, .m3F E G I L, .m3T E G I L
]
private def spF7 : List (OrigSpec) := [
  .m1F E G I M, .m3F E G I M, .m3F E G I Q, .m1F E G J K, .m2F E G J K, .m1F E G J M, .m2F E G J Q, .m3T E G K M,
  .m1T E G K Q, .m2F E G K Q, .m1F E G L M, .m3F E G L M, .m2F E G O Q, .m2T E I J K, .m2T E I K L, .m1F E I K Q,
  .m2T E J K L, .m3T E J K L, .m1T E J K M, .m3F E J K M, .m3T E J K M, .m1F E J K Q, .m1T E J K Q, .m2F E J K Q,
  .m3F E J K Q, .m3T E J K Q, .m3F E J K R, .m2F E J K S, .m3F E J K S, .m3F E J L M, .m2F E J M Q, .m3F E J M Q
]
private def spF8 : List (OrigSpec) := [
  .m2F E J O Q, .m3F E J O Q, .m2F E J Q R, .m3F E J Q R, .m2F E J Q S, .m3F E K M O, .m3F E K M Q, .m3F E K O Q,
  .m3F E K Q R, .m1T F G I L, .m2T F G I L, .m3T F G I L, .m1T F G I M, .m3T F G I M, .m1T F G I O, .m2F F G J K,
  .m3F F G J K, .m1F F G J M, .m3F F G J M, .m3F F G J Q, .m2F F G J S, .m3F F G J S, .m3F F G J T, .m2T F G K L,
  .m1T F G K M, .m3T F G K M, .m2F F G K Q, .m1T F G L M, .m2F F G L T, .m1T F G M O, .m2T F G M O, .m3T F G M O
]
private def spF9 : List (OrigSpec) := [
  .m2T F G Q R, .m2F F G Q S, .m1F F I J L, .m1F F I J M, .m2T F I K L, .m1T F I L M, .m2F F I L M, .m3F F I L M,
  .m3F F I L O, .m2T F I L R, .m3T F I L R, .m1T F I M O, .m2T F I M O, .m3T F I M O, .m2T F J K L, .m3T F J K L,
  .m2F F J L M, .m3F F J L M, .m3F F J M O, .m2F F J Q S, .m2F F K M O, .m1F F L M O, .m1T F L M O, .m2T F L M O,
  .m3T F L M O, .m3T F L O T, .m3T F M O R, .m3T F M Q R, .m3T F O Q R, .m1F G I J L, .m2F G I J Q, .m3F G I J Q
]
private def spF10 : List (OrigSpec) := [
  .m2F G I J R, .m3F G I J R, .m2F G I J S, .m3F G I J S, .m2T G I K L, .m3T G I K L, .m3F G I K M, .m2F G I K O,
  .m1F G I K Q, .m2F G I K Q, .m3F G I K Q, .m1F G I K R, .m3F G I K R, .m1F G I K S, .m1F G I L M, .m3F G I L M,
  .m1T G I L O, .m3F G I L O, .m2F G I M O, .m2F G I M R, .m3F G I M R, .m2F G I O Q, .m3F G I Q R, .m2T G J K L,
  .m3T G J K L, .m1T G J K M, .m2T G J K M, .m3T G J K M, .m1F G J K O, .m3T G J K O, .m2F G J K Q, .m2T G J K Q
]
private def spF11 : List (OrigSpec) := [
  .m3F G J K Q, .m3T G J K R, .m1F G J K S, .m1T G J K S, .m3F G J K S, .m3T G J K S, .m1T G J L T, .m1T G J M O,
  .m3F G J M Q, .m3T G J M S, .m2T G J O R, .m3T G J O R, .m1T G J O S, .m2T G J Q R, .m3T G J Q R, .m1T G J Q S,
  .m3F G J Q S, .m3T G J Q S, .m3T G J Q T, .m1F G J R S, .m3F G K L M, .m2F G K M O, .m3F G K M O, .m1T G K M Q,
  .m3F G K M Q, .m2T G K O R, .m3T G K O S, .m3F G K Q R, .m3F G K Q S, .m2T G L M O, .m3T G L M O, .m2F G M O Q
]
private def spF12 : List (OrigSpec) := [
  .m3F G M O Q, .m3F G M O R, .m3T G M O S, .m2T G M R S, .m3T G M R S, .m3T G O Q S, .m2T I J K L, .m3T I J K L,
  .m1T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O, .m1T I J K Q, .m2T I J K Q, .m3T I J K Q, .m1T I J K R,
  .m2T I J K R, .m1T I J K S, .m2T I J L O, .m2T I J Q R, .m3T I J Q R, .m2F I K M O, .m2T I K M R, .m3T I K M R,
  .m2T I K O R, .m3T I K O R, .m2T I K Q R, .m2T I K Q S, .m3T I K Q S, .m1T I L M O, .m3T I L M O, .m1T I L M Q
]
private def spF13 : List (OrigSpec) := [
  .m2F I L M Q, .m1F I L O Q, .m2F I M O Q, .m3F I M O Q, .m2F I M O R, .m2T I M O R, .m3T I M O R, .m2T I M O S,
  .m3T I M O S, .m1F I M Q R, .m3T I M Q R, .m1T I M Q S, .m2F I M Q S, .m3T I M Q S, .m2F I M R S, .m2T I M R S,
  .m3T I O Q R, .m1T J K L M, .m1T J K L O, .m1T J K L Q, .m1F J K M O, .m2F J K M O, .m3F J K M O, .m1F J K M Q,
  .m1T J K M Q, .m2F J K M Q, .m3F J K M Q, .m3T J K M Q, .m3F J K M S, .m1F J K O Q, .m2F J K O Q, .m3F J K O Q
]
private def spF14 : List (OrigSpec) := [
  .m3F J K O R, .m1F J K Q R, .m1T J K Q R, .m2F J K Q R, .m3F J K Q R, .m1T J K Q S, .m2F J K Q S, .m3F J K Q S,
  .m2F J K Q T, .m3F J K Q T, .m2F J K R S, .m2F J K S T, .m2F J M O Q, .m3F J M O Q, .m1F J M O R, .m3T J M O R,
  .m3F J M Q S, .m2F J M R S, .m2F J Q R S, .m3F J Q R S, .m2F J Q S T, .m2F K L R S, .m1F K M O Q, .m2F K M O Q,
  .m3F K M O Q, .m1F K M O R, .m2F K M O R, .m3F K M O R, .m3F K M O S, .m2F K M Q R, .m2F K M Q S, .m2F K M R S
]
private def spF15 : List (OrigSpec) := [
  .m2T K M R S, .m3F K M R S, .m1T K O Q R, .m2T K O Q R, .m3T K O Q R, .m3F K O R S, .m2F K O S T, .m1T K Q R S,
  .m2T K Q R S, .m3F K Q R S, .m3T K Q R S, .m2F K Q S T, .m1T L M O R, .m2T L M O R, .m3T L M O R, .m2T L M O S,
  .m3T L M O S, .m3T L M Q R, .m3T L M Q S, .m2T L M R S, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m3T L O Q T,
  .m2T L O R S, .m2T L O S T, .m3T L O S T, .m2T M O Q R, .m3T M O Q R, .m1F M O R S, .m2T M O R S, .m3T M O R S
]
private def spF16 : List (OrigSpec) := [
  .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m1T O Q R S, .m2T O Q R S, .m3T O Q R S, .m3T O Q R T, .m1T O Q S T,
  .m2F O Q S T, .m2T O Q S T, .m1T O R S T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m2F Q R S T,
  .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E J, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F L,
  .k5 A B D F M, .k5 A B D F O, .k5 A B D G I, .k5 A B D G L, .k5 A B D G M, .k5 A B D I L, .k5 A B D J L, .k5 A B D K L
]
private def spF17 : List (OrigSpec) := [
  .k5 A B D K M, .k5 A B D L O, .k5 A B E F I, .k5 A B E F L, .k5 A B E G I, .k5 A B E G L, .k5 A B E I L, .k5 A B F G I,
  .k5 A B F I L, .k5 A B F L O, .k5 A B F L R, .k5 A B G I L, .k5 A B J K L, .k5 A D E F G, .k5 A D E F I, .k5 A D E F L,
  .k5 A D E F O, .k5 A D E G I, .k5 A D E G L, .k5 A D E I L, .k5 A D E J M, .k5 A D F G I, .k5 A D F I L, .k5 A D F I M,
  .k5 A D F L O, .k5 A D F M O, .k5 A D G I L, .k5 A D G I O, .k5 A D I L R, .k5 A D J K L, .k5 A D L O R, .k5 A E F I L
]
private def spF18 : List (OrigSpec) := [
  .k5 A E F L O, .k5 A E F O R, .k5 A E G I L, .k5 A E I M O, .k5 A E J K L, .k5 A E J K M, .k5 A E L O R, .k5 A F G I L,
  .k5 A F I L R, .k5 A F I M O, .k5 A F I M Q, .k5 A F I R S, .k5 A F L M O, .k5 A F L O R, .k5 A G J K L, .k5 A I J K L,
  .k5 A I J K M, .k5 A I L R S, .k5 A J K O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F L, .k5 B D E F M,
  .k5 B D E F O, .k5 B D E G I, .k5 B D E G L, .k5 B D E G M, .k5 B D E I L, .k5 B D E J K, .k5 B D E J L, .k5 B D E J Q
]
private def spF19 : List (OrigSpec) := [
  .k5 B D E K L, .k5 B D E K M, .k5 B D F G I, .k5 B D F I L, .k5 B D F I M, .k5 B D F J L, .k5 B D F K L, .k5 B D F L O,
  .k5 B D F L R, .k5 B D F M O, .k5 B D G I L, .k5 B D G I M, .k5 B D G I R, .k5 B D G K L, .k5 B D G M O, .k5 B D I L R,
  .k5 B D I M O, .k5 B D I M R, .k5 B D J K L, .k5 B D J K M, .k5 B D L M O, .k5 B D L O S, .k5 B D L O T, .k5 B D M O R,
  .k5 B D M O T, .k5 B E F G I, .k5 B E F I L, .k5 B E F K L, .k5 B E F L O, .k5 B E F M O, .k5 B E F O R, .k5 B E G I L
]
private def spF20 : List (OrigSpec) := [
  .k5 B E G I M, .k5 B E G I O, .k5 B E G M R, .k5 B E J K L, .k5 B E J K M, .k5 B E J M R, .k5 B E M O R, .k5 B F G I L,
  .k5 B F G I O, .k5 B F G I R, .k5 B F G K R, .k5 B F I L R, .k5 B F I R S, .k5 B F L M O, .k5 B F L O S, .k5 B F L R T,
  .k5 B F M O R, .k5 B F M O S, .k5 B G I K L, .k5 B G J K L, .k5 B G J K Q, .k5 B I J K L, .k5 B I L R S, .k5 B J K Q R,
  .k5 B J L M O, .k5 D E F G I, .k5 D E F G L, .k5 D E F G M, .k5 D E F I L, .k5 D E F I M, .k5 D E F I O, .k5 D E F K L
]
private def spF21 : List (OrigSpec) := [
  .k5 D E F K M, .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F L R, .k5 D E F M O, .k5 D E F M R, .k5 D E F Q R,
  .k5 D E G I L, .k5 D E G I M, .k5 D E G I O, .k5 D E G I R, .k5 D E G J S, .k5 D E G K L, .k5 D E G K M, .k5 D E G K O,
  .k5 D E G K Q, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O, .k5 D E G M R, .k5 D E G Q R, .k5 D E I K L, .k5 D E I L Q,
  .k5 D E I L R, .k5 D E I L T, .k5 D E I M O, .k5 D E I M R, .k5 D E J K L, .k5 D E J K M, .k5 D E J K Q, .k5 D E J M O
]
private def spF22 : List (OrigSpec) := [
  .k5 D E J O R, .k5 D E J Q R, .k5 D E K Q R, .k5 D E L M O, .k5 D E M O R, .k5 D F G I L, .k5 D F G I M, .k5 D F G I O,
  .k5 D F G K L, .k5 D F G K M, .k5 D F G K O, .k5 D F G K R, .k5 D F G L R, .k5 D F G M O, .k5 D F G M R, .k5 D F G O R,
  .k5 D F G R S, .k5 D F I K L, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O R, .k5 D F I O S, .k5 D F I Q R, .k5 D F I Q S,
  .k5 D F I R S, .k5 D F J K L, .k5 D F J O R, .k5 D F L M O, .k5 D F L O S, .k5 D F M O R, .k5 D F M O S, .k5 D F M Q R
]
private def spF23 : List (OrigSpec) := [
  .k5 D F M Q S, .k5 D F M R S, .k5 D F O Q R, .k5 D G I L R, .k5 D G I M O, .k5 D G I M R, .k5 D G I O R, .k5 D G I O S,
  .k5 D G I Q R, .k5 D G I R S, .k5 D G J K L, .k5 D G J Q R, .k5 D G K M R, .k5 D G K Q R, .k5 D G K Q S, .k5 D G L M O,
  .k5 D G M O R, .k5 D G M O S, .k5 D G M Q S, .k5 D I J K L, .k5 D I J K Q, .k5 D I L R S, .k5 D I L S T, .k5 D I M O R,
  .k5 D I M O S, .k5 D I M Q R, .k5 D I M R S, .k5 D J K O R, .k5 D J K Q R, .k5 D J M O R, .k5 D J M Q R, .k5 D K M Q R
]
private def spF24 : List (OrigSpec) := [
  .k5 D L M O R, .k5 D L M O S, .k5 D L M Q R, .k5 D L M R S, .k5 E F J K M, .k5 E G I K L, .k5 E G I K M, .k5 E G I K Q,
  .k5 E G I L R, .k5 E G I M O, .k5 E G I M R, .k5 E G I O R, .k5 E G I O S, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K L,
  .k5 E G J Q R, .k5 E G K Q R, .k5 E G L M O, .k5 E G M O R, .k5 E G M Q S, .k5 E I J K L, .k5 E I K Q R, .k5 E I L M O,
  .k5 E I M O R, .k5 E I M O S, .k5 E I M Q R, .k5 E J K M Q, .k5 E J K M R, .k5 E J K M S, .k5 E J K O R, .k5 E J K Q R
]
private def spF25 : List (OrigSpec) := [
  .k5 E J K Q S, .k5 E J K R S, .k5 E J M O R, .k5 E J Q R S, .k5 E K Q R S, .k5 E K R S T, .k5 E L M O R, .k5 E L M O S,
  .k5 E L O Q R, .k5 E M O Q R, .k5 E O Q R T, .k5 F G I K L, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R,
  .k5 F G I L M, .k5 F G I L Q, .k5 F G I L R, .k5 F G I M O, .k5 F G I M Q, .k5 F G I M R, .k5 F G I M S, .k5 F G I O R,
  .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G K M R, .k5 F G K O R, .k5 F G K O S, .k5 F G K Q R
]
private def spF26 : List (OrigSpec) := [
  .k5 F G L M O, .k5 F G L O R, .k5 F G L O S, .k5 F G L R S, .k5 F G L R T, .k5 F G M O R, .k5 F G M O S, .k5 F G M Q R,
  .k5 F G M R S, .k5 F G O Q R, .k5 F I J K L, .k5 F I J K M, .k5 F I J K S, .k5 F I K O R, .k5 F I K O S, .k5 F I K Q R,
  .k5 F I L M O, .k5 F I L R S, .k5 F I L S T, .k5 F I M O Q, .k5 F I M O R, .k5 F I M O S, .k5 F I M O T, .k5 F I M Q R,
  .k5 F I M Q S, .k5 F I M R S, .k5 F I O Q R, .k5 F I O R S, .k5 F I Q R S, .k5 F I R S T, .k5 F J K O R, .k5 F J K O S
]
private def spF27 : List (OrigSpec) := [
  .k5 F J M O R, .k5 F J M Q R, .k5 F K O Q R, .k5 F K Q R S, .k5 F L M O Q, .k5 F L M O R, .k5 F L M O S, .k5 F L M O T,
  .k5 F L M Q R, .k5 F L M Q S, .k5 F L M R S, .k5 F L O Q R, .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L R S T,
  .k5 F M O Q R, .k5 F M O R T, .k5 F M Q R S, .k5 F M R S T, .k5 F O Q R S, .k5 F O Q R T, .k5 F O R S T, .k5 G J K M Q,
  .k5 G J K M R, .k5 G J K O R, .k5 G J K O S, .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q T, .k5 G J K R S, .k5 G J K S T
]
private def spF28 : List (OrigSpec) := [
  .k5 G J M O R, .k5 G J M O S, .k5 G J M Q R, .k5 G J M R S, .k5 G J O Q R, .k5 G J O R S, .k5 G J Q R S, .k5 G J R S T,
  .k5 G K Q R S, .k5 G L M O R, .k5 G L M O S, .k5 G L O Q R, .k5 G M O Q R, .k5 G M O R T, .k5 I J K L O, .k5 I J K L S,
  .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q T,
  .k5 I J K R S, .k5 I J K S T, .k5 I J L M O, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M R S, .k5 I J O Q R
]
private def spF29 : List (OrigSpec) := [
  .k5 I J O R S, .k5 I J R S T, .k5 I K O Q R, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O R, .k5 I L M O S,
  .k5 I L M O T, .k5 I L R S T, .k5 I M O Q R, .k5 I M O Q T, .k5 I M O R S, .k5 I M Q S T, .k5 I O Q R S, .k5 I O Q S T,
  .k5 I O R S T, .k5 J K Q R S, .k5 J L M O R, .k5 K O Q R S, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S,
  .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T
]
private def spF30 : List (OrigSpec) := [
  .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O Q R S, .k5 O Q R S T, .k6 A B D E G J, .k6 A B D E I J, .k6 A B D E I K,
  .k6 A B D E J K, .k6 A B D E J L, .k6 A B D E J Q, .k6 A B D E J R, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E K M, .k6 A B D E K O,
  .k6 A B D E K Q, .k6 A B D E K R, .k6 A B D E K S, .k6 A B D E K T, .k6 A B D E M S, .k6 A B D E O Q, .k6 A B D E Q R, .k6 A B D E Q S,
  .k6 A B D E Q T, .k6 A B D E R S, .k6 A B D E R T, .k6 A B D E S T, .k6 A B D F G J, .k6 A B D F J K, .k6 A B D G J K, .k6 A B D G J Q
]
private def spF31 : List (OrigSpec) := [
  .k6 A B D G J R, .k6 A B D G J S, .k6 A B D G J T, .k6 A B D J K Q, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T, .k6 A B D J O Q,
  .k6 A B D J Q R, .k6 A B D J Q S, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T, .k6 A B D K O Q, .k6 A B D K Q R,
  .k6 A B D K Q T, .k6 A B D K S T, .k6 A B D Q R S, .k6 A B D Q R T, .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E G J S, .k6 A B E G J T,
  .k6 A B E G K Q, .k6 A B E J K Q, .k6 A B E J K S, .k6 A B E J K T, .k6 A B E J Q R, .k6 A B E J Q S, .k6 A B E J Q T, .k6 A B E J R S
]
private def spF32 : List (OrigSpec) := [
  .k6 A B E J R T, .k6 A B E J S T, .k6 A B E K Q R, .k6 A B E Q R T, .k6 A B E Q S T, .k6 A B E R S T, .k6 A B F G J K, .k6 A B F G J Q,
  .k6 A B J K M O, .k6 A B J K O Q, .k6 A B J K Q R, .k6 A B J K Q S, .k6 A B J K Q T, .k6 A B J K R S, .k6 A B J K S T, .k6 A B J M O Q,
  .k6 A B J Q R S, .k6 A B J Q R T, .k6 A B J Q S T, .k6 A B J R S T, .k6 A B K M O Q, .k6 A B K O R S, .k6 A B K Q R S, .k6 A B Q R S T,
  .k6 A D E G J Q, .k6 A D E G J T, .k6 A D E G O Q, .k6 A D E J K Q, .k6 A D E J K S, .k6 A D E J K T, .k6 A D E J M O, .k6 A D E J O Q
]
private def spF33 : List (OrigSpec) := [
  .k6 A D E J Q R, .k6 A D E J Q S, .k6 A D E J Q T, .k6 A D E J R S, .k6 A D E J R T, .k6 A D E J S T, .k6 A D E K Q R, .k6 A D E K Q T,
  .k6 A D E Q R S, .k6 A D E Q S T, .k6 A D F G J K, .k6 A D F G J Q, .k6 A D F G J R, .k6 A D F G J S, .k6 A D F G J T, .k6 A D J K Q R,
  .k6 A D J K Q S, .k6 A D J K R S, .k6 A D J M O Q, .k6 A D J Q R S, .k6 A D J Q S T, .k6 A D J R S T, .k6 A D K O R S, .k6 A D K Q R S,
  .k6 A D K R S T, .k6 A D Q R S T, .k6 A E F G J K, .k6 A E F G J S, .k6 A E G I O Q, .k6 A E I J S T, .k6 A E J K O Q, .k6 A E J K Q R
]
private def spF34 : List (OrigSpec) := [
  .k6 A E J K Q S, .k6 A E J K Q T, .k6 A E J K R S, .k6 A E J K S T, .k6 A E J M O Q, .k6 A E J Q R S, .k6 A E J Q R T, .k6 A E J Q S T,
  .k6 A E J R S T, .k6 A E K M O Q, .k6 A E K Q R S, .k6 A E Q R S T, .k6 A F G J K Q, .k6 A F G J K S, .k6 A F G J K T, .k6 A F G J Q R,
  .k6 A F G J Q T, .k6 A F G J R S, .k6 A F G J S T, .k6 A F I J Q S, .k6 A F I J S T, .k6 A G J Q R S, .k6 A G J R S T, .k6 A I J Q R S,
  .k6 A I Q R S T, .k6 A J K M O Q, .k6 A J K M O R, .k6 A J K Q R S, .k6 A J K Q R T, .k6 A J K Q S T, .k6 A J K R S T, .k6 A J Q R S T
]
private def spF35 : List (OrigSpec) := [
  .k6 A K M O R S, .k6 A K M O S T, .k6 A K Q R S T, .k6 B D E G I J, .k6 B D E G J K, .k6 B D E G J Q, .k6 B D E G J R, .k6 B D E G J S,
  .k6 B D E G J T, .k6 B D E G K Q, .k6 B D E G M Q, .k6 B D E G O Q, .k6 B D E I K R, .k6 B D E J K Q, .k6 B D E J K R, .k6 B D E J K S,
  .k6 B D E J K T, .k6 B D E J O Q, .k6 B D E J Q R, .k6 B D E J Q S, .k6 B D E J Q T, .k6 B D E J R S, .k6 B D E J R T, .k6 B D E J S T,
  .k6 B D E K O Q, .k6 B D E K Q R, .k6 B D E K Q T, .k6 B D E K S T, .k6 B D E L M Q, .k6 B D E M O Q, .k6 B D E Q R T, .k6 B D E Q S T
]
private def spF36 : List (OrigSpec) := [
  .k6 B D F G J K, .k6 B D F G J L, .k6 B D F G J M, .k6 B D F G J O, .k6 B D F G J Q, .k6 B D F G J R, .k6 B D F G J S, .k6 B D F G J T,
  .k6 B D F G L M, .k6 B D F G L O, .k6 B D F I J Q, .k6 B D F I K R, .k6 B D F J K Q, .k6 B D F J Q R, .k6 B D G I K Q, .k6 B D G I K R,
  .k6 B D G I M Q, .k6 B D G I O Q, .k6 B D G J K R, .k6 B D G K O Q, .k6 B D G K Q R, .k6 B D G M O Q, .k6 B D I J S T, .k6 B D I M Q R,
  .k6 B D J K M O, .k6 B D J K O Q, .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K Q T, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J L O Q
]
private def spF37 : List (OrigSpec) := [
  .k6 B D J M O Q, .k6 B D J M Q S, .k6 B D J Q R S, .k6 B D J Q S T, .k6 B D K M O Q, .k6 B D K Q R S, .k6 B D K R S T, .k6 B D Q R S T,
  .k6 B E F G J K, .k6 B E F G J S, .k6 B E F I J T, .k6 B E G I K Q, .k6 B E G I K R, .k6 B E G I Q R, .k6 B E G I Q S, .k6 B E J K M O,
  .k6 B E J K O Q, .k6 B E J K Q R, .k6 B E J K Q S, .k6 B E J K Q T, .k6 B E J K R S, .k6 B E J K S T, .k6 B E J M O Q, .k6 B E J Q R S,
  .k6 B E J Q R T, .k6 B E J Q S T, .k6 B E K M O Q, .k6 B E K M O R, .k6 B E K Q R S, .k6 B E Q R S T, .k6 B F G J K Q, .k6 B F G J K S
]
private def spF38 : List (OrigSpec) := [
  .k6 B F G J K T, .k6 B F G J M Q, .k6 B F G J O Q, .k6 B F G J Q R, .k6 B F I M O Q, .k6 B G I K Q R, .k6 B J K M O Q, .k6 B J K M O R,
  .k6 B J K Q R S, .k6 B J K Q R T, .k6 B J K Q S T, .k6 B J K R S T, .k6 B J Q R S T, .k6 B K M O Q S, .k6 B K M O R S, .k6 B K M Q S T,
  .k6 B K Q R S T, .k6 D E G I J Q, .k6 D E G I J S, .k6 D E G I K Q, .k6 D E G I K R, .k6 D E G I K S, .k6 D E G I M O, .k6 D E G J Q T,
  .k6 D E G K O Q, .k6 D E G L M Q, .k6 D E G M O Q, .k6 D E I K Q S, .k6 D E I L O Q, .k6 D E J K M O, .k6 D E J K O Q, .k6 D E J K Q R
]
private def spF39 : List (OrigSpec) := [
  .k6 D E J K Q S, .k6 D E J K Q T, .k6 D E J K R S, .k6 D E J K S T, .k6 D E J M O Q, .k6 D E J M Q S, .k6 D E J Q R S, .k6 D E J Q R T,
  .k6 D E J Q S T, .k6 D E K M O Q, .k6 D E K M O R, .k6 D E K Q R S, .k6 D E K Q R T, .k6 D E K Q S T, .k6 D E K R S T, .k6 D E Q R S T,
  .k6 D F G J K M, .k6 D F G J K Q, .k6 D F G J K R, .k6 D F G J K S, .k6 D F G J K T, .k6 D F G J L M, .k6 D F G J L Q, .k6 D F G J O Q,
  .k6 D F G J Q R, .k6 D F G J Q S, .k6 D F G J Q T, .k6 D F G J S T, .k6 D F G K O Q, .k6 D F G M O Q, .k6 D F I J Q T, .k6 D F I M O Q
]
private def spF40 : List (OrigSpec) := [
  .k6 D F J K Q R, .k6 D F J M O Q, .k6 D F J Q R S, .k6 D F M O S T, .k6 D G I K Q R, .k6 D G I K Q S, .k6 D G I K Q T, .k6 D G I K R S,
  .k6 D G I K S T, .k6 D G I M O Q, .k6 D G I M O R, .k6 D G I M Q R, .k6 D G I Q S T, .k6 D G K M O Q, .k6 D G M O S T, .k6 D I K M O R,
  .k6 D J K M O Q, .k6 D J K M O R, .k6 D J K M O S, .k6 D J K Q R S, .k6 D J K Q R T, .k6 D J K Q S T, .k6 D J K R S T, .k6 D J M O Q S,
  .k6 D J M O Q T, .k6 D J M O S T, .k6 D J Q R S T, .k6 D K M O R S, .k6 D K Q R S T, .k6 E F G J K O, .k6 E F G J K Q, .k6 E F G J K R
]
private def spF41 : List (OrigSpec) := [
  .k6 E F G J K S, .k6 E F G J K T, .k6 E F G J L M, .k6 E F G J L O, .k6 E F G J M O, .k6 E F G J M Q, .k6 E F G J M T, .k6 E F G J O Q,
  .k6 E F G J Q R, .k6 E F G J Q S, .k6 E F G J Q T, .k6 E F G J S T, .k6 E F G K O Q, .k6 E F G L M Q, .k6 E F G M O Q, .k6 E F G Q R S,
  .k6 E F I J O Q, .k6 E F I J Q T, .k6 E F I J R S, .k6 E F I J S T, .k6 E F I L O Q, .k6 E F I M O Q, .k6 E F J M O Q, .k6 E F J Q S T,
  .k6 E F K M O Q, .k6 E F K Q R S, .k6 E F K Q S T, .k6 E F M O R S, .k6 E F M O S T, .k6 E G I K O Q, .k6 E G I K Q R, .k6 E G I K Q S
]
private def spF42 : List (OrigSpec) := [
  .k6 E G I K Q T, .k6 E G I K R S, .k6 E G I L O Q, .k6 E G I L O R, .k6 E G I L O S, .k6 E G I M O Q, .k6 E G I M O R, .k6 E G I M Q R,
  .k6 E G I M R S, .k6 E G I O Q T, .k6 E G I O S T, .k6 E G I Q R S, .k6 E G K M O Q, .k6 E G K M O R, .k6 E G K Q R S, .k6 E G K Q S T,
  .k6 E I K M O Q, .k6 E I K M O R, .k6 E I K M O S, .k6 E I Q R S T, .k6 E J K M O Q, .k6 E J K M O R, .k6 E J K M O S, .k6 E J K O Q S,
  .k6 E J K Q R S, .k6 E J K Q R T, .k6 E J K Q S T, .k6 E J K R S T, .k6 E J M O Q S, .k6 E J M O Q T, .k6 E J M O R S, .k6 E J M O S T
]
private def spF43 : List (OrigSpec) := [
  .k6 E J Q R S T, .k6 E K M O Q S, .k6 E K M O Q T, .k6 E K M O R S, .k6 E K M O S T, .k6 E K M Q R S, .k6 E K M R S T, .k6 E K O R S T,
  .k6 E K Q R S T, .k6 F G J K M O, .k6 F G J K Q R, .k6 F G J K Q S, .k6 F G J K Q T, .k6 F I K R S T, .k6 F J K M O Q, .k6 F J K Q R S,
  .k6 F J K Q R T, .k6 G I J R S T, .k6 G I K M O Q, .k6 G I K Q S T, .k6 G I K R S T, .k6 G I L O S T, .k6 G I M O Q T, .k6 G I M O S T,
  .k6 G J K Q R T, .k6 G J K Q S T, .k6 G J Q R S T, .k6 G K M O R S, .k6 G K O R S T, .k6 G M Q R S T, .k6 I K M O R S, .k6 I M O R S T
]
private def spF44 : List (OrigSpec) := [
  .k6 I M Q R S T, .k6 J K M O Q S, .k6 J K M O Q T, .k6 J K M O R S, .k6 J K M O S T, .k6 J K M Q R S, .k6 J K M Q S T, .k6 J K M R S T,
  .k6 J K O R S T, .k6 J K Q R S T, .k6 J M Q R S T, .k6 K L M R S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G B E D F, .j44 A G D E B F,
  .j44 A I B G D E, .j44 A I E G B D, .j44 A J B D F G, .j44 A J B D F I, .j44 A J B E D G, .j44 A J B E F G, .j44 A J D E F G, .j35 A J B D E G,
  .j35 A J B D F G, .j35 A J D B E G, .j35 A J D B F G, .j35 A J E B D G, .j35 A J E B F G, .j35 A J E D F G, .j35 A K B B D E, .j35 A K B D E G
]
private def spF45 : List (OrigSpec) := [
  .j35 A K B D E J, .j35 A K B F G J, .j35 A K D B E J, .j35 A K D B F J, .j35 A K D F G J, .j35 A K E B D F, .j35 A K E B D J, .j35 A K E F G J,
  .j35 A K J B D E, .j35 A K J B D F, .j35 A K J B D G, .j35 A K J B D I, .j35 A K J B E G, .j35 A K J B E I, .j35 A K J B F I, .j35 A K J B G I,
  .j35 A K J D E G, .j35 A K J D E I, .j35 A K J D F G, .j35 A K J D F I, .j35 A K J E F G, .j35 A K J E G I, .j44 A L J K B D, .j44 A L J K D F,
  .j44 A L J K E F, .j44 A L J K F I, .j44 A L J K G I, .j44 A M B D F G, .j44 A M B E D F, .j44 A M B E F G, .j44 A M B G D E, .j44 A M B K D E
]
private def spF46 : List (OrigSpec) := [
  .j44 A M B K D G, .j44 A M D E B F, .j44 A M D E F G, .j44 A M D J F I, .j44 A M D K F G, .j44 A M E F B D, .j44 A M E G B D, .j44 A M E G B F,
  .j44 A M E J F G, .j44 A M E J I L, .j44 A M F G B D, .j44 A M J K B D, .j44 A M J K B E, .j44 A M J K D L, .j44 A M J K E F, .j44 A M J K E G,
  .j44 A M J K E L, .j35 A M J B D G, .j35 A M K B D E, .j35 A M K B D F, .j35 A M K B D G, .j35 A M K B D J, .j35 A M K B E G, .j35 A M K B E J,
  .j35 A M K D E J, .j35 A M K D F G, .j35 A M K E G I, .j35 A M K F G J, .j35 A Q B D E K, .j35 A Q B F G J, .j35 A Q B F I J, .j35 A Q D B E K
]
private def spF47 : List (OrigSpec) := [
  .j35 A Q D E J K, .j35 A Q D F G J, .j35 A Q E B D K, .j35 A Q E F G J, .j35 A Q E F I J, .j35 A Q J B D E, .j35 A Q J B D G, .j35 A Q J B D K,
  .j35 A Q J B E K, .j35 A Q J B G K, .j35 A Q J B J K, .j35 A Q J B J M, .j35 A Q J D E G, .j35 A Q J D E K, .j35 A Q J E G K, .j35 A Q J F I J,
  .j35 A Q K B D E, .j35 A Q K B D J, .j35 A Q K B E J, .j35 A Q K B J M, .j35 A Q K D E J, .j35 A Q K D E M, .j35 A Q K D J O, .j35 A Q K E J M,
  .j35 A Q K E J O, .j35 A Q K F G J, .j35 A Q K J M O, .j44 B I E G D F, .j44 B J D E F G, .j44 B J D E F I, .j44 B J D F F G, .j35 B J D D F G
]
private def spF48 : List (OrigSpec) := [
  .j35 B J E D F G, .j44 B K D E E G, .j44 B K D E E J, .j35 B K D F G J, .j35 B K E D G J, .j35 B K E F G J, .j35 B K J D E G, .j35 B K J D E I,
  .j35 B K J D F G, .j35 B K J D F I, .j35 B K J D G I, .j35 B K J E F G, .j35 B K J E F I, .j35 B K J E G I, .j44 B L E G D F, .j44 B L F I E F,
  .j44 B L J K D E, .j44 B L J K D F, .j44 B L J K D G, .j44 B L J K G I, .j44 B M D E F G, .j44 B M D E F I, .j44 B M D G F I, .j44 B M D G F L,
  .j44 B M D I F L, .j44 B M D J E G, .j44 B M D J F G, .j44 B M D J F I, .j44 B M D J F L, .j44 B M D K E G, .j44 B M D K E I, .j44 B M D K F G
]
private def spF49 : List (OrigSpec) := [
  .j44 B M D K F I, .j44 B M E F D I, .j44 B M E G D F, .j44 B M E G D I, .j44 B M E G F I, .j44 B M E I D F, .j44 B M E I D L, .j44 B M E J D I,
  .j44 B M E J F G, .j44 B M E J F I, .j44 B M E J I L, .j44 B M E K D I, .j44 B M E K F I, .j44 B M E K G I, .j44 B M E K I L, .j44 B M F G D I,
  .j44 B M G I D E, .j44 B M G I D F, .j44 B M G K D F, .j44 B M J K D E, .j44 B M J K D F, .j44 B M J K D G, .j44 B M J K D I, .j44 B M J K E F,
  .j44 B M J K F I, .j44 B M J K F L, .j35 B M J D E G, .j35 B M J D F G, .j35 B M J D F I, .j35 B M J E F G, .j35 B M K D E G, .j35 B M K D E J
]
private def spF50 : List (OrigSpec) := [
  .j35 B M K D F G, .j35 B M K D F I, .j35 B M K D F J, .j35 B M K D G I, .j35 B M K E G I, .j44 B O D J F I, .j44 B O E M D F, .j44 B O J K D F,
  .j44 B O J M F I, .j35 B O K D E L, .j35 B O K D F I, .j44 B Q K M E J, .j35 B Q D E I K, .j35 B Q D E J K, .j35 B Q D E M O, .j35 B Q D F G J,
  .j35 B Q D F I J, .j35 B Q E D I K, .j35 B Q E D J K, .j35 B Q E D M O, .j35 B Q E F G J, .j35 B Q J D E G, .j35 B Q J D E K, .j35 B Q J D E O,
  .j35 B Q J D F G, .j35 B Q J D F I, .j35 B Q J D F O, .j35 B Q J D G K, .j35 B Q J D I K, .j35 B Q J D I M, .j35 B Q J D M O, .j35 B Q J E G K
]
private def spF51 : List (OrigSpec) := [
  .j35 B Q J E I K, .j35 B Q J E M O, .j35 B Q J F L M, .j35 B Q J G I K, .j35 B Q J G M O, .j35 B Q K D E G, .j35 B Q K D E J, .j35 B Q K D J M,
  .j35 B Q K D J O, .j35 B Q K D M O, .j35 B Q K E G I, .j35 B Q K E J M, .j35 B Q K E J O, .j35 B Q K G M O, .j35 B Q K J M O, .j35 B Q K K M O,
  .j44 B R J Q D J, .j35 B R D E I K, .j35 B R E D I K, .j35 B R E J K Q, .j35 B R J D I K, .j35 B R J D I M, .j35 B R J E I Q, .j35 B R Q D J K,
  .j35 B R Q D J M, .j35 B R Q E G K, .j35 B R Q E J K, .j35 B R Q E J M, .j35 B R Q F G J, .j44 D J E F E I, .j44 D J E F F G, .j35 D K E F G J
]
private def spF52 : List (OrigSpec) := [
  .j35 D K J E G I, .j44 D L J K E G, .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K F J, .j44 D L J K G I, .j35 D L E F G J, .j44 D M E G F I,
  .j44 D M E G F L, .j44 D M E G I L, .j44 D M E I F L, .j44 D M E J F G, .j44 D M E J F I, .j44 D M E J F L, .j44 D M E J G I, .j44 D M E J I L,
  .j44 D M E K F G, .j44 D M E K F I, .j44 D M E K F L, .j44 D M E K G I, .j44 D M E K I L, .j44 D M F G I L, .j44 D M F J I L, .j44 D M G I F L,
  .j44 D M G K E G, .j44 D M G K E I, .j44 D M G K F I, .j44 D M G K F L, .j44 D M G K I L, .j44 D M J K E I, .j44 D M J K F G, .j44 D M J K F I
]
private def spF53 : List (OrigSpec) := [
  .j44 D M J K F L, .j44 D M J K G I, .j44 D M J K G L, .j44 D M J K I L, .j35 D M E F G J, .j35 D M E F G L, .j35 D M J E G I, .j35 D M J F I L,
  .j35 D M J G I L, .j35 D M K E G I, .j35 D M K F G J, .j35 D M K F G L, .j35 D M K F I L, .j44 D O E J F I, .j44 D O E J F L, .j44 D O E J K M,
  .j44 D O E K G I, .j44 D O E M F I, .j44 D O E M F L, .j44 D O E M G I, .j44 D O F G I L, .j44 D O F M I L, .j44 D O G I F L, .j44 D O G M F I,
  .j44 D O J M F I, .j44 D O J M F L, .j44 D O J M G I, .j35 D O E G I K, .j35 D O J J K M, .j35 D O K F I L, .j35 D O K G I L, .j44 D Q E F L M
]
private def spF54 : List (OrigSpec) := [
  .j44 D Q E G L M, .j44 D Q E I F O, .j44 D Q E I L O, .j44 D Q E J M O, .j44 D Q E K F I, .j44 D Q E K F M, .j44 D Q E K L M, .j44 D Q E K L O,
  .j44 D Q E K M O, .j44 D Q F J M O, .j44 D Q F K M O, .j44 D Q G I F M, .j44 D Q G I F O, .j44 D Q G K F M, .j44 D Q G K L M, .j44 D Q G K L O,
  .j44 D Q G M F O, .j44 D Q I K F O, .j44 D Q I M F O, .j44 D Q J K G I, .j35 D Q E F G J, .j35 D Q E F I J, .j35 D Q E F I K, .j35 D Q E F I M,
  .j35 D Q E F J K, .j35 D Q E F L M, .j35 D Q E G I K, .j35 D Q E G I M, .j35 D Q E G I O, .j35 D Q E J K O, .j35 D Q E J M O, .j35 D Q E K M O
]
private def spF55 : List (OrigSpec) := [
  .j35 D Q J E G K, .j35 D Q J E G M, .j35 D Q J E I K, .j35 D Q J E J K, .j35 D Q J E K O, .j35 D Q J E M O, .j35 D Q J F G M, .j35 D Q J F L M,
  .j35 D Q J F M O, .j35 D Q J G I K, .j35 D Q J G I M, .j35 D Q J G I O, .j35 D Q J G L M, .j35 D Q J G M O, .j35 D Q J I L O, .j35 D Q J I M O,
  .j35 D Q J J K O, .j35 D Q J K M O, .j35 D Q K E J K, .j35 D Q K E J M, .j35 D Q K E J O, .j35 D Q K E M O, .j35 D Q K F G J, .j35 D Q K F G M,
  .j35 D Q K G I M, .j35 D Q K G I O, .j35 D Q K G M O, .j35 D Q K J M O, .j44 D R E J G M, .j44 D R E K L M, .j44 D R E O G I, .j44 D R E Q G I
]
private def spF56 : List (OrigSpec) := [
  .j44 D R E Q I M, .j44 D R G I F O, .j44 D R G K L M, .j44 D R G M I L, .j44 D R G Q L M, .j44 D R I K F O, .j44 D R J M F L, .j44 D R J O F L,
  .j44 D R J O G I, .j44 D R J O I L, .j44 D R J Q G I, .j44 D R K M F I, .j44 D R K M F L, .j44 D R K O G I, .j44 D R K Q G I, .j44 D R M O F L,
  .j35 D R E G I K, .j35 D R E G I Q, .j35 D R E J K Q, .j35 D R J E I K, .j35 D R J E I M, .j35 D R J E J Q, .j35 D R J G I M, .j35 D R J G I Q,
  .j35 D R J G L M, .j35 D R J I M Q, .j35 D R K E J M, .j35 D R Q E G M, .j35 D R Q E J K, .j35 D R Q E J M, .j35 D R Q G I K, .j35 D R Q G I M
]
private def spF57 : List (OrigSpec) := [
  .j35 D R Q G I O, .j35 D R Q G M O, .j35 D R Q J M O, .j35 D R Q K M O, .j44 D S K Q Q R, .j35 D S E F G J, .j35 D S E G I Q, .j35 D S J E J Q,
  .j35 D S J F I M, .j35 D S J G I R, .j35 D S K J O R, .j35 D S Q E J K, .j35 D S Q G I J, .j35 D S Q G I R, .j35 D S Q J K R, .j35 D S Q J M R,
  .j35 D S Q K M R, .j35 D S R G I Q, .j35 D S R J K Q, .j35 E K F F G J, .j35 E K J F G J, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K F J,
  .j44 E L J K G I, .j44 E L J K G J, .j35 E L F F G J, .j35 E L J F G J, .j44 E M G I F L, .j44 E M G K F I, .j44 E M G K F L, .j44 E M G K I L
]
private def spF58 : List (OrigSpec) := [
  .j44 E M I K F L, .j44 E M J K F G, .j44 E M J K F I, .j44 E M J K F L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M G F J L,
  .j35 E M J F G J, .j35 E M J F I L, .j35 E M K F G J, .j35 E M K F G L, .j35 E M K F I L, .j35 E M K G I L, .j44 E O G I F L, .j44 E O G M F G,
  .j44 E O G M F I, .j44 E O G M F L, .j44 E O G M I L, .j44 E O J K G I, .j44 E O J M F I, .j44 E O J M F L, .j44 E O J M G I, .j35 E O J J K M,
  .j35 E O K F G L, .j35 E O K J K M, .j44 E Q G I F K, .j44 E Q G I F O, .j44 E Q G K F M, .j44 E Q G K F O, .j44 E Q G K L M, .j44 E Q G K M O
]
private def spF59 : List (OrigSpec) := [
  .j44 E Q G M F O, .j44 E Q G M L O, .j44 E Q I K F O, .j44 E Q I M F O, .j44 E Q J K F O, .j44 E Q J K G M, .j35 E Q J F G J, .j35 E Q J F G K,
  .j35 E Q J F G M, .j35 E Q J F G O, .j35 E Q J F I J, .j35 E Q J F I K, .j35 E Q J F I M, .j35 E Q J F I O, .j35 E Q J F K O, .j35 E Q J F L M,
  .j35 E Q J F L O, .j35 E Q J F M O, .j35 E Q J G I K, .j35 E Q J G I M, .j35 E Q J G I O, .j35 E Q J G K O, .j35 E Q J G L M, .j35 E Q J G L O,
  .j35 E Q J G M O, .j35 E Q J I L O, .j35 E Q J I M O, .j35 E Q J K M O, .j35 E Q K F G J, .j35 E Q K F G M, .j35 E Q K F J M, .j35 E Q K F J O
]
private def spF60 : List (OrigSpec) := [
  .j35 E Q K F M O, .j35 E Q K G I M, .j35 E Q K G I O, .j35 E Q K G M O, .j35 E Q K J M O, .j35 E Q K K M O, .j35 E Q O G I O, .j44 E R G I F O,
  .j44 E R G K I Q, .j44 E R G O F I, .j44 E R G Q F G, .j44 E R G Q F I, .j44 E R G Q F M, .j44 E R G Q I M, .j44 E R G Q L M, .j44 E R I K F O,
  .j44 E R I K L M, .j44 E R J M F L, .j44 E R J O F G, .j44 E R J O F I, .j44 E R J O F L, .j44 E R J O G I, .j44 E R J O G L, .j44 E R J O G M,
  .j44 E R J Q F G, .j44 E R J Q F I, .j44 E R J Q F L, .j44 E R J Q G I, .j44 E R J Q G L, .j44 E R K M F L, .j44 E R K O F G, .j44 E R K O F L
]
private def spF61 : List (OrigSpec) := [
  .j44 E R K O G I, .j44 E R K O G L, .j44 E R K Q F G, .j44 E R K Q F I, .j44 E R K Q G I, .j44 E R K Q G L, .j44 E R K Q G M, .j44 E R K Q J K,
  .j44 E R M O F I, .j44 E R M O F L, .j44 E R M O G L, .j35 E R J F G J, .j35 E R J F G K, .j35 E R J F I K, .j35 E R J F I Q, .j35 E R J F J Q,
  .j35 E R J F L O, .j35 E R J F M Q, .j35 E R J G I K, .j35 E R J G I M, .j35 E R J G I Q, .j35 E R J G K Q, .j35 E R J G L M, .j35 E R J G M O,
  .j35 E R J G M Q, .j35 E R J I M Q, .j35 E R J J K Q, .j35 E R K K M O, .j35 E R Q G I J, .j35 E R Q G I K, .j35 E R Q G I O, .j35 E R Q G M O
]
private def spF62 : List (OrigSpec) := [
  .j35 E R Q J K O, .j35 E R Q J K Q, .j35 E R Q J M O, .j35 E R Q K M O, .j44 E S Q R K O, .j35 E S J F G J, .j35 E S J F I J, .j35 E S J F I Q,
  .j35 E S J F L R, .j35 E S J G I M, .j35 E S J G I Q, .j35 E S J G I R, .j35 E S J G K Q, .j35 E S J K M R, .j35 E S J K Q R, .j35 E S J M O R,
  .j35 E S K F G J, .j35 E S K F G M, .j35 E S K J K Q, .j35 E S K J K R, .j35 E S K J O R, .j35 E S K J Q R, .j35 E S K M O R, .j35 E S M F G J,
  .j35 E S Q F G J, .j35 E S Q G I K, .j35 E S Q G I R, .j35 E S Q I K O, .j35 E S Q J K O, .j35 E S Q J K R, .j35 E S Q J M O, .j35 E S Q J M R
]
private def spF63 : List (OrigSpec) := [
  .j35 E S Q K M O, .j35 E S Q K M R, .j35 E S Q K O R, .j35 E S Q K Q R, .j35 E S R G I Q, .j35 E S R J K Q, .j35 E S R K M O, .j35 E T J F I J,
  .j35 E T J G I J, .j35 E T J I Q S, .j35 E T J K Q R, .j35 E T J K Q S, .j35 E T J K R S, .j35 E T J Q R S, .j35 E T K J K S, .j35 E T K J M Q,
  .j35 E T K M O S, .j35 E T K Q R S, .j35 E T Q F K Q, .j35 E T Q J K O, .j35 E T Q J K R, .j35 E T Q J K S, .j35 E T Q J Q R, .j35 E T Q J R S,
  .j35 E T Q O R S, .j35 E T R J K Q, .j35 E T S F Q S, .j35 E T S J K Q, .j35 E T S K O R, .j44 F M G K I L, .j44 F M J K I L, .j44 F M J K K L
]
private def spF64 : List (OrigSpec) := [
  .j35 F M L G J K, .j44 F O G I I L, .j44 F O G M I L, .j44 F O J M I L, .j44 F O L M G L, .j44 F O L M I L, .j44 F Q G I L O, .j44 F Q G K I J,
  .j44 F Q G K L M, .j44 F Q G K L O, .j44 F Q G K M O, .j44 F Q G M L O, .j44 F Q I K L O, .j35 F Q J I L M, .j35 F Q J I L O, .j35 F Q J K M O,
  .j35 F Q K G J K, .j44 F R G I I K, .j44 F R G I L O, .j44 F R G K L M, .j44 F R G Q M O, .j44 F R I M L O, .j44 F R I Q L O, .j44 F R K O I L,
  .j44 F R M O I L, .j44 F S I K O R, .j44 F S I Q M R, .j44 F T M O Q S, .j44 G M J K I L, .j44 G M J K K L, .j44 G O J K I L, .j44 G O J K K M
]
private def spF65 : List (OrigSpec) := [
  .j44 G O J M I L, .j44 G O L M I L, .j44 G Q J K I L, .j44 G Q J K I M, .j44 G Q J K I O, .j44 G Q J K L M, .j44 G Q J K L O, .j44 G Q J K M O,
  .j44 G Q J M I O, .j35 G Q J I K O, .j35 G Q J I L M, .j35 G Q J I L O, .j35 G Q J I M O, .j35 G Q J K M O, .j35 G Q K I L O, .j35 G Q K K M O,
  .j35 G Q M K M O, .j44 G R I M M O, .j44 G R J K M O, .j44 G R J M M O, .j44 G R J O I L, .j44 G R J Q I J, .j44 G R J Q I K, .j44 G R J Q I L,
  .j44 G R J Q I M, .j44 G R J Q I O, .j44 G R J Q L O, .j44 G R J Q M O, .j44 G R K M I L, .j44 G R K O I L, .j44 G R K O I M, .j44 G R K Q I L
]
private def spF66 : List (OrigSpec) := [
  .j44 G R K Q M O, .j44 G R M O I L, .j44 G R M Q I L, .j35 G R J I K Q, .j35 G R J I L M, .j35 G R J I L O, .j35 G R J I M O, .j35 G R J K M O,
  .j35 G R J L M Q, .j35 G R Q I L O, .j44 G S J K O Q, .j44 G S J Q I R, .j44 G S J Q M R, .j44 G S J R M O, .j44 G S K O I R, .j44 G S K O L R,
  .j44 G S K Q I L, .j44 G S K Q M R, .j44 G S K R L O, .j44 G S M Q I R, .j44 G S M Q L R, .j44 G S M R I L, .j35 G S J I K Q, .j35 G S J I K R,
  .j35 G S J I L O, .j35 G S J I Q R, .j35 G S J K M R, .j35 G S J K Q R, .j35 G S J L M Q, .j35 G S J L Q R, .j35 G S J M O R, .j35 G S J M Q R
]
private def spF67 : List (OrigSpec) := [
  .j44 G T J Q R S, .j44 G T J S I L, .j44 G T J S K Q, .j44 G T M O R S, .j44 G T O Q R S, .j44 G T R S I L, .j35 G T J I K Q, .j35 G T J I K S,
  .j35 G T J I Q R, .j35 G T J I Q S, .j35 G T J K Q R, .j35 G T J K Q S, .j35 G T J K R S, .j35 G T J M O Q, .j35 G T J M Q S, .j35 G T J M R S,
  .j35 G T J O R S, .j35 G T J Q R S, .j44 I M J K K L, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j35 I Q J K M O, .j44 I R J K L M,
  .j44 I R J K L O, .j44 I R J K M O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L M, .j44 I R K Q L O, .j44 I R K Q M O, .j44 I R M Q L O
]
private def spF68 : List (OrigSpec) := [
  .j35 I R J K M O, .j44 I S J K L O, .j44 I S J K L R, .j44 I S J K M R, .j44 I S J K O R, .j44 I S J Q L R, .j44 I S J Q M R, .j44 I S J Q O R,
  .j44 I S J R L O, .j44 I S J R M O, .j44 I S K M M R, .j44 I S K O M R, .j44 I S K Q L O, .j44 I S K Q M O, .j44 I S K Q M R, .j44 I S K Q O R,
  .j44 I S K R L O, .j44 I S K R M O, .j44 I S M O L R, .j44 I S M O O R, .j44 I S M Q L O, .j44 I S M Q L R, .j44 I S M R L O, .j44 I S O Q L R,
  .j44 I S Q R L O, .j44 I S Q R M O, .j35 I S J L M Q, .j35 I S J L O R, .j35 I S J M O R, .j35 I S J M Q R, .j44 I T J K K Q, .j44 I T J K L R
]
private def spF69 : List (OrigSpec) := [
  .j44 I T J K O S, .j44 I T J K R S, .j44 I T J Q R S, .j44 I T J R O S, .j44 I T J S O R, .j44 I T K O R S, .j44 I T K Q O R, .j44 I T K Q O S,
  .j44 I T K R O S, .j44 I T K S L R, .j44 I T K S O R, .j44 I T M O R S, .j44 I T M Q O S, .j44 I T M Q R S, .j44 I T O Q R S, .j44 I T O R R S,
  .j44 I T Q R M O, .j44 I T Q R O S, .j44 I T Q S M O, .j44 I T Q S O R, .j44 I T R S L O, .j44 I T R S M O, .j35 I T J M O Q, .j35 I T J M R S,
  .j35 I T J O R S, .j35 J Q K K M O, .j35 J Q M K M O, .j35 J Q O K M O, .j35 J R Q K M O, .j44 J S Q R K M, .j44 J S Q R K Q, .j35 J S K M O Q
]
private def spF70 : List (OrigSpec) := [
  .j35 J S K M O R, .j35 J S K M Q R, .j35 J S Q K M O, .j35 J S Q K M R, .j35 J S Q K O R, .j35 J S Q M O R, .j35 J S R K M O, .j35 J S R K Q R,
  .j35 J T K M O Q, .j35 J T K M O S, .j35 J T K M Q S, .j35 J T K M R S, .j35 J T K O R S, .j35 J T K Q R S, .j35 J T M Q R S, .j35 J T Q K M O,
  .j35 J T Q K O S, .j35 J T Q K Q S, .j35 J T Q K R S, .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T R K O S, .j35 J T R K Q S, .j35 J T R K R S,
  .j35 J T S K M O, .j35 J T S K O R, .j35 J T S K O S, .j35 J T S K Q R, .j35 J T S Q R S, .j44 K R O Q M O, .j44 K S Q R M O, .j35 K S Q L O R
]
private def spF71 : List (OrigSpec) := [
  .j35 K S Q M O R, .j35 K S Q M Q R, .j35 K S R M O R, .j44 K T O Q Q R, .j44 K T Q R M O, .j44 K T Q R O S, .j44 K T Q R R S, .j44 K T Q S M O,
  .j44 K T Q S O R, .j44 K T Q S R S, .j44 K T R S M O, .j35 K T Q M O Q, .j35 K T Q M O R, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T Q O R S,
  .j35 K T S L O R, .j35 K T S M O R, .j35 K T S M Q R, .j35 K T S Q R S, .j44 L T M O R S, .j44 L T O Q R S, .j44 L T O R R S, .j44 M T Q R O S,
  .j44 M T Q S O R, .j44 O T Q R R S
]

private def origSpecsF : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spF0) (.leaf spF1)) (.node (.leaf spF2) (.leaf spF3))) (.node (.node (.leaf spF4) (.leaf spF5)) (.node (.leaf spF6) (.node (.leaf spF7) (.leaf spF8))))) (.node (.node (.node (.leaf spF9) (.leaf spF10)) (.node (.leaf spF11) (.leaf spF12))) (.node (.node (.leaf spF13) (.leaf spF14)) (.node (.leaf spF15) (.node (.leaf spF16) (.leaf spF17)))))) (.node (.node (.node (.node (.leaf spF18) (.leaf spF19)) (.node (.leaf spF20) (.leaf spF21))) (.node (.node (.leaf spF22) (.leaf spF23)) (.node (.leaf spF24) (.node (.leaf spF25) (.leaf spF26))))) (.node (.node (.node (.leaf spF27) (.leaf spF28)) (.node (.leaf spF29) (.leaf spF30))) (.node (.node (.leaf spF31) (.leaf spF32)) (.node (.leaf spF33) (.node (.leaf spF34) (.leaf spF35))))))) (.node (.node (.node (.node (.node (.leaf spF36) (.leaf spF37)) (.node (.leaf spF38) (.leaf spF39))) (.node (.node (.leaf spF40) (.leaf spF41)) (.node (.leaf spF42) (.node (.leaf spF43) (.leaf spF44))))) (.node (.node (.node (.leaf spF45) (.leaf spF46)) (.node (.leaf spF47) (.leaf spF48))) (.node (.node (.leaf spF49) (.leaf spF50)) (.node (.leaf spF51) (.node (.leaf spF52) (.leaf spF53)))))) (.node (.node (.node (.node (.leaf spF54) (.leaf spF55)) (.node (.leaf spF56) (.leaf spF57))) (.node (.node (.leaf spF58) (.leaf spF59)) (.node (.leaf spF60) (.node (.leaf spF61) (.leaf spF62))))) (.node (.node (.node (.leaf spF63) (.leaf spF64)) (.node (.leaf spF65) (.leaf spF66))) (.node (.node (.leaf spF67) (.leaf spF68)) (.node (.leaf spF69) (.node (.leaf spF70) (.leaf spF71)))))))

private def rsF0 : List (List Lit × List Cid) := [
  ([P J K Q,P E J T,N B D F,P F L M,N J K M,P K Q S,P Q S T],[a6,a4,f D A,f I G,u5,d6,g3,f1,f0,d R K]), ([N J K Q,P J K T,N J K M,N E J M,N D J M,P E F I,N M O R],[a8,a4,a2,a3,a0,a1,a R B,z8,a9,f D Q,n3,c6,y8,q5,f4,c5,f3,z1,g D G,g L I,g M L,e J O,d T B,c8]),
  ([P F I M,N F I L,N E J M,P B F G,P J K Q,P K Q T,N J K M],[a4,a3,j2,z1,e F Q,e O S,f M J,g E F,q2]), ([P E G I,N K Q S,P O R S,P I O Q,P O Q T],[a8,a6,a2,a5,a0,a1,f G F,c3,a9,x4,c4,i T I,i L M,c2,f F O]),
  ([P O Q T,P O R S,P Q S T,N M O R,N M Q R],[a8,a6,a4,a2,a3,a5,a0,a1,v7,b1,x3,d L F,z8,a9,l2,f I R,f K R,i T I,e4,h G G,h G I,d K O,f D E,f I K,i R E,f D Q,c6,e6,f4,c5,j2,j A I,j A J,b B J,q5,n7,f3,f K B,i Q B,q4,i J K,e O G,h T D,e L D,j A G,j A K,y9,h F J,e A D,c D S]), ([P K Q T,P D E G,P O R S,N K Q R,P J K Q,P E F I,P I O Q,N K Q S,P F L M,N J K M,P A E J],[a8,a6,b7,a4,a3,a0,b R F,e F Q,q7,f J J,b R E,d6,g3,c2,d B M,a J Q,x6,f0,v9,e D F,e D R,f M D,i1,i J B,h J K,e B J,f1,d G M,i L M,g B F,c R T]),
  ([N E G I,N J K M,P I O Q,P R S T,P O R S,P G O Q,P E F I,N K Q R,P J K Q,N K Q S],[a8,a6,b7,a4,a2,a3,a5,a1,a7,a Q T,b Q I,q7,f L J,a9,b5,l2,e1,h8,x3,j5,e4,c G L,c L S,c6,c F R,y9,d1,a D K,a G Q,j A M,i T M,d K F,e F L,g3,a J Q,x6,f0,v9,e D E,e D F,e D G,f M D,a E L,i1,i E F,i J O,e B F,f1,b M F,d G K,h L F,g B G,b M E,b M G,g B F,g B J,c T E,c R T,c S E,c D S,b F L,h J K,i M R,e A L]), ([P B D F,P J K O,P R S T,P O R S,P J O Q,N G I L,P E G I,P G I Q,P G I O,P I O Q],[a6,a2,a3,a5,a0,a1,e F J,h J T,f4,c5,a9,a F E,e K T,n6,d0,e L Q,b F L,j5,c F G,e O O,n8,d6,e D M,e D R,i M R,i R T,c T F,h M A]),
  ([N E J K,N B D F,P E J Q,P F L M,N J K M],[a4,c Q K,g3,a J Q,f0,v9,y7,f1]), ([P A B D,P J K O,P R S T,P O R S,N I K O,P E J K,P G I O,P I O Q,N G I L,P D G J,P E O Q],[a2,a3,a0,d M R,f4,e F L,e S L,f M I,m9,d4,d S A,g S J,d S E,h T S,i A E,i O A,h A L,g5]),
  ([N K O R,N J K M,P R S T,P O R S,P I O Q,N G I L,P D G J,P J O Q,P E G I,N K Q R],[a8,b7,a2,a3,a5,a0,a1,d L O,d L T,q7,f L J,f6,a9,c2,x3,j5,f F K,b M F,b M E,b M G,x4,j9,h J T,h L B,j A Q,j A R,j A S,f1,z5,u5,e M F]), ([N J K M,P I O Q,P J K Q,N K Q S,P O R S,P R S T,P J O Q,N K Q R,P G O Q,P E F I],[a8,a6,b7,a3,a5,a0,a1,a7,j A O,q7,f L J,a R B,b5,c2,x3,e1,o3,c6,f6,c5,j A T,f J D,f L E,i T M,v3,f F O,i L M,x4,h G S,h K R,e F Q,e O S,e S Q,n6,f M B,e E D,g L R,g O O,f1,d4,f M I]),
  ([P E G I,N D J O,P O R S,P R S T,P A B D,N F G L,N L M S,P I O Q,P J K M,P I M O],[a8,a6,a2,a5,a0,a1,c3,b Q B,g Q J,a9,c4,f L E,l7,d0,f G A,e7,c2,j5,h2,j6,d6,g K O,f F K,a T O,b M F,b M B,b M E,f L D,x4,b T S,h J T,d F S,a L L,y7,a L K,c I G,c I O,d T G,h M Q,i R T,y1,h M B,a L J]), ([P G I M,P D F G,N G J O,P R S T,P O R S,P J K M,P D G J,P A B D,N F I L,P I M O],[a2,a3,a5,a1,a9,f B F,y3,d S M,f A G,d4,i R M,i R T,i T T,i E T,d G Q]),
  ([N G I M,P A B D,P F L M,N E G I],[a4,a3,a0,c O F,h F J,b1,f0,l2,i1,e4]), ([P A B D,P J K M,P O R S,P R S T,P D G J,N F I L,P I M O,N L M S,P I O Q,P J O Q],[a6,a4,a2,a3,a5,a0,a1,f K M,b B F,b1,a9,x3,f E D,t7,e7,l7,d6,d T D,j B B,j B E,y3,j B D,h J B,a J E,y7,c I F])
]
private def rsF1 : List (List Lit × List Cid) := [
  ([P G J Q,N E G I,N G J O,P R S T,N F I L,P O R S,P J K M,P B D E],[a6,a4,a3,a5,a0,a1,f J F,b1,d B M,f E G,e J A,i R M,i R T,d1,i T T,i E T,d G Q]), ([N E G I,P E F I,P I O Q,P R S T,N A B D,P O R S,P G O Q,N K Q R,P I M O,N G J O,N F I L,P J K M],[a8,a6,a4,a2,a3,a5,a1,f K M,c3,c8,b Q B,f J F,a9,x3,c4,j B G,f L E,d B M,d0,o6,e7,h8,y3,j5,g B O,c K S,c O F,h F J,i E F,e J E,e J I,g B B,v9,b M F,d G K,i J O,d B Q,f1,b M E,g B J,h L F,g9,g B F,c D S,b F L,c R T,c S E,h J K,i M R,e A L]),
  ([N F I M,N K Q S,P R S T,N K Q R,P O S T,P J K Q,P O R S,N M Q R],[a8,a6,l5,a4,a2,a3,a5,a0,a1,a7,n7,c3,v7,c M K,f L J,b B J,b1,a9,b5,c4,b D S,q5,x3,f8,e1,q4,d0,b E D,c2,d I O,d I Q,e2,o3,j5,i9,f E D,j B A,b O T,e7,x2,f L E,d6,b T O,j B F,c8,f5,e J Q,e I S,f F K,f G A,v4,b M F,h2,b M E,b M G,b M B,x4,j9,f L D,h J T,j A Q,d G E,t1,f1,i R T,g L E,h M D]), ([N J Q T,N E J O,P E G I,N I M O,P R S T,P O R S,P J K M],[a5,a0,i R T,i R M,h M A,i O I,g5]),
  ([P J K M,P B D E,P E G I,N O Q T,P R S T,N I M O,P O R S,P J O Q],[a6,a2,a5,a0,d O I,b M A,b Q B,l3,b9,e7,d M R,f L E,b O B,a S Q,d6,v4,b O A,e J Q,c5,x4,j B K,t1,h J T,h K E,w7,i O L,f3,g5,g L O,h M O,e K E]), ([P K O R,N F I L,P D F G,P F I M,P J K Q,P E J K,P A D E,P O R S,P R S T],[a3,a5,o2,f J D,i T M,b A D,v3,e F Q,e E D,f M K,g L Q,c F B]),
  ([N A B D,P E G I,P J K Q,P O R S,P R S T,P F I M,N O Q T,P J O Q],[a4,a2,a3,a5,a0,a1,a7,c8,a R A,b1,a9,b5,e1,d0,f F A,j5,j B L,z1,c6,e J K,g6,f6,c5,e6,z5,f M B,j B M,d K F,e F L,e M F,f M K,g M M,c F B]), ([N K O R,P D G I,P R S T,P O R S,P A B D,P E O Q,N O Q T,P D J K,P E J K,N J K M,N G I L,P D G J,P J O Q,P E G I,N K Q R],[a8,a2,a3,a0,a1,j A T,d L O,d L T,f4,a9,i O L,j5,g5,e S L,g S K,m9,d S A,d S E,h A L,i A E]),
  ([N J K M,P E G I,P F I M,P O R S,P R S T,N O Q T,P J O Q,P J K Q,N K Q R],[a6,a4,a3,a0,a1,a7,j B O,a R A,b1,b5,z1,e1,o2,c L S,o3,c6,b A O,g6,f6,c5,e6,m2,o4,g M M,d S S,a F Q,d4,j B Q,i T M,j B M,e S Q,f M B]), ([P E G I,P F I M,P O R S,P J O Q,N O Q T,P O S T,P R S T,P J K Q,N K Q R],[a8,a6,a4,a2,a5,a0,a1,j B O,j B R,c3,a R A,b1,a9,b Q B,x2,c4,d0,t7,f F A,e7,f L E,c2,j5,l7,j B L,j6,v6,v4,g K O,d T D,a T O,e9,c I G,c I O,i L R,d F S,h M Q,y1,g S T,a L J,d T G,j B K]),
  ([P B D G,P D E I,P E I M,P A B D,N A J K,P D G J],[a2,a5,a1,f O G,d S M,a9,g M F,i4]), ([N J Q T,P D G I,N D J O,N I M O,P R S T,P O R S,P J K M],[a5,a0,i R T,i R M,h B E,i O I,g5]),
  ([N G I L,P G I O,P R S T,P F I M,N O Q T,N D J O,P O R S,P J K M,P D G J,N B D E,N E G I],[a6,a4,a2,a5,a1,a S M,y9,c8,q8,c I D,b Q B,l3,g Q J,a9,a S K,a R S,f L E,l7,d0,l4,f F A,c I J,j5,d A D,j B T,d4,a O D,j D A,d T G,g T I,g T K,g T Q,i O L,d B S,d B L,g D K,h B K,d T L]), ([N G J Q,P G I L,N K O R,N F I L,P D E G,N O Q T,P R S T,P F I M,P E F I],[a2,a5,a1,a7,a9,t2,d0,i4,j A A,j5,h F K,d G Q,e S E,i F K]),
  ([N B D E,P J K M,P O R S,P R S T,N O Q T,P F I M,P D G J,N E G I,N M O S,P J O Q],[a6,a4,a2,a3,a5,a1,c I F,c8,c G S,q8,c I A,b Q B,a9,f E D,e4,f L E,t7,f F A,e7,l7,i L S,h F B,d T D,d B I,j D B,j D D,e S D,i R M,i R T,i T T,i E T,d G Q]), ([P G J Q,N M O T,P R S T,N E J O,N J O R,N D F I,P D I L,P D E J,P B D E],[a4,a2,a3,a0,a1,a J M,b1,d O E,a9,e4,h J B,h L R,e J A,y7,g L F,c D A,h M D,e K T,c R L,c R O,f E L,i I S])
]
private def rsF2 : List (List Lit × List Cid) := [
  ([N J Q T,P G I L,P R S T,N E J O,N G J O,P B D E,P O R S,P J K M],[a6,a4,a2,a5,a0,a1,a7,i R T,i R M,b1,a9,b5,c Q O,i E T,i T T,h L R,l4,o6,t7,d A A,d G Q,g K S,j D F,i4,i I O,i A K,c R O,g B E,c D A,y7,f O E,w7,g L T]), ([P A B D,P G I L,N K O R,N L R S,N E J Q,P B D E,N A J K],[a6,a4,a2,a3,a5,a0,a1,a7,v5,f O E,b1,a9,b5,b O R,l2,d0,w7,f D S,e4,j5,g L T,o9,i1,d A A,v1,i F K,h K A]),
  ([P I L R,N G K M,P F I M,N E J Q,P G I L,N K O R,N F K O],[a4,a2,i F K,i D D,d I R,j2,h K A,h F K]), ([P G I L,P B D E,P R S T,N O Q T,P F I M,N E J O,N G J O,P O R S,P J K M],[a6,a4,a2,a3,a5,a0,a1,a7,q3,b Q B,f J F,h I D,b1,a9,b5,f L E,b I E,d6,f E G,v6,d0,l4,o6,t7,o9,t1,t2,i4,j5,b D D,w7,j A A,c M M,j D I,h J L,j D J,d A A,d G Q,g L T,g K S,i A K,e K E,c D A,h M L,g B E,c R O,g O T,i I T,h J F]),
  ([P J K M,P F I M,P R S T,N E G I,P O R S,N O Q T,P J O Q,P D G J,P O S T],[a6,a4,a2,a3,a5,a0,a1,x2,b1,a9,j D E,f E D,o6,e7,d6,v6,e J Q,j D K,e6,d1,j2,j B G,g B B,i4,h F K]), ([P F I M,P J K Q,P R S T,P O R S,N O Q T,P J O Q,P O S T,N K Q R],[a6,a4,a2,a3,a5,a0,a1,a7,j B S,f L J,b1,a9,b5,e1,d0,c G L,o3,h3,j5,j D L,f E A,c6,d K O,g6,c F R,f4,e6,a D K,j2,e F T,z1,j A J,e F L,i T M,d K F]),
  ([P B D F,P K Q S,P Q S T,N K Q R,P D F G,N B J K],[a3,g B E,e L D,d F M,i J I]), ([N A B D,N E I M,P F L M,P E I K,N B J K,N B D F],[a4,f1,c8,g L G,g B D]),
  ([P J K Q,P O R S,P R S T,P Q S T,P O S T,P Q R S],[a8,a6,a4,a2,a3,a5,a0,a1,w3,c3,v7,f L J,b1,a9,c4,c A I,d E B,x3,d0,c2,j A L,h3,i9,j D M,b B J,c M K,q5,n7,j B J,f3,q4,b R D,z9,f D A,f I G,f J S,i R Q,t9,n9,d6,d D B,f E G,e G D,y3,h K E,h K G,c R B,a T G,j D O,j D Q,j B E,g K O,h J T,c I G,x4,d R K,i Q E,h T D]), ([P G I L,P D F G,N E J M,N L R S,N G J O,P O R S,P R S T,P A B D,N J K M],[a4,a3,a0,a1,a7,b1,b5,c6,e T T,h E T,i R J,i E T,d A A,d G Q,g L M,h G F,d R E,q8]),
  ([N B D F,P A B D,N J K Q,N A K Q,P J O Q,N D K Q,P R S T,P O R S,N E J M,N J K M,N L R S],[a8,a4,a2,a3,a5,a0,a1,d L O,a E J,f L J,z4,a9,a Q L,i7,d L F,n0,f A D,n3,g A G,h A I,g O I,h9,j D S,q5,e6,o4,q9,g L J,j A I,g T T,i M Q,i R J,g5,h L S,c G I,f Q S,g A B,h B E,d4,d S L,f R Q,y8,c T O]), ([P A B D,N F J O,P O R S,P R S T,N J K Q,N J K M,N A K Q,P J O Q,N D K Q,N E J M,N L R S],[a8,a4,a3,a0,a1,a7,b Q K,j D T,b1,b5,d L T,m2,f K J,c5,c R G,c6,b B M,f D Q,d S K,i R J,c S G]),
  ([P G I L,N E K Q,N O Q T,P R S T,N A B D,N A K Q,P J O Q,N D J M,N L R S,P O R S,N J K M],[a8,a4,a2,a3,a5,a0,a1,a7,d L O,c8,f L J,b1,a9,b5,b B B,d A K,l2,f E D,c6,h G K,h K T,e4,f D Q,e I T,i R J,c E Q,b J I,i E T,b J G,c G Q,d A A,d G Q,f R F,g L M,g O D,g A E,f T T,c D A,h L R,e K O,c R M,c R O,h J F,i I T]), ([P O R S,P O S T,P Q R S,P Q S T,P R S T],[a8,a4,a2,a3,a5,a0,a1,a7,j D R,f L J,b1,a9,h5,c7,c A I,d A O,l2,n3,i Q F,b S S,e I R,e R O,f D J,f J E,d L I,j A L,e4,b M A,d A D,x5,f J D,j A A,b L G,x0,h I E,d M M,g J L,h A I,h K T,h K M,g2,j E A,c8,c D L,j E B,g J E,e6,e9,j2,j A I,i M Q,i R J,g5,h B F,x1,g E D,g J J,h M A,d1,e I T,g F G,y8,d B S]),
  ([N J K Q,N E J M,P B D E,N G I L,N J K T,P O S T,P Q R S,P R S T,N G J K],[a8,a4,a2,a5,a0,a1,i R K,d K J,i M O,i M Q,g6,c5,a9,e R O,d7,g5,e6,y8,g J M,i D T,j2,d I G,h G O,h G T,g F L,i R F,d1,d2,h M I,g L I,g J B]), ([P F G M,P J K Q,P B D E,N E J M,P D F G,N J K M],[a4,a0,g L I,b1,e J K,h F Q])
]
private def rsF3 : List (List Lit × List Cid) := [
  ([N E J M,N G J K,P M O R,N A B D,P O S T,N J K T,N G I L,P Q R S,P R S T],[a4,a3,a5,a0,a1,i R K,c8,f6,c5,i3,j E E,z5,b R F,j E F,i T K,d2,n2,i E R,w6,e K T,f S K,f1,e D D,u5,g K D]), ([P J K Q,P E J M,P B D J,P D F G,P Q R S,P R S T,N A B D,P M O R,P O S T,N J K T],[a2,a3,a5,a1,b R F,i R K,m0,e T Q,i T K,i3,n2,b I I,d K Q,e Q B,h Q R,n6,e Q K,f1,g G R,u5]),
  ([N G J K,N J K T,P R S T,N A B D,P M O R,P O S T,P Q R S,N G I L],[a8,a2,a3,a5,a0,i R K,j E G,i M O,m0,g6,f6,c5,i3,d7,d0,e6,z5,b I I,n1,j E I,d K R,d K J,i D T,e I R,e R O,f J E,d I G,g A D,g J D,h K T,f M K,g Q E,c F B]), ([N J K T,N A B D,P Q R S,N G I L,P R S T,P M O R,P O S T],[a8,a4,a2,a3,a5,a0,a7,i R K,j E J,i M Q,c8,m0,f6,b1,c5,f9,i3,g5,d0,e G J,z5,f M Q,f O D,l2,e K O,x5,n1,h5,i J S,c7,e4,f1,d M K,e D B,e G G,u1,h0,e I T,g J D,d1,g Q F,h M I,h K T,g J B,g L K]),
  ([N J K Q,N E J M,N A B D,N G I L,P J K T,P Q R S,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,h5,c8,g6,f6,c5,a9,e R O,e6,e G L,d0,n3,i Q F,g J M,j2,o3,n1,b9,i D S,n7,z1,e J O,a K D,g L J,d1,c D A,c F B,g F T,n6,f L L,e A I]), ([P E J K,N F G M,P M O R,N G J Q,P O S T,P Q R S,P R S T,P J K Q,P B E J],[a5,o2,e O S,e Q D,i T K,w6,d2]),
  ([P E J Q,N F G M,P O S T,P J K T,P M O R,N G J Q,P B D E,P D E J,P Q R S,P R S T],[a5,e J R,t1,w6,b R E,d2,i T K]), ([N J Q R,P I M Q,P B D F,N K Q R,N G J T,P J K Q,N E J Q,P O S T,N O R S,N F I M,N F G M,N G J Q,P I O R,N I J Q],[a8,a6,a4,a5,a0,a1,a7,o2,d B O,i F F,c3,t6,z3,b G Q,c4,w6,i K I,i3,w5,c2,d2,c R R,b9,n4,i T K,m7,g3,i J B,d1,x6,d G M,f M D,g B F,e B J]),
  ([N J K M,P B D F,P O S T,P D F G,P J K Q,P Q R S,P R S T,N O R S,P E F I,P J K T,P B D E,N E J M],[a8,a6,b7,a2,a3,a5,a0,a1,b Q E,w3,j E F,d G I,q7,e K T,e L D,n6,a9,t6,f L G,c2,q6,j E M,d6,z1,j E O,n7,h J G,q4,h J K,d I I,j E Q,e I M,e R J,a E F,a I R,g I E,g E T,i B T,c F F,c S L,i T K,i J B,d G M,i K L,f O S,c R R]), ([P B D F,P J K Q,P B D E,P Q R S,P R S T,P O S T,N G I L,N O R S,P J K T,N E J M],[a8,a6,l5,a4,a2,a3,a5,a0,a1,w3,c3,b F K,g6,c5,a9,t6,c4,o9,e6,e K T,e L D,n6,c2,b D D,j2,i4,q6,c M M,j E R,f F E,o6,x2,i3,g B E,e I M,e Q D,e R J,b D E,d F M,g I E,d2,i B T,h K E,c S L,g D R,g E R,g I M,f T F,h F K,c E I,c0,g I S,i K L]),
  ([N M O S,N B J K,P B D E,P D F L,P M O R,N E J R,N G K M,N F G M],[a6,a1,d2,g B O,n2,c9,v9,g L E,h F L,g B B]), ([P J Q R,N F G M,N G I L,N O R S,P O S T,P D F L,P B D E,P R S T,P J K Q,P D F M,P Q R S],[a8,a6,a2,a3,a5,a0,a1,a7,a M K,b R S,e R J,f D G,f I O,f K G,w3,c3,a9,t6,e T Q,u9,a I R,a Q D,o2,c4,g T E,i4,d B M,n9,c2,e G E,j E T,x2,i T K,u5,b F B,w5,q1,f F O,i J B,d1,e J E]),
  ([P M O S,N J Q R,N O R S,P D F L,P E F I,P J K Q,P B D J,P J K T,P D F M,P O S T],[a8,a6,a5,a7,f A S,v7,x2,i T K,b R E,e M J,f E Q,u5,z3,b F B,w5]), ([N F G M,P J K Q,P B D E,N E J M,P D F L,N O R S,P B D J,P J K T,P D F M,P O S T,N G I L,P R S T,P Q R S],[a3,a5,a0,a1,a M K,j E S,j F A,g6,f6,t6,e T Q,a E I,e6,i3,q9,j F B,d2,n2,i E R,w6,u5,f S K,g K D,e D D]),
  ([N E J M,N A B D,P Q R S,P R S T,P O S T,N G I L,N O R S],[a6,l5,a4,a2,a3,a5,a0,a1,b F K,c8,g6,f6,c5,a9,t6,o9,e6,z5,e3,j E K,b D D,j E L,c M M,w3,j E S,f F E,a A T,f1,c D E,q2,j F D,b B J,b D E,f R E,j E F,e Q T,a R G,o6,x2,f L D,i3,g B B,b O E,e G A,e R J,d1,b O M,w7,g5,g L O,h M T,g I B]), ([N M O S,N A B D,P B D J,P D F G,P Q R S,P R S T,P E J M,P M O R],[a8,a6,a2,a3,a5,a0,a1,c3,m0,n2,c4,c2,f J R,b L E,d M J,e F T,e Q B,h K T,h Q R,n9,n6,f J E,e Q K,e7,f1,h5,u5,g G R])
]
private def rsF4 : List (List Lit × List Cid) := [
  ([P J K Q,N A B D,P D F G,N J K M,P F L M,P E J K,P K Q T,P B D J],[a3,e O S,e M J,n6,u5,f1]), ([N A B D,N G I L,P R S T,N O R S,P O S T,P Q R S],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j F E,c3,v7,g6,f6,b1,c5,a9,t6,c4,e6,z5,l2,d0,j E K,c2,j2,j F F,a S D,n1,e G L,f J R,f I M,f I T,x2,i T K,f F J,b L E,y6,b R E,d M K,f E Q,b A M,f I O,z3,w5,b F B,j F G,d K J,e R O,g J D,g J I,g Q F,n6,f1]),
  ([P E J M,P B D J,P A B D,P O S T,N J K M,P G I M,N G I L,N E K Q,N A K Q,P J M Q],[a8,a2,a3,a0,a1,a B D,g A D,g6,f6,f4,c5,a9,f T S,e6,a D T,f M J,n0,h K T,a D S,q2,h9,a D K,g G E,f M I,c F R,d I G,d4,h K R,g M Q,d7,d T B,i M O]), ([N J K T,N E J M,N G J Q,N O R S,P E F I,P M O S,P O S T,P Q R S,P R S T],[a8,a0,i R F,i R K,i M O,h G T,d7,d I I,i F F]),
  ([P B D J,P M O S,N O R S,N J K Q,P O S T,P Q R S,P R S T,N G I L],[a8,a4,a2,a3,a5,a0,a1,j F I,h5,e I Q,x2,g6,f6,c5,a9,e I R,f J E,f S A,d L O,e6,m2,n3,g A F,n1,j2,o4,b9,d A L,j F J,j F K,d T B,e G L,g M M,i D S,n7]), ([N E J M,N B D J,N G I L,P G I M,N D K Q,P F L O,P E J K,N G J Q,N O R S,P M O S,P O S T,P Q R S,P R S T],[a8,a6,a4,a3,a0,a T S,f K D,c M A,g6,f4,d L O,a G D,e6,a I J,n1,c J O,j2,a I I,j F K,a F Q,d4,a O D,g L L,h A E,f B L,a F A,e D K,n7,f0,h G Q,h I A,f D F,g D F,u3,y9,q2,g O B,f L M]),
  ([P M O S,N J K Q,N G I L,N O R S,P Q R S,P R S T,P O S T],[a8,a4,a2,a3,a5,a0,a1,a7,j F I,j F L,h5,e I Q,f I T,x2,g6,f6,f4,a9,c7,e I R,f D J,d L O,e6,f S I,a I J,n3,h0,g A F,n1,j2,a I I,b9,d K R,a F Q,d4,g L S,h A E,n7,z1,j F M,b A M,g T S,b A L,f M B,m9,g A A,d R S,h T M,h T O,i O J,g O S,d7]), ([N B D J,N D K Q,P G I M,N M O S,N G I L],[a8,a6,a2,a3,a5,a0,a1,l7,c M A,f4,c5,a9,a G D,a I J,h A B,t7,a I I,y3,x5,a F Q,c J O,d M J,d4,h A I,a O D,g D G,h A G,d2]),
  ([N J K Q,N G I L,P Q R S,P R S T,N O R S,P O S T],[a8,a2,a3,a5,a0,a1,j F I,j F O,b L L,h5,g6,f6,c5,a9,t6,c A L,e I R,f D J,e6,m2,n3,i K B,i Q F,g A F,o4,b O E,b9,c0,b L E,b O M,j F Q,g M M,d M J,g5,f T Q,d T B,g A G,i R K,h B G,w6,d4,c T Q,f R Q]), ([N J K M,P G I M,P A B D,N M O S,N G I L,N D J K],[a2,a3,a0,a1,g M Q,g6,c5,a9,d4,e6,n0,m2,h9,o4,d S M,g M M,y3,c0]),
  ([P G I M,N M O S,P A B D,N K Q R,N G I L,P Q R S,P R S T,P M O R,N D J K],[a6,a2,a3,a5,a0,c A K,j F S,l7,m0,g6,f6,f4,c5,e I G,i3,e6,m2,d T E,e G M,e I M,o4,g T Q,y3,i4,b O E,v8,c0,b O M,g M G,g5,f O G,d4,a O D,h B L,g T K,f T D,d2,w2]), ([N M O S,N D J K,P A B D,P Q R S,P R S T,P O S T,P M O R,N K Q R,N G I L],[a8,a6,a3,a5,a0,a1,d A J,j F T,c3,l7,f6,c5,n2,b B K,b9,h2,c4,e G J,m2,j B E,d2,i K F,i K L,b M T,c2,o3,h J R,f I O,w6,i3,d S M,f S K,f S Q,g R T,j A R,d4,e D D,e F F,g K G,h D L,h D O,a E T,d7,d S E,i O E,h T T]),
  ([P I K Q,P K Q T,N G I L,P A B D],[a8,a6,a3,a0,i M L,c3,f6,c4,e G L,c2,o3,f B B,i J B,d4,d S R]), ([P B D J,N G I L,N O R S,P O S T,P Q R S,P R S T],[a6,a4,a3,a5,a0,a1,a7,j F I,j F R,f6,t6,d S S,w3,e G J,j G A,o3,d B M,x2,i T K,z2,q1,i K L,w5,b9,n4,g M Q,d4,f M I,e F Q,g3,m7,f0,d1,i1]),
  ([P M O S,P J K Q,N J K M,P D G I,N O R S,N K Q R,P A B D,P D K Q,N G I L,P O S T],[a4,a3,a5,a0,a1,a7,c A M,f I T,i T K,f4,d T O,z2,q1,i K L,w5,b9,n4,g L S,a F B,f0,m9,g3,e S Q]), ([P F G M,N E J M,P R S T,P M O R,P J M O,P J K Q,P E J K,N B D J,P B F G,P Q R S,P A F G],[a3,g D G,g E E,z5,h D R,g G K,d T R])
]
private def rsF5 : List (List Lit × List Cid) := [
  ([P G M O,P D G M,P R S T,P A F G,P M O R,P Q R S,N J Q R],[a3,h D Q,w6,e F F,f S Q]), ([P G I M,P J K Q,P R S T,P M O R,P Q R S,N B D J,P B F G,P A F G,N M O S,P E F I,P D G I],[a6,a2,a3,a5,a O F,f B G,l7,m0,e G J,c0,a Q D,f B Q,f D G,b I I,z1,j G G,d K Q,d2,g D G,j G F,g S L,h Q R,e T M]),
  ([N G I L,P O S T,P Q R S,P R S T,N O R S],[a8,a6,l5,a4,a2,a3,a5,a0,a1,j F I,j F R,j G D,c3,v7,g6,f6,f4,c5,a9,t6,w3,l7,c4,e6,e G J,m2,a Q D,t7,c2,j2,c L S,o4,a Q A,f D G,a F Q,d4,j G E,n2,j G I,b B K,b9,h2,j B E,d2,i K F,i K I,b M T,e R Q,g S A,h J G,e T M,j A R,h Q K,h Q L,h Q M,d7,c I I,i O E,d S E,h T T]), ([P E J K,N L R S,P G I L,P M O R,P Q R S,P R S T,P O S T],[a8,a4,a2,a3,a5,a0,a1,a7,m0,f I A,f L J,b1,b5,d0,x5,c6,n1,e O E,f D K,e1,f D Q,d M K,b L I,h5,i R K,f E A,d M O,e I R,f D J,f J E,i D O,h K J,b R L,h A I,h K T,i R F,i F D,w6,i R I,c M B,d A A,d G Q,b K R,g E G,g L M,g O D,h G F,b K S,c D R,q8,f T R,d R E,h M E,c D A,c R O,e K O]),
  ([N G M O,N B J K,N K Q R,N A J K,N A J Q,N E J M,N D J M,N L R S,P G I L,N M Q R,N M R S,N E J Q,N M O S],[a6,a4,a2,a5,a0,a1,c M D,d A L,b K R,d2,u8,d L J,b K A,b1,d O D,o2,b K S,f T I,w7,b K B,h J E,h F Q,g F K,b D F,i F R,a O T,c M B,d A A,d G Q,g E L,g L T,g K S,h F B,c D R,q8,f T E,f O E,h M R,c D A,c R O,g B E]), ([P O S T,P Q R S,P R S T,P Q S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j E D,c3,b1,a9,b5,t6,j G J,c4,l2,d0,e3,b G M,f K A,b G A,e4,n1,c A E,f J R,j G K,b L E,n9,h E T,d M K,a D L,c6,i D L,j1,l4,o6,t7,x2,f L D,i3,d8,w3,c F K,e G A,e I A,e I M,e R J,e F T,e E R,y3,i4,j G L,d D F,c0,h K E,z7,h J D,i A K,j2,a R R,h F K,h J Q,f T L,g I M,h7,g D T,f R D,q2]),
  ([P F I M,P B D I,N E G M,N B J Q,P G K Q,N M Q R,N G K M,N E J Q],[a4,a0,a1,a7,b1,b5,h J D,i A K,j2,h F K,h J J,g I M,d A F,g D S]), ([N A B D,N A J Q,P G K Q,N B G I,N G K M,N I M O,N M R S,N B J Q,P F L M,N E G I,N E G M,N E J Q,P M O R,P Q R S,P R S T,N D G I],[b7,a4,a3,a0,a7,b K D,c D G,b J T,c8,b1,b M K,f K K,g I I,h J D,g M I,g M J,c R E,f1,x1,e L D,g I E,j G O,q6,c R R,d I F,i B T,g A I,c O A,g I M,v1,h F L,g I A,x6,h L J,h L K,c S Q,c Q G,g E R,f L O,f T F]),
  ([P B D E,P I M R,P A B D,N A J Q,P G K Q,N I M O,N E G I,P Q R S,P R S T,P D E J],[a6,a4,a3,a0,f T A,d R F,d R K,a J M,b1,h T K,e4,h F I,h A O,i1,o9,c J O,v1,f L Q,f T L]), ([N B D E,N D J Q,P G K Q,P F L M,N G K M,N E G L],[a4,c I G,f0,g S O,h F L]),
  ([P G I L,N E J K,P R S T,P M O R,P G M O,P Q R S],[a6,a4,a2,a3,a5,a0,a1,a7,j6,n9,d6,v4,m0,e3,b1,b5,i D Q,a J M,b K O,h E T,h F I,b G M,e4,f K K,c G L,c6,y8,o9,o6,t7,f L D,i3,w3,i6,g L A,e G A,e I A,e I M,e R J,f D G,z7,h K E,i E G,y3,i4,h J D,a T I,u1,c R E,i A K,j G Q,j G S,m2,i1,j G R,o4,d I F,g L D]), ([N E J Q,N I M R,P R S T,P B D E,P G K Q,N G I L,P Q R S,P M O R,P G M O],[a4,a2,a3,a5,a0,l8,i E Q,m0,g6,b1,h K E,e6,l2,h J B,a S Q,j2,e4,i4,d1,e J E,e J F,i J M,h F K,d I F]),
  ([N I M R,P B D E,P R S T,P M O R,N E J K,P Q R S,P G M O],[a6,a4,a2,a3,a5,a0,j G T,n9,d6,m0,b1,g6,f E L,h E T,e6,b B R,y8,j2,i E S,w3,z7,j I A,e G A,t1,i3,i R S,z1,d I F]), ([P E J Q,P B D E,N O S T,P Q R S,P R S T,N E J K,P G M O],[a8,a6,a4,a3,a0,a1,c B I,f I O,b A F,c3,n9,d6,b1,i2,l1,c4,a D O,a J M,t1,e1,w6,j G T,c2,e G I,e4,i E R,h Q M,e J A,i R R,d1,a S Q,h Q K,b9,i L Q]),
  ([P E G I,P I M Q,N K Q R,P M O R,N E J Q],[a8,a6,a0,h J S,c3,b9,c4,i K L,c2,h J R]), ([P B D E,N E J K,P Q R S,P G M O,N O S T,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,c B I,j I D,c3,c K S,d6,b1,b K K,a9,l1,c4,a E S,a J M,h E T,h J B,b K L,b K O,l8,j G T,j I B,c2,e4,y8,i4,w6,f K K,w3,e I M,e M R,e R J,b O G,z7,g T K,a I R,j I E,a O K,g B O,y9,d1,a O B,c Q S,a E L,i1,e J E,g I A,g I I,x1,i J M,q6,g I K,h L G,h L L,b D O,d J G,c O D,g M I,a R K,f1,i B T,c O A,h L J,c S Q,a M R,g E R,g B F,f T F,d G M,c E I,g I S])
]
private def rsF6 : List (List Lit × List Cid) := [
  ([N G J Q,N E G L,P R S T,P D G J,N G I L,N O R S,N B D E,P Q R S,P J K Q,P M O R,P G M O],[a8,a6,a4,a2,a5,a0,a1,a7,w3,w6,c3,c8,c I D,m0,e3,z7,e I M,f D G,f I O,c4,i4,a E F,h J Q,c2,j G S,f Q B,b F B,g1,w5,q1,g T F,z2,d4,i T L,d S R,f T B,d J G,q6,h A T]), ([P G J Q,N G I L,N O S T,P Q R S,P R S T,N E J K,N B D F,P J K R,P A B D],[a8,a6,a4,a3,a5,a0,a1,a7,c B I,f K G,c3,d6,f6,b1,l1,c4,a J L,e G O,f S Q,h J B,i3,c2,h9,i R R,e F F,j A R,d S M,n4,d4,o5,h D L,i L O]),
  ([N E J K,P G M O,P Q R S,P R S T,N O S T],[a6,a4,a2,a3,a0,a1,c B I,j I F,n9,d6,b1,b K K,a9,c B K,l1,a E K,c8,a J L,h E T,b K L,j G T,h9,y8,i E R,j I I,w6,j I G,e G A,a T I,h K E]), ([N F L M,P G M O,P R S T,P Q R S,N O S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,c B I,j I J,c3,b1,n4,b K K,b0,d I T,b5,c4,l2,h0,d J K,o5,i A T,e7,c2,e4,c7,i K E,a E A,a S S,o2,e1,f I I,f I O,c6,i G R,i L O,i F G,f S K,f S S,e D D,e G I,g K F,h Q K,y9]),
  ([P G J Q,P B F G,P F L M,P R S T,P E J K,P M O R,P G M O,P M O S,P Q R S,P A F G,P D F G],[a8,a6,a4,a3,a1,c3,e K T,f S K,f S Q,f S S,g A F,g K L,g R T,d M G,e D D,e F F,e G I,e I R,e4,g K J,h Q M,h5,i G K,a T A,e G J,b A K,i E R,b A G,h D J,i A D,c I L,g L K,d S E,f1]), ([P J Q R,P G M O,P E J K,P Q R S,P R S T],[a4,a2,a3,a0,a1,f I O,i R K,b1,a9,o2,f D Q,y8]),
  ([P G M O,P Q R S,P R S T,N O S T],[a8,a4,a2,a3,a5,a0,a1,a7,c B I,j I J,j I K,b1,a9,i2,b5,l1,b4,e7,w6,h K J,f J E,h5,e1,c6,f6,f4,c5,j I L]), ([N A B D,N E Q S,N B Q R,P M O S,N O R S,P K M R,P R S T,P F L M,N D E J,P E J K,P J K Q,N B D F],[a8,a4,a3,a5,a0,a1,a7,c B S,o2,c B T,f1,f I B,h S O,b1,b5,b A D,e T Q,g L K,u5,g L R,h G G,c6,h S L,e K G,f6,i T L,z5,d K S,g K D,g K E,i K E,g Q F,w5]),
  ([P B D E,P G J Q,P R S T,P M O S,P M O R,P E J K,N B Q R,N O R S,P F L M,P J K Q,N E Q R,P Q S T],[a6,l5,a4,a3,a5,a0,a1,a7,o2,b I L,e J K,t3,b B S,e3,f I A,h Q S,b1,b5,b A D,i S L,b D G,l2,e1,j G M,e4,a S A,o3,c6,j I O,a K G,f6,c5,d1,f M B,e K T,g R T,h Q J,e E F,j I Q,d R O,d S E,d S M,g L O,h T R,d4,c J L,i T L,g L S,d G E,b9,h A J,i L F,i A D]), ([P G J Q,P J K Q,P R S T,P E J K,P F L M,P Q S T,P Q R S],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j G M,b1,a9,b5,c B I,i2,e1,e7,c B K,l1,o3,b I I,d K E,c6,g6,f6,f4,e6,f S K,f S Q,f S S,e B D,e D D,e F F,e G I,q2,h Q S,j I R,c8,f0,c I Q,m9,d S M,a L E,e S Q,h D J,d4,d S S,i T L,i K E,i K F,d K S,w5,b9,h D K,h D M,h I A,d I F,h D R,u3]),
  ([N D Q R,P G M R,N A D E,P B F G,P F I M,N B D J,P E G M,N F I L,P M O R,P J M O],[h D I,h D R,f L M,u3,q2]), ([N E J M,P F I M,P E J K,P J K Q,P D J Q,P Q R S,P R S T,N A D E,N B D J,P E G M,P M O R,N M R S,P F L O],[a4,a3,a0,a1,a7,a T S,c E T,c E K,c E L,x6,b5,a F A,e1,h I A,h G F,c8,c6,f6,f4,j G F,d G E,j I T,d T R,e F F,g G K,a D G,g E F,f M G,q2]),
  ([P D E J,P K R S,P J K Q,P Q R S,P R S T,P E J K,P M O R,P F L O,N G M O,N I M R,P A B D],[a8,a4,a3,a5,a0,a1,a7,a L F,o2,e D I,e S Q,g S S,e3,e S K,b1,b5,a L E,e T G,b A D,c E L,x6,i T L,x5,e1,d S S,h G J,h G Q,d I F,d M L,c6,j J A,f6,f4,h D G,h D K,e F E,d T R,e F F,a D F,g G K,f M G,f M A,q2,f S M,g E J]), ([P D Q R,P A D E,N G I L,P G I M,P K R S,P R S T,N J Q R,N G Q R,P Q R S,N K Q R],[a2,a3,a5,a0,a1,a Q I,a O L,e F F,a Q R,g6,f4,a9,a Q K,a O M,a B S,e O B,e6,d0,a D G,a D E,g S M,n1,f M G,c F G,q2,g S I,g D O,n7]),
  ([P F I M,N D K M,P A B D,P J K Q,P Q R S,P R S T,P E J K,P M O R,N D E K],[a4,a2,a3,a5,a0,a1,a7,m0,f I A,b1,b5,e1,c6,g6,f4,c5,e6,m2,o4,g L Q,g M M,e G F,h Q S,a Q D,a D M,e G I,a Q A,f M J,f S R,q2,g D O]), ([P K R S,P A B D,P E J K,P J K Q,P G I M,P R S T,N I M R,P Q R S,P M O R,N J Q R,P F L O,N G M O],[a6,a4,a3,a5,a0,a1,a7,o2,f I I,f I E,j J B,e3,f I A,b1,b5,b A D,e1,b I Q,o3,c6,b J K,f6,f4,f M B,m9,j J D,d R O,h D S,j J E,d I F,f J B,i T L,g L S,e F Q,d4,f M I])
]
private def rsF7 : List (List Lit × List Cid) := [
  ([N D Q R,P A B D,P J K Q,P Q R S,P R S T,P E J K,P M O R,P F I M,P J K R],[a4,a3,a5,a0,a1,a7,w3,h D J,f I A,h D S,b1,b5,h O D,j J E,e1,d R O,c6,m9,f4]), ([P A B D,P J K Q,P R S T,P M O R,P E J K,P Q R S,N I M R,P K M S,P G I M,N J Q R,P F L O,N G M O],[a8,a4,a2,a3,a5,a0,a1,a7,o2,f I E,j J F,m0,f I A,b1,b5,b A D,b S M,b T D,d M E,e1,d I F,c6,j J G,g6,f6,f4,d T R,e F F,h D T,e6,g G K,f S O,a G K,f M A,f M J,f S M,q2,g D O,g E J,g S M,h Q S,e T M]),
  ([P D Q R,P B D J,N J Q R,P Q R S,P R S T],[a Q I,e O D,g J O,a G G]), ([P E K M,P F I M,P J K Q,P B D J,P Q R S,P R S T,P E J K,P M O R],[a4,a2,a3,a5,a0,a1,a7,m0,e Q I,e T G,f I A,h Q S,b1,b5,a G T,e Q K,e T M,e1,g G R,g S M,c6,g M M,j J E,c5,c D A,n6]),
  ([N D J K,P G I M,P E J K,P J K Q,P D I M,N A B D,P F I M],[a4,a2,a3,a5,a0,a1,a7,a L E,b1,a9,b5,a L F,l2,e1,e7,e4,g M M,g M S,c6,a K G,c D A,x1,g6,c5,d1,g F B,e6,n6,c F B,e A F,f M E,f L L,a B L,g F T,e B T]), ([N D F I,P G I M,P E G I,P B J K,P E J K,P J K Q],[a4,a2,a3,a5,a0,a1,a7,b1,a9,b5,e1,o6,c6,g6,c5,e6,c F B,o4,f M E,n6,a B L,e A F,e B T,f L L,g F T]),
  ([P J K Q,N J Q R,P F L M,P E J K,P Q R S,P Q S T,P R S T],[l5,a4,a2,a3,a5,a0,a1,a7,o2,j G M,j I S,a9,b5,b A D,c B I,i2,j I O,b I O,c T I,i F A,e7,c B K,l1,b S J,b L S,b I I,d K E,c6,j9,f6,c5,b F L,z3,i K I,w5,b9,i F E,j J I,c8,z5,e J K,j F G,j J J,a K D,f M B,i T L,h D S,d1,d A G,d I F,d K S,c D O,j J K,j J L,a G F,a Q D,j J M,a Q A,g L J,g L Q,h4,f S J,e E F,e D D,g K I,j I Q,n6]), ([P B D F,P D F I,N M Q R,N B K M,N J K Q],[a8,a2,a3,a0,a1,g F Q,a M B,a9,n7,e K O,n3,i D S,b9]),
  ([P I M Q,N G I L,P D G J,N E K Q,N D K Q,N J K Q],[a8,a4,a2,a3,a0,a1,b1,a9,l2,n3,e4,b9,h A E,h K Q,i D S,d4,d1,d S L,e I T,c8]), ([N A B D,N G I L,P R S T,N J Q R,N J K Q,P Q R S,P F L M,P M O R,N E K R,N G M O,N B D F],[a8,a4,a2,a3,a5,a0,a7,c D A,c D B,f1,h5,c8,m0,g7,i S K,f6,b1,c7,h9,b B E,e R O,f D J,d0,z5,h G G,d E E,h0,a J D,g J M,j J R,n1,g G F,n7,d K R,v9,g J D,h G Q,g Q F,g F L,h K T,d1,g L J,j E L,g J B,i M Q,h M I,g5]),
  ([P B D E,N G I L,N I M Q,P R S T,P A B D,P D G J,N A K Q,P D F I,P Q R S,P E J K,P D E K],[a4,a2,a3,a5,a0,a1,f T O,d R E,d R L,d R S,b1,a9,h T Q,h G G,d0,n1,n7,d K R,g L J,g A D,h T M,f M I,i O K,d4,g5,h A M]), ([N D E G,P F I M,N D J M,N A K Q,P A B D,N F I L,P B F G,N J Q R,P G L R,N B D E],[a3,c I G,m9,h M J,a L L,f T T,a L K,f L M,f T Q,q2,u3]),
  ([P D F I,N J Q R,N O R T,P R S T,P G L R,N G M O,P Q R S,P E J K,N J K Q,P F L M,N L R S],[a8,a4,a2,a3,a5,a0,a7,d L K,b Q R,c T T,h5,d L J,a M B,c7,f I A,i S K,d M E,i K F,a M L,e I R,e R O,f D J,f J E,d0,h0,x5,b9,h9,g J M,a Q O,h A B,h L A,n1,g Q K,d M K,j J Q,d G Q,i F D,f4,j J R,n7,g L Q,e T L,j J S,j J T,f0,m9,h G Q,g T S,h I A,g A G,h A I,j K A,a K S,g O B,a K Q,y9,h G L,f R Q,g D F,i F F,d4,f T Q,i O M,h B G,d B L]), ([P D E G,P A B D,N D K Q,P J M Q,N D F I,P D G J],[a4,a3,a1,a7,a K D,a J E,b5,a J M,g T S,m2,e4,o4,i1,h G F,q8]),
  ([N B D F,P A B D,P E J K,N E K Q,N G M O,N F J M,N D F I],[a4,a2,a5,a0,a1,a7,o4,d L J,z4,b5,i A R,i A S,h L A,h K T,h G J,g L I,q8,d R E]), ([P A B D,N L R S,N J Q R,N A K M,P E J K,N E K Q,N G M O,N D F I,N D K Q,P J M Q],[a4,a2,a3,a0,a7,d L J,b1,l2,h K J,h K L,c T I,j K E,j K D,m2,f R S,c O S,c5,a R J,i F D,h K O,d A A,g Q A])
]
private def rsF8 : List (List Lit × List Cid) := [
  ([P G I L,N D E J,N L R S,N E K Q,N J Q R,N G J M],[a4,a2,a3,a0,a1,a7,b1,a9,b5,i D O,h K J,h K T,i F D,g L M,d A A]), ([N D E J,N D E G,N B K Q,P G I Q,N D F I,P B D F,N A K Q,N F G L,N L R S,N E K Q,N J Q R,N G J M],[a3,a0,c Q Q,j K G,e6,d1,c5,c F B,g J G,n6,f L L,f T R]),
  ([N D E G,P B D F,P R S T,P M O R,N G M O,N G J M,N J Q R,N D F I,P K S T,P B D E,N B K Q,P E J K,P G I Q,N A K Q,N F G L,N L R S,N E K Q],[a8,a4,a2,a5,a7,b J D,j K I,c M G,m0,f L J,a J L,a L F,e J O,g J B,g J M,d L A,e K I,i M Q,h M E,g F R,c S E,h M F,j2,i A R,i A S,g F O,h R Q,b R L,c R O,i R I,b K S]), ([N J Q R,P F L M,P E J K,P Q R S,P R S T,P Q S T],[a8,a4,a2,a3,a5,a0,a1,a7,f2,j G M,j J O,a T K,b1,a9,c B E,c B I,j I O,b L L,h5,c7,d0,f G O,l1,b L T,e I R,e R O,f D J,f J E,i S S,i T S,d L I,j A A,n1,b L E,b L S,a E G,a J B,b B B,h K J,b B D,d M K,j9,h G G,b J L,c T I,h I E,b J K,d F S,j K B,j K F,c8,c D A,j K J,a J E,a K D,g J A,g F O,e J O,i A R,i M Q,j2,c S E,h L I]),
  ([P J Q R,P E J K,N G M O,P R S T,P Q R S],[a8,a6,a4,a2,a3,a5,a0,a1,a7,f D G,f I O,i R K,i R L,d L J,b1,b5,b A A,o2,d0,e7,f D Q,f E B,a Q B,c7,n1,o3,c6,h0,d K R,g6,f4,c5,j J R,h6,b A M,e6,n7,j E L,m2,o4,g L J,g M M,d R E,e D K,d T B,f0,g D G,u3,h G Q,f8,q2,g S Q,f L M]), ([P E J K,P Q R S,P R S T,P Q S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j G M,c3,v7,b1,a9,b5,c B I,j I O,c4,d M G,d0,e7,c B K,j K L,c2,n1,j K K,b E O,n4,b0,c L K,u1,i B A,b E Q,w5,o5,i J S,o8,a I M,i K E,z3,e1,a I I,f I I,f S L,f S T,c6,i L O,e D D,e G I,g K G,h Q K,a G Q,y9]),
  ([N J Q R,P D F I,P Q R S,P R S T,P M O S,P M O R,N E J K,N D E G],[a8,a6,a4,a3,a5,a0,a1,a7,c3,v7,i3,b1,b5,c4,h E T,v6,c2,c6,u4,d1,h G A,m7,m6,b9,i K F,i K I,f A L,g S A,i R R,e E E,i L Q,h Q K]), ([N A B D,P E G I,N B J Q,P R S T,P E F I,P D F I,N E J K,N E J Q,P M O R,P Q R S,P J S T,N G I L,P J K T,N E J M],[a6,a4,a2,a5,a0,j E L,d6,c8,m0,e3,w3,e K D,w7,b S K,j I E,d E T,n7,m7,h R F,g L Q,f L D,g I B,b O M,h M T,g5]),
  ([P J K Q,P A B D,N A J Q,N D E G,N G I L,P R S T,P D F I,N G K M,N E J K,P J S T,N O R T,N E J Q,N D J Q,P Q R S],[a6,a2,a5,a0,a1,a7,a E F,d1,a Q D,w3,g6,f4,a9,l1,l7,g K S,d0,g T Q,w7,e3,j I E,d T K,n1,d E T,n7,i K M,m7,g L Q,g M G,h E E,j A B,f L D,f O E,f O G,d F S,b O M,c I G,d4,g5,h O A,h B L,f T K,f T D,f L M,g D O,q2]), ([N G I L,N A J Q,N E J K,N D E G,P R S T,P D F I,N G K M,P J S T,N O R T,N E J Q,N D J Q,P Q R S,N B J Q,P J K T],[a4,a2,a5,a0,a1,d1,c O L,c B K,b1,a9,l1,a R A,a S T,j G J,d0,w7,b I F,j I J,n1,y6,c O S,d K R,j K Q,j K R,j1,h J A,h F Q,f8]),
  ([P D F I,N D E G,P R S T,P Q R S,N O Q T,N E J K,N G K M,N O R T,P M O S],[a6,a4,a2,a3,a5,a0,a1,a7,f2,c O L,n9,d6,a M B,b1,a9,l1,b5,z0,a S T,v6,d0,e3,j K O,j G M,b I F,u4,n1,e G A,e I M,e R J,f A E,f D G,i R K,i S J,j I J,d K R,w7,g T Q,j K S,c O S,g O J,b G L,v4,c6,i E G,t2,y3,c E Q,c I F,j1,f L D,u1,m1,j A A,w3,c A F,d G Q,d G R,i F M,i I A,g I M,h O B,g A I,f T K,g L Q,g L R,d I F,f1,j G R]), ([P A B D,N E J Q,N G K M,N D F I,P G I L,N L S T,P Q S T,N K Q R,P B D E,N A J K,P D E J],[b7,a4,a2,a3,a5,a0,a1,a7,f O E,d R K,b J T,b1,a9,b5,c Q R,w7,h T I,g L T,d A B,i G O,h J D,c R E,i A K,m2,o4]),
  ([P E K Q,P F I M,N M Q R,N E J Q,N A J Q,N G K M,N E G I,P E G K,N B J Q,P G I L,N K Q R,N A B D,N L R S,P A D E],[a4,a2,a5,a0,a1,a7,f T K,b1,a9,b5,w7,g L T,x1,d A A,i F M,f T L,g I M,h J D,a D J,c D T,i A K,f T E,c F M,g E I,h J J,d A F]), ([P G I L,N D E G,P R S T,P Q R S,P Q S T],[a6,a4,a2,a3,a5,a0,a1,a7,j G M,j K M,b1,a9,b G Q,b5,c B E,c B I,i2,j I O,d6,v4,h E T,d0,l1,b G R,b K A,c O S,c E Q,c I F,c G L,c6,i D L,n1,e3,b K B,c O M,b Q G,l4,o6,i3,d8,f L D,j K T,w3,u8,e D O,e I A,e I M,e R J,c R R,e B M,t2,m1,j A A,c A F,j L A,c D A,j L B,h M R,h O B,b K T,d G E,b K S,g F I,c R O]),
  ([N K Q R,N G K Q,N E J K,P E G I,P D F G,P B D F,P A B J,P M O R,N I K Q],[a5,a0,d F M,i K L,g B E,b9,e B E,m7]), ([N E K Q,N G I L,N E J K,P Q R S,P R S T,P E G I,P B D F,P A B J,P M O R,P E G Q],[a8,a6,l5,a4,a2,a5,a0,a1,b A B,a T E,a T F,c3,a E K,m0,f L J,a R A,c5,f G K,c4,e I S,d0,c A S,j G J,h F B,c2,n1,c B D,c B G,i2,j I F,h J R,j K T,c O S,j L E,c F B,e I R,w3,a E G,h J A,f S F,f8])
]
private def rsF9 : List (List Lit × List Cid) := [
  ([N F I M,N I J Q,P R S T,P M O R,P Q R S,P E G I,N K Q R,N D F I],[c R R,c R S,i K I,j I E,f I O]), ([N D E G,P Q R S,P R S T,P Q S T],[a8,a6,a4,a2,a3,a5,a0,a1,j G M,j K M,j L D,c3,b1,a9,c B E,c B I,i2,j I O,d6,g6,d1,c5,c4,d0,l1,b K A,e6,a Q S,c2,n1,b K B,c O M,j K T,a S I,t0,a M O,c F B,o4,a M M,a B O,e E I,e E L,f M E,m2,q6,x1,c Q A,j L F,a T M,f J E,f G S,c T E,b F L,j L G,z1,e B E,i3,g B K,e D O,e I M,f L L,h J J,w7,f T E,d A F,g E I]),
  ([P E G I,P G I M,N E J K,P D E G],[a2,a5,a0,a1,m7,e S B,a9,b M A,t7,d E K,g K O]), ([N G I L,P E K Q,N D K M,P E I M,N A J Q,N A J K,P D E G,N B J K,P F I M,N G K M,N E G L,N E G I,N F G L],[a4,a S K,y9,e6,j2,h F K,a K J,f O J,g B B,a L S,c E B,c8,a L R,g D L,f T D]),
  ([N B D E,P G I L,N L R S,N K Q R,N E J K,P F L M,N E G L,N G K M,N D J Q],[a6,a4,j G S,q8,i F M,h F B,d G Q]), ([P G I L,N K Q R,N A J Q,N G K M,N M R S,N I M O,N B J Q,P F L M,N E G I,N E J Q,P M O R,P Q R S,P R S T,P D E G,N B J K,N L R S,N E J K,N E G L,N D J Q,N D J M],[a6,a4,a3,a7,j L L,d6,i6,b M K,g B B,a J M,g O E,v2,d B Q,e4,j G Q,i1]),
  ([P J K M,N I M Q,P R S T,P Q R S,P Q S T],[a6,a4,a2,a5,a0,a1,a7,j G M,j K M,j L I,b Q B,b1,d E T,a9,b5,c B I,i2,j I O,n9,d8,v6,j L J,b M S,d0,l4,o6,t7,i Q F,l1,l9,b K A,f L A,f L B,u8,c F K,g K Q,w3,e3,i3,e G D,b K B,d D G,n7,i K M,b O K,e B R,e E R,e E T,f L D,e I M,b E B,j A B,g T Q,b O M,j L M,d B L,e6,j L K,j2,c Q R,h F K,h M S,a K I,g B B,c L J,c8,g D O,f O G,f T D,d4,h B L]), ([N I M Q,P Q R S,P R S T,P Q S T],[a4,a0,a7,j G M,j K M,j L O,b1,j I O,d D I,h F Q,n1,i A R,n7,j2,z1]),
  ([N E F I,P D E G,N G K M,N F J K],[a6,a4,a2,a5,a1,a7,b E M,c E L,j2,a9,b5,b E L,i A K,i A L,c M M,l4,a R G,f O O]), ([P B D E,N B J Q,N A J Q,N K Q R,N G K M,N B J K,N F I M,N M R S,P E F M,P Q R S,P R S T,P D E G],[a8,a6,l5,a4,a3,a1,a7,d I F,a R T,c A O,a E Q,g B B,g I A,c3,d D A,g B O,e I S,b5,o7,d B Q,c4,a R L,c Q S,h F M,g I I,h8,e4,a L B,i1,e J E,x1,q6,g I K,h L J,h L K,h L L,c S Q,d J G,a M R,g M I,h F L,f1,x6,g B F,g E A,g E R,d G M,f T F,g I O,g I S,c Q B,f L O]),
  ([P J K M,P Q R S,P R S T,P D G J,N O R S,N G M O,P D E G,P E F I,P I M Q,P M O R],[a8,a6,a4,a2,a3,a5,a0,a1,a7,a K D,f K O,c3,c G M,a J E,m0,b K A,e3,e I G,g8,i3,c4,q4,i Q F,b K B,f L D,e I D,e I M,e R J,e T B,f A E,f D G,c2,w3,i K B,h J J,h J K,b B J,b B L,f8,b D L,g S Q,c O A,h G R,j L S,c8,f0,c I J,f Q B,h G Q,g1,h0,w5,t2,q1,g S R,g T F,h F O,d4,d J G,d S R,f T B,q6,h A T]), ([N B D E,P Q R S,P R S T,N O S T,N E J K,N J K M],[a8,a6,b7,a4,a3,a0,a1,a7,c B I,m3,d D I,d D J,q7,a E K,c8,c G S,f0,b5,c B K,a J L,n1,c2,h E T,v6,g3,h9,c6,u4,n4,u1,w5,i E A,i K E,w3,j I I,q1,b G G,z2,b F L,i T L,z3,d J G,e I M,f D G,a E F,g T F,f Q B,d4,g1,d S R,f T B,q6,h A T]),
  ([N F L M,N A J Q,N K Q R,N G K M,P B D E,N F I M,P E F M,P Q R S,P R S T,P D E G,P K M R,N F I L,N O R S],[a8,a6,l5,a3,a1,a7,a R T,h5,c3,d D A,v7,e I S,n4,b0,c4,a R L,w5,o8,h8,e4,q1,f T M,e J E,z3,i J B,e R J,i T L,a I R,j L S]), ([N A J Q,N K Q R,P M O R,P R S T,N F M O,N J K M,P D E G,N E J K,N G K M,P B D E,P Q R S,N O R S],[a8,a6,l5,b7,a4,a3,a5,a1,a7,c Q K,d D J,g0,e I S,q7,a J E,a J G,c O A,b E T,b5,a J M,a E F,h8,e T Q,v6,c M Q,e4,c6,a S B,i1,e J E,e6,j L R,q6,z1,j M B,g3,a J Q,x6,v9,f M D,f T J,f1,f T G,h L J,g E T,c F F,c S Q,i T L,i J B,d G M,i K L,f O S,c R R]),
  ([N K Q R,P D E G,P R S T,N G M O,N O R S,P M O R,P Q R S,N J K M,N E J K,P B D E],[a8,l5,b7,a4,a3,a5,a7,f2,a T T,c Q K,d D I,d D J,g0,a E Q,c G O,e I S,q7,a J E,b K A,z0,a J M,n1,h8,j E F,b K B,j L Q,e4,b D M,f8,i A R,i1,e J A,e J E,b D L,e J G,j2,j M D,z1,h G O,a E E,e I M,d I I,e I E,i F F,d B K,b F L,z3,i K I,w5,c R R,d B F,h G L,e L O,i F E,x6,g Q B,d I F,f M D,f1,i T L,e B J,i J B,g B F,d G M]), ([P Q R S,P Q S T,P R S T],[a6,a4,a3,a5,a0,a1,a7,j G M,j K M,j L I,j L Q,b1,b5,c B I,j I O,l2,h E T,c B K,l1,b K A,h F D,o3,b K B,b E L,c M M,a S B,j L R,j L T,c6,j M A,j M E,f D J,f J E,w3,j J R])
]
private def rsF10 : List (List Lit × List Cid) := [
  ([P M R S,N J K M,N E J K,N A B D,P B D G,N G J T,P Q S T,P J K R,P R S T],[a6,a4,a2,a0,a1,d D K,j M F,b1,b S M,c A Q,d J T,t8,h F Q,e R I,i J L,g F A,i B I,g R O,c M S,c D F,g3,y4,c S I]), ([N F L M,P E L M,P Q S T,P K Q R,N G J T,N E G K,N D G M,P F O Q,N G J R,N A B D,N E G I,N B J K,N M R S],[a8,a6,a1,a7,c D J,c3,n4,c S I,n2,g B R,c4,y4,c T M,h8,c D F,i F S,g R O,i J L,d J F,h I L,u6,i J G,i J I,j A D,i L J,o5]),
  ([N B J K,N J K M,N F I O,P Q S T,P K Q R,P L O Q,P B D E,P F O Q,N M R S,P D E G],[a8,a6,l5,b7,a4,a3,a0,a1,a7,g E S,a E Q,g B B,g B O,e I S,q7,a J E,c M L,b E E,c7,a K M,a E O,c Q S,h8,n0,g K L,g M T,b D T,h9,e4,b I G,c M M,a F R,a G R,i1,e J B,e J E,h F K,a R G,e M G,i F S,j M I,u5,h F L,f1,c M S,i B B,i B F,i B J,i J F,b K I,i J G,i J I,g B F,g B J,b G I,c R R,c S A,c S D,c D S,b F O,i L K,i2,i M S,i O Q,e A O,h O L]), ([N J K M,P D E G,P B D E,P Q S T,P K Q R,P R S T],[a8,l5,b7,a4,a2,a3,a1,a7,a E Q,j M F,d L R,e I S,q7,a J E,b5,d J T,d O L,t8,h8,a F G,n0,g K L,c7,h9,e4,b Q T,e Q L,f A O,a K D,i1,e J B,e J E,b Q S,c6,i A L,e J K,i F S,e J R,a S M,j2,j M G,d B R,h J K,j M J,e B G,e R F,z9,f M D,b S L,i L J,x6,g3,h J O,n2,d J F,o5,u6,j A D]),
  ([N F L M,P B D G,P Q S T,P G M Q,P J K M,P K Q R,N G J T,N E G K,P E L M,P F O Q,N G J R,N A B D,N E G I,N M R S],[a5,a1,i J L,d I T,x3,d J F,o6,i G D,h I L,j M I,e L T,a O J]), ([P D E G,P K Q R,P Q S T,P B D E,P R S T],[a8,a6,l5,a4,a2,a3,a5,a0,a1,a E Q,j M F,j M K,c3,e I S,a J E,b S S,a9,d J T,d O L,t8,b Q B,f J F,c4,n0,b S F,d0,o6,t7,e7,f J L,d8,b Q O,d B M,h8,f L D,f L B,u8,g B B,g B O,g K T,c K S,d6,b Q S,i1,e J A,e J B,e J E,e B M,c Q S,b E L,e J R,i4,i F S,g F G,c M M,j L R,d B T,a R G,h F K,h J K,j M L,h F L,v9,c M S,f1,i B B,i B F,i B J,i J F,b K I,i J G,i J I,g B F,g B J,b G I,c R R,c S A,c S D,c D S,b F O,i L K,i2,i M S,i O Q,e A O,h O L]),
  ([P F L O,N D G I,P R S T,P K Q R,P E G K,N B J K,N A B D,N G J T,P Q S T,N B E F,N G I O,P J K M,N E J Q],[a2,a3,a5,a0,a1,j M F,g Q B,b Q B,c R D,d O S,t8,f1,h K A,h J O,n6,g B E,c D S,d F L,i B F,h Q A,e A M,e A O,i R B,i S A,i2]), ([N M O S,N D G I,P F L M,N G J Q,N F L O,P I O S,N L M S],[a2,a1,b O D,b T M,a9,b O E,c S J,y3,g M D]),
  ([N D G I,P B D I,P F L M,N B J K,N A B D,N B E G,P R S T,P Q S T,P J K M,N E J Q,P K Q R,P E G K,N G J T,N G I O],[a8,a6,a4,a2,a3,a5,a0,a1,a7,a F O,j M F,c F I,c K Q,c T D,c3,c L E,b1,a9,a E O,a J T,c4,a G L,h J B,d0,e7,a B R,c Q B,j M O,f L B,d6,b F A,c K J,c K K,h J M,b T R,d Q G,j M Q,x2,i R B,o5,e D S,i L T,h O Q,e M D,h Q F,c S O,a O E,j D Q,c T R,g D R,h Q E]), ([P J K M,N G J T,N B J K,P F L M,P R S T,P Q S T,P K Q R,N A B D,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j M F,j M M,c3,g B O,b S S,b Q B,f J F,b1,a9,d O L,t8,c4,b Q O,b I E,d0,e7,c2,b Q S,o9,f L B,d6,v6,f E E,v1,e J R,t2,a S I,h K F,f4,d1,a L B,g B K,h J T,x1,j M R,g B G,a F E,c D I,j D Q,a K K,h K G,h K D,b9,d F R,h J S,i L T]),
  ([N G J T,N A B D,P Q S T,P F L M,N B J K,P K Q R,P R S T,P B D E],[a8,a6,b7,a4,a2,a3,a0,a1,a7,j M F,j M M,j M S,a I Q,u8,b1,b5,d O L,t8,q7,c M E,a B B,c7,c2,f D R,b Q T,e E M,e1,o9,b Q S,u5,c6,v1,f1,f4,d1,c5,a F E,f F L,g B K,e L A,n6,g B E,g B G,a G L,e O Q,d6,g3,m7,e J R,c D S,c K J,c S T,h J T,i B F,c T D,b K I,f G M,h Q A,b G I,i L K,e A O,b F O,i2,i M S]), ([N A B D,N B J K,P Q S T,P F L M,P B D E,P K Q R,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j M F,j M M,j M T,a I Q,c3,u8,g B O,b1,a9,d O L,t8,b D B,c M E,c4,a B B,d0,c7,f D R,c2,b Q T,e E M,o9,b J B,b Q S,v1,b D J,f E E,a S I,b J R,t2,b R T,d1,c5,e L D,f1,j D Q,v9,u5,e7,f L B,d6,e J R,e K D,h J M,h J O,h J T,h K G,d Q G,b F F,d7,b9,f G D,h R F,i L T,b O D,c A G,x2]),
  ([P E J K,P I O S,P G I Q,P A B D,P O S T,N G I L,P B D E,P J K Q,P K Q R,P K Q T],[a6,a3,e F M,f I F,i A F,f J G,i O Q,d S G,o3,h B Q,f M I,d4]), ([P I O S,P G I Q,P A B D,P K Q R,P O S T,N Q R S,P E G I,P B D E],[a8,a6,a2,a3,a0,a7,f G G,c3,t8,b G Q,c R D,i A Q,c4,c7,m2,c2,o4,f F L,i O D,j O B,d6,d R I,d R K,h O T,d I J,i O Q,e I J,h T G,f O E,g Q T]),
  ([N J K M,P O S T,P B D E,P K Q R,P F L M,P E G I,P A B D,N Q R S,N L O S,N B J K],[a8,a6,a4,a2,a3,a0,a7,g F F,d O L,t8,b1,c L L,f F R,c7,i B B,c5,b Q T,e1,j O D,m2,b Q S,o3,d7,h J T,b A S,j A R,b A R,e F M,d S B,f M I,g S J,d4]), ([N M O S,P A B D,P K Q R,N Q R S,P E G I,P B D E,P Q S T,N D E I,P F L M,N B J K],[a8,a6,a2,a5,a0,a1,a7,a A Q,d O L,t8,d Q S,b T O,i2,c7,b T M,b Q T,j O E,b Q S,l4,e7,f Q B,c K S,d6,c K A,e A J,d R K,g Q R,h J T,h T F,d7,d F G,j O D])
]
private def rsF11 : List (List Lit × List Cid) := [
  ([N J K M,N E J R,P E G I,N Q R S,P M O S,N B D F,N E J K,N D J K,P F L M],[a2,a0,m7,u5,t8,b9,c J D,i M F,i B B,h O T]), ([N E J K,P M O S,N Q R S,P E G I,N M R S,P F L M,P B D E,P A B D,P K Q R],[a8,a6,a2,a3,a5,a0,a7,c K S,d6,v4,t8,d Q S,a R A,a E S,y7,d R I,c5,c7,f E T,w7,m2,d S S,o4,j O G,l4,f O E,g L Q,g L R,d I F,c J D,h O S,i B B,b9,h O T,i M F]),
  ([N B J K,N M R S,P K Q R,P Q S T,P B D E,P F L M,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j M F,j M M,j O A,c3,d D A,b1,a9,t8,c4,d R B,c7,c2,b Q T,e1,b Q S,o3,f E E,t2,g6,f4,d1,e6,f F L,j O F,b S J,j O I,e F M,e7,f I G,t3,f M I,f M J,b S L,i L K,d S B,d4,q2,b9,g F E,g S I,o7]), ([P M O S,P B G I,P B E R,P R S T,P K Q R,P A F G,P J K Q,P E G I,N J K M,N K Q S],[a8,b7,a3,a5,a0,q7,c2,e R A,i L K,b9,m7,o2,e O Q,b A D,f M A,e A R,e B A,g E K,h T B]),
  ([P A B D,P E Q R,P B D E,P G I Q,P K Q R,P O S T,N Q R S,P E G I,N A B J],[a8,a6,a4,a2,a3,a0,a7,d S B,j O D,a B A,d O L,t8,b1,d7,f F R,c7,g S J,e1,c F G,c G L,a D B]), ([P E J K,N J K M,P F L M,P K Q R,P B D E,P G I Q,P O S T,N Q R S,P E G I,N A B J],[a8,a2,a3,a0,a7,t8,f F R,c7,f6,c5,e O Q,t3,n6,j O L,f1,z5,u5,e M G]),
  ([P B J K,P F L M,P B D E,P K Q R,P R S T,P Q S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j M F,j M M,c3,b1,a9,b5,d O L,t8,c4,o6,c7,c2,b Q T,e B G,e R F,z9,e1,g J S,b Q S,c G L,c6,a B K,g6,f6,d1,c E I,u4,f F L,j O K,b M J,i2,b M I,d F G,j O M,n9,d6,h G A,a B J,e J R,c E A,h J T,e O K,d7,i O Q]), ([P F L M,P K Q R,P R S T,P Q S T,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j M F,j M M,j O O,b S S,b1,a9,b5,i8,t8,j O A,j O J,b S F,d0,c A T,c7,c A Q,b S Q,f L D,c A L,h3,e1,b S L,b R O,c6,f D A,f I G,b R Q,d1,c5,n9,m2,e G E,j O G]),
  ([P A B D,P I M R,N F L M,P R S T,P K R S,P E G I,N A J K,P B D E,P D E J],[a6,l5,a1,f O E,d R K,f Q B,h T E,h T J,g1,i Q D,h A K,d J G]), ([N E J K,N J K M,P R S T,P E G I,P B D E,P Q S T,N I K Q,N D E G,N F L M,P G L M],[a8,a6,a2,a0,a1,c Q K,m7,j M F,h G A,d E L,c S I,d I T,n2,b9,h2,d J T,a K L,m6,n3,i L K,i M F,a K K,e I K,z9,i S B,y4,e D T,h O R,h O T,i L Q,j O R,c D F,c D I,g R J,g B G]),
  ([P E J K,P E G I,P M O S,N F L O,N F I M,P J K Q,P K Q R,P Q S T],[a8,a5,a0,a7,f I F,f I G,a T K,b S J,f G R,b S L,d E J,o7,f F L,i L J,i L K,o5,b9,j A D,f G D]), ([P K Q R,P B D E,P R S T,P Q S T],[a8,a6,a2,a3,a5,a0,a1,a7,j M F,j M M,j O Q,c3,b S S,a9,b5,t8,n4,b0,c S I,n2,i B A,c4,b S F,d0,b E B,c7,b F D,o8,b B F,c2,b Q T,a D R,u4,b Q S,e G M,t2,d1,f F L,j O T,n9,c K S,d6,j O S,a E S,l4,o6,x2,f L B,f L D,l9,i R B,f Q D,o5,d J F,d I F,e M S,e G E,e G Q,c F F,i M E,g T J,h O R,u6,h O T,i L O,d J R,j O R,g R I,c D I,g B G]),
  ([P E G I,N E J K,P M O R,N Q R S,P B D E,N K Q R],[a8,a6,a3,a5,a0,a1,d M S,c3,d6,v4,i S L,c4,c5,n2,c2,h J R,e J R,d L B,i3,e K T,j A R]), ([N J K M,N E G I,N K Q R,P B D E,N A B D,N D E L,N Q R S,N E J K,N F J K],[a8,b7,a4,a2,a3,a5,a0,a1,a7,d I S,d M S,d O Q,c Q K,d A T,i A M,q7,d O S,i S L,b1,b5,e4,c M M,h8,n2,i2,e1,i A L,h I G,g3,c6,j2,v9,x6,d1,f1,e D E,e D F,f M D,d L B,i E F,e D O,h J I,c R Q,d G L,i T A,e B Q,i J E,g I F,d I J]),
  ([N E J K,N A B D,N K Q R,N Q R S,P B D E,P M O R],[a8,a6,a4,a2,a3,a5,a0,a1,a7,d L E,d M S,j Q B,c3,d6,m0,d O S,e3,i S L,b1,b5,c4,a J M,b S K,d A Q,d E D,n2,i2,h8,e4,h F D,d Q G,g9,b E L,e K J,g Q M,c M M,a S B,j Q D,o6,i3,u8,e J R,f E E,a S E,h J M,i E F,i E G,i B K,v9,x6,d1,j2,f1,e D F,h J I,c R Q,d G L,i T A,e B Q,i J E,g I F,d I J]), ([P B D F,P E J K,N K Q R,N Q R S],[a6,a4,a2,a3,a5,a0,a1,a7,d D T,d O Q,d O S,d Q S,i S L,b1,b5,b A A,e7,i2,e1,o3,c6,c5,a M D,e K T,n6,e L J,d L B,e O O,e Q E,d I M,i T A])
]
private def rsF12 : List (List Lit × List Cid) := [
  ([N A B D,N K Q R,P B D E,P M O R,N Q R S],[a8,a4,a2,a3,a5,a0,a1,a7,d O Q,j Q E,d O S,e3,i S L,b1,b5,e J K,f I A,j Q F,b S K,n2,i2,e1,x5,f1,d Q G,c6,d M J,g L K,u5,i5,f6,h Q R,z5,e K L,e M F,i T A,d K G]), ([N K O S,P D F I,P A B D,P I K Q,P B D E,P K O R,P E J K,N I K O],[a8,d G L,d M A,g S B,h Q O,d S B]),
  ([P J Q R,N G I L,P I K Q,P A B D,P D G J,P B D E,P Q R T,P E J Q,P E J R],[a8,a6,a0,e G B,i A B,c3,f M I,d S E,c4,d4,c2,x8]), ([P E J K,P B D E,N Q R S,P A B D,N K Q R,P K O R,N F G L],[a8,a6,a4,a2,a3,a5,a0,a1,a7,a A Q,b T G,d D T,d M S,d O Q,j Q F,b S R,c3,c M G,d Q S,i S L,b5,b T E,b A A,d R O,e A F,z4,c4,l2,e1,e7,i2,d M E,c2,e4,o3,c6,b A G,a G R,e6,f4,y9,o4,f F K,j Q I,i T A,j Q J,d L B,d S M,g G M,g G T,g R T,d4,d T S,e A S,d S E,h D L,h Q T,h T T,g O O,i O E,d7]),
  ([P B D E,P Q S T,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j M F,j Q A,c3,b1,b5,i8,d L E,i S L,d M G,l2,c A T,d A Q,d L G,f D R,e4,t6,o9,e3,j Q G,b S G,b S K,a A Q,i1,d Q G,v1,f E K,g Q O,e A E,j Q K,d6,j Q B,y7,y9,a T B,i E G]), ([N K Q R,N E J Q,P E F L,N Q R S,P K M R],[a5,a1,b S K,i S L,d Q G,n2,h J M]),
  ([P I K Q,N G I L,P A B D,P D G J,P K Q R],[a8,a6,a0,c3,c4,c2,f A T,i F S,d4,d S O]), ([P K Q S,P F M Q,P D F M,P A B D,P B D G,P Q S T,P J K Q],[a6,e I K,f K F,f O G,o3,g R K,d S R,i J I]),
  ([P L M Q,P B D G,P A B D,N B D F,P D F M,P Q S T,N Q R S,P G L M,P E F L,N E J Q],[a8,a2,a3,a5,a1,a7,a F F,d D S,h J M,t8,b5,g A L,e Q S,n4,n2,c7,h9,i E G,i S L,d S O,d S R,j Q O,u6,d J R,j Q Q,i L J,o5,j A D,e I J,i J G,f O G,c T L]), ([P A J K,N L M Q,P E F L,N E J K,P J K Q,P Q S T],[a2,a5,a1,e I K,a9,l4,d D K,g3,b S L,d J F]),
  ([P B D G,N E J Q,N B D E,P D E G,N E J K,N Q R S,P Q S T],[a6,a4,a2,a3,a5,a1,c I M,d D S,a E K,a J E,a J G,c8,f0,c I D,j0,d J T,t8,d Q S,a J L,f A E,v6,h I T,h J O,h J Q,h9,i4,u4,c J D,c J F,d S R,j Q R,j Q S,f O G,g M E,g M I,h I O,d J F,i J L]), ([N F L M,N L M Q,P J K Q,P Q S T,N I Q S,P D G I],[a5,a0,a1,d J F,d I T,n2,b O J,d0,b S J,d F B,f L B,b S L,g M Q,f D A]),
  ([N L M Q,P D G I,N F L O,P A B D,P J Q R,P Q S T,P E F L,N E G I,N E J K,N I Q S,N Q R S],[a8,a6,a2,a5,a7,d Q G,h0,d O L,d O S,d Q S,c7,b S B,j R A,h F J,g3,f B I,t7,f L B,b O I,l7,i L T,d T E,o5,g T I,x2,d B J,b O D]), ([P J K M,P D G I,P G I Q,N Q R S,P R S T,N F L O,P M O S],[a6,a5,a7,f B R,x2,i R B,c F K,o5,e F A,i M E,h D D]),
  ([N D J K,P D G I,P G I Q,P A B D,P Q S T,N Q R S,P M O S,N I K Q,N J K M],[a0,g R S,c J S,g M Q,b9,i L K,i M F,i S B,h D D,d T J]), ([N E J Q,N E G I,P R S T,P Q S T,N E J K],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j M F,j Q L,c3,b1,i8,d D S,d J T,d O L,t8,c8,f0,j0,c I F,c4,h J B,c A T,b M Q,c7,h J O,h I I,j Q T,h8,t2,t6,d4,e3,f B J,d5,j R B,f A T,b M O,h J M,n2,j R D,j R E,f B T,f D A,i L J,i L K,o5,d B F,j A D,f B I])
]
private def rsF13 : List (List Lit × List Cid) := [
  ([P D J K,N K Q S,P D E K,P E K Q,N Q R S,N E J K,P E F I,P E F L,P A B D],[a8,a6,a4,a2,a3,a5,a0,a1,a7,a L G,d D O,c3,d Q S,a R B,b5,a J L,d S S,c4,t7,e1,h9,c2,d D K,z1,g3,c6,a F R,b S L,n4,n2,d4,o7,i S L,e T J,f A T,i L J,i L K,o5,b9,j A D,f B I]), ([P E J Q,N E J K,P E F L,N Q R S,P A B D,P D E K,P E F I,P Q S T],[a6,a2,a5,a1,b A B,i8,a L S,e T K,c A T,a L K,b T E,j R G,t6,d D Q,l7,d T E,b Q S,i3,i S L,g3,n2]),
  ([N D J K,N E J K,P Q S T,N Q R S,N B D E,P E G I],[a8,a6,a4,a2,a5,a0,a1,a7,j6,c3,l7,v4,c8,q8,f0,j0,d J T,d O S,t8,d Q S,a T O,c4,g6,f4,h I T,b S B,c I O,c2,u4,j R I,a S J,g K O,h J O,h J R,h K F,a K I,a S I,c I G,c I J,a O A,h G A,h K B,h K D,l4,f L B,d Q G,d F R,f O I,f O Q,d J F,i L J,i L T,f L M,i S B,c E F,d T J,w4,h D F]), ([N E J K,P Q S T,P R S T],[a8,a6,a4,a2,a5,a0,a1,a7,j M F,j Q L,j6,c3,a9,t8,c8,q8,f0,a T O,c4,c7,c I O,c2,j R I,j R F,h J R,j R J,t7,f D A,g3,m7,n2,b9,i L K]),
  ([P Q S T,P R S T],[a8,a4,a2,a3,a5,a0,a1,a7,j M F,j Q L,j R K,b1,a9,b5,d O S,t8,c8,e7,c7,o2,e1,f I G,c6,b T E,f4,d K L,m9,e S L,e S M,h D J,d K G,i S L,i2,i T A,d T S,e T D,g G M,d L B]), ([P E J K,P A B D,P R S T,N J K M],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,j R L,q7,b1,b5,z0,c2,c B B,f2,d Q M,j7,c7,i2,e1,i S L,o3,c6,b Q T,e F M,e S M,f4,j Q O,f I I,f M I,m9,d M T,d4,h T A,d S F,h B O,h B R,i L Q,g M Q,b9]),
  ([P B D E,N D J K,P R S T,N J K M,P A B D],[a8,a6,b7,a4,a2,a3,a0,a1,a7,j Q L,j R M,q7,b1,b5,z0,d6,c2,l2,h E T,c B B,f2,d Q M,y7,d R I,e4,c6,j7,c7,d D S,i1,c5,i2,m8,d1,m2,m7,h O R,j O G,b9,h2,i L Q,e I L,j O R]), ([P K R S,N F L M,P R S T,P G M R,P A B D,P G I Q,P B D J],[a8,a6,a2,a3,a5,a0,a1,a7,j R L,c T S,n4,b0,c S I,d J D,i B A,z0,i T F,h0,o8,a M O,c B B,f2,i S T,c7,a D R,a M L,j7,b Q T,i Q L,h9,o5,e I L,i S D,e G M,i M E,f Q B,d T J,t2,g1,h D D,d4,d S R,f O G,i J J,i J M,h A R,d J G]),
  ([N D J K,P A B D,N J K M,P R S T],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,c J S,j R L,j R M,j R O,q7,b1,b5,z0,f0,j0,c2,h E T,v6,h G B,c B B,f2,d K A,g3,o3,c6,u4,c I J,j7,n4,n2,d J D,h G A,g M K,o5,i S L,c I G,h I S,i M E,j Q O,g K O,b O F,h I R,h I I,b I B,b G S,j R Q,i L O,h B S,a G J,d T I,e A A,i L E,b F O,d S O,d4,g M Q,h E Q,d B F,i O R]), ([P A B D,N J K M,P R S T],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,j R L,j R M,j R R,q7,b1,b5,z0,c K S,c2,l2,h E T,v6,h G B,c B B,f2,d K A,d Q M,e4,o3,c6,u4,j7,c7,h G A,i2,d S S,i S L,a E S,b Q T,e E M,j Q O,f0,j0,c I G,f D B,d M T,g3,h I R,h E R,n4,e A A,o5,i L O,e R T,g J Q,y9,c E B,f M F]),
  ([P A B J,N I K Q,N A B D,P B D I,P I K R,P D F L,P J R S,P R S T],[a6,l5,a2,e B S,j R L,f J Q,g J T,z0,b L O,d K A,a I S,g R Q,y4,c D F]), ([P D E G,P I K R,N E I L,N A B D,P B D I,P D F L,P R S T,P L O S,P K Q S],[a8,a6,a4,a2,a3,a0,a7,j R L,c3,a J E,c8,z0,c4,g K L,f2,d K A,c2,e4,b T G,b G J,e J B,b F O,i F S,i L E,j R T,f M D,c E O,c E S,h I R,e J J]),
  ([N F L M,N K R S,N J K M,N E J K,P R S T],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,c K T,d D Q,j R K,j R S,q7,b1,n4,c S I,d J D,b5,z0,c8,c2,f D M,v6,h0,i T D,h G B,c B B,d K A,i S T,a E S,c6,u4,c7,j7,h G A,e M G,o5,g M R,g M S,i L O,c D I,x1,e L M,j S A,d1,e O J,m7,h O R,c E A,g B L,c S T,a I B,c D F,i O R,e B A,g R J,h S T]), ([P I K R,P F I K,P R S T,N F I M,P A E J,P B D F],[a8,a4,a2,a3,a5,a0,a1,a7,f J K,j R L,e L I,c M K,b1,i B Q,b5,d M E,z0,c F D,c R R,h O K,f D M,c B B,e G E,j7,i2,i L F,i R B,b F O,c6,e E J,c5]),
  ([N K R S,N E J K,N J K M,P R S T],[a8,a6,b7,a4,a2,a3,a0,a1,a7,d D Q,c G A,c Q K,j R K,j R S,j S B,q7,b1,b5,a J M,z0,c8,g3,c2,f D M,v6,e4,c B B,f2,d Q M,j A F,a J Q,x6,c M S,c6,j7,c7,t6,v9,e6,c5,i2,j Q E,f1,j2,e L A,z1,i F S,i B J,j S D,i L Q,c R R,b9,g B F,m7,e B G,d1,f M D]), ([P D E G,N E J K,N J K M,P R S T],[a8,a6,a4,a2,a3,a1,a7,a T T,c Q K,j R K,j R S,j3,a J G,a J M,z0,c8,h G E,e4,h F D,d K A,d Q M,i T B,b I G,e J E,b E L,c7,i J J,c M M,b Q T,b K I,e R I,g B B,a R G,h I K,i B F,a J S,c M S,a J R,h F L,c D F,c S I,y4])
]
private def rsF14 : List (List Lit × List Cid) := [
  ([N E J K,N J K M,P R S T],[a8,a6,b7,a4,a2,a3,a0,a1,a7,c K T,c Q K,j R K,j R S,j3,j S F,q7,b1,b5,z0,c8,c2,h E T,v6,c B B,f2,d K A,d Q M,i T B,a E S,c6,u4,j7,c7,f6,d1,h G A,i2,b Q T,e M G,m7,m6,e I L,e R I,i S D,g M R,b9,f Q A,g B K,e D T,c D I,i M F,a D I,g B G,h O T,g R J,i B B,c D F,c F O,g B L,g3,c S I]), ([N J K M,P R S T],[a8,b7,a4,a2,a3,a0,a1,a7,j R L,j R S,j S G,q7,b1,b5,z0,c8,c2,l2,c B B,f2,d K A,d Q M,j A F,e4,j7,c7,t6,e J K,e1,j Q G,a K G,c6,b Q T,e O Q,f6,d1,c5,f I I,z5,f M A,f F L,n6,e M G,d M T,f1,c D F,g M S,h T A,u5,g R Q,x1,e B A,n4,g J R,o5,i L O]),
  ([P L M R,P K R S,P R S T,P I Q R,P D F O,N A B D],[a8,a6,b7,a4,a2,a3,a5,a0,a1,a7,j R L,j S I,c3,f L I,c8,b1,b T J,o1,z0,f J F,c4,b S O,t5,i K E,e I G,g8,f B Q,f I A,i3,d K A,d B M,c2,b Q J,i S D,u8,g B O,c F K,d6,v6,f E E,f J T,b R G,c Q S,e J R,e K B,u4,t2,e B S,e F A,h L O,h K F,h D E,g B D,c D I,g Q Q,g B G,g K B,g R J,c E B,h O T,y9,e A D,f O J,i J J,h L E]), ([N B D F,N A B D,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,a A T,c B T,f1,c D F,j R L,j S I,c3,c8,a9,z0,e T O,c4,o6,e7,f K R,f2,d E G,d K A,d Q M,j A F,c G L,c2,u8,g B O,n9,d6,j7,t6,v9,i2,e3,i3,j Q E,i R B,f L D,e J R,e B S,e G E,e I B,h J O,h K F,a I T,i F S,c E F,o5,a L B,g I D,g R Q,i M B,i M E,x1,a J R,g J T,g K A,h I R,i L O,g R R,g B D,j S J,d J G,g I R,g L G,d Q G,h Q F]),
  ([N G K R,N A B D,N A J K,N E J R,N B J K,N E J Q,N M R S,N D F O,N D F L,N O S T,P L O Q,N F G K,P K Q R],[a8,a6,a4,a2,a5,a0,a1,a7,c D F,c L G,c R I,b K I,c3,v7,c S I,a9,a F E,i B F,i E L,c4,i B D,i B S,i E M,a M T,c F E,c M S,c S J,c2,i K B,d A S,y2,a B O,h F L,i M B,g B G,h F O,f O O,d1,g B K,h O S,f L L,c S T,f O K,h K G,g E B]), ([N F L O,P B D E,N E J R,N B J K,N G I L,N K R S,P F L M,N G K M,N O S T],[a8,a6,a4,a0,a7,o5,c3,c M S,i L O,c4,h F L,c2,g B B,h O R,d1]),
  ([N A B D,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j R L,j S I,j S K,c3,c8,b1,a9,z0,f J F,c4,l4,o6,e7,f J L,f K R,f2,d K A,d Q M,j A F,c G L,c2,u8,y4,n9,d6,d9,j7,t6,c S I,i2,e3,i3,j Q E,i R B,f L D,e J R,e L K,f E E,e B S,e G E,e I B,i B L,t2,i4,a I T,i F S,j2,c5,g I G,e L D,g B E,j S L,i J J,j S M,i B F,i B J,h Q A,g B F,h O K,h F K,i L Q,c R R]), ([P B D E,P F L M,N Q R S,N E J K,P A B D,N G I L,N M R S,P M O S],[a6,a4,a3,a5,d6,i S L,a J M,j O I,e4,d1,i1]),
  ([P F L M,N D J K,P F O Q,N D J R,N A J K,P A B D,N M R S,N Q R S,N O S T,P L O Q,N E J K],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j6,c3,d6,d Q S,d3,b1,i2,a T O,c4,j R R,b S J,c2,l9,i Q K,f J R,f E F,h D A,t2,i4,h K F,f4,j S Q,f0,j0,c I J,c I O,h F L,h F O,h J M,h J O,a K I,a L A,f O Q,d Q G,o5,f O G,f O I,i M B,d4,h B T,h D B,h I S,h F J,h D F,g K O,w4,f L M,c E F]), ([N B D E,P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j R L,j S I,j S O,c3,a E K,f0,j0,a9,z0,f J F,c4,z4,l4,t7,e7,f K R,f2,d K A,d Q M,j A F,c G L,c2,l7,g K R,n9,m3,j7,t6,u4,i2,e3,i3,i R B,i S L,f L D,d T I,e G E,e I B,h D A,j S R,i F S,h J O,h K F,b D I,d J G,h I R,o5,c I J,d G E,h Q B,h B S,c I G,i L O,g K O,j R Q,h I I]),
  ([P R S T],[a8,a6,a4,a2,a3,a5,a0,a1,a7,j R L,j S I,j S O,j S S,c3,b1,a9,z0,n5,f J F,a A Q,c4,l2,l4,e7,f K R,f2,d Q M,j A F,f D R,d B M,c2,d6,j7,t6,o9,i1,y7,d R I,i2,e3,i3,v1,h J B,f L D,h O M,f O J,t2,i B L,y9,j S Q,h O R,b E A,n4,d I F,o5,j O R,i L O]), ([P D E J,P F M Q,P A B D,P B D E,P D F M,P J K Q,P E G I,P M O R,P I M Q],[a2,b3,y7,d R J,d3,j I E,e I I,h R L,f O E,g R A]),
  ([N M R S,N G I L,P A B D,P D G J,P B D E,P K R S,P J K Q,P D F M,P E G I,P M O R,N F I M,P M O S],[a8,a6,a2,a0,b3,c3,f9,d J S,m5,d3,c4,i K D,c A O,c2,c A R,o7,b6,j T A,d6,e F R,f I E,h S K,f M I,i K J,d S D,d4,x8]), ([P I K Q,P D G I,P E J K,P A B D,P B D E,P M O R,P K R S,P E G I],[a8,a5,a0,a7,b3,a T K,f G Q,d E J,f B A,x8,i S O,d S D,g4,h S K,i K E]),
  ([P D G I,N D E K,P M O R,N K Q R,P E J K,P A B D,P B D E,P K R S,P E G I],[a5,a0,a7,b3,j T D,q1,i K L,g4,b9,f I S,g L S]), ([N K Q R,P E G I,P M O R,P K R S,P A B D,P D G J,P B D E,N F L O,N F I M],[a8,a6,a2,a5,a7,h5,h0,e3,f F R,b S K,n7,j I E,b A D,y7,d R O,d6,j T E,d4,f M I,e F O,e F R,i S O,i K E,w5])
]
private def rsF15 : List (List Lit × List Cid) := [
  ([P E G I,P B D E,P A B D,N F L M],[a8,a6,a2,a3,a5,a0,a1,a7,b3,c T S,v7,a R A,n4,c S I,d I T,x3,d J D,b5,i B A,d3,h0,d0,i T G,b E B,a M O,c7,a M L,h9,j T F,e I I,f I E,f O E,f Q B,d6,g1,d R J,h R B,h R L,g R B,u1,f L A,i M K,m7,d E T]), ([P G I L,P A G J,P M O R,P L O Q],[a8,a4,a3,a5,a0,a1,a7,b1,b5,t2,c7,f E E,e1,i3,c6]),
  ([P B D E,P A B D,N F L M],[a8,a6,a4,a2,a3,a0,a1,a7,j T G,c G M,b1,n4,b0,x3,i B A,l2,h0,o8,e4,a E B,i1,a D S,d1,j T I]), ([N I M Q,P K Q R,P L O Q,P A B D,P D G J,P E F O,N G I L,P D E I,N F I M],[a8,a6,a2,a5,a0,a1,a7,b3,n7,d D A,d E T,a9,c7,d3,b M S,d0,e I I,y5,f L A,f Q B,g M K,g M Q,g1,c F S,h I S,d4,f R K,b F J,d K A,d S Q,f O G,d K B,i S I,i I I,e F K,g R M,m4,c F L]),
  ([P B D G,P K Q R,P D E I,N F L M,P A B D],[a8,a6,a4,a2,a3,a1,a7,b3,j T J,c3,c T S,v7,a J I,n4,b0,b5,i B A,d3,j0,c4,a M L,h0,b E B,o8,h9,e S J,c7,d S M,d S Q,a T L,e I I,t2,i I I,c I O,f O G,f Q B,j T K,a K I,g1,h I K,g R L,d K A,u1,i S I,i M K,e G T]), ([N Q R T,N D J R,P D G I,N E G I,P E F O,P M O T,P I M O],[a2,i O O,d K A,h D D,h I I]),
  ([P K Q R,N E G I,P A B D,N F L M],[a8,a6,a4,a2,a3,a1,a7,b3,j T J,c G M,v7,n4,b0,c L K,x3,d J D,b5,i B A,d3,c I A,j0,c I F,h0,b E B,o8,a I L,e4,c7,a E B,g A K,b Q T,y5,i R D,a D S,a K F,b Q S,c F K,l7,g K Q,j T I,e E S,d T I,a S K,c I J,j T K,j T L,d4,g T G,d B F,i Q A,j T M,i S I,d T K,e G T,h E F,i M J,h L D,d K B]), ([P D J K,N D J R,N M Q S,N F L O,P M O R],[a8,a2,a5,a7,a Q E,h0,i K E,c7,w5,d J K,i S O,j A E,f D A]),
  ([P O R S,N D J K,P D G I,P M O R,N I J S],[a5,a0,i M J,l3,b9,g M Q]), ([N D J R,N I J S,P D G I,P A B D,P M O R,P D E I,N K Q R,P E F O,N E G I,P M O T,N M Q S,N F L O],[a8,a6,a5,a7,b3,j T Q,c3,l7,j T R,c4,w5,d K B,h8,q1,h L D,f B A,g T F,i T D,a G I,a Q J,d T T,i3,h E K,g M Q,i Q A,d B F]),
  ([N O R S,P D J K,N E I L,P M O T,P B E G,P D E I,P A B D,N K Q R,P E F O,N I K R],[a8,a6,a4,a3,a5,a7,b3,d D A,d K B,d O A,g4,g K K,h L M,i K E,q1,e4,e E Q,h E L,e S I,f M F,i T D,c E B,d T T,g G J]), ([N I J S,P D G I,N F L O,N E I L,P M O T,P B E G,P D E I,P A B D,N K Q R,P E F O,P M O R,N E G I,P L M Q],[a8,a6,a5,a1,a7,b3,h5,c3,d D D,i T G,c4,i M G,h8,j T S,f B D,b L M,d M Q,d T I,l7,j T T,m4,i S O,d J K,f D A,j A E]),
  ([P D G I,N E I L,P A B D,P M O T,P B E G,P D E I,N K Q R,P E F O,P M O R,N F L O,P D F I,N E G I,P L M Q],[a8,a6,l5,a5,a7,b3,l A A,c3,d L L,i T G,b L Q,h E J,c4,h8,f B D,f B E,i T Q,d J K,q1,f B A,g T F,i S M,i T D,j T T,d T T,l7,a G I]), ([N O R S,P Q R T,P B D J,P D E I,N I J Q,N K Q R,P E F O,N I K R],[a7,b3,c B Q,d K B,g4,h L M,z3,q1,e M R,g S R]),
  ([N E G I,P A B D,N F L M],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,j T J,j T O,c3,b1,n4,c S I,x3,d J D,i B A,j0,c I F,h5,c4,h0,e3,i S T,i T G,a M O,b B F,e1,h8,b S K,u4,c G L,c L S,o3,u1,j T I,e S F,y9,a S K,c I J,l A B,d4,a F Q,d S M,d S Q,d S R,i I D,i I J,b M G,c T E,b F L,l A D,i S O,i I B,q1,d J K,j A E,e I K,i J I,f O G,c T K]), ([P O R S,P E G I,P M O R,N B D E,P G L M,P J K Q,P D E J],[l5,a5,a0,l3,i S O,e S O,m7,h G A,b9,c I G,i M J,e R R])
]
private def rsF16 : List (List Lit × List Cid) := [
  ([P K Q S,N B D E,N F L M,P E G I],[a8,a6,a2,a5,a0,a1,a7,b3,c3,v7,n4,c L K,d I T,x3,i B A,d3,c4,h0,d0,a I L,b B F,c2,c7,g A K,u4,f F M,e S O,l A F,b L J,n9,w5,z3,q1,e G A,y5,g K O,c I G,h G A,h K B,f L A,u1]), ([P A B D,N F L M],[a8,a6,a2,a5,a0,a1,a7,b3,j T J,l A E,c3,v7,n4,c L K,d I T,x3,d J D,b5,i B A,d3,l A G,c4,d0,i T G,b E B,a I L,b B F,b T F,i S O,c2,i S Q,g A K,u4,w5,n7,i K E,q1,j I E,e S R,e R S,e T B,c I G,i3,h G A]),
  ([P J K M,P E J Q,P M O R],[a6,a2,a5,b3,f I A,i3,d3,n9,e G A]), ([N E J K,N D G I,P F O R,P E G I,P M O T,N A B D,P Q S T,P D F L,N B E G,P E J Q,N J K M,P G L M],[a4,b3,c Q K,m7,h G A,c8,a L L,c S T,g B L,e K M,i Q A,c D F,h S G,h A Q]),
  ([N K Q S,P E G I,N A B D,P A F G,P D F G,P J K R,P F O R,P M O T,P D F L,P G L M,P M O R,P L O S],[a8,a6,a3,a5,a0,a1,a7,b3,c3,n0,z5,i T D,b5,f F T,i L J,i T G,c4,h9,e M K,c2,e O I,f F Q,h J R,l A J,g M R,g M S,c D I,x1,e L L,c F G,l A K,e O T,h S K,f L T,n6,e A T,c D F,g G Q,h B A]), ([N J K M,P K Q R,P J K Q,P M O T,P E G I,N E J R,P F O R,P D F O,N A B D,P G L M,N D J K],[a8,a6,b7,a2,a0,b3,h Q G,g M R,q7,b F J,d3,c K S,m7,h G A,c D I,c2,e R E,b9,g B G,g B K,i Q A,g R J,h A Q,c E A,f G I,h R I,i O O,e A Q,i S I]),
  ([P E G I,P F O R,N F L M,P L O R,P L O S],[a8,a6,l5,a4,a2,a3,a5,a0,a1,a7,b3,l A I,c3,v7,t5,b0,c S I,d I T,x3,d J D,b5,f F S,i B A,i K E,i K Q,d3,c8,c4,c7,d0,i T G,b E B,g6,f6,c5,o8,e I S,b F T,c2,b R G,u4,z5,v1,x7,e M K,a S I,t9,f F M,c F K,z6,q1,z3,e R E,f I E,e E S,g B D,y4,n9,d6,c D F,e G A,e K A,h K F,l A M,c E S,f L A,i S E,n7,u1,e E A,h J S,g T J,b9,c D I,i Q A,g B G,h R I,h A Q]), ([P J K M,P L O R,P F O R,N E I L,N F L M,P D E G],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,l A I,c3,i A O,c S I,d I T,x3,d J D,d3,c8,c4,d B M,d0,o6,i3,i T G,c2,e J D,f L A,u8,g B B,g B O,y4,i I D,u1,e B O,a L B,c Q S,c D F,x1,h I L,h B A,i I I,g I J,q1]),
  ([N E F O,P D F O],[a4,a J R,a J S]), ([P K Q R,P E F O,P F O Q,P B D E,P D E G,P J K Q],[a6,a2,a3,b3,f J G,d3,d B M,e R E,e J D,g B B,i I I,h I K]),
  ([P D F O,P D E G,N E I L,P B D I,P B D J,N O R S,P M O T,P B D E,P J K Q,N E G I],[a8,a6,a4,a2,a3,a5,a7,b3,l A R,c3,a J E,d K B,g4,d3,i T G,c4,e T Q,b F J,h8,d B M,h I I,l A S,e J A,e J D,q1,i S T,b F L,i I D,z3,h B A,l A D,g I J,c E S,e B O,f M D]), ([N O R S,N F L M],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,l A I,c3,c G M,v7,b1,n4,b0,c S I,x3,d J D,b5,i B A,c B L,d K B,g4,d3,c8,c4,l2,h0,i T G,o8,a M O,c B J,i K E,c2,e4,c7,a E B,f L S,o5,a D S,e M K,l A O,j T I,a S M,d1,a S K,e J D,l A Q,i I D,g M S,x1,l A T,c D F,e L G,y4,e B K,e R E,f M D,i S T,c E O,c E S,l A D]),
  ([N L O R,P L M Q,N G I L,P M O R,P O R S,P G L M,P B D E,P E F I,N F L O],[a8,a6,a2,a3,a5,a0,a1,a7,c G K,d J K,d D A,v7,h0,l3,i S O,f6,i T J,i T Q,a R L,f E T,c7,e4,o8,b R F,b R I,e G R,e G T,i I J,i M J,j A E,b9,z9,f I G,g B O,m7,c Q S,d1,e J E,g B B,i J I,h I L]), ([N K Q R,N F L M],[a8,a6,a4,a3,a5,a0,a1,a7,l A I,l B A,h5,c3,c M R,b1,n4,x3,b5,i B A,c8,c4,l2,e1,e3,l3,i S O,a R Q,b B F,c2,e4,b S K,c6,u4,u1,l B B,q1,f F M,i I B,d1,e J D]),
  ([P I J S,P M O T,N E J R,N G I L,N D I M,P D F O,N D G I,N E I L,P J K Q,P K Q R,P B D E,P A F I],[a8,a6,l5,a2,a3,a5,b3,h Q G,v7,b F S,f J G,d3,e G T,b F R,d B M,i S E,i S I,e J D,d K A,d1,g R J,m7,f G I,c S T,i O O]), ([N F L M],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,l A I,l B A,l B D,c3,c M R,b1,n4,b0,c S I,x3,d J D,b5,i B A,d3,c8,c4,l2,h0,l3,o8,a R Q,b B F,c2,e4,c7,u4,e I I,e R E,y5,e1,f I E,i R D,g B O,y4,g M R,g M S,c6,d6,h G B,c Q S,c D F,c D I,x1,e K A,f R O,g B G,g F B,l B E,m4,i M J,c G B,l B B,c S T,u1,m7,c F R,d1,f R M,e J D,h I Q,i I M])
]
private def rsF17 : List (List Lit × List Cid) := [
  ([P M O R,P O R S,P D E G,P B D E,P K Q R,P J K Q,P Q R T,N F M Q,N F M O],[a8,a6,l5,a4,a2,a3,a5,b3,f7,e I J,e R F,f B T,f I F,f J O,f K E,i S I,v7,e I S,a J E,c O A,m0,f K I,f K L,l3,c B Q,g B B,d6,d B M,f A I,d0,j L R,d B B,f R L,g F D,u5,g3,e K D,i1,e J E,i I I,f E S,h F K,c D S,h R M,f1,i M J,f R J,g E T,c R R,g G B,c S M,g B F,c S R,i T R,h I K,w0,c F Q,i D F]), ([P K Q R,P J K Q,P B D E,P D E G,N G J S],[a8,a6,l5,a4,a2,a3,a5,a1,b3,f7,b Q T,c3,e I S,a J E,a9,d3,b Q S,c4,n0,d0,e I I,e R E,f J M,i I I,f A E,h8,f A R,u8,g B B,b K E,i B M,e B O,h I M,v2,h F L,j L R,c M O,x6,c M S,h F K,a R G,i B F,i B G,t5,d Q M,c O A,g4,h I J,l B G,b8,d B S,q5,g I T,y3,f Q L,g E O,f O M]),
  ([P Q S T,N E J Q,N M O R,P B D F,N G I M,P E F I,P J Q S,N G J T,P G I Q,N K Q R,P D F G,N B J K],[a8,a6,a4,a2,a0,a1,b3,i J F,j D O,c3,u8,h2,o1,a9,c4,e B R,m5,c2,i L L,g I S,h J I,g E Q,c R Q,c S K,g I F,h J Q,i D G,c O B]), ([N K Q S,N E J Q,P E F I,N I K O,N Q S T,P O R T],[d M T,i T E,h J I,d G K]),
  ([N B J K,N M O R,P B D E,N G J S,N K Q R,P E F I,P D E G],[a8,a6,l5,a4,a2,a3,a5,a1,b3,f7,a E Q,g B B,c3,d D A,g B O,e I S,a J E,c A I,o1,a9,l1,d Q A,a E O,d B Q,c4,a R L,m5,d0,h8,e4,j5,g9,g B G,a G R,a K G,i1,e J A,e J E,i I F,b F L,i E F,i4,h F K,h F L,q5,n7,v9,x6,y3,q4,f1,c T A,i L B,e D Q,h J K,l B J,l B K,b K J,i I B,b G K,d G M,b F R,g B F,g B J,c R T,c S B,c D S,i M T,i O S,e A Q,h R D]), ([N M O R,P J K Q,P D E G,N G J S,P B D E],[a8,a6,l5,a4,a2,a3,a5,a1,b3,f7,l B I,c3,b O S,e I S,a J E,a J G,o1,a9,l1,c4,n0,e T Q,f A B,m5,d0,h8,h9,d B M,o9,j5,a K D,e J A,e J K,i4,v6,b D D,c M M,a S B,j L R,l B L,a I R,o6,d D K,z1,g3,b S M,q5,x6,i I D,y3,f M D,b M G,d B G,e B F,e B I,d B K,d D L,b F L,i T E,i L B,e B R]),
  ([P L O R,P E F I,P D E G,P B D E,N G J S,N K Q R],[a8,a6,l5,a4,a2,a3,a5,a1,a7,b3,f7,h5,c3,d D A,e I S,a9,q1,d Q A,c4,a R L,h8,e4,b G G,a K G,i1,e J A,b G F,i I F,e J K,b F L,i4,e J F,n9,z3,h F L,e G A,a J Q,x6,c M S,h J I,v9,f M D,i D B,c R Q,f1,e B O,g I F]), ([P J K Q,P D E G,N G J S,P B D E],[a8,a6,l5,a4,a2,a3,a5,a1,b3,f7,a E Q,l B I,l B M,c3,b O S,e I S,a J E,a J G,a9,c4,n0,e T Q,f A B,h8,h9,d B M,o9,a F R,a K D,i1,e J A,e J K,i4,v6,b D D,c M M,a S B,j L R,l B O,g4,l3,i S O,z1,g3,e M I,i I B,x6,u5,d G M,i K L,f M D,f1,c R R,e B I,g B F]),
  ([N E G M,P B D F,N J K Q,P B D E,P D E G],[a8,a6,l5,a4,a2,a3,a5,a1,a7,b3,a E Q,b L L,h5,e I S,a J E,a J G,a9,b5,c7,b L K,b S S,n0,e K O,e K T,e L D,d0,n3,i Q F,t5,h0,d L I,d Q M,d B D,b S T,h9,d B M,y8,b I M,d B F,c6,g4,e L F,b Q M,a K D,d B S,h G M,h G Q,i D S,e6,e R L,b D L,x6,j2,g F S,c O A,f M D,h G O,d I G,i D T,c T B,i K T,e D J,z1,c R R,n7,i T R,e B L,w0,g B B,g B F,g F D,g G D,i D F,c S R,c K L,h I K]), ([P E G M,P I L R,N I M Q,N L O Q,P D E G,P B D E],[a4,a2,a5,a1,b3,a K S,e J G,g F L,t5,a9,g4,d0,e B T,e K K,e R K,i E O,e R L,d Q O,v2,e R M,f M M,i M A,x6,d J M,h O F]),
  ([P D E G,N G J S,P B D E],[a8,l5,a4,a2,a3,a5,a1,a7,l B Q,e I S,a J E,a9,b5,c7,g K L,n3,i Q F,h0,e4,d B F,i1,e I T,c6,i D S,y8,d B E,l B S,h G Q,l B R,a J Q,f1,v9]), ([N J K S,N G J M,P I O Q,P O R S,P M Q R],[a8,a2,a0,b3,i K T,d3,x4,i Q Q,i E E]),
  ([N F I M,N I M Q,P A B D,P D G J,N D E G,P I L Q,N J K Q,N I M O,P B D E],[a8,a2,a3,a5,a0,a7,b3,c G G,n7,b M M,b E K,d G S,b B J,b9,c7,d3,a D R,d I G,d0,i Q F,b B R,t5,d Q M,f J A,g4,i T R,l D A,e G K,c6,d1,m7,e F S,h T L,f M I,d R S,d4,g L S]), ([P J K S,P F I M,P D F I,P B D E,P A B D,N J K Q,P I L Q,P E J K],[a8,a2,a3,a5,a0,a1,a7,b3,b R A,b A J,a M B,a9,c7,b A I,b A T,e T S,e7,t5,d R R,d S D,i D R,y8,b I I,g M M,g4,g L Q,f4,d T A,f I S,f3,d K O,g D G,g S L]),
  ([P J M O,P B F G,P A B D,P D J K,P A D E,N F I L,P K Q R,N L O Q,P F I M,P E J M],[a2,a3,a1,e D L,t8,a9,m9,e F T,h K T,f M J,e G G,h S S,q2,f O B,d S D,u3,g S L]), ([N G J K,P F I M,P B D E,P A B D,P D F I,P A D E,N F I L,P E J M,N J K Q,P G I O,P I L Q,N G K M],[a8,a2,a5,a0,a1,a7,b3,d K J,i D T,i D R,b I F,a9,c7,b O O,d I G,f4,i Q F,d O O,g M M,l D E,d K O,e I O,f I S,f R R,g L Q,g O Q,d R R,h S B])
]
private def rsF18 : List (List Lit × List Cid) := [
  ([P F I M,N J K Q,P A B D,P D F G,P D F I,P A D E,N F I L,P B D E,P I L Q,N G K M,P E F I],[a8,a2,a3,a5,a0,a1,a7,b3,n0,a R B,a9,c7,h9,i Q F,t5,z1,g4,d R E,l D D,g L J,i K T,x4,l D F,d S L,g K M,d R L,d R O,d R R,h G G,h K T,d K O,i D O,e I O,h S B,d4,f R R,g O S]), ([N J K Q,N I M O,P A B D,P I L Q,N G J S,P B D E,P D F G,P D F I,P A D E,N F I L,P E F I],[a8,a2,a3,a5,a0,a7,b3,l B T,h5,d O G,n0,b9,c7,d3,d0,h9,t5,i I I,g4,b K E,l D G,b B J,c G F,q5,l D B,b B R,a D R,i D S,b I T,f M T,f O D,i Q O,e F D,e G G,i D O,j J R]),
  ([P G I L,N I M O,P D F I,P A B E,P B D E,P A B D,N G J S,P I L T,N G J K,P I L R],[a6,a2,a5,a7,b3,l B T,i I Q,b I E,d O G,b M K,i J A,o9,c6,b J S,v1,l4,e7,i F T,i G A,f G J,f O E,c K S,m5,g4,i F J,e A Q,l3,h R K,q5,g L Q]), ([N F I M,N G I L,P B D E,P A B D,P J K Q,P F L O,N G J S,N B D F,N I M O],[a8,a6,a3,a5,a0,b3,l B Q,e8,b E K,q5,c0,d I B,c T S,b9,d1,b E J,i T G,a M L,c J F,h9,j T B,f G E,i D A,g4,f I S,l3,i S O,m7,e F O,h R R,f M I,d R R,d4,g L S]),
  ([P M O R,P O R S,P A B D,P J K Q,P F I M,P D F I,P E F I,P B D E],[a5,f I S,l3,i S O,g L Q,z1,d R R,h R R]), ([P D E K,N M O R,P J K Q,P D F G,P B D E,P E G M,P A B D],[a4,a2,a5,a0,a1,d R O,f O E,b1,a9,b A D,l4,h K S,o2,f3,h F Q]),
  ([P O R S,P F I M,P B D E,P A B D,N F I L,P J K Q,P B F G,P D F I,P D F G,P E G M,P E F I,N G J S,P G L O],[a6,a2,a3,a5,a1,b3,l D L,e Q L,a9,o1,l D M,d0,m5,g L Q,h3,e G F,w7,e Q Q,y7,d K O,d6,a D M,e7,f M J,d K E,g M M,q2,h S Q,d S S,d S D,u3,g S L]), ([P E K M,P F I M,P D F I,P B D E,P A B D,P L O R,P M O R],[a2,a5,a7,b3,m0,h Q S,d3,d0,d S B,f J A,g S D,i K M]),
  ([N I M O,N F I L,P A B D,P F L O,P B D E,P E F I,N G J S,P G L O,N B D F,P A B E,P I L T,P I L R,P I L Q,P A D E],[a8,a6,a2,a3,a0,b3,l B T,o4,d D A,z4,d3,d R B,l D I,c Q G,e T Q,l D J,f4,d1,l D K,a S O,l D O,d O J,g4,i B R,l D Q,g L Q,d R O,f O E,h M T,e I I]), ([P D E K,P M O R,N D E G,P I M Q,P J K Q,P B D E,P A B D],[a4,a2,a3,a5,a0,a1,a7,b3,d R O,f O E,b1,b5,d3,b A D,e I G,e1,e I I,c6,j I E,d1]),
  ([N E G I,P M O R,P I M O,N G J S,P I L T,N D E G],[b3,d1,c O F,i J A,i G B,b J S]), ([P J K M,N D E K,N B D L,P E G I,P F L O,N L Q R,P B D E,P A B D,P M O R,P I M Q],[a6,a5,a0,a7,b3,l A J,f I A,l3,d Q R,j I E,d6,g4,d R J,b T T,i B R,h R L,h R I,g R D,i O T,c K B]),
  ([P K Q R,P E G I,P F L O,N L Q R,N D E K,P D F I,P I M O,P M O R,P E F I,P B D E,P A B D],[a8,a6,a2,a0,b3,f G B,v7,m0,d Q R,d E T,n3,e I I,f I E,f Q B,d6,l E A,d R J,f R I,h R B,h R L,i M J,g R E,g4,c K E,i B R,i Q A,h R I]), ([P D G I,P E G I,P B D E,P I K Q,P M O R,N D E K,N K Q R,P A B D,P E J K],[a8,a5,a0,b3,j T D,a T K,d O A,f G Q,d E J,x8,h Q K,d S B]),
  ([P M O R,P I M O,P B D E,N B D F,N G J S,P A B D,P F L O,P D F I,P E F I,N B D L,N E G L,P I L T],[a8,a6,a2,a3,a5,a0,b3,f7,l B T,c3,c T S,m0,d3,c O Q,c O R,l D T,c4,a M L,b M S,n3,i I K,a S L,c2,h9,l D S,l E A,l E B,i K L,j I E,f F M,j A R,i S O,l E D,g4,d4,d S M,f M I,i F G,e G A]), ([P B D G,P E J K,P M R S,P I M R,P O R T,P J K Q,P G I Q,P A B D,P D G J],[a2,a5,a1,o2,a F R,d S M,f M I,a9,d S S,b F L,e F O,d0,i L B,j5,e G D,e F L,i T E,d A I])
]
private def rsF19 : List (List Lit × List Cid) := [
  ([P D E Q,P D G I,N D E K,P O R S,P O R T,P J K S,P E J K,P E G I,P K O S,P B D E,P A B D],[a8,a0,d S D,d S E,a T K,h S J,i A A,h S I,d L T,d E K,h S R,h S F,g O O,i O G,x4]), ([P E J K,P G I Q,P A B D,P B D E,P J K Q,P O R T,P M R S,P I O Q,P O R S,P E G I,N G I M,P D G J],[a8,a6,a0,o2,b I A,a S R,c3,h2,b A D,a T J,c4,i K S,l E F,d R O,d S A,c2,c J I,g Q I,i L I,l E G,x8,g S J,i L L,x4,f I G,i O B,i O S,i A I,h E B,d S I]),
  ([N K Q R,P E G I,P A B D,P J K Q,P O R T,P M R S,P B D E,P I O Q,P O R S,N G I M,P D G J,N I K R],[a6,a0,b M G,d E M,h2,j9,l E I,d6,y7,d R J,d R K,h J R,h J T,h R G,i L L,x4,i O S,e I K,h T I,f O E,c Q R]), ([P E G I,N M O R,P A B D,P G M O,P B D E,P A B E,P D G J,N G J S,P I M O],[a8,a6,a2,a0,a1,b3,c3,o1,a9,t6,l1,d3,c4,m5,b M S,f G A,n3,c2,q4,h2,b G B,i L G,b S M,f F Q,l E J,b Q T,e I I,f I E,b Q S,f O E,f Q A,n9,d6,e G A,d R J,h K E,h R L,f R B,g R E,c K D]),
  ([P E F I,N E F L,N G J S,N B D F,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,a R M,a R O,a E I,l B T,d D A,a J Q,x6,c M S,a R B,z4,a9,b5,o4,c D S,v9,a R I,h F G,n0,a F K,f1,c O Q,o9,h9,d R B,v1,c Q D,c Q E,c Q F,f G J,l D R,f A M,n3,l E E,b B J,e T Q,o1,f3,m5,l E K,d1,c O F,c6,i F J,y3,i Q S,b J O]), ([P J K M,P G I L,P F I L,N B D I,P D F G,P F G K,P B D E,P A B D,P D G K],[a6,a4,a2,a3,a5,a0,a1,a7,b3,b1,a9,b5,d3,l4,e7,f O E,f O G,f O R,f Q F,d6,a B T,y7,d R I,d R J,h J D,w7,h O I,a L M,g L O,g L T,i G A,i A R,c F J,g4,h K E,i F M,l3,a K R,h R L,a G B,g R E,c K D]),
  ([N E F L,N B D F,P B D E,N G J S],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,a E I,l B T,l E L,a J Q,z4,b1,a9,b5,d3,a G O,a J K,a R A,q9,v9,n0,g K L,g L B,d0,a G M,a J J,d1,c O G,f1,h9,a M S,o9,j5,a F J,b E L,v1,c J B,c K I,f G J,i A K,a M G,f A J,l E M,b G D,i A L,c6,b L G,a S B,b I T,d S L,e E G,e T Q,e T R,g K M,d M M,d R E,a D A,h5,i K E,d R L,d R O,d R R,f M L,g4,h G G,h K J,h K M,e D B,i D O,b E R,h K T,i Q O,j K E,g L M,g J K,c F J,a F T,i F D,c K D,h S A,g Q S]), ([N E G I,N F M O,N B D F,N D E J,N E K Q,P O R S,P A B D,N G J M,N J K M,N D E I,N D E G],[a4,a2,a3,a0,a1,a7,a K A,d1,c O F,d J O,z4,b1,b5,i D O,n0,h K J,c6,h K T,h9,y3,e E G,e T S,g L M,d S L,i Q O,a F O,q5,c J M,g L J,i D E,c F B]),
  ([N M O R,P E G I,P A B D,P B D E,N G J S,N D E J,P D F G,P D F I,N E K Q],[a8,a6,a2,a3,a5,a1,a A Q,d6,n0,a9,h9,e7,x5,x0,h K T,g L I,g L J,f3,q5,l E K]), ([P D E K,P E J K,P A B D,N G J S,P B D E,N B D F],[a8,a4,a2,a3,a5,a0,a1,a7,b3,f7,a A Q,d R E,d R L,d R M,d R O,d R Q,d R R,l B T,l E O,a T K,z4,b1,a9,b5,a A O,h I F,c1,a S G,d R D,h G G,h R S,h K O,i K E,g4,l E Q,a Q S,h G K,h G J,v0,o4,l E R,i K F,i S O,l D I,h R R]),
  ([P O R S,P M O R,P A B D,N G I L,N G J S,N B D F,N I M O,N K Q R,P B D E],[a8,a6,a3,a5,a0,f7,l E O,h5,f I S,l3,i S O,b9,g3,f J I,e F O,l E S,o3,g L S,f M I,d4]), ([P M O R,N I M O,P B D E,P E J K,N G J S,N B D F,P A B D],[a4,a2,a3,a5,a0,a7,b3,l B T,a A Q,l E S,b M A,f I A,z4,b1,b M K,d3,a A O,d E K,n0,g K M,h9,c6,g6,d1,v0,e6,a Q S,o4,l D I,o2,f I E,l E T,g4,q1,b G G,l E D,d4,d S M,f M I,b F L,e G A,z3]),
  ([N I M O,P E J K,P A B D,N G J S,P B D E,N B D F],[a4,a2,a3,a5,a0,a7,a A Q,l B T,l E S,l F A,d O G,z4,b1,b M K,a A O,c O J,b O B,u7,q5,d O J,e7,g K M,a S S,b O A,c6,f G J,x4,g6,f4,d1,v0,b G O,e6,a Q S,a S O,o4,l D G,l D O]), ([N M O R,N F G M,P A B D,P E G I,P B D E,P D G J,N G J S,P I M O],[f3,a A Q,l E K]),
  ([P E J K,P A B D,P B D E,N G J S,N B D F],[a8,a6,a2,a3,a5,a0,a1,a7,b3,l B T,l E S,l F B,c3,z4,a9,b5,d3,c4,n0,g K M,e7,n3,c2,h9,c6,o2,f I E,d1,f G A,b B K,l F D,i K L,b G G,f F M,l E D,i S O,d4,g4,d S M,f M I,b F L,e G A,z3]), ([P A B D,N B D F,N G J S,P B D E],[a6,a4,a2,a3,a5,a0,a1,a7,b3,f7,a A Q,l B T,l E O,l F E,z4,b1,a9,b5,c O J,a S G,d6,g3,h F F,a K E,y7,d R I,d R J,l4,o9,h J B,h J Q,w7,f O E,f Q B,v1,g L O,g L R,g L T,f O J,c J D,c J E,a G E,h O O,h R E,g4,c M B,l3,f3,i D E,h K E,o4,g L D,q5,y3,l E K,c K O])
]
private def rsF20 : List (List Lit × List Cid) := [
  ([P G J Q,P J K O,P G I R,N G K O,N D K M,P D F I,P M R S,P J K M,P D F G],[a3,a5,a1,b3,f A F,f A G,l9,i Q S,i2,h B I,w8,d I K,i G L]), ([N K O S,P O R S,P G I L,N G K O,P G I R,N F I L],[b3,b T A,i G L,i F K,d I K,b E G]),
  ([P F I R,P Q S T,P E G M,P G I L,N M O R,P J K M,N D K M,P D F I],[a6,a2,a5,a1,b3,a O S,h B I,o1,z8,a9,m5,g O D,e7,i Q S,b E G,n9,i F Q,e G D,h K E]), ([P J K M,N G J Q,P E G M,P D F G,P B D J,P G I R,N M O R,P G I L,N D K M,P D F I],[a6,a2,a5,a1,a7,b3,c A I,w1,a9,t2,d A M,c F K,e7,u2,n9,d Q O,f L B,l F J,d I K,i G I,i G S,e E T,e G D,g T B,h K E,f3]),
  ([N G J Q,N M O R,P G I R,P G I L,P J M Q,P E G M,P B F G,P D F G,P B D J,N D K M,P D F I],[a8,a2,a3,a1,a7,b3,b J E,l F K,z8,a9,t2,d3,d K O,g O J,c6,b I O,e Q M,e Q O,g A S,g B A,h5,i Q M,e O A,e Q J,d Q O,h K S,i R G,f3,i F Q,h A D,b E G,i G S,d I K]), ([N M O R,P G I R,N G K O,P D F I,P D F G,P G I L,P B D K,P J M Q,P E G M,P B F G,P B D J],[a8,a2,a3,a5,a1,a7,b3,o1,z8,a9,d3,m5,e M T,l F L,h A B,e O A,h5,e Q L,c6,i D L,l F G]),
  ([P J K M,P G I L,P M O R,N L O S],[a6,a2,a3,a5,b3,f J F,l3,c G L,g4,j T I,t5]), ([N E G I,P D F I,P D F G,P E G M,P B F G,P D G K,N A B D,N G J S,N D E G],[a8,a2,a3,a5,a1,a7,b3,a K B,d1,c O I,a I J,n0,a9,b5,a K A,i I E,a I I,h9,d0,c D G,j5,a F Q,a F S,e L S,e M T,g O G,i D O,t4,l F M,l F O,c6,b I T,e L R,i Q O,i K E,g4]),
  ([P G I L,P M O R,P E G I],[a5,a1,a7,b3,b5,f F S,h G K,g4,f I S]), ([P J M O,P O R S,P E J K,P D F L,P B D E,P M O R],[f7,f I L,i Q O,g L K,e J M]),
  ([N K S T,P D J M,P B D J,N L M Q,P Q R T,P K Q T],[a8,a4,a2,a3,a5,a0,a1,b T I,d M F,b1,a9,d Q J,f D O,d0,e M Q,i T R,i Q G,d K R,b I I]), ([P O R S,P B D J,P J O Q,P D F L,P M O R,P I L R,P B D E,P D J K,P A F G,P E F L,P E J K],[a8,a2,a3,a5,a1,a7,b3,f7,l F S,e R L,f I S,i S O,b5,d3,g L R,e M I,h5,d M D,i J S,c7,h0,d Q M,g Q F,h I A,l F T,g F M,e K I,e M L,f M B,g O L,h S B,i K R,h R T,g O R,d J M,f Q M,h B D,e D B,g J E]),
  ([P M O R,P D J K,P B D E,P E G I,P D F G,P D F L,P E F L,P E J K,N A B D],[a8,a2,a3,a5,a0,a7,b3,l F R,a O O,i S K,d3,f6,e9,f B M,z5,d E J,e M F,b L I,d M M,l G A,g4,t5,i K E,c7,e J L,e M K,a Q D,f M B,d O A,e M R,h Q K,i F B,e E E,g R T]), ([P J K Q,P E Q S,P A B E,P O R T,P D J K,P B D J],[a4,a2,a3,a5,a0,a1,e M I,g G R,w1,b1,a9,e A T,b Q I,e1,i T E,j5,d K F,e M F]),
  ([N K S T,P B D J,P O R T,P J M O,P D F L,N J K M,P B D E,P E J K],[a8,a6,a4,a2,a3,a0,a1,a7,f7,d L O,d M F,d L L,b1,a9,b5,u5,e J M,i T O,f D O,j5,g L K,c6,e M F,e Q B,f I J,g6,f6,d K I,d F Q,f M A,b T B,i2,h S L,l G D,d K K,i E B,b T I,d Q O]), ([N D E J,P A F G,N A B D,N M O R,N J K Q,P D M O,P D F G,P Q S T,P J M R,P D F L],[a8,a2,a3,a1,b3,f7,b R M,h5,f M B,o1,a9,g L K,m5,e Q B,h K T,h S M,f M A,e E B,e A T,g K M,g G S,y8,f Q I,f3])
]
private def rsF21 : List (List Lit × List Cid) := [
  ([N G I L,N J K Q,N A B D,N M O R,P E G M,P B D E,P E J K,P D F G,P D F L,N D J M,P E F L,N J K S],[a8,a2,a5,a0,a1,a7,b3,f7,d A K,h5,f6,e9,a9,c7,d3,i K R,e7,i Q M,d J M,u5,d Q O,h B B,h B M,h O F,l G F,e K K,a L D,e K F,h K S,f3,f Q I,f Q R,g J F,f M O,e D B]), ([P G I L,N J K M,P D F G,P E G I],[a2,a3,a5,a1,a7,a9,b5,h G K,c6,e T F,g K M]),
  ([N J K M,P D F L,P B D E,N A B D,P E G M,P D F G,P E F L,P E G I],[a8,a2,a3,a0,a1,b3,f7,l G I,x5,d L O,a9,u5,g3,f6,e9,j5,l G B,z5,o1,x0,l1,e M F,m5,e M O,l G E,d L T,e M L,i K R,l G G,d J M,b R D,e J K,g G R,h B B,i T E,g L K,e Q B,h S M,f M A,e A T]), ([N I M R,P L R S,P J K M,P E G I,P B D E,N M O R],[a6,a2,a5,a0,a1,b O A,h2,a9,x4,f G A,e7,u2,d6,v4,e9,i L R,i M D,l9,h J T,e J S]),
  ([P L R S,N M O R,P E I M,P J K M,P E G I,P B D E,P D F L],[a8,a6,a2,a5,a0,a1,b3,l G K,c3,d L M,o1,a9,b O B,c4,b S A,m5,e7,h K G,c2,d6,f F Q,e J S,b M B,i Q S]), ([N M O R,N A B D,P E F L,P E G M,P B D E,P J K M,P D F L,P E I M,P E G I],[a6,a2,a5,a0,a1,b3,l G L,o1,a9,d3,d J M,m5,o6,t7,e7,h B M,u8,a O R,d6,v4,a O Q,f6,c D M,e M T,h B J,i Q S,e J S,h K E,h M G,f3,e B O,f Q I,g I L]),
  ([N B D F,N G J S,P B D E],[a8,a6,a2,a3,a5,a0,a1,a7,b3,f7,l B T,l E O,l F F,c3,z4,a9,d3,a A T,c D A,f1,c4,d M G,d0,c E D,g L E,c2,f A A,f J R,o9,h F O,v1,f G J,g M I,l F Q,l G J,o6,f L A,j D Q,l G M,l3,l A J,g4,h K G,i K M,b9,h J S]), ([P M O R,P J K M,P B D F,N D E G,N G J S],[a8,a6,a4,a2,a3,a5,a0,a7,b3,f7,l A J,c O J,c3,m0,e I G,g8,f I A,l3,i3,b1,d3,c4,d0,u8,y4,h F F,d K B,g4,f E E,c2,f L A,e B O,o9,b F J,t5,i K M,v1,g I G,t2,a S I,d1,c5,g B K,h J S,j I E,m2,g B E,b9,f G L,h K G,i B E,i B F,d A R,a M T,c F E,y2,f L L,g E B,f O K]),
  ([P E G I,N E J Q,N M O R,P B D F,P J K O,P E G K,N B J K,N E J K],[a8,a6,l5,a4,a2,a5,a0,a1,b3,c3,u8,d6,v4,a E K,d8,o1,a9,l1,c4,f4,c5,e I S,m5,d0,e B M,c2,a F E,g B E,j5,g F I,a S I,g B K,h J R,g B G,h K A,f3,g B D,c F G,d F K,h K E,a B R,i S F,a S O,g D R,e E A,c Q I,c S K,i L L,i B G,h R J]), ([P D F G,N E J Q,N M O R,P E I M,N D E G,P J K M,P B D F],[a6,a4,a2,a3,a5,a1,a7,b3,a F I,m2,e K Q,e K R,e K T,n6,b Q B,o1,z8,a9,o9,d K O,e O M,m5,l4,o6,u2,h K G,i4,v1,u8,g B E,y4,d A D,q5,l G R,e B M,b D F,d F J,i A K,d1,g F J,f3,i Q S,a M M,j2,t2,c F B,j4,h K E,x1,a R R,d Q O,a K O,g D S,h J Q,e B R,b8,f O J,c S K,g I Q,f Q J]),
  ([N E G M,P D I M,P B D F,N A J K,N M O R,N B E F,N E J Q,P Q S T,N D F G,N D E G],[a6,a2,a3,a5,a0,a1,b3,a K T,c O T,c K F,o1,z8,d O R,a9,a K R,l2,h J B,m5,g L F,a M J,h G D,i4,c S K,b E L,c R F,h J Q,c K I,f O T,h J D,g D Q,i G Q,x1,f F G,f O F,f R A,e5,c K D]), ([N E J Q,P J K M,N D E G,P B D F,N D E I,N G J S],[a6,a4,a2,a3,a5,a0,a1,a7,b3,l G Q,b Q B,f J F,b1,a9,b I E,h J B,d0,l4,o6,e7,u2,o9,v6,v1,l G R,d1,c O F,t2,y3,d Q O,c Q G,d A D,f L B,l G S,c R E,c R J,g B I,l G T,h K E,e0,i F Q,h J E,d O F,i G T]),
  ([P J K M,N G J S,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,b3,l B T,l G O,c3,b Q B,f J F,b1,a9,l G Q,c4,b I E,d0,o6,e7,o1,c2,o9,j5,y4,d6,v6,m5,v1,a M I,a S I,f G J,g B D,l I A,y7,e J S,t1,c D I,l9,i Q S,i2,c T J,d F J,w8,e L S,g B E,c5,c R J,i F J,i G M,d O F]), ([N A E K,P A B D,N F K Q,N M O R,N F G M,P B D F,P G J K],[a2,a3,a1,f O A,f O D,a9,f R G,e5,c K D]),
  ([N F G M,P A B D,N M O R,N F K Q,P B D F,P G J K,N D F G],[a8,a4,a2,a3,a1,a7,b3,l I D,a M K,c R L,c M I,b B O,b B Q,i B O,o1,a9,d3,c S K,l2,e F G,f D O,b B M,d I O,h5,c7,m5,d S K,i Q M,e G G,d Q O,h K J,h K O,i G J,f R A,f F D,c K D,l6]), ([P A B D,N F K Q,N M O R,P B D F,P G J K,N D F G],[a8,a4,a2,a3,a5,a0,a1,a A S,l I E,b B O,f J F,b1,c5,z8,a9,e B B,b B M,x5,l2,f E L,a I G,d S K,x0,c T O,i F Q,a I F,f D T,f F B,a O I,g M B,d S L,c J M,a F L])
]
private def rsF22 : List (List Lit × List Cid) := [
  ([P F G M,N D F G,P G J K,P B D G,N M O R],[a8,a4,a2,a3,a5,a0,a1,a7,b3,c A I,f J F,b1,c5,d L F,a9,d3,x5,e1,f D O,f D Q,f E L,x0,d M K,h5,c7,c T O,i F Q,f D T,i Q M,d O F,a O I,d Q O,g A T,i R G,e Q G,e Q J,h G I,h K K,c R J,i G T]), ([N D F G,N M O R,P B D F,P E F K,N J K M],[a8,a4,a2,a3,a0,a1,b3,a M B,b1,c5,z8,a9,d3,o0,c6,e O E,e1,h5,n3,f F F,d A D,l I F,c D G,l I G,a M K,g M A,c S K,x1,g D Q,g E M,h K O,g B A,e Q J]),
  ([N J Q S,P J K Q,P D F G,P B D E,N F I L,P B E J,N M O R,N J K M,P E G I,N G J Q,P G M O,N D E G,N I J Q],[a8,a2,a3,a0,a1,b3,l G I,b J Q,x5,o1,a9,f4,e9,l G O,x0,m5,a F E,m2,e Q B,i G J,i L B,j4,h2,h A S,f G A,m7,x1,d A D,q5,e J K,g F B,g L J,j J M]), ([P G M O,P B E J,P E J Q,P B D E,P D F G,N F I L,N M O R,N J K M,N G J Q,N D E G,N I J Q,N G J K],[a6,a2,a1,d K D,d G O,a9,l1,c6,j5,y8,d1,l I J,e J S,e Q F,d6,e O O,e O R,d K F,i T E]),
  ([N M O R,P E J Q,P B D E,N G J S],[a8,b7,a4,a2,a3,a5,a0,a1,b3,l B T,l G O,l I B,b1,o1,d L F,z8,a9,d3,x5,d L Q,d L R,q7,m5,x0,c2,b S M,i I G,i I D,c O L,b L M,a R F,l I I,e K O,e K T,e L E,n6,c6,e Q B,e Q D,e6,f6,e9,b L S,j9,b F L,l I K,f3,g F O,g L I,h F Q,e B T,e J S,f M O,i L A,m6,f Q R,d F S,e K K,h O G]), ([P D E J,P A D E,P E J K,P K Q R,P B D E,P E J Q],[a2,b3,f M O,g J B,d3,e D B]),
  ([N J Q S,N B K O,P B D F,N F I L,P D F G,N B E G,N J K Q,N D E J,P M O R],[a8,a2,a3,a5,a0,a1,a7,b3,a F I,b R A,c Q L,h5,m0,e K O,n6,a J A,d G O,c7,d3,f I A,n3,a G T,t5,c6,b9,e Q J,g4,y9,g F S,e I O,i K T,i Q O,c T B,c Q M,h K R,f S D,d I G,f L L,g G G,c F B]), ([P J Q S,P G O Q,N J K Q,N B K M,P B D F,N F I L,P D F G,N B E G,P E J Q],[a8,a2,a3,a7,b A F,e K O,n6,c7,e A K,e Q F,g G I,d Q M,f L L,d Q O,c F B,i G G,j J Q,e Q A,i T R]),
  ([P D F G,N J K Q,P M O R,P B D F,P E J Q,P B D E,N D E G,N G M O,N J K M],[a8,a2,a3,a5,a0,a1,a7,b3,a F I,b A F,a J F,c O S,b L L,d L Q,h5,m0,e K O,n6,b5,c7,d3,a R J,b S G,n3,a G T,c6,t5,b9,e Q J,g6,d1,g4,h K O,e6,e I O,e R L,f S G,g F O,g F S,g F T,b D K,c F G,d G F,n8,l I Q,l I M,u0,i R A,l I O,c T B,c Q M,e D A,h K R,f S D,f Q O,d I G,f L L,g Q D,c F B]), ([N J K Q,P E J Q,P B D E,N G J S],[a8,a4,a2,a3,a5,a0,a1,a7,b3,l B T,l G O,l I B,l I L,b1,b5,c7,t5,g4,f I S,i I L,h G G,l I R,c5,c6,i D O,b I T,i Q O]),
  ([P E J Q,N G J S,P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,l B T,l G O,l I B,l I L,l I S,v7,b1,b5,d3,e1,c6,d1,c5,a Q S,e K T,e L A,n6,d L D,e Q D,f E R,b L S,j9,b F L,z3,i K I,g4,b9,i S O,m7,e O R]), ([P M O R,P I M O,P J K Q,P F L O,P B D F,P D F G,N G J S,N E J Q,P E G I,P I M Q],[a8,a6,a4,a2,a3,a1,a7,b3,j I E,c T S,a E K,m2,g A M,b5,d3,l I B,e M G,e R E,i I I,g M S,g B E,x1,i B F,t5,d Q M,g4,i S I,i M J,q0]),
  ([P K Q R,N M O R,P B D F,N J K M,P J K Q,N G J S],[a2,a3,a0,a1,b3,f J G,z8,a9,d3,c6,e R E,i I I,c5,g E T,g B E,c S K,i B G]), ([P G K Q,P D E J,P B D E,P K Q S,N G J S,P K Q T],[b7,b K J,l B T,l I B,i I R,b I R,e K D,i D K,h R J,v1]),
  ([P J K Q,N G J S,P B D E],[a8,a6,b7,a4,a2,a3,a0,a1,a7,b3,f7,l B Q,l G O,l I B,l I T,b1,a9,b5,q7,o2,e1,c2,n9,d6,g3,c6,a R I,x6,c M S,d1,c5,m7,h J R,e L A,b9,d E T,d L D,q4,l J A,e D S,h J T,t6,l1,l J B,h O R,x4,b M G,i L M,i O B,j9,l J D,d F M,g B E,e B I,z9,a B J,i O S,c E A,e O L]), ([N M O R,P A F G,P B D E,P I L R,P E J K,P D F G,P B D F,N G M O],[a8,a4,a2,a3,a5,a0,f3,i F Q,d L J,e K R,e L B,g A M,n6,g F O,g6,e7,d K O,l B T,l J E,e B T,e6,e M O,e Q B,j2,g L I,j A I,f M O,i M M,m6,f Q R,d F T,e K K,h O G])
]
private def rsF23 : List (List Lit × List Cid) := [
  ([P D E J,P E G I,P O R S,P M O R,P B D E,P E J K,P A D E],[a8,a5,a0,e J M,e I O,i K T,i Q O,f S E,x4,h I B]), ([P E J M,N D E J,P O R S,N E J O,P B E J,P E J K,N F I L,P Q R T,P D F G,N B E G,N A K M,N E J Q],[a8,a2,a3,a5,f S D,b A M,e O M,g O M,f L L,x5,d L O,g O G,c F B,d M K,g O K,i T R,d I G,e Q A,l D A]),
  ([P D F G,P B D F,N J K Q,N E J Q,P B D E,N D E G,N J K M],[a8,a2,a3,a5,a0,a1,a7,b3,a F I,d L O,e K O,e K S,n6,a9,b5,c7,d K T,y8,n3,c6,t5,d Q M,b A Q,b9,g6,f6,d1,e9,g4,e6,m7,l J F,e I O,e R L,f S G,g F S,g F T,c F G,n8,l J G,l J I,c Q M,i Q O,e A G,e Q A,f L L,i T R,c F B,j J Q]), ([N G J S,P B D E],[a8,a4,a2,a3,a5,a0,a1,a7,b3,l B T,l G O,l I B,l I T,l J E,b1,a9,b5,d3,h5,c7,l J J,w7,i I I,t5,c5,h G G,c O O,g4,c6,i D O,a R F,b I T,l I I,i Q O]),
  ([P O R S,P G I L,P M O R],[a4,a3,a5,a0,a1,a7,f I S,l3,b1,b5,h G G,c6,i D O,f D O,i Q O]), ([P G I L,P M O R],[a4,a2,a3,a0,a7,b3,l J L,b1,d3,g4,t5,i G F,t2,f E M,b B S]),
  ([N E J K,N J K M,P B D E,N B D F],[a4,a3,a0,f7,c Q K,l J K,b1,g3,h R A,a J Q,d R J,v9,f1]), ([P A B D,P I K Q,P M O R,P B D E,N K Q R,P E J K,P E K Q],[a8,a6,a4,a3,a5,a0,l J M,l J K,a T K,h5,b1,f G Q,e1,h S E,d E J,o3,d S D,d S Q,x8,d4]),
  ([N J K M,P L O R,P M O R,P B D E],[a8,a4,a2,a3,a5,a0,a7,b3,f7,l J M,l J K,d G I,t5,i S K,b1,d3,g6,f6,c5,c7,l2,e F I,e6,e L B,h1,e4,c F M,l J O,e J D,f E O,o2,e J K,f I E,d1,b L R,b A D,q1,l J Q,f1,z5,g L E,e M M,l G J,a L I,v9]), ([P L O R,P M O R,P B D E],[a8,a6,a4,a2,a3,a5,a0,a7,b3,f7,l J M,l J K,l J R,t5,m0,b1,d3,c5,f B Q,f I A,f J F,i3,l A J,c7,d0,f E I,h R A,e L B,c F K,d6,d B M,f L A,e E S,d R J,e J D,i K M,f1,d1,g T D,j I E,d Q I,i S I]),
  ([N A B D,N J K M,P B D E,P D F G,P E G I],[l5,a4,a3,f7,l J K,e I S,e L B,f1,g L E,l G J,v9,a J Q]), ([P M O R,P B D E],[a4,a2,a3,a5,a0,b3,f7,l J M,l J K,l J S,b1,g6,c5,c A A,g4,l2,e F I,h R O,e6,n0,e E K,e L B,f I S,l3,i S R,e4,c F M,h9,c F B,l J O,e J D,d1,l J T,d R R,d S Q,g L R,d4,c F E,g L S,j T E,b9,l E B]),
  ([P K Q R,P E G I,P A B D,P D G J,P I L Q,P B D E,P D F I,P J K S,P E J K,N E S T],[a8,a2,a1,b3,l K A,a9,d3,f I E,n3,l D D,q5]), ([P A B D,N B D F,P B D E,N J K M],[a8,b7,a4,a2,a3,a0,a1,a7,a A Q,l F F,l K A,l J O,d L O,q7,z4,b1,a9,b5,j8,d L F,l1,c2,n0,e E K,g K L,h E A,h R O,h S D,h S E,j5,h9,e4,a S A,d S I,d R R,d R T,d S D,d S Q,e A B,g K M,g O A,g R T,b J A,c6,b J M,e6,d4,y9,v0,b D Q,c F B,x8,l K B,c Q R,d K J,a S F,g S E,i A I,i A G,i O B,x4,g O O,g S J,i A J,d O M,d I L,f I D]),
  ([N B D F,N J K M,P B D E],[a8,a4,a2,a3,a0,a1,a7,f7,l G O,l K A,l K D,x5,z4,a9,b5,c A I,a A T,c D A,f1,g K L,l J T,d M K,c E D,e4,i9,a I J,e J D,e Q R,a I I,a K B,d1,c O I,g L E,a K A,c6,c D G,b I J,g A S,a F Q,l F M]), ([N J K M,P B D E],[a4,a3,a0,a1,a7,l J K,l K A,l K E,b1,b5,e L B,c5,l I I,c6,h E S])
]
private def rsF24 : List (List Lit × List Cid) := [
  ([N D F G,N B E F,P J K M,P G O Q,N E J M,N J S T,N K O R,P G K S,N E J R],[a8,a6,a4,a2,a3,a5,a0,a1,a T S,d L T,f J F,c F A,c K F,a9,d6,b I E,a B O,d0,o9,j5,c R E,f E J,h O J,b K G,b K F,i S G,c R M,i2,h J F,l9,e D Q]), ([P B D E],[a8,a6,a4,a2,a3,a5,a0,a1,b3,f7,l J K,l K A,l K F,c3,b1,a9,o1,d O R,l1,b Q B,f J F,c4,e O F,f E I,h R A,d0,o6,t7,e7,u2,i Q G,i Q I,m5,f D R,d8,b I S,d B M,c2,i S F,j5,g B O,a O R,l7,n9,d6,f E A,f E D,o9,e J D,a O Q,e F T,d R J,b J F,b J J,v1,c D M,b R Q,b L A,a S I,f G J,e K A,g B D,l K G,e E K,e L B,a A R,c D A,f1,j D Q,c E D,v9,g L E,g M I,l G M,a K A,d1,c O I,c D G,l F M,e L S]),
  ([P G J S,P G I L,P J K M],[a6,a4,a2,a3,a5,a0,a1,a7,f7,i0,l J M,j8,b Q B,f J F,b1,a9,b5,a E K,c8,q8,f0,l1,l0,b I E,b I S,o3,f E I,d0,o6,t7,e7,u2,b G M,o9,d S Q,i S E,i S F,j5,i6,l7,h F B,v4,c J K,a F L,o4,c I F,f B K,h F L,e S E,b K G,i F K,i F L,i S G,c J M,c J Q,i2,a M Q,l9,b E S,d T F,g T E,g T L,i D I,d Q O]), ([P J Q S,P D G M,P G I R,P G I L,P J K M],[a6,a4,a2,a5,a0,a1,i0,l J M,l K J,a9,a E K,c8,q8,b J O,t7,e7,z4,l7,h F B,d T F,o4,g T K,g T Q,d B S,l F K]),
  ([N K O R,N B D G,P G I L,P J K M],[a8,a6,a4,a2,a3,a5,a1,a7,b3,f7,i0,d L T,f J F,a9,b G Q,d O T,q8,f0,b I E,d0,l4,t7,e7,o9,j5,f Q G,g L A,h F B,v4,c J K,c J J,c I F,f B K,h F L,e S E,b G D,i F K,l F I,d G K,b E G,c G E,c L I,b E F,d I K,a D Q,f O L,c E G,g D D,l K K,i G I,l9,e G O,i2,w8]), ([N B D G,P G I L,P J K M],[a6,a4,a2,a5,a1,a7,b3,f7,i0,l J M,l K J,l K L,b Q B,a9,b5,c8,q8,f0,c I D,o1,t6,l1,b S F,l4,t7,e7,b G M,m5,i Q T,i S F,f Q E,l7,g L A,m3,h F B,v4,i I G,b J O,d T F,d T K,c J J,c I F,h F L,y3,h E D,l K K,f O O,q5,h J Q,a G B,g D B,c L O,a G A,q2,a B G,f Q Q,f O J,g T A,a G S,x9]),
  ([P B D G,P D E K,N A J K],[a4,a2,a3,a5,a1,f7,i0,a9,a E K,c8,c I A,f0,a F F,f O G,e4,m9,a K I,a K F,h F L,d S M,i4]), ([N M O R,P G I R,P B F G,P D G I,P D F I,N D J Q,P B D J,P J K O,P K O R,N F M O],[a4,a2,a0,b3,i0,b F G,d J Q,d J O,c8,q8,d J S,i S F,d T K,h E F,b O L,d I K,d F B,h O E,a O F,g T A,g T K,g B T,f3]),
  ([P G I R,P K O R,P J K M,N D J Q],[a8,a6,a4,a2,a5,a0,a1,a7,b3,f7,i0,c3,b S T,b Q B,a9,d3,a E K,c8,q8,f0,c I D,c4,b S B,b Q M,g T O,l4,e7,c2,f L A,l7,j6,n9,h F B,a T O,o4,c I O,l K O,l K M,d4,f4,g T F,h B G,e G A,h J M,h J Q,b T Q,d Q I,l K Q,m5,l3,g4,q1,i K M,i S I,g T G,d T K,d F B,h E F,b O L]), ([P M O R,N G I R,N D J Q,P J K M],[a8,a6,l5,a4,a2,a5,a0,a7,b3,f7,i0,l A J,c3,b F Q,m0,e I G,f B Q,l3,c L F,d3,c8,f0,j0,c4,i K O,d0,w7,d K B,g4,c2,h F O,f L A,c I Q,h L D,t5,i B R,i K M,a L A,g K O,h K F,h J S,f O I,c I J,b9,f O Q,g T M,f L M,w4,c E F]),
  ([N G I M,N E J Q,N D J K,N M O R],[a8,a6,a4,a2,a0,a1,f7,i0,c3,b B K,a9,c8,c4,f3,j B E,c2,h K E,g K O,c I I]), ([P K O R,P J Q S,P J K M],[a6,a4,a2,a5,a0,a1,b3,i0,b Q B,a9,c8,f0,l4,t7,e7,u2,l7,j6,m3,d T F,a T O,l K R,c I O,c L F,l K S,l K O,l1,c J J,l K M,i S F,e9,d T K,h E D,l K T,a O F,b G T,g T K,b O A,f3,x4,g B T,g T I,g T A,i M D,h O F,d J M]),
  ([P J Q S,P J K M],[a8,a6,a4,a2,a3,a5,a0,a1,b3,i0,l L A,c3,b1,a9,c8,f0,c4,f E F,d0,l4,t7,e7,u2,c2,j5,l7,j6,i E F,d T F,a T O,b M F,c I O,b M E,g S T,l K O,x4,h M M,l K L,d J M,d4,e9,g T I,i M D]), ([P J K M],[a8,a6,a4,a2,a5,a0,a1,b3,i0,l L B,c3,b Q B,a9,d3,f0,l9,c4,l4,e7,b R S,c2,j6,i3,f J R,a T O,o1,t6,c I O,m5,i Q T,e T F,l K O,i Q S,l K L,b M D,h M K,d4,e9,b M B,d J M,h2,i L R,f B F]),
  ([P J K O],[a8,a4,a2,a3,a0,a1,a7,f7,i0,l L D,b1,a9,b5,f0,d L O,f D K,g3,j5,c6,e S L,f4,m9]), ([N B F G,P D G I,N M O R],[a8,a6,a4,a2,a3,a0,a1,a7,b3,i0,l L D,l L E,c T S,o0,c E D,f4,a9,t6,d3,c I D,x5,d L T,a M B,a M L,g Q L,i D L,x0,e F B,b B O,e T Q,g K M,f A Q,b B M,h5,f M S,e T I,a I O,h K O,c L O])
]
private def rsF25 : List (List Lit × List Cid) := [
  ([P G I L,P B F G,P D G I],[a8,a4,a3,a7,i0,l L E,g Q L,c8,d L S,i D L,d T L,g A S]), ([P G J K,P I L R,N M O R,P B F G],[a8,a4,a2,a3,a5,a1,b3,i0,e B B,e Q L,e Q M,g A S,g B A,z8,a9,c8,q8,f0,h5,i K R,e Q G,n3,d T M,d J M,h G J,q5,h O F,q2,h A A,g D A]),
  ([P K Q R,P A D K,N M O R,P E M O,N G J K,P B F G],[a4,a2,a3,a1,b3,f7,i0,l L D,a9,d3,f0,m9,e F D,g3,h A A,e S M,g B T,y8,f3]), ([P B D K,P B F I,N M O R,P D G I,P J M R,P E M O],[a8,a4,a2,a3,a0,a1,b3,f7,i0,l L D,l L E,l L F,o1,a9,l1,a F D,c8,f0,d L T,m9,l L G,m5,a B F,g3,e9,a B E,a L E,l L I,l L J,d K J,d S S,e S O,g T R,i T E,a G K,d T T,h E I,h E M,i K S,u3,h2,q5,f B F]),
  ([P I M R,P Q S T,P B F I,P D E J,N J Q S,P M R S],[a8,a6,a4,f7,i0,l L D,i L B,i K S,v7,c8,f0,g G O,g3,d T T,h E I]), ([P J K Q,P B F I,N B D K,N M O R,P D G I],[a8,a4,a2,a3,a0,a1,b3,f7,i0,l L D,l L E,l L F,o1,a9,l1,c8,f0,x5,d L Q,d L T,m9,m5,g3,x0,o2,e S O,e S T,i T E,e T E,l L L,h2,f B F,q5,g D O,g E F,h E O,g G K,d T T]),
  ([P B F I,P E M O,N M O R,P D G I,P J M R],[a8,a4,a2,a3,a0,a1,b3,f7,i0,l L D,l L F,b R M,l L K,a9,d3,c8,f0,d L Q,m9,l L G,g A S,l L M,g3,e S T,f6,d K J,y8,l L J,f3,f Q T,g E E,a Q M,f M R,a Q Q,f Q K,d T R,g G L]), ([P F L R,P D G I,N M O R],[a8,a4,a2,a3,a0,a1,b3,f7,i0,l L D,l L E,l L F,o1,a9,l1,a E K,c8,f0,x5,d L T,a I J,m9,l L G,m5,a E J,g3,h O F,x0,a I I,g6,e9,a L F,e S T,e6,l L I,a L E,h L Q,l L O,q2,a B I,e B D,f M G,a D F,e E R,l L J,d K J,a Q D,d S S,e A F,e D I,e E O,g D G,a G Q,f L M,i T E,f3,e E T,e S G,i G J,c K R]),
  ([N B F I,N G I L,N F L R,P B F G,N F I L],[a8,b7,a4,a3,b3,f7,i0,l L D,a I D,a I L,q2,c L I,w9,a I J,d J M,m9,q7,c L M,f M J,g B M,g3,a I I,i K R,c L R,a B I,e D J,e F S,e A G,f L M,i O F,a G Q,e S A,y9]), ([N B E J,P D G I,N M O R],[a8,a2,a3,a0,a1,i0,l L D,l L F,l L Q,a9,x5,m9,l L G,x0,g6,e S T,e6,a I A,c L A,l L R,x9,l L O]),
  ([P J K Q,P D Q S,P O R T,P B E J,P D E J],[a8,a4,f7,i0,l L D,l L E,c8,f0,d L T,g3,e O R,g G K,i T E,d T T]), ([P D G I,N M O R],[a8,a4,a2,a3,a0,a1,b3,f7,i0,l L D,l L F,l L Q,l L S,o1,a9,l1,a E K,c8,f0,x5,m9,l L G,d J M,b T K,a E J,c J E,g3,x0,g6,e9,u5,d F Q,i K R,l L I,d T A,e A G,e Q A,h E I,a B I,l L T,c E G,d K K,i E B,g D J,b T I,f D D,d Q O]),
  ([P O Q S,N D G I,P J M O],[a6,a4,a2,a3,a5,a0,a1,a7,f7,i0,l L D,b1,a9,b5,c8,f0,f I Q,i Q M,g3,c I Q,f D O,a L E,c L S,c6,d T A,d4,a F Q]), ([N G J K,P D G K,N M O R,N J K Q],[a8,a4,a2,a0,a1,a7,b3,i0,l L D,l L E,l M A,c L T,d K J,a9,a E K,c8,f0,i D L,y8,z4,c F G,d4,f4,c S S,f3,a D D,a F Q,g M L,l L J,d T A,h O F,i K R,d J M]),
  ([N E M O,P G J K,P K Q R,N M O R,P F I M,N E K Q,N F I L,N M Q S,N J K S],[a8,a4,a2,a3,a0,b3,i0,l M A,b2,j2,d E F,b1,d3,a E K,c8,f0,b D R,h O E,h O F,c J A,d I K,d J M,h9,i K R,d S L,c G E,c L I,c J J,a D R,g D B,i G S,f M T,h K K,e F D,f3,h A G]), ([P B F G,P E M O,P F I M,P K Q R,N F I L,P G J K],[a2,a3,a1,b3,i0,e B B,g A S,a9,d3,q2,e O A,g D A,h A A])
]
private def rsF26 : List (List Lit × List Cid) := [
  ([P B E J,N J K Q,N M O R],[a8,a4,a2,a3,a0,a1,a7,b3,f7,i0,l L D,l M A,h5,c A I,z8,a9,c7,d3,a E K,c8,q8,c I A,f0,c I D,x5,n3,z4,e4,g3,x0,d M K,q5,n0,a G T,a S S,g A R,e Q B,l M B,h9,e Q J,a K I,h G F,d Q O,h K O,l M D,c L O,d S L,e T S,e T T,a F O,d4,i R G,a F M,l M E,l M F,a I E,a I K,c L I,f A K,i F Q]), ([N J K Q,N M O R],[a8,a6,a4,a2,a3,a5,a0,a1,a7,b3,i0,l L D,l M A,l M G,h5,c A I,z8,a9,c7,d3,a E K,q8,c I A,c I D,x5,a E T,n3,z4,e4,x0,d M K,l7,q5,n0,a G R,l M B,h9,a E M,d Q O,a O G,d4,l M D,e T S,e T T,g K M,i R G,e T F,e T I,h G J,h K O,h K T,l M E,c L O,g E F,l M F,c L I,a I K,i F Q,f A K]),
  ([N M O R],[a6,a4,a3,a0,a1,f7,i0,l L D,l M A,l M I,b1,z8,c8,c I A,f0,e1,e4,g3,c L S,c6,a S S,d4,a E M,a F Q,g A Q,d S S,a L E]), ([N D G I,N G J K],[a8,a6,a4,a2,a5,a1,a7,b3,f7,i0,l L D,l L E,l M J,c L S,a9,c8,f0,i D L,i D M,g3,d4,h F L,a E M,y0,a F Q,g A Q,a L E,d S S,d S T,y8,c7,i K E,h0,g4,h G Q,e I O,a K S,f R T,a K Q]),
  ([P A D E,P F L O,P O R S],[a4,a3,a5,a0,f7,i0,l L D,l M J,f0,e I O,l J L,g3,f4,m9,e D J,f S E,i Q O,h I A]), ([P A B F,P G I M,N D K M,P E G M,N A K M,N A D E],[a4,a0,l M J,a B O,l J M,a B M,f4,a B G,f L M,f S B,g O F,y9]),
  ([N J K S,N J K Q,N G J K],[a8,a4,a2,a3,a5,a0,a1,a7,b3,i0,l L E,l M J,d K J,d K M,l M K,a9,c7,c8,f0,c I D,b I K,i D L,y8,n3,t5,h0,d K T,g6,f4,e9,b9,g4,h G Q,e6,m9,i K R,e I O,f D I,f F I,i K T,i Q O,l M L,d J M,x4,l M M,g Q G,i D T,q2,f S A,d I G,b E I,g G A,g D O,d T M,d T Q,g T T,h E G,h L T]), ([N J K Q,N G J K],[a8,a4,a2,a3,a5,a0,a1,a7,b3,f7,i0,l L D,l L E,l M J,d K K,l M K,l M O,a9,c7,c8,f0,b I I,d K D,i D L,y8,n3,t5,h0,d Q M,g3,g6,f4,b9,g4,h G Q,e6,m9,g M Q,i D S,e I O,f D I,l M L,e S S,d T A,l M M,b T I,i T R,q2,d O K,d Q O,n7,d K R,u3,e T A,f D D,h I A]),
  ([P J K Q],[a8,l5,a4,a2,a3,a5,a0,a7,b3,f7,i0,l L D,l M J,d3,c8,f0,l J M,g3,f4,o2,m9,e S O,e T B,i S O,g4,i K E,z3,h D J,b F M,d T R,b F L,g G M]), ([],[a8,a4,a2,a3,a5,a0,a7,b3,i0,l L E,l M J,l M R,b1,d3,a E K,c8,f0,b L I,l J M,h5,c7,l M Q,z4,d M M,g6,f6,f4,e9,t5,f D O,n0,e6,f M T,e B B,m9,g A S,g4,d M F,i K R,h9,e F D,q2,e I O,i K T,i Q O,d T Q,d J M,d S L,g T T,x4,d4,h L T,g Q G,h A F,h E G,f S A,d I G,g G A])
]

private def rupStepsF : StepTree := .node (.node (.node (.node (.leaf rsF0) (.node (.leaf rsF1) (.leaf rsF2))) (.node (.leaf rsF3) (.node (.leaf rsF4) (.leaf rsF5)))) (.node (.node (.leaf rsF6) (.node (.leaf rsF7) (.leaf rsF8))) (.node (.node (.leaf rsF9) (.leaf rsF10)) (.node (.leaf rsF11) (.leaf rsF12))))) (.node (.node (.node (.leaf rsF13) (.node (.leaf rsF14) (.leaf rsF15))) (.node (.node (.leaf rsF16) (.leaf rsF17)) (.node (.leaf rsF18) (.leaf rsF19)))) (.node (.node (.leaf rsF20) (.node (.leaf rsF21) (.leaf rsF22))) (.node (.node (.leaf rsF23) (.leaf rsF24)) (.node (.leaf rsF25) (.leaf rsF26)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_F : checkProof initClausesF origSpecsF rupStepsF = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H4 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H4
  intro fn
  dsimp only
  intro hp hm5 _ hm6 p0 p1 p2
  by_contra hj
  have hnc : ¬ CupCap6 fn := not_cupCap6_of_hyps (mono_of_packet hp) hm5 hm6 hj
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0.1⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p0.2⟩
  have he2 : EvalCl fn [N G I J] := ⟨N G I J, List.Mem.head _, p1.1⟩
  have he3 : EvalCl fn [N K L M] := ⟨N K L M, List.Mem.head _, p1.2.1⟩
  have he4 : EvalCl fn [P D E F] := ⟨P D E F, List.Mem.head _, p1.2.2.1⟩
  have he5 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p1.2.2.2⟩
  have he6 : EvalCl fn [N F G J] := ⟨N F G J, List.Mem.head _, p2.1⟩
  have he7 : EvalCl fn [N K M O] := ⟨N K M O, List.Mem.head _, p2.2.1⟩
  have he8 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, p2.2.2.1⟩
  have he9 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, p2.2.2.2⟩
  cases hsp : fn 6 9 11 with
  | true =>
    have hspE : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, hsp⟩
    have hinitT : ∀ cl ∈ initClausesT, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesT, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
      · exact he3
      · exact he4
      · exact he5
      · exact he6
      · exact he7
      · exact he8
      · exact he9
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitT cert_ok_T
  | false =>
    have hspE : EvalCl fn [N I L O] := ⟨N I L O, List.Mem.head _, hsp⟩
    have hinitF : ∀ cl ∈ initClausesF, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesF, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
      · exact he3
      · exact he4
      · exact he5
      · exact he6
      · exact he7
      · exact he8
      · exact he9
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitF cert_ok_F

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H4.main
