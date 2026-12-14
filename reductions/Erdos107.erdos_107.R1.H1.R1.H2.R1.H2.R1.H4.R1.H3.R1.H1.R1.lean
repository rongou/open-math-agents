import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

/- Second-level split of the first case of the previous split (case 5 6 7 up, 9 10 11 up).
Each new case adds two more orientation facts; together the four cases cover every
possibility, so proving all four proves the case above. Built on the reduction chain of
`jojo259` and the original SAT encoding by `fastnormal1`. -/
namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 6 7 9 = false → h 7 8 9 = false →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) → ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 5 6 7 = true → h 9 10 11 = true →
  h 13 14 15 = true → h 1 2 3 = true →
  cupCap6 h

def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 6 7 9 = false → h 7 8 9 = false →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) → ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 5 6 7 = true → h 9 10 11 = true →
  h 13 14 15 = true → h 1 2 3 = false →
  cupCap6 h

def H3 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 6 7 9 = false → h 7 8 9 = false →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) → ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 5 6 7 = true → h 9 10 11 = true →
  h 13 14 15 = false → h 10 13 14 = true →
  cupCap6 h

def H4 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 6 7 9 = false → h 7 8 9 = false →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) → ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  h 5 6 7 = true → h 9 10 11 = true →
  h 13 14 15 = false → h 10 13 14 = false →
  cupCap6 h

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro s1 s2 s3 s4 h
  dsimp only
  intro hp a1 a2 a3 a4 a5 a6 a7
  cases hx : h 13 14 15
  · cases hy : h 10 13 14
    · exact s4 h hp a1 a2 a3 a4 a5 a6 a7 hx hy
    · exact s3 h hp a1 a2 a3 a4 a5 a6 a7 hx hy
  · cases hy : h 1 2 3
    · exact s2 h hp a1 a2 a3 a4 a5 a6 a7 hx hy
    · exact s1 h hp a1 a2 a3 a4 a5 a6 a7 hx hy

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
