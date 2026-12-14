import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2
import Mathlib

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1

open scoped Classical


private def qf (H : Finset (Finset (Fin 13))) (z : Finset (Fin 13)) : Nat :=
  (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
private def Mmax (H : Finset (Finset (Fin 13))) (x : Finset (Fin 13)) : Prop :=
  x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧ ∀ m ∈ H, m.card = x.card → qf H m ≤ qf H x

private theorem exists_maxcard (G : Finset (Finset (Fin 13))) (hne : G.Nonempty) :
    ∃ x ∈ G, ∀ m ∈ G, m.card ≤ x.card := by
  rcases Finset.exists_max_image G (fun x => x.card) hne with ⟨x, hx, hmax⟩
  exact ⟨x, hx, fun m hm => hmax m hm⟩

private theorem exists_Mmax (G : Finset (Finset (Fin 13))) (hne : G.Nonempty) :
    ∃ x, Mmax G x := by
  rcases exists_maxcard G hne with ⟨x0, hx0, hcard0⟩
  let S := G.filter fun x => x.card = x0.card
  have hS : S.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, rfl⟩⟩
  rcases Finset.exists_max_image S (fun x => qf G x) hS with ⟨x, hxS, hqmax⟩
  have hxS' := Finset.mem_filter.mp hxS
  refine ⟨x, hxS'.1, ?_, ?_⟩
  · intro m hm
    rw [hxS'.2]
    exact hcard0 m hm
  · intro m hm hcm
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨hm, by rw [hcm, hxS'.2]⟩
    exact hqmax m hmS

private theorem exists_minWitness (key : Finset (Finset (Fin 13)) → Nat) (G : Finset (Finset (Fin 13))) (hne : G.Nonempty) :
    ∃ x, Mmax G x ∧ (∀ y, Mmax G y → key (G.erase x) ≤ key (G.erase y)) := by
  rcases exists_Mmax G hne with ⟨x0, hx0⟩
  let S := G.filter fun x => Mmax G x
  have hS : S.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0.1, hx0⟩⟩
  rcases Finset.exists_min_image S (fun x => key (G.erase x)) hS with ⟨x, hxS, hmin⟩
  have hx := (Finset.mem_filter.mp hxS).2
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact hmin y (Finset.mem_filter.mpr ⟨hy.1, hy⟩)

private theorem keybound_generic (key : Finset (Finset (Fin 13)) → Nat) (low : Finset (Finset (Fin 13)) → Nat)
    (heq : ∀ F, key F = ((F.biUnion id).card * 16 + F.card) * (2 ^ 64) + low F % (2 ^ 64))
    (F : Finset (Finset (Fin 13))) (hc : F.card ≤ 11) :
    key F < 220 * (2 ^ 64) := by
  have hs : (F.biUnion id).card ≤ 13 := by
    have hsub : F.biUnion id ⊆ Finset.univ := fun y _ => Finset.mem_univ y
    have h := Finset.card_le_card hsub
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have h1 : (F.biUnion id).card * 16 + F.card ≤ 13 * 16 + 11 := by
    have hmul := Nat.mul_le_mul_right 16 hs
    omega
  have h2 : low F % (2 ^ 64) < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have h3 : ((F.biUnion id).card * 16 + F.card) * (2 ^ 64) ≤ 219 * (2 ^ 64) := by
    have e1 : (13 : Nat) * 16 + 11 = 219 := rfl
    calc ((F.biUnion id).card * 16 + F.card) * (2 ^ 64)
        ≤ (13 * 16 + 11) * (2 ^ 64) := Nat.mul_le_mul_right _ h1
      _ = 219 * (2 ^ 64) := by rw [e1]
  rw [heq F]
  omega

def H1 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let vp := fun x => x * x + 1234577 * x + 891011
let ep := fun x => x * x + 314159 * x + 271828
let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let fv := fun x => x * x + 161803 * x
let fe := fun x => 3 * (x * x) + 891011 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 64) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
F.sum fun a => fe (e3 a)) % (2 ^ 64))
let q := fun H z => (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
let M := fun H x => x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
∀ m ∈ H, m.card = x.card → q H m ≤ q H x
let V : Finset (Finset (Fin 13)) → Prop := fun F =>
(∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
(∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
(∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
let D : Finset (Finset (Fin 13)) → Prop := fun F =>
6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = 12
∃ T : Finset (Finset (Finset (Fin 13))),
(∀ F ∈ T, V F ∧ D F) ∧
(∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
(∀ G : Finset (Finset (Fin 13)), V G → D G →
(∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
0 ≤ key (G.erase x) ∧ key (G.erase x) < 3726245640830872555376) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

def H2 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let vp := fun x => x * x + 1234577 * x + 891011
let ep := fun x => x * x + 314159 * x + 271828
let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let fv := fun x => x * x + 161803 * x
let fe := fun x => 3 * (x * x) + 891011 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 64) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
F.sum fun a => fe (e3 a)) % (2 ^ 64))
let q := fun H z => (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
let M := fun H x => x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
∀ m ∈ H, m.card = x.card → q H m ≤ q H x
let V : Finset (Finset (Fin 13)) → Prop := fun F =>
(∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
(∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
(∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
let D : Finset (Finset (Fin 13)) → Prop := fun F =>
6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = 12
∃ T : Finset (Finset (Finset (Fin 13))),
(∀ F ∈ T, V F ∧ D F) ∧
(∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
(∀ G : Finset (Finset (Fin 13)), V G → D G →
(∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
3726245640830872555376 ≤ key (G.erase x) ∧ key (G.erase x) < 4058283696216101355520) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2.H1 := by
  intro h1 h2
  let key : Finset (Finset (Fin 13)) → Nat := fun F =>
    let I := fun v => F.filter fun a => v ∈ a
    let cI := fun v n => ((I v).filter fun a => a.card = n).card
    let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
    let e0 := fun a => a.card
    let vp := fun x => x * x + 1234577 * x + 891011
    let ep := fun x => x * x + 314159 * x + 271828
    let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
    let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
    let v1 := fun v => vs v0 e0 v
    let e1 := fun a => es v0 e0 a
    let v2 := fun v => vs v1 e1 v
    let e2 := fun a => es v1 e1 a
    let v3 := fun v => vs v2 e2 v
    let e3 := fun a => es v2 e2 a
    let fv := fun x => x * x + 161803 * x
    let fe := fun x => 3 * (x * x) + 891011 * x
    let s := (F.biUnion id).card
    (s * 16 + F.card) * (2 ^ 64) +
      (F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
        F.sum fun a => fe (e3 a)) % (2 ^ 64)
  obtain ⟨T1, hm1, hc1, hcov1⟩ := h1
  obtain ⟨T2, hm2, hc2, hcov2⟩ := h2
  refine ⟨T1 ∪ T2, ?_, ?_, ?_⟩
  · intro F hF
    have conv : ∀ (x : Finset (Finset (Fin 13))), x ∈ T1 ∪ T2 → (∀ a ∈ x, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ x, ∀ b ∈ x, a ≠ b → (a ∩ b).card ≤ 1) ∧
      6 ≤ x.card ∧ x.card ≤ 11 ∧ (∑ a ∈ x, (a.card.choose 2 - 1)) ≤ 23 ∧
      (x.biUnion id).card = 12 := by
      intro x hx
      have hxv : (∀ a ∈ x, 3 ≤ a.card ∧ a.card ≤ 5) ∧
        (∀ a ∈ x, ∀ b ∈ x, a ≠ b → (a ∩ b).card ≤ 1) ∧
        (∑ a ∈ x, (a.card.choose 2 - 1)) ≤ 23 := by
        rcases Finset.mem_union.mp hx with hh | hh
        · exact (hm1 x hh).1
        · exact (hm2 x hh).1
      have hxd : 6 ≤ x.card ∧ x.card ≤ 11 ∧ (x.biUnion id).card = 12 := by
        rcases Finset.mem_union.mp hx with hh | hh
        · exact (hm1 x hh).2
        · exact (hm2 x hh).2
      exact ⟨hxv.1, hxv.2.1, hxd.1, hxd.2.1, hxv.2.2, hxd.2.2⟩
    exact conv F hF
  · intro F hF
    rcases Finset.mem_union.mp hF with h | h
    · exact hc1 F h
    · exact hc2 F h
  · intro G hsize hlin h6 h11 hcost hsupp
    have hV : (∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ G, (a.card.choose 2 - 1)) ≤ 23 := ⟨hsize, hlin, hcost⟩
    have hD : 6 ≤ G.card ∧ G.card ≤ 11 ∧ (G.biUnion id).card = 12 := ⟨h6, h11, hsupp⟩
    have hne : G.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he] at h6
      simp at h6
    obtain ⟨x, hxM, hxmin⟩ := exists_minWitness key G hne
    have hkeylt : key (G.erase x) < 220 * (2 ^ 64) := by
      have hc : (G.erase x).card ≤ 11 := by
        have hcer : (G.erase x).card ≤ G.card := Finset.card_erase_le
        omega
      exact keybound_generic key _ (fun F => rfl) (G.erase x) hc
    by_cases hb : key (G.erase x) < 3726245640830872555376
    · obtain ⟨F, hF, e, he⟩ := hcov1 G hV hD ⟨x, hxM, hxmin, Nat.zero_le _, hb⟩
      exact ⟨F, Finset.mem_union_left _ hF, e, he⟩
    · obtain ⟨F, hF, e, he⟩ := hcov2 G hV hD ⟨x, hxM, hxmin, Nat.le_of_not_lt hb, hkeylt⟩
      exact ⟨F, Finset.mem_union_right _ hF, e, he⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R2_H1_R1