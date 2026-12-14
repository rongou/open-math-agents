import OMAReductions.R_oeis_a197988_R1
import Mathlib
-- Problem: oeis-a197988.R1.H3
-- Credit: @GusEllerm
namespace NanoPatch
open Equiv
structure MapData where
  size : ℕ
  flip : Equiv.Perm (Fin size)
  turn : Equiv.Perm (Fin size)
  root : Fin size
def orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (r.SameCycle d)
def orbits {k : ℕ} (r : Equiv.Perm (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image (orbit r)
def face (M : MapData) := M.turn * M.flip
def outside (M : MapData) := orbit (face M) M.root
def inside (M : MapData) := (orbits (face M)).erase (outside M)
def degree (M : MapData) (d : Fin M.size) := (orbit M.turn d).card
def adjacent (M : MapData) (d e : Fin M.size) : Prop :=
  M.turn.SameCycle d e ∨ M.flip d = e
def avoiding (M : MapData) (v d e : Fin M.size) : Prop :=
  ¬ M.turn.SameCycle v d ∧ ¬ M.turn.SameCycle v e ∧ adjacent M d e
def side (s : ℕ) : List ℕ := 2 :: (List.replicate s [2, 3]).flatten
def boundaryWord (M : MapData) (d : Fin M.size) : List ℕ :=
  (List.range (outside M).card).map fun j => degree M (((face M) ^ j) d)
def IsPatch (word : List ℕ) (M : MapData) : Prop :=
  (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
  (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
  (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
  3 ≤ (orbits M.turn).card ∧
  (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
    Relation.ReflTransGen (avoiding M v) d e) ∧
  (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
  (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
  (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
  (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
  ((inside M).filter (fun F => F.card = 5)).card = 3 ∧
  (∃ d ∈ outside M, ∃ F ∈ inside M, F.card = 5 ∧ M.flip d ∈ F) ∧
  (∃ d ∈ outside M, boundaryWord M d = word ∨ boundaryWord M d = word.reverse)
def _z54 (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
    (((∀ d, h (M.turn d) = N.turn (h d)) ∧ (face N).SameCycle (h M.root) N.root) ∨
     ((∀ d, h (M.turn d) = N.turn.symm (h d)) ∧
       (face N).SameCycle (N.flip (h M.root)) N.root))
def Classes (word : List ℕ) := Quot (fun P Q : {M : MapData // IsPatch word M} =>
  _z54 P.val Q.val)
def _z0 (sides : List ℕ) : List ℕ :=
  (sides.map side).flatten
def HasRimPent (M : MapData) : Prop :=
  ∃ d ∈ outside M, ∃ F ∈ inside M, F.card = 5 ∧ M.flip d ∈ F
def MarkedIso (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size,
    (∀ d, h (M.flip d) = N.flip (h d)) ∧
    (∀ d, h (M.turn d) = N.turn (h d)) ∧
    h M.root = N.root
section Orbits
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
noncomputable def porbit (r : Equiv.Perm α) (d : α) : Finset α := by
  classical exact Finset.univ.filter (r.SameCycle d)
noncomputable def porbits (r : Equiv.Perm α) : Finset (Finset α) := by
  classical exact Finset.univ.image (porbit r)
@[simp] lemma mem_porbit {r : Equiv.Perm α} {d x : α} :
    x ∈ porbit r d ↔ r.SameCycle d x := by
  classical simp [porbit]
lemma _z11 (r : Equiv.Perm α) (d : α) : d ∈ porbit r d := by
  simp [Equiv.Perm.SameCycle.rfl]
lemma _z242 (r : Equiv.Perm α) (d : α) : (porbit r d).Nonempty :=
  ⟨d, _z11 r d⟩
lemma _z89 (r : Equiv.Perm α) (d : α) : 0 < (porbit r d).card :=
  Finset.card_pos.mpr (_z242 r d)
lemma _z21 (r : Equiv.Perm α) (d : α) : porbit r d ∈ porbits r := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
lemma _z6 {r : Equiv.Perm α} {d e : α} (h : r.SameCycle d e) :
    porbit r d = porbit r e := by
  ext x
  simp only [mem_porbit]
  exact ⟨h.symm.trans, h.trans⟩
lemma porbit_eq_iff {r : Equiv.Perm α} {d e : α} :
    porbit r d = porbit r e ↔ r.SameCycle d e := by
  constructor
  · intro h
    have he : e ∈ porbit r d := h ▸ _z11 r e
    exact mem_porbit.mp he
  · exact _z6
lemma _z174 (r : Equiv.Perm α) (d e : α) :
    porbit r d = porbit r e ∨ Disjoint (porbit r d) (porbit r e) := by
  by_cases h : r.SameCycle d e
  · exact Or.inl (_z6 h)
  · right
    rw [Finset.disjoint_left]
    intro x hxd hxe
    exact h ((mem_porbit.mp hxd).trans (mem_porbit.mp hxe).symm)
lemma _z98 (r : Equiv.Perm α) :
    (porbits r : Set (Finset α)).PairwiseDisjoint id := by
  classical
  intro s hs t ht hne
  rcases Finset.mem_image.mp hs with ⟨d, _, rfl⟩
  rcases Finset.mem_image.mp ht with ⟨e, _, rfl⟩
  exact (_z174 r d e).resolve_left hne
lemma _z110 (r : Equiv.Perm α) :
    ∑ O ∈ porbits r, O.card = Fintype.card α := by
  classical
  have hbi : (porbits r).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨porbit r x, _z21 r x, _z11 r x⟩
  have h := Finset.card_biUnion (_z98 r)
  rw [hbi, Finset.card_univ] at h
  exact h.symm
lemma _z46 (r : Equiv.Perm α) (d : α) : porbit r (r d) = porbit r d := by
  ext x
  simp
lemma _z319 (r : Equiv.Perm α) (n : ℕ) (d : α) : porbit r ((r ^ n) d) = porbit r d := by
  ext x
  simp
lemma _z317 (r : Equiv.Perm α) (n : ℤ) (d : α) : porbit r ((r ^ n) d) = porbit r d := by
  ext x
  simp
lemma _z142 (r : Equiv.Perm α) (d : α) : porbit r⁻¹ d = porbit r d := by
  ext x
  simp
lemma _z259 (r : Equiv.Perm α) : porbits r⁻¹ = porbits r := by
  classical
  ext s
  simp [porbits, _z142]
lemma _z42 (r : Equiv.Perm α) (d : α) :
    r.IsCycleOn (porbit r d : Set α) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, mem_porbit] at hx ⊢
    simpa using hx
  · intro x _ y _ hxy
    exact r.injective hxy
  · intro y hy
    simp only [Finset.mem_coe, mem_porbit] at hy
    refine ⟨r⁻¹ y, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_porbit]
    simpa [Equiv.Perm.coe_inv] using hy
  · intro x hx y hy
    simp only [Finset.mem_coe, mem_porbit] at hx hy
    exact hx.symm.trans hy
lemma _z13 (r : Equiv.Perm α) (d : α) :
    (r ^ (porbit r d).card) d = d :=
  (_z42 r d).pow_card_apply (_z11 r d)
lemma _z8 (r : Equiv.Perm α) (d : α) {m n : ℕ} :
    (r ^ m) d = (r ^ n) d ↔ m ≡ n [MOD (porbit r d).card] :=
  (_z42 r d).pow_apply_eq_pow_apply (_z11 r d)
lemma _z40 (r : Equiv.Perm α) (d : α) {n : ℕ} :
    (r ^ n) d = d ↔ (porbit r d).card ∣ n :=
  (_z42 r d).pow_apply_eq (_z11 r d)
lemma _z22 (r : Equiv.Perm α) {d e : α} (h : r.SameCycle d e) :
    ∃ n < (porbit r d).card, (r ^ n) d = e :=
  (_z42 r d).exists_pow_eq (_z11 r d) (mem_porbit.mpr h)
lemma _z200 {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    porbit r d = orbit r d := by
  ext x
  simp [orbit]
lemma _z220 {k : ℕ} (r : Equiv.Perm (Fin k)) :
    porbits r = orbits r := by
  classical
  ext s
  simp [porbits, orbits, _z200]
end Orbits
section MapComm
variable {α β : Type*}
lemma _z30 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) : ∀ n : ℕ, ∀ d, e ((r ^ n) d) = (s ^ n) (e d) := by
  intro n
  induction n with
  | zero => intro d; simp
  | succ n ih =>
    intro d
    rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ', Equiv.Perm.mul_apply]
lemma _z201 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (d : α) : e (r⁻¹ d) = s⁻¹ (e d) := by
  apply s.injective
  rw [← h, Equiv.Perm.coe_inv, Equiv.Perm.coe_inv, r.apply_symm_apply, s.apply_symm_apply]
lemma _z144 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (n : ℤ) (d : α) : e ((r ^ n) d) = (s ^ n) (e d) := by
  cases n with
  | ofNat m =>
    simpa using _z30 e r s h m d
  | negSucc m =>
    simp only [zpow_negSucc]
    have hinv : ∀ x, e (r⁻¹ x) = s⁻¹ (e x) := _z201 e r s h
    simpa [inv_pow] using _z30 e r⁻¹ s⁻¹ hinv (m + 1) d
lemma _z23 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (x y : α) :
    r.SameCycle x y ↔ s.SameCycle (e x) (e y) := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, (_z144 e r s h n x).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, e.injective ?_⟩
    rw [_z144 e r s h n x, hn]
end MapComm
section OrbitsMap
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
lemma _z124 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (d : α) :
    (porbit r d).map e.toEmbedding = porbit s (e d) := by
  ext y
  simp only [Finset.mem_map, mem_porbit, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (_z23 e r s h d x).mp hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact (_z23 e r s h d (e.symm y)).mpr (by simpa using hy)
lemma _z64 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (d : α) :
    (porbit r d).card = (porbit s (e d)).card := by
  rw [← _z124 e r s h d, Finset.card_map]
lemma _z94 (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) :
    (porbits r).card = (porbits s).card := by
  classical
  have himg : (porbits r).image (fun O => O.map e.toEmbedding) = porbits s := by
    ext T
    simp only [Finset.mem_image, porbits, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨e d, (_z124 e r s h d).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨porbit r (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      rw [_z124 e r s h (e.symm y), e.apply_symm_apply]
  rw [← himg]
  symm
  apply Finset.card_image_of_injective
  intro A B hAB
  ext x
  have hx := Finset.ext_iff.mp hAB (e x)
  simpa using hx
lemma _z273 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) (d : α) :
    porbit f d = {d, f d} := by
  have hsq : f * f = 1 := by
    ext x
    exact (hf x).1
  have hinv : f⁻¹ = f := inv_eq_of_mul_eq_one_right hsq
  ext x
  simp only [mem_porbit, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
    have hpow : ∀ k : ℕ, (f ^ k) d = d ∨ (f ^ k) d = f d := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with hk | hk
        · right; rw [hk]
        · left; rw [hk, (hf d).1]
    exact hpow n
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simp⟩
lemma _z239 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) (d : α) :
    (porbit f d).card = 2 := by
  rw [_z273 hf d, Finset.card_pair (hf d).2.symm]
lemma _z166 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) :
    2 * (porbits f).card = Fintype.card α := by
  have hsum := _z110 f
  have hconst : ∀ O ∈ porbits f, O.card = 2 := by
    classical
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨d, _, rfl⟩
    exact _z239 hf d
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum
lemma _z114 {f : Equiv.Perm α} (hf : ∀ d, f (f d) = d ∧ f d ≠ d) :
    2 * (Fintype.card α / 2) = Fintype.card α := by
  have h := _z166 hf
  omega
end OrbitsMap
structure PMap (α : Type*) where
  flip : Equiv.Perm α
  turn : Equiv.Perm α
  root : α
namespace PMap
section Defs
variable {α : Type*} [Fintype α] [DecidableEq α]
def face (P : PMap α) : Equiv.Perm α := P.turn * P.flip
noncomputable def outside (P : PMap α) : Finset α := porbit P.face P.root
noncomputable def inside (P : PMap α) : Finset (Finset α) :=
  (porbits P.face).erase P.outside
noncomputable def deg (P : PMap α) (d : α) : ℕ := (porbit P.turn d).card
def adj (P : PMap α) (d e : α) : Prop :=
  P.turn.SameCycle d e ∨ P.flip d = e
def avoid (P : PMap α) (v d e : α) : Prop :=
  ¬ P.turn.SameCycle v d ∧ ¬ P.turn.SameCycle v e ∧ P.adj d e
noncomputable def bdyWord (P : PMap α) (d : α) : List ℕ :=
  (List.range P.outside.card).map fun j => P.deg (((P.face) ^ j) d)
def IsBasePatch (P : PMap α) : Prop :=
  (∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) ∧
  (∀ d, ¬ P.turn.SameCycle d (P.flip d)) ∧
  (∀ d e, P.turn.SameCycle d e → P.turn.SameCycle (P.flip d) (P.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen P.adj d e) ∧
  3 ≤ (porbits P.turn).card ∧
  (∀ v d e, ¬ P.turn.SameCycle v d → ¬ P.turn.SameCycle v e →
    Relation.ReflTransGen (P.avoid v) d e) ∧
  (porbits P.turn).card + (porbits P.face).card = Fintype.card α / 2 + 2 ∧
  (∀ d e, P.face.SameCycle d e → P.turn.SameCycle d e → d = e) ∧
  (∀ d, P.deg d = 3 ∨ (P.deg d = 2 ∧ ∃ e ∈ P.outside, P.turn.SameCycle d e)) ∧
  (∀ F ∈ P.inside, F.card = 5 ∨ F.card = 6)
def IsKPatch (sides : List ℕ) (P : PMap α) : Prop :=
  P.IsBasePatch ∧ P.bdyWord P.root = _z0 sides
def HasRimPent (P : PMap α) : Prop :=
  ∃ d ∈ P.outside, ∃ F ∈ P.inside, F.card = 5 ∧ P.flip d ∈ F
noncomputable def pentCount (P : PMap α) : ℕ := by
  classical exact (P.inside.filter (fun F => F.card = 5)).card
end Defs
def Iso {α β : Type*} (P : PMap α) (Q : PMap β) : Prop :=
  ∃ h : α ≃ β,
    (∀ d, h (P.flip d) = Q.flip (h d)) ∧
    (∀ d, h (P.turn d) = Q.turn (h d)) ∧
    h P.root = Q.root
def toPMap (M : MapData) : PMap (Fin M.size) :=
  ⟨M.flip, M.turn, M.root⟩
noncomputable def toMapData {α : Type*} [Fintype α] (P : PMap α) : MapData :=
  let e := Fintype.equivFin α
  { size := Fintype.card α
    flip := e.symm.trans (P.flip.trans e)
    turn := e.symm.trans (P.turn.trans e)
    root := e P.root }
lemma _z38 {α : Type*} [Fintype α] (P : PMap α) :
    P.Iso (toPMap P.toMapData) := by
  refine ⟨Fintype.equivFin α, ?_, ?_, rfl⟩
  · intro d
    change Fintype.equivFin α (P.flip d) =
      Fintype.equivFin α (P.flip ((Fintype.equivFin α).symm (Fintype.equivFin α d)))
    simp
  · intro d
    change Fintype.equivFin α (P.turn d) =
      Fintype.equivFin α (P.turn ((Fintype.equivFin α).symm (Fintype.equivFin α d)))
    simp
lemma _z41 (M N : MapData) :
    (toPMap M).Iso (toPMap N) ↔ MarkedIso M N := Iff.rfl
lemma _z255 (M : MapData) : (toPMap M).face = NanoPatch.face M := rfl
lemma _z31 (M : MapData) : (toPMap M).outside = NanoPatch.outside M := by
  exact _z200 (NanoPatch.face M) M.root
lemma _z227 (M : MapData) : (toPMap M).inside = NanoPatch.inside M := by
  simp only [inside, NanoPatch.inside, _z255, _z220, _z31]
lemma _z295 (M : MapData) (d : Fin M.size) : (toPMap M).deg d = degree M d := by
  simp only [deg, degree, toPMap, _z200]
lemma _z215 (M : MapData) (d : Fin M.size) :
    (toPMap M).bdyWord d = boundaryWord M d := by
  simp only [bdyWord, boundaryWord, _z31, _z255, _z295]
lemma _z315 (M : MapData) : (toPMap M).adj = adjacent M := rfl
lemma _z301 (M : MapData) : (toPMap M).avoid = avoiding M := rfl
lemma _z29 (M : MapData) :
    (toPMap M).HasRimPent ↔ NanoPatch.HasRimPent M := by
  simp only [HasRimPent, NanoPatch.HasRimPent, _z31, _z227]
  rfl
lemma _z91 (word : List ℕ) (M : MapData) :
    IsPatch word M ↔
      (toPMap M).IsBasePatch ∧
      (toPMap M).pentCount = 3 ∧
      (toPMap M).HasRimPent ∧
      (∃ d ∈ (toPMap M).outside,
        (toPMap M).bdyWord d = word ∨ (toPMap M).bdyWord d = word.reverse) := by
  classical
  simp only [IsPatch, IsBasePatch, pentCount, _z29, NanoPatch.HasRimPent,
    _z255, _z31, _z227, _z295, _z215,
    _z315, _z301, _z220, Fintype.card_fin, and_assoc]
  rfl
section PureProps
variable {α β : Type*}
lemma _z65 (P : PMap α) (d : α) : P.face d = P.turn (P.flip d) := rfl
lemma _z224 {P : PMap α} {Q : PMap β}
    (hconn : ∀ d e, Relation.ReflTransGen P.adj d e)
    {h₁ h₂ : α ≃ β}
    (hf₁ : ∀ d, h₁ (P.flip d) = Q.flip (h₁ d)) (ht₁ : ∀ d, h₁ (P.turn d) = Q.turn (h₁ d))
    (hf₂ : ∀ d, h₂ (P.flip d) = Q.flip (h₂ d)) (ht₂ : ∀ d, h₂ (P.turn d) = Q.turn (h₂ d))
    {d₀ : α} (hd₀ : h₁ d₀ = h₂ d₀) : h₁ = h₂ := by
  ext e
  have hstep : ∀ x y, P.adj x y → h₁ x = h₂ x → h₁ y = h₂ y := by
    intro x y hadj hx
    rcases hadj with hsc | rfl
    · obtain ⟨k, rfl⟩ := hsc
      rw [_z144 h₁ P.turn Q.turn ht₁ k x,
          _z144 h₂ P.turn Q.turn ht₂ k x, hx]
    · rw [hf₁, hf₂, hx]
  have hwalk := hconn d₀ e
  induction hwalk with
  | refl => exact hd₀
  | tail _ hadj ih => exact hstep _ _ hadj ih
lemma _z263 {P : PMap α} (hconn : ∀ d e, Relation.ReflTransGen P.adj d e)
    {h : Equiv.Perm α} (hf : ∀ d, h (P.flip d) = P.flip (h d))
    (ht : ∀ d, h (P.turn d) = P.turn (h d)) {d₀ : α} (hd₀ : h d₀ = d₀) : h = 1 :=
  _z224 hconn hf ht (fun _ => rfl) (fun _ => rfl) hd₀
lemma iso_refl (P : PMap α) : P.Iso P :=
  ⟨Equiv.refl α, fun _ => rfl, fun _ => rfl, rfl⟩
lemma iso_symm {P : PMap α} {Q : PMap β} (h : P.Iso Q) : Q.Iso P := by
  rcases h with ⟨e, hf, ht, hr⟩
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · intro d
    apply e.injective
    rw [e.apply_symm_apply, hf, e.apply_symm_apply]
  · intro d
    apply e.injective
    rw [e.apply_symm_apply, ht, e.apply_symm_apply]
  · rw [← hr, e.symm_apply_apply]
lemma iso_trans {γ : Type*} {P : PMap α} {Q : PMap β} {R : PMap γ}
    (h1 : P.Iso Q) (h2 : Q.Iso R) : P.Iso R := by
  rcases h1 with ⟨e1, hf1, ht1, hr1⟩
  rcases h2 with ⟨e2, hf2, ht2, hr2⟩
  refine ⟨e1.trans e2, ?_, ?_, ?_⟩
  · intro d; simp [hf1, hf2]
  · intro d; simp [ht1, ht2]
  · simp [hr1, hr2]
lemma _z71 {P : PMap α} {Q : PMap β} {e : α ≃ β}
    (hf : ∀ d, e (P.flip d) = Q.flip (e d))
    (ht : ∀ d, e (P.turn d) = Q.turn (e d)) (d : α) :
    e (P.face d) = Q.face (e d) := by
  simp [_z65, hf, ht]
end PureProps
section BaseProps
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
lemma flip_flip {P : PMap α} (hP : P.IsBasePatch) (d : α) : P.flip (P.flip d) = d :=
  (hP.1 d).1
lemma flip_ne {P : PMap α} (hP : P.IsBasePatch) (d : α) : P.flip d ≠ d :=
  (hP.1 d).2
lemma flip_inv {P : PMap α} (hP : P.IsBasePatch) : P.flip⁻¹ = P.flip := by
  apply inv_eq_of_mul_eq_one_right
  ext d
  exact (hP.1 d).1
lemma _z288 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.face⁻¹ d = P.flip (P.turn⁻¹ d) := by
  change (P.turn * P.flip)⁻¹ d = P.flip (P.turn⁻¹ d)
  rw [mul_inv_rev, flip_inv hP, Equiv.Perm.mul_apply]
lemma _z199 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.flip (P.face⁻¹ d) = P.turn⁻¹ d := by
  rw [_z288 hP, flip_flip hP]
lemma _z88 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.face (P.flip d) = P.turn d := by
  rw [_z65, flip_flip hP]
lemma _z62 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    P.deg d = 2 ∨ P.deg d = 3 := by
  rcases hP.2.2.2.2.2.2.2.2.1 d with h3 | ⟨h2, _⟩
  · exact Or.inr h3
  · exact Or.inl h2
lemma _z75 {P : PMap α} (hP : P.IsBasePatch) (d : α) : P.turn d ≠ d := by
  intro hfix
  have h1 : (porbit P.turn d).card = 1 := by
    have heq : porbit P.turn d = {d} := by
      ext x
      simp only [mem_porbit, Finset.mem_singleton]
      exact ⟨fun hx => (hx.eq_of_left hfix).symm, fun hx => hx ▸ Equiv.Perm.SameCycle.rfl⟩
    rw [heq, Finset.card_singleton]
  rcases _z62 hP d with h2 | h3
  · rw [deg] at h2; omega
  · rw [deg] at h3; omega
lemma _z72 {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    ¬ P.face.SameCycle d (P.flip d) := by
  intro h
  have hf : P.face.SameCycle (P.face d) (P.flip d) := by simpa using h
  have ht : P.turn.SameCycle (P.face d) (P.flip d) := by
    rw [_z65]
    exact (Equiv.Perm.sameCycle_apply_left).mpr Equiv.Perm.SameCycle.rfl
  have heq : P.face d = P.flip d := hP.2.2.2.2.2.2.2.1 _ _ hf ht
  exact _z75 hP (P.flip d) heq
lemma _z104 {P : PMap α} (hP : P.IsBasePatch) {d : α} (hd : d ∈ P.outside) :
    porbit P.face (P.flip d) ∈ P.inside := by
  rw [inside, Finset.mem_erase]
  refine ⟨?_, _z21 P.face (P.flip d)⟩
  intro heq
  have h1 : P.face.SameCycle (P.flip d) P.root := porbit_eq_iff.mp heq
  have h2 : P.face.SameCycle P.root d := mem_porbit.mp hd
  exact _z72 hP d (h2.symm.trans h1.symm)
lemma _z45 {P : PMap α} (hP : P.IsBasePatch) {d : α} (hd : d ∈ P.outside) :
    P.flip d ∉ P.outside := by
  intro hfd
  have h1 : P.face.SameCycle P.root d := mem_porbit.mp hd
  have h2 : P.face.SameCycle P.root (P.flip d) := mem_porbit.mp hfd
  exact _z72 hP d (h1.symm.trans h2)
lemma _z206 {P : PMap α} {d : α} (h2 : P.deg d = 2) :
    P.turn (P.turn d) = d := by
  have h := _z13 P.turn d
  rw [show (porbit P.turn d).card = 2 from h2, sq, Equiv.Perm.mul_apply] at h
  exact h
lemma _z59 {P : PMap α} {d : α} (h2 : P.deg d = 2) :
    P.turn⁻¹ d = P.turn d := by
  apply P.turn.injective
  rw [Equiv.Perm.coe_inv, P.turn.apply_symm_apply, _z206 h2]
lemma _z78 {P : PMap α} {d : α} (h3 : P.deg d = 3) :
    P.turn (P.turn (P.turn d)) = d := by
  have h := _z13 P.turn d
  rw [show (porbit P.turn d).card = 3 from h3, pow_succ, pow_succ, pow_one,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
  exact h
lemma _z117 {P : PMap α} {d : α} (h3 : P.deg d = 3) :
    P.turn⁻¹ d = P.turn (P.turn d) := by
  apply P.turn.injective
  rw [Equiv.Perm.coe_inv, P.turn.apply_symm_apply, _z78 h3]
lemma _z126 {P : PMap α} (hP : P.IsBasePatch) {d : α}
    (h2 : P.deg d = 2) : P.face (P.flip d) = P.flip (P.face⁻¹ d) := by
  rw [_z88 hP, _z199 hP, _z59 h2]
lemma _z120 {P : PMap α} (hP : P.IsBasePatch) {d : α} (h2 : P.deg d = 2) :
    porbit P.face (P.flip d) = porbit P.face (P.flip (P.face⁻¹ d)) := by
  rw [← _z126 hP h2, _z46]
lemma _z99 {P : PMap α} (hP : P.IsBasePatch) {d : α}
    (h3 : P.deg d = 3) : P.face (P.flip (P.turn d)) = P.flip (P.face⁻¹ d) := by
  rw [_z88 hP, _z199 hP, _z117 h3]
lemma _z300 {P : PMap α} (hP : P.IsBasePatch) {d : α} (h3 : P.deg d = 3) :
    porbit P.face (P.flip d) ≠ porbit P.face (P.flip (P.face⁻¹ d)) := by
  intro heq
  have h1 : P.face.SameCycle (P.turn d) (P.flip d) := by
    rw [← _z88 hP]
    exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  have h2 : P.face.SameCycle (P.flip d) (P.flip (P.face⁻¹ d)) := porbit_eq_iff.mp heq
  have h3' : P.face.SameCycle (P.flip (P.face⁻¹ d)) (P.flip (P.turn d)) := by
    rw [← _z99 hP h3]
    exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  exact _z72 hP (P.turn d) ((h1.trans h2).trans h3')
lemma _z286 {P : PMap α} (hconn : ∀ d e, Relation.ReflTransGen P.adj d e)
    {h : Equiv.Perm α} (hf : ∀ d, h (P.flip d) = P.flip (h d))
    (ht : ∀ d, h (P.turn d) = P.turn (h d))
    (h3 : h ^ 3 = 1) (hne : h ≠ 1) {F : Finset α} (hF : ∀ d ∈ F, h d ∈ F) :
    F.card ≠ 5 := by
  have hfree : ∀ d : α, h d ≠ d := fun d hd => hne (_z263 hconn hf ht hd)
  have hfree2 : ∀ d : α, h (h d) ≠ d := by
    intro d hd
    have hcube : h (h (h d)) = d := by
      have := congrArg (fun p : Equiv.Perm α => p d) h3
      simpa [pow_succ, Equiv.Perm.mul_apply] using this
    rw [hd] at hcube
    exact hfree d hcube
  have hcard : ∀ d : α, (porbit h d).card = 3 := by
    intro d
    have hset : porbit h d = {d, h d, h (h d)} := by
      ext x
      simp only [mem_porbit, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
        have hpow : ∀ k : ℕ, (h ^ k) d = d ∨ (h ^ k) d = h d ∨ (h ^ k) d = h (h d) := by
          intro k
          induction k with
          | zero => left; simp
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with hk | hk | hk
            · right; left; rw [hk]
            · right; right; rw [hk]
            · left
              rw [hk]
              have := congrArg (fun p : Equiv.Perm α => p d) h3
              simpa [pow_succ, Equiv.Perm.mul_apply] using this
        exact hpow n
      · rintro (rfl | rfl | rfl)
        · exact Equiv.Perm.SameCycle.rfl
        · exact ⟨1, by simp⟩
        · exact ⟨2, by simp [sq]⟩
    rw [hset, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro hEq
      exact hfree d (h.injective hEq).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hfree d).symm, (hfree2 d).symm⟩
  classical
  have hsub : ∀ d ∈ F, porbit h d ⊆ F := by
    intro d hd x hx
    obtain ⟨k, rfl⟩ := (mem_porbit.mp hx).exists_nat_pow_eq
    clear hx
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hF _ ih
  let orbsF := F.image (porbit h)
  have hbi : orbsF.biUnion id = F := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, orbsF, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact hsub d hd hx
    · intro hx
      exact ⟨porbit h x, ⟨x, hx, rfl⟩, _z11 h x⟩
  have hpd : (orbsF : Set (Finset α)).PairwiseDisjoint id := by
    intro s hs t ht hst
    rcases Finset.mem_image.mp hs with ⟨d, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨e, _, rfl⟩
    exact (_z174 h d e).resolve_left hst
  have hdiv : 3 * orbsF.card = F.card := by
    have hsum := Finset.card_biUnion hpd
    rw [hbi] at hsum
    simp only [id_eq] at hsum
    have hconst : ∀ O ∈ orbsF, O.card = 3 := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨d, _, rfl⟩
      exact hcard d
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  omega
lemma _z132 {P : PMap α} {Q : PMap β} (hiso : P.Iso Q)
    (hP : P.IsBasePatch) : Q.IsBasePatch := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := _z71 hf ht
  have hout : P.outside.map e.toEmbedding = Q.outside := by
    rw [outside, outside, ← hr]
    exact _z124 e P.face Q.face hfc P.root
  have hdeg : ∀ d, P.deg d = Q.deg (e d) := fun d => _z64 e P.turn Q.turn ht d
  have hsc_t : ∀ x y, P.turn.SameCycle x y ↔ Q.turn.SameCycle (e x) (e y) :=
    _z23 e P.turn Q.turn ht
  have hsc_f : ∀ x y, P.face.SameCycle x y ↔ Q.face.SameCycle (e x) (e y) :=
    _z23 e P.face Q.face hfc
  have hadj : ∀ x y, P.adj x y → Q.adj (e x) (e y) := by
    intro x y hxy
    rcases hxy with h | rfl
    · exact Or.inl ((hsc_t x y).mp h)
    · exact Or.inr (hf x).symm
  have havoid : ∀ v x y, P.avoid v x y → Q.avoid (e v) (e x) (e y) := by
    intro v x y ⟨h1, h2, h3⟩
    exact ⟨fun h => h1 ((hsc_t v x).mpr h), fun h => h2 ((hsc_t v y).mpr h), hadj x y h3⟩
  have hrtg_adj : ∀ x y, Relation.ReflTransGen P.adj x y → Relation.ReflTransGen Q.adj (e x) (e y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hadj _ _ hstep)
  have hrtg_avoid : ∀ v x y, Relation.ReflTransGen (P.avoid v) x y →
      Relation.ReflTransGen (Q.avoid (e v)) (e x) (e y) := by
    intro v x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (havoid v _ _ hstep)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have := hP.1 (e.symm y)
    constructor
    · calc Q.flip (Q.flip y) = Q.flip (Q.flip (e (e.symm y))) := by simp
        _ = e (P.flip (P.flip (e.symm y))) := by rw [hf, hf]
        _ = y := by rw [this.1, e.apply_symm_apply]
    · intro heq
      apply this.2
      apply e.injective
      rw [hf, e.apply_symm_apply]
      exact heq
  · intro y hy
    apply hP.2.1 (e.symm y)
    rw [hsc_t, hf, e.apply_symm_apply]
    exact hy
  · intro y z h1 h2
    have h1' : P.turn.SameCycle (e.symm y) (e.symm z) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact h1
    have h2' : P.turn.SameCycle (P.flip (e.symm y)) (P.flip (e.symm z)) := by
      rw [hsc_t, hf, hf, e.apply_symm_apply, e.apply_symm_apply]; exact h2
    have heq := hP.2.2.1 _ _ h1' h2'
    exact e.symm.injective heq
  · intro y z
    simpa using hrtg_adj (e.symm y) (e.symm z) (hP.2.2.2.1 (e.symm y) (e.symm z))
  · rw [← _z94 e P.turn Q.turn ht]
    exact hP.2.2.2.2.1
  · intro v y z hvy hvz
    have hvy' : ¬ P.turn.SameCycle (e.symm v) (e.symm y) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact hvy
    have hvz' : ¬ P.turn.SameCycle (e.symm v) (e.symm z) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact hvz
    simpa using hrtg_avoid (e.symm v) (e.symm y) (e.symm z) (hP.2.2.2.2.2.1 _ _ _ hvy' hvz')
  · rw [← _z94 e P.turn Q.turn ht, ← _z94 e P.face Q.face hfc,
      ← Fintype.card_congr e]
    exact hP.2.2.2.2.2.2.1
  · intro y z h1 h2
    have h1' : P.face.SameCycle (e.symm y) (e.symm z) := by
      rw [hsc_f, e.apply_symm_apply, e.apply_symm_apply]; exact h1
    have h2' : P.turn.SameCycle (e.symm y) (e.symm z) := by
      rw [hsc_t, e.apply_symm_apply, e.apply_symm_apply]; exact h2
    exact e.symm.injective (hP.2.2.2.2.2.2.2.1 _ _ h1' h2')
  · intro y
    have hy := hP.2.2.2.2.2.2.2.2.1 (e.symm y)
    rw [hdeg, e.apply_symm_apply] at hy
    rcases hy with h3 | ⟨h2, x, hx, hsc⟩
    · exact Or.inl h3
    · right
      refine ⟨h2, e x, ?_, ?_⟩
      · rw [← hout]; exact Finset.mem_map_of_mem _ hx
      · have := (hsc_t (e.symm y) x).mp hsc
        simpa using this
  · classical
    intro F hF
    rw [inside, Finset.mem_erase] at hF
    rcases Finset.mem_image.mp hF.2 with ⟨y, _, rfl⟩
    let F0 := porbit P.face (e.symm y)
    have hF0eq : F0.map e.toEmbedding = porbit Q.face y := by
      simpa [F0] using _z124 e P.face Q.face hfc (e.symm y)
    have hF0in : F0 ∈ P.inside := by
      rw [inside, Finset.mem_erase]
      refine ⟨?_, _z21 P.face (e.symm y)⟩
      intro heq
      apply hF.1
      rw [← hF0eq, heq, hout]
    have hcard : (porbit Q.face y).card = F0.card := by
      rw [← hF0eq, Finset.card_map]
    rw [hcard]
    exact hP.2.2.2.2.2.2.2.2.2 F0 hF0in
lemma _z283 {P : PMap α} {Q : PMap β} (hiso : P.Iso Q) :
    P.bdyWord P.root = Q.bdyWord Q.root := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := _z71 hf ht
  have hout : P.outside.card = Q.outside.card := by
    rw [outside, outside, ← hr]
    exact _z64 e P.face Q.face hfc P.root
  simp only [bdyWord, hout, deg]
  apply List.map_congr_left
  intro j _
  rw [_z64 e P.turn Q.turn ht, _z30 e P.face Q.face hfc j P.root, hr]
lemma _z55 {P : PMap α} {Q : PMap β} {sides : List ℕ}
    (hiso : P.Iso Q) (hP : P.IsKPatch sides) : Q.IsKPatch sides :=
  ⟨_z132 hiso hP.1, by rw [← _z283 hiso, hP.2]⟩
lemma _z145 {P : PMap α} {Q : PMap β} (hiso : P.Iso Q)
    (hP : P.HasRimPent) : Q.HasRimPent := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := _z71 hf ht
  have hout : P.outside.map e.toEmbedding = Q.outside := by
    rw [outside, outside, ← hr]
    exact _z124 e P.face Q.face hfc P.root
  rcases hP with ⟨d, hd, F, hFin, hF5, hfd⟩
  refine ⟨e d, ?_, F.map e.toEmbedding, ?_, by simpa using hF5, ?_⟩
  · rw [← hout]; exact Finset.mem_map_of_mem _ hd
  · classical
    rw [inside, Finset.mem_erase] at hFin ⊢
    rcases Finset.mem_image.mp hFin.2 with ⟨x, _, rfl⟩
    refine ⟨?_, ?_⟩
    · intro heq
      apply hFin.1
      rw [← hout] at heq
      ext z
      have hz := Finset.ext_iff.mp heq (e z)
      simpa using hz
    · rw [_z124 e P.face Q.face hfc x]
      exact _z21 Q.face (e x)
  · rw [← hf]
    exact Finset.mem_map_of_mem _ hfd
lemma _z19 (s : ℕ) : (side s).length = 2 * s + 1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.length_cons,
      List.length_append, List.length_nil] at ih ⊢
    omega
lemma _z285 (s : ℕ) : (side s).count 2 = s + 1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.count_cons,
      List.count_append, List.count_nil, beq_self_eq_true, Nat.reduceBEq,
      ite_true, Bool.false_eq_true, ite_false] at ih ⊢
    omega
lemma _z270 (s : ℕ) : (side s).count 3 = s := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.count_cons,
      List.count_append, List.count_nil, beq_self_eq_true, Nat.reduceBEq,
      ite_true, Bool.false_eq_true, ite_false] at ih ⊢
    omega
lemma _z10 (sides : List ℕ) :
    (_z0 sides).length = 2 * sides.sum + sides.length := by
  induction sides with
  | nil => simp [_z0]
  | cons s ss ih =>
    simp only [_z0, List.map_cons, List.flatten_cons, List.length_append,
      List.sum_cons, List.length_cons] at ih ⊢
    rw [_z19, ih]
    omega
lemma _z108 (sides : List ℕ) :
    (_z0 sides).count 2 = sides.sum + sides.length := by
  induction sides with
  | nil => simp [_z0]
  | cons s ss ih =>
    simp only [_z0, List.map_cons, List.flatten_cons, List.count_append,
      List.sum_cons, List.length_cons] at ih ⊢
    rw [_z285, ih]
    omega
lemma _z164 (sides : List ℕ) :
    (_z0 sides).count 3 = sides.sum := by
  induction sides with
  | nil => simp [_z0]
  | cons s ss ih =>
    simp only [_z0, List.map_cons, List.flatten_cons, List.count_append,
      List.sum_cons] at ih ⊢
    rw [_z270, ih]
lemma _z266 {P : PMap α} (hP : P.IsBasePatch) :
    2 * ((porbits P.turn).filter (fun v => v.card = 2)).card + P.pentCount =
      P.outside.card + 6 := by
  classical
  let V2 := (porbits P.turn).filter (fun v => v.card = 2)
  let V3 := (porbits P.turn).filter (fun v => v.card = 3)
  let F5 := P.inside.filter (fun F => F.card = 5)
  let F6 := P.inside.filter (fun F => F.card = 6)
  have hE : 2 * (Fintype.card α / 2) = Fintype.card α := _z114 hP.1
  have hV_disj : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]
    intro v hv2 hv3
    have h2 := (Finset.mem_filter.mp hv2).2
    have h3 := (Finset.mem_filter.mp hv3).2
    omega
  have hV_union : V2 ∪ V3 = porbits P.turn := by
    ext v
    simp only [V2, V3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨d, _, rfl⟩
      rcases _z62 hP d with h2 | h3
      · exact Or.inl ⟨hv, h2⟩
      · exact Or.inr ⟨hv, h3⟩
  have hV_card : V2.card + V3.card = (porbits P.turn).card := by
    rw [← Finset.card_union_of_disjoint hV_disj, hV_union]
  have hV_sum : 2 * V2.card + 3 * V3.card = Fintype.card α := by
    have h := _z110 P.turn
    rw [← hV_union, Finset.sum_union hV_disj] at h
    have h2 : ∑ v ∈ V2, v.card = 2 * V2.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ v ∈ V3, v.card = 3 * V3.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2, h3] at h
    exact h
  have hF_disj : Disjoint F5 F6 := by
    rw [Finset.disjoint_left]
    intro F hF5 hF6
    have h5 := (Finset.mem_filter.mp hF5).2
    have h6 := (Finset.mem_filter.mp hF6).2
    omega
  have hF_union : F5 ∪ F6 = P.inside := by
    ext F
    simp only [F5, F6, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hF, _⟩ | ⟨hF, _⟩) <;> exact hF
    · intro hF
      rcases hP.2.2.2.2.2.2.2.2.2 F hF with h5 | h6
      · exact Or.inl ⟨hF, h5⟩
      · exact Or.inr ⟨hF, h6⟩
  have hout_mem : P.outside ∈ porbits P.face := _z21 P.face P.root
  have hF_card : 1 + F5.card + F6.card = (porbits P.face).card := by
    have hin : F5.card + F6.card = P.inside.card := by
      rw [← Finset.card_union_of_disjoint hF_disj, hF_union]
    have herase : P.inside.card + 1 = (porbits P.face).card := by
      rw [inside, Finset.card_erase_of_mem hout_mem]
      have hpos : 0 < (porbits P.face).card := Finset.card_pos.mpr ⟨P.outside, hout_mem⟩
      omega
    omega
  have hF_sum : P.outside.card + 5 * F5.card + 6 * F6.card = Fintype.card α := by
    have h := _z110 P.face
    have hsplit : ∑ F ∈ porbits P.face, F.card = P.outside.card + ∑ F ∈ P.inside, F.card := by
      rw [inside, ← Finset.add_sum_erase _ _ hout_mem]
    rw [hsplit, ← hF_union, Finset.sum_union hF_disj] at h
    have h5 : ∑ F ∈ F5, F.card = 5 * F5.card := by
      rw [Finset.sum_congr rfl (fun F hF => (Finset.mem_filter.mp hF).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    have h6 : ∑ F ∈ F6, F.card = 6 * F6.card := by
      rw [Finset.sum_congr rfl (fun F hF => (Finset.mem_filter.mp hF).2),
          Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h5, h6] at h
    omega
  have heuler := hP.2.2.2.2.2.2.1
  change 2 * V2.card + F5.card = P.outside.card + 6
  omega
lemma _z136 {P : PMap α} (hP : P.IsBasePatch) :
    ((porbits P.turn).filter (fun v => v.card = 2)).card = (P.bdyWord P.root).count 2 := by
  classical
  let V2 := (porbits P.turn).filter (fun v => v.card = 2)
  let B2 := P.outside.filter (fun d => P.deg d = 2)
  have h1 : V2.card = B2.card := by
    have himg : B2.image (porbit P.turn) = V2 := by
      ext v
      simp only [Finset.mem_image, B2, V2, Finset.mem_filter]
      constructor
      · rintro ⟨d, ⟨_, hd2⟩, rfl⟩
        exact ⟨_z21 P.turn d, hd2⟩
      · rintro ⟨hv, hv2⟩
        rcases Finset.mem_image.mp hv with ⟨d, _, rfl⟩
        rcases hP.2.2.2.2.2.2.2.2.1 d with h3 | ⟨_, e, he, hsc⟩
        · change (porbit P.turn d).card = 3 at h3; omega
        · refine ⟨e, ⟨he, ?_⟩, _z6 hsc.symm⟩
          rw [deg, ← _z6 hsc]; exact hv2
    rw [← himg]
    apply Finset.card_image_of_injOn
    intro d hd e he hde
    have hdt : P.turn.SameCycle d e := porbit_eq_iff.mp hde
    have hdf : P.face.SameCycle d e :=
      (mem_porbit.mp (Finset.mem_filter.mp hd).1).symm.trans
        (mem_porbit.mp (Finset.mem_filter.mp he).1)
    exact hP.2.2.2.2.2.2.2.1 d e hdf hdt
  have h2 : B2.card = (P.bdyWord P.root).count 2 := by
    let L := P.outside.card
    have hbij : (Finset.range L).image (fun j => (P.face ^ j) P.root) = P.outside := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, outside, mem_porbit]
      constructor
      · rintro ⟨j, _, rfl⟩
        exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
      · intro hx
        obtain ⟨j, hj, rfl⟩ := _z22 P.face hx
        exact ⟨j, hj, rfl⟩
    have hinj : Set.InjOn (fun j => (P.face ^ j) P.root) (Finset.range L : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have hmod : i ≡ j [MOD L] := (_z8 P.face P.root).mp hij
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      exact hmod
    have hfilt : ((Finset.range L).filter (fun j => P.deg ((P.face ^ j) P.root) = 2)).image
        (fun j => (P.face ^ j) P.root) = B2 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, B2]
      constructor
      · rintro ⟨j, ⟨hj, hdj⟩, rfl⟩
        refine ⟨?_, hdj⟩
        rw [← hbij]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
      · rintro ⟨hx, hdx⟩
        rw [← hbij] at hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact ⟨j, ⟨Finset.mem_range.mp hj, hdx⟩, rfl⟩
    rw [← hfilt, Finset.card_image_of_injOn (hinj.mono (by
      intro j hj; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))]
    have hcount_map : ∀ (l : List ℕ) (f : ℕ → ℕ),
        (l.map f).count 2 = l.countP (fun j => f j == 2) := by
      intro l f
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.count_cons, List.countP_cons, ih]
    rw [bdyWord, hcount_map]
    have hnd : (List.range L).Nodup := List.nodup_range
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext j
    simp [beq_iff_eq]
  exact h1.trans h2
theorem _z107 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides) :
    P.pentCount + sides.length = 6 := by
  have hgb := _z266 hP.1
  rw [_z136 hP.1, hP.2] at hgb
  have hL : P.outside.card = (_z0 sides).length := by
    have := congrArg List.length hP.2
    simpa [bdyWord] using this
  rw [hL, _z108, _z10] at hgb
  omega
lemma _z320 (s : ℕ) : (side s)[0]'(by rw [_z19]; omega) = 2 := rfl
lemma _z119 (s : ℕ) {x : ℕ} (hx : x ∈ side s) : x = 2 ∨ x = 3 := by
  induction s with
  | zero =>
    simp only [side, List.replicate_zero, List.flatten_nil, List.mem_singleton] at hx
    exact Or.inl hx
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h23 | hrest
    · exact Or.inl rfl
    · simp only [List.not_mem_nil, or_false] at h23
      exact h23
    · exact ih (List.mem_cons_of_mem 2 hrest)
lemma _z256 (s : ℕ) (i : ℕ) (hi : i < (side s).length) :
    (side s)[i] = if i = 0 then 2 else if i % 2 = 0 then 3 else 2 := by
  induction s generalizing i with
  | zero =>
    have hi0 : i = 0 := by rw [_z19] at hi; omega
    subst hi0
    rfl
  | succ s ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero =>
        simp [side, List.replicate_succ]
      | succ i =>
        cases i with
        | zero =>
          simp [side, List.replicate_succ]
        | succ i =>
          have hi' : i + 1 < (side s).length := by
            rw [_z19] at hi ⊢; omega
          have hstep : (side (s + 1))[i + 3] = (side s)[i + 1] := by
            simp [side, List.replicate_succ]
          rw [hstep, ih (i + 1) hi']
          have hmod : (i + 3) % 2 = (i + 1) % 2 := by omega
          simp [hmod]
lemma _z265 (s : ℕ) (i : ℕ) (h1 : i + 1 < (side s).length) :
    ¬ ((side s)[i] = 3 ∧ (side s)[i + 1] = 3) := by
  rw [_z256 s i (by omega), _z256 s (i + 1) h1]
  split_ifs <;> omega
lemma _z105 {sides : List ℕ} (hne : sides ≠ []) :
    (_z0 sides)[0]'(by
      rw [_z10]
      cases sides with
      | nil => contradiction
      | cons _ _ => simp) = 2 := by
  cases sides with
  | nil => contradiction
  | cons s ss =>
    simp [_z0, side]
lemma _z194 (sides : List ℕ) (hne : sides ≠ []) :
    let w := _z0 sides
    ∀ i (hi : i < w.length),
      w[i] = 3 → w[(i + 1) % w.length]'(Nat.mod_lt _ (by omega)) = 2 := by
  intro w i hi h3
  have hw_pos : 0 < w.length := by omega
  have hmem_all : ∀ x ∈ w, x = 2 ∨ x = 3 := by
    intro x hx
    simp only [w, _z0, List.mem_flatten, List.mem_map] at hx
    rcases hx with ⟨l, ⟨s, _, rfl⟩, hxl⟩
    exact _z119 s hxl
  have hnot_both : ∀ (ss : List ℕ) (j : ℕ) (hj : j + 1 < (_z0 ss).length),
      ¬ ((_z0 ss)[j] = 3 ∧ (_z0 ss)[j + 1] = 3) := by
    intro ss
    induction ss with
    | nil => intro j hj; simp [_z0] at hj
    | cons s rest ih =>
      intro j hj
      have hcons : _z0 (s :: rest) = side s ++ _z0 rest := rfl
      have hlen : (_z0 (s :: rest)).length =
          (side s).length + (_z0 rest).length := by
        rw [hcons, List.length_append]
      by_cases hlt : j + 1 < (side s).length
      · simp only [hcons, List.getElem_append_left (by omega : j < (side s).length),
          List.getElem_append_left hlt]
        exact _z265 s j hlt
      · by_cases heq : j + 1 = (side s).length
        · have hrest_ne : rest ≠ [] := by
            intro hnil
            subst hnil
            have h0 : (_z0 []).length = 0 := rfl
            omega
          simp only [hcons, List.getElem_append_left (by omega : j < (side s).length),
            List.getElem_append_right (by omega : (side s).length ≤ j + 1)]
          intro ⟨_, hbad⟩
          have hz : j + 1 - (side s).length = 0 := by omega
          have h2 : (_z0 rest)[j + 1 - (side s).length]'(by omega) = 2 := by
            simp only [hz]
            exact _z105 hrest_ne
          omega
        · have hj1 : (side s).length ≤ j := by omega
          simp only [hcons, List.getElem_append_right hj1,
            List.getElem_append_right (by omega : (side s).length ≤ j + 1)]
          have hidx : j + 1 - (side s).length = (j - (side s).length) + 1 := by omega
          have hsub := ih (j - (side s).length) (by omega)
          intro ⟨h1, h2⟩
          apply hsub
          refine ⟨h1, ?_⟩
          simpa only [hidx] using h2
  by_cases hlast : i + 1 < w.length
  · have hmod : (i + 1) % w.length = i + 1 := Nat.mod_eq_of_lt hlast
    have hget : w[(i + 1) % w.length]'(Nat.mod_lt _ hw_pos) = w[i + 1]'hlast := by
      simp only [hmod]
    rw [hget]
    have h23 := hmem_all _ (List.getElem_mem hlast)
    have hnb := hnot_both sides i hlast
    rcases h23 with h2 | h3'
    · exact h2
    · exact absurd ⟨h3, h3'⟩ hnb
  · have heq : (i + 1) % w.length = 0 := by
      have : i + 1 = w.length := by omega
      rw [this, Nat.mod_self]
    have hget : w[(i + 1) % w.length]'(Nat.mod_lt _ hw_pos) = w[0]'hw_pos := by
      simp only [heq]
    rw [hget]
    exact _z105 hne
def _z3 (sides : List ℕ) : List ℕ :=
  (List.range (_z0 sides).length).filter fun j =>
    (_z0 sides)[j]?.getD 0 == 3
lemma _z2 (sides : List ℕ) :
    (_z3 sides).length = sides.sum := by
  let w := _z0 sides
  have hcount : (_z3 sides).length = w.count 3 := by
    rw [_z3, ← List.countP_eq_length_filter]
    have hgen : ∀ (l : List ℕ),
        (List.range l.length).countP (fun j => l[j]?.getD 0 == 3) = l.count 3 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
        have hcomp : ((fun j => (a :: t)[j]?.getD 0 == 3) ∘ Nat.succ) =
            (fun j => t[j]?.getD 0 == 3) := by
          funext j
          simp
        rw [hcomp, ih, List.count_cons]
        by_cases ha : a = 3
        · subst ha; simp
        · have h1 : (a == 3) = false := beq_false_of_ne ha
          simp only [List.getElem?_cons_zero, Option.getD_some, h1,
            Bool.false_eq_true, ite_false, add_zero]
    exact hgen w
  rw [hcount, _z164]
lemma mem_threePositions_iff {sides : List ℕ} {j : ℕ} :
    j ∈ _z3 sides ↔
      ∃ hj : j < (_z0 sides).length, (_z0 sides)[j] = 3 := by
  simp only [_z3, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hj, h3⟩
    refine ⟨hj, ?_⟩
    simpa [List.getElem?_eq_getElem hj] using h3
  · rintro ⟨hj, h3⟩
    exact ⟨hj, by simp [List.getElem?_eq_getElem hj, h3]⟩
lemma _z39 (sides : List ℕ) :
    (_z3 sides).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
noncomputable def bdyDart (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) : α :=
  match hp : p.val with
  | 0 => P.root
  | k + 1 =>
    (P.face ^ ((_z3 sides)[k]'(by
      rw [_z2]; have := p.isLt; omega))) P.root
noncomputable def bdyFace (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) : Finset α :=
  porbit P.face (P.flip (bdyDart P sides p))
lemma _z63 (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) :
    bdyDart P sides p ∈ P.outside := by
  unfold bdyDart
  split
  · exact _z11 P.face P.root
  · simp only [outside, mem_porbit]
    exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
lemma _z156 {P : PMap α} {sides : List ℕ} (hP : P.IsBasePatch) (p : Fin sides.sum) :
    bdyFace P sides p ∈ P.inside :=
  _z104 hP (_z63 P sides p)
lemma _z154 {P : PMap α} {sides : List ℕ}
    (hP : P.IsKPatch sides) (hs : 0 < sides.sum) {d : α} (hd : d ∈ P.outside) :
    ∃ p : Fin sides.sum, porbit P.face (P.flip d) = bdyFace P sides p := by
  have hL : (porbit P.face P.root).card = (_z0 sides).length := by
    have := congrArg List.length hP.2
    simpa [bdyWord, outside] using this
  obtain ⟨j, hj, rfl⟩ := _z22 P.face (mem_porbit.mp hd)
  have hdeg_at : ∀ m (hm : m < (_z0 sides).length),
      P.deg ((P.face ^ m) P.root) = (_z0 sides)[m] := by
    intro m hm
    have hget := congrArg (fun l => l[m]?) hP.2
    rw [List.getElem?_eq_getElem hm] at hget
    have hm' : m < P.outside.card := by change m < (porbit P.face P.root).card; omega
    simp only [bdyWord, List.getElem?_map, List.getElem?_range hm', Option.map_some] at hget
    exact Option.some.inj hget
  clear hd
  revert hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero =>
      refine ⟨⟨0, hs⟩, ?_⟩
      simp [bdyFace, bdyDart]
    | succ m =>
      have hm1 : m + 1 < (_z0 sides).length := by omega
      have hdeg := hdeg_at (m + 1) hm1
      by_cases h3 : (_z0 sides)[m + 1] = 3
      ·
        have hmem : m + 1 ∈ _z3 sides := mem_threePositions_iff.mpr ⟨hm1, h3⟩
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
        have hklt : k < sides.sum := by rwa [_z2] at hk
        by_cases hlast : k + 1 < sides.sum
        · refine ⟨⟨k + 1, hlast⟩, ?_⟩
          simp [bdyFace, bdyDart, hkeq]
        ·
          have hno3 : ∀ t (ht2 : t < (_z0 sides).length), m + 1 < t →
              (_z0 sides)[t] ≠ 3 := by
            intro t ht2 ht1 ht3
            have htmem : t ∈ _z3 sides := mem_threePositions_iff.mpr ⟨ht2, ht3⟩
            obtain ⟨k', hk', hk'eq⟩ := List.getElem_of_mem htmem
            have hk'lt : k' < sides.sum := by rwa [_z2] at hk'
            have hle : k' ≤ k := by omega
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · omega
            · have hgt := List.pairwise_iff_getElem.mp (_z39 sides) k' k hk' hk hlt
              omega
          have hwalk_fwd : ∀ t (ht : t ≤ (_z0 sides).length), m + 1 ≤ t →
              porbit P.face (P.flip ((P.face ^ (m + 1)) P.root)) =
                porbit P.face (P.flip ((P.face ^ t) P.root)) := by
            intro t
            induction t with
            | zero => intro _ hle; omega
            | succ t iht =>
              intro ht hle
              by_cases heq : m + 1 = t + 1
              · rw [heq]
              · have hstep := iht (by omega) (by omega)
                rw [hstep]
                have hd_deg : P.deg ((P.face ^ (t + 1)) P.root) = 2 := by
                  by_cases htL : t + 1 < (_z0 sides).length
                  · rw [hdeg_at (t + 1) htL]
                    have hne3 := hno3 (t + 1) htL (by omega)
                    have h23 := _z62 hP.1 ((P.face ^ (t + 1)) P.root)
                    rw [hdeg_at (t + 1) htL] at h23
                    omega
                  · have htEq : t + 1 = (porbit P.face P.root).card := by omega
                    rw [htEq, _z13]
                    have hne : sides ≠ [] := by
                      intro hnil; subst hnil; simp at hs
                    have h0 := hdeg_at 0 (by rw [← hL]; exact _z89 P.face P.root)
                    rw [pow_zero, Equiv.Perm.one_apply, _z105 hne] at h0
                    exact h0
                have hsame := _z120 hP.1 hd_deg
                have hprev : P.face⁻¹ ((P.face ^ (t + 1)) P.root) = (P.face ^ t) P.root := by
                  rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
                rw [hprev] at hsame
                exact hsame.symm
          refine ⟨⟨0, hs⟩, ?_⟩
          have hfin := hwalk_fwd (_z0 sides).length le_rfl (by omega)
          rw [← hL, _z13] at hfin
          simpa [bdyFace, bdyDart] using hfin
      ·
        have h2 : P.deg ((P.face ^ (m + 1)) P.root) = 2 := by
          rcases _z62 hP.1 ((P.face ^ (m + 1)) P.root) with h2 | h3'
          · exact h2
          · rw [hdeg] at h3'; exact absurd h3' h3
        have hsame := _z120 hP.1 h2
        have hprev : P.face⁻¹ ((P.face ^ (m + 1)) P.root) = (P.face ^ m) P.root := by
          rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
        rw [hprev] at hsame
        rw [hsame]
        exact ih m (by omega) (by omega)
lemma _z178 {P : PMap α} {sides : List ℕ}
    (hP : P.IsKPatch sides) (hs : 0 < sides.sum) :
    P.HasRimPent ↔ ∃ p : Fin sides.sum, (bdyFace P sides p).card = 5 := by
  constructor
  · rintro ⟨d, hd, F, hFin, hF5, hfd⟩
    obtain ⟨p, hp⟩ := _z154 hP hs hd
    have hFeq : F = porbit P.face (P.flip d) := by
      classical
      rw [inside, Finset.mem_erase] at hFin
      rcases Finset.mem_image.mp hFin.2 with ⟨x, _, rfl⟩
      exact _z6 (mem_porbit.mp hfd)
    exact ⟨p, by rw [← hp, ← hFeq, hF5]⟩
  · rintro ⟨p, hp5⟩
    exact ⟨bdyDart P sides p, _z63 P sides p,
      bdyFace P sides p, _z156 hP.1 p, hp5, _z11 P.face _⟩
end BaseProps
end PMap
lemma _z113 (word : List ℕ) :
    Equivalence (fun P Q : {M : MapData // IsPatch word M} => _z54 P.val Q.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P
    exact ⟨Equiv.refl _, fun _ => rfl, Or.inl ⟨fun _ => rfl, Equiv.Perm.SameCycle.rfl⟩⟩
  · rintro ⟨M, hM⟩ ⟨N, hN⟩ ⟨h, hf, hbranch⟩
    have hMflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
    have hNflip : ∀ d, N.flip (N.flip d) = d := fun d => (hN.1 d).1
    have hMflip_inv : M.flip⁻¹ = M.flip := by
      apply inv_eq_of_mul_eq_one_right; ext d; simp [Equiv.Perm.mul_apply, hMflip]
    have hfsym : ∀ d, h.symm (N.flip d) = M.flip (h.symm d) := by
      intro d; apply h.injective; rw [h.apply_symm_apply, hf, h.apply_symm_apply]
    refine ⟨h.symm, hfsym, ?_⟩
    rcases hbranch with ⟨ht, hsc⟩ | ⟨ht, hsc⟩
    · left
      have htsym : ∀ d, h.symm (N.turn d) = M.turn (h.symm d) := by
        intro d; apply h.injective; rw [h.apply_symm_apply, ht, h.apply_symm_apply]
      have hfc : ∀ d, h.symm (face N d) = face M (h.symm d) := by
        intro d; simp [face, Equiv.Perm.mul_apply, hfsym, htsym]
      refine ⟨htsym, ?_⟩
      have h1 := (_z23 h.symm (face N) (face M) hfc (h M.root) N.root).mp hsc
      simpa using h1.symm
    · right
      have htsym : ∀ d, h.symm (N.turn d) = M.turn.symm (h.symm d) := by
        intro d
        apply h.injective
        rw [h.apply_symm_apply]
        have := ht (M.turn.symm (h.symm d))
        simpa using (N.turn.symm.injective (by simpa [Equiv.Perm.coe_inv] using this.symm)).symm
      have hfc_rev : ∀ d, M.flip (h.symm (face N d)) = (face M)⁻¹ (M.flip (h.symm d)) := by
        intro d
        change M.flip (h.symm (N.turn (N.flip d))) = (M.turn * M.flip)⁻¹ (M.flip (h.symm d))
        rw [htsym, hfsym, mul_inv_rev, hMflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      refine ⟨htsym, ?_⟩
      let e := h.symm.trans M.flip
      have hec : ∀ d, e (face N d) = (face M)⁻¹ (e d) := hfc_rev
      have h1 := (_z23 e (face N) (face M)⁻¹ hec (N.flip (h M.root)) N.root).mp hsc
      have heval : e (N.flip (h M.root)) = M.root := by
        simp [e, hfsym, hMflip]
      rw [heval, Equiv.Perm.sameCycle_inv] at h1
      exact h1.symm
  · rintro ⟨M, hM⟩ ⟨N, hN⟩ ⟨K, hK⟩ ⟨h1, hf1, hb1⟩ ⟨h2, hf2, hb2⟩
    have hKflip : ∀ d, K.flip (K.flip d) = d := fun d => (hK.1 d).1
    have hKflip_inv : K.flip⁻¹ = K.flip := by
      apply inv_eq_of_mul_eq_one_right; ext d; simp [Equiv.Perm.mul_apply, hKflip]
    refine ⟨h1.trans h2, fun d => by simp [hf1, hf2], ?_⟩
    rcases hb1 with ⟨ht1, hsc1⟩ | ⟨ht1, hsc1⟩ <;> rcases hb2 with ⟨ht2, hsc2⟩ | ⟨ht2, hsc2⟩
    · left
      refine ⟨fun d => by simp [ht1, ht2], ?_⟩
      have hfc2 : ∀ d, h2 (face N d) = face K (h2 d) := by
        intro d; simp [face, Equiv.Perm.mul_apply, hf2, ht2]
      have h1' := (_z23 h2 (face N) (face K) hfc2 (h1 M.root) N.root).mp hsc1
      exact h1'.trans hsc2
    · right
      refine ⟨fun d => by simp [ht1, ht2], ?_⟩
      let e := h2.trans K.flip
      have hec : ∀ d, e (face N d) = (face K)⁻¹ (e d) := by
        intro d
        change K.flip (h2 (N.turn (N.flip d))) = (K.turn * K.flip)⁻¹ (K.flip (h2 d))
        rw [ht2, hf2, mul_inv_rev, hKflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      have h1' := (_z23 e (face N) (face K)⁻¹ hec (h1 M.root) N.root).mp hsc1
      rw [Equiv.Perm.sameCycle_inv] at h1'
      exact h1'.trans hsc2
    · right
      refine ⟨fun d => ?_, ?_⟩
      · simp only [Equiv.trans_apply, ht1]
        have := _z201 h2 N.turn K.turn ht2 (h1 d)
        simpa [Equiv.Perm.coe_inv] using this
      · have hfc2 : ∀ d, h2 (face N d) = face K (h2 d) := by
          intro d; simp [face, Equiv.Perm.mul_apply, hf2, ht2]
        have h1' := (_z23 h2 (face N) (face K) hfc2 (N.flip (h1 M.root)) N.root).mp hsc1
        rw [hf2] at h1'
        exact h1'.trans hsc2
    · left
      refine ⟨fun d => ?_, ?_⟩
      · simp only [Equiv.trans_apply, ht1]
        have hinv : ∀ x, h2 (N.turn.symm x) = K.turn (h2 x) := by
          intro x
          have hx := ht2 (N.turn.symm x)
          have := congrArg K.turn hx
          simpa using this.symm
        exact hinv (h1 d)
      · let e := h2.trans K.flip
        have hec : ∀ d, e (face N d) = (face K)⁻¹ (e d) := by
          intro d
          change K.flip (h2 (N.turn (N.flip d))) = (K.turn * K.flip)⁻¹ (K.flip (h2 d))
          rw [ht2, hf2, mul_inv_rev, hKflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
        have h1' := (_z23 e (face N) (face K)⁻¹ hec (N.flip (h1 M.root)) N.root).mp hsc1
        rw [Equiv.Perm.sameCycle_inv] at h1'
        have heval : e (N.flip (h1 M.root)) = h2 (h1 M.root) := by
          simp [e, hf2, hKflip]
        rw [heval] at h1'
        exact h1'.trans hsc2
def IsKPatch (sides : List ℕ) (M : MapData) : Prop :=
  (PMap.toPMap M).IsKPatch sides
def _z9 (sides : List ℕ) : Setoid {M : MapData // IsKPatch sides M} where
  r P Q := MarkedIso P.val Q.val
  iseqv :=
    ⟨fun P => (PMap._z41 P.val P.val).mp (PMap.iso_refl (PMap.toPMap P.val)),
     fun {P Q} h => (PMap._z41 Q.val P.val).mp (PMap.iso_symm ((PMap._z41 P.val Q.val).mpr h)),
     fun {P Q R} h1 h2 => (PMap._z41 P.val R.val).mp
       (PMap.iso_trans ((PMap._z41 P.val Q.val).mpr h1)
         ((PMap._z41 Q.val R.val).mpr h2))⟩
def _z18 (sides : List ℕ) : Type :=
  Quotient (_z9 sides)
def _z66 {sides : List ℕ} (x : _z18 sides) : Prop :=
  Quotient.liftOn x (fun P => HasRimPent P.val) (fun P Q hPQ => propext
    ⟨fun h => (PMap._z29 Q.val).mp
       (PMap._z145 ((PMap._z41 P.val Q.val).mpr hPQ)
         ((PMap._z29 P.val).mpr h)),
     fun h => (PMap._z29 P.val).mp
       (PMap._z145 (PMap.iso_symm ((PMap._z41 P.val Q.val).mpr hPQ))
         ((PMap._z29 Q.val).mpr h))⟩)
lemma rtg_symm {α : Type*} {R : α → α → Prop} (hsym : ∀ {x y}, R x y → R y x) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsym hstep)).trans ih
end NanoPatch
namespace NanoPatch
def _z14 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, p =>
    if p = 0 then 0 :: a :: rest
    else if p < a then p :: (a - p) :: rest
    else a :: _z14 rest (p - a)
def _z56 {s t : List ℕ} (h : s = t) : _z18 s ≃ _z18 t :=
  Equiv.cast (congrArg _z18 h)
lemma PMap.iso_bdyFace_card {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : PMap α} {Q : PMap β} (hiso : P.Iso Q) (sides : List ℕ) (p : Fin sides.sum) :
    (PMap.bdyFace P sides p).card = (PMap.bdyFace Q sides p).card := by
  rcases hiso with ⟨e, hf, ht, hr⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := PMap._z71 hf ht
  have hbd : e (PMap.bdyDart P sides p) = PMap.bdyDart Q sides p := by
    unfold PMap.bdyDart
    split
    · exact hr
    · rw [_z30 e P.face Q.face hfc _ P.root, hr]
  unfold PMap.bdyFace
  rw [← hbd, ← hf]
  exact _z64 e P.face Q.face hfc _
lemma PMap.iso_inside_card {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {P : PMap α} {Q : PMap β} (hiso : P.Iso Q) :
    P.inside.card = Q.inside.card := by
  rcases hiso with ⟨e, hf, ht, _⟩
  have hfc : ∀ d, e (P.face d) = Q.face (e d) := PMap._z71 hf ht
  classical
  simp only [PMap.inside, PMap.outside, Finset.card_erase_of_mem (_z21 _ _)]
  rw [_z94 e P.face Q.face hfc]
def _z58 {sides : List ℕ} (x : _z18 sides) (p : Fin sides.sum) : Prop :=
  Quotient.liftOn x (fun P => (PMap.bdyFace (PMap.toPMap P.val) sides p).card = 5)
    (fun P Q hPQ => propext (by
      have hcard := PMap.iso_bdyFace_card ((PMap._z41 P.val Q.val).mpr hPQ) sides p
      rw [hcard]))
noncomputable def _z296 {sides : List ℕ} (x : _z18 sides) : ℕ :=
  Quotient.liftOn x (fun P => (inside P.val).card)
    (fun P Q hPQ => by
      have hcard := PMap.iso_inside_card ((PMap._z41 P.val Q.val).mpr hPQ)
      simpa only [PMap._z227] using hcard)
lemma _z28 (sides : List ℕ) (p : ℕ) (hp : p < sides.sum) :
    (_z14 sides p).sum = sides.sum := by
  induction sides generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    simp only [_z14]
    split_ifs with h0 hlt
    · simp
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons] at hp ⊢
      rw [ih (p - a) (by omega)]
structure StageB2Ops : Prop where
  deg2_neighbors_not_adj :
    ∀ {α : Type} [Fintype α] [DecidableEq α] (P : PMap α) (hP : P.IsBasePatch)
      (hL4 : 4 ≤ P.outside.card) (w : α), w ∈ P.outside → P.deg w = 2 →
      ¬ ∃ e : α, P.turn.SameCycle e (P.flip w) ∧ P.turn.SameCycle (P.flip e) (P.flip (P.turn w))
namespace PMap
section WeakPatch
variable {α : Type*} [Fintype α] [DecidableEq α]
def IsWeakPatch (P : PMap α) : Prop :=
  (∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) ∧
  (∀ d, ¬ P.turn.SameCycle d (P.flip d)) ∧
  (∀ d e, P.turn.SameCycle d e → P.turn.SameCycle (P.flip d) (P.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen P.adj d e) ∧
  (porbits P.turn).card + (porbits P.face).card = Fintype.card α / 2 + 2 ∧
  (∀ d e, P.face.SameCycle d e → P.turn.SameCycle d e → d = e) ∧
  (∀ d, P.deg d = 3 ∨ (P.deg d = 2 ∧ ∃ e ∈ P.outside, P.turn.SameCycle d e)) ∧
  (∀ F ∈ P.inside, F.card = 5 ∨ F.card = 6)
def HasNoAdjThrees (P : PMap α) : Prop :=
  ∀ d ∈ P.outside, P.deg d = 3 → P.deg (P.face d) = 2
lemma _z202 {P : PMap α} (hP : P.IsBasePatch) : P.IsWeakPatch :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
   hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2⟩
lemma _z130 {P : PMap α} (hP : P.IsWeakPatch) (d : α) : P.flip (P.flip d) = d :=
  (hP.1 d).1
lemma w_flip_ne {P : PMap α} (hP : P.IsWeakPatch) (d : α) : P.flip d ≠ d :=
  (hP.1 d).2
lemma _z314 {P : PMap α} (hP : P.IsWeakPatch) : P.flip⁻¹ = P.flip := by
  apply inv_eq_of_mul_eq_one_right
  ext d
  simp [Equiv.Perm.mul_apply, _z130 hP]
lemma _z268 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    P.face⁻¹ d = P.flip (P.turn⁻¹ d) := by
  change (P.turn * P.flip)⁻¹ d = P.flip (P.turn⁻¹ d)
  rw [mul_inv_rev, _z314 hP, Equiv.Perm.mul_apply]
lemma _z60 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    P.flip (P.face⁻¹ d) = P.turn⁻¹ d := by
  rw [_z268 hP, _z130 hP]
lemma _z312 {β : Type*} (f : Equiv.Perm β) (k : ℤ) (x : β) :
    f ((f ^ k) x) = (f ^ (k + 1)) x := by
  rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
lemma _z321 {β : Type*} (f : Equiv.Perm β) (k : ℤ) (x : β) :
    f⁻¹ ((f ^ k) x) = (f ^ (k - 1)) x := by
  rw [← zpow_neg_one, ← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; omega
lemma _z313 {β : Type*} (f : Equiv.Perm β) (n : ℕ) (x : β) :
    f⁻¹ ((f ^ (n + 1)) x) = (f ^ n) x := by
  rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, f.symm_apply_apply]
lemma _z274 {β : Type*} (f : Equiv.Perm β) (x : β) :
    f⁻¹ (f⁻¹ x) = (f ^ (-2 : ℤ)) x := by
  have h : f⁻¹ * f⁻¹ = f ^ (-2 : ℤ) := by
    calc f⁻¹ * f⁻¹ = f ^ (-1 : ℤ) * f ^ (-1 : ℤ) := by rw [zpow_neg_one]
      _ = f ^ ((-1 : ℤ) + (-1 : ℤ)) := (zpow_add f (-1) (-1)).symm
      _ = f ^ (-2 : ℤ) := rfl
  rw [← Equiv.Perm.mul_apply, h]
lemma _z267 {β : Type*} [Fintype β] [DecidableEq β]
    (r : Equiv.Perm β) (u : β) (i j : ℤ) :
    (r ^ i) u = (r ^ j) u ↔ ((porbit r u).card : ℤ) ∣ j - i := by
  have hshift : (r ^ i) u = (r ^ j) u ↔ (r ^ (j - i)) u = u := by
    constructor
    · intro h
      have h' := congrArg (r ^ (-i)) h
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at h'
      have h1 : -i + i = 0 := by omega
      have h2 : -i + j = j - i := by omega
      rw [h1, h2, zpow_zero, Equiv.Perm.one_apply] at h'
      exact h'.symm
    · intro h
      have h' := congrArg (r ^ i) h
      rw [← Equiv.Perm.mul_apply, ← zpow_add, show i + (j - i) = j by omega] at h'
      exact h'.symm
  rw [hshift]
  cases hk : j - i with
  | ofNat m =>
    change (r ^ (m : ℤ)) u = u ↔ ((porbit r u).card : ℤ) ∣ (m : ℤ)
    rw [zpow_natCast, _z40, Int.natCast_dvd_natCast]
  | negSucc m =>
    have hns : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hns, zpow_neg, zpow_natCast, dvd_neg, Int.natCast_dvd_natCast, ← _z40]
    constructor
    · intro h
      have h' := congrArg (r ^ (m + 1)) h
      rw [Equiv.Perm.coe_inv, (r ^ (m + 1)).apply_symm_apply] at h'
      exact h'.symm
    · intro h
      have h' := congrArg (fun x => (r ^ (m + 1))⁻¹ x) h
      rw [Equiv.Perm.coe_inv, (r ^ (m + 1)).symm_apply_apply] at h'
      exact h'.symm
lemma _z128 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    P.face (P.flip d) = P.turn d := by
  rw [_z65, _z130 hP]
lemma w_deg_eq {P : PMap α} (hP : P.IsWeakPatch) (d : α) : P.deg d = 2 ∨ P.deg d = 3 := by
  rcases hP.2.2.2.2.2.2.1 d with h3 | ⟨h2, _⟩
  · exact Or.inr h3
  · exact Or.inl h2
lemma _z175 {P : PMap α} (hP : P.IsWeakPatch) (d : α) : P.turn d ≠ d := by
  intro hfix
  have h1 : (porbit P.turn d).card = 1 := by
    have heq : porbit P.turn d = {d} := by
      ext x
      simp only [mem_porbit, Finset.mem_singleton]
      exact ⟨fun hx => (hx.eq_of_left hfix).symm, fun hx => hx ▸ Equiv.Perm.SameCycle.rfl⟩
    rw [heq, Finset.card_singleton]
  rcases w_deg_eq hP d with h2 | h3
  · rw [deg] at h2; omega
  · rw [deg] at h3; omega
lemma _z226 {P : PMap α} (hP : P.IsWeakPatch) (d : α) :
    ¬ P.face.SameCycle d (P.flip d) := by
  intro h
  have hf : P.face.SameCycle (P.face d) (P.flip d) := by simpa using h
  have ht : P.turn.SameCycle (P.face d) (P.flip d) := by
    rw [_z65]
    exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  have heq : P.face d = P.flip d := hP.2.2.2.2.2.1 _ _ hf ht
  exact _z175 hP (P.flip d) heq
lemma _z205 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (hd : d ∈ P.outside) :
    porbit P.face (P.flip d) ∈ P.inside := by
  rw [inside, Finset.mem_erase]
  refine ⟨?_, _z21 P.face (P.flip d)⟩
  intro heq
  have h1 : P.face.SameCycle (P.flip d) P.root := porbit_eq_iff.mp heq
  have h2 : P.face.SameCycle P.root d := mem_porbit.mp hd
  exact _z226 hP d (h2.symm.trans h1.symm)
lemma _z293 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (hd : d ∈ P.outside) :
    P.flip d ∉ P.outside := by
  intro hfd
  exact _z226 hP d ((mem_porbit.mp hd).symm.trans (mem_porbit.mp hfd))
lemma _z159 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (h2 : P.deg d = 2) :
    P.face (P.flip d) = P.flip (P.face⁻¹ d) := by
  rw [_z128 hP, _z60 hP, _z59 h2]
lemma _z289 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (h2 : P.deg d = 2) :
    porbit P.face (P.flip d) = porbit P.face (P.flip (P.face⁻¹ d)) := by
  rw [← _z159 hP h2, _z46]
lemma _z137 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (h2 : P.deg d = 2) :
    porbit P.turn d = {d, P.turn d} := by
  have hsub : {d, P.turn d} ⊆ porbit P.turn d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact _z11 P.turn x
    · rw [mem_porbit]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair (_z175 hP d).symm]
  exact le_of_eq h2
lemma _z121 {P : PMap α} (hP : P.IsWeakPatch) {d : α} (h3 : P.deg d = 3) :
    porbit P.turn d = {d, P.turn d, P.turn⁻¹ d} := by
  have hne1 : d ≠ P.turn d := (_z175 hP d).symm
  have hne2 : d ≠ P.turn⁻¹ d := by
    intro h
    have := congrArg P.turn h
    rw [Equiv.Perm.coe_inv, P.turn.apply_symm_apply] at this
    exact _z175 hP d this
  have hne3 : P.turn d ≠ P.turn⁻¹ d := by
    intro h
    have hsq : P.turn (P.turn d) = d := by
      have := congrArg P.turn h
      simpa [Equiv.Perm.coe_inv] using this
    have hdvd : (porbit P.turn d).card ∣ 2 := by
      rw [← _z40]
      simpa [sq, Equiv.Perm.mul_apply] using hsq
    rw [show (porbit P.turn d).card = 3 from h3] at hdvd
    omega
  have hsub : {d, P.turn d, P.turn⁻¹ d} ⊆ porbit P.turn d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact _z11 P.turn x
    · rw [mem_porbit]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    · rw [mem_porbit, Equiv.Perm.coe_inv]
      exact Equiv.Perm.sameCycle_symm_apply_right.mpr Equiv.Perm.SameCycle.rfl
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hc : ({d, P.turn d, P.turn⁻¹ d} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, or_self, not_false_eq_true]),
        Finset.card_pair hne3]
  rw [hc]; exact le_of_eq h3
lemma _z150 {P : PMap α} {d : α} (hd : d ∈ P.outside) :
    P.face d ∈ P.outside := by
  simp only [outside, mem_porbit] at hd ⊢
  exact Equiv.Perm.sameCycle_apply_right.mpr hd
lemma _z77 {P : PMap α} {d : α} (hd : d ∈ P.outside) :
    P.face⁻¹ d ∈ P.outside := by
  simp only [outside, mem_porbit] at hd ⊢
  simpa [Equiv.Perm.coe_inv] using hd
lemma _z294 {P : PMap α} {d : α} (hd : d ∈ P.outside) (k : ℕ) :
    (P.face ^ k) d ∈ P.outside := by
  simp only [outside, mem_porbit] at hd ⊢
  exact hd.trans (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
lemma _z290 {P : PMap α} {d : α} (hd : d ∈ P.outside) (k : ℤ) :
    (P.face ^ k) d ∈ P.outside := by
  simp only [outside, mem_porbit] at hd ⊢
  exact hd.trans (Equiv.Perm.sameCycle_zpow_right.mpr Equiv.Perm.SameCycle.rfl)
lemma _z281 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides) :
    P.HasNoAdjThrees := by
  have hL : (porbit P.face P.root).card = (_z0 sides).length := by
    have := congrArg List.length hP.2
    simpa [bdyWord, outside] using this
  have hne : sides ≠ [] := by
    intro hnil
    subst hnil
    have hpos := _z89 P.face P.root
    simp only [_z0, List.map_nil, List.flatten_nil, List.length_nil] at hL
    omega
  have hdeg_at : ∀ m (hm : m < (_z0 sides).length),
      P.deg ((P.face ^ m) P.root) = (_z0 sides)[m] := by
    intro m hm
    have hget := congrArg (fun l => l[m]?) hP.2
    rw [List.getElem?_eq_getElem hm] at hget
    have hm' : m < P.outside.card := by change m < (porbit P.face P.root).card; omega
    simp only [bdyWord, List.getElem?_map, List.getElem?_range hm', Option.map_some] at hget
    exact Option.some.inj hget
  intro d hd h3
  obtain ⟨j, hj, rfl⟩ := _z22 P.face (mem_porbit.mp hd)
  have hjw : j < (_z0 sides).length := by omega
  have hw3 : (_z0 sides)[j] = 3 := by rw [← hdeg_at j hjw]; exact h3
  have hw2 := _z194 sides hne j hjw hw3
  have hnext : P.face ((P.face ^ j) P.root) =
      (P.face ^ ((j + 1) % (_z0 sides).length)) P.root := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    rw [_z8, hL]
    exact (Nat.mod_modEq (j + 1) _).symm
  rw [hnext, hdeg_at _ (Nat.mod_lt _ (by omega))]
  exact hw2
lemma _z291 {P : PMap α} (hP : P.IsWeakPatch) (hno3 : P.HasNoAdjThrees)
    {d : α} (hd : d ∈ P.outside) (h3 : P.deg d = 3) : P.deg (P.face⁻¹ d) = 2 := by
  rcases w_deg_eq hP (P.face⁻¹ d) with h2 | h3'
  · exact h2
  · have h := hno3 (P.face⁻¹ d) (_z77 hd) h3'
    rw [Equiv.Perm.coe_inv, P.face.apply_symm_apply] at h
    omega
theorem _z213 {P : PMap α} (hP : P.IsWeakPatch)
    (hL4 : 4 ≤ P.outside.card) {w : α} (hw : w ∈ P.outside) (hw2 : P.deg w = 2) :
    ¬ ∃ e : α, P.turn.SameCycle e (P.flip w) ∧ P.turn.SameCycle (P.flip e) (P.flip (P.turn w)) := by
  rintro ⟨e, he1, he2⟩
  have htw : P.turn w = P.flip (P.face⁻¹ w) := by
    rw [← _z59 hw2, _z60 hP]
  have hftw : P.flip (P.turn w) = P.face⁻¹ w := by rw [htw, _z130 hP]
  rw [hftw] at he2
  have hfw_sc : P.turn.SameCycle (P.flip w) (P.face w) := by
    rw [_z65]
    exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
  have he_fw : P.turn.SameCycle e (P.face w) := he1.trans hfw_sc
  have hfw_out : P.face w ∈ P.outside := _z150 hw
  have hpiw_out : P.face⁻¹ w ∈ P.outside := _z77 hw
  by_cases he_out : e ∈ P.outside
  · have heq : e = P.face w :=
      hP.2.2.2.2.2.1 e (P.face w) ((mem_porbit.mp he_out).symm.trans (mem_porbit.mp hfw_out)) he_fw
    subst heq
    have hfe_out : P.face (P.face w) ∈ P.outside := _z150 hfw_out
    have hfe_sc : P.turn.SameCycle (P.face (P.face w)) (P.face⁻¹ w) := by
      have h1 : P.turn.SameCycle (P.face (P.face w)) (P.flip (P.face w)) := by
        rw [_z65]; exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
      exact h1.trans he2
    have hcyc : P.face (P.face w) = P.face⁻¹ w :=
      hP.2.2.2.2.2.1 _ _ ((mem_porbit.mp hfe_out).symm.trans (mem_porbit.mp hpiw_out)) hfe_sc
    have h3 : (P.face ^ 3) w = w := by
      have := congrArg P.face hcyc
      simpa [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv] using this
    have hdvd : (porbit P.face w).card ∣ 3 := (_z40 P.face w).mp h3
    have hle := Nat.le_of_dvd (by decide) hdvd
    rw [_z6 (mem_porbit.mp hw).symm] at hle
    change P.outside.card ≤ 3 at hle
    omega
  · by_cases hfe_out : P.flip e ∈ P.outside
    · have heq : P.flip e = P.face⁻¹ w :=
        hP.2.2.2.2.2.1 _ _ ((mem_porbit.mp hfe_out).symm.trans (mem_porbit.mp hpiw_out)) he2
      have hffe_out : P.face (P.flip e) ∈ P.outside := _z150 hfe_out
      rw [heq, Equiv.Perm.coe_inv, P.face.apply_symm_apply] at hffe_out
      have hsc_w : P.turn.SameCycle w (P.face w) := by
        have h1 : P.turn.SameCycle w e := by
          have : P.face (P.flip e) = P.turn e := _z128 hP e
          rw [heq, Equiv.Perm.coe_inv, P.face.apply_symm_apply] at this
          rw [this]
          exact Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
        exact h1.trans he_fw
      have hfix : w = P.face w :=
        hP.2.2.2.2.2.1 _ _ ((mem_porbit.mp hw).symm.trans (mem_porbit.mp hfw_out)) hsc_w
      have hdvd : (porbit P.face w).card ∣ 1 := by
        rw [← _z40]; simpa using hfix.symm
      have hle := Nat.le_of_dvd (by decide) hdvd
      rw [_z6 (mem_porbit.mp hw).symm] at hle
      change P.outside.card ≤ 1 at hle
      omega
    ·
      have hfw_deg3 : P.deg (P.face w) = 3 := by
        rcases w_deg_eq hP (P.face w) with h2 | h3
        · have hmem : e ∈ porbit P.turn (P.face w) := mem_porbit.mpr he_fw.symm
          rw [_z137 hP h2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | heq
          · exact absurd hfw_out he_out
          · have hfw_inv : P.turn (P.face w) = P.flip w := by
              rw [← _z59 h2, ← _z60 hP,
                  Equiv.Perm.coe_inv, P.face.symm_apply_apply]
            rw [hfw_inv] at heq
            have : P.flip e = w := by rw [heq, _z130 hP]
            exact absurd (this ▸ hw) hfe_out
        · exact h3
      have hpiw_deg3 : P.deg (P.face⁻¹ w) = 3 := by
        rcases w_deg_eq hP (P.face⁻¹ w) with h2 | h3
        · have hmem : P.flip e ∈ porbit P.turn (P.face⁻¹ w) := mem_porbit.mpr he2.symm
          rw [_z137 hP h2, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h1
          · exact absurd (h1 ▸ hpiw_out) hfe_out
          · have : P.turn (P.face⁻¹ w) = P.flip (P.face⁻¹ (P.face⁻¹ w)) := by
              rw [← _z59 h2, _z60 hP]
            rw [this] at h1
            have : e = P.face⁻¹ (P.face⁻¹ w) := by
              have := congrArg P.flip h1
              simpa [_z130 hP] using this
            exact absurd (this ▸ _z77 hpiw_out) he_out
        · exact h3
      have he_eq : e = P.turn (P.face w) := by
        have hmem : e ∈ porbit P.turn (P.face w) := mem_porbit.mpr he_fw.symm
        rw [_z121 hP hfw_deg3, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
        rcases hmem with rfl | h1 | h1
        · exact absurd hfw_out he_out
        · exact h1
        · have hinv : P.turn⁻¹ (P.face w) = P.flip w := by
            rw [← _z60 hP, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
          rw [hinv] at h1
          have : P.flip e = w := by rw [h1, _z130 hP]
          exact absurd (this ▸ hw) hfe_out
      have hfe_eq : P.flip e = P.turn (P.face⁻¹ w) := by
        have hmem : P.flip e ∈ porbit P.turn (P.face⁻¹ w) := mem_porbit.mpr he2.symm
        rw [_z121 hP hpiw_deg3, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1
        · exact absurd (h1 ▸ hpiw_out) hfe_out
        · exact h1
        · rw [← _z60 hP] at h1
          have : e = P.face⁻¹ (P.face⁻¹ w) := by
            have := congrArg P.flip h1
            simpa [_z130 hP] using this
          exact absurd (this ▸ _z77 hpiw_out) he_out
      have h3cyc : (P.face ^ 3) (P.flip w) = P.flip w := by
        calc (P.face ^ 3) (P.flip w)
            = P.face (P.face (P.face (P.flip w))) := by
                simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          _ = P.face (P.face (P.flip (P.face⁻¹ w))) := by rw [_z159 hP hw2]
          _ = P.face (P.turn (P.face⁻¹ w)) := by rw [_z128 hP]
          _ = P.face (P.flip e) := by rw [hfe_eq]
          _ = P.turn e := _z128 hP e
          _ = P.turn (P.turn (P.face w)) := by rw [he_eq]
          _ = P.turn⁻¹ (P.face w) := (_z117 hfw_deg3).symm
          _ = P.flip w := by
                rw [← _z60 hP, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
      have hdvd : (porbit P.face (P.flip w)).card ∣ 3 := (_z40 P.face _).mp h3cyc
      have hle : (porbit P.face (P.flip w)).card ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      have hin : porbit P.face (P.flip w) ∈ P.inside := _z205 hP hw
      rcases hP.2.2.2.2.2.2.2 _ hin with h5 | h6 <;> omega
end WeakPatch
end PMap
private lemma _z49 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides) :
    P.outside.card = (_z0 sides).length := by
  simpa [PMap.bdyWord] using congrArg List.length hP.2
private lemma _z155 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (m : ℕ) (hm : m < (_z0 sides).length) :
    P.deg ((P.face ^ m) P.root) = (_z0 sides)[m] := by
  have hL := _z49 hP
  have hget := congrArg (fun l => l[m]?) hP.2
  rw [List.getElem?_eq_getElem hm] at hget
  have hm' : m < P.outside.card := by omega
  simp only [PMap.bdyWord, List.getElem?_map, List.getElem?_range hm', Option.map_some] at hget
  exact Option.some.inj hget
private lemma _z109 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} (hP : P.IsBasePatch) (d : α) :
    ∀ m : ℕ, (∀ t, 1 ≤ t → t ≤ m → P.deg ((P.face ^ t) d) = 2) →
      porbit P.face (P.flip ((P.face ^ m) d)) = porbit P.face (P.flip d)
  | 0, _ => by simp
  | m + 1, hdeg => by
    have hsame := PMap._z120 hP (hdeg (m + 1) (by omega) le_rfl)
    have hprev : P.face⁻¹ ((P.face ^ (m + 1)) d) = (P.face ^ m) d := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, P.face.symm_apply_apply]
    rw [hprev] at hsame
    exact hsame.trans (_z109 hP d m fun t h1 h2 => hdeg t h1 (by omega))
private lemma side_succ (a : ℕ) : side (a + 1) = side a ++ [2, 3] := by
  simp only [side, List.replicate_succ', List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.cons_append]
private lemma _z92 (a j : ℕ) (hj : j < (side a).length) :
    (side a)[j] = 3 ↔ j % 2 = 0 ∧ 2 ≤ j := by
  induction a generalizing j with
  | zero =>
    have hj0 : j = 0 := by simp [PMap._z19] at hj; omega
    subst hj0; simp [side]
  | succ a ih =>
    rw [PMap._z19] at hj
    by_cases hlt : j < (side a).length
    · have hget : (side (a + 1))[j]'(by rw [PMap._z19]; omega) = (side a)[j] := by
        simp only [side_succ]; exact List.getElem_append_left hlt
      rw [hget]; exact ih j hlt
    · rw [PMap._z19] at hlt
      have hget : (side (a + 1))[j]'(by rw [PMap._z19]; omega) =
          ([2, 3] : List ℕ)[j - (2 * a + 1)]'(by simp; omega) := by
        simp only [side_succ]
        rw [List.getElem_append_right (by rw [PMap._z19]; omega)]
        congr 1; rw [PMap._z19]
      rw [hget]
      have hcases : j = 2 * a + 1 ∨ j = 2 * a + 2 := by omega
      rcases hcases with rfl | rfl
      · have : 2 * a + 1 - (2 * a + 1) = 0 := by omega
        simp only [this, List.getElem_cons_zero]; omega
      · have : 2 * a + 2 - (2 * a + 1) = 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_cons_zero, true_iff]; omega
private lemma _z100 (sides : List ℕ) {x : ℕ}
    (hx : x ∈ _z0 sides) : x = 2 ∨ x = 3 := by
  simp only [_z0, List.mem_flatten, List.mem_map] at hx
  rcases hx with ⟨l, ⟨s, _, rfl⟩, hxl⟩
  exact PMap._z119 s hxl
private lemma mem_threePositions_iff (sides : List ℕ) (j : ℕ) :
    j ∈ PMap._z3 sides ↔
      ∃ hj : j < (_z0 sides).length, (_z0 sides)[j] = 3 := by
  simp only [PMap._z3, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hj, h3⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at h3
    exact ⟨hj, h3⟩
  · rintro ⟨hj, h3⟩
    refine ⟨hj, ?_⟩
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact h3
private lemma _z237 (sides : List ℕ) {i j : ℕ}
    (hi : i < (_z0 sides).length) (hj : j < (_z0 sides).length) :
    (_z0 sides)[i] = (_z0 sides)[j] ↔
      (i ∈ PMap._z3 sides ↔ j ∈ PMap._z3 sides) := by
  have hi23 := _z100 sides (List.getElem_mem hi)
  have hj23 := _z100 sides (List.getElem_mem hj)
  rw [mem_threePositions_iff, mem_threePositions_iff]
  constructor
  · intro heq; constructor <;> rintro ⟨_, h⟩
    · exact ⟨hj, heq ▸ h⟩
    · exact ⟨hi, heq.trans h⟩
  · intro hiff
    rcases hi23 with hi2 | hi3 <;> rcases hj23 with hj2 | hj3
    · rw [hi2, hj2]
    · exfalso; obtain ⟨_, h⟩ := hiff.mpr ⟨hj, hj3⟩; omega
    · exfalso; obtain ⟨_, h⟩ := hiff.mp ⟨hi, hi3⟩; omega
    · rw [hi3, hj3]
private lemma _z115 : PMap._z3 [] = [] := rfl
private lemma _z149 (a : ℕ) (rest : List ℕ) (j : ℕ) :
    j ∈ PMap._z3 (a :: rest) ↔
      (j % 2 = 0 ∧ 2 ≤ j ∧ j ≤ 2 * a) ∨
      (2 * a + 1 ≤ j ∧ j - (2 * a + 1) ∈ PMap._z3 rest) := by
  have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  rw [mem_threePositions_iff, mem_threePositions_iff]
  by_cases hlt : j < 2 * a + 1
  · constructor
    · rintro ⟨hj, h3⟩
      left
      have hget : (_z0 (a :: rest))[j] = (side a)[j]'(by rw [PMap._z19]; omega) := by
        simp only [hcat]; exact List.getElem_append_left (by rw [PMap._z19]; omega)
      rw [hget, _z92] at h3
      omega
    · rintro (⟨he, h2, hle⟩ | ⟨hge, _⟩)
      · refine ⟨by rw [hcat, List.length_append, PMap._z19]; omega, ?_⟩
        have hget : (_z0 (a :: rest))[j]'(by rw [hcat, List.length_append, PMap._z19]; omega) =
            (side a)[j]'(by rw [PMap._z19]; omega) := by
          simp only [hcat]; exact List.getElem_append_left (by rw [PMap._z19]; omega)
        rw [hget, _z92]; omega
      · omega
  · constructor
    · rintro ⟨hj, h3⟩
      right
      have hj' : j - (2 * a + 1) < (_z0 rest).length := by
        rw [hcat, List.length_append, PMap._z19] at hj; omega
      refine ⟨by omega, hj', ?_⟩
      have hget : (_z0 (a :: rest))[j] = (_z0 rest)[j - (2 * a + 1)] := by
        simp only [hcat]
        rw [List.getElem_append_right (by rw [PMap._z19]; omega)]
        congr 1; rw [PMap._z19]
      rw [← hget]; exact h3
    · rintro (⟨_, _, hle⟩ | ⟨hge, hj', h3⟩)
      · omega
      · refine ⟨by rw [hcat, List.length_append, PMap._z19]; omega, ?_⟩
        have hget : (_z0 (a :: rest))[j]'(by rw [hcat, List.length_append, PMap._z19]; omega) =
            (_z0 rest)[j - (2 * a + 1)] := by
          simp only [hcat]
          rw [List.getElem_append_right (by rw [PMap._z19]; omega)]
          congr 1; rw [PMap._z19]
        rw [hget]; exact h3
private lemma _z216 {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) (hp : p.val = 0) :
    PMap.bdyDart P sides p = P.root := by
  unfold PMap.bdyDart
  split
  · rfl
  · omega
private lemma _z217 {α : Type*} [Fintype α] [DecidableEq α]
    (P : PMap α) (sides : List ℕ) (p : Fin sides.sum) (k : ℕ) (hp : p.val = k + 1) :
    PMap.bdyDart P sides p =
      (P.face ^ ((PMap._z3 sides)[k]'(by rw [PMap._z2]; have := p.isLt; omega))) P.root := by
  unfold PMap.bdyDart
  split
  · omega
  · rename_i k' hk'
    have hkk : k' = k := by omega
    subst hkk; rfl
private lemma _z47 (a : ℕ) (rest : List ℕ) :
    PMap._z3 (a :: rest) =
      ((List.range a).map fun i => 2 * i + 2) ++
        (PMap._z3 rest).map (· + (2 * a + 1)) := by
  have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
  have hlen : (_z0 (a :: rest)).length =
      (2 * a + 1) + (_z0 rest).length := by
    rw [hcat, List.length_append, hsa]
  unfold PMap._z3
  rw [hlen, List.range_add, List.filter_append]
  congr 1
  · have hleft : ∀ j ∈ List.range (2 * a + 1),
        ((_z0 (a :: rest))[j]?.getD 0 == 3) =
          ((side a)[j]?.getD 0 == 3) := by
      intro j hj; rw [List.mem_range] at hj
      rw [hcat, List.getElem?_append_left (by omega)]
    rw [List.filter_congr fun j hj => hleft j hj]
    clear hleft hcat hlen hsa
    induction a with
    | zero => simp [side]
    | succ a ih =>
      have hrange : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by omega
      conv_rhs => rw [List.range_succ, List.map_append]
      rw [hrange, List.range_add, List.filter_append]
      congr 1
      · refine (List.filter_congr fun j hj => ?_).trans ih
        rw [List.mem_range] at hj
        rw [side_succ, List.getElem?_append_left (by rw [PMap._z19]; omega)]
      · have hr2 : List.range 2 = [0, 1] := rfl
        rw [hr2]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, add_zero]
        have h0 : (side (a + 1))[2 * a + 1]? = some 2 := by
          rw [side_succ, List.getElem?_append_right (by rw [PMap._z19])]
          rw [PMap._z19, show 2 * a + 1 - (2 * a + 1) = 0 by omega]; rfl
        have h1 : (side (a + 1))[2 * a + 1 + 1]? = some 3 := by
          rw [side_succ, List.getElem?_append_right (by rw [PMap._z19]; omega)]
          rw [PMap._z19, show 2 * a + 1 + 1 - (2 * a + 1) = 1 by omega]; rfl
        rw [h0, h1]; simp
  · rw [List.filter_map]
    have hcomp : ((fun j => (_z0 (a :: rest))[j]?.getD 0 == 3) ∘ (2 * a + 1 + ·)) =
        (fun j => (_z0 rest)[j]?.getD 0 == 3) := by
      funext j
      simp only [Function.comp_apply, hcat]
      rw [List.getElem?_append_right (by omega), hsa, show 2 * a + 1 + j - (2 * a + 1) = j by omega]
    rw [hcomp]
    refine List.map_congr_left fun x _ => ?_; omega
private lemma _z238 (s1 s2 : List ℕ) :
    PMap._z3 (s1 ++ s2) =
      PMap._z3 s1 ++ (PMap._z3 s2).map (· + (_z0 s1).length) := by
  induction s1 with
  | nil => simp [_z115, _z0]
  | cons a t ih =>
    rw [List.cons_append, _z47, _z47, ih, List.append_assoc,
      List.map_append, List.map_map]
    congr 2
    have hlen : (_z0 (a :: t)).length = (2 * a + 1) + (_z0 t).length := by
      simp [_z0, PMap._z19]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hlen]; omega
private lemma _z35 {sides : List ℕ} (k : ℕ)
    (hk : k < (PMap._z3 sides).length) :
    (PMap._z3 sides)[k] < (_z0 sides).length :=
  ((mem_threePositions_iff sides _).mp (List.getElem_mem hk)).1
private lemma _z214 {sides : List ℕ} {j : ℕ}
    (hj : j < (_z0 sides).length) (hnot : j ∉ PMap._z3 sides) :
    (_z0 sides)[j] = 2 := by
  rcases _z100 sides (List.getElem_mem hj) with h2 | h3
  · exact h2
  · exact absurd ((mem_threePositions_iff sides j).mpr ⟨hj, h3⟩) hnot
private lemma _z95 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides) (hS : 0 < sides.sum)
    (j : ℕ) (hj : j < (_z0 sides).length) (p : Fin sides.sum)
    (hslot : (p.val = 0 ∧ (j < (PMap._z3 sides)[0]'(by rw [PMap._z2]; omega) ∨
        (PMap._z3 sides)[sides.sum - 1]'(by rw [PMap._z2]; omega) ≤ j)) ∨
      (∃ k : ℕ, ∃ hk : k + 1 < sides.sum, p.val = k + 1 ∧
        (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) ≤ j ∧
        j < (PMap._z3 sides)[k + 1]'(by rw [PMap._z2]; omega))) :
    porbit P.face (P.flip ((P.face ^ j) P.root)) = PMap.bdyFace P sides p := by
  have hL := _z49 hP
  have htp_len : (PMap._z3 sides).length = sides.sum := PMap._z2 sides
  have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 sides)
  have hnot_in : ∀ t, t < (_z0 sides).length →
      (∀ i (hi : i < sides.sum), (PMap._z3 sides)[i]'(by omega) ≠ t) →
      P.deg ((P.face ^ t) P.root) = 2 := by
    intro t ht hall
    rw [_z155 hP t ht]
    apply _z214 ht
    intro hmem
    rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
    exact hall i (by omega) rfl
  rcases hslot with ⟨hp0, hlt0 | hgeLast⟩ | ⟨k, hk, hpk, hle, hlt⟩
  · have hbd : PMap.bdyDart P sides p = P.root := _z216 P sides p hp0
    unfold PMap.bdyFace; rw [hbd]
    exact _z109 hP.1 P.root j fun t h1 h2 =>
      hnot_in t (by omega) fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · omega
        · have := hsorted 0 i (by omega) (by omega) hipos; omega
  · have hbd : PMap.bdyDart P sides p = P.root := _z216 P sides p hp0
    unfold PMap.bdyFace; rw [hbd]
    set m := (_z0 sides).length - j
    have hcard : (porbit P.face P.root).card = (_z0 sides).length := hL
    have hpow_end : (P.face ^ m) ((P.face ^ j) P.root) = P.root := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show m + j = (porbit P.face P.root).card by omega, _z13]
    have hrun := _z109 hP.1 ((P.face ^ j) P.root) m fun t h1 h2 => by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      by_cases hlast : t = m
      · rw [show t + j = (porbit P.face P.root).card by omega, _z13]
        have hzero : P.deg ((P.face ^ 0) P.root) = (_z0 sides)[0]'(by omega) :=
          _z155 hP 0 (by omega)
        simp only [pow_zero, Equiv.Perm.one_apply] at hzero
        rw [hzero]
        cases sides with
        | nil => simp at hS
        | cons a rest => simp [_z0, side]
      · refine hnot_in (t + j) (by omega) fun i hi => ?_
        by_cases hltL : i < sides.sum - 1
        · have := hsorted i (sides.sum - 1) (by omega) (by omega) hltL; omega
        · have hi_eq : i = sides.sum - 1 := by omega
          subst hi_eq; omega
    rw [hpow_end] at hrun; exact hrun.symm
  · have hbd : PMap.bdyDart P sides p =
        (P.face ^ ((PMap._z3 sides)[k]'(by omega))) P.root := _z217 P sides p k hpk
    unfold PMap.bdyFace; rw [hbd]
    set tk := (PMap._z3 sides)[k]'(by omega)
    set m := j - tk
    have hpow_j : (P.face ^ j) P.root = (P.face ^ m) ((P.face ^ tk) P.root) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show m + tk = j by omega]
    rw [hpow_j]
    exact _z109 hP.1 ((P.face ^ tk) P.root) m fun t h1 h2 => by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      refine hnot_in (t + tk) (by omega) fun i hi => ?_
      by_cases hle_k : i ≤ k
      · rcases eq_or_lt_of_le hle_k with rfl | hlt_k
        · omega
        · have := hsorted i k (by omega) (by omega) hlt_k; omega
      · have hge_k1 : k + 1 ≤ i := by omega
        rcases eq_or_lt_of_le hge_k1 with rfl | hgt_k1
        · omega
        · have := hsorted (k + 1) i (by omega) (by omega) hgt_k1; omega
abbrev rerootMap (k : ℕ) (M : MapData) : MapData :=
  { M with root := (face M ^ k) M.root }
lemma _z52 (k : ℕ) (M : MapData) :
    (PMap.toPMap (rerootMap k M)).outside = (PMap.toPMap M).outside := by
  change porbit (face M) ((face M ^ k) M.root) = porbit (face M) M.root
  exact _z6 (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
lemma _z69 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch) :
    (PMap.toPMap (rerootMap k M)).IsBasePatch := by
  have hout := _z52 k M
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · intro d
    rcases h9 d with h3d | ⟨h2d, e, he, hsc⟩
    · exact Or.inl h3d
    · exact Or.inr ⟨h2d, e, hout.symm ▸ he, hsc⟩
  · intro F hF
    have hin : (PMap.toPMap (rerootMap k M)).inside = (PMap.toPMap M).inside := by
      simp only [PMap.inside, hout]; rfl
    exact h10 F (hin ▸ hF)
lemma _z208 (k : ℕ) (M : MapData) (i : ℕ)
    (hi : i < (PMap.toPMap M).outside.card) :
    (PMap.toPMap (rerootMap k M)).deg ((face M ^ i) (rerootMap k M).root) =
      (PMap.toPMap M).deg ((face M ^ ((k + i) % (PMap.toPMap M).outside.card)) M.root) := by
  change (PMap.toPMap M).deg ((face M ^ i) ((face M ^ k) M.root)) = _
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm i k]
  congr 1
  rw [_z8]
  exact (Nat.mod_modEq (k + i) _).symm
abbrev rotateMap (a : ℕ) (M : MapData) : MapData := rerootMap (2 * a + 1) M
abbrev rotateBackMap (a : ℕ) (rest : List ℕ) (M : MapData) : MapData :=
  rerootMap (_z0 rest).length M
private lemma _z17 {l1 l2 : List ℕ} (hl : l1 = l2) {i j : ℕ} (hij : i = j)
    (hi : i < l1.length) (hj : j < l2.length) : l1[i] = l2[j] := by
  subst hl hij; rfl
private lemma _z183 {M : MapData} {sides target : List ℕ}
    (hM : (PMap.toPMap M).IsKPatch sides) (k : ℕ)
    (hlen : target.length = (_z0 sides).length)
    (hget : ∀ i (hi : i < target.length),
      (_z0 sides)[(k + i) % (_z0 sides).length]'(Nat.mod_lt _ (by omega)) =
        target[i]) :
    (PMap.toPMap (rerootMap k M)).bdyWord (rerootMap k M).root = target := by
  have hL := _z49 hM
  have hout := _z52 k M
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp only [PMap.bdyWord, List.length_map, List.length_range]
    rw [hout, hL, ← hlen]
  · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
    have hiM : i < (PMap.toPMap M).outside.card := by omega
    change (PMap.toPMap (rerootMap k M)).deg ((face M ^ i) (rerootMap k M).root) = target[i]
    rw [_z208 k M i hiM, hL]
    change (PMap.toPMap M).deg (((PMap.toPMap M).face ^ ((k + i) % (_z0 sides).length))
      (PMap.toPMap M).root) = target[i]
    rw [_z155 hM _ (Nat.mod_lt _ (by omega))]
    exact hget i hi2
lemma _z36 (a : ℕ) (rest : List ℕ) (M : MapData)
    (hM : (PMap.toPMap M).IsKPatch (a :: rest)) :
    (PMap.toPMap (rotateMap a M)).IsKPatch (rest ++ [a]) := by
  refine ⟨_z69 (2 * a + 1) M hM.1, ?_⟩
  have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  have hcat2 : _z0 (rest ++ [a]) = _z0 rest ++ side a := by
    simp [_z0]
  have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
  have hlen : (_z0 (rest ++ [a])).length =
      (_z0 (a :: rest)).length := by
    rw [hcat1, hcat2, List.length_append, List.length_append, add_comm]
  refine _z183 hM (2 * a + 1) hlen fun i hi => ?_
  set rlen := (_z0 rest).length
  have hL1 : (_z0 (a :: rest)).length = 2 * a + 1 + rlen := by
    rw [hcat1, List.length_append, hsa]
  by_cases hir : i < rlen
  · have hmod : (2 * a + 1 + i) % (_z0 (a :: rest)).length = 2 * a + 1 + i :=
      Nat.mod_eq_of_lt (by omega)
    calc (_z0 (a :: rest))[(2 * a + 1 + i) % (_z0 (a :: rest)).length]'(Nat.mod_lt _ (by omega))
        = (side a ++ _z0 rest)[2 * a + 1 + i]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat1 hmod _ _
      _ = (_z0 rest)[i]'hir := by
            rw [List.getElem_append_right (by rw [hsa]; omega)]; congr 1; rw [hsa]; omega
      _ = (_z0 rest ++ side a)[i]'(by rw [List.length_append, hsa]; omega) :=
            (List.getElem_append_left hir).symm
      _ = (_z0 (rest ++ [a]))[i]'hi := _z17 hcat2.symm rfl _ _
  · have hmod : (2 * a + 1 + i) % (_z0 (a :: rest)).length = i - rlen := by
      have heq : 2 * a + 1 + i = (i - rlen) + (2 * a + 1 + rlen) := by omega
      rw [hL1, heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    calc (_z0 (a :: rest))[(2 * a + 1 + i) % (_z0 (a :: rest)).length]'(Nat.mod_lt _ (by omega))
        = (side a ++ _z0 rest)[i - rlen]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat1 hmod _ _
      _ = (side a)[i - rlen]'(by rw [hsa]; omega) := List.getElem_append_left (by rw [hsa]; omega)
      _ = (_z0 rest ++ side a)[i]'(by rw [List.length_append, hsa]; omega) :=
            (List.getElem_append_right (by omega)).symm
      _ = (_z0 (rest ++ [a]))[i]'hi := _z17 hcat2.symm rfl _ _
lemma _z230 (a : ℕ) (rest : List ℕ) (M : MapData)
    (hM : (PMap.toPMap M).IsKPatch (rest ++ [a])) :
    (PMap.toPMap (rotateBackMap a rest M)).IsKPatch (a :: rest) := by
  refine ⟨_z69 _ M hM.1, ?_⟩
  have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
    simp [_z0]
  have hcat2 : _z0 (rest ++ [a]) = _z0 rest ++ side a := by
    simp [_z0]
  have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
  set rlen := (_z0 rest).length
  have hlen : (_z0 (a :: rest)).length =
      (_z0 (rest ++ [a])).length := by
    rw [hcat1, hcat2, List.length_append, List.length_append, add_comm]
  refine _z183 hM rlen hlen fun i hi => ?_
  have hL2 : (_z0 (rest ++ [a])).length = rlen + (2 * a + 1) := by
    rw [hcat2, List.length_append, hsa]
  by_cases hia : i < 2 * a + 1
  · have hmod : (rlen + i) % (_z0 (rest ++ [a])).length = rlen + i :=
      Nat.mod_eq_of_lt (by omega)
    calc (_z0 (rest ++ [a]))[(rlen + i) % (_z0 (rest ++ [a])).length]'(Nat.mod_lt _ (by omega))
        = (_z0 rest ++ side a)[rlen + i]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat2 hmod _ _
      _ = (side a)[i]'(by rw [hsa]; omega) := by
            rw [List.getElem_append_right (by omega)]; congr 1; omega
      _ = (side a ++ _z0 rest)[i]'(by rw [List.length_append, hsa]; omega) :=
            (List.getElem_append_left (by rw [hsa]; omega)).symm
      _ = (_z0 (a :: rest))[i]'hi := _z17 hcat1.symm rfl _ _
  · have hmod : (rlen + i) % (_z0 (rest ++ [a])).length = i - (2 * a + 1) := by
      have heq : rlen + i = (i - (2 * a + 1)) + (rlen + (2 * a + 1)) := by omega
      rw [hL2, heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    calc (_z0 (rest ++ [a]))[(rlen + i) % (_z0 (rest ++ [a])).length]'(Nat.mod_lt _ (by omega))
        = (_z0 rest ++ side a)[i - (2 * a + 1)]'(by rw [List.length_append, hsa]; omega) :=
            _z17 hcat2 hmod _ _
      _ = (_z0 rest)[i - (2 * a + 1)]'(by omega) := List.getElem_append_left (by omega)
      _ = (side a ++ _z0 rest)[i]'(by rw [List.length_append, hsa]; omega) := by
            rw [List.getElem_append_right (by rw [hsa]; omega)]; congr 1; rw [hsa]
      _ = (_z0 (a :: rest))[i]'hi := _z17 hcat1.symm rfl _ _
lemma _z106 (k : ℕ) {M N : MapData} (hMN : MarkedIso M N) :
    MarkedIso (rerootMap k M) (rerootMap k N) := by
  rcases hMN with ⟨h, hf, ht, hr⟩
  have hfc : ∀ d, h (face M d) = face N (h d) := fun d => by simp [face, hf, ht]
  exact ⟨h, hf, ht, by change h ((face M ^ k) M.root) = (face N ^ k) N.root; rw [_z30 h _ _ hfc, hr]⟩
noncomputable def _z16 (a : ℕ) (rest : List ℕ) :
    _z18 (a :: rest) ≃ _z18 (rest ++ [a]) where
  toFun := Quotient.map (fun P => ⟨rotateMap a P.val, _z36 a rest P.val P.property⟩)
    (fun _ _ h => _z106 (2 * a + 1) h)
  invFun := Quotient.map
    (fun P => ⟨rotateBackMap a rest P.val, _z230 a rest P.val P.property⟩)
    (fun _ _ h => _z106 _ h)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
      change (face P.val ^ (_z0 rest).length) ((face P.val ^ (2 * a + 1)) P.val.root) = P.val.root
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hL : (_z0 rest).length + (2 * a + 1) = (PMap.toPMap P.val).outside.card := by
        rw [_z49 P.property]; simp [_z0, PMap._z19]; omega
      rw [hL]; exact _z13 (face P.val) P.val.root
  right_inv y := by
    induction y using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
      change (face P.val ^ (2 * a + 1)) ((face P.val ^ (_z0 rest).length) P.val.root) = P.val.root
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hL : (2 * a + 1) + (_z0 rest).length = (PMap.toPMap P.val).outside.card := by
        rw [_z49 P.property]; simp [_z0, PMap._z19]; omega
      rw [hL]; exact _z13 (face P.val) P.val.root
lemma _z219 (a : ℕ) (rest : List ℕ) (x : _z18 (a :: rest)) :
    _z66 (_z16 a rest x) ↔ _z66 x := by
  induction x using Quotient.inductionOn with
  | _ P =>
    change HasRimPent (rotateMap a P.val) ↔ HasRimPent P.val
    have hout : outside (rotateMap a P.val) = outside P.val := by
      unfold rotateMap; simpa only [PMap._z31] using _z52 (2 * a + 1) P.val
    have hin : inside (rotateMap a P.val) = inside P.val := by simp only [inside, hout]; rfl
    simp only [HasRimPent, hout, hin]
lemma _z311 (a : ℕ) (rest : List ℕ) (x : _z18 (a :: rest)) :
    _z296 (_z16 a rest x) = _z296 x := by
  induction x using Quotient.inductionOn with
  | _ P =>
    change (inside (rotateMap a P.val)).card = (inside P.val).card
    have hout : outside (rotateMap a P.val) = outside P.val := by
      unfold rotateMap; simpa only [PMap._z31] using _z52 (2 * a + 1) P.val
    simp only [inside, hout]; rfl
lemma _z207 (a : ℕ) (rest : List ℕ) (hsum : 0 < (a :: rest).sum)
    (x : _z18 (a :: rest)) (p : Fin (a :: rest).sum) :
    _z58 (_z16 a rest x)
      ⟨(p.val + (a :: rest).sum - a) % (rest ++ [a]).sum,
        Nat.mod_lt _ (by simp [List.sum_append] at hsum ⊢; omega)⟩ ↔
      _z58 x p := by
  induction x using Quotient.inductionOn with
  | _ P =>
    change (PMap.bdyFace (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) _).card = 5 ↔
      (PMap.bdyFace (PMap.toPMap P.val) (a :: rest) p).card = 5
    have hS : (rest ++ [a]).sum = (a :: rest).sum := by simp; omega
    set Q := PMap.toPMap P.val
    have hQ : Q.IsKPatch (a :: rest) := P.property
    have hL := _z49 hQ
    have hLlen : (_z0 (a :: rest)).length =
        (2 * a + 1) + (_z0 rest).length := by
      simp [_z0, PMap._z19]
    set p2 : Fin (rest ++ [a]).sum :=
      ⟨(p.val + (a :: rest).sum - a) % (rest ++ [a]).sum,
        Nat.mod_lt _ (by simp [List.sum_append] at hsum ⊢; omega)⟩
    have htp1 := _z47 a rest
    have htp2 : PMap._z3 (rest ++ [a]) =
        PMap._z3 rest ++
          ((List.range a).map fun i => 2 * i + 2 + (_z0 rest).length) := by
      rw [_z238, _z47, _z115, List.map_nil,
        List.append_nil, List.map_map]; rfl
    have hlr : (PMap._z3 rest).length = rest.sum := PMap._z2 rest
    have hla : ((List.range a).map fun i => 2 * i + 2).length = a := by simp
    have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 (a :: rest))
    suffices hface : PMap.bdyFace (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 =
        PMap.bdyFace Q (a :: rest) p by exact hface ▸ Iff.rfl
    change porbit Q.face (Q.flip (PMap.bdyDart (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2)) =
      PMap.bdyFace Q (a :: rest) p
    have hp_lt := p.isLt
    by_cases hpa : a ≤ p.val
    · have hp2_val : p2.val = p.val - a := by
        dsimp only [p2]; rw [hS]
        have heq : p.val + (a :: rest).sum - a = (p.val - a) + (a :: rest).sum := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rcases hp2_cases : p2.val with _ | k2
      · have hpa_eq : p.val = a := by omega
        have hrpos : 0 < rest.sum := by simp at hp_lt; omega
        have hbd : PMap.bdyDart (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 =
            (Q.face ^ (2 * a + 1)) Q.root :=
          _z216 (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 hp2_cases
        refine (congrArg (fun d => porbit Q.face (Q.flip d)) hbd).trans ?_
        apply _z95 hQ hsum (2 * a + 1) (by
          have : 0 < (_z0 rest).length := by
            rw [PMap._z10]; omega
          omega) p
        rcases Nat.eq_zero_or_pos a with ha0 | hapos
        · left; refine ⟨by omega, Or.inl ?_⟩
          have hge1 : 1 ≤ (PMap._z3 rest)[0]'(by omega) := by
            have hmem := List.getElem_mem (l := PMap._z3 rest) (n := 0) (by omega)
            have h0 : 0 ∉ PMap._z3 rest := by
              rw [mem_threePositions_iff]; rintro ⟨_, h3⟩
              cases rest with
              | nil => simp at hrpos
              | cons b bs => simp [_z0, side] at h3
            by_contra hlt; have : (PMap._z3 rest)[0]'(by omega) = 0 := by omega
            exact h0 (this ▸ hmem)
          have h0_eq : (PMap._z3 (a :: rest))[0]'(by rw [PMap._z2]; omega) =
              (PMap._z3 rest)[0]'(by omega) + 1 := by
            have h1 : PMap._z3 (a :: rest) = (PMap._z3 rest).map (· + 1) := by
              rw [htp1, ha0]; simp
            exact (_z17 h1 rfl _ (by simp; omega)).trans (by simp)
          omega
        · right; refine ⟨a - 1, by omega, by omega, ?_, ?_⟩
          · simp only [htp1]; rw [List.getElem_append_left (by omega)]; simp; omega
          · simp only [htp1]; rw [List.getElem_append_right (by omega)]
            simp only [List.getElem_map, hla]
            have h0 : 0 ∉ PMap._z3 rest := by
              rw [mem_threePositions_iff]; rintro ⟨_, h3⟩
              cases rest with
              | nil => simp at hrpos
              | cons b bs => simp [_z0, side] at h3
            have hpos0 : 0 < (PMap._z3 rest)[a - 1 + 1 - a]'(by omega) := by
              by_contra hle0
              have hz : (PMap._z3 rest)[a - 1 + 1 - a]'(by omega) = 0 := by omega
              exact h0 (hz ▸ List.getElem_mem _)
            omega
      · set j := (2 * a + 1) + (PMap._z3 rest)[k2]'(by simp at hp_lt; omega)
        have hj_lt : j < (_z0 (a :: rest)).length := by
          have := _z35 (sides := rest) k2 (by simp at hp_lt; omega); omega
        have hbd : PMap.bdyDart (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 = (Q.face ^ j) Q.root := by
          rw [_z217 (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 k2 hp2_cases]
          change (Q.face ^ ((PMap._z3 (rest ++ [a]))[k2]'(by rw [PMap._z2]; simp at hp_lt ⊢; omega)))
            ((Q.face ^ (2 * a + 1)) Q.root) = (Q.face ^ j) Q.root
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have hget2 : (PMap._z3 (rest ++ [a]))[k2]'(by rw [PMap._z2]; simp at hp_lt ⊢; omega) =
              (PMap._z3 rest)[k2]'(by simp at hp_lt; omega) := by
            simp only [htp2]; exact List.getElem_append_left (by simp at hp_lt; omega)
          rw [hget2, show (PMap._z3 rest)[k2]'(by simp at hp_lt; omega) + (2 * a + 1) = j by omega]
        refine (congrArg (fun d => porbit Q.face (Q.flip d)) hbd).trans ?_
        apply _z95 hQ hsum j hj_lt p
        right; refine ⟨a + k2, by omega, by omega, ?_, ?_⟩
        · simp only [htp1]; rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_map, hla, show a + k2 - a = k2 by omega]; omega
        · have hlt_next := hsorted (a + k2) (a + k2 + 1) (by rw [PMap._z2]; omega)
            (by rw [PMap._z2]; omega) (by omega)
          have hget_k : (PMap._z3 (a :: rest))[a + k2]'(by rw [PMap._z2]; omega) = j := by
            simp only [htp1]; rw [List.getElem_append_right (by omega)]
            simp only [List.getElem_map, hla, show a + k2 - a = k2 by omega]; omega
          omega
    · have hp2_val : p2.val = p.val + rest.sum := by
        dsimp only [p2]; rw [hS]
        have heq : p.val + (a :: rest).sum - a = p.val + rest.sum := by simp; omega
        rw [heq, Nat.mod_eq_of_lt (by simp; omega)]
      rcases hp_cases : p.val with _ | k
      · by_cases hr0 : rest.sum = 0
        · have hp2_0 : p2.val = 0 := by omega
          have hbd : PMap.bdyDart (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 =
              (Q.face ^ ((2 * a + 1) % (_z0 (a :: rest)).length)) Q.root := by
            rw [_z216 (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 hp2_0]
            change (Q.face ^ (2 * a + 1)) Q.root = _
            rw [_z8, show (porbit Q.face Q.root).card = (_z0 (a :: rest)).length from hL]
            exact (Nat.mod_modEq _ _).symm
          refine (congrArg (fun d => porbit Q.face (Q.flip d)) hbd).trans ?_
          apply _z95 hQ hsum _ (Nat.mod_lt _ (by omega)) p
          left; refine ⟨hp_cases, ?_⟩
          by_cases hrl : (_z0 rest).length = 0
          · rw [hLlen, hrl, add_zero, Nat.mod_self]; left
            simp only [htp1]; rw [List.getElem_append_left (by omega)]; simp
          · rw [Nat.mod_eq_of_lt (by omega)]; right
            simp only [htp1, show (a :: rest).sum - 1 = a - 1 by simp; omega]
            rw [List.getElem_append_left (by omega)]; simp; omega
        · set k2 := rest.sum - 1
          set j := (2 * a + 1) + (PMap._z3 rest)[k2]'(by omega)
          have hj_lt : j < (_z0 (a :: rest)).length := by
            have := _z35 (sides := rest) k2 (by omega); omega
          have hbd : PMap.bdyDart (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 = (Q.face ^ j) Q.root := by
            rw [_z217 (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 k2 (by omega)]
            change (Q.face ^ ((PMap._z3 (rest ++ [a]))[k2]'(by rw [PMap._z2]; simp; omega)))
              ((Q.face ^ (2 * a + 1)) Q.root) = (Q.face ^ j) Q.root
            rw [← Equiv.Perm.mul_apply, ← pow_add]
            have hget2 : (PMap._z3 (rest ++ [a]))[k2]'(by rw [PMap._z2]; simp; omega) =
                (PMap._z3 rest)[k2]'(by omega) := by
              simp only [htp2]; exact List.getElem_append_left (by omega)
            rw [hget2, show (PMap._z3 rest)[k2]'(by omega) + (2 * a + 1) = j by omega]
          refine (congrArg (fun d => porbit Q.face (Q.flip d)) hbd).trans ?_
          apply _z95 hQ hsum j hj_lt p
          left; refine ⟨hp_cases, Or.inr ?_⟩
          simp only [htp1]; rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, hla, show (a :: rest).sum - 1 - a = k2 by simp; omega]; omega
      · set k2 := rest.sum + k
        set j := 2 * k + 2
        have hbd : PMap.bdyDart (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 = (Q.face ^ j) Q.root := by
          rw [_z217 (PMap.toPMap (rotateMap a P.val)) (rest ++ [a]) p2 k2 (by omega)]
          change (Q.face ^ ((PMap._z3 (rest ++ [a]))[k2]'(by rw [PMap._z2]; simp; omega)))
            ((Q.face ^ (2 * a + 1)) Q.root) = (Q.face ^ j) Q.root
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have hget2 : (PMap._z3 (rest ++ [a]))[k2]'(by rw [PMap._z2]; simp; omega) =
              2 * k + 2 + (_z0 rest).length := by
            simp only [htp2]; rw [List.getElem_append_right (by omega)]
            simp only [List.getElem_map, List.getElem_range, hlr, show k2 - rest.sum = k by omega]
          have hcard : (porbit Q.face Q.root).card = (_z0 (a :: rest)).length := hL
          rw [hget2, show (2 * k + 2 + (_z0 rest).length) + (2 * a + 1) =
              j + (porbit Q.face Q.root).card by omega,
            pow_add, Equiv.Perm.mul_apply, _z13]
        refine (congrArg (fun d => porbit Q.face (Q.flip d)) hbd).trans ?_
        apply _z95 hQ hsum j (by omega) p
        right; refine ⟨k, by omega, hp_cases, ?_, ?_⟩
        · simp only [htp1]; rw [List.getElem_append_left (by omega)]; simp [j]
        · have hlt_next := hsorted k (k + 1) (by rw [PMap._z2]; omega)
            (by rw [PMap._z2]; omega) (by omega)
          have hget_k : (PMap._z3 (a :: rest))[k]'(by rw [PMap._z2]; omega) = j := by
            simp only [htp1]; rw [List.getElem_append_left (by omega)]; simp [j]
          omega
abbrev reflectMap (k : ℕ) (M : MapData) : MapData :=
  { size := M.size, flip := M.flip, turn := M.turn⁻¹, root := M.flip ((face M ^ k) M.root) }
@[simp] lemma reflectMap_size (k : ℕ) (M : MapData) : (reflectMap k M).size = M.size := rfl
@[simp] lemma reflectMap_flip (k : ℕ) (M : MapData) : (reflectMap k M).flip = M.flip := rfl
@[simp] lemma reflectMap_turn (k : ℕ) (M : MapData) : (reflectMap k M).turn = M.turn⁻¹ := rfl
@[simp] lemma reflectMap_root (k : ℕ) (M : MapData) :
    (reflectMap k M).root = M.flip ((face M ^ k) M.root) := rfl
lemma _z51 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) :
    M.flip (face (reflectMap k M) d) = (face M)⁻¹ (M.flip d) := by
  have hfinv : M.flip⁻¹ = M.flip := by
    apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
  change M.flip (M.turn⁻¹ (M.flip d)) = (M.turn * M.flip)⁻¹ (M.flip d)
  rw [mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
lemma _z67 (k m : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) :
    M.flip ((face (reflectMap k M) ^ m) d) = ((face M)⁻¹ ^ m) (M.flip d) :=
  _z30 M.flip (face (reflectMap k M)) (face M)⁻¹ (_z51 k M hflip) m d
lemma _z231 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) :
    reflectMap k (reflectMap k M) = M := by
  rcases M with ⟨size, flip, turn, root⟩
  have hroot : flip ((face (reflectMap k ⟨size, flip, turn, root⟩) ^ k)
      (flip ((face ⟨size, flip, turn, root⟩ ^ k) root))) = root := by
    rw [_z67 k k ⟨size, flip, turn, root⟩ hflip, hflip]
    change (((face ⟨size, flip, turn, root⟩)⁻¹ ^ k) ((face ⟨size, flip, turn, root⟩ ^ k) root)) = root
    rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  simp only [reflectMap, inv_inv]; congr 1
lemma _z73 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) :
    (PMap.toPMap (reflectMap k M)).outside.map M.flip.toEmbedding = (PMap.toPMap M).outside := by
  have hfc := _z51 k M hflip
  have hpm := _z124 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc (reflectMap k M).root
  rw [reflectMap_root, hflip, _z142] at hpm
  exact hpm.trans (_z6 (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm)
lemma _z103 (k : ℕ) (M : MapData) (hflip : ∀ d, M.flip (M.flip d) = d) :
    (PMap.toPMap (reflectMap k M)).outside.card = (PMap.toPMap M).outside.card := by
  rw [← _z73 k M hflip, Finset.card_map]
lemma _z112 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch) :
    (PMap.toPMap (reflectMap k M)).IsBasePatch := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  have hfc := _z51 k M hflip
  have hout_map := _z73 k M hflip
  have hout_iff : ∀ d, d ∈ (PMap.toPMap (reflectMap k M)).outside ↔ M.flip d ∈ (PMap.toPMap M).outside := by
    intro d; rw [← hout_map, Finset.mem_map]
    exact ⟨fun hd => ⟨d, hd, rfl⟩, fun ⟨x, hx, hfx⟩ => M.flip.injective hfx ▸ hx⟩
  have hdeg : ∀ d, (PMap.toPMap (reflectMap k M)).deg d = (PMap.toPMap M).deg d := fun d => by
    show (porbit M.turn⁻¹ d).card = (porbit M.turn d).card
    rw [_z142]
  have hturn_sc : ∀ d e, M.turn⁻¹.SameCycle d e ↔ M.turn.SameCycle d e := fun _ _ => Equiv.Perm.sameCycle_inv
  have hadj : ∀ d e, (PMap.toPMap (reflectMap k M)).adj d e ↔ (PMap.toPMap M).adj d e := fun d e => by
    show (M.turn⁻¹.SameCycle d e ∨ M.flip d = e) ↔ (M.turn.SameCycle d e ∨ M.flip d = e)
    rw [hturn_sc]
  have havoid : ∀ v d e, (PMap.toPMap (reflectMap k M)).avoid v d e ↔ (PMap.toPMap M).avoid v d e := fun v d e => by
    show (¬ M.turn⁻¹.SameCycle v d ∧ ¬ M.turn⁻¹.SameCycle v e ∧ (PMap.toPMap (reflectMap k M)).adj d e) ↔
      (¬ M.turn.SameCycle v d ∧ ¬ M.turn.SameCycle v e ∧ (PMap.toPMap M).adj d e)
    rw [hturn_sc, hturn_sc, hadj]
  rcases hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; show ¬ M.turn⁻¹.SameCycle d (M.flip d); rw [hturn_sc]; exact h2 d
  · intro d e hde hfde
    exact h3 d e ((hturn_sc d e).mp hde) ((hturn_sc _ _).mp hfde)
  · intro d e
    exact @Relation.ReflTransGen.mono (Fin M.size) (PMap.toPMap M).adj (PMap.toPMap (reflectMap k M)).adj
      (fun _ _ h => (hadj _ _).mpr h) d e (h4 d e)
  · show 3 ≤ (porbits M.turn⁻¹).card; rw [_z259]; exact h5
  · intro v d e hvd hve
    exact @Relation.ReflTransGen.mono (Fin M.size) ((PMap.toPMap M).avoid v) ((PMap.toPMap (reflectMap k M)).avoid v)
      (fun _ _ h => (havoid v _ _).mpr h) d e
      (h6 v d e (fun h => hvd ((hturn_sc v d).mpr h)) (fun h => hve ((hturn_sc v e).mpr h)))
  · show (porbits M.turn⁻¹).card + (porbits (face (reflectMap k M))).card = Fintype.card (Fin M.size) / 2 + 2
    have hfp := _z94 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc
    rw [_z259] at hfp
    rw [_z259, hfp]; exact h7
  · intro d e hfde htde
    have hfde' : (face M).SameCycle (M.flip d) (M.flip e) :=
      Equiv.Perm.sameCycle_inv.mp ((_z23 M.flip _ _ hfc d e).mp hfde)
    have htde' : M.turn.SameCycle d e := (hturn_sc d e).mp htde
    have hfd : face M (M.flip d) = M.turn d := by simp [face, hflip]
    have hfe : face M (M.flip e) = M.turn e := by simp [face, hflip]
    have hsc1 : (face M).SameCycle (M.turn d) (M.turn e) := by
      rw [← hfd, ← hfe]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_right.mpr hfde')
    have hsc2 : M.turn.SameCycle (M.turn d) (M.turn e) :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_right.mpr htde')
    exact M.turn.injective (h8 (M.turn d) (M.turn e) hsc1 hsc2)
  · intro d; rw [hdeg]
    rcases h9 d with h3d | ⟨h2d, e, heout, htde⟩
    · exact Or.inl h3d
    · right; refine ⟨h2d, M.flip ((face M)⁻¹ e), ?_, ?_⟩
      · rw [hout_iff, hflip]
        have hsc_e : (face M).SameCycle M.root e := mem_porbit.mp heout
        have hsc_e2 : (face M).SameCycle M.root (face M ((face M)⁻¹ e)) := by
          rw [Equiv.Perm.coe_inv, (face M).apply_symm_apply]; exact hsc_e
        exact mem_porbit.mpr (Equiv.Perm.sameCycle_apply_right.mp hsc_e2)
      · show M.turn⁻¹.SameCycle d (M.flip ((face M)⁻¹ e)); rw [hturn_sc]
        have hfe : M.turn (M.flip ((face M)⁻¹ e)) = e := by
          change M.turn (M.flip ((M.turn * M.flip)⁻¹ e)) = e
          have hfinv : M.flip⁻¹ = M.flip := by
            apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
          rw [mul_inv_rev, hfinv, Equiv.Perm.mul_apply, hflip, Equiv.Perm.coe_inv, M.turn.apply_symm_apply]
        have hsc_fe : M.turn.SameCycle (M.flip ((face M)⁻¹ e)) e := by
          conv_rhs => rw [← hfe]
          exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
        exact htde.trans hsc_fe.symm
  · intro F hFin
    rw [PMap.inside, Finset.mem_erase] at hFin
    rcases Finset.mem_image.mp hFin.2 with ⟨d, _, rfl⟩
    have hcard := _z64 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc d
    rw [_z142] at hcard
    change (porbit (face (reflectMap k M)) d).card = 5 ∨ (porbit (face (reflectMap k M)) d).card = 6
    rw [hcard]
    apply h10
    rw [PMap.inside, Finset.mem_erase]
    refine ⟨fun heq => hFin.1 ?_, _z21 (face M) (M.flip d)⟩
    have hmem : M.flip d ∈ (PMap.toPMap M).outside := heq ▸ _z11 (face M) (M.flip d)
    exact _z6 (mem_porbit.mp ((hout_iff d).mpr hmem)).symm
lemma _z85 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch)
    (m : ℕ) (hm : m < (PMap.toPMap M).outside.card) :
    (PMap.toPMap (reflectMap k M)).deg
      (((PMap.toPMap (reflectMap k M)).face ^ m) (PMap.toPMap (reflectMap k M)).root) =
      (PMap.toPMap M).deg
        (((PMap.toPMap M).face ^ ((k + (PMap.toPMap M).outside.card + 1 - m) % (PMap.toPMap M).outside.card))
          (PMap.toPMap M).root) := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  set L := (PMap.toPMap M).outside.card
  have hcard : (porbit (face M) M.root).card = L := rfl
  have hpow : (face (reflectMap k M) ^ m) (reflectMap k M).root =
      M.flip (((face M)⁻¹ ^ m) ((face M ^ k) M.root)) := by
    apply M.flip.injective
    rw [_z67 k m M hflip, reflectMap_root, hflip, hflip]
  show (porbit M.turn⁻¹ ((face (reflectMap k M) ^ m) (reflectMap k M).root)).card = _
  rw [_z142, hpow]
  set z := ((face M)⁻¹ ^ m) ((face M ^ k) M.root)
  have hdeg_flip : (porbit M.turn (M.flip z)).card = (porbit M.turn (face M z)).card := by
    congr 1; exact (_z46 M.turn (M.flip z)).symm
  rw [hdeg_flip]
  have hz : face M z = (face M ^ ((k + L + 1 - m) % L)) M.root := by
    have h1 : face M z = (face M ^ (k + L + 1 - m)) M.root := by
      apply (face M ^ m).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show m + (k + L + 1 - m) = (k + 1) + (porbit (face M) M.root).card by omega,
          pow_add, Equiv.Perm.mul_apply, _z13]
      dsimp only [z]; rw [inv_pow]
      have hcomm : face M ^ m * face M = face M * face M ^ m :=
        (pow_succ (face M) m).symm.trans (pow_succ' (face M) m)
      rw [← Equiv.Perm.mul_apply (face M ^ m), hcomm, Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply (face M ^ m), mul_inv_cancel, Equiv.Perm.one_apply,
        ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [h1, _z8, hcard]; exact (Nat.mod_modEq _ L).symm
  rw [hz]; rfl
lemma _z292 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch)
    (m : ℕ) (hm : m < (PMap.toPMap M).outside.card) :
    (porbit (face (reflectMap k M))
      ((reflectMap k M).flip ((face (reflectMap k M) ^ m) (reflectMap k M).root))).card =
      (porbit (face M) (M.flip ((face M ^ ((k + (PMap.toPMap M).outside.card - m) %
        (PMap.toPMap M).outside.card)) M.root))).card := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  set L := (PMap.toPMap M).outside.card
  have hcard : (porbit (face M) M.root).card = L := rfl
  have hfc := _z51 k M hflip
  have h1 := _z64 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc
    (M.flip ((face (reflectMap k M) ^ m) (reflectMap k M).root))
  rw [_z142] at h1
  rw [reflectMap_flip, h1, hflip]
  have hpow : (face (reflectMap k M) ^ m) (reflectMap k M).root =
      M.flip (((face M)⁻¹ ^ m) ((face M ^ k) M.root)) := by
    apply M.flip.injective
    rw [_z67 k m M hflip, reflectMap_root, hflip, hflip]
  rw [hpow]
  have hpow2 : ((face M)⁻¹ ^ m) ((face M ^ k) M.root) = (face M ^ ((k + L - m) % L)) M.root := by
    have hstep : ((face M)⁻¹ ^ m) ((face M ^ k) M.root) = (face M ^ (k + L - m)) M.root := by
      apply (face M ^ m).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show m + (k + L - m) = k + (porbit (face M) M.root).card by omega,
          pow_add, Equiv.Perm.mul_apply, _z13]
      rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hstep, _z8, hcard]; exact (Nat.mod_modEq _ L).symm
  rw [hpow2]
lemma _z101 (k : ℕ) {M N : MapData} (hMN : MarkedIso M N) :
    MarkedIso (reflectMap k M) (reflectMap k N) := by
  rcases hMN with ⟨h, hf, ht, hr⟩
  have hfc : ∀ d, h (face M d) = face N (h d) := fun d => by simp [face, hf, ht]
  refine ⟨h, hf, fun d => _z201 h M.turn N.turn ht d, ?_⟩
  show h (M.flip ((face M ^ k) M.root)) = N.flip ((face N ^ k) N.root)
  rw [hf, _z30 h (face M) (face N) hfc, hr]
lemma _z299 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch) :
    _z54 M (reflectMap k M) := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
  refine ⟨Equiv.refl _, fun _ => rfl, Or.inr ⟨fun d => ?_, ?_⟩⟩
  · change M.turn d = (M.turn⁻¹).symm d; rw [Equiv.Perm.inv_def, Equiv.symm_symm]
  · show (face (reflectMap k M)).SameCycle (M.flip M.root) (M.flip ((face M ^ k) M.root))
    have hfc := _z51 k M hflip
    rw [_z23 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc, hflip, hflip, Equiv.Perm.sameCycle_inv]
    exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
private lemma _z44 (sides : List ℕ) (k : ℕ)
    (hsym : ∀ m < (_z0 sides).length,
      (k + (_z0 sides).length + 1 - m) % (_z0 sides).length ∈
        PMap._z3 sides ↔ m ∈ PMap._z3 sides)
    (M : MapData) (hM : (PMap.toPMap M).IsKPatch sides) :
    (PMap.toPMap (reflectMap k M)).IsKPatch sides := by
  have hflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1.1 d).1
  have hL := _z49 hM
  have hLc := _z103 k M hflip
  refine ⟨_z112 k M hM.1, List.ext_getElem ?_ fun m hm1 hm2 => ?_⟩
  · simp only [PMap.bdyWord, List.length_map, List.length_range, hLc, hL]
  · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
    rw [_z85 k M hM.1 m (by omega), hL]
    change (PMap.toPMap M).deg (((PMap.toPMap M).face ^
      ((k + (_z0 sides).length + 1 - m) % (_z0 sides).length))
      (PMap.toPMap M).root) = (_z0 sides)[m]
    rw [_z155 hM _ (Nat.mod_lt _ (by omega))]
    exact (_z237 sides (Nat.mod_lt _ (by omega)) hm2).mpr (hsym m hm2)
private noncomputable def mkReflectEquiv (sides : List ℕ) (k : ℕ)
    (hsym : ∀ m < (_z0 sides).length,
      (k + (_z0 sides).length + 1 - m) % (_z0 sides).length ∈
        PMap._z3 sides ↔ m ∈ PMap._z3 sides) :
    _z18 sides ≃ _z18 sides where
  toFun := Quotient.map (fun P => ⟨reflectMap k P.val, _z44 sides k hsym P.val P.property⟩)
    (fun _ _ h => _z101 k h)
  invFun := Quotient.map (fun P => ⟨reflectMap k P.val, _z44 sides k hsym P.val P.property⟩)
    (fun _ _ h => _z101 k h)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      change MarkedIso (reflectMap k (reflectMap k P.val)) P.val
      rw [_z231 k P.val (fun d => (P.property.1.1 d).1)]
      exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ P =>
      apply Quotient.sound
      change MarkedIso (reflectMap k (reflectMap k P.val)) P.val
      rw [_z231 k P.val (fun d => (P.property.1.1 d).1)]
      exact ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩
private lemma sym_3 (s1 s2 : ℕ) :
    ∀ m < (_z0 [s1, s2, s2]).length,
      (2 * s1 + 1 + (_z0 [s1, s2, s2]).length + 1 - m) %
        (_z0 [s1, s2, s2]).length ∈ PMap._z3 [s1, s2, s2] ↔
        m ∈ PMap._z3 [s1, s2, s2] := by
  have hL : (_z0 [s1, s2, s2]).length = 2 * s1 + 4 * s2 + 3 := by
    simp [PMap._z10]; omega
  intro m hm; rw [hL] at hm ⊢
  simp only [_z149, _z115, List.not_mem_nil, and_false, or_false]
  by_cases hle : m ≤ 2 * s1 + 2
  · have hmod : (2 * s1 + 1 + (2 * s1 + 4 * s2 + 3) + 1 - m) % (2 * s1 + 4 * s2 + 3) =
        2 * s1 + 2 - m := by
      have : 2 * s1 + 1 + (2 * s1 + 4 * s2 + 3) + 1 - m = (2 * s1 + 2 - m) + (2 * s1 + 4 * s2 + 3) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hmod : (2 * s1 + 1 + (2 * s1 + 4 * s2 + 3) + 1 - m) % (2 * s1 + 4 * s2 + 3) =
        4 * s1 + 4 * s2 + 5 - m := (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    rw [hmod]; omega
noncomputable def _z26 (s1 s2 : ℕ) : _z18 [s1, s2, s2] ≃ _z18 [s1, s2, s2] :=
  mkReflectEquiv [s1, s2, s2] (2 * s1 + 1) (sym_3 s1 s2)
lemma _z116 (s1 s2 : ℕ) (x : _z18 [s1, s2, s2]) :
    _z26 s1 s2 (_z26 s1 s2 x) = x := (_z26 s1 s2).left_inv x
lemma _z248 (s1 s2 : ℕ) (x : _z18 [s1, s2, s2]) :
    _z54 x.out.val (_z26 s1 s2 x).out.val := by
  have h1 : MarkedIso (reflectMap (2 * s1 + 1) x.out.val) (_z26 s1 s2 x).out.val := by
    have hq : Quotient.mk (_z9 [s1, s2, s2])
        ⟨reflectMap (2 * s1 + 1) x.out.val,
          _z44 [s1, s2, s2] (2 * s1 + 1) (sym_3 s1 s2) x.out.val x.out.property⟩ =
        _z26 s1 s2 (Quotient.mk (_z9 [s1, s2, s2]) x.out) := rfl
    rw [Quotient.out_eq x] at hq
    exact Quotient.exact (hq.trans (Quotient.out_eq _).symm)
  rcases h1 with ⟨h, hf, ht, hr⟩
  have hflip : ∀ d, x.out.val.flip (x.out.val.flip d) = d := fun d => (x.out.property.1.1 d).1
  have hfc : ∀ d, h (face (reflectMap (2 * s1 + 1) x.out.val) d) =
      face (_z26 s1 s2 x).out.val (h d) := fun d => by
    change h ((reflectMap (2 * s1 + 1) x.out.val).turn ((reflectMap (2 * s1 + 1) x.out.val).flip d)) = _
    rw [ht, hf]; rfl
  refine ⟨h, hf, Or.inr ⟨fun d => ?_, ?_⟩⟩
  · have := ht (x.out.val.turn d)
    rw [reflectMap_turn, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    exact (Equiv.eq_symm_apply _).mpr this.symm
  · have hsc : (face (reflectMap (2 * s1 + 1) x.out.val)).SameCycle
        (x.out.val.flip x.out.val.root) (reflectMap (2 * s1 + 1) x.out.val).root := by
      have hfc0 := _z51 (2 * s1 + 1) x.out.val hflip
      rw [_z23 x.out.val.flip _ _ hfc0, reflectMap_root, hflip, hflip, Equiv.Perm.sameCycle_inv]
      exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
    have hsc2 := (_z23 h _ _ hfc _ _).mp hsc
    rw [reflectMap_flip] at hf
    rw [hf, hr] at hsc2; exact hsc2
lemma _z257 (n : ℕ) (x : _z18 [n, n, n]) :
    _z54 x.out.val (_z16 n [n, n] x).out.val := by
  have h1 : MarkedIso (rotateMap n x.out.val) (_z16 n [n, n] x).out.val := by
    have hq : Quotient.mk (_z9 [n, n, n])
        ⟨rotateMap n x.out.val, _z36 n [n, n] x.out.val x.out.property⟩ =
        _z16 n [n, n] (Quotient.mk (_z9 [n, n, n]) x.out) := rfl
    rw [Quotient.out_eq x] at hq
    exact Quotient.exact (hq.trans (Quotient.out_eq _).symm)
  rcases h1 with ⟨h, hf, ht, hr⟩
  have hfc : ∀ d, h (face x.out.val d) = face (_z16 n [n, n] x).out.val (h d) := fun d => by
    change h (x.out.val.turn (x.out.val.flip d)) = (_z16 n [n, n] x).out.val.turn ((_z16 n [n, n] x).out.val.flip (h d))
    rw [← hf, ← ht]
  refine ⟨h, hf, Or.inl ⟨ht, ?_⟩⟩
  have hhr : h ((face x.out.val ^ (2 * n + 1)) x.out.val.root) = (_z16 n [n, n] x).out.val.root := hr
  rw [← hhr]
  exact (_z23 h _ _ hfc _ _).mp (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
lemma _z271 (n : ℕ) (x : _z18 [n, n, n]) :
    _z16 n [n, n] (_z16 n [n, n] (_z16 n [n, n] x)) = x := by
  induction x using Quotient.inductionOn with
  | _ P =>
    apply Quotient.sound
    refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩
    change (face P.val ^ (2 * n + 1)) ((face P.val ^ (2 * n + 1)) ((face P.val ^ (2 * n + 1)) P.val.root)) = P.val.root
    rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add]
    have hL : ((2 * n + 1) + (2 * n + 1)) + (2 * n + 1) = (porbit (face P.val) P.val.root).card := by
      have h0 := _z49 P.property
      simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil] at h0
      change (porbit (face P.val) P.val.root).card = _ at h0
      omega
    rw [hL]; exact _z13 (face P.val) P.val.root
lemma _z184 (n : ℕ) (x : _z18 [n, n, n]) :
    _z26 n n (_z16 n [n, n] (_z26 n n x)) =
      _z16 n [n, n] (_z16 n [n, n] x) := by
  induction x using Quotient.inductionOn with
  | _ P =>
    apply Quotient.sound
    have hflip : ∀ d, P.val.flip (P.val.flip d) = d := fun d => (P.property.1.1 d).1
    have hL : (porbit (face P.val) P.val.root).card = 6 * n + 3 := by
      have h0 := _z49 P.property
      simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil] at h0
      change (porbit (face P.val) P.val.root).card = _ at h0
      omega
    refine ⟨Equiv.refl _, fun _ => rfl, fun d => ?_, ?_⟩
    · change (P.val.turn⁻¹)⁻¹ d = P.val.turn d; rw [inv_inv]
    · change P.val.flip ((face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
          ((face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
            (P.val.flip ((face P.val ^ (2 * n + 1)) P.val.root)))) =
        (face P.val ^ (2 * n + 1)) ((face P.val ^ (2 * n + 1)) P.val.root)
      have hpow2 : (face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
          ((face (reflectMap (2 * n + 1) P.val) ^ (2 * n + 1))
            (P.val.flip ((face P.val ^ (2 * n + 1)) P.val.root))) =
          (face (reflectMap (2 * n + 1) P.val) ^ ((2 * n + 1) + (2 * n + 1)))
            (P.val.flip ((face P.val ^ (2 * n + 1)) P.val.root)) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
      rw [hpow2, _z67 (2 * n + 1) _ P.val hflip, hflip]
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add]
      apply (face P.val ^ ((2 * n + 1) + (2 * n + 1))).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show ((2 * n + 1) + (2 * n + 1)) + ((2 * n + 1) + (2 * n + 1)) =
            (2 * n + 1) + (porbit (face P.val) P.val.root).card by omega,
          pow_add, Equiv.Perm.mul_apply, _z13]
      rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
lemma _z68 (s1 s2 s3 : ℕ) (M : MapData)
    (hM : IsPatch (_z0 [s1, s2, s3]) M) :
    ∃ x : _z18 [s1, s2, s3], _z66 x ∧ _z54 x.out.val M := by
  rw [PMap._z91] at hM
  rcases hM with ⟨hbase, _, hrim, d, hdout, hword | hrev⟩
  · obtain ⟨k, _, hk⟩ := (_z42 (face M) M.root).exists_pow_eq (_z11 _ _) hdout
    have hM1 : (PMap.toPMap (rerootMap k M)).IsKPatch [s1, s2, s3] := by
      refine ⟨_z69 k M hbase, ?_⟩
      change (PMap.toPMap (rerootMap k M)).bdyWord ((face M ^ k) M.root) = _z0 [s1, s2, s3]
      have hout := _z52 k M
      have hbw : (PMap.toPMap (rerootMap k M)).bdyWord d = (PMap.toPMap M).bdyWord d := by
        simp only [PMap.bdyWord, hout]; rfl
      rw [hk, hbw, hword]
    set x : _z18 [s1, s2, s3] := Quotient.mk (_z9 _) ⟨rerootMap k M, hM1⟩
    refine ⟨x, ?_, ?_⟩
    · change HasRimPent (rerootMap k M)
      rw [← PMap._z29]
      have hout := _z52 k M
      have hin : (PMap.toPMap (rerootMap k M)).inside = (PMap.toPMap M).inside := by
        simp only [PMap.inside, hout]; rfl
      rcases hrim with ⟨e, he, F, hF, h5, hfe⟩
      exact ⟨e, hout.symm ▸ he, F, hin.symm ▸ hF, h5, hfe⟩
    · have hiso : MarkedIso x.out.val (rerootMap k M) := Quotient.exact (Quotient.out_eq x)
      rcases hiso with ⟨h, hf, ht, hr⟩
      refine ⟨h, hf, Or.inl ⟨ht, ?_⟩⟩
      have hhr : h x.out.val.root = (face M ^ k) M.root := hr
      rw [hhr]
      exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
  · obtain ⟨k, _, hk⟩ := (_z42 (face M) M.root).exists_pow_eq (_z11 _ _) hdout
    set M1 := rerootMap k M
    have hbase1 : (PMap.toPMap M1).IsBasePatch := _z69 k M hbase
    have hflip : ∀ e, M.flip (M.flip e) = e := fun e => (hbase.1 e).1
    have hout1 : (PMap.toPMap M1).outside = (PMap.toPMap M).outside := _z52 k M
    have hbw1 : (PMap.toPMap M1).bdyWord M1.root = (_z0 [s1, s2, s3]).reverse := by
      have : (PMap.toPMap M1).bdyWord d = (PMap.toPMap M).bdyWord d := by simp only [PMap.bdyWord, hout1]; rfl
      change (PMap.toPMap M1).bdyWord ((face M ^ k) M.root) = _; rw [hk, this, hrev]
    set L := (PMap.toPMap M1).outside.card
    have hLlen : L = (_z0 [s1, s2, s3]).length := by
      simpa [PMap.bdyWord] using congrArg List.length hbw1
    have hL2 : 2 ≤ L := by
      rw [hLlen, PMap._z10]
      simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]; omega
    set M2 := reflectMap (L - 2) M1
    have hM2 : (PMap.toPMap M2).IsKPatch [s1, s2, s3] := by
      refine ⟨_z112 (L - 2) M1 hbase1, List.ext_getElem ?_ fun m hm1 hm2 => ?_⟩
      · simp only [PMap.bdyWord, List.length_map, List.length_range]
        rw [_z103 (L - 2) M1 hflip]; exact hLlen
      · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
        have hmL : m < (PMap.toPMap M1).outside.card := by omega
        rw [_z85 (L - 2) M1 hbase1 m hmL]
        have hmod : (L - 2 + L + 1 - m) % L = L - 1 - m := by
          have : L - 2 + L + 1 - m = (L - 1 - m) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [show (L - 2 + (PMap.toPMap M1).outside.card + 1 - m) % (PMap.toPMap M1).outside.card = L - 1 - m from hmod]
        have hget := congrArg (fun l => l[L - 1 - m]?) hbw1
        have hlt_m1 : L - 1 - m < (PMap.toPMap M1).outside.card := by omega
        simp only [PMap.bdyWord, List.getElem?_map, List.getElem?_range hlt_m1, Option.map_some] at hget
        have hlt_rev : L - 1 - m < (_z0 [s1, s2, s3]).reverse.length := by
          rw [List.length_reverse]; omega
        rw [List.getElem?_eq_getElem hlt_rev] at hget
        have hd1 := Option.some.inj hget
        change (PMap.toPMap M1).deg (((PMap.toPMap M1).face ^ (L - 1 - m)) M1.root) = _
        rw [hd1, List.getElem_reverse]; congr 1; omega
    set x : _z18 [s1, s2, s3] := Quotient.mk (_z9 _) ⟨M2, hM2⟩
    refine ⟨x, ?_, ?_⟩
    · change HasRimPent M2
      rw [← PMap._z29]
      rcases hrim with ⟨e, heout, F, hFin, hF5, hfeF⟩
      have hfc := _z51 (L - 2) M1 hflip
      have hout_map := _z73 (L - 2) M1 hflip
      have he1 : e ∈ (PMap.toPMap M1).outside := hout1.symm ▸ heout
      refine ⟨M.flip e, ?_, F.map M.flip.toEmbedding, ?_, by rw [Finset.card_map]; exact hF5, ?_⟩
      · rw [← hout_map, Finset.mem_map] at he1
        rcases he1 with ⟨z, hz, hfz⟩
        have hze : z = M.flip e := by
          change M.flip z = e at hfz; rw [← hfz, hflip]
        exact hze ▸ hz
      · rw [PMap.inside, Finset.mem_erase] at hFin ⊢
        rcases Finset.mem_image.mp hFin.2 with ⟨z, _, rfl⟩
        have hFm : (porbit (face M) z).map M.flip.toEmbedding = porbit (face M2) (M.flip z) := by
          have h1 := _z124 M.flip (face M2) (face M1)⁻¹ hfc (M.flip z)
          rw [hflip, _z142] at h1
          have h1' : (porbit (face M2) (M.flip z)).map M.flip.toEmbedding = porbit (face M) z := h1
          ext y; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rw [← h1', Finset.mem_map] at hw
            rcases hw with ⟨u, hu, hfu⟩
            change M.flip u = w at hfu
            have : M.flip w = u := by rw [← hfu, hflip]
            exact this ▸ hu
          · intro hy
            refine ⟨M.flip y, ?_, hflip y⟩
            rw [← h1', Finset.mem_map]; exact ⟨y, hy, rfl⟩
        refine ⟨fun heq => hFin.1 ?_, ?_⟩
        · have hmem : M.flip z ∈ (PMap.toPMap M2).outside := by
            have hsub : porbit (face M2) (M.flip z) = (PMap.toPMap M2).outside := hFm.symm.trans heq
            exact hsub ▸ _z11 (face M2) (M.flip z)
          have hz_out : z ∈ (PMap.toPMap M1).outside := by
            rw [← hout_map, Finset.mem_map]; exact ⟨M.flip z, hmem, hflip z⟩
          have hzM : z ∈ (PMap.toPMap M).outside := hout1 ▸ hz_out
          exact _z6 (mem_porbit.mp hzM).symm
        · change (porbit (face M) z).map M.flip.toEmbedding ∈ porbits (face M2)
          rw [hFm]; exact _z21 (face M2) (M.flip z)
      · rw [Finset.mem_map]
        exact ⟨M.flip e, hfeF, rfl⟩
    · have hiso : MarkedIso x.out.val M2 := Quotient.exact (Quotient.out_eq x)
      rcases hiso with ⟨h, hf, ht, hr⟩
      refine ⟨h, hf, Or.inr ⟨fun d => ?_, ?_⟩⟩
      · have := ht d
        rw [reflectMap_turn] at this
        exact this
      · have hsc0 : (face M).SameCycle (M.flip M2.root) M.root := by
          change (face M).SameCycle (M.flip (M.flip ((face M ^ (L - 2)) ((face M ^ k) M.root)))) M.root
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add]
          exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
        rw [hr]; exact hsc0
private lemma _z247 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (r : ℕ) (hr : r < (_z0 [a, b, c]).length)
    (h0 : (_z0 [a, b, c])[r] = 2)
    (h1 : (_z0 [a, b, c])[(r + 1) % (_z0 [a, b, c]).length]'(Nat.mod_lt _ (by omega)) = 2) :
    r = 0 ∨ r = 2 * a + 1 ∨ r = 2 * a + 2 * b + 2 := by
  have hL : (_z0 [a, b, c]).length = 2 * a + 2 * b + 2 * c + 3 := by
    simp [PMap._z10]; omega
  have hn0 : r ∉ PMap._z3 [a, b, c] := by
    rw [mem_threePositions_iff]; rintro ⟨_, h3⟩; omega
  have hn1 : (r + 1) % (_z0 [a, b, c]).length ∉ PMap._z3 [a, b, c] := by
    rw [mem_threePositions_iff]; rintro ⟨_, h3⟩; omega
  rw [hL] at hr hn1
  simp only [_z149, _z115, List.not_mem_nil, and_false, or_false] at hn0 hn1
  by_cases hlast : r + 1 = 2 * a + 2 * b + 2 * c + 3
  · omega
  · have hmod : (r + 1) % (2 * a + 2 * b + 2 * c + 3) = r + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hn1; omega
private lemma _z249 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {M N : MapData} (hM : (PMap.toPMap M).IsKPatch [a, b, c]) (hN : (PMap.toPMap N).IsKPatch [a, b, c])
    (h : Fin M.size ≃ Fin N.size) (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : ∀ d, h (M.turn d) = N.turn (h d)) (hsc : (face N).SameCycle (h M.root) N.root) :
    ∃ r < (_z0 [a, b, c]).length,
      (r = 0 ∨ r = 2 * a + 1 ∨ r = 2 * a + 2 * b + 2) ∧
      h M.root = (face N ^ r) N.root ∧
      ∀ i (hi : i < (_z0 [a, b, c]).length),
        (_z0 [a, b, c])[(r + i) % (_z0 [a, b, c]).length]'(Nat.mod_lt _ (by
          rw [PMap._z10]; simp)) =
        (_z0 [a, b, c])[i]'hi := by
  have hLN := _z49 hN
  have hLM := _z49 hM
  obtain ⟨r0, _, hr0⟩ := (_z42 (face N) N.root).exists_pow_eq (_z11 _ _) (mem_porbit.mpr hsc.symm)
  set L := (_z0 [a, b, c]).length
  have hLval : L = 2 * a + 2 * b + 2 * c + 3 := by
    dsimp only [L]; rw [PMap._z10]
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]; omega
  have hLpos : 0 < L := by omega
  set r := r0 % L
  have hr_eq : h M.root = (face N ^ r) N.root := by
    rw [← hr0, _z8, show (porbit (face N) N.root).card = L from hLN]
    exact (Nat.mod_modEq r0 L).symm
  have hfc : ∀ d, h (face M d) = face N (h d) := fun d => by simp [face, hf, ht]
  have hdeg_eq : ∀ i (hi : i < L), (_z0 [a, b, c])[(r + i) % L]'(Nat.mod_lt _ hLpos) =
      (_z0 [a, b, c])[i]'hi := by
    intro i hi
    rw [← _z155 hM i hi, ← _z155 hN _ (Nat.mod_lt _ hLpos)]
    have h1 : (PMap.toPMap M).deg ((face M ^ i) M.root) = (PMap.toPMap N).deg (h ((face M ^ i) M.root)) :=
      _z64 h M.turn N.turn ht _
    change (PMap.toPMap N).deg ((face N ^ ((r + i) % L)) N.root) = (PMap.toPMap M).deg ((face M ^ i) M.root)
    rw [h1, _z30 h _ _ hfc, hr_eq, ← Equiv.Perm.mul_apply, ← pow_add, add_comm i r]
    congr 1; rw [_z8, show (porbit (face N) N.root).card = L from hLN]
    exact Nat.mod_modEq (r + i) L
  have h0 : (_z0 [a, b, c])[r]'(Nat.mod_lt _ hLpos) = 2 := by
    have h0' := hdeg_eq 0 hLpos
    have hidx : (r + 0) % L = r := by rw [add_zero]; exact Nat.mod_eq_of_lt (Nat.mod_lt r0 hLpos)
    calc (_z0 [a, b, c])[r]'(Nat.mod_lt _ hLpos)
        = (_z0 [a, b, c])[(r + 0) % L]'(Nat.mod_lt _ hLpos) :=
            _z17 rfl hidx.symm _ _
      _ = (_z0 [a, b, c])[0]'hLpos := h0'
      _ = 2 := by simp [_z0, side]
  have h1 : (_z0 [a, b, c])[(r + 1) % L]'(Nat.mod_lt _ hLpos) = 2 := by
    have h1lt : 1 < L := by omega
    have h1' := hdeg_eq 1 h1lt
    have hcat : _z0 [a, b, c] = side a ++ _z0 [b, c] := by
      simp [_z0]
    have hget : (_z0 [a, b, c])[1]'h1lt = (side a)[1]'(by rw [PMap._z19]; omega) := by
      refine (_z17 hcat rfl h1lt (by rw [← hcat]; exact h1lt)).trans ?_
      exact List.getElem_append_left (by rw [PMap._z19]; omega)
    rw [h1', hget]
    rcases PMap._z119 a (List.getElem_mem (n := 1) (by rw [PMap._z19]; omega)) with h2 | h3
    · exact h2
    · rw [_z92] at h3; omega
  exact ⟨r, Nat.mod_lt _ hLpos, _z247 a b c ha hb hc r (Nat.mod_lt _ hLpos) h0 h1,
    hr_eq, hdeg_eq⟩
lemma _z233 (n : ℕ) (hn : 0 < n) (x y : _z18 [n, n, n])
    (hiso : _z54 x.out.val y.out.val) :
    let rot := _z16 n [n, n]
    let ref := _z26 n n
    y = x ∨ y = rot x ∨ y = rot (rot x) ∨ y = ref x ∨ y = ref (rot x) ∨ y = ref (rot (rot x)) := by
  have hop : ∀ (x0 y0 : _z18 [n, n, n]) (h : Fin x0.out.val.size ≃ Fin y0.out.val.size),
      (∀ d, h (x0.out.val.flip d) = y0.out.val.flip (h d)) →
      (∀ d, h (x0.out.val.turn d) = y0.out.val.turn (h d)) →
      (face y0.out.val).SameCycle (h x0.out.val.root) y0.out.val.root →
      y0 = x0 ∨ y0 = _z16 n [n, n] x0 ∨ y0 = _z16 n [n, n] (_z16 n [n, n] x0) := by
    intro x0 y0 h hf ht hsc
    obtain ⟨r, hr, hrc, hroot, _⟩ := _z249 hn hn hn x0.out.property y0.out.property h hf ht hsc
    rcases hrc with rfl | rfl | rfl
    · left; simp only [pow_zero, Equiv.Perm.one_apply] at hroot
      have hqeq : Quotient.mk (_z9 [n, n, n]) x0.out =
          Quotient.mk (_z9 [n, n, n]) y0.out :=
        Quotient.sound ⟨h, hf, ht, hroot⟩
      rw [Quotient.out_eq x0, Quotient.out_eq y0] at hqeq
      exact hqeq.symm
    · right; right
      have h1 : _z16 n [n, n] (_z16 n [n, n] (Quotient.mk (_z9 [n, n, n]) x0.out)) =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n (rotateMap n x0.out.val),
              _z36 n [n, n] _ (_z36 n [n, n] _ x0.out.property)⟩ := rfl
      rw [Quotient.out_eq x0] at h1
      rw [h1]
      have hqeq : Quotient.mk (_z9 [n, n, n]) y0.out =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n (rotateMap n x0.out.val),
              _z36 n [n, n] _ (_z36 n [n, n] _ x0.out.property)⟩ := by
        apply Quotient.sound
        have hfc : ∀ d, h (face x0.out.val d) = face y0.out.val (h d) := fun d => by simp [face, hf, ht]
        refine ⟨h.symm, fun d => (Equiv.symm_apply_eq h).mpr (by rw [hf, h.apply_symm_apply]),
          fun d => (Equiv.symm_apply_eq h).mpr (by rw [ht, h.apply_symm_apply]), ?_⟩
        apply h.injective; rw [h.apply_symm_apply]
        change y0.out.val.root = h ((face x0.out.val ^ (2 * n + 1)) ((face x0.out.val ^ (2 * n + 1)) x0.out.val.root))
        rw [← Equiv.Perm.mul_apply, ← pow_add, _z30 h _ _ hfc, hroot, ← Equiv.Perm.mul_apply, ← pow_add]
        have hL : (2 * n + 1) + (2 * n + 1) + (2 * n + 1) = (porbit (face y0.out.val) y0.out.val.root).card := by
          have h0 := _z49 y0.out.property
          simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
            List.length_cons, List.length_nil] at h0
          change (porbit (face y0.out.val) y0.out.val.root).card = _ at h0; omega
        rw [hL, _z13]
      rw [Quotient.out_eq y0] at hqeq; exact hqeq
    · right; left
      have h1 : _z16 n [n, n] (Quotient.mk (_z9 [n, n, n]) x0.out) =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n x0.out.val, _z36 n [n, n] _ x0.out.property⟩ := rfl
      rw [Quotient.out_eq x0] at h1
      rw [h1]
      have hqeq : Quotient.mk (_z9 [n, n, n]) y0.out =
          Quotient.mk (_z9 [n, n, n])
            ⟨rotateMap n x0.out.val, _z36 n [n, n] _ x0.out.property⟩ := by
        apply Quotient.sound
        have hfc : ∀ d, h (face x0.out.val d) = face y0.out.val (h d) := fun d => by simp [face, hf, ht]
        refine ⟨h.symm, fun d => (Equiv.symm_apply_eq h).mpr (by rw [hf, h.apply_symm_apply]),
          fun d => (Equiv.symm_apply_eq h).mpr (by rw [ht, h.apply_symm_apply]), ?_⟩
        apply h.injective; rw [h.apply_symm_apply]
        change y0.out.val.root = h ((face x0.out.val ^ (2 * n + 1)) x0.out.val.root)
        rw [_z30 h _ _ hfc, hroot, ← Equiv.Perm.mul_apply, ← pow_add]
        have hL : (2 * n + 1) + (2 * n + 2 * n + 2) = (porbit (face y0.out.val) y0.out.val.root).card := by
          have h0 := _z49 y0.out.property
          simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
            List.length_cons, List.length_nil] at h0
          change (porbit (face y0.out.val) y0.out.val.root).card = _ at h0; omega
        rw [hL, _z13]
      rw [Quotient.out_eq y0] at hqeq; exact hqeq
  rcases hiso with ⟨h, hf, ⟨ht, hsc⟩ | ⟨ht, hsc⟩⟩
  · rcases hop x y h hf ht hsc with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · have hrx : MarkedIso (_z26 n n x).out.val (reflectMap (2 * n + 1) x.out.val) := by
      have hq : Quotient.mk (_z9 [n, n, n])
          ⟨reflectMap (2 * n + 1) x.out.val,
            _z44 [n, n, n] (2 * n + 1) (sym_3 n n) x.out.val x.out.property⟩ =
          _z26 n n (Quotient.mk (_z9 [n, n, n]) x.out) := rfl
      rw [Quotient.out_eq x] at hq
      exact Quotient.exact ((Quotient.out_eq _).trans hq.symm)
    rcases hrx with ⟨g, hgf, hgt, hgr⟩
    have hsc' : (face y.out.val).SameCycle ((g.trans h) (_z26 n n x).out.val.root) y.out.val.root := by
      have hfc_rf : ∀ d, h (face (reflectMap (2 * n + 1) x.out.val) d) = face y.out.val (h d) := by
        intro d
        change h (x.out.val.turn⁻¹ (x.out.val.flip d)) = y.out.val.turn (y.out.val.flip (h d))
        rw [← hf]
        have := ht (x.out.val.turn⁻¹ (x.out.val.flip d))
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
        exact (Equiv.symm_apply_eq _).mp this.symm
      simp only [Equiv.trans_apply, hgr]
      have hsc_x : (face (reflectMap (2 * n + 1) x.out.val)).SameCycle
          (reflectMap (2 * n + 1) x.out.val).root (x.out.val.flip x.out.val.root) := by
        have hflip : ∀ d, x.out.val.flip (x.out.val.flip d) = d := fun d => (x.out.property.1.1 d).1
        have hfc0 := _z51 (2 * n + 1) x.out.val hflip
        rw [_z23 x.out.val.flip _ _ hfc0, reflectMap_root, hflip, hflip, Equiv.Perm.sameCycle_inv]
        exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
      have hsc_y := (_z23 h _ _ hfc_rf _ _).mp hsc_x
      have hfx : h (x.out.val.flip x.out.val.root) = y.out.val.flip (h x.out.val.root) := hf x.out.val.root
      rw [hfx] at hsc_y
      exact hsc_y.trans hsc
    have ht' : ∀ d, (g.trans h) ((_z26 n n x).out.val.turn d) =
        y.out.val.turn ((g.trans h) d) := by
      intro d; simp only [Equiv.trans_apply, hgt]
      have := ht (x.out.val.turn⁻¹ (g d))
      rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
      exact (Equiv.symm_apply_eq _).mp this.symm
    rcases hop (_z26 n n x) y (g.trans h) (fun d => by simp [hgf, hf]) ht' hsc' with h0 | h1 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
    · have hrel : _z16 n [n, n] (_z26 n n x) =
          _z26 n n (_z16 n [n, n] (_z16 n [n, n] x)) := by
        have := congrArg (_z26 n n) (_z184 n x)
        rw [_z116] at this; exact this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1.trans hrel)))))
    · have hrel : _z16 n [n, n] (_z16 n [n, n] (_z26 n n x)) =
          _z26 n n (_z16 n [n, n] x) := by
        have h1' := _z184 n (_z26 n n x)
        rw [_z116] at h1'
        exact h1'.symm
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2.trans hrel)))))
private lemma _z258 : ∀ (sides : List ℕ) (p : ℕ), p < sides.sum →
    (_z14 sides p).length = sides.length + 1
  | [], _, hp => by simp at hp
  | a :: rest, p, hp => by
    simp only [_z14]
    split_ifs with h0 hlt
    · simp
    · simp
    · simp only [List.sum_cons] at hp
      simp only [List.length_cons]
      have ih := _z258 rest (p - a) (by omega)
      omega
private lemma _z316 (p q : ℕ) :
    side (p + q) = (side p).take (2 * p + 1) ++ ((side q).drop 1) := by
  have h1 : (side p).take (2 * p + 1) = side p := List.take_of_length_le (by rw [PMap._z19])
  rw [h1]
  simp only [side, List.drop_succ_cons, List.drop_zero, List.cons_append, List.replicate_add,
    List.flatten_append]
private lemma _z147 (sides : List ℕ) (p : ℕ) (hp : p < sides.sum) :
    let idx := if h0 : p = 0 then 0 else
      (PMap._z3 sides)[p - 1]'(by rw [PMap._z2]; omega)
    _z0 (_z14 sides p) =
      (_z0 sides).take (idx + 1) ++ [2] ++ (_z0 sides).drop (idx + 1) := by
  induction sides generalizing p with
  | nil => simp at hp
  | cons a rest ih =>
    dsimp only
    by_cases hp0 : p = 0
    · subst hp0
      simp only [_z14, ↓reduceIte, ↓reduceDIte, _z0, List.map_cons,
        List.flatten_cons, side, List.replicate_zero, List.flatten_nil, List.cons_append,
        List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    · by_cases hlt : p < a
      · have hprom : _z14 (a :: rest) p = p :: (a - p) :: rest := by
          simp only [_z14, hp0, hlt, ite_false, ite_true]
        have hidx : (PMap._z3 (a :: rest))[p - 1]'(by rw [PMap._z2]; omega) = 2 * p := by
          refine (_z17 (_z47 a rest) rfl _ (by rw [← _z47, PMap._z2]; omega)).trans ?_
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range]; omega
        rw [dif_neg hp0, hidx, hprom]
        have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
          simp [_z0]
        have hcat2 : _z0 (p :: (a - p) :: rest) =
            side p ++ side (a - p) ++ _z0 rest := by
          simp [_z0, List.append_assoc]
        have hsp : side a = side p ++ (side (a - p)).drop 1 := by
          have := _z316 p (a - p)
          rw [show p + (a - p) = a by omega, List.take_of_length_le (by rw [PMap._z19])] at this
          exact this
        have htake : (_z0 (a :: rest)).take (2 * p + 1) = side p := by
          rw [hcat1, List.take_append_of_le_length (by rw [PMap._z19]; omega), hsp,
            List.take_append_of_le_length (by rw [PMap._z19]),
            List.take_of_length_le (by rw [PMap._z19])]
        have hdrop : (_z0 (a :: rest)).drop (2 * p + 1) =
            (side (a - p)).drop 1 ++ _z0 rest := by
          rw [hcat1, List.drop_append_of_le_length (by rw [PMap._z19]; omega), hsp,
            List.drop_append_of_le_length (by rw [PMap._z19]),
            List.drop_of_length_le (by rw [PMap._z19]), List.nil_append]
        have hs2 : [2] ++ (side (a - p)).drop 1 = side (a - p) := by simp [side]
        rw [hcat2, htake, hdrop]
        simp only [List.append_assoc]
        rw [← List.append_assoc [2], hs2]
      · have hprom : _z14 (a :: rest) p = a :: _z14 rest (p - a) := by
          simp only [_z14, hp0, hlt, ite_false]
        have hrest : p - a < rest.sum := by simp only [List.sum_cons] at hp; omega
        have hih := ih (p - a) hrest
        dsimp only at hih
        have hcat1 : _z0 (a :: rest) = side a ++ _z0 rest := by
          simp [_z0]
        have hcat2 : _z0 (a :: _z14 rest (p - a)) =
            side a ++ _z0 (_z14 rest (p - a)) := by
          simp [_z0]
        have hsa : (side a).length = 2 * a + 1 := PMap._z19 a
        rw [hprom, hcat2, hih, dif_neg hp0]
        by_cases hpa : p = a
        · subst hpa
          have hsub : p - p = 0 := Nat.sub_self p
          rw [dif_pos hsub]
          have hidx : (PMap._z3 (p :: rest))[p - 1]'(by rw [PMap._z2]; omega) = 2 * p := by
            refine (_z17 (_z47 p rest) rfl _ (by rw [← _z47, PMap._z2]; omega)).trans ?_
            rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map, List.getElem_range]; omega
          rw [hidx]
          have htake : (_z0 (p :: rest)).take (2 * p + 1) = side p := by
            rw [hcat1, List.take_append_of_le_length (by rw [hsa]), List.take_of_length_le (by rw [hsa])]
          have hdrop : (_z0 (p :: rest)).drop (2 * p + 1) = _z0 rest := by
            rw [hcat1, List.drop_append_of_le_length (by rw [hsa]), List.drop_of_length_le (by rw [hsa]), List.nil_append]
          have h2rest : [2] ++ (_z0 rest).take 1 = (_z0 rest).take 1 ++ [2] := by
            cases rest with
            | nil => simp at hrest
            | cons b bs => simp [_z0, side]
          have hr1 : (_z0 rest).take 1 ++ (_z0 rest).drop 1 =
              _z0 rest := List.take_append_drop 1 _
          rw [htake, hdrop]
          calc side p ++ ((_z0 rest).take 1 ++ [2] ++ (_z0 rest).drop 1)
              = side p ++ ([2] ++ (_z0 rest).take 1 ++ (_z0 rest).drop 1) := by
                rw [h2rest]
            _ = side p ++ ([2] ++ ((_z0 rest).take 1 ++ (_z0 rest).drop 1)) := by
                simp only [List.append_assoc]
            _ = side p ++ [2] ++ _z0 rest := by
                rw [hr1, ← List.append_assoc]
        · have hsub : p - a ≠ 0 := by omega
          rw [dif_neg hsub]
          set j := (PMap._z3 rest)[p - a - 1]'(by rw [PMap._z2]; omega)
          have hidx : (PMap._z3 (a :: rest))[p - 1]'(by rw [PMap._z2]; omega) =
              j + (2 * a + 1) := by
            refine (_z17 (_z47 a rest) rfl _ (by rw [← _z47, PMap._z2]; omega)).trans ?_
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range, List.getElem_map]
            congr 2; omega
          rw [hidx]
          have htake : (_z0 (a :: rest)).take (j + (2 * a + 1) + 1) =
              side a ++ (_z0 rest).take (j + 1) := by
            rw [hcat1, List.take_append, hsa, List.take_of_length_le (by omega)]
            congr 2; omega
          have hdrop : (_z0 (a :: rest)).drop (j + (2 * a + 1) + 1) =
              (_z0 rest).drop (j + 1) := by
            rw [hcat1, List.drop_append, hsa, List.drop_of_length_le (by omega), List.nil_append]
            congr 1; omega
          rw [htake, hdrop]; simp only [List.append_assoc]
private lemma _z122 (sides : List ℕ) (p : ℕ) (hp : p < sides.sum)
    (q : ℕ) (hq : q < sides.sum) :
    (PMap._z3 (_z14 sides p))[q]'(by
      rw [PMap._z2, _z28 sides p hp]; exact hq) =
    if q < p then (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq)
    else (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) + 1 := by
  have hbw := _z147 sides p hp
  dsimp only at hbw
  set idx := if h0 : p = 0 then 0 else
    (PMap._z3 sides)[p - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < (_z0 sides).length := by
    dsimp only [idx]; split_ifs with h0
    · rw [PMap._z10]; omega
    · exact _z35 _ _
  have hlen1 : ((_z0 sides).take (idx + 1)).length = idx + 1 :=
    List.length_take_of_le (by omega)
  have htp_eq : PMap._z3 (_z14 sides p) =
      (PMap._z3 sides).map (fun x => if x ≤ idx then x else x + 1) := by
    have hsorted := PMap._z39 sides
    have hlen_p : (_z0 (_z14 sides p)).length =
        (_z0 sides).length + 1 := by
      rw [hbw, List.length_append, List.length_append, hlen1, List.length_drop, List.length_singleton]; omega
    have hmem : ∀ y, y ∈ PMap._z3 (_z14 sides p) ↔
        y ∈ (PMap._z3 sides).map (fun x => if x ≤ idx then x else x + 1) := by
      intro y
      rw [mem_threePositions_iff, List.mem_map]
      constructor
      · rintro ⟨hy, h3⟩
        by_cases hle : y ≤ idx
        · refine ⟨y, (mem_threePositions_iff sides y).mpr ⟨by omega, ?_⟩, if_pos hle⟩
          have hg : (_z0 (_z14 sides p))[y]'hy =
              (_z0 sides)[y]'(by omega) := by
            refine (_z17 hbw rfl hy (by rw [← hbw]; exact hy)).trans ?_
            rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
              List.getElem_append_left (by rw [hlen1]; omega), List.getElem_take]
          exact hg ▸ h3
        · by_cases heq : y = idx + 1
          · exfalso
            have hg : (_z0 (_z14 sides p))[y]'hy = 2 := by
              refine (_z17 hbw rfl hy (by rw [← hbw]; exact hy)).trans ?_
              rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
                List.getElem_append_right (by rw [hlen1]; omega)]
              simp [hlen1, heq]
            omega
          · refine ⟨y - 1, (mem_threePositions_iff sides (y - 1)).mpr ⟨by omega, ?_⟩, by rw [if_neg (by omega)]; omega⟩
            have hg : (_z0 (_z14 sides p))[y]'hy =
                (_z0 sides)[y - 1]'(by omega) := by
              refine (_z17 hbw rfl hy (by rw [← hbw]; exact hy)).trans ?_
              rw [List.getElem_append_right (by rw [List.length_append, hlen1, List.length_singleton]; omega), List.getElem_drop]
              congr 1; rw [List.length_append, hlen1, List.length_singleton]; omega
            exact hg ▸ h3
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hxl, hx3⟩ := (mem_threePositions_iff sides x).mp hx
        by_cases hle : x ≤ idx
        · rw [if_pos hle]; refine ⟨by omega, ?_⟩
          refine (_z17 hbw rfl (by omega) (by rw [← hbw]; omega)).trans ?_
          rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
            List.getElem_append_left (by rw [hlen1]; omega), List.getElem_take]; exact hx3
        · rw [if_neg hle]; refine ⟨by omega, ?_⟩
          refine (_z17 hbw rfl (by omega) (by rw [← hbw]; omega)).trans ?_
          rw [List.getElem_append_right (by rw [List.length_append, hlen1, List.length_singleton]; omega), List.getElem_drop]
          have : idx + 1 + (x + 1 - ((_z0 sides).take (idx + 1) ++ [2]).length) = x := by
            rw [List.length_append, hlen1, List.length_singleton]; omega
          exact (_z17 rfl this _ hxl).trans hx3
    have hmap_sorted : ((PMap._z3 sides).map (fun x => if x ≤ idx then x else x + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hsorted.imp fun {a b} hab => by split_ifs <;> omega
    have heq_lists : ∀ (l1 l2 : List ℕ), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
        (∀ z, z ∈ l1 ↔ z ∈ l2) → l1 = l2 := by
      intro l1; induction l1 with
      | nil =>
        intro l2 _ _ hm; cases l2 with
        | nil => rfl
        | cons b _ => exfalso; have := (hm b).mpr (by simp); simp at this
      | cons a t1 ih1 =>
        intro l2 hp1 hp2 hm
        cases l2 with
        | nil => exfalso; have := (hm a).mp (by simp); simp at this
        | cons b t2 =>
          have hab : a = b := by
            have ha2 := (hm a).mp (by simp)
            have hb1 := (hm b).mpr (by simp)
            simp only [List.mem_cons] at ha2 hb1
            rcases ha2 with rfl | ha2
            · rfl
            · rcases hb1 with rfl | hb1
              · rfl
              · have h1 := (List.pairwise_cons.mp hp1).1 b hb1
                have h2 := (List.pairwise_cons.mp hp2).1 a ha2
                omega
          subst hab
          congr 1
          apply ih1 t2 (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2
          intro z
          constructor
          · intro hz
            have hne : a ≠ z := ne_of_lt ((List.pairwise_cons.mp hp1).1 z hz)
            have := (hm z).mp (List.mem_cons_of_mem a hz)
            simp only [List.mem_cons] at this
            exact this.resolve_left hne.symm
          · intro hz
            have hne : a ≠ z := ne_of_lt ((List.pairwise_cons.mp hp2).1 z hz)
            have := (hm z).mpr (List.mem_cons_of_mem a hz)
            simp only [List.mem_cons] at this
            exact this.resolve_left hne.symm
    exact heq_lists _ _ (PMap._z39 _) hmap_sorted hmem
  have hget : (PMap._z3 (_z14 sides p))[q]'(by
      rw [PMap._z2, _z28 sides p hp]; exact hq) =
      if (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) ≤ idx
      then (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq)
      else (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) + 1 := by
    exact (_z17 htp_eq rfl _ (by simp [PMap._z2, hq])).trans (by simp)
  rw [hget]
  have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 sides)
  by_cases hqp : q < p
  · rw [if_pos hqp, if_pos]
    dsimp only [idx]; rw [dif_neg (by omega)]
    rcases eq_or_lt_of_le (show q ≤ p - 1 by omega) with hqeq | hqlt
    · subst hqeq; exact le_rfl
    · exact le_of_lt (hsorted q (p - 1) (by rw [PMap._z2]; exact hq)
        (by rw [PMap._z2]; omega) hqlt)
  · rw [if_neg hqp, if_neg]
    dsimp only [idx]; split_ifs with hp0
    · have h0 : 0 ∉ PMap._z3 sides := by
        rw [mem_threePositions_iff]; rintro ⟨_, h3⟩
        cases sides with | nil => simp at hp | cons _ _ => simp [_z0, side] at h3
      intro hle0
      have hz : (PMap._z3 sides)[q]'(by rw [PMap._z2]; exact hq) = 0 := by omega
      exact h0 (hz ▸ List.getElem_mem _)
    · have hlt := hsorted (p - 1) q (by rw [PMap._z2]; omega)
        (by rw [PMap._z2]; exact hq) (by omega)
      omega
section SubdivideContract
variable {α : Type} [Fintype α] [DecidableEq α]
private def _z15 (P : PMap α) (d₀ : α) : α ⊕ Bool → α ⊕ Bool
  | Sum.inl d => if d = d₀ then Sum.inr false else if d = P.flip d₀ then Sum.inr true else Sum.inl (P.flip d)
  | Sum.inr false => Sum.inl d₀
  | Sum.inr true => Sum.inl (P.flip d₀)
private lemma _z139 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (x : α ⊕ Bool) : _z15 P d₀ (_z15 P d₀ x) = x := by
  cases x with
  | inl d =>
    simp only [_z15]
    by_cases h1 : d = d₀
    · subst h1; simp [_z15]
    · by_cases h2 : d = P.flip d₀
      · subst h2; simp [h1, _z15]
      · simp only [h1, h2, ite_false, _z15]
        have h3 : P.flip d ≠ d₀ := fun h => h2 (by rw [← h, (hA1 d).1])
        have h4 : P.flip d ≠ P.flip d₀ := fun h => h1 (P.flip.injective h)
        simp [h3, h4, (hA1 d).1]
  | inr b =>
    cases b <;> simp [_z15, (hA1 d₀).2, (hA1 d₀).2.symm]
private def subFlip (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    Equiv.Perm (α ⊕ Bool) where
  toFun := _z15 P d₀
  invFun := _z15 P d₀
  left_inv := _z139 P hA1 d₀
  right_inv := _z139 P hA1 d₀
private def subTurn (P : PMap α) : Equiv.Perm (α ⊕ Bool) :=
  Equiv.sumCongr P.turn (Equiv.swap false true)
private def subPMap (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    PMap (α ⊕ Bool) :=
  ⟨subFlip P hA1 d₀, subTurn P, Sum.inl P.root⟩
private lemma _z48 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inl d₀) = Sum.inr true := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn]
private lemma _z118 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inr true) = Sum.inl (P.face d₀) := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn]
private lemma _z53 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inl (P.flip d₀)) = Sum.inr false := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn, (hA1 d₀).2]
private lemma _z161 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d) (d₀ : α) :
    (subPMap P hA1 d₀).face (Sum.inr false) = Sum.inl (P.face (P.flip d₀)) := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn, (hA1 d₀).1]
private lemma _z79 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ d : α) (hd1 : d ≠ d₀) (hd2 : d ≠ P.flip d₀) :
    (subPMap P hA1 d₀).face (Sum.inl d) = Sum.inl (P.face d) := by
  simp [subPMap, PMap.face, subFlip, _z15, subTurn, hd1, hd2]
private lemma _z180 (P : PMap α) (k : ℤ) (x : α) :
    (subTurn P ^ k) (Sum.inl x) = Sum.inl ((P.turn ^ k) x) := by
  induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (P.turn x)
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih (P.turn⁻¹ x)
private lemma _z5 (P : PMap α) (d e : α) :
    (subTurn P).SameCycle (Sum.inl d) (Sum.inl e) ↔ P.turn.SameCycle d e := by
  constructor
  · rintro ⟨k, hk⟩; rw [_z180] at hk; exact ⟨k, Sum.inl.inj hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [_z180, hk]⟩
private lemma _z7 (P : PMap α) (d : α) (b : Bool) :
    ¬ (subTurn P).SameCycle (Sum.inl d) (Sum.inr b) := by
  rintro ⟨k, hk⟩; rw [_z180] at hk; cases hk
private lemma _z25 (P : PMap α) (b1 b2 : Bool) :
    (subTurn P).SameCycle (Sum.inr b1) (Sum.inr b2) := by
  cases b1 <;> cases b2
  · exact Equiv.Perm.SameCycle.rfl
  · exact ⟨1, by simp [subTurn]⟩
  · exact ⟨1, by simp [subTurn]⟩
  · exact Equiv.Perm.SameCycle.rfl
private lemma _z157 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ d : α) : (subPMap P hA1 d₀).deg (Sum.inl d) = P.deg d := by
  have heq : porbit (subTurn P) (Sum.inl d) = (porbit P.turn d).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; simp only [mem_porbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases x with
    | inl e =>
      rw [_z5]
      exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨y, hy, hye⟩ => Sum.inl.inj hye ▸ hy⟩
    | inr b =>
      exact ⟨fun h => absurd h (_z7 P d b), by rintro ⟨_, _, h⟩; cases h⟩
  change (porbit (subTurn P) (Sum.inl d)).card = (porbit P.turn d).card
  rw [heq, Finset.card_map]
private lemma _z240 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (b : Bool) : (subPMap P hA1 d₀).deg (Sum.inr b) = 2 := by
  have heq : porbit (subTurn P) (Sum.inr b) = {Sum.inr false, Sum.inr true} := by
    ext x; simp only [mem_porbit, Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | inl d =>
      exact ⟨fun h => absurd h.symm (_z7 P d b), by rintro (h | h) <;> cases h⟩
    | inr b2 =>
      cases b2 <;> simp [_z25]
  change (porbit (subTurn P) (Sum.inr b)).card = 2
  rw [heq, Finset.card_pair (by simp)]
private lemma _z97 (P : PMap α) :
    (porbits (subTurn P)).card = (porbits P.turn).card + 1 := by
  classical
  have hinl : ∀ d : α, porbit (subTurn P) (Sum.inl d) = (porbit P.turn d).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro d; ext x; simp only [mem_porbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases x with
    | inl e =>
      rw [_z5]
      exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨y, hy, hye⟩ => Sum.inl.inj hye ▸ hy⟩
    | inr b =>
      exact ⟨fun h => absurd h (_z7 P d b), by rintro ⟨_, _, h⟩; cases h⟩
  have hinr : ∀ b : Bool, porbit (subTurn P) (Sum.inr b) = {Sum.inr false, Sum.inr true} := by
    intro b; ext x; simp only [mem_porbit, Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | inl d => exact ⟨fun h => absurd h.symm (_z7 P d b), by rintro (h | h) <;> cases h⟩
    | inr b2 => cases b2 <;> simp [_z25]
  have hset : porbits (subTurn P) =
      insert ({Sum.inr false, Sum.inr true} : Finset (α ⊕ Bool))
        ((porbits P.turn).image (fun O => O.map ⟨Sum.inl, Sum.inl_injective⟩)) := by
    ext O; simp only [porbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl d => right; exact ⟨porbit P.turn d, ⟨d, rfl⟩, (hinl d).symm⟩
      | inr b => left; exact hinr b
    · rintro (rfl | ⟨S, ⟨d, rfl⟩, rfl⟩)
      · exact ⟨Sum.inr false, hinr false⟩
      · exact ⟨Sum.inl d, hinl d⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro O1 O2 h12; ext d
    have := Finset.ext_iff.mp h12 (Sum.inl d)
    simpa [Finset.mem_map] using this
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨O, _, hO⟩
    have h1 : (Sum.inr false : α ⊕ Bool) ∈ O.map ⟨Sum.inl, Sum.inl_injective⟩ := by rw [hO]; simp
    rcases Finset.mem_map.mp h1 with ⟨_, _, h2⟩
    cases h2
private lemma _z229 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (x : α) :
    (subPMap P hA1 d₀).face.SameCycle (Sum.inl x) (Sum.inl (P.face x)) := by
  by_cases h1 : x = d₀
  · subst h1
    exact ⟨2, by
      change ((subPMap P hA1 x).face ((subPMap P hA1 x).face (Sum.inl x))) = Sum.inl (P.face x)
      rw [_z48, _z118]⟩
  · by_cases h2 : x = P.flip d₀
    · subst h2
      exact ⟨2, by
        change ((subPMap P hA1 d₀).face ((subPMap P hA1 d₀).face (Sum.inl (P.flip d₀)))) = Sum.inl (P.face (P.flip d₀))
        rw [_z53, _z161]⟩
    · exact ⟨1, by
        change (subPMap P hA1 d₀).face (Sum.inl x) = Sum.inl (P.face x)
        exact _z79 P hA1 d₀ x h1 h2⟩
private lemma _z27 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (x y : α) :
    (subPMap P hA1 d₀).face.SameCycle (Sum.inl x) (Sum.inl y) ↔ P.face.SameCycle x y := by
  set Q := subPMap P hA1 d₀
  constructor
  · intro hsc
    obtain ⟨n, _, hn⟩ := (_z42 Q.face (Sum.inl x)).exists_pow_eq (_z11 _ _) (mem_porbit.mpr hsc)
    have hinv : ∀ k, match (Q.face ^ k) (Sum.inl x) with
        | Sum.inl z => P.face.SameCycle x z
        | Sum.inr true => P.face.SameCycle x d₀
        | Sum.inr false => P.face.SameCycle x (P.flip d₀) := by
      intro k; induction k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        cases hq : (Q.face ^ k) (Sum.inl x) with
        | inl z =>
          rw [hq] at ih
          by_cases h1 : z = d₀
          · subst h1; rw [_z48]; exact ih
          · by_cases h2 : z = P.flip d₀
            · subst h2; rw [_z53]; exact ih
            · rw [_z79 P hA1 d₀ z h1 h2]
              exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
        | inr b =>
          cases b
          · rw [hq] at ih; rw [_z161]
            exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
          · rw [hq] at ih; rw [_z118]
            exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
    have hfinal := hinv n
    rw [hn] at hfinal
    exact hfinal
  · intro hsc
    obtain ⟨n, _, hn⟩ := (_z42 P.face x).exists_pow_eq (_z11 _ _) (mem_porbit.mpr hsc)
    have hpow : ∀ k : ℕ, (subPMap P hA1 d₀).face.SameCycle (Sum.inl x) (Sum.inl ((P.face ^ k) x)) := by
      intro k; induction k with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (_z229 P hA1 d₀ _)
    exact hn ▸ hpow n
private lemma _z57 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀)) (x : α) :
    porbit (subPMap P hA1 d₀).face (Sum.inl x) =
      (if P.face.SameCycle x d₀ then insert (Sum.inr true) ((porbit P.face x).map ⟨Sum.inl, Sum.inl_injective⟩)
       else if P.face.SameCycle x (P.flip d₀) then insert (Sum.inr false) ((porbit P.face x).map ⟨Sum.inl, Sum.inl_injective⟩)
       else (porbit P.face x).map ⟨Sum.inl, Sum.inl_injective⟩) := by
  set Q := subPMap P hA1 d₀
  have htr : Q.face.SameCycle (Sum.inl d₀) (Sum.inr true) :=
    ⟨1, _z48 P hA1 d₀⟩
  have hfl : Q.face.SameCycle (Sum.inl (P.flip d₀)) (Sum.inr false) :=
    ⟨1, _z53 P hA1 d₀⟩
  have hsc_tr : Q.face.SameCycle (Sum.inl x) (Sum.inr true) ↔ P.face.SameCycle x d₀ := by
    rw [← _z27 P hA1 d₀ x d₀]
    exact ⟨fun h => h.trans htr.symm, fun h => h.trans htr⟩
  have hsc_fl : Q.face.SameCycle (Sum.inl x) (Sum.inr false) ↔ P.face.SameCycle x (P.flip d₀) := by
    rw [← _z27 P hA1 d₀ x (P.flip d₀)]
    exact ⟨fun h => h.trans hfl.symm, fun h => h.trans hfl⟩
  split_ifs with h1 h2
  · ext y; simp only [mem_porbit, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases y with
    | inl z =>
      rw [_z27]
      constructor
      · intro h; right; exact ⟨z, h, rfl⟩
      · rintro (h | ⟨w, hw, hwz⟩)
        · cases h
        · exact Sum.inl.inj hwz ▸ hw
    | inr b =>
      cases b
      · rw [hsc_fl]; constructor
        · intro hf; exact absurd (h1.symm.trans hf) hsep
        · rintro (h | ⟨_, _, h⟩) <;> cases h
      · rw [hsc_tr]; exact ⟨fun _ => Or.inl rfl, fun _ => h1⟩
  · ext y; simp only [mem_porbit, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases y with
    | inl z =>
      rw [_z27]
      constructor
      · intro h; right; exact ⟨z, h, rfl⟩
      · rintro (h | ⟨w, hw, hwz⟩)
        · cases h
        · exact Sum.inl.inj hwz ▸ hw
    | inr b =>
      cases b
      · rw [hsc_fl]; exact ⟨fun _ => Or.inl rfl, fun _ => h2⟩
      · rw [hsc_tr]; constructor
        · intro ht; exact absurd ht h1
        · rintro (h | ⟨_, _, h⟩) <;> cases h
  · ext y; simp only [mem_porbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    cases y with
    | inl z =>
      rw [_z27]
      exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, hwz⟩ => Sum.inl.inj hwz ▸ hw⟩
    | inr b =>
      cases b
      · rw [hsc_fl]; exact ⟨fun h => absurd h h2, by rintro ⟨_, _, h⟩; cases h⟩
      · rw [hsc_tr]; exact ⟨fun h => absurd h h1, by rintro ⟨_, _, h⟩; cases h⟩
private lemma _z129 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀)) :
    (porbits (subPMap P hA1 d₀).face).card = (porbits P.face).card := by
  classical
  set Q := subPMap P hA1 d₀
  have hmap : porbits Q.face = (porbits P.face).image (fun O =>
      if d₀ ∈ O then insert (Sum.inr true) (O.map ⟨Sum.inl, Sum.inl_injective⟩)
      else if P.flip d₀ ∈ O then insert (Sum.inr false) (O.map ⟨Sum.inl, Sum.inl_injective⟩)
      else O.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext T; simp only [porbits, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      have hex : ∃ x : α, porbit Q.face y = porbit Q.face (Sum.inl x) := by
        cases y with
        | inl x => exact ⟨x, rfl⟩
        | inr b =>
          cases b with
          | false => exact ⟨P.flip d₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z53 P hA1 d₀⟩)⟩
          | true => exact ⟨d₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z48 P hA1 d₀⟩)⟩
      rcases hex with ⟨x, hx⟩
      refine ⟨porbit P.face x, ⟨x, rfl⟩, ?_⟩
      rw [hx, _z57 P hA1 d₀ hsep x]
      simp only [mem_porbit]
    · rintro ⟨O, ⟨x, rfl⟩, rfl⟩
      refine ⟨Sum.inl x, ?_⟩
      rw [_z57 P hA1 d₀ hsep x]
      simp only [mem_porbit]
  rw [hmap, Finset.card_image_of_injOn]
  intro O1 _ O2 _ h12
  ext x
  have hmem := Finset.ext_iff.mp h12 (Sum.inl x)
  dsimp only at hmem
  split_ifs at hmem <;>
    simpa only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      reduceCtorEq, false_or, Sum.inl.injEq, exists_eq_right] using hmem
private lemma _z182 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀))
    (idx : ℕ) (hidx : idx < P.outside.card) (hd₀ : (P.face ^ idx) P.root = d₀) :
    let Q := subPMap P hA1 d₀
    (∀ m ≤ idx, (Q.face ^ m) Q.root = Sum.inl ((P.face ^ m) P.root)) ∧
    (Q.face ^ (idx + 1)) Q.root = Sum.inr true ∧
    (∀ m, idx + 2 ≤ m → m ≤ P.outside.card + 1 → (Q.face ^ m) Q.root = Sum.inl ((P.face ^ (m - 1)) P.root)) := by
  intro Q
  have hne_e0 : ∀ m, (P.face ^ m) P.root ≠ P.flip d₀ := fun m h =>
    hsep ((hd₀ ▸ Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm.trans
      (h ▸ Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
  have h1 : ∀ m ≤ idx, (Q.face ^ m) Q.root = Sum.inl ((P.face ^ m) P.root) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_d0 : (P.face ^ m) P.root ≠ d₀ := by
        intro h; rw [← hd₀, _z8, Nat.ModEq] at h
        change m % P.outside.card = idx % P.outside.card at h
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hidx] at h
        omega
      rw [_z79 P hA1 d₀ _ hne_d0 (hne_e0 m), ← Equiv.Perm.mul_apply, ← pow_succ']
  have h2 : (Q.face ^ (idx + 1)) Q.root = Sum.inr true := by
    rw [pow_succ', Equiv.Perm.mul_apply, h1 idx le_rfl, hd₀, _z48]
  have h3 : ∀ m, idx + 2 ≤ m → m ≤ P.outside.card + 1 →
      (Q.face ^ m) Q.root = Sum.inl ((P.face ^ (m - 1)) P.root) := by
    intro m hge hle
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (show idx + 1 ≤ m by omega) with rfl | hgt
      · rw [pow_succ', Equiv.Perm.mul_apply, h2, _z118, ← hd₀,
          ← Equiv.Perm.mul_apply, ← pow_succ', show idx + 1 + 1 - 1 = idx + 1 by omega]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
        have hne_d0 : (P.face ^ (m - 1)) P.root ≠ d₀ := by
          intro h; rw [← hd₀, _z8, Nat.ModEq] at h
          change (m - 1) % P.outside.card = idx % P.outside.card at h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hidx] at h
          omega
        rw [_z79 P hA1 d₀ _ hne_d0 (hne_e0 (m - 1)), ← Equiv.Perm.mul_apply, ← pow_succ',
          show m - 1 + 1 = m + 1 - 1 by omega]
  exact ⟨h1, h2, h3⟩
private lemma _z241 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀))
    (idx : ℕ) (hidx : idx < P.outside.card) (hd₀ : (P.face ^ idx) P.root = d₀) :
    (subPMap P hA1 d₀).bdyWord (subPMap P hA1 d₀).root =
      (P.bdyWord P.root).take (idx + 1) ++ [2] ++ (P.bdyWord P.root).drop (idx + 1) := by
  set Q := subPMap P hA1 d₀
  have hsc0 : P.face.SameCycle P.root d₀ := hd₀ ▸ Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  have hout : Q.outside = insert (Sum.inr true) (P.outside.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    change porbit Q.face (Sum.inl P.root) = _
    rw [_z57 P hA1 d₀ hsep P.root, if_pos hsc0]; rfl
  have hout_card : Q.outside.card = P.outside.card + 1 := by
    rw [hout, Finset.card_insert_of_notMem, Finset.card_map]
    intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
  obtain ⟨h1, h2, h3⟩ := _z182 P hA1 d₀ hsep idx hidx hd₀
  have htake_len : ((P.bdyWord P.root).take (idx + 1)).length = idx + 1 :=
    List.length_take_of_le (by simp [PMap.bdyWord]; omega)
  refine List.ext_getElem ?_ fun m hm1 hm2 => ?_
  · rw [List.length_append, List.length_append, htake_len, List.length_singleton, List.length_drop]
    simp only [PMap.bdyWord, List.length_map, List.length_range, hout_card]; omega
  · conv_lhs => simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
    by_cases hle : m ≤ idx
    · rw [h1 m hle, _z157]
      rw [List.getElem_append_left (by rw [List.length_append, htake_len, List.length_singleton]; omega),
        List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
      simp [PMap.bdyWord]
    · by_cases heq : m = idx + 1
      · subst heq; rw [h2, _z240]
        rw [List.getElem_append_left (by rw [List.length_append, htake_len, List.length_singleton]; omega),
          List.getElem_append_right (by rw [htake_len])]
        simp [htake_len]
      · rw [h3 m (by omega) (by simp only [PMap.bdyWord, List.length_map, List.length_range, hout_card] at hm1; omega),
          _z157]
        rw [List.getElem_append_right (by rw [List.length_append, htake_len, List.length_singleton]; omega),
          List.getElem_drop]
        have hidx_eq : idx + 1 + (m - ((P.bdyWord P.root).take (idx + 1) ++ [2]).length) = m - 1 := by
          rw [List.length_append, htake_len, List.length_singleton]; omega
        have hm_sub : m - 1 < (P.bdyWord P.root).length := by
          simp only [PMap.bdyWord, List.length_map, List.length_range]
          simp only [PMap.bdyWord, List.length_map, List.length_range, hout_card] at hm1; omega
        rw [_z17 rfl hidx_eq _ hm_sub]
        simp [PMap.bdyWord]
private lemma _z138 (P : PMap α) (hP : P.IsBasePatch)
    (d₀ : α) (hd₀ : d₀ ∈ P.outside) (h5 : (porbit P.face (P.flip d₀)).card = 5) :
    (subPMap P hP.1 d₀).IsBasePatch := by
  set Q := subPMap P hP.1 d₀
  set e₀ := P.flip d₀
  have hsep : ¬ P.face.SameCycle d₀ e₀ := PMap._z72 hP d₀
  have hsc0 : P.face.SameCycle P.root d₀ := mem_porbit.mp hd₀
  have hout : Q.outside = insert (Sum.inr true) (P.outside.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    change porbit Q.face (Sum.inl P.root) = _
    rw [_z57 P hP.1 d₀ hsep P.root, if_pos hsc0]; rfl
  have hadj_inl : ∀ d e, P.adj d e → Relation.ReflTransGen Q.adj (Sum.inl d) (Sum.inl e) := by
    intro d e hadj
    rcases hadj with hturn | rfl
    · exact Relation.ReflTransGen.single (Or.inl ((_z5 P d e).mpr hturn))
    · by_cases h1 : d = d₀
      · subst h1
        have s1 : Q.adj (Sum.inl d) (Sum.inr false) := Or.inr (by simp [Q, subPMap, subFlip, _z15])
        have s2 : Q.adj (Sum.inr false) (Sum.inr true) := Or.inl (_z25 P false true)
        have s3 : Q.adj (Sum.inr true) (Sum.inl (P.flip d)) := Or.inr (by simp [Q, subPMap, subFlip, _z15])
        exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
      · by_cases h2 : d = e₀
        · subst h2
          have s1 : Q.adj (Sum.inl e₀) (Sum.inr true) := Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hP.1 d₀).2])
          have s2 : Q.adj (Sum.inr true) (Sum.inr false) := Or.inl (_z25 P true false)
          have s3 : Q.adj (Sum.inr false) (Sum.inl (P.flip e₀)) := Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hP.1 d₀).1])
          exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
        · exact Relation.ReflTransGen.single (Or.inr (by simp [Q, subPMap, subFlip, _z15, h1, h2, e₀]))
  have hpent_bridge : ∀ b : Bool, Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl d₀) (Sum.inl e₀) := by
    intro b
    have hnotv : ∀ x : α, ¬ Q.turn.SameCycle (Sum.inr b) (Sum.inl x) := fun x h =>
      _z7 P x b h.symm
    have hstep_face : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
        Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl ((P.face ^ k) e₀)) (Sum.inl ((P.face ^ (k + 1)) e₀)) := by
      intro k hk1 hk4
      set x := (P.face ^ k) e₀
      have hne_e0 : x ≠ e₀ := by
        intro hx
        have hmod : k ≡ 0 [MOD (porbit P.face e₀).card] :=
          (_z8 P.face e₀ (m := k) (n := 0)).mp (by simpa using hx)
        rw [Nat.ModEq, h5] at hmod; omega
      have hne_d0 : x ≠ d₀ := fun hx => hsep (Equiv.Perm.SameCycle.symm ⟨k, hx⟩)
      have s1 : Q.avoid (Sum.inr b) (Sum.inl x) (Sum.inl (P.flip x)) :=
        ⟨hnotv x, hnotv (P.flip x), Or.inr (by simp [Q, subPMap, subFlip, _z15, hne_d0, hne_e0, e₀])⟩
      have s2 : Q.avoid (Sum.inr b) (Sum.inl (P.flip x)) (Sum.inl (P.face x)) :=
        ⟨hnotv (P.flip x), hnotv (P.face x), Or.inl ((_z5 P _ _).mpr
          (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl))⟩
      have hfx : P.face x = (P.face ^ (k + 1)) e₀ := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [← hfx]
      exact (Relation.ReflTransGen.single s1).tail s2
    have h0 : Q.avoid (Sum.inr b) (Sum.inl d₀) (Sum.inl ((P.face ^ 1) e₀)) := by
      refine ⟨hnotv d₀, hnotv _, Or.inl ((_z5 P _ _).mpr ?_)⟩
      have : (P.face ^ 1) e₀ = P.turn d₀ := by simp [PMap.face, e₀, (hP.1 d₀).1]
      rw [this]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
    have h5e : (P.face ^ 5) e₀ = e₀ := by rw [← h5]; exact _z13 P.face e₀
    have w1 := hstep_face 1 (by omega) (by omega)
    have w2 := hstep_face 2 (by omega) (by omega)
    have w3 := hstep_face 3 (by omega) (by omega)
    have w4 := hstep_face 4 (by omega) (by omega)
    rw [h5e] at w4
    exact (((Relation.ReflTransGen.single h0).trans w1).trans w2).trans (w3.trans w4)
  rcases hP with ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro x; refine ⟨_z139 P hA1 d₀ x, ?_⟩
    cases x with
    | inl d =>
      simp only [Q, subPMap, subFlip, Equiv.coe_fn_mk, _z15]
      split_ifs <;> first | (intro h; cases h) | (intro h; exact (hA1 d).2 (Sum.inl.inj h))
    | inr b => cases b <;> simp [Q, subPMap, subFlip, _z15]
  ·
    intro x; cases x with
    | inl d =>
      change ¬ (subTurn P).SameCycle (Sum.inl d) (_z15 P d₀ (Sum.inl d))
      simp only [_z15]; split_ifs
      · exact _z7 P d false
      · exact _z7 P d true
      · rw [_z5]; exact hA2 d
    | inr b =>
      cases b <;> (intro h; exact _z7 P _ _ h.symm)
  ·
    intro x y hxy hfxy
    cases x with
    | inl d =>
      cases y with
      | inr b => exact absurd hxy (_z7 P d b)
      | inl e =>
        have hde : P.turn.SameCycle d e := (_z5 P d e).mp hxy
        change (subTurn P).SameCycle (_z15 P d₀ (Sum.inl d)) (_z15 P d₀ (Sum.inl e)) at hfxy
        simp only [_z15] at hfxy
        split_ifs at hfxy with hd1 he1 he2 hd2 he3 he4 hd3 he5 he6
        · subst hd1 he1; rfl
        · subst hd1 he2; exact absurd hde (hA2 d)
        · exact absurd hfxy.symm (_z7 P _ _)
        · subst hd2 he3; exact absurd hde.symm (hA2 e)
        · subst hd2 he4; rfl
        · exact absurd hfxy.symm (_z7 P _ _)
        · exact absurd hfxy (_z7 P _ _)
        · exact absurd hfxy (_z7 P _ _)
        · rw [_z5] at hfxy; exact congrArg Sum.inl (hA3 d e hde hfxy)
    | inr b1 =>
      cases y with
      | inl e => exact absurd hxy.symm (_z7 P e b1)
      | inr b2 =>
        cases b1 <;> cases b2
        · rfl
        · exfalso; change (subTurn P).SameCycle (Sum.inl d₀) (Sum.inl (P.flip d₀)) at hfxy
          rw [_z5] at hfxy; exact hA2 d₀ hfxy
        · exfalso; change (subTurn P).SameCycle (Sum.inl (P.flip d₀)) (Sum.inl d₀) at hfxy
          rw [_z5] at hfxy; exact hA2 d₀ hfxy.symm
        · rfl
  ·
    intro x y
    have hinr_to_d0 : ∀ b : Bool, Relation.ReflTransGen Q.adj (Sum.inr b) (Sum.inl d₀) := fun b => by
      have s_fd : Q.adj (Sum.inr false) (Sum.inl d₀) := Or.inr rfl
      have s_tf : Q.adj (Sum.inr true) (Sum.inr false) := Or.inl (_z25 P true false)
      cases b
      · exact Relation.ReflTransGen.single s_fd
      · exact (Relation.ReflTransGen.single s_tf).tail s_fd
    have hd0_to_inr : ∀ b : Bool, Relation.ReflTransGen Q.adj (Sum.inl d₀) (Sum.inr b) := fun b => by
      have s_df : Q.adj (Sum.inl d₀) (Sum.inr false) := Or.inr (by simp [Q, subPMap, subFlip, _z15])
      have s_ft : Q.adj (Sum.inr false) (Sum.inr true) := Or.inl (_z25 P false true)
      cases b
      · exact Relation.ReflTransGen.single s_df
      · exact (Relation.ReflTransGen.single s_df).tail s_ft
    have hall_inl : ∀ d e, Relation.ReflTransGen Q.adj (Sum.inl d) (Sum.inl e) := fun d e =>
      (hA4 d e).rec Relation.ReflTransGen.refl fun _ hstep ih => ih.trans (hadj_inl _ _ hstep)
    cases x with
    | inl d => cases y with
      | inl e => exact hall_inl d e
      | inr b => exact (hall_inl d d₀).trans (hd0_to_inr b)
    | inr b => cases y with
      | inl e => exact (hinr_to_d0 b).trans (hall_inl d₀ e)
      | inr b2 => exact Relation.ReflTransGen.single (Or.inl (_z25 P b b2))
  ·
    change 3 ≤ (porbits (subTurn P)).card; rw [_z97]; omega
  ·
    intro v x y hvx hvy
    cases v with
    | inr b =>
      cases x with
      | inr bx => exact absurd (_z25 P b bx) hvx
      | inl d =>
        cases y with
        | inr by_ => exact absurd (_z25 P b by_) hvy
        | inl e =>
          have hnotv : ∀ z : α, ¬ Q.turn.SameCycle (Sum.inr b) (Sum.inl z) := fun z h =>
            _z7 P z b h.symm
          have hstep : ∀ z w, P.adj z w → Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl z) (Sum.inl w) := by
            intro z w hzw; rcases hzw with ht | rfl
            · exact Relation.ReflTransGen.single ⟨hnotv z, hnotv w, Or.inl ((_z5 P z w).mpr ht)⟩
            · by_cases h1 : z = d₀
              · subst h1; exact hpent_bridge b
              · by_cases h2 : z = e₀
                · subst h2
                  have hrev : Relation.ReflTransGen (Q.avoid (Sum.inr b)) (Sum.inl e₀) (Sum.inl d₀) := by
                    have hsymm : ∀ u1 u2, Q.avoid (Sum.inr b) u1 u2 → Q.avoid (Sum.inr b) u2 u1 := by
                      rintro u1 u2 ⟨h1, h2, ht | rfl⟩
                      · exact ⟨h2, h1, Or.inl ht.symm⟩
                      · exact ⟨h2, h1, Or.inr (_z139 P hA1 d₀ u1)⟩
                    exact (hpent_bridge b).rec Relation.ReflTransGen.refl fun _ hst ih =>
                      (Relation.ReflTransGen.single (hsymm _ _ hst)).trans ih
                  simpa [e₀, (hA1 d₀).1] using hrev
                · exact Relation.ReflTransGen.single ⟨hnotv z, hnotv (P.flip z),
                    Or.inr (by simp [Q, subPMap, subFlip, _z15, h1, h2, e₀])⟩
          exact (hA4 d e).rec Relation.ReflTransGen.refl fun _ hst ih => ih.trans (hstep _ _ hst)
    | inl u =>
      have hnotu_inr : ∀ b : Bool, ¬ Q.turn.SameCycle (Sum.inl u) (Sum.inr b) := _z7 P u
      have hstep : ∀ z w, P.avoid u z w → Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inl z) (Sum.inl w) := by
        rintro z w ⟨huz, huw, ht | rfl⟩
        · exact Relation.ReflTransGen.single
            ⟨fun h => huz ((_z5 P u z).mp h),
             fun h => huw ((_z5 P u w).mp h),
             Or.inl ((_z5 P z w).mpr ht)⟩
        · by_cases h1 : z = d₀
          · subst h1
            have s1 : Q.avoid (Sum.inl u) (Sum.inl z) (Sum.inr false) :=
              ⟨fun h => huz ((_z5 P u z).mp h), hnotu_inr false,
               Or.inr (by simp [Q, subPMap, subFlip, _z15])⟩
            have s2 : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inr true) :=
              ⟨hnotu_inr false, hnotu_inr true, Or.inl (_z25 P false true)⟩
            have s3 : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inl (P.flip z)) :=
              ⟨hnotu_inr true, fun h => huw ((_z5 P u _).mp h),
               Or.inr rfl⟩
            exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
          · by_cases h2 : z = e₀
            · subst h2
              have s1 : Q.avoid (Sum.inl u) (Sum.inl e₀) (Sum.inr true) :=
                ⟨fun h => huz ((_z5 P u _).mp h), hnotu_inr true,
                 Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hA1 d₀).2])⟩
              have s2 : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inr false) :=
                ⟨hnotu_inr true, hnotu_inr false, Or.inl (_z25 P true false)⟩
              have s3 : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inl (P.flip e₀)) :=
                ⟨hnotu_inr false, fun h => huw ((_z5 P u _).mp h),
                 Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hA1 d₀).1])⟩
              exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
            · exact Relation.ReflTransGen.single
                ⟨fun h => huz ((_z5 P u z).mp h),
                 fun h => huw ((_z5 P u _).mp h),
                 Or.inr (by simp [Q, subPMap, subFlip, _z15, h1, h2, e₀])⟩
      have hall_inl : ∀ d e, ¬ P.turn.SameCycle u d → ¬ P.turn.SameCycle u e →
          Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inl d) (Sum.inl e) := fun d e hud hue =>
        (hA6 u d e hud hue).rec Relation.ReflTransGen.refl fun _ hst ih => ih.trans (hstep _ _ hst)
      have hex_nb : ∃ z : α, ¬ P.turn.SameCycle u z ∧
          (∀ b : Bool, Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inr b) (Sum.inl z) ∧
                       Relation.ReflTransGen (Q.avoid (Sum.inl u)) (Sum.inl z) (Sum.inr b)) := by
        by_cases hud0 : P.turn.SameCycle u d₀
        · have hue0 : ¬ P.turn.SameCycle u e₀ := fun h => hA2 d₀ (hud0.symm.trans h)
          refine ⟨e₀, hue0, fun b => ?_⟩
          have s_te : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inl e₀) :=
            ⟨hnotu_inr true, fun h => hue0 ((_z5 P u e₀).mp h),
             Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀])⟩
          have s_et : Q.avoid (Sum.inl u) (Sum.inl e₀) (Sum.inr true) :=
            ⟨fun h => hue0 ((_z5 P u e₀).mp h), hnotu_inr true,
             Or.inr (by simp [Q, subPMap, subFlip, _z15, e₀, (hA1 d₀).2])⟩
          have s_ft : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inr true) :=
            ⟨hnotu_inr false, hnotu_inr true, Or.inl (_z25 P false true)⟩
          have s_tf : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inr false) :=
            ⟨hnotu_inr true, hnotu_inr false, Or.inl (_z25 P true false)⟩
          cases b
          · exact ⟨(Relation.ReflTransGen.single s_ft).tail s_te, (Relation.ReflTransGen.single s_et).tail s_tf⟩
          · exact ⟨Relation.ReflTransGen.single s_te, Relation.ReflTransGen.single s_et⟩
        · refine ⟨d₀, hud0, fun b => ?_⟩
          have s_fd : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inl d₀) :=
            ⟨hnotu_inr false, fun h => hud0 ((_z5 P u d₀).mp h),
             Or.inr (by simp [Q, subPMap, subFlip, _z15])⟩
          have s_df : Q.avoid (Sum.inl u) (Sum.inl d₀) (Sum.inr false) :=
            ⟨fun h => hud0 ((_z5 P u d₀).mp h), hnotu_inr false,
             Or.inr (by simp [Q, subPMap, subFlip, _z15])⟩
          have s_tf : Q.avoid (Sum.inl u) (Sum.inr true) (Sum.inr false) :=
            ⟨hnotu_inr true, hnotu_inr false, Or.inl (_z25 P true false)⟩
          have s_ft : Q.avoid (Sum.inl u) (Sum.inr false) (Sum.inr true) :=
            ⟨hnotu_inr false, hnotu_inr true, Or.inl (_z25 P false true)⟩
          cases b
          · exact ⟨Relation.ReflTransGen.single s_fd, Relation.ReflTransGen.single s_df⟩
          · exact ⟨(Relation.ReflTransGen.single s_tf).tail s_fd, (Relation.ReflTransGen.single s_df).tail s_ft⟩
      rcases hex_nb with ⟨z, huz, hz_conn⟩
      cases x with
      | inl d =>
        have hud : ¬ P.turn.SameCycle u d := fun h => hvx ((_z5 P u d).mpr h)
        cases y with
        | inl e => exact hall_inl d e hud (fun h => hvy ((_z5 P u e).mpr h))
        | inr b => exact (hall_inl d z hud huz).trans (hz_conn b).2
      | inr b =>
        cases y with
        | inl e => exact (hz_conn b).1.trans (hall_inl z e huz (fun h => hvy ((_z5 P u e).mpr h)))
        | inr b2 => exact Relation.ReflTransGen.single ⟨hnotu_inr b, hnotu_inr b2, Or.inl (_z25 P b b2)⟩
  ·
    change (porbits (subTurn P)).card + (porbits Q.face).card = Fintype.card (α ⊕ Bool) / 2 + 2
    rw [_z97, _z129 P hA1 d₀ hsep, Fintype.card_sum, Fintype.card_bool]
    omega
  ·
    intro x y hfxy htxy
    cases x with
    | inl d => cases y with
      | inr b => exact absurd htxy (_z7 P d b)
      | inl e =>
        exact congrArg Sum.inl (hA8 d e ((_z27 P hA1 d₀ d e).mp hfxy)
          ((_z5 P d e).mp htxy))
    | inr b1 => cases y with
      | inl e => exact absurd htxy.symm (_z7 P e b1)
      | inr b2 =>
        cases b1 <;> cases b2
        · rfl
        · exfalso
          have h1 : Q.face.SameCycle (Sum.inl e₀) (Sum.inr false) := ⟨1, _z53 P hA1 d₀⟩
          have h2 : Q.face.SameCycle (Sum.inl d₀) (Sum.inr true) := ⟨1, _z48 P hA1 d₀⟩
          exact hsep ((_z27 P hA1 d₀ d₀ e₀).mp ((h2.trans hfxy.symm).trans h1.symm))
        · exfalso
          have h1 : Q.face.SameCycle (Sum.inl e₀) (Sum.inr false) := ⟨1, _z53 P hA1 d₀⟩
          have h2 : Q.face.SameCycle (Sum.inl d₀) (Sum.inr true) := ⟨1, _z48 P hA1 d₀⟩
          exact hsep ((_z27 P hA1 d₀ d₀ e₀).mp ((h2.trans hfxy).trans h1.symm))
        · rfl
  ·
    intro x; cases x with
    | inl d =>
      rw [_z157]
      rcases hA9 d with h3 | ⟨h2, e, heout, htde⟩
      · exact Or.inl h3
      · refine Or.inr ⟨h2, Sum.inl e, ?_, (_z5 P d e).mpr htde⟩
        rw [hout]; exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, heout, rfl⟩)
    | inr b =>
      refine Or.inr ⟨_z240 P hA1 d₀ b, Sum.inr true, ?_, _z25 P b true⟩
      rw [hout]; exact Finset.mem_insert_self _ _
  ·
    intro F hFin
    rw [PMap.inside, Finset.mem_erase] at hFin
    rcases Finset.mem_image.mp hFin.2 with ⟨y, _, rfl⟩
    have hex : ∃ x : α, porbit Q.face y = porbit Q.face (Sum.inl x) := by
      cases y with
      | inl x => exact ⟨x, rfl⟩
      | inr b =>
        cases b with
        | false => exact ⟨e₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z53 P hA1 d₀⟩)⟩
        | true => exact ⟨d₀, _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z48 P hA1 d₀⟩)⟩
    rcases hex with ⟨x, hx⟩
    rw [hx, _z57 P hA1 d₀ hsep x]
    have hnot_d0 : ¬ P.face.SameCycle x d₀ := fun h => by
      apply hFin.1; rw [hx, _z57 P hA1 d₀ hsep x, if_pos h, hout]
      congr 1; congr 1; exact _z6 (h.trans hsc0.symm)
    rw [if_neg hnot_d0]
    by_cases hxe : P.face.SameCycle x e₀
    · rw [if_pos hxe, Finset.card_insert_of_notMem, Finset.card_map, _z6 hxe, h5]
      · right; rfl
      · intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
    · rw [if_neg hxe, Finset.card_map]
      apply hA10
      rw [PMap.inside, Finset.mem_erase]
      refine ⟨fun h => ?_, _z21 P.face x⟩
      have hxout : x ∈ P.outside := h ▸ _z11 P.face x
      exact hnot_d0 ((mem_porbit.mp hxout).symm.trans hsc0)
private lemma _z306 (P : PMap α) (hP : P.IsBasePatch) (d₀ : α)
    (hd₀_out : d₀ ∈ P.outside) (hdeg1 : P.deg (P.face d₀) = 2) (hne_root : P.face d₀ ≠ P.root) :
    (subPMap P hP.1 d₀).Iso (subPMap P hP.1 (P.face d₀)) := by
  set d₁ := P.face d₀
  set e₀ := P.flip d₀
  set e₁ := P.flip d₁
  have ht_d1 : P.turn d₁ = e₀ ∧ P.turn e₀ = d₁ := by
    have hinv : P.turn (P.turn d₁) = d₁ := by
      have h2 := _z13 P.turn d₁
      change (P.turn ^ P.deg d₁) d₁ = d₁ at h2
      rw [hdeg1, pow_two, Equiv.Perm.mul_apply] at h2; exact h2
    have hte0 : P.turn e₀ = d₁ := rfl
    exact ⟨P.turn.injective (hinv.trans hte0.symm), hte0⟩
  have he0_ne_d1 : e₀ ≠ d₁ := fun h => PMap._z75 hP d₁ (h ▸ ht_d1.2)
  have hd0_ne_d1 : d₀ ≠ d₁ := fun h => by
    have hsc : P.turn.SameCycle d₁ e₀ := Equiv.Perm.SameCycle.symm ⟨1, ht_d1.2⟩
    rw [← h] at hsc; exact hP.2.1 d₀ hsc
  have hd0_ne_e1 : d₀ ≠ P.flip d₁ := fun h => by
    apply he0_ne_d1; dsimp only [e₀]; rw [h]; exact (hP.1 d₁).1
  have he0_ne_e1 : e₀ ≠ P.flip d₁ := fun h => hd0_ne_d1 (P.flip.injective h)
  have hd0_ne_e0 : d₀ ≠ e₀ := (hP.1 d₀).2.symm
  have hd1_ne_e1 : d₁ ≠ P.flip d₁ := (hP.1 d₁).2.symm
  have hroot_ne_e0 : P.root ≠ e₀ := fun h => by
    have hr : P.root ∈ P.outside := _z11 P.face P.root
    rw [h] at hr; exact PMap._z45 hP hd₀_out hr
  let sw : Equiv.Perm (α ⊕ Bool) :=
    Equiv.swap (Sum.inr false) (Sum.inl e₀) * Equiv.swap (Sum.inr true) (Sum.inl d₁)
  have hsw_fl : sw (Sum.inr false) = Sum.inl e₀ := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [show Equiv.swap (Sum.inr true) (Sum.inl d₁) (Sum.inr false) = Sum.inr false from
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Equiv.swap_apply_left]
  have hsw_e0 : sw (Sum.inl e₀) = Sum.inr false := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [show Equiv.swap (Sum.inr true) (Sum.inl d₁) (Sum.inl e₀) = Sum.inl e₀ from
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [he0_ne_d1]), Equiv.swap_apply_right]
  have hsw_tr : sw (Sum.inr true) = Sum.inl d₁ := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [he0_ne_d1.symm])]
  have hsw_d1 : sw (Sum.inl d₁) = Sum.inr true := by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  have hsw_other : ∀ d : α, d ≠ e₀ → d ≠ d₁ → sw (Sum.inl d) = Sum.inl d := fun d h1 h2 => by
    simp only [sw, Equiv.Perm.mul_apply]
    rw [show Equiv.swap (Sum.inr true) (Sum.inl d₁) (Sum.inl d) = Sum.inl d from
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h2]),
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h1])]
  refine ⟨sw, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inr b =>
      cases b with
      | false =>
        change sw (Sum.inl d₀) = _z15 P d₁ (sw (Sum.inr false))
        rw [hsw_other d₀ hd0_ne_e0 hd0_ne_d1, hsw_fl]
        simp only [_z15, he0_ne_d1, he0_ne_e1, ite_false]
        exact congrArg Sum.inl (hP.1 d₀).1.symm
      | true =>
        change sw (Sum.inl e₀) = _z15 P d₁ (sw (Sum.inr true))
        rw [hsw_e0, hsw_tr]
        simp only [_z15, ite_true]
    | inl d =>
      by_cases h1 : d = d₀
      · subst h1
        change sw (_z15 P d (Sum.inl d)) = _z15 P d₁ (sw (Sum.inl d))
        rw [hsw_other d hd0_ne_e0 hd0_ne_d1]
        simp only [_z15, ite_true, hd0_ne_d1, hd0_ne_e1, ite_false]
        exact hsw_fl
      · by_cases h2 : d = e₀
        · subst h2
          change sw (_z15 P d₀ (Sum.inl e₀)) = _z15 P d₁ (sw (Sum.inl e₀))
          rw [hsw_e0]
          have h1' : P.flip d₀ ≠ d₀ := (hP.1 d₀).2
          simp only [_z15, e₀, h1', ite_false, ite_true]
          exact hsw_tr
        · by_cases h3 : d = d₁
          · subst h3
            change sw (_z15 P d₀ (Sum.inl d₁)) = _z15 P d₁ (sw (Sum.inl d₁))
            rw [hsw_d1]
            have h2' : d₁ ≠ P.flip d₀ := h2
            simp only [_z15, h1, h2', ite_false]
            exact hsw_other (P.flip d₁) he0_ne_e1.symm hd1_ne_e1.symm
          · by_cases h4 : d = P.flip d₁
            · subst h4
              change sw (_z15 P d₀ (Sum.inl (P.flip d₁))) = _z15 P d₁ (sw (Sum.inl (P.flip d₁)))
              rw [hsw_other (P.flip d₁) he0_ne_e1.symm hd1_ne_e1.symm]
              have h2' : P.flip d₁ ≠ P.flip d₀ := h2
              simp only [_z15, h1, h2', hd1_ne_e1.symm, ite_false, ite_true, (hP.1 d₁).1]
              exact hsw_d1
            · have hf2 : P.flip d ≠ e₀ := fun h => h1 (P.flip.injective h)
              have hf3 : P.flip d ≠ d₁ := fun h => h4 ((hP.1 d).1.symm.trans (congrArg P.flip h))
              have h2' : d ≠ P.flip d₀ := h2
              change sw (_z15 P d₀ (Sum.inl d)) = _z15 P d₁ (sw (Sum.inl d))
              rw [hsw_other d h2 h3]
              simp only [_z15, h1, h2', h3, h4, ite_false]
              exact hsw_other (P.flip d) hf2 hf3
  · intro x
    cases x with
    | inr b =>
      cases b with
      | false =>
        change sw (Sum.inr true) = subTurn P (sw (Sum.inr false))
        rw [hsw_tr, hsw_fl]; simp [subTurn, ht_d1.2]
      | true =>
        change sw (Sum.inr false) = subTurn P (sw (Sum.inr true))
        rw [hsw_fl, hsw_tr]; simp [subTurn, ht_d1.1]
    | inl d =>
      by_cases h1 : d = e₀
      · subst h1
        change sw (Sum.inl (P.turn e₀)) = subTurn P (sw (Sum.inl e₀))
        rw [ht_d1.2, hsw_d1, hsw_e0]; simp [subTurn]
      · by_cases h2 : d = d₁
        · subst h2
          change sw (Sum.inl (P.turn d₁)) = subTurn P (sw (Sum.inl d₁))
          rw [ht_d1.1, hsw_e0, hsw_d1]; simp [subTurn]
        · have ht1 : P.turn d ≠ e₀ := fun h => h2 (P.turn.injective (h.trans ht_d1.1.symm))
          have ht2 : P.turn d ≠ d₁ := fun h => h1 (P.turn.injective (h.trans ht_d1.2.symm))
          change sw (Sum.inl (P.turn d)) = subTurn P (sw (Sum.inl d))
          rw [hsw_other (P.turn d) ht1 ht2, hsw_other d h1 h2]; simp [subTurn]
  · change sw (Sum.inl P.root) = Sum.inl P.root
    exact hsw_other P.root hroot_ne_e0 hne_root.symm
private lemma _z305 (P : PMap α) (hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (d₀ : α) (hsep : ¬ P.face.SameCycle d₀ (P.flip d₀)) :
    (subPMap P hA1 d₀).inside.card = P.inside.card := by
  classical
  simp only [PMap.inside, PMap.outside, Finset.card_erase_of_mem (_z21 _ _)]
  rw [_z129 P hA1 d₀ hsep]
private lemma _z243 (k j : ℕ) (hj : j < (side k).length) :
    (side k)[j] = if j % 2 = 0 ∧ 0 < j then 3 else 2 := by
  induction k generalizing j with
  | zero =>
    simp only [side, List.replicate_zero, List.flatten_nil] at hj ⊢
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp
  | succ k ih =>
    have hsp : side (k + 1) = side k ++ [2, 3] := by
      simp only [side, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append]
    have hlen : (side k).length = 2 * k + 1 := PMap._z19 k
    refine (_z17 hsp rfl hj (by rw [← hsp]; exact hj)).trans ?_
    by_cases hlt : j < (side k).length
    · rw [List.getElem_append_left hlt]; exact ih j hlt
    · rw [List.getElem_append_right (by omega)]
      have hsub : j - (side k).length = 0 ∨ j - (side k).length = 1 := by
        rw [PMap._z19] at hj; omega
      rcases hsub with h0 | h1
      · have hj1 : j = 2 * k + 1 := by omega
        simp [h0, hlen, hj1]
      · have hj2 : j = 2 * k + 2 := by omega
        simp [h1, hlen, hj2]
private lemma _z148 : ∀ (sides : List ℕ) (h : 0 < (_z0 sides).length),
    (_z0 sides)[0] = 2
  | [], h => by simp [_z0] at h
  | a :: rest, h => by
    have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
      simp [_z0]
    refine (_z17 hcat rfl h (by rw [← hcat]; exact h)).trans ?_
    rw [List.getElem_append_left (by rw [PMap._z19]; omega)]
    rw [_z243]; simp
private lemma _z193 : ∀ (sides : List ℕ) (j : ℕ)
    (hj : j + 1 < (_z0 sides).length),
    ¬ ((_z0 sides)[j]'(by omega) = 3 ∧ (_z0 sides)[j + 1]'hj = 3)
  | [], j, hj => by simp [_z0] at hj
  | a :: rest, j, hj => by
    have hcat : _z0 (a :: rest) = side a ++ _z0 rest := by
      simp [_z0]
    intro ⟨h1, h2⟩
    have h1' : (side a ++ _z0 rest)[j]'(by rw [← hcat]; omega) = 3 :=
      (_z17 hcat rfl _ _).symm.trans h1
    have h2' : (side a ++ _z0 rest)[j + 1]'(by rw [← hcat]; exact hj) = 3 :=
      (_z17 hcat rfl _ _).symm.trans h2
    by_cases hlt : j + 1 < (side a).length
    · rw [List.getElem_append_left (by omega), _z243] at h1'
      rw [List.getElem_append_left hlt, _z243] at h2'
      split_ifs at h1' h2' <;> omega
    · by_cases heq : j + 1 = (side a).length
      · rw [List.getElem_append_right (by omega)] at h2'
        have hpos : 0 < (_z0 rest).length := by
          rw [hcat, List.length_append] at hj; omega
        have hhd := _z148 rest hpos
        have hsub : j + 1 - (side a).length = 0 := by omega
        have h2'' : (_z0 rest)[0]'hpos = 3 :=
          (_z17 rfl hsub _ hpos).symm.trans h2'
        omega
      · rw [List.getElem_append_right (by omega)] at h1' h2'
        have hsub : j + 1 - (side a).length = (j - (side a).length) + 1 := by omega
        have hjr : (j - (side a).length) + 1 < (_z0 rest).length := by
          rw [hcat, List.length_append] at hj; omega
        exact _z193 rest (j - (side a).length) hjr
          ⟨h1', (_z17 rfl hsub _ hjr).symm.trans h2'⟩
private lemma _z278 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    {d : α} (hd : d ∈ P.outside) : ¬ (P.deg d = 3 ∧ P.deg (P.face d) = 3) := by
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  obtain ⟨m, hm_lt, hm_eq⟩ := (_z42 P.face P.root).exists_pow_eq (_z11 P.face P.root) hd
  change m < P.outside.card at hm_lt
  have hdeg_m : P.deg ((P.face ^ m) P.root) = (_z0 sides)[m]'(by omega) := by
    have hget := congrArg (fun l => l[m]?) hP.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hm_lt),
      List.getElem?_eq_getElem (by omega)] at hget
    have := Option.some.inj hget
    simpa [PMap.bdyWord] using this
  have hnext : P.face ((P.face ^ m) P.root) = (P.face ^ ((m + 1) % P.outside.card)) P.root := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', _z8]
    exact (Nat.mod_modEq (m + 1) _).symm
  have hdeg_n : P.deg (P.face ((P.face ^ m) P.root)) =
      (_z0 sides)[(m + 1) % P.outside.card]'(by rw [← hL]; exact Nat.mod_lt _ (by omega)) := by
    rw [hnext]
    have hlt2 : (m + 1) % P.outside.card < P.outside.card := Nat.mod_lt _ (by omega)
    have hget := congrArg (fun l => l[(m + 1) % P.outside.card]?) hP.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hlt2),
      List.getElem?_eq_getElem (by omega)] at hget
    have := Option.some.inj hget
    simpa [PMap.bdyWord] using this
  rw [← hm_eq, hdeg_m, hdeg_n]
  by_cases hlast : m + 1 < P.outside.card
  · have hmod : (m + 1) % P.outside.card = m + 1 := Nat.mod_eq_of_lt hlast
    intro ⟨h1, h2⟩
    exact _z193 sides m (by omega)
      ⟨h1, (_z17 rfl hmod _ (by omega)).symm.trans h2⟩
  · have hmod : (m + 1) % P.outside.card = 0 := by
      have : m + 1 = P.outside.card := by omega
      rw [this, Nat.mod_self]
    intro ⟨_, h2⟩
    have h2' : (_z0 sides)[0]'(by omega) = 3 :=
      (_z17 rfl hmod _ (by omega)).symm.trans h2
    have hhd := _z148 sides (by omega)
    omega
private lemma _z262 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p q : Fin sides.sum) (hqp : q ≠ p) (h5 : (PMap.bdyFace P sides p).card = 5) :
    PMap.bdyFace P sides q ≠ PMap.bdyFace P sides p := by
  classical
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  have hS_pos : 0 < sides.sum := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hstep_deg2 : ∀ d ∈ P.outside, P.deg (P.face d) = 2 → P.face (P.flip (P.face d)) = P.flip d := by
    intro d _ hdeg
    have hinv : P.turn (P.turn (P.face d)) = P.face d := by
      have h2 := _z13 P.turn (P.face d)
      change (P.turn ^ P.deg (P.face d)) (P.face d) = P.face d at h2
      rw [hdeg, pow_two, Equiv.Perm.mul_apply] at h2; exact h2
    have htf : P.turn (P.flip d) = P.face d := rfl
    have htf2 : P.turn (P.face d) = P.flip d :=
      P.turn.injective (by rw [hinv, htf])
    change P.turn (P.flip (P.flip (P.face d))) = P.flip d
    rw [(hP.1.1 _).1, htf2]
  let idx3 : Fin sides.sum → ℕ := fun r =>
    if h0 : r.val = 0 then
      (PMap._z3 sides)[sides.sum - 1]'(by rw [PMap._z2]; omega)
    else
      (PMap._z3 sides)[r.val - 1]'(by rw [PMap._z2]; omega)
  have hidx3_lt : ∀ r, idx3 r < P.outside.card := fun r => by
    dsimp only [idx3]; split_ifs
    · rw [hL]; exact _z35 _ _
    · rw [hL]; exact _z35 _ _
  have hidx3_deg : ∀ r, P.deg ((P.face ^ idx3 r) P.root) = 3 := fun r => by
    have hmem : idx3 r ∈ PMap._z3 sides := by
      dsimp only [idx3]; split_ifs <;> exact List.getElem_mem _
    obtain ⟨hlt, h3⟩ := (mem_threePositions_iff sides (idx3 r)).mp hmem
    have hget := congrArg (fun l => l[idx3 r]?) hP.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hidx3_lt r),
      List.getElem?_eq_getElem hlt] at hget
    have := Option.some.inj hget
    simpa [PMap.bdyWord, h3] using this
  have hidx3_inj : idx3 q ≠ idx3 p := by
    have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 sides)
    intro heq
    dsimp only [idx3] at heq
    split_ifs at heq with hq0 hp0
    · exact hqp (Fin.ext (by omega))
    · have hp_lt : p.val - 1 < sides.sum - 1 := by omega
      have := hsorted (p.val - 1) (sides.sum - 1) (by rw [PMap._z2]; omega)
        (by rw [PMap._z2]; omega) hp_lt
      omega
    · have hq_lt : q.val - 1 < sides.sum - 1 := by omega
      have := hsorted (q.val - 1) (sides.sum - 1) (by rw [PMap._z2]; omega)
        (by rw [PMap._z2]; omega) hq_lt
      omega
    · by_cases hlt : q.val - 1 < p.val - 1
      · have := hsorted (q.val - 1) (p.val - 1) (by rw [PMap._z2]; omega)
          (by rw [PMap._z2]; omega) hlt
        omega
      · have hgt : p.val - 1 < q.val - 1 := by
          have : q.val ≠ p.val := fun h => hqp (Fin.ext h)
          omega
        have := hsorted (p.val - 1) (q.val - 1) (by rw [PMap._z2]; omega)
          (by rw [PMap._z2]; omega) hgt
        omega
  have hidx3_mem : ∀ r, P.flip ((P.face ^ idx3 r) P.root) ∈ PMap.bdyFace P sides r := by
    intro r
    rcases hr : r.val with _ | k
    ·
      set j0 := (PMap._z3 sides)[sides.sum - 1]'(by rw [PMap._z2]; omega)
      have hj0_eq : idx3 r = j0 := by dsimp only [idx3]; rw [dif_pos hr]
      rw [hj0_eq]
      have hwalk : ∀ m, j0 ≤ m → m ≤ P.outside.card →
          P.face.SameCycle (P.flip ((P.face ^ m) P.root)) (P.flip ((P.face ^ j0) P.root)) := by
        intro m hge hle
        induction m with
        | zero =>
          have : j0 = 0 := by omega
          rw [this]
        | succ m ih =>
          rcases eq_or_lt_of_le (show j0 ≤ m + 1 by omega) with heq | hgt
          · rw [← heq]
          · have hlt_L : m + 1 ≤ P.outside.card := hle
            have hdeg_succ : P.deg (P.face ((P.face ^ m) P.root)) = 2 := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ']
              by_cases hlast : m + 1 < P.outside.card
              · have hnot3 : m + 1 ∉ PMap._z3 sides := by
                  intro hmem
                  obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
                  have hi_le : i ≤ sides.sum - 1 := by rw [PMap._z2] at hi; omega
                  rcases eq_or_lt_of_le hi_le with rfl | hilt
                  · have : j0 = m + 1 := hi_eq; omega
                  · have hsorted := List.pairwise_iff_getElem.mp (PMap._z39 sides)
                    have := hsorted i (sides.sum - 1) hi (by rw [PMap._z2]; omega) hilt
                    have : j0 = (PMap._z3 sides)[sides.sum - 1]'(by rw [PMap._z2]; omega) := rfl
                    omega
                have hget := congrArg (fun l => l[m + 1]?) hP.2
                rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; exact hlast),
                  List.getElem?_eq_getElem (by omega)] at hget
                have hd : P.deg ((P.face ^ (m + 1)) P.root) = (_z0 sides)[m + 1]'(by omega) := by
                  simpa [PMap.bdyWord] using Option.some.inj hget
                have hne3 : P.deg ((P.face ^ (m + 1)) P.root) ≠ 3 := fun h3 =>
                  hnot3 ((mem_threePositions_iff sides (m + 1)).mpr ⟨by omega, hd ▸ h3⟩)
                rcases hP.1.2.2.2.2.2.2.2.2.1 ((P.face ^ (m + 1)) P.root) with h3 | ⟨h2, _⟩
                · exact absurd h3 hne3
                · exact h2
              · have heqL : m + 1 = P.outside.card := by omega
                rw [heqL, show (P.face ^ P.outside.card) P.root = P.root from _z13 P.face P.root]
                have hget := congrArg (fun l => l[0]?) hP.2
                rw [List.getElem?_eq_getElem (by rw [PMap.bdyWord, List.length_map, List.length_range]; omega),
                  List.getElem?_eq_getElem (by rw [← hL]; omega)] at hget
                have hd : P.deg P.root = (_z0 sides)[0]'(by rw [← hL]; omega) := by
                  simpa [PMap.bdyWord] using Option.some.inj hget
                rw [hd, _z148 sides (by rw [← hL]; omega)]
            have hstep := hstep_deg2 ((P.face ^ m) P.root)
              (mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)) hdeg_succ
            have hpow_succ : P.face ((P.face ^ m) P.root) = (P.face ^ (m + 1)) P.root := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            rw [hpow_succ] at hstep
            exact (Equiv.Perm.SameCycle.trans ⟨1, hstep⟩ (ih (by omega) (by omega)))
      have hsc := hwalk P.outside.card (le_of_lt (by rw [← hj0_eq]; exact hidx3_lt r)) le_rfl
      rw [show (P.face ^ P.outside.card) P.root = P.root from _z13 P.face P.root] at hsc
      have hbd0 : PMap.bdyDart P sides r = P.root := by
        unfold PMap.bdyDart; split
        · rfl
        · rename_i k' hk'; omega
      rw [PMap.bdyFace, hbd0, mem_porbit]
      exact hsc
    · have hbd : PMap.bdyDart P sides r = (P.face ^ idx3 r) P.root := by
        unfold PMap.bdyDart; split
        · omega
        · rename_i k' hk'
          dsimp only [idx3]; rw [dif_neg (by omega)]
          congr 2; exact _z17 rfl (by omega) _ _
      rw [PMap.bdyFace, hbd]; exact _z11 _ _
  intro hEq
  set F := PMap.bdyFace P sides p
  set B := F.filter (fun e => P.flip e ∈ P.outside)
  set d₁ := (P.face ^ idx3 p) P.root
  set d₂ := (P.face ^ idx3 q) P.root
  set e₁ := P.flip d₁
  set e₂ := P.flip d₂
  have hd₁_out : d₁ ∈ P.outside := mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have hd₂_out : d₂ ∈ P.outside := mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have hd_ne : d₁ ≠ d₂ := by
    intro h
    rw [_z8, Nat.ModEq] at h
    change idx3 p % P.outside.card = idx3 q % P.outside.card at h
    rw [Nat.mod_eq_of_lt (hidx3_lt p), Nat.mod_eq_of_lt (hidx3_lt q)] at h
    exact hidx3_inj h.symm
  have he_ne : e₁ ≠ e₂ := fun h => hd_ne (P.flip.injective h)
  have he₁_B : e₁ ∈ B := Finset.mem_filter.mpr ⟨hidx3_mem p, by rw [(hP.1.1 d₁).1]; exact hd₁_out⟩
  have he₂_B : e₂ ∈ B := Finset.mem_filter.mpr ⟨hEq ▸ hidx3_mem q, by rw [(hP.1.1 d₂).1]; exact hd₂_out⟩
  have hdeg3_props : ∀ d ∈ P.outside, P.deg d = 3 → P.flip d ∈ F →
      P.face (P.flip d) ∈ F ∧ P.face (P.flip d) ∉ B ∧ P.face⁻¹ (P.flip d) ∈ B := by
    intro d hd hdeg3 hmemF
    have hfcF : P.face (P.flip d) ∈ F := by
      dsimp only [F, PMap.bdyFace] at hmemF ⊢
      rw [mem_porbit] at hmemF ⊢
      exact hmemF.trans ⟨1, rfl⟩
    have hnotB : P.face (P.flip d) ∉ B := by
      intro hB
      have hd'_out : P.flip (P.face (P.flip d)) ∈ P.outside := (Finset.mem_filter.mp hB).2
      set d' := P.flip (P.face (P.flip d))
      have hfd' : P.face d' = P.turn (P.turn d) := by
        change P.turn (P.flip (P.flip (P.face (P.flip d)))) = _
        rw [(hP.1.1 _).1]; change P.turn (P.turn (P.flip (P.flip d))) = _; rw [(hP.1.1 _).1]
      have hsc_f : P.face.SameCycle d (P.face d') :=
        (mem_porbit.mp hd).symm.trans ((mem_porbit.mp hd'_out).trans ⟨1, rfl⟩)
      have hsc_t : P.turn.SameCycle d (P.face d') :=
        ⟨(2 : ℕ), by rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply, hfd']⟩
      have heq_d : d = P.face d' := hP.1.2.2.2.2.2.2.2.1 d (P.face d') hsc_f hsc_t
      have h2 : (P.turn ^ 2) d = d := by rw [pow_two, Equiv.Perm.mul_apply, ← hfd', ← heq_d]
      have hle : P.deg d ≤ 2 := by
        have hmod : 2 ≡ 0 [MOD P.deg d] := (_z8 P.turn d (m := 2) (n := 0)).mp (by simpa using h2)
        have hdvd : P.deg d ∣ 2 := Nat.modEq_zero_iff_dvd.mp hmod
        exact Nat.le_of_dvd (by omega) hdvd
      omega
    have hinvB : P.face⁻¹ (P.flip d) ∈ B := by
      have hdeg_next : P.deg (P.face d) = 2 := by
        rcases hP.1.2.2.2.2.2.2.2.2.1 (P.face d) with h3 | ⟨h2, _⟩
        · exact absurd ⟨hdeg3, h3⟩ (_z278 hP hd)
        · exact h2
      have hstep := hstep_deg2 d hd hdeg_next
      have hinv : P.face⁻¹ (P.flip d) = P.flip (P.face d) := by
        apply P.face.injective; rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hstep]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · dsimp only [F, PMap.bdyFace] at hmemF ⊢
        rw [mem_porbit] at hmemF ⊢
        exact hmemF.trans ⟨-1, by simp⟩
      · rw [hinv, (hP.1.1 _).1]
        rw [PMap.outside, mem_porbit] at hd ⊢; exact hd.trans ⟨1, rfl⟩
    exact ⟨hfcF, hnotB, hinvB⟩
  obtain ⟨hf1F, hf1nB, hi1B⟩ := hdeg3_props d₁ hd₁_out (hidx3_deg p) (Finset.mem_filter.mp he₁_B).1
  obtain ⟨hf2F, hf2nB, hi2B⟩ := hdeg3_props d₂ hd₂_out (hidx3_deg q) (Finset.mem_filter.mp he₂_B).1
  have hne1 : e₁ ≠ P.face⁻¹ e₁ := fun h => hf1nB (by
    have := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [this]; exact he₁_B)
  have hne2 : e₂ ≠ P.face⁻¹ e₂ := fun h => hf2nB (by
    have := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [this]; exact he₂_B)
  have hne3 : e₁ ≠ P.face⁻¹ e₂ := fun h => hf1nB (by
    have h1 := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
    rw [h1]; exact he₂_B)
  have hne4 : e₂ ≠ P.face⁻¹ e₁ := fun h => hf2nB (by
    have := congrArg P.face h; simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [this]; exact he₁_B)
  have hne5 : P.face⁻¹ e₁ ≠ P.face⁻¹ e₂ := fun h => he_ne (P.face⁻¹.injective h)
  have hne6 : P.face e₁ ≠ P.face e₂ := fun h => he_ne (P.face.injective h)
  have hsubB : ({e₁, e₂, P.face⁻¹ e₁, P.face⁻¹ e₂} : Finset α) ⊆ B := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hsubC : ({P.face e₁, P.face e₂} : Finset α) ⊆ F \ B := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hf1F, hf1nB⟩
    · exact Finset.mem_sdiff.mpr ⟨hf2F, hf2nB⟩
  have hcardB : 4 ≤ B.card := by
    have h4 : ({e₁, e₂, P.face⁻¹ e₁, P.face⁻¹ e₂} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨he_ne, hne1, hne3⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne4, hne2⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact hne5),
        Finset.card_singleton]
    exact h4 ▸ Finset.card_le_card hsubB
  have hcardC : 2 ≤ (F \ B).card := by
    have h2 : ({P.face e₁, P.face e₂} : Finset α).card = 2 := by simp [hne6]
    exact h2 ▸ Finset.card_le_card hsubC
  have hsum : (F \ B).card + B.card = F.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ F)
  omega
private lemma _z151 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p q : Fin sides.sum) :
    PMap.bdyDart (subPMap P hP.1.1 (PMap.bdyDart P sides p)) (_z14 sides p.val)
      (q.cast (_z28 sides p.val p.isLt).symm) =
    Sum.inl (PMap.bdyDart P sides q) := by
  set d₀ := PMap.bdyDart P sides p
  set Q := subPMap P hP.1.1 d₀
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  set idx := if h0 : p.val = 0 then 0 else
    (PMap._z3 sides)[p.val - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < P.outside.card := by
    rw [hL]; dsimp only [idx]; split_ifs
    · rw [PMap._z10]; have := p.isLt; omega
    · exact _z35 _ _
  have hd₀_eq : (P.face ^ idx) P.root = d₀ := by
    by_cases hp0 : p.val = 0
    · dsimp only [d₀, idx]; rw [dif_pos hp0]; unfold PMap.bdyDart; split
      · rfl
      · rename_i k hk; omega
    · dsimp only [d₀, idx]; rw [dif_neg hp0]; unfold PMap.bdyDart; split
      · rename_i h0; omega
      · rename_i k hk; congr 2; exact _z17 rfl (by omega) _ _
  obtain ⟨h1, _, h3⟩ := _z182 P hP.1.1 d₀ hsep idx hidx_lt hd₀_eq
  unfold PMap.bdyDart
  split
  · rename_i hq0; simp only [Fin.coe_cast] at hq0
    split
    · rfl
    · omega
  · rename_i k hqk; simp only [Fin.coe_cast] at hqk
    split
    · omega
    · rename_i k' hqk'
      have hkk : k = k' := by omega
      subst hkk
      have htp := _z122 sides p.val p.isLt k (by have := q.isLt; omega)
      rw [htp]
      by_cases hkp : k < p.val
      · rw [if_pos hkp]
        have hle_idx : (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) ≤ idx := by
          dsimp only [idx]; rw [dif_neg (by omega)]
          rcases eq_or_lt_of_le (show k ≤ p.val - 1 by omega) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp (PMap._z39 sides) k (p.val - 1)
              (by rw [PMap._z2]; omega) (by rw [PMap._z2]; omega) hlt)
        exact h1 _ hle_idx
      · rw [if_neg hkp]
        have hgt_idx : idx < (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) := by
          dsimp only [idx]; split_ifs with hp0
          · have h0 : 0 ∉ PMap._z3 sides := by
              rw [mem_threePositions_iff]; rintro ⟨hlt, h3'⟩
              have := _z148 sides (by omega); omega
            by_contra hle0
            have hz : (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) = 0 := by omega
            exact h0 (hz ▸ List.getElem_mem _)
          · exact List.pairwise_iff_getElem.mp (PMap._z39 sides) (p.val - 1) k
              (by rw [PMap._z2]; omega) (by rw [PMap._z2]; omega) (by omega)
        have hlt_L : (PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) < P.outside.card := by
          rw [hL]; exact _z35 _ _
        have := h3 ((PMap._z3 sides)[k]'(by rw [PMap._z2]; omega) + 1) (by omega) (by omega)
        simpa using this
private lemma _z111 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p : Fin sides.sum) :
    (PMap.bdyFace (subPMap P hP.1.1 (PMap.bdyDart P sides p)) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card =
    (PMap.bdyFace P sides p).card + 1 := by
  set d₀ := PMap.bdyDart P sides p
  set Q := subPMap P hP.1.1 d₀
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  rw [PMap.bdyFace, _z151 hP p p]
  have hfl : Q.flip (Sum.inl d₀) = Sum.inr false := by simp [Q, subPMap, subFlip, _z15]
  rw [hfl]
  have hsc : porbit Q.face (Sum.inr false) = porbit Q.face (Sum.inl (P.flip d₀)) :=
    _z6 (Equiv.Perm.SameCycle.symm ⟨1, _z53 P hP.1.1 d₀⟩)
  rw [hsc, _z57 P hP.1.1 d₀ hsep (P.flip d₀),
    if_neg (fun h => hsep h.symm), if_pos Equiv.Perm.SameCycle.rfl,
    Finset.card_insert_of_notMem, Finset.card_map]
  · rfl
  · intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
private lemma _z228 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p q : Fin sides.sum) (hqp : q ≠ p) (h5 : (PMap.bdyFace P sides p).card = 5) :
    (PMap.bdyFace (subPMap P hP.1.1 (PMap.bdyDart P sides p)) (_z14 sides p.val)
      (q.cast (_z28 sides p.val p.isLt).symm)).card =
    (PMap.bdyFace P sides q).card := by
  set d₀ := PMap.bdyDart P sides p
  set dq := PMap.bdyDart P sides q
  set Q := subPMap P hP.1.1 d₀
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  have hne_face : PMap.bdyFace P sides q ≠ PMap.bdyFace P sides p := _z262 hP p q hqp h5
  have hnot_sc_e0 : ¬ P.face.SameCycle (P.flip dq) (P.flip d₀) := fun h =>
    hne_face (_z6 h)
  have hne_d0 : dq ≠ d₀ := fun h => hnot_sc_e0 (by rw [h])
  have hne_e0 : dq ≠ P.flip d₀ := fun h =>
    PMap._z45 hP.1 (PMap._z63 P sides p) (h ▸ PMap._z63 P sides q)
  have hnot_sc_d0 : ¬ P.face.SameCycle (P.flip dq) d₀ := fun h =>
    PMap._z45 hP.1 (PMap._z63 P sides q)
      (mem_porbit.mpr ((mem_porbit.mp (PMap._z63 P sides p)).trans h.symm))
  rw [PMap.bdyFace, _z151 hP p q]
  have hfl : Q.flip (Sum.inl dq) = Sum.inl (P.flip dq) := by
    simp [Q, subPMap, subFlip, _z15, hne_d0, hne_e0]
  rw [hfl, _z57 P hP.1.1 d₀ hsep (P.flip dq),
    if_neg hnot_sc_d0, if_neg hnot_sc_e0, Finset.card_map]
  rfl
private lemma _z181 {P : PMap α} {sides : List ℕ} (hP : P.IsKPatch sides)
    (p : Fin sides.sum) (h5 : (PMap.bdyFace P sides p).card = 5) :
    (subPMap P hP.1.1 (PMap.bdyDart P sides p)).IsKPatch (_z14 sides p.val) := by
  set d₀ := PMap.bdyDart P sides p
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hP.1 d₀
  have hL : P.outside.card = (_z0 sides).length := _z49 hP
  set idx := if h0 : p.val = 0 then 0 else
    (PMap._z3 sides)[p.val - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < P.outside.card := by
    rw [hL]; dsimp only [idx]; split_ifs
    · rw [PMap._z10]; have := p.isLt; omega
    · exact _z35 _ _
  have hd₀_eq : (P.face ^ idx) P.root = d₀ := by
    by_cases hp0 : p.val = 0
    · dsimp only [d₀, idx]; rw [dif_pos hp0]; unfold PMap.bdyDart; split
      · rfl
      · rename_i k hk; omega
    · dsimp only [d₀, idx]; rw [dif_neg hp0]; unfold PMap.bdyDart; split
      · rename_i h0; omega
      · rename_i k hk; congr 2; exact _z17 rfl (by omega) _ _
  refine ⟨_z138 P hP.1 d₀ (PMap._z63 P sides p) h5, ?_⟩
  rw [_z241 P hP.1.1 d₀ hsep idx hidx_lt hd₀_eq, hP.2]
  exact (_z147 sides p.val p.isLt).symm
private lemma _z218 {β : Type} [Fintype β] [DecidableEq β]
    {P : PMap α} {Q : PMap β} (hP1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d)
    (hQ1 : ∀ d, Q.flip (Q.flip d) = d ∧ Q.flip d ≠ d) (d₀ : α)
    (e : α ≃ β) (hf : ∀ d, e (P.flip d) = Q.flip (e d)) (ht : ∀ d, e (P.turn d) = Q.turn (e d))
    (hr : e P.root = Q.root) :
    (subPMap P hP1 d₀).Iso (subPMap Q hQ1 (e d₀)) := by
  refine ⟨Equiv.sumCongr e (Equiv.refl Bool), ?_, ?_, by simp [subPMap, hr]⟩
  · intro x; cases x with
    | inr b => cases b <;> simp [subPMap, subFlip, _z15, hf]
    | inl d =>
      by_cases h1 : d = d₀
      · subst h1; simp [subPMap, subFlip, _z15]
      · by_cases h2 : d = P.flip d₀
        · subst h2; simp [subPMap, subFlip, _z15, h1, hf, (hQ1 (e d₀)).2]
        · have he1 : e d ≠ e d₀ := fun h => h1 (e.injective h)
          have he2 : e d ≠ Q.flip (e d₀) := fun h => h2 (e.injective (h.trans (hf d₀).symm))
          simp [subPMap, subFlip, _z15, h1, h2, he1, he2, hf]
  · intro x; cases x with
    | inr b => cases b <;> simp [subPMap, subTurn]
    | inl d => simp [subPMap, subTurn, ht]
private abbrev ConDart (Q : PMap α) (w₀ : α) : Type :=
  { d : α // d ≠ w₀ ∧ d ≠ Q.turn w₀ }
private lemma _z135 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) :
    Q.turn (Q.turn w₀) = w₀ ∧
    Q.turn w₀ ≠ w₀ ∧
    Q.flip (Q.turn w₀) ≠ w₀ ∧
    Q.flip (Q.turn w₀) ≠ Q.turn w₀ ∧
    Q.flip w₀ ≠ w₀ ∧
    Q.flip w₀ ≠ Q.turn w₀ ∧
    Q.flip (Q.turn w₀) ≠ Q.flip w₀ ∧
    Q.root ≠ Q.turn w₀ ∧
    Q.face (Q.flip (Q.turn w₀)) = w₀ ∧
    Q.face (Q.flip w₀) = Q.turn w₀ ∧
    ¬ Q.turn.SameCycle (Q.flip (Q.turn w₀)) (Q.flip w₀) := by
  have hinv : Q.turn (Q.turn w₀) = w₀ := by
    have h2 := _z13 Q.turn w₀
    change (Q.turn ^ Q.deg w₀) w₀ = w₀ at h2
    rw [hdeg, pow_two, Equiv.Perm.mul_apply] at h2; exact h2
  have hw1_ne : Q.turn w₀ ≠ w₀ := PMap._z75 hQ w₀
  have hu0_ne0 : Q.flip (Q.turn w₀) ≠ w₀ := fun h => by
    have hfw : Q.flip w₀ = Q.turn w₀ := (congrArg Q.flip h).symm.trans (hQ.1 (Q.turn w₀)).1
    exact hQ.2.1 w₀ (by rw [hfw]; exact ⟨1, by simp⟩)
  have hu0_ne1 : Q.flip (Q.turn w₀) ≠ Q.turn w₀ := (hQ.1 (Q.turn w₀)).2
  have hv0_ne0 : Q.flip w₀ ≠ w₀ := (hQ.1 w₀).2
  have hv0_ne1 : Q.flip w₀ ≠ Q.turn w₀ := fun h =>
    hQ.2.1 w₀ (by rw [h]; exact ⟨1, by simp⟩)
  have hu0_ne_v0 : Q.flip (Q.turn w₀) ≠ Q.flip w₀ := fun h => hw1_ne (Q.flip.injective h)
  have hroot_ne1 : Q.root ≠ Q.turn w₀ := fun h => by
    have hsc_f : Q.face.SameCycle w₀ (Q.turn w₀) :=
      (mem_porbit.mp hw₀_out).symm.trans (h ▸ Equiv.Perm.SameCycle.rfl)
    have hsc_t : Q.turn.SameCycle w₀ (Q.turn w₀) := ⟨1, by simp⟩
    exact hw1_ne (hQ.2.2.2.2.2.2.2.1 w₀ (Q.turn w₀) hsc_f hsc_t).symm
  have hfu0 : Q.face (Q.flip (Q.turn w₀)) = w₀ := by
    change Q.turn (Q.flip (Q.flip (Q.turn w₀))) = w₀; rw [(hQ.1 _).1, hinv]
  have hfv0 : Q.face (Q.flip w₀) = Q.turn w₀ := by
    change Q.turn (Q.flip (Q.flip w₀)) = Q.turn w₀; rw [(hQ.1 _).1]
  have hnot_sc : ¬ Q.turn.SameCycle (Q.flip (Q.turn w₀)) (Q.flip w₀) := fun h =>
    hw1_ne (hQ.2.2.1 (Q.turn w₀) w₀ ⟨1, by simp [hinv]⟩ h)
  exact ⟨hinv, hw1_ne, hu0_ne0, hu0_ne1, hv0_ne0, hv0_ne1, hu0_ne_v0, hroot_ne1, hfu0, hfv0, hnot_sc⟩
private def _z34 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) (x : ConDart Q w₀) : ConDart Q w₀ :=
  let hc := _z135 Q hQ w₀ hw₀_out hdeg
  if h1 : x.val = Q.flip (Q.turn w₀) then ⟨Q.flip w₀, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  else if h2 : x.val = Q.flip w₀ then ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  else ⟨Q.flip x.val,
    fun h => h2 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h)),
    fun h => h1 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h))⟩
private lemma _z236 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) :
    ∀ x : ConDart Q w₀,
      _z34 Q hQ w₀ hw₀_out hdeg (_z34 Q hQ w₀ hw₀_out hdeg x) = x ∧
      _z34 Q hQ w₀ hw₀_out hdeg x ≠ x := by
  have hc := _z135 Q hQ w₀ hw₀_out hdeg
  have hu_ne_v : Q.flip (Q.turn w₀) ≠ Q.flip w₀ := hc.2.2.2.2.2.2.1
  intro x
  by_cases h1 : x.val = Q.flip (Q.turn w₀)
  · have hv : _z34 Q hQ w₀ hw₀_out hdeg x = ⟨Q.flip w₀, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩ := by
      simp [_z34, h1]
    rw [hv]
    refine ⟨Subtype.ext (by simp [_z34, hu_ne_v.symm, h1]),
      fun h => hu_ne_v (h1 ▸ (congrArg Subtype.val h).symm)⟩
  · by_cases h2 : x.val = Q.flip w₀
    · have hu : _z34 Q hQ w₀ hw₀_out hdeg x = ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩ := by
        simp [_z34, h1, h2]
      rw [hu]
      refine ⟨Subtype.ext (by simp [_z34, h2]),
        fun h => hu_ne_v ((congrArg Subtype.val h).trans h2)⟩
    · have hf : _z34 Q hQ w₀ hw₀_out hdeg x = ⟨Q.flip x.val,
          fun h => h2 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h)),
          fun h => h1 ((hQ.1 x.val).1.symm.trans (congrArg Q.flip h))⟩ := by
        simp [_z34, h1, h2]
      have hf1 : Q.flip x.val ≠ Q.flip (Q.turn w₀) := fun h => x.2.2 (Q.flip.injective h)
      have hf2 : Q.flip x.val ≠ Q.flip w₀ := fun h => x.2.1 (Q.flip.injective h)
      rw [hf]
      refine ⟨Subtype.ext (by simp [_z34, hf1, hf2, (hQ.1 x.val).1]),
        fun h => (hQ.1 x.val).2 (congrArg Subtype.val h)⟩
private def conFlip (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) : Equiv.Perm (ConDart Q w₀) :=
  { toFun := _z34 Q hQ w₀ hw₀_out hdeg
    invFun := _z34 Q hQ w₀ hw₀_out hdeg
    left_inv := fun x => (_z236 Q hQ w₀ hw₀_out hdeg x).1
    right_inv := fun x => (_z236 Q hQ w₀ hw₀_out hdeg x).1 }
private def conTurn (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hdeg : Q.deg w₀ = 2) : Equiv.Perm (ConDart Q w₀) :=
  let hinv := (_z135 Q hQ w₀ hw₀_out hdeg).1
  { toFun := fun x => ⟨Q.turn x.val,
      fun h => x.2.2 (Q.turn.injective (h.trans hinv.symm)),
      fun h => x.2.1 (Q.turn.injective h)⟩
    invFun := fun x => ⟨Q.turn⁻¹ x.val,
      fun h => x.2.2 (by
        have h1 : Q.turn (Q.turn⁻¹ x.val) = x.val := by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        rw [h] at h1; exact h1.symm),
      fun h => x.2.1 (by
        have h1 : Q.turn (Q.turn⁻¹ x.val) = x.val := by rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        rw [h, hinv] at h1; exact h1.symm)⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp) }
private def conPMap (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2) :
    PMap (ConDart Q w₀) :=
  { flip := conFlip Q hQ w₀ hw₀_out hdeg
    turn := conTurn Q hQ w₀ hw₀_out hdeg
    root := ⟨Q.root, hw₀_ne.symm, (_z135 Q hQ w₀ hw₀_out hdeg).2.2.2.2.2.2.2.1⟩ }
private lemma _z192 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2) :
    ∀ x, (conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).flip
        ((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).flip x) = x ∧
      (conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).flip x ≠ x :=
  _z236 Q hQ w₀ hw₀_out hdeg
private lemma _z90 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2)
    (x y : ConDart Q w₀) :
    (conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn.SameCycle x y ↔ Q.turn.SameCycle x.val y.val := by
  have hzpow : ∀ (k : ℤ) (z : ConDart Q w₀),
      (((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn ^ k) z).val = (Q.turn ^ k) z.val := by
    intro k z
    induction k using Int.induction_on generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih ((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn z)
    | pred n ih =>
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih ((conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg).turn⁻¹ z)
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (hzpow k x).symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext ((hzpow k x).trans hk)⟩
private lemma _z195 (Q : PMap α) (hQ : Q.IsBasePatch) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2) :
    let hc := _z135 Q hQ w₀ hw₀_out hdeg
    let P := conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg
    (subPMap P (_z192 Q hQ w₀ hw₀_out hw₀_ne hdeg) ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩).Iso Q := by
  intro hc P
  set u₀ : ConDart Q w₀ := ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  set v₀ : ConDart Q w₀ := ⟨Q.flip w₀, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  have hflip_u0 : P.flip u₀ = v₀ := Subtype.ext (by simp [P, conPMap, conFlip, _z34, u₀, v₀])
  let e : ConDart Q w₀ ⊕ Bool ≃ α :=
    { toFun := fun x => match x with
        | Sum.inl d => d.val
        | Sum.inr false => Q.turn w₀
        | Sum.inr true => w₀
      invFun := fun d =>
        if h0 : d = w₀ then Sum.inr true
        else if h1 : d = Q.turn w₀ then Sum.inr false
        else Sum.inl ⟨d, h0, h1⟩
      left_inv := fun x => by
        cases x with
        | inl d => simp [d.2.1, d.2.2]
        | inr b => cases b <;> simp [hc.2.1]
      right_inv := fun d => by
        by_cases h0 : d = w₀
        · dsimp only; rw [dif_pos h0]; exact h0.symm
        · by_cases h1 : d = Q.turn w₀
          · dsimp only; rw [dif_neg h0, dif_pos h1]; exact h1.symm
          · dsimp only; rw [dif_neg h0, dif_neg h1] }
  refine ⟨e, ?_, ?_, rfl⟩
  · intro x; cases x with
    | inr b =>
      cases b with
      | false => change u₀.val = Q.flip (Q.turn w₀); rfl
      | true => change (P.flip u₀).val = Q.flip w₀; rw [hflip_u0]
    | inl d =>
      by_cases h1 : d = u₀
      · subst h1
        change e (_z15 P u₀ (Sum.inl u₀)) = Q.flip u₀.val
        rw [_z15, if_pos rfl]
        change Q.turn w₀ = Q.flip (Q.flip (Q.turn w₀)); exact (hQ.1 _).1.symm
      · by_cases h2 : d = P.flip u₀
        · subst h2
          change e (_z15 P u₀ (Sum.inl (P.flip u₀))) = Q.flip (P.flip u₀).val
          rw [_z15, if_neg h1, if_pos rfl, hflip_u0]
          change w₀ = Q.flip (Q.flip w₀); exact (hQ.1 w₀).1.symm
        · have hd1 : d.val ≠ Q.flip (Q.turn w₀) := fun h => h1 (Subtype.ext h)
          have hd2 : d.val ≠ Q.flip w₀ := fun h => h2 (by rw [hflip_u0]; exact Subtype.ext h)
          change e (_z15 P u₀ (Sum.inl d)) = Q.flip d.val
          rw [_z15, if_neg h1, if_neg h2]
          change (_z34 Q hQ w₀ hw₀_out hdeg d).val = Q.flip d.val
          simp [_z34, hd1, hd2]
  · intro x; cases x with
    | inr b =>
      cases b with
      | false => change w₀ = Q.turn (Q.turn w₀); exact hc.1.symm
      | true => rfl
    | inl d => rfl
private lemma _z254 (b2 : StageB2Ops) (Q : PMap α) (hQ : Q.IsBasePatch)
    (hL4 : 4 ≤ Q.outside.card) (w₀ : α)
    (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2)
    (h6 : (porbit Q.face (Q.flip w₀)).card = 6) :
    let hc := _z135 Q hQ w₀ hw₀_out hdeg
    let P := conPMap Q hQ w₀ hw₀_out hw₀_ne hdeg
    P.IsBasePatch ∧ (porbit P.face (P.flip ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩)).card = 5 := by
  intro hc P
  set d₀ : ConDart Q w₀ := ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  set e₀ : ConDart Q w₀ := P.flip d₀
  have he₀_val : e₀.val = Q.flip w₀ := by simp [e₀, P, conPMap, conFlip, _z34, d₀]
  have hA1 := _z192 Q hQ w₀ hw₀_out hw₀_ne hdeg
  set S := subPMap P hA1 d₀
  have hiso : S.Iso Q := _z195 Q hQ w₀ hw₀_out hw₀_ne hdeg
  have hS : S.IsBasePatch := PMap._z132 (PMap.iso_symm hiso) hQ
  have hsep : ¬ P.face.SameCycle d₀ e₀ := by
    intro h
    have hscS : S.face.SameCycle (Sum.inl d₀) (Sum.inl e₀) := (_z27 P hA1 d₀ d₀ e₀).mpr h
    rcases hiso with ⟨e, hf, ht, hr⟩
    have hfc := PMap._z71 hf ht
    have hscQ : Q.face.SameCycle (e (Sum.inl d₀)) (e (Sum.inl e₀)) := (_z23 e _ _ hfc _ _).mp hscS
    have h1 : S.face.SameCycle (Sum.inl d₀) (Sum.inr true) := ⟨1, _z48 P hA1 d₀⟩
    have h2 : S.face.SameCycle (Sum.inl e₀) (Sum.inr false) := ⟨1, _z53 P hA1 d₀⟩
    have hfl : S.flip (Sum.inr true) = Sum.inl e₀ := by simp [S, subPMap, subFlip, _z15, e₀]
    exact PMap._z72 hS (Sum.inr true) (h1.symm.trans hscS |> fun h' => hfl ▸ h')
  have hd₀_out : d₀ ∈ P.outside := by
    have hstepQ : ∀ x : ConDart Q w₀, x ≠ d₀ → x ≠ e₀ →
        (P.face x).val = Q.face x.val := by
      intro x hx1 hx2
      have h1 : x.val ≠ Q.flip (Q.turn w₀) := fun h => hx1 (Subtype.ext h)
      have h2 : x.val ≠ Q.flip w₀ := fun h => hx2 (Subtype.ext (h.trans he₀_val.symm))
      change Q.turn (_z34 Q hQ w₀ hw₀_out hdeg x).val = Q.turn (Q.flip x.val)
      simp [_z34, h1, h2]
    have hstep_d0 : (P.face d₀).val = Q.face w₀ := by
      change Q.turn e₀.val = Q.turn (Q.flip w₀); rw [he₀_val]
    have hQ_to_P : ∀ (m : ℕ), ∃ (z : ConDart Q w₀), P.face.SameCycle P.root z ∧
        ((Q.face ^ m) Q.root = z.val ∨ ((Q.face ^ m) Q.root = w₀ ∧ z = d₀)) := by
      intro m; induction m with
      | zero => exact ⟨P.root, Equiv.Perm.SameCycle.rfl, Or.inl rfl⟩
      | succ m ih =>
        rcases ih with ⟨z, hscz, hz | ⟨hwm, rfl⟩⟩
        · rw [pow_succ', Equiv.Perm.mul_apply, hz]
          by_cases hzd : z = d₀
          · subst hzd; exact ⟨d₀, hscz, Or.inr ⟨hc.2.2.2.2.2.2.2.2.1, rfl⟩⟩
          · by_cases hze : z = e₀
            · exfalso
              have hzm : (Q.face ^ m) Q.root = Q.flip w₀ := hz.trans (hze ▸ he₀_val)
              exact PMap._z45 hQ hw₀_out
                (hzm ▸ mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
            · exact ⟨P.face z, hscz.trans ⟨1, rfl⟩, Or.inl (hstepQ z hzd hze).symm⟩
        · rw [pow_succ', Equiv.Perm.mul_apply, hwm]
          exact ⟨P.face d₀, hscz.trans ⟨1, rfl⟩, Or.inl hstep_d0.symm⟩
    obtain ⟨m, _, hm⟩ := (_z42 Q.face Q.root).exists_pow_eq (_z11 Q.face Q.root) hw₀_out
    rcases hQ_to_P m with ⟨z, hscz, hz | ⟨_, rfl⟩⟩
    · exfalso; exact z.2.1 (hz.symm.trans hm)
    · exact mem_porbit.mpr hscz
  have hcard_e0 : (porbit P.face e₀).card = 5 := by
    have hstepQ : ∀ x : ConDart Q w₀, x ≠ d₀ → x ≠ e₀ → (P.face x).val = Q.face x.val := by
      intro x hx1 hx2
      have h1 : x.val ≠ Q.flip (Q.turn w₀) := fun h => hx1 (Subtype.ext h)
      have h2 : x.val ≠ Q.flip w₀ := fun h => hx2 (Subtype.ext (h.trans he₀_val.symm))
      change Q.turn (_z34 Q hQ w₀ hw₀_out hdeg x).val = Q.turn (Q.flip x.val)
      simp [_z34, h1, h2]
    have hstep_e0 : (P.face e₀).val = Q.face (Q.turn w₀) := by
      change Q.turn (P.flip e₀).val = Q.turn (Q.flip (Q.turn w₀))
      rw [show P.flip e₀ = d₀ from (hA1 d₀).1]
    have hmem_map : porbit Q.face (Q.flip w₀) =
        insert (Q.turn w₀) ((porbit P.face e₀).map ⟨Subtype.val, Subtype.val_injective⟩) := by
      have hfwd : ∀ n : ℕ, ((P.face ^ n) e₀).val ∈ porbit Q.face (Q.flip w₀) := by
        intro n; induction n with
        | zero => simp only [pow_zero, Equiv.Perm.one_apply, he₀_val]; exact _z11 _ _
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          set z := (P.face ^ n) e₀
          by_cases hzd : z = d₀
          · exfalso
            have hsc1 : P.face.SameCycle e₀ d₀ := hzd ▸ (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
            exact hsep hsc1.symm
          · by_cases hze : z = e₀
            · rw [hze, hstep_e0]
              rw [mem_porbit]
              have : Q.face (Q.flip w₀) = Q.turn w₀ := hc.2.2.2.2.2.2.2.2.2.1
              exact ⟨(2 : ℕ), by rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply, this]⟩
            · rw [hstepQ z hzd hze]
              rw [mem_porbit] at ih ⊢; exact ih.trans ⟨1, rfl⟩
      have hbwd : ∀ n : ℕ, (Q.face ^ n) (Q.flip w₀) = Q.turn w₀ ∨
          ∃ z ∈ porbit P.face e₀, (Q.face ^ n) (Q.flip w₀) = z.val := by
        intro n; induction n with
        | zero => exact Or.inr ⟨e₀, _z11 _ _, he₀_val.symm⟩
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h1 | ⟨z, hz, h2⟩
          · rw [h1]; exact Or.inr ⟨P.face e₀, mem_porbit.mpr ⟨1, rfl⟩, hstep_e0.symm⟩
          · rw [h2]
            by_cases hze : z = e₀
            · rw [hze, he₀_val]; exact Or.inl hc.2.2.2.2.2.2.2.2.2.1
            · by_cases hzd : z = d₀
              · subst hzd; exact absurd (mem_porbit.mp hz).symm hsep
              · exact Or.inr ⟨P.face z, mem_porbit.mpr ((mem_porbit.mp hz).trans ⟨1, rfl⟩), (hstepQ z hzd hze).symm⟩
      ext y
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hy
        obtain ⟨n, _, rfl⟩ := (_z42 Q.face (Q.flip w₀)).exists_pow_eq (_z11 _ _) hy
        exact hbwd n |> fun h => h.imp id (fun ⟨z, hz, hzy⟩ => ⟨z, hz, hzy.symm⟩)
      · rintro (rfl | ⟨z, hz, rfl⟩)
        · exact mem_porbit.mpr ⟨1, hc.2.2.2.2.2.2.2.2.2.1⟩
        · obtain ⟨n, _, rfl⟩ := (_z42 P.face e₀).exists_pow_eq (_z11 _ _) hz
          exact hfwd n
    have hnot : Q.turn w₀ ∉ (porbit P.face e₀).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro h; rcases Finset.mem_map.mp h with ⟨z, _, hz⟩; exact z.2.2 hz
    rw [hmem_map, Finset.card_insert_of_notMem hnot, Finset.card_map] at h6
    omega
  have hA2 : ∀ x, ¬ P.turn.SameCycle x (P.flip x) := by
    intro x
    rw [_z90]
    by_cases h1 : x = d₀
    · subst h1; rw [he₀_val]; exact hc.2.2.2.2.2.2.2.2.2.2
    · by_cases h2 : x = e₀
      · subst h2; rw [show P.flip e₀ = d₀ from (hA1 d₀).1, he₀_val]
        exact fun h => hc.2.2.2.2.2.2.2.2.2.2 h.symm
      · have hfl : (P.flip x).val = Q.flip x.val := by
          have hx1 : x.val ≠ Q.flip (Q.turn w₀) := fun h => h1 (Subtype.ext h)
          have hx2 : x.val ≠ Q.flip w₀ := fun h => h2 (Subtype.ext (h.trans he₀_val.symm))
          simp [P, conPMap, conFlip, _z34, hx1, hx2]
        rw [hfl]; exact hQ.2.1 x.val
  have hA3 : ∀ x y, P.turn.SameCycle x y → P.turn.SameCycle (P.flip x) (P.flip y) → x = y := by
    have hno_adj := b2.deg2_neighbors_not_adj Q hQ hL4 w₀ hw₀_out hdeg
    have hfl_other : ∀ z : ConDart Q w₀, z ≠ d₀ → z ≠ e₀ → (P.flip z).val = Q.flip z.val := by
      intro z hz1 hz2
      have h1 : z.val ≠ Q.flip (Q.turn w₀) := fun h => hz1 (Subtype.ext h)
      have h2 : z.val ≠ Q.flip w₀ := fun h => hz2 (Subtype.ext (h.trans he₀_val.symm))
      simp [P, conPMap, conFlip, _z34, h1, h2]
    intro x y hxy hfxy
    rw [_z90] at hxy hfxy
    by_cases hx1 : x = d₀
    · subst hx1
      by_cases hy1 : y = d₀
      · exact hy1.symm
      · by_cases hy2 : y = e₀
        · subst hy2; exact absurd ((_z90 Q hQ w₀ hw₀_out hw₀_ne hdeg d₀ e₀).mpr hxy) (hA2 d₀)
        · exfalso; rw [hfl_other y hy1 hy2, he₀_val] at hfxy
          exact hno_adj ⟨Q.flip y.val, hfxy.symm, by rw [(hQ.1 y.val).1]; exact hxy.symm⟩
    · by_cases hx2 : x = e₀
      · subst hx2
        by_cases hy2 : y = e₀
        · exact hy2.symm
        · by_cases hy1 : y = d₀
          · subst hy1; exact absurd ((_z90 Q hQ w₀ hw₀_out hw₀_ne hdeg d₀ e₀).mpr hxy.symm) (hA2 d₀)
          · exfalso; rw [show P.flip e₀ = d₀ from (hA1 d₀).1, hfl_other y hy1 hy2] at hfxy
            rw [he₀_val] at hxy
            exact hno_adj ⟨y.val, hxy.symm, hfxy.symm⟩
      · by_cases hy1 : y = d₀
        · subst hy1; exfalso; rw [hfl_other x hx1 hx2, he₀_val] at hfxy
          exact hno_adj ⟨Q.flip x.val, hfxy, by rw [(hQ.1 x.val).1]; exact hxy⟩
        · by_cases hy2 : y = e₀
          · subst hy2; exfalso; rw [hfl_other x hx1 hx2, show P.flip e₀ = d₀ from (hA1 d₀).1] at hfxy
            rw [he₀_val] at hxy
            exact hno_adj ⟨x.val, hxy, hfxy⟩
          · rw [hfl_other x hx1 hx2, hfl_other y hy1 hy2] at hfxy
            exact Subtype.ext (hQ.2.2.1 x.val y.val hxy hfxy)
  have hS_adj_inl : ∀ a b : ConDart Q w₀, S.adj (Sum.inl a) (Sum.inl b) → P.adj a b := by
    intro a b hadj
    rcases hadj with hturn | hfl
    · exact Or.inl ((_z5 P a b).mp hturn)
    · by_cases ha1 : a = d₀
      · subst ha1; simp [S, subPMap, subFlip, _z15] at hfl
      · by_cases ha2 : a = e₀
        · subst ha2; simp [S, subPMap, subFlip, _z15, ha1, e₀] at hfl
        · simp [S, subPMap, subFlip, _z15, ha1, ha2, e₀] at hfl
          exact Or.inr hfl
  have hA4 : ∀ x y : ConDart Q w₀, Relation.ReflTransGen P.adj x y := by
    intro x y
    have hwalk := hS.2.2.2.2.2.1 (Sum.inr true) (Sum.inl x) (Sum.inl y)
      (fun h => _z7 P x true h.symm)
      (fun h => _z7 P y true h.symm)
    have hgen : ∀ a b : ConDart Q w₀ ⊕ Bool, Relation.ReflTransGen (S.avoid (Sum.inr true)) a b →
        ∀ a' b', a = Sum.inl a' → b = Sum.inl b' → Relation.ReflTransGen P.adj a' b' := by
      intro a b hw
      induction hw with
      | refl => intro a' b' h1 h2; rw [Sum.inl.inj (h1.symm.trans h2)]
      | tail hw' hstep ih =>
        intro a' b' h1 h2
        rename_i u v
        cases u with
        | inr bb => exact absurd (_z25 P true bb) hstep.1
        | inl u' =>
          subst h2
          exact (ih a' u' h1 rfl).tail (hS_adj_inl u' b' hstep.2.2)
    exact hgen _ _ hwalk x y rfl rfl
  have hA5 : 3 ≤ (porbits P.turn).card := by
    have hcard_S : (porbits S.turn).card = (porbits Q.turn).card := by
      rcases hiso with ⟨e, _, ht, _⟩
      exact _z94 e S.turn Q.turn ht
    have hcard_P : (porbits S.turn).card = (porbits P.turn).card + 1 := _z97 P
    have hle : Q.outside.card ≤ (porbits Q.turn).card := by
      classical
      have hinj : Set.InjOn (porbit Q.turn) (Q.outside : Set α) := by
        intro a ha b hb hab
        have hsc_t : Q.turn.SameCycle a b := mem_porbit.mp (hab ▸ _z11 Q.turn b)
        have hsc_f : Q.face.SameCycle a b := (mem_porbit.mp ha).symm.trans (mem_porbit.mp hb)
        exact hQ.2.2.2.2.2.2.2.1 a b hsc_f hsc_t
      have hsub : Q.outside.image (porbit Q.turn) ⊆ porbits Q.turn := by
        intro O hO; rcases Finset.mem_image.mp hO with ⟨d, _, rfl⟩; exact _z21 Q.turn d
      calc Q.outside.card = (Q.outside.image (porbit Q.turn)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (porbits Q.turn).card := Finset.card_le_card hsub
    omega
  have hA6 : ∀ v x y : ConDart Q w₀, ¬ P.turn.SameCycle v x → ¬ P.turn.SameCycle v y →
      Relation.ReflTransGen (P.avoid v) x y := by
    intro v x y hvx hvy
    have hwalk := hS.2.2.2.2.2.1 (Sum.inl v) (Sum.inl x) (Sum.inl y)
      (fun h => hvx ((_z5 P v x).mp h))
      (fun h => hvy ((_z5 P v y).mp h))
    by_cases hvd : P.turn.SameCycle v d₀
    · have hve : ¬ P.turn.SameCycle v e₀ := fun h => hA2 d₀ (hvd.symm.trans h)
      let proj : ConDart Q w₀ ⊕ Bool → ConDart Q w₀
        | Sum.inl z => z
        | Sum.inr _ => e₀
      have hstep_proj : ∀ a b, S.avoid (Sum.inl v) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b ⟨ha, hb, hadj⟩
        cases a with
        | inl a' => cases b with
          | inl b' =>
            exact Relation.ReflTransGen.single
              ⟨fun h => ha ((_z5 P v a').mpr h),
               fun h => hb ((_z5 P v b').mpr h),
               hS_adj_inl a' b' hadj⟩
          | inr bb =>
            rcases hadj with hturn | hfl
            · exact absurd hturn (_z7 P a' bb)
            · by_cases ha1 : a' = d₀
              · subst ha1; exact absurd ((_z5 P v d₀).mpr hvd) ha
              · by_cases ha2 : a' = e₀
                · subst ha2; exact Relation.ReflTransGen.refl
                · simp [S, subPMap, subFlip, _z15, ha1, ha2, e₀] at hfl
        | inr bb => cases b with
          | inr bb2 => exact Relation.ReflTransGen.refl
          | inl b' =>
            rcases hadj with hturn | hfl
            · exact absurd hturn.symm (_z7 P b' bb)
            · cases bb
              · simp [S, subPMap, subFlip, _z15] at hfl; subst hfl
                exact absurd ((_z5 P v d₀).mpr hvd) hb
              · simp [S, subPMap, subFlip, _z15, e₀] at hfl; subst hfl
                exact Relation.ReflTransGen.refl
      have hgen : ∀ a b, Relation.ReflTransGen (S.avoid (Sum.inl v)) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b hw; induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact ih.trans (hstep_proj _ _ hs)
      exact hgen _ _ hwalk
    · let proj : ConDart Q w₀ ⊕ Bool → ConDart Q w₀
        | Sum.inl z => z
        | Sum.inr _ => d₀
      have hstep_proj : ∀ a b, S.avoid (Sum.inl v) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b ⟨ha, hb, hadj⟩
        cases a with
        | inl a' => cases b with
          | inl b' =>
            exact Relation.ReflTransGen.single
              ⟨fun h => ha ((_z5 P v a').mpr h),
               fun h => hb ((_z5 P v b').mpr h),
               hS_adj_inl a' b' hadj⟩
          | inr bb =>
            rcases hadj with hturn | hfl
            · exact absurd hturn (_z7 P a' bb)
            · by_cases ha1 : a' = d₀
              · subst ha1; exact Relation.ReflTransGen.refl
              · by_cases ha2 : a' = e₀
                · subst ha2
                  exact Relation.ReflTransGen.single
                    ⟨fun h => ha ((_z5 P v e₀).mpr h), hvd, Or.inr (hA1 d₀).1⟩
                · simp [S, subPMap, subFlip, _z15, ha1, ha2, e₀] at hfl
        | inr bb => cases b with
          | inr bb2 => exact Relation.ReflTransGen.refl
          | inl b' =>
            rcases hadj with hturn | hfl
            · exact absurd hturn.symm (_z7 P b' bb)
            · cases bb
              · simp [S, subPMap, subFlip, _z15] at hfl; subst hfl
                exact Relation.ReflTransGen.refl
              · simp [S, subPMap, subFlip, _z15, e₀] at hfl; subst hfl
                exact Relation.ReflTransGen.single
                  ⟨hvd, fun h => hb ((_z5 P v e₀).mpr h), Or.inr rfl⟩
      have hgen : ∀ a b, Relation.ReflTransGen (S.avoid (Sum.inl v)) a b →
          Relation.ReflTransGen (P.avoid v) (proj a) (proj b) := by
        intro a b hw; induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact ih.trans (hstep_proj _ _ hs)
      exact hgen _ _ hwalk
  have hA7 : (porbits P.turn).card + (porbits P.face).card = Fintype.card (ConDart Q w₀) / 2 + 2 := by
    have h7S := hS.2.2.2.2.2.2.1
    change (porbits (subTurn P)).card + (porbits S.face).card = Fintype.card (ConDart Q w₀ ⊕ Bool) / 2 + 2 at h7S
    rw [_z97, _z129 P hA1 d₀ hsep, Fintype.card_sum, Fintype.card_bool] at h7S
    omega
  have hA8 : ∀ x y : ConDart Q w₀, P.face.SameCycle x y → P.turn.SameCycle x y → x = y := fun x y hf ht =>
    Sum.inl.inj (hS.2.2.2.2.2.2.2.1 (Sum.inl x) (Sum.inl y)
      ((_z27 P hA1 d₀ x y).mpr hf) ((_z5 P x y).mpr ht))
  have hA9 : ∀ x : ConDart Q w₀, P.deg x = 3 ∨ (P.deg x = 2 ∧ ∃ y ∈ P.outside, P.turn.SameCycle x y) := by
    intro x
    have h9S := hS.2.2.2.2.2.2.2.2.1 (Sum.inl x)
    rw [_z157] at h9S
    rcases h9S with h3 | ⟨h2, y, hyout, hty⟩
    · exact Or.inl h3
    · cases y with
      | inr b => exact absurd hty (_z7 P x b)
      | inl z =>
        refine Or.inr ⟨h2, z, ?_, (_z5 P x z).mp hty⟩
        rw [PMap.outside, mem_porbit] at hyout ⊢
        exact (_z27 P hA1 d₀ P.root z).mp hyout
  have hA10 : ∀ F ∈ P.inside, F.card = 5 ∨ F.card = 6 := by
    intro F hFin
    rw [PMap.inside, Finset.mem_erase] at hFin
    rcases Finset.mem_image.mp hFin.2 with ⟨x, _, rfl⟩
    have hnot_root : ¬ P.face.SameCycle x P.root := fun h =>
      hFin.1 (_z6 h)
    have hnot_d0 : ¬ P.face.SameCycle x d₀ := fun h =>
      hnot_root (h.trans (mem_porbit.mp hd₀_out).symm)
    by_cases hxe : P.face.SameCycle x e₀
    · left; rw [_z6 hxe, hcard_e0]
    · have hSin : porbit S.face (Sum.inl x) ∈ S.inside := by
        rw [PMap.inside, Finset.mem_erase]
        refine ⟨fun h => ?_, _z21 S.face _⟩
        have hmem : Sum.inl x ∈ S.outside := h ▸ _z11 S.face (Sum.inl x)
        exact hnot_root ((_z27 P hA1 d₀ P.root x).mp (mem_porbit.mp hmem)).symm
      have h10S := hS.2.2.2.2.2.2.2.2.2 _ hSin
      rw [_z57 P hA1 d₀ hsep x, if_neg hnot_d0, if_neg hxe, Finset.card_map] at h10S
      exact h10S
  exact ⟨⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩, hcard_e0⟩
private lemma _z252 {l₁ l₂ : List ℕ} {idx : ℕ}
    (hlen : l₁.length = l₂.length) (hidx : idx < l₁.length)
    (heq : l₁.take (idx + 1) ++ [2] ++ l₁.drop (idx + 1) =
      l₂.take (idx + 1) ++ [2] ++ l₂.drop (idx + 1)) : l₁ = l₂ := by
  have ht1 : (l₁.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have ht2 : (l₂.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  refine List.ext_getElem hlen fun m hm1 hm2 => ?_
  by_cases hle : m ≤ idx
  · have h1 := congrArg (fun l => l[m]?) heq
    rw [List.getElem?_eq_getElem (by rw [List.length_append, List.length_append, ht1, List.length_singleton]; omega),
      List.getElem?_eq_getElem (by rw [List.length_append, List.length_append, ht2, List.length_singleton]; omega)] at h1
    have h2 := Option.some.inj h1
    rw [List.getElem_append_left (by rw [List.length_append, ht1, List.length_singleton]; omega),
      List.getElem_append_left (by rw [ht1]; omega), List.getElem_take,
      List.getElem_append_left (by rw [List.length_append, ht2, List.length_singleton]; omega),
      List.getElem_append_left (by rw [ht2]; omega), List.getElem_take] at h2
    exact h2
  · have h1 := congrArg (fun l => l[m + 1]?) heq
    have hl1 : (l₁.take (idx + 1) ++ [2] ++ l₁.drop (idx + 1)).length = l₁.length + 1 := by
      rw [List.length_append, List.length_append, ht1, List.length_singleton, List.length_drop]; omega
    have hl2 : (l₂.take (idx + 1) ++ [2] ++ l₂.drop (idx + 1)).length = l₂.length + 1 := by
      rw [List.length_append, List.length_append, ht2, List.length_singleton, List.length_drop]; omega
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    have h2 := Option.some.inj h1
    rw [List.getElem_append_right (by rw [List.length_append, ht1]; simp; omega),
      List.getElem_drop,
      List.getElem_append_right (by rw [List.length_append, ht2]; simp; omega),
      List.getElem_drop] at h2
    have hi1 : idx + 1 + (m + 1 - (l₁.take (idx + 1) ++ [2]).length) = m := by
      rw [List.length_append, ht1]; simp; omega
    have hi2 : idx + 1 + (m + 1 - (l₂.take (idx + 1) ++ [2]).length) = m := by
      rw [List.length_append, ht2]; simp; omega
    exact (_z17 rfl hi1 _ hm1).symm.trans (h2.trans (_z17 rfl hi2 _ hm2))
private lemma _z37 (b2 : StageB2Ops) {Q : PMap α} {sides : List ℕ}
    (hk : 3 ≤ sides.length) (p : Fin sides.sum)
    (hQ : Q.IsKPatch (_z14 sides p.val))
    (hnot5 : (PMap.bdyFace Q (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5) :
    let sides' := _z14 sides p.val
    let p' := p.cast (_z28 sides p.val p.isLt).symm
    let w₀ := Q.face (PMap.bdyDart Q sides' p')
    ∃ (hw₀_out : w₀ ∈ Q.outside) (hw₀_ne : w₀ ≠ Q.root) (hdeg : Q.deg w₀ = 2),
      let P := conPMap Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
      P.IsKPatch sides ∧
      (PMap.bdyFace P sides p).card = 5 ∧
      (subPMap P (_z192 Q hQ.1 w₀ hw₀_out hw₀_ne hdeg) (PMap.bdyDart P sides p)).Iso Q := by
  intro sides' p' w₀
  have hbw := _z147 sides p.val p.isLt
  dsimp only at hbw
  set idx := if h0 : p.val = 0 then 0 else
    (PMap._z3 sides)[p.val - 1]'(by rw [PMap._z2]; omega)
  have hidx_lt : idx < (_z0 sides).length := by
    dsimp only [idx]; split_ifs
    · rw [PMap._z10]; have := p.isLt; omega
    · exact _z35 _ _
  have hlen1 : ((_z0 sides).take (idx + 1)).length = idx + 1 :=
    List.length_take_of_le (by omega)
  have hLQ : Q.outside.card = (_z0 sides).length + 1 := by
    rw [_z49 hQ, hbw, List.length_append, List.length_append, hlen1,
      List.length_singleton, List.length_drop]; omega
  have hL4 : 4 ≤ Q.outside.card := by
    rw [hLQ, PMap._z10]; have := p.isLt; omega
  have hbd_eq : PMap.bdyDart Q sides' p' = (Q.face ^ idx) Q.root := by
    unfold PMap.bdyDart
    split
    · rename_i h0
      have hp0 : p.val = 0 := by simpa [p'] using h0
      dsimp only [idx]; rw [dif_pos hp0]; rfl
    · rename_i k hk'
      have hpk : p.val = k + 1 := by simpa [p'] using hk'
      dsimp only [idx]; rw [dif_neg (by omega)]
      have htp := _z122 sides p.val p.isLt k (by omega)
      rw [htp, if_pos (by omega)]
      congr 2; exact _z17 rfl (by omega) _ _
  have hw₀_pow : w₀ = (Q.face ^ (idx + 1)) Q.root := by
    dsimp only [w₀]; rw [hbd_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hw₀_out : w₀ ∈ Q.outside := by
    rw [hw₀_pow, PMap.outside, mem_porbit]
    exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
  have hw₀_ne : w₀ ≠ Q.root := by
    intro h
    have h0 : (Q.face ^ (idx + 1)) Q.root = (Q.face ^ 0) Q.root := hw₀_pow.symm.trans h
    rw [_z8, Nat.ModEq] at h0
    change (idx + 1) % Q.outside.card = 0 % Q.outside.card at h0
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h0
    omega
  have hdeg : Q.deg w₀ = 2 := by
    rw [hw₀_pow]
    have hget := congrArg (fun l => l[idx + 1]?) hQ.2
    rw [List.getElem?_eq_getElem (by simp [PMap.bdyWord]; omega),
      List.getElem?_eq_getElem (by rw [← _z49 hQ]; omega)] at hget
    have hd : Q.deg ((Q.face ^ (idx + 1)) Q.root) = (_z0 sides')[idx + 1]'(by rw [← _z49 hQ]; omega) := by
      simpa [PMap.bdyWord] using Option.some.inj hget
    rw [hd]
    refine (_z17 hbw rfl _ (by rw [← hbw, ← _z49 hQ]; omega)).trans ?_
    rw [List.getElem_append_left (by rw [List.length_append, hlen1, List.length_singleton]; omega),
      List.getElem_append_right (by rw [hlen1])]
    simp [hlen1]
  have hface_w0 : porbit Q.face (Q.flip w₀) = PMap.bdyFace Q sides' p' := by
    have hinv : Q.turn (Q.turn w₀) = w₀ := (_z135 Q hQ.1 w₀ hw₀_out hdeg).1
    have htw0 : Q.turn w₀ = Q.flip (PMap.bdyDart Q sides' p') :=
      Q.turn.injective (hinv.trans (show w₀ = Q.turn (Q.flip (PMap.bdyDart Q sides' p')) from rfl))
    have hfc : Q.face (Q.flip w₀) = Q.flip (PMap.bdyDart Q sides' p') := by
      change Q.turn (Q.flip (Q.flip w₀)) = _; rw [(hQ.1.1 w₀).1, htw0]
    exact _z6 ⟨1, hfc⟩
  have h6 : (porbit Q.face (Q.flip w₀)).card = 6 := by
    rw [hface_w0]
    rcases hQ.1.2.2.2.2.2.2.2.2.2 _ (PMap._z156 hQ.1 p') with h5 | h6'
    · exact absurd h5 hnot5
    · exact h6'
  obtain ⟨hPbase, h5⟩ := _z254 b2 Q hQ.1 hL4 w₀ hw₀_out hw₀_ne hdeg h6
  set hc := _z135 Q hQ.1 w₀ hw₀_out hdeg
  set P := conPMap Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
  set d₀ : ConDart Q w₀ := ⟨Q.flip (Q.turn w₀), hc.2.2.1, hc.2.2.2.1⟩
  have hA1 := _z192 Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
  set S := subPMap P hA1 d₀
  have hiso : S.Iso Q := _z195 Q hQ.1 w₀ hw₀_out hw₀_ne hdeg
  have hsep : ¬ P.face.SameCycle d₀ (P.flip d₀) := PMap._z72 hPbase d₀
  have hd₀_val : d₀.val = PMap.bdyDart Q sides' p' := by
    apply Q.face.injective
    exact hc.2.2.2.2.2.2.2.2.1
  have hPout_card : P.outside.card = (_z0 sides).length := by
    have hd₀_out : d₀ ∈ P.outside := by
      have hSout_card : S.outside.card = Q.outside.card := by
        rcases hiso with ⟨e, hf, ht, hr⟩
        have hfc := PMap._z71 hf ht
        rw [PMap.outside, PMap.outside, ← hr]
        exact _z64 e S.face Q.face hfc S.root
      have hpow_le : ∀ m ≤ idx, ((P.face ^ m) P.root).val = (Q.face ^ m) Q.root := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih (by omega)]
          set z := (P.face ^ m) P.root
          have hzm : z.val = (Q.face ^ m) Q.root := ih (by omega)
          have hne_d0 : z.val ≠ Q.flip (Q.turn w₀) := by
            intro h
            have heq : (Q.face ^ m) Q.root = (Q.face ^ idx) Q.root := hzm.symm.trans (h.trans (hd₀_val.trans hbd_eq))
            rw [_z8, Nat.ModEq] at heq
            change m % Q.outside.card = idx % Q.outside.card at heq
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
          have hne_e0 : z.val ≠ Q.flip w₀ := fun h =>
            PMap._z45 hQ.1 hw₀_out
              (h ▸ hzm.symm ▸ mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
          change Q.turn (_z34 Q hQ.1 w₀ hw₀_out hdeg z).val = Q.turn (Q.flip z.val)
          simp [_z34, hne_d0, hne_e0]
      have hidx_eq : (P.face ^ idx) P.root = d₀ :=
        Subtype.ext ((hpow_le idx le_rfl).trans (hbd_eq.symm.trans hd₀_val.symm))
      rw [PMap.outside, mem_porbit, ← hidx_eq]
      exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
    have hSout : S.outside = insert (Sum.inr true) (P.outside.map ⟨Sum.inl, Sum.inl_injective⟩) := by
      change porbit S.face (Sum.inl P.root) = _
      rw [_z57 P hA1 d₀ hsep P.root, if_pos (mem_porbit.mp hd₀_out)]; rfl
    have hSout_card : S.outside.card = Q.outside.card := by
      rcases hiso with ⟨e, hf, ht, hr⟩
      have hfc := PMap._z71 hf ht
      rw [PMap.outside, PMap.outside, ← hr]
      exact _z64 e S.face Q.face hfc S.root
    rw [hSout, Finset.card_insert_of_notMem, Finset.card_map] at hSout_card
    · omega
    · intro h; rcases Finset.mem_map.mp h with ⟨_, _, h2⟩; cases h2
  have hd₀_pow : (P.face ^ idx) P.root = d₀ := by
    have hpow_le : ∀ m ≤ idx, ((P.face ^ m) P.root).val = (Q.face ^ m) Q.root := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih (by omega)]
        set z := (P.face ^ m) P.root
        have hzm : z.val = (Q.face ^ m) Q.root := ih (by omega)
        have hne_d0 : z.val ≠ Q.flip (Q.turn w₀) := by
          intro h
          have heq : (Q.face ^ m) Q.root = (Q.face ^ idx) Q.root := hzm.symm.trans (h.trans (hd₀_val.trans hbd_eq))
          rw [_z8, Nat.ModEq] at heq
          change m % Q.outside.card = idx % Q.outside.card at heq
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        have hne_e0 : z.val ≠ Q.flip w₀ := fun h =>
          PMap._z45 hQ.1 hw₀_out
            (h ▸ hzm.symm ▸ mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
        change Q.turn (_z34 Q hQ.1 w₀ hw₀_out hdeg z).val = Q.turn (Q.flip z.val)
        simp [_z34, hne_d0, hne_e0]
    exact Subtype.ext ((hpow_le idx le_rfl).trans (hbd_eq.symm.trans hd₀_val.symm))
  have hPbdy : P.bdyWord P.root = _z0 sides := by
    have hSbdy := _z241 P hA1 d₀ hsep idx (by omega) hd₀_pow
    have hSQ := PMap._z283 hiso
    have hmid : (P.bdyWord P.root).take (idx + 1) ++ [2] ++ (P.bdyWord P.root).drop (idx + 1) =
        (_z0 sides).take (idx + 1) ++ [2] ++ (_z0 sides).drop (idx + 1) := by
      rw [← hSbdy, hSQ, hQ.2, hbw]
    exact _z252 (by simp [PMap.bdyWord, hPout_card]) (by simp [PMap.bdyWord]; omega) hmid
  have hd₀_bdy : PMap.bdyDart P sides p = d₀ := by
    rw [← hd₀_pow]; dsimp only [idx]; unfold PMap.bdyDart; split
    · rename_i h0; simp [h0]
    · rename_i k hk'; rw [dif_neg (by omega)]; congr 2; exact _z17 rfl (by omega) _ _
  refine ⟨hw₀_out, hw₀_ne, hdeg, ⟨hPbase, hPbdy⟩, ?_, ?_⟩
  · rw [PMap.bdyFace, hd₀_bdy]; exact h5
  · rw [hd₀_bdy]; exact hiso
private lemma _z253 (P : PMap α) (hP : P.IsBasePatch) (d₀ : α)
    (hd₀_out : d₀ ∈ P.outside) (h5 : (porbit P.face (P.flip d₀)).card = 5)
    (hw₀_out : (Sum.inr true : α ⊕ Bool) ∈ (subPMap P hP.1 d₀).outside)
    (hw₀_ne : (Sum.inr true : α ⊕ Bool) ≠ (subPMap P hP.1 d₀).root)
    (hdeg : (subPMap P hP.1 d₀).deg (Sum.inr true) = 2) :
    (conPMap (subPMap P hP.1 d₀) (_z138 P hP d₀ hd₀_out h5)
      (Sum.inr true) hw₀_out hw₀_ne hdeg).Iso P := by
  have hturn_tr : (subPMap P hP.1 d₀).turn (Sum.inr true) = Sum.inr false := rfl
  have hne_tr : ∀ d : α, (Sum.inl d : α ⊕ Bool) ≠ (subPMap P hP.1 d₀).turn (Sum.inr true) := fun d => by
    rw [hturn_tr]; simp
  let e : ConDart (subPMap P hP.1 d₀) (Sum.inr true) ≃ α :=
    { toFun := fun x => match hx : x.val with
        | Sum.inl d => d
        | Sum.inr true => absurd hx x.2.1
        | Sum.inr false => absurd (hx.trans hturn_tr.symm) x.2.2
      invFun := fun d => ⟨Sum.inl d, by simp, hne_tr d⟩
      left_inv := fun x => by
        rcases x with ⟨v, h1, h2⟩
        cases v with
        | inl d => rfl
        | inr b =>
          cases b with
          | false => exact absurd hturn_tr.symm h2
          | true => exact absurd rfl h1
      right_inv := fun _ => rfl }
  have he_eq : ∀ (x : ConDart (subPMap P hP.1 d₀) (Sum.inr true)) (d : α),
      x.val = Sum.inl d → e x = d := by
    rintro ⟨v, h1, h2⟩ d rfl; rfl
  have hu : (subPMap P hP.1 d₀).flip ((subPMap P hP.1 d₀).turn (Sum.inr true)) = Sum.inl d₀ := rfl
  have hv : (subPMap P hP.1 d₀).flip (Sum.inr true) = Sum.inl (P.flip d₀) := rfl
  refine ⟨e, ?_, ?_, rfl⟩
  · intro x
    rcases x with ⟨v, h1, h2⟩
    cases v with
    | inr b =>
      cases b with
      | false => exact absurd hturn_tr.symm h2
      | true => exact absurd rfl h1
    | inl d =>
      rw [he_eq ⟨Sum.inl d, h1, h2⟩ d rfl]
      apply he_eq
      change (_z34 (subPMap P hP.1 d₀) (_z138 P hP d₀ hd₀_out h5) (Sum.inr true) hw₀_out hdeg ⟨Sum.inl d, h1, h2⟩).val = Sum.inl (P.flip d)
      dsimp only [_z34]
      by_cases hd1 : d = d₀
      · rw [dif_pos (by rw [hu, hd1])]; exact hv.trans (by rw [hd1])
      · by_cases hd2 : d = P.flip d₀
        · rw [dif_neg (by rw [hu]; simp [hd1]), dif_pos (by rw [hv, hd2])]
          exact hu.trans (by rw [hd2, (hP.1 d₀).1])
        · rw [dif_neg (by rw [hu]; simp [hd1]), dif_neg (by rw [hv]; simp [hd2])]
          change _z15 P d₀ (Sum.inl d) = Sum.inl (P.flip d)
          simp [_z15, hd1, hd2]
  · intro x
    rcases x with ⟨v, h1, h2⟩
    cases v with
    | inr b =>
      cases b with
      | false => exact absurd hturn_tr.symm h2
      | true => exact absurd rfl h1
    | inl d => rfl
private lemma _z222 (Q : PMap α) (hQ : Q.IsBasePatch) {w₁ w₂ : α} (hw : w₁ = w₂)
    (h1 : w₁ ∈ Q.outside) (h2 : w₁ ≠ Q.root) (h3 : Q.deg w₁ = 2)
    (h1' : w₂ ∈ Q.outside) (h2' : w₂ ≠ Q.root) (h3' : Q.deg w₂ = 2) :
    (conPMap Q hQ w₁ h1 h2 h3).Iso (conPMap Q hQ w₂ h1' h2' h3') := by
  subst hw; exact PMap.iso_refl _
private lemma _z223 {β : Type} [Fintype β] [DecidableEq β]
    {Q₁ : PMap α} {Q₂ : PMap β} (hQ₁ : Q₁.IsBasePatch) (hQ₂ : Q₂.IsBasePatch)
    (w₁ : α) (hw₁_out : w₁ ∈ Q₁.outside) (hw₁_ne : w₁ ≠ Q₁.root) (hdeg₁ : Q₁.deg w₁ = 2)
    (e : α ≃ β) (hf : ∀ d, e (Q₁.flip d) = Q₂.flip (e d)) (ht : ∀ d, e (Q₁.turn d) = Q₂.turn (e d))
    (hr : e Q₁.root = Q₂.root)
    (hw₂_out : e w₁ ∈ Q₂.outside) (hw₂_ne : e w₁ ≠ Q₂.root) (hdeg₂ : Q₂.deg (e w₁) = 2) :
    (conPMap Q₁ hQ₁ w₁ hw₁_out hw₁_ne hdeg₁).Iso (conPMap Q₂ hQ₂ (e w₁) hw₂_out hw₂_ne hdeg₂) := by
  let e' : ConDart Q₁ w₁ ≃ ConDart Q₂ (e w₁) :=
    { toFun := fun x => ⟨e x.val, fun h => x.2.1 (e.injective h),
        fun h => x.2.2 (e.injective (h.trans (ht w₁).symm))⟩
      invFun := fun y => ⟨e.symm y.val,
        fun h => y.2.1 ((e.apply_symm_apply y.val).symm.trans (congrArg e h)),
        fun h => y.2.2 ((e.apply_symm_apply y.val).symm.trans ((congrArg e h).trans (ht w₁)))⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  refine ⟨e', ?_, ?_, Subtype.ext hr⟩
  · intro x; apply Subtype.ext
    change e (_z34 Q₁ hQ₁ w₁ hw₁_out hdeg₁ x).val =
      (_z34 Q₂ hQ₂ (e w₁) hw₂_out hdeg₂ (e' x)).val
    have he'_val : (e' x).val = e x.val := rfl
    by_cases h1 : x.val = Q₁.flip (Q₁.turn w₁)
    · have h1' : (e' x).val = Q₂.flip (Q₂.turn (e w₁)) := by rw [he'_val, h1, hf, ht]
      dsimp only [_z34]
      rw [dif_pos h1, dif_pos h1']; exact hf w₁
    · by_cases h2 : x.val = Q₁.flip w₁
      · have h1' : (e' x).val ≠ Q₂.flip (Q₂.turn (e w₁)) := fun h => h1 (e.injective (h.trans (by rw [← ht, ← hf])))
        have h2' : (e' x).val = Q₂.flip (e w₁) := by rw [he'_val, h2, hf]
        dsimp only [_z34]
        rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']; rw [hf, ht]
      · have h1' : (e' x).val ≠ Q₂.flip (Q₂.turn (e w₁)) := fun h => h1 (e.injective (h.trans (by rw [← ht, ← hf])))
        have h2' : (e' x).val ≠ Q₂.flip (e w₁) := fun h => h2 (e.injective (h.trans (hf w₁).symm))
        dsimp only [_z34]
        rw [dif_neg h1, dif_neg h2, dif_neg h1', dif_neg h2']; exact hf x.val
  · intro x; exact Subtype.ext (ht x.val)
private noncomputable def promoteFwdMap (sides : List ℕ) (p : Fin sides.sum)
    (M : { M : MapData // IsKPatch sides M })
    (h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5) :
    { N : MapData // IsKPatch (_z14 sides p.val) N } :=
  ⟨(subPMap (PMap.toPMap M.val) M.property.1.1 (PMap.bdyDart (PMap.toPMap M.val) sides p)).toMapData,
   PMap._z55 (PMap._z38 _) (_z181 M.property p h5)⟩
private noncomputable def promoteFwd (sides : List ℕ) (p : Fin sides.sum) :
    { x : _z18 sides // _z58 x p } →
    { y : _z18 (_z14 sides p.val) //
      ¬ _z58 y (p.cast (_z28 sides p.val p.isLt).symm) }
  | ⟨x, hx⟩ =>
    let fallback : _z18 (_z14 sides p.val) :=
      Quotient.mk (_z9 (_z14 sides p.val))
        (promoteFwdMap sides p x.out (by have hx' := hx; rw [← Quotient.out_eq x] at hx'; exact hx'))
    ⟨Quotient.liftOn x
      (fun M =>
        if h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 then
          Quotient.mk (_z9 (_z14 sides p.val)) (promoteFwdMap sides p M h5)
        else fallback)
      (fun M N hMN => by
        have hiso : (PMap.toPMap M.val).Iso (PMap.toPMap N.val) := (PMap._z41 M.val N.val).mpr hMN
        have hcard := PMap.iso_bdyFace_card hiso sides p
        by_cases h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5
        · have h5' : (PMap.bdyFace (PMap.toPMap N.val) sides p).card = 5 := hcard ▸ h5
          erw [dif_pos h5, dif_pos h5']
          apply Quotient.sound
          dsimp only [promoteFwdMap]
          rcases hiso with ⟨e, hf, ht, hr⟩
          have hfc := PMap._z71 hf ht
          have hbd : e (PMap.bdyDart (PMap.toPMap M.val) sides p) = PMap.bdyDart (PMap.toPMap N.val) sides p := by
            unfold PMap.bdyDart; split
            · exact hr
            · rw [_z30 e _ _ hfc _ _, hr]
          have hsub : (subPMap (PMap.toPMap M.val) M.property.1.1 (PMap.bdyDart (PMap.toPMap M.val) sides p)).Iso
              (subPMap (PMap.toPMap N.val) N.property.1.1 (PMap.bdyDart (PMap.toPMap N.val) sides p)) :=
            hbd ▸ _z218 M.property.1.1 N.property.1.1 _ e hf ht hr
          exact (PMap._z41 _ _).mp
            (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans hsub (PMap._z38 _)))
        · have h5' : (PMap.bdyFace (PMap.toPMap N.val) sides p).card ≠ 5 := fun h => h5 (hcard.trans h)
          erw [dif_neg h5, dif_neg h5']),
     by
      rcases Quotient.exists_rep x with ⟨M, rfl⟩
      have h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 := hx
      simp only [Quotient.liftOn_mk]
      erw [dif_pos h5]
      change (PMap.bdyFace (PMap.toPMap (promoteFwdMap sides p M h5).val) (_z14 sides p.val)
        (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5
      dsimp only [promoteFwdMap]
      erw [← PMap.iso_bdyFace_card (PMap._z38 _)]
      rw [_z111 M.property p, h5]
      omega⟩
private lemma _z232 (sides : List ℕ) (p : Fin sides.sum)
    (M : { M : MapData // IsKPatch sides M })
    (hx : _z58 (Quotient.mk (_z9 sides) M) p) :
    (promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩).val =
      Quotient.mk (_z9 (_z14 sides p.val))
        ⟨(subPMap (PMap.toPMap M.val) M.property.1.1 (PMap.bdyDart (PMap.toPMap M.val) sides p)).toMapData,
         PMap._z55 (PMap._z38 _) (_z181 M.property p hx)⟩ := by
  have h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 := hx
  dsimp only [promoteFwd]; simp only [Quotient.liftOn_mk]; erw [dif_pos h5]; rfl
private noncomputable def promoteBwdMap (b2 : StageB2Ops) (sides : List ℕ) (hk : 3 ≤ sides.length)
    (p : Fin sides.sum) (N : { N : MapData // IsKPatch (_z14 sides p.val) N })
    (hnot5 : (PMap.bdyFace (PMap.toPMap N.val) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5) :
    { M : MapData // IsKPatch sides M } :=
  let hdem := _z37 b2 hk p N.property hnot5
  ⟨(conPMap (PMap.toPMap N.val) N.property.1
    ((PMap.toPMap N.val).face (PMap.bdyDart (PMap.toPMap N.val) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)))
    hdem.choose hdem.choose_spec.choose hdem.choose_spec.choose_spec.choose).toMapData,
   PMap._z55 (PMap._z38 _) hdem.choose_spec.choose_spec.choose_spec.1⟩
private noncomputable def promoteBwd (b2 : StageB2Ops) (sides : List ℕ) (hk : 3 ≤ sides.length)
    (p : Fin sides.sum) :
    { y : _z18 (_z14 sides p.val) //
      ¬ _z58 y (p.cast (_z28 sides p.val p.isLt).symm) } →
    { x : _z18 sides // _z58 x p }
  | ⟨y, hy⟩ =>
    let sides' := _z14 sides p.val
    let p' := p.cast (_z28 sides p.val p.isLt).symm
    let fallback : _z18 sides :=
      Quotient.mk (_z9 sides)
        (promoteBwdMap b2 sides hk p y.out (by have hy' := hy; rw [← Quotient.out_eq y] at hy'; exact hy'))
    ⟨Quotient.liftOn y
      (fun N =>
        if hnot5 : (PMap.bdyFace (PMap.toPMap N.val) sides' p').card ≠ 5 then
          Quotient.mk (_z9 sides) (promoteBwdMap b2 sides hk p N hnot5)
        else fallback)
      (fun N₁ N₂ hN => by
        have hiso : (PMap.toPMap N₁.val).Iso (PMap.toPMap N₂.val) := (PMap._z41 N₁.val N₂.val).mpr hN
        have hcard := PMap.iso_bdyFace_card hiso sides' p'
        by_cases hnot5 : (PMap.bdyFace (PMap.toPMap N₁.val) sides' p').card ≠ 5
        · have hnot5' : (PMap.bdyFace (PMap.toPMap N₂.val) sides' p').card ≠ 5 := fun h => hnot5 (hcard.trans h)
          erw [dif_pos hnot5, dif_pos hnot5']
          apply Quotient.sound
          dsimp only [promoteBwdMap]
          rcases hiso with ⟨e, hf, ht, hr⟩
          have hfc := PMap._z71 hf ht
          have hw : e ((PMap.toPMap N₁.val).face (PMap.bdyDart (PMap.toPMap N₁.val) sides' p')) =
              (PMap.toPMap N₂.val).face (PMap.bdyDart (PMap.toPMap N₂.val) sides' p') := by
            rw [hfc]; congr 1
            unfold PMap.bdyDart; split
            · exact hr
            · rw [_z30 e _ _ hfc _ _, hr]
          let hdem1 := _z37 b2 hk p N₁.property hnot5
          let hdem2 := _z37 b2 hk p N₂.property hnot5'
          have hcon := _z223 N₁.property.1 N₂.property.1
            ((PMap.toPMap N₁.val).face (PMap.bdyDart (PMap.toPMap N₁.val) sides' p'))
            hdem1.choose hdem1.choose_spec.choose hdem1.choose_spec.choose_spec.choose e hf ht hr
            (hw ▸ hdem2.choose)
            (hw ▸ hdem2.choose_spec.choose)
            (hw ▸ hdem2.choose_spec.choose_spec.choose)
          have hcon' := PMap.iso_trans hcon
            (_z222 (PMap.toPMap N₂.val) N₂.property.1 hw
              (hw ▸ hdem2.choose) (hw ▸ hdem2.choose_spec.choose) (hw ▸ hdem2.choose_spec.choose_spec.choose)
              hdem2.choose hdem2.choose_spec.choose hdem2.choose_spec.choose_spec.choose)
          exact (PMap._z41 _ _).mp
            (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans hcon' (PMap._z38 _)))
        · have hnot5' : ¬ (PMap.bdyFace (PMap.toPMap N₂.val) sides' p').card ≠ 5 := fun h => hnot5 (hcard ▸ h)
          erw [dif_neg hnot5, dif_neg hnot5']),
     by
      rcases Quotient.exists_rep y with ⟨N, rfl⟩
      have hnot5 : (PMap.bdyFace (PMap.toPMap N.val) sides' p').card ≠ 5 := hy
      simp only [Quotient.liftOn_mk]
      erw [dif_pos hnot5]
      change (PMap.bdyFace (PMap.toPMap (promoteBwdMap b2 sides hk p N hnot5).val) sides p).card = 5
      dsimp only [promoteBwdMap]
      erw [← PMap.iso_bdyFace_card (PMap._z38 _)]
      exact (_z37 b2 hk p N.property hnot5).choose_spec.choose_spec.choose_spec.2.1⟩
private lemma _z264 (b2 : StageB2Ops) (sides : List ℕ) (hk : 3 ≤ sides.length)
    (p : Fin sides.sum) (N : { N : MapData // IsKPatch (_z14 sides p.val) N })
    (hy : ¬ _z58 (Quotient.mk (_z9 (_z14 sides p.val)) N)
      (p.cast (_z28 sides p.val p.isLt).symm)) :
    (promoteBwd b2 sides hk p ⟨Quotient.mk (_z9 (_z14 sides p.val)) N, hy⟩).val =
      Quotient.mk (_z9 sides)
        ⟨(conPMap (PMap.toPMap N.val) N.property.1
          ((PMap.toPMap N.val).face (PMap.bdyDart (PMap.toPMap N.val) (_z14 sides p.val)
            (p.cast (_z28 sides p.val p.isLt).symm)))
          (_z37 b2 hk p N.property hy).choose
          (_z37 b2 hk p N.property hy).choose_spec.choose
          (_z37 b2 hk p N.property hy).choose_spec.choose_spec.choose).toMapData,
         PMap._z55 (PMap._z38 _)
          (_z37 b2 hk p N.property hy).choose_spec.choose_spec.choose_spec.1⟩ := by
  have hnot5 : (PMap.bdyFace (PMap.toPMap N.val) (_z14 sides p.val)
      (p.cast (_z28 sides p.val p.isLt).symm)).card ≠ 5 := hy
  dsimp only [promoteBwd]; simp only [Quotient.liftOn_mk]; erw [dif_pos hnot5]; rfl
noncomputable def _z272 (b2 : StageB2Ops) (sides : List ℕ)
    (hk : 3 ≤ sides.length ∧ sides.length ≤ 5) (p : Fin sides.sum) :
    { x : _z18 sides // _z58 x p } ≃
      { y : _z18 (_z14 sides p.val) //
        ¬ _z58 y (p.cast (_z28 sides p.val p.isLt).symm) } where
  toFun := promoteFwd sides p
  invFun := promoteBwd b2 sides hk.1 p
  left_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rcases Quotient.exists_rep x with ⟨M, rfl⟩
    have h5 : (PMap.bdyFace (PMap.toPMap M.val) sides p).card = 5 := hx
    set P := PMap.toPMap M.val
    set d₀ := PMap.bdyDart P sides p
    set Q := subPMap P M.property.1.1 d₀
    set sides' := _z14 sides p.val
    set p' := p.cast (_z28 sides p.val p.isLt).symm
    have hQ : Q.IsKPatch sides' := _z181 M.property p h5
    have hQdata : IsKPatch sides' Q.toMapData := PMap._z55 (PMap._z38 Q) hQ
    have hfwd : (promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩).val =
        Quotient.mk (_z9 sides') ⟨Q.toMapData, hQdata⟩ := _z232 sides p M hx
    have hnot5 : ¬ _z58 (Quotient.mk (_z9 sides') ⟨Q.toMapData, hQdata⟩) p' := by
      change (PMap.bdyFace (PMap.toPMap Q.toMapData) sides' p').card ≠ 5
      rw [← PMap.iso_bdyFace_card (PMap._z38 Q), _z111 M.property p, h5]; omega
    have hsub_eq : promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩ =
        ⟨Quotient.mk (_z9 sides') ⟨Q.toMapData, hQdata⟩, hnot5⟩ := Subtype.ext hfwd
    rw [hsub_eq, _z264 b2 sides hk.1 p ⟨Q.toMapData, hQdata⟩ hnot5]
    apply Quotient.sound
    rcases PMap._z38 Q with ⟨e, hf, ht, hr⟩
    have hfc := PMap._z71 hf ht
    have hbdQ : PMap.bdyDart Q sides' p' = Sum.inl d₀ := _z151 M.property p p
    have hwQ : Q.face (PMap.bdyDart Q sides' p') = Sum.inr true := by
      rw [hbdQ]; exact _z48 P M.property.1.1 d₀
    have hew : e (Sum.inr true) = (PMap.toPMap Q.toMapData).face (PMap.bdyDart (PMap.toPMap Q.toMapData) sides' p') := by
      rw [← hwQ, hfc]; congr 1
      unfold PMap.bdyDart; split
      · exact hr
      · rw [_z30 e _ _ hfc _ _, hr]
    have hnot5Q : (PMap.bdyFace Q sides' p').card ≠ 5 := by
      rw [_z111 M.property p, h5]; omega
    have hdemQ := _z37 b2 hk.1 p hQ hnot5Q
    have htr_out : (Sum.inr true : Fin M.val.size ⊕ Bool) ∈ Q.outside := hwQ ▸ hdemQ.choose
    have htr_ne : (Sum.inr true : Fin M.val.size ⊕ Bool) ≠ Q.root := hwQ ▸ hdemQ.choose_spec.choose
    have htr_deg : Q.deg (Sum.inr true) = 2 := hwQ ▸ hdemQ.choose_spec.choose_spec.choose
    let hdemD := _z37 b2 hk.1 p hQdata hnot5
    have hcon1 : (conPMap Q hQ.1 (Sum.inr true) htr_out htr_ne htr_deg).Iso
        (conPMap (PMap.toPMap Q.toMapData) hQdata.1
          ((PMap.toPMap Q.toMapData).face (PMap.bdyDart (PMap.toPMap Q.toMapData) sides' p'))
          hdemD.choose hdemD.choose_spec.choose hdemD.choose_spec.choose_spec.choose) :=
      PMap.iso_trans
        (_z223 hQ.1 hQdata.1 (Sum.inr true) htr_out htr_ne htr_deg e hf ht hr
          (hew ▸ hdemD.choose) (hew ▸ hdemD.choose_spec.choose) (hew ▸ hdemD.choose_spec.choose_spec.choose))
        (_z222 (PMap.toPMap Q.toMapData) hQdata.1 hew
          (hew ▸ hdemD.choose) (hew ▸ hdemD.choose_spec.choose) (hew ▸ hdemD.choose_spec.choose_spec.choose)
          hdemD.choose hdemD.choose_spec.choose hdemD.choose_spec.choose_spec.choose)
    have hcon2 : (conPMap Q hQ.1 (Sum.inr true) htr_out htr_ne htr_deg).Iso P :=
      _z253 P M.property.1 d₀ (PMap._z63 P sides p) h5 htr_out htr_ne htr_deg
    exact (PMap._z41 _ _).mp
      (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans (PMap.iso_symm hcon1) hcon2))
  right_inv := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    revert hy
    refine Quotient.inductionOn y (fun N hy => ?_)
    let sides' := _z14 sides p.val
    let p' := p.cast (_z28 sides p.val p.isLt).symm
    have hnot5 : (PMap.bdyFace (PMap.toPMap N.val) sides' p').card ≠ 5 := hy
    have hdem := _z37 b2 hk.1 p N.property hnot5
    let Q := PMap.toPMap N.val
    let w₀ := Q.face (PMap.bdyDart Q sides' p')
    let P := conPMap Q N.property.1 w₀ hdem.choose hdem.choose_spec.choose hdem.choose_spec.choose_spec.choose
    have hP : P.IsKPatch sides := hdem.choose_spec.choose_spec.choose_spec.1
    have hP5 : (PMap.bdyFace P sides p).card = 5 := hdem.choose_spec.choose_spec.choose_spec.2.1
    have hsubQ : (subPMap P (_z192 Q N.property.1 w₀ _ _ _) (PMap.bdyDart P sides p)).Iso Q :=
      hdem.choose_spec.choose_spec.choose_spec.2.2
    have hPdata : IsKPatch sides P.toMapData := PMap._z55 (PMap._z38 P) hP
    have hbwd : (promoteBwd b2 sides hk.1 p ⟨Quotient.mk (_z9 sides') N, hy⟩).val =
        Quotient.mk (_z9 sides) ⟨P.toMapData, hPdata⟩ :=
      _z264 b2 sides hk.1 p N hy
    have hPdata5 : _z58 (Quotient.mk (_z9 sides) ⟨P.toMapData, hPdata⟩) p := by
      change (PMap.bdyFace (PMap.toPMap P.toMapData) sides p).card = 5
      rw [← PMap.iso_bdyFace_card (PMap._z38 P)]; exact hP5
    have hsub_eq : promoteBwd b2 sides hk.1 p ⟨Quotient.mk (_z9 sides') N, hy⟩ =
        ⟨Quotient.mk (_z9 sides) ⟨P.toMapData, hPdata⟩, hPdata5⟩ := Subtype.ext hbwd
    rw [hsub_eq, _z232 sides p ⟨P.toMapData, hPdata⟩ hPdata5]
    apply Quotient.sound
    rcases PMap._z38 P with ⟨e, hf, ht, hr⟩
    have hfc := PMap._z71 hf ht
    have hbd : e (PMap.bdyDart P sides p) = PMap.bdyDart (PMap.toPMap P.toMapData) sides p := by
      unfold PMap.bdyDart; split
      · exact hr
      · rw [_z30 e _ _ hfc _ _, hr]
    have hsub1 : (subPMap P (_z192 Q N.property.1 w₀ _ _ _) (PMap.bdyDart P sides p)).Iso
        (subPMap (PMap.toPMap P.toMapData) hPdata.1.1 (PMap.bdyDart (PMap.toPMap P.toMapData) sides p)) :=
      hbd ▸ _z218 (_z192 Q N.property.1 w₀ _ _ _) hPdata.1.1 _ e hf ht hr
    exact (PMap._z41 _ _).mp
      (PMap.iso_trans (PMap.iso_symm (PMap._z38 _)) (PMap.iso_trans (PMap.iso_symm hsub1) hsubQ))
lemma _z209 (b2 : StageB2Ops) (sides : List ℕ)
    (hk : 3 ≤ sides.length ∧ sides.length ≤ 5)
    (p q : Fin sides.sum) (hpq : q ≠ p) (x : _z18 sides) (hx : _z58 x p) :
    _z58 (_z272 b2 sides hk p ⟨x, hx⟩).val
      (q.cast (_z28 sides p.val p.isLt).symm) ↔ _z58 x q := by
  refine Quotient.inductionOn x (fun M hx => ?_) hx
  change _z58 (promoteFwd sides p ⟨Quotient.mk (_z9 sides) M, hx⟩).val _ ↔ _
  rw [_z232 sides p M hx]
  change (PMap.bdyFace (PMap.toPMap _) (_z14 sides p.val) _).card = 5 ↔
    (PMap.bdyFace (PMap.toPMap M.val) sides q).card = 5
  rw [← PMap.iso_bdyFace_card (PMap._z38 _), _z228 M.property p q hpq hx]
end SubdivideContract
end NanoPatch
namespace NanoPatch
section FlatHex
noncomputable section
private def hvec : ZMod 6 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (-1, 1)
  | ⟨3, _⟩ => (-1, 0) | ⟨4, _⟩ => (0, -1) | ⟨5, _⟩ => (1, -1)
private lemma hvec_add3 : ∀ r : ZMod 6, hvec (r + 3) = -hvec r := by decide
private lemma hvec_tri : ∀ r : ZMod 6, hvec r + hvec (r + 4) + hvec (r + 2) = 0 := by decide
private lemma hvec_14 : ∀ r : ZMod 6, hvec (r + 1) + hvec (r + 4) = 0 := by decide
private lemma hvec_15 : ∀ r : ZMod 6, hvec (r + 1) + hvec (r + 5) = hvec r := by decide
private lemma hvec_r4 : ∀ r : ZMod 6, hvec r + hvec (r + 4) = hvec (r - 1) := by decide
private lemma hvec_m1_1 : ∀ r : ZMod 6, hvec (r - 1) + hvec (r + 1) = hvec r := by decide
private lemma hvec_1m1 : ∀ r : ZMod 6, hvec (r + 1) + hvec (r - 1) = hvec r := by decide
private lemma hvec_20 : ∀ r : ZMod 6, hvec (r + 2) + hvec r = hvec (r + 1) := by decide
private lemma hvec_p1 : ∀ r : ZMod 6, hvec (r + 1) = hvec r + hvec (r + 2) := by decide
private lemma hvec_044 : ∀ r : ZMod 6, hvec r + hvec (r + 4) + hvec (r + 4 + 4) = 0 := by decide
private lemma _z310 : ∀ r : ZMod 6,
    -1 ≤ (hvec r).1 ∧ (hvec r).1 ≤ 1 ∧ -1 ≤ (hvec r).2 ∧ (hvec r).2 ≤ 1 := by decide
private lemma hvec_0 : hvec 0 = (1, 0) := rfl
private lemma hvec_1 : hvec 1 = (0, 1) := rfl
private lemma hvec_2 : hvec 2 = (-1, 1) := rfl
private lemma hvec_3 : hvec 3 = (-1, 0) := rfl
private lemma hvec_4 : hvec 4 = (0, -1) := rfl
private lemma hvec_5 : hvec 5 = (1, -1) := rfl
private lemma z6_33 : ∀ r : ZMod 6, r + 3 + 3 = r := by decide
private lemma z6_444 : ∀ r : ZMod 6, r + 4 + 4 + 4 = r := by decide
private lemma z6_24 : ∀ r : ZMod 6, r + 2 + 4 = r := by decide
private lemma _z284 : ∀ a b : ZMod 6, a ≠ b → (b - a).val + (a - b).val = 6 := by decide
private lemma z6_34 : ∀ r : ZMod 6, r + 3 + 4 = r + 1 := by decide
private lemma z6_44 : ∀ r : ZMod 6, r + 4 + 4 = r + 2 := by decide
private lemma z6_43 : ∀ r : ZMod 6, r + 4 + 3 = r + 1 := by decide
private lemma z6_54 : ∀ r : ZMod 6, r + 5 + 4 = r + 3 := by decide
private lemma z6_14 : ∀ r : ZMod 6, r + 1 + 4 = r - 1 := by decide
private lemma z6_3m1 : ∀ r : ZMod 6, r + 3 - 1 = r + 2 := by decide
private lemma z6_4m1 : ∀ r : ZMod 6, r + 4 - 1 = r + 3 := by decide
private lemma z6_ne3 : ∀ r : ZMod 6, r + 3 ≠ r := by decide
private lemma z6_ne4 : ∀ r : ZMod 6, r + 4 ≠ r := by decide
private lemma z6_six : ∀ r : ZMod 6, r + (6 : ℕ) = r := by decide
private lemma _z282 (r : ZMod 6) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  revert r; decide
private def infFlip (d : (ℤ × ℤ) × ZMod 6) : (ℤ × ℤ) × ZMod 6 :=
  (d.1 + hvec d.2, d.2 + 3)
private def infTurn (d : (ℤ × ℤ) × ZMod 6) : (ℤ × ℤ) × ZMod 6 :=
  (d.1 + hvec d.2, d.2 + 4)
private lemma _z86 (d : (ℤ × ℤ) × ZMod 6) : infFlip (infFlip d) = d := by
  rcases d with ⟨h, r⟩
  exact Prod.ext (by simp [infFlip, hvec_add3, add_assoc]) (z6_33 r)
private lemma _z318 (d : (ℤ × ℤ) × ZMod 6) : infFlip d ≠ d :=
  fun heq => z6_ne3 d.2 (congrArg Prod.snd heq)
private lemma _z61 (d : (ℤ × ℤ) × ZMod 6) : infTurn (infTurn (infTurn d)) = d := by
  rcases d with ⟨h, r⟩
  refine Prod.ext ?_ (z6_444 r)
  dsimp only [infTurn]
  rw [add_assoc, add_assoc, ← add_assoc (hvec r), hvec_044 r, add_zero]
private lemma _z158 (d : (ℤ × ℤ) × ZMod 6) : infTurn (infFlip d) = (d.1, d.2 + 1) := by
  rcases d with ⟨h, r⟩
  exact Prod.ext (by simp only [infTurn, infFlip, hvec_add3, add_assoc, add_neg_cancel, add_zero]) (z6_34 r)
private lemma _z250 (d : (ℤ × ℤ) × ZMod 6) : infTurn d ≠ d :=
  fun heq => z6_ne4 d.2 (congrArg Prod.snd heq)
private lemma _z234 (d : (ℤ × ℤ) × ZMod 6) : infTurn (infTurn d) ≠ d := by
  intro heq; have h := congrArg infTurn heq; rw [_z61] at h; exact _z250 d h.symm
private def hvtxOff : ZMod 6 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0) | ⟨4, _⟩ => (-1, 0) | ⟨2, _⟩ => (-1, 1)
  | ⟨1, _⟩ => (0, 0) | ⟨5, _⟩ => (0, -1) | ⟨3, _⟩ => (-1, 0)
private def hvtxPar : ZMod 6 → Bool
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => false
  | _ => true
private def hvtx (d : (ℤ × ℤ) × ZMod 6) : (ℤ × ℤ) × Bool :=
  (d.1 + hvtxOff d.2, hvtxPar d.2)
private lemma _z304 : ∀ r : ZMod 6, hvec r + hvtxOff (r + 4) = hvtxOff r := by decide
private lemma _z302 : ∀ r : ZMod 6, hvtxPar (r + 4) = hvtxPar r := by decide
private lemma _z303 : ∀ r : ZMod 6, hvtxPar (r + 3) ≠ hvtxPar r := by decide
private lemma _z276 : ∀ r : ZMod 6,
    hvec r + hvec (r + 4) + hvtxOff (r + 4 + 3) ≠ hvec r + hvtxOff (r + 3) := by decide
private lemma _z275 : ∀ r : ZMod 6,
    hvec r + hvec (r + 4) + hvec (r + 4 + 4) + hvtxOff (r + 4 + 4 + 3) ≠ hvec r + hvtxOff (r + 3) := by decide
private lemma _z309 : ∀ r₁ r₂ : ZMod 6,
    hvtxOff r₁ = hvtxOff r₂ → hvtxPar r₁ = hvtxPar r₂ → r₁ = r₂ := by decide
private lemma _z245 (d : (ℤ × ℤ) × ZMod 6) : hvtx (infTurn d) = hvtx d := by
  rcases d with ⟨h, r⟩
  exact Prod.ext (by dsimp only [hvtx, infTurn]; rw [add_assoc, _z304 r]) (_z302 r)
private lemma _z235 (d : (ℤ × ℤ) × ZMod 6) : (hvtx (infFlip d)).2 ≠ (hvtx d).2 :=
  _z303 d.2
private lemma _z225 (d : (ℤ × ℤ) × ZMod 6) :
    hvtx (infFlip (infTurn d)) ≠ hvtx (infFlip d) := by
  rcases d with ⟨h, r⟩
  intro heq
  have h1 := congrArg Prod.fst heq
  dsimp only [hvtx, infFlip, infTurn] at h1
  have h2 := add_left_cancel (a := h) (by simpa only [add_assoc] using h1)
  exact _z276 r (by simpa only [add_assoc] using h2)
private lemma _z204 (d : (ℤ × ℤ) × ZMod 6) :
    hvtx (infFlip (infTurn (infTurn d))) ≠ hvtx (infFlip d) := by
  rcases d with ⟨h, r⟩
  intro heq
  have h1 := congrArg Prod.fst heq
  dsimp only [hvtx, infFlip, infTurn] at h1
  have h2 := add_left_cancel (a := h) (by simpa only [add_assoc] using h1)
  exact _z275 r (by simpa only [add_assoc] using h2)
private lemma _z172 (h : ℤ × ℤ) {r₁ r₂ : ZMod 6}
    (heq : hvtx (h, r₁) = hvtx (h, r₂)) : r₁ = r₂ :=
  _z309 r₁ r₂ (add_left_cancel (congrArg Prod.fst heq)) (congrArg Prod.snd heq)
private def inHex (k m : ℕ) (h : ℤ × ℤ) : Prop :=
  0 ≤ h.1 ∧ h.1 ≤ (k + m : ℤ) ∧ 0 ≤ h.2 ∧ h.2 ≤ (k + m : ℤ) ∧
  (k : ℤ) ≤ h.1 + h.2 ∧ h.1 + h.2 ≤ (2 * k + m : ℤ)
private def _z24 (k m : ℕ) : Finset ((ℤ × ℤ) × ZMod 6) := by
  classical
  exact (((Finset.Icc (-1 : ℤ) (k + m + 1 : ℤ)) ×ˢ (Finset.Icc (-1 : ℤ) (k + m + 1 : ℤ))) ×ˢ
    (Finset.univ : Finset (ZMod 6))).filter (fun d => inHex k m d.1 ∨ inHex k m (d.1 + hvec d.2))
private lemma _z12 (k m : ℕ) (d : (ℤ × ℤ) × ZMod 6) :
    d ∈ _z24 k m ↔ inHex k m d.1 ∨ inHex k m (d.1 + hvec d.2) := by
  classical
  simp only [_z24, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_univ, and_true, and_iff_right_iff_imp]
  intro h
  have hb := _z310 d.2
  rcases h with h1 | h2
  · unfold inHex at h1; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · unfold inHex at h2; simp only [Prod.fst_add, Prod.snd_add] at h2
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
private abbrev HexDart (k m : ℕ) : Type := { d : (ℤ × ℤ) × ZMod 6 // d ∈ _z24 k m }
private lemma _z163 (k m : ℕ) {d : (ℤ × ℤ) × ZMod 6}
    (hd : d ∈ _z24 k m) : infFlip d ∈ _z24 k m := by
  rw [_z12] at hd ⊢
  simp only [infFlip, hvec_add3, add_neg_cancel_right]; exact hd.symm
private lemma _z176 (d : (ℤ × ℤ) × ZMod 6) :
    (infTurn (infTurn d)).1 + hvec (infTurn (infTurn d)).2 = d.1 := by
  dsimp only [infTurn]
  rw [add_assoc, add_assoc, ← add_assoc (hvec d.2), hvec_044 d.2, add_zero]
private lemma _z133 (k m : ℕ) {d : (ℤ × ℤ) × ZMod 6}
    (hd : d ∈ _z24 k m) (ht : infTurn d ∉ _z24 k m) :
    infTurn (infTurn d) ∈ _z24 k m := by
  rw [_z12] at hd ht ⊢; push_neg at ht
  have h1 : inHex k m d.1 := hd.resolve_right ht.1
  exact Or.inr (by rw [_z176]; exact h1)
private lemma _z93 (k m : ℕ) {d : (ℤ × ℤ) × ZMod 6}
    (hd : d ∈ _z24 k m) (ht2 : infTurn (infTurn d) ∉ _z24 k m) :
    infTurn d ∈ _z24 k m := by
  by_contra ht; exact ht2 (_z133 k m hd ht)
private def _z261 (k m : ℕ) : Equiv.Perm (HexDart k m) where
  toFun d := ⟨infFlip d.1, _z163 k m d.2⟩
  invFun d := ⟨infFlip d.1, _z163 k m d.2⟩
  left_inv d := Subtype.ext (_z86 d.1)
  right_inv d := Subtype.ext (_z86 d.1)
private def hxTurnFun (k m : ℕ) (d : HexDart k m) : HexDart k m :=
  if h : infTurn d.1 ∈ _z24 k m then ⟨infTurn d.1, h⟩
  else ⟨infTurn (infTurn d.1), _z133 k m d.2 h⟩
private def _z188 (k m : ℕ) (d : HexDart k m) : HexDart k m :=
  if h : infTurn (infTurn d.1) ∈ _z24 k m then ⟨infTurn (infTurn d.1), h⟩
  else ⟨infTurn d.1, _z93 k m d.2 h⟩
private lemma _z170 (k m : ℕ) (d : HexDart k m) (h : infTurn d.1 ∈ _z24 k m) :
    (hxTurnFun k m d).1 = infTurn d.1 := by
  unfold hxTurnFun; rw [dif_pos h]
private lemma _z171 (k m : ℕ) (d : HexDart k m) (h : infTurn d.1 ∉ _z24 k m) :
    (hxTurnFun k m d).1 = infTurn (infTurn d.1) := by
  unfold hxTurnFun; rw [dif_neg h]
private lemma _z186 (k m : ℕ) (d : HexDart k m) (h : infTurn (infTurn d.1) ∈ _z24 k m) :
    (_z188 k m d).1 = infTurn (infTurn d.1) := by
  unfold _z188; rw [dif_pos h]
private lemma _z187 (k m : ℕ) (d : HexDart k m) (h : infTurn (infTurn d.1) ∉ _z24 k m) :
    (_z188 k m d).1 = infTurn d.1 := by
  unfold _z188; rw [dif_neg h]
private def _z308 (k m : ℕ) : Equiv.Perm (HexDart k m) where
  toFun := hxTurnFun k m
  invFun := _z188 k m
  left_inv d := by
    apply Subtype.ext
    by_cases h1 : infTurn d.1 ∈ _z24 k m
    · have hv := _z170 k m d h1
      rw [_z186 k m _ (by rw [hv, _z61]; exact d.2), hv, _z61]
    · have hv := _z171 k m d h1
      rw [_z187 k m _ (by rw [hv, _z61]; exact h1), hv, _z61]
  right_inv d := by
    apply Subtype.ext
    by_cases h2 : infTurn (infTurn d.1) ∈ _z24 k m
    · have hv := _z186 k m d h2
      rw [_z170 k m _ (by rw [hv, _z61]; exact d.2), hv, _z61]
    · have hv := _z187 k m d h2
      rw [_z171 k m _ (by rw [hv]; exact h2), hv, _z61]
private def hxRoot (k m : ℕ) : HexDart k m :=
  ⟨((-1, (k + m + 1 : ℤ)), 5), (_z12 k m _).mpr (Or.inr (by
    simp only [inHex, hvec_5, Prod.fst_add, Prod.snd_add]; omega))⟩
private def hxPMap (k m : ℕ) : PMap (HexDart k m) where
  flip := _z261 k m
  turn := _z308 k m
  root := hxRoot k m
private lemma _z43 (k m : ℕ) (d : HexDart k m) (h : infTurn d.1 ∈ _z24 k m) :
    ((hxPMap k m).turn d).1 = infTurn d.1 :=
  _z170 k m d h
private lemma _z81 (k m : ℕ) (d : HexDart k m) (h : infTurn d.1 ∉ _z24 k m) :
    ((hxPMap k m).turn d).1 = infTurn (infTurn d.1) :=
  _z171 k m d h
private lemma _z185 (k m : ℕ) (d : HexDart k m) :
    ((hxPMap k m).turn d).1 = infTurn d.1 ∨ ((hxPMap k m).turn d).1 = infTurn (infTurn d.1) := by
  by_cases h : infTurn d.1 ∈ _z24 k m
  · exact Or.inl (_z43 k m d h)
  · exact Or.inr (_z81 k m d h)
private lemma _z82 (k m : ℕ) {d e : HexDart k m}
    (h : (hxPMap k m).turn.SameCycle d e) :
    e.1 = d.1 ∨ e.1 = infTurn d.1 ∨ e.1 = infTurn (infTurn d.1) := by
  suffices ∀ n : ℕ, (((hxPMap k m).turn ^ n) d).1 = d.1 ∨
      (((hxPMap k m).turn ^ n) d).1 = infTurn d.1 ∨
      (((hxPMap k m).turn ^ n) d).1 = infTurn (infTurn d.1) by
    obtain ⟨n, _, rfl⟩ := _z22 (hxPMap k m).turn h
    exact this n
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases _z185 k m (((hxPMap k m).turn ^ n) d) with h1 | h2 <;>
      rcases ih with h0 | h0 | h0
    · exact Or.inr (Or.inl (h1.trans (congrArg infTurn h0)))
    · exact Or.inr (Or.inr (h1.trans (congrArg infTurn h0)))
    · exact Or.inl (h1.trans (by rw [h0, _z61]))
    · exact Or.inr (Or.inr (h2.trans (congrArg (fun z => infTurn (infTurn z)) h0)))
    · exact Or.inl (h2.trans (by rw [h0, _z61]))
    · exact Or.inr (Or.inl (h2.trans (by rw [h0, _z61])))
private lemma _z70 (k m : ℕ) {d e : HexDart k m}
    (h : (hxPMap k m).turn.SameCycle d e) : hvtx e.1 = hvtx d.1 := by
  rcases _z82 k m h with h0 | h1 | h2
  · rw [h0]
  · rw [h1, _z245]
  · rw [h2, _z245, _z245]
private lemma _z125 (k m : ℕ) (d : HexDart k m) :
    (hxPMap k m).deg d = 3 ↔
      infTurn d.1 ∈ _z24 k m ∧ infTurn (infTurn d.1) ∈ _z24 k m := by
  let P := hxPMap k m
  constructor
  · intro h3; by_contra hnot; rw [not_and_or] at hnot
    have hsq : (P.turn ^ 2) d = d := by
      rw [sq, Equiv.Perm.mul_apply]; apply Subtype.ext
      rcases hnot with h1 | h2
      · rw [_z43 k m (P.turn d) (by rw [_z81 k m d h1, _z61]; exact d.2),
            _z81 k m d h1, _z61]
      · have h1 := _z93 k m d.2 h2
        rw [_z81 k m (P.turn d) (by rw [_z43 k m d h1]; exact h2),
            _z43 k m d h1, _z61]
    have hdvd : (porbit P.turn d).card ∣ 2 := (_z40 P.turn d).mp hsq
    change (porbit P.turn d).card = 3 at h3; rw [h3] at hdvd; omega
  · rintro ⟨h1, h2⟩
    have ht1 : (P.turn d).1 = infTurn d.1 := _z43 k m d h1
    have ht2 : (P.turn (P.turn d)).1 = infTurn (infTurn d.1) := by
      rw [_z43 k m (P.turn d) (ht1 ▸ h2), ht1]
    have ht3 : (P.turn ^ 3) d = d := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', sq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      apply Subtype.ext
      rw [_z43 k m _ (by rw [ht2, _z61]; exact d.2), ht2, _z61]
    have hdvd : (porbit P.turn d).card ∣ 3 := (_z40 P.turn d).mp ht3
    have hpos := _z89 P.turn d
    have hne1 : (porbit P.turn d).card ≠ 1 := fun hc =>
      _z250 d.1 (ht1.symm.trans (congrArg Subtype.val (by
        have := _z13 P.turn d; rwa [hc, pow_one] at this)))
    have hne2 : (porbit P.turn d).card ≠ 2 := fun hc =>
      _z234 d.1 (ht2.symm.trans (congrArg Subtype.val (by
        have := _z13 P.turn d; rwa [hc, sq, Equiv.Perm.mul_apply] at this)))
    have hle : (porbit P.turn d).card ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    change (porbit P.turn d).card = 3; omega
private lemma _z198 (k m : ℕ) (d : HexDart k m) :
    (hxPMap k m).deg d = 2 ↔
      infTurn d.1 ∉ _z24 k m ∨ infTurn (infTurn d.1) ∉ _z24 k m := by
  classical
  let P := hxPMap k m
  have hle3 : P.deg d ≤ 3 := by
    have hsub : porbit P.turn d ⊆ {d, P.turn d, P.turn (P.turn d)} := by
      intro e he
      rcases _z82 k m (mem_porbit.mp he) with h0 | h1 | h2
      · rw [Subtype.ext h0]; exact Finset.mem_insert_self _ _
      · by_cases ht1 : infTurn d.1 ∈ _z24 k m
        · have : P.turn d = e := Subtype.ext ((_z43 k m d ht1).trans h1.symm)
          rw [← this]; simp
        · exact absurd (h1 ▸ e.2) ht1
      · by_cases ht1 : infTurn d.1 ∈ _z24 k m
        · have : P.turn (P.turn d) = e := Subtype.ext (by
            rw [_z43 k m (P.turn d) (by rw [_z43 k m d ht1]; exact h2 ▸ e.2),
                _z43 k m d ht1, ← h2])
          rw [← this]; simp
        · have : P.turn d = e := Subtype.ext ((_z81 k m d ht1).trans h2.symm)
          rw [← this]; simp
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have hge2 : 2 ≤ P.deg d := by
    have hne : P.turn d ≠ d := fun heq => by
      rcases _z185 k m d with h1 | h2
      · exact _z250 d.1 (h1.symm.trans (congrArg Subtype.val heq))
      · exact _z234 d.1 (h2.symm.trans (congrArg Subtype.val heq))
    have hne1 : (porbit P.turn d).card ≠ 1 := fun hc => by
      have := _z13 P.turn d
      rw [hc, pow_one] at this; exact hne this
    have hpos := _z89 P.turn d
    change 2 ≤ (porbit P.turn d).card; omega
  have h3 : P.deg d = 3 ↔ infTurn d.1 ∈ _z24 k m ∧ infTurn (infTurn d.1) ∈ _z24 k m :=
    _z125 k m d
  change P.deg d = 2 ↔ _
  constructor
  · intro h2; rw [← not_and_or, ← h3]; omega
  · intro hor; rw [← not_and_or, ← h3] at hor; omega
private lemma _z203 (k m : ℕ) (d : HexDart k m) (hin : inHex k m d.1.1) :
    ((hxPMap k m).face d).1 = (d.1.1, d.1.2 + 1) := by
  have hm : infTurn (infFlip d.1) ∈ _z24 k m := by
    rw [_z158, _z12]; exact Or.inl hin
  exact (_z43 k m ((hxPMap k m).flip d) hm).trans (_z158 d.1)
private lemma _z146 (k m : ℕ) (d : HexDart k m) (hin : inHex k m d.1.1) (j : ℕ) :
    (((hxPMap k m).face ^ j) d).1 = (d.1.1, d.1.2 + (j : ZMod 6)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hinj : inHex k m (((hxPMap k m).face ^ j) d).1.1 := by rw [ih]; exact hin
    rw [_z203 k m _ hinj, ih]
    exact Prod.ext rfl (by push_cast; ring)
private lemma _z189 (k m : ℕ) (d : HexDart k m) (hin : inHex k m d.1.1) :
    (porbit (hxPMap k m).face d).card = 6 := by
  let P := hxPMap k m
  have h6 : (P.face ^ 6) d = d :=
    Subtype.ext ((_z146 k m d hin 6).trans (Prod.ext rfl (z6_six d.1.2)))
  have hdvd : (porbit P.face d).card ∣ 6 := (_z40 P.face d).mp h6
  have hpos := _z89 P.face d
  have hle : (porbit P.face d).card ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hs := congrArg (fun x : HexDart k m => x.1.2) (_z13 P.face d)
  rw [_z146 k m d hin] at hs
  have hj0 : ((porbit P.face d).card : ZMod 6) = 0 :=
    add_left_cancel (a := d.1.2) (by simpa only [add_zero] using hs)
  have h6d : 6 ∣ (porbit P.face d).card := (ZMod.natCast_eq_zero_iff _ 6).mp hj0
  have := Nat.le_of_dvd hpos h6d
  dsimp only [P] at *; omega
private lemma _z251 (k m : ℕ) {d e : HexDart k m}
    (hd : ¬ inHex k m d.1.1) (he : ¬ inHex k m e.1.1)
    (hsc : (hxPMap k m).turn.SameCycle d e) : d = e := by
  rcases _z82 k m hsc with h0 | h1 | h2
  · exact Subtype.ext h0.symm
  · exact absurd (by rw [h1]; exact ((_z12 k m d.1).mp d.2).resolve_left hd) he
  · exfalso
    have he2 := ((_z12 k m e.1).mp e.2).resolve_left he
    rw [h2, _z176] at he2; exact hd he2
private lemma _z287 (k m : ℕ) (d : HexDart k m) (h2 : (hxPMap k m).deg d = 2) :
    ∃ e : HexDart k m, ¬ inHex k m e.1.1 ∧ (hxPMap k m).turn.SameCycle d e := by
  by_cases hd : ¬ inHex k m d.1.1
  · exact ⟨d, hd, Equiv.Perm.SameCycle.rfl⟩
  · push_neg at hd; rw [_z198] at h2
    rcases h2 with hnot1 | hnot2
    · refine ⟨(hxPMap k m).turn d, ?_, Equiv.Perm.SameCycle.rfl.apply_right⟩
      rw [_z81 k m d hnot1]; rw [_z12] at hnot1; push_neg at hnot1; exact hnot1.2
    · have h1 := _z93 k m d.2 hnot2
      refine ⟨(hxPMap k m).turn d, ?_, Equiv.Perm.SameCycle.rfl.apply_right⟩
      rw [_z43 k m d h1]; rw [_z12] at hnot2; push_neg at hnot2
      exact fun _ => hnot2.2 (by rw [_z176]; exact hd)
private def sidePt (h : ℤ × ℤ) (r : ZMod 6) (i : ℕ) : ℤ × ℤ :=
  (h.1 + (i : ℤ) * (hvec (r - 1)).1, h.2 + (i : ℤ) * (hvec (r - 1)).2)
private def sideTail (h : ℤ × ℤ) (r : ZMod 6) : ℕ → List ((ℤ × ℤ) × ZMod 6)
  | 0 => []
  | s + 1 => sideTail h r s ++ [(sidePt h r s + hvec r, r + 3), (sidePt h r s + hvec r, r + 4)]
private def sideWalk (h : ℤ × ℤ) (r : ZMod 6) (s : ℕ) : List ((ℤ × ℤ) × ZMod 6) :=
  (h + hvec (r + 1), r + 4) :: sideTail h r s
private lemma _z84 (h : ℤ × ℤ) (r : ZMod 6) (s : ℕ) :
    (sideTail h r s).length = 2 * s := by
  induction s with | zero => rfl | succ s ih => simp [sideTail, ih]; omega
private lemma _z20 (h : ℤ × ℤ) (r : ZMod 6) (s : ℕ) :
    (sideWalk h r s).length = 2 * s + 1 := by
  simp [sideWalk, _z84]
private lemma _z74 (h : ℤ × ℤ) (r : ZMod 6) (s : ℕ) :
    (sideWalk h r s)[0]'(by rw [_z20]; omega) = (h + hvec (r + 1), r + 4) := rfl
private lemma _z123 (h : ℤ × ℤ) (r : ZMod 6) (s i : ℕ) (hi : i < s) :
    (sideWalk h r s)[2 * i + 1]'(by rw [_z20]; omega) = (sidePt h r i + hvec r, r + 3) := by
  induction s with
  | zero => omega
  | succ s ih =>
    simp only [sideWalk, sideTail, List.getElem_cons_succ]
    by_cases hlt : i < s
    · rw [List.getElem_append_left (by rw [_z84]; omega)]
      exact ih hlt
    · have his : i = s := by omega
      subst his
      rw [List.getElem_append_right (by rw [_z84])]
      simp [_z84]
private lemma _z140 (h : ℤ × ℤ) (r : ZMod 6) (s i : ℕ) (hi : i < s) :
    (sideWalk h r s)[2 * i + 2]'(by rw [_z20]; omega) = (sidePt h r i + hvec r, r + 4) := by
  induction s with
  | zero => omega
  | succ s ih =>
    simp only [sideWalk, sideTail, List.getElem_cons_succ]
    by_cases hlt : i < s
    · rw [List.getElem_append_left (by rw [_z84]; omega)]
      exact ih hlt
    · have his : i = s := by omega
      subst his
      rw [List.getElem_append_right (by rw [_z84]; omega)]
      simp [_z84]
private lemma _z152 (k m : ℕ) (h : ℤ × ℤ) (r : ZMod 6) (s : ℕ)
    (hin : ∀ i ≤ s, inHex k m (sidePt h r i))
    (hout_r : ∀ i ≤ s, ¬ inHex k m (sidePt h r i + hvec r))
    (hout_r1 : ¬ inHex k m (h + hvec (r + 1)))
    (hout_r2 : ¬ inHex k m (h + hvec (r + 2))) :
    (∀ d ∈ sideWalk h r s, d ∈ _z24 k m ∧ ¬ inHex k m d.1) ∧
    (∀ j (hj : j < (sideWalk h r s).length),
      ∀ hmem : (sideWalk h r s)[j] ∈ _z24 k m,
        let d : HexDart k m := ⟨(sideWalk h r s)[j], hmem⟩
        (hxPMap k m).deg d = (side s)[j]'(by rw [PMap._z19, ← _z20 h r s]; exact hj) ∧
        ((hxPMap k m).face d).1 =
          if hlt : j + 1 < (sideWalk h r s).length then (sideWalk h r s)[j + 1]
          else (sidePt h r s + hvec r, r + 3)) := by
  have hpt_step : ∀ i : ℕ, sidePt h r i + hvec r + hvec (r + 4) = sidePt h r (i + 1) := fun i => by
    rw [add_assoc, hvec_r4]; ext <;> simp [sidePt, Nat.cast_add] <;> ring
  have hpt_rel : ∀ i : ℕ, sidePt h r (i + 1) + hvec (r + 1) = sidePt h r i + hvec r := fun i => by
    have hv := hvec_m1_1 r
    have h1 := congrArg Prod.fst hv; have h2 := congrArg Prod.snd hv; simp at h1 h2
    ext <;> simp [sidePt, Nat.cast_add] <;> linarith
  have hpt_out_r1 : ∀ i ≤ s, ¬ inHex k m (sidePt h r i + hvec (r + 1)) := by
    intro i hi; cases i with
    | zero => simpa [sidePt] using hout_r1
    | succ i' => rw [hpt_rel]; exact hout_r i' (by omega)
  have hmem_all : ∀ j (hj : j < 2 * s + 1),
      (sideWalk h r s)[j]'(by rw [_z20]; exact hj) ∈ _z24 k m ∧
      ¬ inHex k m ((sideWalk h r s)[j]'(by rw [_z20]; exact hj)).1 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [_z74, _z12]
      exact ⟨Or.inr (by rw [add_assoc, hvec_14, add_zero]; simpa [sidePt] using hin 0 (Nat.zero_le s)), hout_r1⟩
    · by_cases hodd : j % 2 = 1
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
        rw [_z123 h r s i (by omega), _z12]
        exact ⟨Or.inr (by rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]; exact hin i (by omega)),
          hout_r i (by omega)⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 2 := ⟨j / 2 - 1, by omega⟩
        rw [_z140 h r s i (by omega), _z12]
        exact ⟨Or.inr (by rw [hpt_step]; exact hin (i + 1) (by omega)), hout_r i (by omega)⟩
  refine ⟨fun d hd => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact hmem_all j (by rw [← _z20 h r s]; exact hj), ?_⟩
  have hface_c : ∀ (i : ℕ) (hi : i ≤ s) (x : HexDart k m),
      x.1 = (sidePt h r i + hvec (r + 1), r + 4) →
      ((hxPMap k m).face x).1 = (sidePt h r i + hvec r, r + 3) := by
    intro i hi x hx
    have hfl : ((hxPMap k m).flip x).1 = (sidePt h r i, r + 1) := by
      change infFlip x.1 = _; rw [hx]; exact Prod.ext (by simp only [infFlip, add_assoc, hvec_14, add_zero]) (z6_43 r)
    have ht1 : infTurn ((hxPMap k m).flip x).1 = (sidePt h r i + hvec (r + 1), r + 5) := by
      rw [hfl]; exact Prod.ext rfl (by dsimp only [infTurn]; ring)
    have hnot : infTurn ((hxPMap k m).flip x).1 ∉ _z24 k m := by
      rw [ht1, _z12]; push_neg
      exact ⟨hpt_out_r1 i hi, by rw [add_assoc, hvec_15]; exact hout_r i hi⟩
    rw [PMap._z65, _z81 k m _ hnot, ht1]
    exact Prod.ext (by simp only [infTurn, add_assoc, hvec_15]) (z6_54 r)
  intro j hj hmem d
  have hj' : j < 2 * s + 1 := by rw [← _z20 h r s]; exact hj
  rw [PMap._z256 s j (by rw [PMap._z19]; exact hj')]
  by_cases hj0 : j = 0
  · subst hj0; simp only [ite_true]
    have hdv : d.1 = (h + hvec (r + 1), r + 4) := _z74 h r s
    refine ⟨(_z198 k m d).mpr (Or.inr ?_), ?_⟩
    · rw [hdv, _z12]; push_neg; dsimp only [infTurn]
      have ht1 : h + hvec (r + 1) + hvec (r + 4) = h := by rw [add_assoc, hvec_14, add_zero]
      rw [ht1, z6_44, z6_24]
      exact ⟨hout_r2, by rw [add_assoc, hvec_20 r]; exact hout_r1⟩
    · have hf := hface_c 0 (Nat.zero_le s) d (by simpa [sidePt] using hdv)
      rw [hf]; split_ifs with hlt
      · have hs0 : 0 < s := by rw [_z20] at hlt; omega
        exact (_z123 h r s 0 hs0).symm
      · have hs0 : s = 0 := by rw [_z20] at hlt; omega
        subst hs0; rfl
  · by_cases hodd : j % 2 = 1
    · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
      have hi : i < s := by omega
      simp only [hj0, ite_false, show (2 * i + 1) % 2 ≠ 0 by omega]
      have hdv : d.1 = (sidePt h r i + hvec r, r + 3) := _z123 h r s i hi
      refine ⟨(_z198 k m d).mpr (Or.inr ?_), ?_⟩
      · rw [hdv, _z12]; push_neg; dsimp only [infTurn]
        have ht1 : sidePt h r i + hvec r + hvec (r + 3) = sidePt h r i := by
          rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]
        rw [ht1, z6_34, z6_14]
        exact ⟨hpt_out_r1 i (by omega), by rw [add_assoc, hvec_1m1 r]; exact hout_r i (by omega)⟩
      · have hlt : 2 * i + 1 + 1 < (sideWalk h r s).length := by rw [_z20]; omega
        rw [dif_pos hlt]
        have hfl : ((hxPMap k m).flip d).1 = (sidePt h r i, r) := by
          change infFlip d.1 = _; rw [hdv]
          exact Prod.ext (by simp only [infFlip, add_assoc, hvec_add3, add_neg_cancel, add_zero]) (z6_33 r)
        have ht1 : infTurn ((hxPMap k m).flip d).1 = (sidePt h r i + hvec r, r + 4) := by
          rw [hfl]; rfl
        have hmem1 : infTurn ((hxPMap k m).flip d).1 ∈ _z24 k m := by
          rw [ht1, _z12]; exact Or.inr (by rw [hpt_step]; exact hin (i + 1) (by omega))
        rw [PMap._z65, _z43 k m _ hmem1, ht1]
        exact (_z140 h r s i hi).symm
    · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 2 := ⟨j / 2 - 1, by omega⟩
      have hi : i < s := by omega
      simp only [hj0, ite_false, show (2 * i + 2) % 2 = 0 by omega, ite_true]
      have hdv : d.1 = (sidePt h r i + hvec r, r + 4) := _z140 h r s i hi
      refine ⟨(_z125 k m d).mpr ⟨?_, ?_⟩, ?_⟩
      · rw [hdv, _z12]; left; dsimp only [infTurn]; rw [hpt_step]; exact hin (i + 1) (by omega)
      · rw [hdv, _z12]; left; dsimp only [infTurn]
        rw [add_assoc, add_assoc, ← add_assoc (hvec r), hvec_044 r, add_zero]; exact hin i (by omega)
      · have hf := hface_c (i + 1) (by omega) d (by rw [hdv, hpt_rel])
        rw [hf]; split_ifs with hlt
        · have hi1 : i + 1 < s := by rw [_z20] at hlt; omega
          exact (by simpa only [show 2 * i + 2 + 1 = 2 * (i + 1) + 1 by omega] using
            (_z123 h r s (i + 1) hi1).symm)
        · have his : i + 1 = s := by rw [_z20] at hlt; omega
          simp only [his]
private lemma _z102 {α β : Type*} (A B : List α) (wA wB : List β)
    (P : α → Prop) (deg : ∀ a, P a → β) (step : ∀ a, P a → α) (nxt : α)
    (hLA : A.length = wA.length) (hLB : B.length = wB.length)
    (hBne : 0 < B.length)
    (hPA : ∀ a ∈ A, P a) (hPB : ∀ a ∈ B, P a)
    (hA : ∀ j (hj : j < A.length),
      deg A[j] (hPA _ (List.getElem_mem hj)) = wA[j]'(hLA ▸ hj) ∧
      step A[j] (hPA _ (List.getElem_mem hj)) = if h : j + 1 < A.length then A[j + 1] else B[0]'hBne)
    (hB : ∀ j (hj : j < B.length),
      deg B[j] (hPB _ (List.getElem_mem hj)) = wB[j]'(hLB ▸ hj) ∧
      step B[j] (hPB _ (List.getElem_mem hj)) = if h : j + 1 < B.length then B[j + 1] else nxt) :
    ∀ j (hj : j < (A ++ B).length),
      let hP := List.forall_mem_append.mpr ⟨hPA, hPB⟩ _ (List.getElem_mem hj)
      deg (A ++ B)[j] hP = (wA ++ wB)[j]'(by simp [hLA, hLB] at hj ⊢; exact hj) ∧
      step (A ++ B)[j] hP = if h : j + 1 < (A ++ B).length then (A ++ B)[j + 1] else nxt := by
  intro j hj
  by_cases hlt : j < A.length
  · have hg : (A ++ B)[j] = A[j] := List.getElem_append_left hlt
    have hgw : (wA ++ wB)[j]'(by simp [hLA, hLB] at hj ⊢; exact hj) = wA[j]'(hLA ▸ hlt) :=
      List.getElem_append_left (hLA ▸ hlt)
    have hspec := hA j hlt
    refine ⟨?_, ?_⟩
    · simp only [hg, hgw]; exact hspec.1
    · simp only [hg]; rw [hspec.2]
      have hj1 : j + 1 < (A ++ B).length := by rw [List.length_append]; omega
      rw [dif_pos hj1]
      split_ifs with h1
      · exact (List.getElem_append_left h1).symm
      · have heq : j + 1 = A.length := by omega
        rw [List.getElem_append_right (by omega)]; simp [heq]
  · have hge : A.length ≤ j := by omega
    have hjB : j - A.length < B.length := by rw [List.length_append] at hj; omega
    have hg : (A ++ B)[j] = B[j - A.length] := List.getElem_append_right hge
    have hgw : (wA ++ wB)[j]'(by simp [hLA, hLB] at hj ⊢; exact hj) = wB[j - A.length]'(hLB ▸ hjB) := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    have hspec := hB (j - A.length) hjB
    refine ⟨?_, ?_⟩
    · simp only [hg, hgw]; exact hspec.1
    · simp only [hg]; rw [hspec.2]
      split_ifs with h1 h2 h2
      · rw [List.getElem_append_right (by omega)]; congr 1; omega
      · rw [List.length_append] at h2; omega
      · rw [List.length_append] at h2; omega
      · rfl
private def bdyList (k m : ℕ) : List ((ℤ × ℤ) × ZMod 6) :=
  sideWalk (0, (k + m : ℤ)) 1 k ++
  (sideWalk ((k : ℤ), (k + m : ℤ)) 0 m ++
  (sideWalk ((k + m : ℤ), (k : ℤ)) 5 k ++
  (sideWalk ((k + m : ℤ), 0) 4 m ++
  (sideWalk ((k : ℤ), 0) 3 k ++
   sideWalk (0, (k : ℤ)) 2 m))))
private lemma _z83 (k m : ℕ) : (bdyList k m).length = 6 * (k + m + 1) := by
  unfold bdyList; simp only [List.length_append, _z20]; omega
private lemma _z131 {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) {i₁ i₂ : ℕ} (hi : i₁ = i₂)
    (h1 : i₁ < l₁.length) (h2 : i₂ < l₂.length) : l₁[i₁]'h1 = l₂[i₂]'h2 := by
  subst hl hi; rfl
private lemma _z165 (k m : ℕ) :
    (∀ d ∈ bdyList k m, d ∈ _z24 k m ∧ ¬ inHex k m d.1) ∧
    (∀ j (hj : j < (bdyList k m).length),
      ∀ hmem : (bdyList k m)[j] ∈ _z24 k m,
        let d : HexDart k m := ⟨(bdyList k m)[j], hmem⟩
        (hxPMap k m).deg d = (_z0 [k, m, k, m, k, m])[j]'(by
          rw [PMap._z10]; simp; rw [_z83] at hj; omega) ∧
        ((hxPMap k m).face d).1 =
          (bdyList k m)[(j + 1) % (bdyList k m).length]'(Nat.mod_lt _ (by rw [_z83]; omega))) := by
  have hv0 : hvec (1 - 1) = (1, 0) := by decide
  have hv1 : hvec (0 - 1) = (1, -1) := by decide
  have hv2 : hvec (5 - 1) = (0, -1) := by decide
  have hv3 : hvec (4 - 1) = (-1, 0) := by decide
  have hv4 : hvec (3 - 1) = (-1, 1) := by decide
  have hv5 : hvec (2 - 1) = (0, 1) := by decide
  have hp01 : hvec (1 + 1) = (-1, 1) := by decide
  have hp02 : hvec (1 + 2) = (-1, 0) := by decide
  have hp11 : hvec (0 + 1) = (0, 1) := by decide
  have hp12 : hvec (0 + 2) = (-1, 1) := by decide
  have hp21 : hvec (5 + 1) = (1, 0) := by decide
  have hp22 : hvec (5 + 2) = (0, 1) := by decide
  have hp31 : hvec (4 + 1) = (1, -1) := by decide
  have hp32 : hvec (4 + 2) = (1, 0) := by decide
  have hp41 : hvec (3 + 1) = (0, -1) := by decide
  have hp42 : hvec (3 + 2) = (1, -1) := by decide
  have hp51 : hvec (2 + 1) = (-1, 0) := by decide
  have hp52 : hvec (2 + 2) = (0, -1) := by decide
  have hS0 := _z152 k m (0, (k + m : ℤ)) 1 k
    (fun i hi => by simp only [inHex, sidePt, hv0]; omega)
    (fun i hi h => by simp only [inHex, sidePt, hv0, hvec_1, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp01, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp02, Prod.fst_add, Prod.snd_add] at h; omega)
  have hS1 := _z152 k m ((k : ℤ), (k + m : ℤ)) 0 m
    (fun i hi => by simp only [inHex, sidePt, hv1]; omega)
    (fun i hi h => by simp only [inHex, sidePt, hv1, hvec_0, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp11, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp12, Prod.fst_add, Prod.snd_add] at h; omega)
  have hS2 := _z152 k m ((k + m : ℤ), (k : ℤ)) 5 k
    (fun i hi => by simp only [inHex, sidePt, hv2]; omega)
    (fun i hi h => by simp only [inHex, sidePt, hv2, hvec_5, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp21, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp22, Prod.fst_add, Prod.snd_add] at h; omega)
  have hS3 := _z152 k m ((k + m : ℤ), 0) 4 m
    (fun i hi => by simp only [inHex, sidePt, hv3]; omega)
    (fun i hi h => by simp only [inHex, sidePt, hv3, hvec_4, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp31, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp32, Prod.fst_add, Prod.snd_add] at h; omega)
  have hS4 := _z152 k m ((k : ℤ), 0) 3 k
    (fun i hi => by simp only [inHex, sidePt, hv4]; omega)
    (fun i hi h => by simp only [inHex, sidePt, hv4, hvec_3, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp41, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp42, Prod.fst_add, Prod.snd_add] at h; omega)
  have hS5 := _z152 k m (0, (k : ℤ)) 2 m
    (fun i hi => by simp only [inHex, sidePt, hv5]; omega)
    (fun i hi h => by simp only [inHex, sidePt, hv5, hvec_2, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp51, Prod.fst_add, Prod.snd_add] at h; omega)
    (fun h => by simp only [inHex, hp52, Prod.fst_add, Prod.snd_add] at h; omega)
  have hm45 := List.forall_mem_append.mpr ⟨hS4.1, hS5.1⟩
  have hm35 := List.forall_mem_append.mpr ⟨hS3.1, hm45⟩
  have hm25 := List.forall_mem_append.mpr ⟨hS2.1, hm35⟩
  have hm15 := List.forall_mem_append.mpr ⟨hS1.1, hm25⟩
  have hm05 : ∀ d ∈ bdyList k m, d ∈ _z24 k m ∧ ¬ inHex k m d.1 :=
    List.forall_mem_append.mpr ⟨hS0.1, hm15⟩
  refine ⟨hm05, ?_⟩
  let dg : ∀ a, a ∈ _z24 k m → ℕ := fun a ha => (hxPMap k m).deg ⟨a, ha⟩
  let st : ∀ a, a ∈ _z24 k m → (ℤ × ℤ) × ZMod 6 := fun a ha => ((hxPMap k m).face ⟨a, ha⟩).1
  have hc45 := _z102 _ _ (side k) (side m) (· ∈ _z24 k m) dg st
    ((-1, (k + m + 1 : ℤ)), 5)
    (by rw [_z20, PMap._z19]) (by rw [_z20, PMap._z19])
    (by rw [_z20]; omega) (fun a ha => (hS4.1 a ha).1) (fun a ha => (hS5.1 a ha).1)
    (fun j hj => by
      have h := hS4.2 j hj (hS4.1 _ (List.getElem_mem hj)).1
      refine ⟨h.1, h.2.trans ?_⟩
      split_ifs
      · rfl
      · rw [_z74]; refine Prod.ext (Prod.ext ?_ ?_) (by dsimp only; decide) <;>
          simp only [sidePt, hv4, hvec_3, hp51, Prod.fst_add, Prod.snd_add] <;> omega)
    (fun j hj => by
      have h := hS5.2 j hj (hS5.1 _ (List.getElem_mem hj)).1
      refine ⟨h.1, h.2.trans ?_⟩
      split_ifs
      · rfl
      · refine Prod.ext (Prod.ext ?_ ?_) (by dsimp only; decide) <;>
          simp only [sidePt, hv5, hvec_2, Prod.fst_add, Prod.snd_add] <;> omega)
  have hc35 := _z102 _ _ (side m) (side k ++ side m) (· ∈ _z24 k m) dg st
    ((-1, (k + m + 1 : ℤ)), 5)
    (by rw [_z20, PMap._z19]) (by simp only [List.length_append, _z20, PMap._z19])
    (by simp only [List.length_append, _z20]; omega) (fun a ha => (hS3.1 a ha).1) (fun a ha => (hm45 a ha).1)
    (fun j hj => by
      have h := hS3.2 j hj (hS3.1 _ (List.getElem_mem hj)).1
      refine ⟨h.1, h.2.trans ?_⟩
      split_ifs
      · rfl
      · rw [List.getElem_append_left (by rw [_z20]; omega), _z74]
        refine Prod.ext (Prod.ext ?_ ?_) (by dsimp only; decide) <;>
          simp only [sidePt, hv3, hvec_4, hp41, Prod.fst_add, Prod.snd_add] <;> omega)
    hc45
  have hc25 := _z102 _ _ (side k) (side m ++ (side k ++ side m)) (· ∈ _z24 k m) dg st
    ((-1, (k + m + 1 : ℤ)), 5)
    (by rw [_z20, PMap._z19]) (by simp only [List.length_append, _z20, PMap._z19])
    (by simp only [List.length_append, _z20]; omega) (fun a ha => (hS2.1 a ha).1) (fun a ha => (hm35 a ha).1)
    (fun j hj => by
      have h := hS2.2 j hj (hS2.1 _ (List.getElem_mem hj)).1
      refine ⟨h.1, h.2.trans ?_⟩
      split_ifs
      · rfl
      · rw [List.getElem_append_left (by rw [_z20]; omega), _z74]
        refine Prod.ext (Prod.ext ?_ ?_) (by dsimp only; decide) <;>
          simp only [sidePt, hv2, hvec_5, hp31, Prod.fst_add, Prod.snd_add] <;> omega)
    hc35
  have hc15 := _z102 _ _ (side m) (side k ++ (side m ++ (side k ++ side m))) (· ∈ _z24 k m) dg st
    ((-1, (k + m + 1 : ℤ)), 5)
    (by rw [_z20, PMap._z19]) (by simp only [List.length_append, _z20, PMap._z19])
    (by simp only [List.length_append, _z20]; omega) (fun a ha => (hS1.1 a ha).1) (fun a ha => (hm25 a ha).1)
    (fun j hj => by
      have h := hS1.2 j hj (hS1.1 _ (List.getElem_mem hj)).1
      refine ⟨h.1, h.2.trans ?_⟩
      split_ifs
      · rfl
      · rw [List.getElem_append_left (by rw [_z20]; omega), _z74]
        refine Prod.ext (Prod.ext ?_ ?_) (by dsimp only; decide) <;>
          simp only [sidePt, hv1, hvec_0, hp21, Prod.fst_add, Prod.snd_add] <;> omega)
    hc25
  have hc05 := _z102 _ _ (side k) (side m ++ (side k ++ (side m ++ (side k ++ side m))))
    (· ∈ _z24 k m) dg st ((-1, (k + m + 1 : ℤ)), 5)
    (by rw [_z20, PMap._z19]) (by simp only [List.length_append, _z20, PMap._z19])
    (by simp only [List.length_append, _z20]; omega) (fun a ha => (hS0.1 a ha).1) (fun a ha => (hm15 a ha).1)
    (fun j hj => by
      have h := hS0.2 j hj (hS0.1 _ (List.getElem_mem hj)).1
      refine ⟨h.1, h.2.trans ?_⟩
      split_ifs
      · rfl
      · rw [List.getElem_append_left (by rw [_z20]; omega), _z74]
        refine Prod.ext (Prod.ext ?_ ?_) (by dsimp only; decide) <;>
          simp only [sidePt, hv0, hvec_1, hp11, Prod.fst_add, Prod.snd_add] <;> omega)
    hc15
  have hbw_eq : _z0 [k, m, k, m, k, m] =
      side k ++ (side m ++ (side k ++ (side m ++ (side k ++ side m)))) := by
    simp [_z0]
  have h0 : (bdyList k m)[0]'(by rw [_z83]; omega) = ((-1, (k + m + 1 : ℤ)), 5) := by
    unfold bdyList; rw [List.getElem_append_left (by rw [_z20]; omega), _z74]
    exact Prod.ext (Prod.ext (by simp only [hp01, Prod.fst_add]; omega) (by simp only [hp01, Prod.snd_add])) (by dsimp only; decide)
  intro j hj hmem
  have hc := hc05 j hj
  refine ⟨hc.1.trans (_z131 hbw_eq.symm rfl _ _), hc.2.trans ?_⟩
  change (if hlt : j + 1 < (bdyList k m).length then (bdyList k m)[j + 1] else ((-1, (k + m + 1 : ℤ)), 5)) = _
  split_ifs with hlt
  · have hmod : (j + 1) % (bdyList k m).length = j + 1 := Nat.mod_eq_of_lt hlt
    exact _z131 rfl hmod.symm _ _
  · have hmod : (j + 1) % (bdyList k m).length = 0 := by
      have : j + 1 = (bdyList k m).length := by omega
      rw [this, Nat.mod_self]
    rw [← h0]; exact _z131 rfl hmod.symm _ _
private lemma _z297 (k m : ℕ) :
    letI := Classical.decPred (inHex k m)
    ((_z24 k m).filter (fun d => ¬ inHex k m d.1)).card = 6 * (k + m + 1) := by
  classical
  let S_out := (_z24 k m).filter (fun d => ¬ inHex k m d.1)
  have hbij : S_out.card = (Finset.univ : Finset (ZMod 6 × Fin (k + m + 1))).card := by
    let f : ZMod 6 × Fin (k + m + 1) → (ℤ × ℤ) × ZMod 6
      | (⟨0, _⟩, i) => infFlip ((min (k + m : ℤ) (2 * k + m - i.1), (i.1 : ℤ)), 0)
      | (⟨1, _⟩, i) => infFlip (((i.1 : ℤ), min (k + m : ℤ) (2 * k + m - i.1)), 1)
      | (⟨2, _⟩, i) => infFlip ((max 0 (k + i.1 - (k + m : ℤ)), (k : ℤ) + i.1 - max 0 (k + i.1 - (k + m : ℤ))), 2)
      | (⟨3, _⟩, i) => infFlip ((max 0 (k - (i.1 : ℤ)), (i.1 : ℤ)), 3)
      | (⟨4, _⟩, i) => infFlip (((i.1 : ℤ), max 0 (k - (i.1 : ℤ))), 4)
      | (⟨5, _⟩, i) => infFlip (((k : ℤ) + i.1 - max 0 (k + i.1 - (k + m : ℤ)), max 0 (k + i.1 - (k + m : ℤ))), 5)
    symm
    apply Finset.card_bij (fun p _ => f p)
    · rintro ⟨r, ⟨i, hi⟩⟩ _
      simp only [S_out, Finset.mem_filter, _z12]
      fin_cases r
      · dsimp only [f, infFlip]; rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]
        refine ⟨Or.inr ?_, ?_⟩ <;> simp only [inHex, hvec_0, Prod.fst_add, Prod.snd_add] <;> omega
      · dsimp only [f, infFlip]; rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]
        refine ⟨Or.inr ?_, ?_⟩ <;> simp only [inHex, hvec_1, Prod.fst_add, Prod.snd_add] <;> omega
      · dsimp only [f, infFlip]; rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]
        refine ⟨Or.inr ?_, ?_⟩ <;> simp only [inHex, hvec_2, Prod.fst_add, Prod.snd_add] <;> omega
      · dsimp only [f, infFlip]; rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]
        refine ⟨Or.inr ?_, ?_⟩ <;> simp only [inHex, hvec_3, Prod.fst_add, Prod.snd_add] <;> omega
      · dsimp only [f, infFlip]; rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]
        refine ⟨Or.inr ?_, ?_⟩ <;> simp only [inHex, hvec_4, Prod.fst_add, Prod.snd_add] <;> omega
      · dsimp only [f, infFlip]; rw [add_assoc, hvec_add3, add_neg_cancel, add_zero]
        refine ⟨Or.inr ?_, ?_⟩ <;> simp only [inHex, hvec_5, Prod.fst_add, Prod.snd_add] <;> omega
    · rintro ⟨r₁, i₁⟩ _ ⟨r₂, i₂⟩ _ heq
      have hr : r₁ = r₂ := by
        have h2 := congrArg Prod.snd heq
        fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (dsimp only [f, infFlip] at h2; exact absurd h2 (by decide))
      subst hr; congr 1; apply Fin.ext
      have h1 := congrArg Prod.fst heq
      fin_cases r₁ <;>
        (dsimp only [f, infFlip] at h1;
         simp only [hvec_0, hvec_1, hvec_2, hvec_3, hvec_4, hvec_5, Prod.mk_add_mk, Prod.mk.injEq] at h1; omega)
    · intro d hd
      simp only [S_out, Finset.mem_filter, _z12] at hd
      have hin : inHex k m (d.1 + hvec d.2) := hd.1.resolve_left hd.2
      rcases d with ⟨⟨x, y⟩, r⟩; have hout := hd.2
      unfold inHex at hin hout
      rcases _z282 r with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hvec_0, hvec_1, hvec_2, hvec_3, hvec_4, hvec_5, Prod.fst_add, Prod.snd_add] at hin hout
      · refine ⟨⟨⟨3, by decide⟩, ⟨y.toNat, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f, infFlip]
        exact Prod.ext (Prod.ext (by simp only [hvec_3, Prod.fst_add, Fin.val_mk]; omega)
          (by simp only [hvec_3, Prod.snd_add, Fin.val_mk]; omega)) (by dsimp only; decide)
      · refine ⟨⟨⟨4, by decide⟩, ⟨x.toNat, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f, infFlip]
        exact Prod.ext (Prod.ext (by simp only [hvec_4, Prod.fst_add, Fin.val_mk]; omega)
          (by simp only [hvec_4, Prod.snd_add, Fin.val_mk]; omega)) (by dsimp only; decide)
      · refine ⟨⟨⟨5, by decide⟩, ⟨(x + y - k).toNat, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f, infFlip]
        exact Prod.ext (Prod.ext (by simp only [hvec_5, Prod.fst_add, Fin.val_mk]; omega)
          (by simp only [hvec_5, Prod.snd_add, Fin.val_mk]; omega)) (by dsimp only; decide)
      · refine ⟨⟨⟨0, by decide⟩, ⟨y.toNat, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f, infFlip]
        exact Prod.ext (Prod.ext (by simp only [hvec_0, Prod.fst_add, Fin.val_mk]; omega)
          (by simp only [hvec_0, Prod.snd_add, Fin.val_mk]; omega)) (by dsimp only; decide)
      · refine ⟨⟨⟨1, by decide⟩, ⟨x.toNat, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f, infFlip]
        exact Prod.ext (Prod.ext (by simp only [hvec_1, Prod.fst_add, Fin.val_mk]; omega)
          (by simp only [hvec_1, Prod.snd_add, Fin.val_mk]; omega)) (by dsimp only; decide)
      · refine ⟨⟨⟨2, by decide⟩, ⟨(x + y - k).toNat, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f, infFlip]
        exact Prod.ext (Prod.ext (by simp only [hvec_2, Prod.fst_add, Fin.val_mk]; omega)
          (by simp only [hvec_2, Prod.snd_add, Fin.val_mk]; omega)) (by dsimp only; decide)
  rw [hbij, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
private lemma _z210 (k m : ℕ) {d : (ℤ × ℤ) × ZMod 6}
    (hd : d ∈ _z24 k m) (hout : ¬ inHex k m d.1) : d ∈ bdyList k m := by
  have hin : inHex k m (d.1 + hvec d.2) := ((_z12 k m d).mp hd).resolve_left hout
  rcases d with ⟨⟨x, y⟩, r⟩; unfold inHex at hin hout
  have hv0 : hvec (1 - 1) = (1, 0) := by decide
  have hv1 : hvec (0 - 1) = (1, -1) := by decide
  have hv2 : hvec (5 - 1) = (0, -1) := by decide
  have hv3 : hvec (4 - 1) = (-1, 0) := by decide
  have hv4 : hvec (3 - 1) = (-1, 1) := by decide
  have hv5 : hvec (2 - 1) = (0, 1) := by decide
  have hp01 : hvec (1 + 1) = (-1, 1) := by decide
  have hp11 : hvec (0 + 1) = (0, 1) := by decide
  have hp21 : hvec (5 + 1) = (1, 0) := by decide
  have hp31 : hvec (4 + 1) = (1, -1) := by decide
  have hp41 : hvec (3 + 1) = (0, -1) := by decide
  have hp51 : hvec (2 + 1) = (-1, 0) := by decide
  have hsw : ∀ (h : ℤ × ℤ) (r0 : ZMod 6) (s : ℕ) (z : (ℤ × ℤ) × ZMod 6),
      (z = (h + hvec (r0 + 1), r0 + 4) ∨
       ∃ i < s, z = (sidePt h r0 i + hvec r0, r0 + 3) ∨ z = (sidePt h r0 i + hvec r0, r0 + 4)) →
      z ∈ sideWalk h r0 s := by
    rintro h r0 s z (rfl | ⟨i, hi, rfl | rfl⟩)
    · rw [← _z74 h r0 s]; exact List.getElem_mem _
    · rw [← _z123 h r0 s i hi]; exact List.getElem_mem _
    · rw [← _z140 h r0 s i hi]; exact List.getElem_mem _
  unfold bdyList; simp only [List.mem_append]
  rcases _z282 r with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hvec_0, hvec_1, hvec_2, hvec_3, hvec_4, hvec_5, Prod.fst_add, Prod.snd_add] at hin hout
  · by_cases hx : x = -1
    · by_cases hy : y = k
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsw _ _ _ _ (Or.inl (Prod.ext (Prod.ext (by simp only [hp51, Prod.fst_add]; omega) (by simp only [hp51, Prod.snd_add]; omega)) (by dsimp only; decide))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsw _ _ _ _ (Or.inr ⟨(y - k - 1).toNat, by omega, Or.inr (Prod.ext (Prod.ext (by simp only [sidePt, hv5, hvec_2, Prod.fst_add]; omega) (by simp only [sidePt, hv5, hvec_2, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(k - 1 - x).toNat, by omega, Or.inl (Prod.ext (Prod.ext (by simp only [sidePt, hv4, hvec_3, Prod.fst_add]; omega) (by simp only [sidePt, hv4, hvec_3, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))))))
  · by_cases hxy : x + y = k - 1
    · by_cases hy : y = -1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inl (Prod.ext (Prod.ext (by simp only [hp41, Prod.fst_add]; omega) (by simp only [hp41, Prod.snd_add]; omega)) (by dsimp only; decide))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(k - 1 - x).toNat, by omega, Or.inr (Prod.ext (Prod.ext (by simp only [sidePt, hv4, hvec_3, Prod.fst_add]; omega) (by simp only [sidePt, hv4, hvec_3, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(k + m - x).toNat, by omega, Or.inl (Prod.ext (Prod.ext (by simp only [sidePt, hv3, hvec_4, Prod.fst_add]; omega) (by simp only [sidePt, hv3, hvec_4, Prod.snd_add]; omega)) (by dsimp only; decide))⟩)))))
  · by_cases hy : y = -1
    · by_cases hx : x = k + m + 1
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inl (Prod.ext (Prod.ext (by simp only [hp31, Prod.fst_add]; omega) (by simp only [hp31, Prod.snd_add]; omega)) (by dsimp only; decide)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(k + m - x).toNat, by omega, Or.inr (Prod.ext (Prod.ext (by simp only [sidePt, hv3, hvec_4, Prod.fst_add]; omega) (by simp only [sidePt, hv3, hvec_4, Prod.snd_add]; omega)) (by dsimp only; decide))⟩)))))
    · exact Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(k - 1 - y).toNat, by omega, Or.inl (Prod.ext (Prod.ext (by simp only [sidePt, hv2, hvec_5, Prod.fst_add]; omega) (by simp only [sidePt, hv2, hvec_5, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))))
  · by_cases hx : x = k + m + 1
    · by_cases hy : y = k
      · exact Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inl (Prod.ext (Prod.ext (by simp only [hp21, Prod.fst_add]; omega) (by simp only [hp21, Prod.snd_add]; omega)) (by dsimp only; decide))))))
      · exact Or.inr (Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(k - 1 - y).toNat, by omega, Or.inr (Prod.ext (Prod.ext (by simp only [sidePt, hv2, hvec_5, Prod.fst_add]; omega) (by simp only [sidePt, hv2, hvec_5, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))))
    · exact Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(x - 1 - k).toNat, by omega, Or.inl (Prod.ext (Prod.ext (by simp only [sidePt, hv1, hvec_0, Prod.fst_add]; omega) (by simp only [sidePt, hv1, hvec_0, Prod.snd_add]; omega)) (by dsimp only; decide))⟩)))
  · by_cases hy : y = k + m + 1
    · by_cases hx : x = k
      · exact Or.inr (Or.inl (hsw _ _ _ _ (Or.inl (Prod.ext (Prod.ext (by simp only [hp11, Prod.fst_add]; omega) (by simp only [hp11, Prod.snd_add]; omega)) (by dsimp only; decide)))))
      · exact Or.inl (hsw _ _ _ _ (Or.inr ⟨x.toNat, by omega, Or.inl (Prod.ext (Prod.ext (by simp only [sidePt, hv0, hvec_1, Prod.fst_add]; omega) (by simp only [sidePt, hv0, hvec_1, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))
    · exact Or.inr (Or.inl (hsw _ _ _ _ (Or.inr ⟨(x - 1 - k).toNat, by omega, Or.inr (Prod.ext (Prod.ext (by simp only [sidePt, hv1, hvec_0, Prod.fst_add]; omega) (by simp only [sidePt, hv1, hvec_0, Prod.snd_add]; omega)) (by dsimp only; decide))⟩)))
  · by_cases hy : y = k + m + 1
    · by_cases hx : x = -1
      · exact Or.inl (hsw _ _ _ _ (Or.inl (Prod.ext (Prod.ext (by simp only [hp01, Prod.fst_add]; omega) (by simp only [hp01, Prod.snd_add]; omega)) (by dsimp only; decide))))
      · exact Or.inl (hsw _ _ _ _ (Or.inr ⟨x.toNat, by omega, Or.inr (Prod.ext (Prod.ext (by simp only [sidePt, hv0, hvec_1, Prod.fst_add]; omega) (by simp only [sidePt, hv0, hvec_1, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsw _ _ _ _ (Or.inr ⟨(y - 1 - k).toNat, by omega, Or.inl (Prod.ext (Prod.ext (by simp only [sidePt, hv5, hvec_2, Prod.fst_add]; omega) (by simp only [sidePt, hv5, hvec_2, Prod.snd_add]; omega)) (by dsimp only; decide))⟩))))))
private lemma _z298 (k m : ℕ) : (bdyList k m).Nodup := by
  classical
  let S_out := (_z24 k m).filter (fun d => ¬ inHex k m d.1)
  have hsub : S_out ⊆ (bdyList k m).toFinset := fun d hd =>
    List.mem_toFinset.mpr (_z210 k m (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
  have hge : 6 * (k + m + 1) ≤ (bdyList k m).toFinset.card :=
    (_z297 k m) ▸ Finset.card_le_card hsub
  have hle := List.toFinset_card_le (bdyList k m)
  have hded : (bdyList k m).dedup.length = (bdyList k m).length := by
    rw [← List.card_toFinset]; rw [_z83] at hle ⊢; omega
  exact (List.dedup_sublist (bdyList k m)).eq_of_length hded ▸ List.nodup_dedup (bdyList k m)
private lemma _z87 (k m : ℕ) (j : ℕ) :
    (((hxPMap k m).face ^ j) (hxRoot k m)).1 =
      (bdyList k m)[j % (bdyList k m).length]'(Nat.mod_lt _ (by rw [_z83]; omega)) := by
  induction j with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.zero_mod]
    unfold bdyList; rw [List.getElem_append_left (by rw [_z20]; omega), _z74]
    have hp01 : hvec (1 + 1) = (-1, 1) := by decide
    exact Prod.ext (Prod.ext (by simp only [hxRoot, hp01, Prod.fst_add]; omega)
      (by simp only [hxRoot, hp01, Prod.snd_add])) (by dsimp only [hxRoot]; decide)
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    set L := (bdyList k m).length
    have hL : 0 < L := by rw [show L = (bdyList k m).length from rfl, _z83]; omega
    have hjmod : j % L < L := Nat.mod_lt j hL
    have hmem := ((_z165 k m).1 _ (List.getElem_mem hjmod)).1
    have hstep := ((_z165 k m).2 (j % L) hjmod hmem).2
    have heq : ((hxPMap k m).face ^ j) (hxRoot k m) = ⟨(bdyList k m)[j % L]'hjmod, hmem⟩ := Subtype.ext ih
    rw [heq, hstep]
    exact _z131 rfl (by simp only [L, Nat.mod_add_mod]) _ _
private lemma _z177 (k m : ℕ) : (hxPMap k m).outside.card = 6 * (k + m + 1) := by
  let P := hxPMap k m
  have hL := _z83 k m
  have hper : (P.face ^ (bdyList k m).length) P.root = P.root := Subtype.ext (by
    change (((hxPMap k m).face ^ (bdyList k m).length) (hxRoot k m)).1 = (hxRoot k m).1
    have h0 : (((hxPMap k m).face ^ 0) (hxRoot k m)).1 = (hxRoot k m).1 := rfl
    rw [← h0, _z87, _z87]
    exact _z131 rfl (by simp) _ _)
  have hdvd : P.outside.card ∣ (bdyList k m).length :=
    (_z40 P.face P.root).mp hper
  have hpos := _z89 P.face P.root
  have hle : P.outside.card ≤ (bdyList k m).length := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hne' : P.outside.card ≠ (bdyList k m).length := by rw [hL]; exact hne
  have hlt : P.outside.card < (bdyList k m).length := by omega
  have hval : (((hxPMap k m).face ^ P.outside.card) (hxRoot k m)).1 = (hxRoot k m).1 :=
    congrArg Subtype.val (_z13 P.face P.root)
  have hval2 : (bdyList k m)[P.outside.card]'hlt = (bdyList k m)[0]'(by omega) := by
    have h1 := (_z87 k m P.outside.card).symm.trans hval
    have h0 : (hxRoot k m).1 = (bdyList k m)[0]'(by omega) := by simpa using _z87 k m 0
    exact (_z131 rfl (Nat.mod_eq_of_lt hlt).symm _ _).trans (h1.trans h0)
  have : (⟨P.outside.card, hlt⟩ : Fin (bdyList k m).length) = ⟨0, by omega⟩ :=
    List.nodup_iff_injective_getElem.mp (_z298 k m) hval2
  have hzero : P.outside.card = 0 := congrArg Fin.val this
  dsimp only [PMap.outside] at hzero; omega
private lemma _z96 (k m : ℕ) (d : HexDart k m) :
    d ∈ (hxPMap k m).outside ↔ ¬ inHex k m d.1.1 := by
  constructor
  · intro hd
    obtain ⟨j, _, rfl⟩ := _z22 (hxPMap k m).face (mem_porbit.mp hd)
    change ¬ inHex k m (((hxPMap k m).face ^ j) (hxRoot k m)).1.1
    rw [_z87]; exact ((_z165 k m).1 _ (List.getElem_mem _)).2
  · intro hout
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (_z210 k m d.2 hout)
    have heq : ((hxPMap k m).face ^ j) (hxRoot k m) = d :=
      Subtype.ext ((_z87 k m j).trans ((_z131 rfl (Nat.mod_eq_of_lt hj) _ _).trans hget))
    rw [← heq]; exact mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
private lemma hxBdyWord (k m : ℕ) :
    (hxPMap k m).bdyWord (hxRoot k m) = _z0 [k, m, k, m, k, m] := by
  apply List.ext_getElem
  · rw [PMap.bdyWord, List.length_map, List.length_range, _z177, PMap._z10]
    simp; omega
  · intro j hj1 _
    simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
    have hjL : j < (bdyList k m).length := by
      rw [_z83]; rw [PMap.bdyWord, List.length_map, List.length_range, _z177] at hj1; exact hj1
    have hmem := ((_z165 k m).1 _ (List.getElem_mem hjL)).1
    have heq : ((hxPMap k m).face ^ j) (hxRoot k m) = ⟨(bdyList k m)[j]'hjL, hmem⟩ :=
      Subtype.ext ((_z87 k m j).trans (_z131 rfl (Nat.mod_eq_of_lt hjL) _ _))
    rw [heq]; exact ((_z165 k m).2 j hjL hmem).1
private lemma _z190 (k m : ℕ) (h : ℤ × ℤ) (hin : inHex k m h)
    (v : HexDart k m) (r₁ r₂ : ZMod 6)
    (h1 : ¬ (hxPMap k m).turn.SameCycle v ⟨(h, r₁), (_z12 k m _).mpr (Or.inl hin)⟩)
    (h2 : ¬ (hxPMap k m).turn.SameCycle v ⟨(h, r₂), (_z12 k m _).mpr (Or.inl hin)⟩) :
    Relation.ReflTransGen ((hxPMap k m).avoid v)
      ⟨(h, r₁), (_z12 k m _).mpr (Or.inl hin)⟩
      ⟨(h, r₂), (_z12 k m _).mpr (Or.inl hin)⟩ := by
  let P := hxPMap k m
  let mk : ZMod 6 → HexDart k m := fun r => ⟨(h, r), (_z12 k m _).mpr (Or.inl hin)⟩
  have hstep : ∀ r : ZMod 6, ¬ P.turn.SameCycle v (mk r) → ¬ P.turn.SameCycle v (mk (r + 1)) →
      Relation.ReflTransGen (P.avoid v) (mk r) (mk (r + 1)) := by
    intro r ha hb
    have hsc : P.turn.SameCycle (P.flip (mk r)) (mk (r + 1)) := by
      have hf : P.face (mk r) = mk (r + 1) := Subtype.ext (_z203 k m (mk r) hin)
      rw [← hf, PMap._z65]
      exact Equiv.Perm.SameCycle.rfl.apply_right
    have hnv : ¬ P.turn.SameCycle v (P.flip (mk r)) := fun hv => hb (hv.trans hsc)
    exact (Relation.ReflTransGen.single ⟨ha, hnv, Or.inr rfl⟩).tail ⟨hnv, hb, Or.inl hsc⟩
  have hsym : ∀ a b, P.avoid v a b → P.avoid v b a := fun a b ⟨ha, hb, hadj⟩ =>
    ⟨hb, ha, hadj.elim (fun s => Or.inl s.symm) (fun e => Or.inr (e ▸ Subtype.ext (_z86 a.1)))⟩
  have huniq : ∀ a b : ZMod 6, P.turn.SameCycle v (mk a) → P.turn.SameCycle v (mk b) → a = b :=
    fun a b ha hb => (_z172 h (_z70 k m (ha.symm.trans hb))).symm
  let df : ℕ := (r₂ - r₁).val
  by_cases hf : ∀ t < df, ¬ P.turn.SameCycle v (mk (r₁ + (t : ZMod 6)))
  · have hgo : ∀ n ≤ df, Relation.ReflTransGen (P.avoid v) (mk r₁) (mk (r₁ + (n : ZMod 6))) := by
      intro n hn; induction n with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ n ih =>
        have hb : ¬ P.turn.SameCycle v (mk (r₁ + ((n + 1 : ℕ) : ZMod 6))) := by
          by_cases heq : n + 1 = df
          · rw [heq]; have : r₁ + (df : ZMod 6) = r₂ := by dsimp [df]; rw [ZMod.natCast_zmod_val]; ring
            rw [this]; exact h2
          · exact hf (n + 1) (by omega)
        have ha : r₁ + ((n + 1 : ℕ) : ZMod 6) = (r₁ + (n : ZMod 6)) + 1 := by push_cast; ring
        rw [ha] at hb ⊢; exact (ih (by omega)).trans (hstep _ (hf n (by omega)) hb)
    have hr2 : r₁ + (df : ZMod 6) = r₂ := by dsimp [df]; rw [ZMod.natCast_zmod_val]; ring
    simpa [hr2] using hgo df le_rfl
  · push_neg at hf; obtain ⟨t₀, ht₀, hbad⟩ := hf
    let db : ℕ := (r₁ - r₂).val
    have hok : ∀ t < db, ¬ P.turn.SameCycle v (mk (r₂ + (t : ZMod 6))) := by
      intro t ht hbad'; have heq := huniq _ _ hbad hbad'
      have hne0 : r₁ ≠ r₂ := fun hr => by subst hr; simp [df] at ht₀
      have hsum : df + db = 6 := _z284 r₁ r₂ hne0
      have hdif2 : (t₀ : ZMod 6) = (r₂ - r₁) + (t : ZMod 6) := by
        have : (r₁ + (t₀ : ZMod 6)) - (r₂ + (t : ZMod 6)) = 0 := sub_eq_zero.mpr heq
        linear_combination this
      have hval := congrArg ZMod.val hdif2
      have h1_lt : t₀ < 6 := lt_trans ht₀ (ZMod.val_lt _)
      have h2_lt : t < 6 := lt_trans ht (ZMod.val_lt _)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt, ZMod.val_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt h2_lt] at hval
      change t₀ = (df + t) % 6 at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hgo : ∀ n ≤ db, Relation.ReflTransGen (P.avoid v) (mk (r₂ + (n : ZMod 6))) (mk r₂) := by
      intro n hn; induction n with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ n ih =>
        have ha : ¬ P.turn.SameCycle v (mk (r₂ + ((n + 1 : ℕ) : ZMod 6))) := by
          by_cases heq : n + 1 = db
          · rw [heq]; have : r₂ + (db : ZMod 6) = r₁ := by dsimp [db]; rw [ZMod.natCast_zmod_val]; ring
            rw [this]; exact h1
          · exact hok (n + 1) (by omega)
        have hadd : r₂ + ((n + 1 : ℕ) : ZMod 6) = (r₂ + (n : ZMod 6)) + 1 := by push_cast; ring
        rw [hadd] at ha ⊢; exact (rtg_symm (fun {_ _} => hsym _ _) (hstep _ (hok n (by omega)) ha)).trans (ih (by omega))
    have hr1 : r₂ + (db : ZMod 6) = r₁ := by dsimp [db]; rw [ZMod.natCast_zmod_val]; ring
    simpa [hr1] using hgo db le_rfl
private lemma _z280 (k m : ℕ) (h : ℤ × ℤ) (r : ZMod 6)
    (hin1 : inHex k m h) (hin2 : inHex k m (h + hvec r)) (v : HexDart k m) :
    ∃ r₁ r₂ : ZMod 6,
      ¬ (hxPMap k m).turn.SameCycle v ⟨(h, r₁), (_z12 k m _).mpr (Or.inl hin1)⟩ ∧
      ¬ (hxPMap k m).turn.SameCycle v ⟨(h + hvec r, r₂), (_z12 k m _).mpr (Or.inl hin2)⟩ ∧
      Relation.ReflTransGen ((hxPMap k m).avoid v)
        ⟨(h, r₁), (_z12 k m _).mpr (Or.inl hin1)⟩
        ⟨(h + hvec r, r₂), (_z12 k m _).mpr (Or.inl hin2)⟩ := by
  let P := hxPMap k m
  let d1 : HexDart k m := ⟨(h, r), (_z12 k m _).mpr (Or.inl hin1)⟩
  let d2 : HexDart k m := ⟨(h + hvec r, r + 3), (_z12 k m _).mpr (Or.inl hin2)⟩
  by_cases h1 : ¬ P.turn.SameCycle v d1
  · by_cases h2 : ¬ P.turn.SameCycle v d2
    · exact ⟨r, r + 3, h1, h2, Relation.ReflTransGen.single ⟨h1, h2, Or.inr rfl⟩⟩
    · let e2 : HexDart k m := ⟨(h + hvec r, r + 4), (_z12 k m _).mpr (Or.inl hin2)⟩
      have hsc : P.turn.SameCycle d1 e2 := by
        have ht : P.turn d1 = e2 := Subtype.ext (_z43 k m d1 e2.2)
        rw [← ht]; exact Equiv.Perm.SameCycle.rfl.apply_right
      have he2 : ¬ P.turn.SameCycle v e2 := fun hv => h1 (hv.trans hsc.symm)
      exact ⟨r, r + 4, h1, he2, Relation.ReflTransGen.single ⟨h1, he2, Or.inl hsc⟩⟩
  · push_neg at h1
    have h2 : ¬ P.turn.SameCycle v d2 := fun hv =>
      _z235 d1.1 (congrArg Prod.snd (_z70 k m (h1.symm.trans hv)))
    let e1 : HexDart k m := ⟨(h, r + 1), (_z12 k m _).mpr (Or.inl hin1)⟩
    have hsc : P.turn.SameCycle d2 e1 := by
      have hteq : infTurn d2.1 = e1.1 := _z158 d1.1
      have ht : P.turn d2 = e1 := Subtype.ext ((_z43 k m d2 (hteq ▸ e1.2)).trans hteq)
      rw [← ht]; exact Equiv.Perm.SameCycle.rfl.apply_right
    have he1 : ¬ P.turn.SameCycle v e1 := fun hv => h2 (hv.trans hsc.symm)
    exact ⟨r + 1, r + 3, he1, h2, Relation.ReflTransGen.single ⟨he1, h2, Or.inl hsc.symm⟩⟩
private lemma _z221 (k m : ℕ) (v : HexDart k m) (h : ℤ × ℤ) (hin : inHex k m h)
    (r : ZMod 6)
    (hr : ¬ (hxPMap k m).turn.SameCycle v ⟨(h, r), (_z12 k m _).mpr (Or.inl hin)⟩) :
    ∃ r₀ : ZMod 6,
      ¬ (hxPMap k m).turn.SameCycle v
        ⟨((0, (k + m : ℤ)), r₀), (_z12 k m _).mpr (Or.inl (by unfold inHex; dsimp; omega))⟩ ∧
      Relation.ReflTransGen ((hxPMap k m).avoid v)
        ⟨(h, r), (_z12 k m _).mpr (Or.inl hin)⟩
        ⟨((0, (k + m : ℤ)), r₀), (_z12 k m _).mpr (Or.inl (by unfold inHex; dsimp; omega))⟩ := by
  suffices ∀ n : ℕ, ∀ (h : ℤ × ℤ) (hin : inHex k m h) (r : ZMod 6),
      (h.1 + ((k + m : ℤ) - h.2)).toNat = n →
      ¬ (hxPMap k m).turn.SameCycle v ⟨(h, r), (_z12 k m _).mpr (Or.inl hin)⟩ →
      ∃ r₀ : ZMod 6,
        ¬ (hxPMap k m).turn.SameCycle v
          ⟨((0, (k + m : ℤ)), r₀), (_z12 k m _).mpr (Or.inl (by unfold inHex; dsimp; omega))⟩ ∧
        Relation.ReflTransGen ((hxPMap k m).avoid v)
          ⟨(h, r), (_z12 k m _).mpr (Or.inl hin)⟩
          ⟨((0, (k + m : ℤ)), r₀), (_z12 k m _).mpr (Or.inl (by unfold inHex; dsimp; omega))⟩ by
    exact this _ h hin r rfl hr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h hin r hn hr
    by_cases h0 : n = 0
    · have hh : h = (0, (k + m : ℤ)) := by unfold inHex at hin; ext <;> omega
      subst hh; exact ⟨r, hr, Relation.ReflTransGen.refl⟩
    · have hstep : ∃ d_dir : ZMod 6, inHex k m (h + hvec d_dir) ∧
          ((h + hvec d_dir).1 + ((k + m : ℤ) - (h + hvec d_dir).2)).toNat < n := by
        unfold inHex at hin
        by_cases hy : h.2 < (k + m : ℤ)
        · by_cases hxy : h.1 + h.2 < (2 * k + m : ℤ)
          · exact ⟨1, by simp only [inHex, hvec_1, Prod.fst_add, Prod.snd_add]; omega,
              by simp only [hvec_1, Prod.fst_add, Prod.snd_add]; omega⟩
          · exact ⟨2, by simp only [inHex, hvec_2, Prod.fst_add, Prod.snd_add]; omega,
              by simp only [hvec_2, Prod.fst_add, Prod.snd_add]; omega⟩
        · exact ⟨3, by simp only [inHex, hvec_3, Prod.fst_add, Prod.snd_add]; omega,
            by simp only [hvec_3, Prod.fst_add, Prod.snd_add]; omega⟩
      obtain ⟨d_dir, hin', hlt'⟩ := hstep
      obtain ⟨r₁, r₂, hr₁, hr₂, hsp⟩ := _z280 k m h d_dir hin hin' v
      have hc1 := _z190 k m h hin v r r₁ hr hr₁
      obtain ⟨r₀, hr₀, hrest⟩ := ih _ hlt' (h + hvec d_dir) hin' r₂ rfl hr₂
      exact ⟨r₀, hr₀, (hc1.trans hsp).trans hrest⟩
private lemma _z211 (k m : ℕ) : (hxPMap k m).IsBasePatch := by
  classical
  let P := hxPMap k m
  have hA1 : ∀ d, P.flip (P.flip d) = d ∧ P.flip d ≠ d := fun d =>
    ⟨Subtype.ext (_z86 d.1), fun h => _z318 d.1 (congrArg Subtype.val h)⟩
  have hA2 : ∀ d, ¬ P.turn.SameCycle d (P.flip d) := fun d h =>
    _z235 d.1 (congrArg Prod.snd (_z70 k m h))
  have hA3 : ∀ d e, P.turn.SameCycle d e → P.turn.SameCycle (P.flip d) (P.flip e) → d = e := by
    intro d e h1 h2; have hv := _z70 k m h2
    rcases _z82 k m h1 with h0 | h1' | h2'
    · exact Subtype.ext h0.symm
    · exact absurd (by simpa [P, hxPMap, _z261, h1'] using hv) (_z225 d.1)
    · exact absurd (by simpa [P, hxPMap, _z261, h2'] using hv) (_z204 d.1)
  have hA5 : 3 ≤ (porbits P.turn).card := by
    have hin0 : inHex k m (0, (k + m : ℤ)) := by unfold inHex; dsimp; omega
    let f : ZMod 6 → Finset (HexDart k m) := fun r =>
      porbit P.turn ⟨((0, (k + m : ℤ)), r), (_z12 k m _).mpr (Or.inl hin0)⟩
    have h6 : 6 ≤ (porbits P.turn).card := by
      calc 6 = (Finset.univ : Finset (ZMod 6)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injOn (fun r₁ _ r₂ _ heq =>
            _z172 _ (_z70 k m (porbit_eq_iff.mp heq)).symm)).symm
        _ ≤ (porbits P.turn).card := Finset.card_le_card (fun x hx => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact _z21 _ _)
    omega
  have hA6 : ∀ v d e, ¬ P.turn.SameCycle v d → ¬ P.turn.SameCycle v e →
      Relation.ReflTransGen (P.avoid v) d e := by
    intro v d e hd he
    have hto : ∀ x : HexDart k m, ¬ P.turn.SameCycle v x →
        ∃ (h : ℤ × ℤ) (hin : inHex k m h) (r : ZMod 6),
          ¬ P.turn.SameCycle v ⟨(h, r), (_z12 k m _).mpr (Or.inl hin)⟩ ∧
          Relation.ReflTransGen (P.avoid v) x ⟨(h, r), (_z12 k m _).mpr (Or.inl hin)⟩ := by
      intro x hx
      by_cases hin : inHex k m x.1.1
      · exact ⟨x.1.1, hin, x.1.2, hx, Relation.ReflTransGen.refl⟩
      · have hsc : P.turn.SameCycle x (P.turn x) := Equiv.Perm.SameCycle.rfl.apply_right
        have htx : ¬ P.turn.SameCycle v (P.turn x) := fun hv => hx (hv.trans hsc.symm)
        have htin : inHex k m (P.turn x).1.1 := by
          by_contra hout2; have := _z251 k m hin hout2 hsc
          rcases _z185 k m x with h1 | h2
          · exact _z250 x.1 (h1.symm.trans (congrArg Subtype.val this.symm))
          · exact _z234 x.1 (h2.symm.trans (congrArg Subtype.val this.symm))
        exact ⟨(P.turn x).1.1, htin, (P.turn x).1.2, htx, Relation.ReflTransGen.single ⟨hx, htx, Or.inl hsc⟩⟩
    obtain ⟨hd_h, hd_in, rd, hrd, hpd⟩ := hto d hd
    obtain ⟨he_h, he_in, re, hre, hpe⟩ := hto e he
    obtain ⟨r₀d, hr₀d, hpd0⟩ := _z221 k m v hd_h hd_in rd hrd
    obtain ⟨r₀e, hr₀e, hpe0⟩ := _z221 k m v he_h he_in re hre
    have hin0 : inHex k m (0, (k + m : ℤ)) := by unfold inHex; dsimp; omega
    have hmid := _z190 k m (0, (k + m : ℤ)) hin0 v r₀d r₀e hr₀d hr₀e
    have hsym : ∀ a b, P.avoid v a b → P.avoid v b a := fun a b ⟨ha, hb, hadj⟩ =>
      ⟨hb, ha, hadj.elim (fun s => Or.inl s.symm) (fun eq => Or.inr (eq ▸ (hA1 a).1))⟩
    exact ((hpd.trans hpd0).trans hmid).trans (rtg_symm (fun {_ _} => hsym _ _) (hpe.trans hpe0))
  have hA4 : ∀ d e, Relation.ReflTransGen P.adj d e := by
    intro d e
    have hne : (((porbits P.turn).erase (porbit P.turn d)).erase (porbit P.turn e)).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (porbits P.turn).card - 1 ≤ ((porbits P.turn).erase (porbit P.turn d)).card :=
        Finset.pred_card_le_card_erase
      have h2 : ((porbits P.turn).erase (porbit P.turn d)).card - 1 ≤
          (((porbits P.turn).erase (porbit P.turn d)).erase (porbit P.turn e)).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨w, hw⟩ := hne; rw [Finset.mem_erase, Finset.mem_erase] at hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw.2.2
    have hvd : ¬ P.turn.SameCycle v d := fun h => hw.2.1 (_z6 h)
    have hve : ¬ P.turn.SameCycle v e := fun h => hw.1 (_z6 h)
    have hpath := hA6 v d e hvd hve
    clear hvd hve hw
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail hstep.2.2
  have hA8 : ∀ d e, P.face.SameCycle d e → P.turn.SameCycle d e → d = e := by
    intro d e hf ht
    by_cases hin : inHex k m d.1.1
    · obtain ⟨j, _, rfl⟩ := _z22 P.face hf
      have hpos := _z146 k m d hin j
      have hv := _z70 k m ht; rw [hpos] at hv
      exact (Subtype.ext (by rw [hpos, _z172 d.1.1 hv])).symm
    · exact _z251 k m hin
        ((_z96 k m e).mp (mem_porbit.mpr ((mem_porbit.mp ((_z96 k m d).mpr hin)).trans hf))) ht
  have hA9 : ∀ d, P.deg d = 3 ∨ (P.deg d = 2 ∧ ∃ e ∈ P.outside, P.turn.SameCycle d e) := by
    intro d
    by_cases h3 : P.deg d = 3
    · exact Or.inl h3
    · have h2 : P.deg d = 2 := (_z198 k m d).mpr (not_and_or.mp ((_z125 k m d).not.mp h3))
      obtain ⟨e, hout, hsc⟩ := _z287 k m d h2
      exact Or.inr ⟨h2, e, (_z96 k m e).mpr hout, hsc⟩
  have hA10 : ∀ F ∈ P.inside, F.card = 5 ∨ F.card = 6 := by
    intro F hF; rw [PMap.inside, Finset.mem_erase] at hF
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hF.2
    have hin : inHex k m d.1.1 := by
      by_contra hout; exact hF.1 (_z6 (mem_porbit.mp ((_z96 k m d).mpr hout)).symm)
    exact Or.inr (_z189 k m d hin)
  have hA7 : (porbits P.turn).card + (porbits P.face).card = Fintype.card (HexDart k m) / 2 + 2 := by
    let V2 := (porbits P.turn).filter (fun v => v.card = 2)
    let V3 := (porbits P.turn).filter (fun v => v.card = 3)
    have hVd : Disjoint V2 V3 := Finset.disjoint_filter.mpr (fun _ _ h2 h3 => by omega)
    have hVu : V2 ∪ V3 = porbits P.turn := by
      ext v; simp only [V2, V3, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hv => by
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hv
        rcases hA9 d with h3 | ⟨h2, _⟩ <;> [exact Or.inr ⟨hv, h3⟩; exact Or.inl ⟨hv, h2⟩]⟩
    have hVc : V2.card + V3.card = (porbits P.turn).card := by rw [← Finset.card_union_of_disjoint hVd, hVu]
    have hVs : 2 * V2.card + 3 * V3.card = Fintype.card (HexDart k m) := by
      have h := _z110 P.turn; rw [← hVu, Finset.sum_union hVd] at h
      have h2 : ∑ v ∈ V2, v.card = 2 * V2.card := by
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const, smul_eq_mul, mul_comm]
      have h3 : ∑ v ∈ V3, v.card = 3 * V3.card := by
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hFs : P.outside.card + 6 * P.inside.card = Fintype.card (HexDart k m) := by
      have h := _z110 P.face
      have hm : P.outside ∈ porbits P.face := _z21 P.face P.root
      rw [← Finset.add_sum_erase _ _ hm] at h
      have h6 : ∑ F ∈ P.inside, F.card = 6 * P.inside.card := by
        have hall6 : ∀ F ∈ P.inside, F.card = 6 := by
          intro F hF; rw [PMap.inside, Finset.mem_erase] at hF
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hF.2
          exact _z189 k m d (by
            by_contra hout; exact hF.1 (_z6 (mem_porbit.mp ((_z96 k m d).mpr hout)).symm))
        rw [Finset.sum_congr rfl hall6, Finset.sum_const, smul_eq_mul, mul_comm]
      change P.outside.card + ∑ F ∈ P.inside, F.card = Fintype.card (HexDart k m) at h; omega
    have hFc : P.inside.card + 1 = (porbits P.face).card := by
      have hm : P.outside ∈ porbits P.face := _z21 P.face P.root
      have hpos := Finset.card_pos.mpr ⟨P.outside, hm⟩
      rw [PMap.inside, Finset.card_erase_of_mem hm]; omega
    have hV2 : V2.card = 3 * k + 3 * m + 6 := by
      let B2 := P.outside.filter (fun d => P.deg d = 2)
      have h1 : V2.card = B2.card := by
        have himg : B2.image (porbit P.turn) = V2 := by
          ext v; simp only [Finset.mem_image, B2, V2, Finset.mem_filter]
          constructor
          · rintro ⟨d, ⟨_, hd2⟩, rfl⟩; exact ⟨_z21 _ _, hd2⟩
          · rintro ⟨hv, hv2⟩
            obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hv
            rcases hA9 d with h3 | ⟨_, e, he, hsc⟩
            · change (porbit P.turn d).card = 3 at h3; omega
            · exact ⟨e, ⟨he, by rw [PMap.deg, ← _z6 hsc]; exact hv2⟩, _z6 hsc.symm⟩
        rw [← himg]; apply Finset.card_image_of_injOn; intro d hd e he hde
        exact hA8 d e ((mem_porbit.mp (Finset.mem_filter.mp hd).1).symm.trans (mem_porbit.mp (Finset.mem_filter.mp he).1))
          (porbit_eq_iff.mp hde)
      have h2 : B2.card = (P.bdyWord P.root).count 2 := by
        let L := P.outside.card
        have hbij : (Finset.range L).image (fun j => (P.face ^ j) P.root) = P.outside := by
          ext x; simp only [Finset.mem_image, Finset.mem_range, PMap.outside, mem_porbit]
          exact ⟨fun ⟨j, _, h⟩ => h ▸ Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl,
            fun hx => let ⟨j, hj, h⟩ := _z22 P.face hx; ⟨j, hj, h⟩⟩
        have hinj : Set.InjOn (fun j => (P.face ^ j) P.root) (Finset.range L : Set ℕ) := fun i hi j hj hij => by
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          have hm := (_z8 P.face P.root).mp hij
          rw [Nat.ModEq] at hm; change i % L = j % L at hm
          rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm; exact hm
        have hf : ((Finset.range L).filter (fun j => P.deg ((P.face ^ j) P.root) = 2)).image
            (fun j => (P.face ^ j) P.root) = B2 := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, B2]
          constructor
          · rintro ⟨j, ⟨hj, hdj⟩, rfl⟩
            exact ⟨hbij ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), hdj⟩
          · rintro ⟨hx, hdx⟩
            rw [← hbij] at hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨j, ⟨Finset.mem_range.mp hj, hdx⟩, rfl⟩
        rw [← hf, Finset.card_image_of_injOn (hinj.mono (fun j hj => Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))]
        have hcm : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.map f).count 2 = l.countP (fun j => f j == 2) := fun l f => by
          induction l with
          | nil => rfl
          | cons a t ih => rw [List.map_cons, List.count_cons, List.countP_cons, ih]
        rw [PMap.bdyWord, hcm, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        exact congrArg Finset.card (by
          ext j
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range, beq_iff_eq]
          rfl)
      rw [h1, h2, show P.bdyWord P.root = _z0 [k, m, k, m, k, m] from hxBdyWord k m,
          PMap._z108]
      simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega
    have hL : P.outside.card = 6 * (k + m + 1) := _z177 k m
    have heven := _z114 hA1; omega
  exact ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩
theorem _z277 (k m : ℕ) (_hm : 0 < m) :
    Nonempty (_z18 [k, m, k, m, k, m]) := by
  let P := hxPMap k m
  exact ⟨Quotient.mk (_z9 [k, m, k, m, k, m])
    ⟨P.toMapData, PMap._z55 (PMap._z38 P) ⟨_z211 k m, hxBdyWord k m⟩⟩⟩
private lemma _z80 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} (hP : P.IsBasePatch) {d : α} (h2 : P.deg d = 2) :
    porbit P.turn d = {d, P.turn d} := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz; obtain ⟨j, hj, rfl⟩ := _z22 P.turn (mem_porbit.mp hz)
    rw [show (porbit P.turn d).card = 2 from h2] at hj; interval_cases j <;> simp
  · rw [Finset.card_pair (PMap._z75 hP d).symm]; exact le_of_eq h2.symm
private lemma _z143 {α : Type*} [Fintype α] [DecidableEq α]
    {P : PMap α} (hP : P.IsBasePatch) {d : α} (h3 : P.deg d = 3) :
    porbit P.turn d = {d, P.turn d, P.turn (P.turn d)} := by
  have hne01 := (PMap._z75 hP d).symm
  have htx3 := PMap._z78 h3
  have hne12 : P.turn d ≠ P.turn (P.turn d) := fun h => hne01 (P.turn.injective h)
  have hne02 : d ≠ P.turn (P.turn d) := fun h => hne01 ((congrArg P.turn h).trans htx3).symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz; obtain ⟨j, hj, rfl⟩ := _z22 P.turn (mem_porbit.mp hz)
    rw [show (porbit P.turn d).card = 3 from h3] at hj; interval_cases j <;> simp [sq]
  · rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]; exact le_of_eq h3.symm
private lemma _z160 {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G]
    (t : Equiv.Perm α) (dt : α → G) (d₀ : α) (c : G)
    (hsum : ∑ x ∈ porbit t d₀, dt x = 0) :
    ∃ ψ : α → G, ψ d₀ = c ∧ ∀ d ∈ porbit t d₀, ψ (t d) - ψ d = dt d := by
  classical
  let k := (porbit t d₀).card
  have hpos : 0 < k := _z89 t d₀
  let idx : α → ℕ := fun d =>
    if h : d ∈ porbit t d₀ then (_z22 t (mem_porbit.mp h)).choose else 0
  have hlt : ∀ d ∈ porbit t d₀, idx d < k := fun d hd => by
    simp only [idx, dif_pos hd]; exact (_z22 t (mem_porbit.mp hd)).choose_spec.1
  have heq : ∀ d ∈ porbit t d₀, (t ^ idx d) d₀ = d := fun d hd => by
    simp only [idx, dif_pos hd]; exact (_z22 t (mem_porbit.mp hd)).choose_spec.2
  have hpow : ∀ j < k, idx ((t ^ j) d₀) = j := fun j hj => by
    have hm : (t ^ j) d₀ ∈ porbit t d₀ := mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
    have hmod := (_z8 t d₀).mp (heq _ hm)
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt _ hm), Nat.mod_eq_of_lt hj] at hmod; exact hmod
  let ψ : α → G := fun d => c + ∑ i ∈ Finset.range (idx d), dt ((t ^ i) d₀)
  refine ⟨ψ, by simp [ψ, show idx d₀ = 0 by simpa using hpow 0 hpos], fun d hd => ?_⟩
  have htd_eq : t d = (t ^ (idx d + 1)) d₀ := by rw [pow_succ', Equiv.Perm.mul_apply, heq d hd]
  by_cases hlast : idx d + 1 < k
  · have hti : idx (t d) = idx d + 1 := by rw [htd_eq]; exact hpow _ hlast
    simp only [ψ, hti, Finset.sum_range_succ, heq d hd]; abel
  · have hkeq : idx d + 1 = k := by have := hlt d hd; omega
    have hti : idx (t d) = 0 := by
      rw [htd_eq, hkeq, _z13]; simpa using hpow 0 hpos
    have hbij : ∑ i ∈ Finset.range k, dt ((t ^ i) d₀) = ∑ x ∈ porbit t d₀, dt x := by
      apply Finset.sum_bij (fun i _ => (t ^ i) d₀)
      · intro i _; exact mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
      · intro i hi j hj hij
        rw [Finset.mem_range] at hi hj
        have hm := (_z8 t d₀).mp hij
        rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm; exact hm
      · intro x hx; obtain ⟨j, hj, hjeq⟩ := _z22 t (mem_porbit.mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, hjeq⟩
      · intro _ _; rfl
    rw [hsum, ← hkeq, Finset.sum_range_succ, heq d hd] at hbij
    simp only [ψ, hti, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [← (eq_neg_of_add_eq_zero_right hbij).symm]; abel
private lemma _z173 {α G : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup G] (P : PMap α) (hP : P.IsBasePatch)
    (df dt : α → G) (hdf : ∀ d, df (P.flip d) = -df d)
    (hdt : ∀ d, ∑ x ∈ porbit P.turn d, dt x = 0) :
    ∃ (T : Finset α) (φ : α → G),
      T.card = 2 * ((porbits P.turn).card - 1) ∧ (∀ d ∈ T, P.flip d ∈ T) ∧
      (∀ B ⊆ T, B.Nonempty → (∀ d ∈ B, P.flip d ∈ B) → ∃ v ∈ porbits P.turn, (B ∩ v).card = 1) ∧
      (∀ d, φ (P.turn d) - φ d = dt d) ∧ (∀ d ∈ T, φ (P.flip d) - φ d = df d) := by
  classical
  have hgrow : ∀ n, 1 ≤ n → n ≤ (porbits P.turn).card →
      ∃ (W : Finset (Finset α)) (T : Finset α) (φ : α → G),
        W ⊆ porbits P.turn ∧ W.card = n ∧ T.card = 2 * (n - 1) ∧
        (∀ d ∈ T, P.flip d ∈ T) ∧ (∀ d ∈ T, porbit P.turn d ∈ W) ∧
        (∀ B ⊆ T, B.Nonempty → (∀ d ∈ B, P.flip d ∈ B) → ∃ v ∈ W, (B ∩ v).card = 1) ∧
        (∀ d, porbit P.turn d ∈ W → φ (P.turn d) - φ d = dt d) ∧
        (∀ d ∈ T, φ (P.flip d) - φ d = df d) := by
    intro n hn1 hnle
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; obtain ⟨ψ, _, hψ⟩ := _z160 P.turn dt P.root 0 (hdt P.root)
        refine ⟨{porbit P.turn P.root}, ∅, ψ, fun v hv => (Finset.mem_singleton.mp hv) ▸ _z21 _ _,
          by simp, by simp, by simp, by simp,
          fun B hB ⟨x, hx⟩ _ => absurd (hB hx) (Finset.notMem_empty x),
          fun d hd => hψ d ((Finset.mem_singleton.mp hd) ▸ _z11 _ _), by simp⟩
      · obtain ⟨W, T, φ, hWsub, hWcard, hTcard, hTfl, hTW, hleaf, hφt, hφf⟩ := ih (by omega) (by omega)
        have hex : ∃ e : α, porbit P.turn e ∈ W ∧ porbit P.turn (P.flip e) ∉ W := by
          obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
          obtain ⟨v2, hv2⟩ := Finset.card_pos.mp (show 0 < ((porbits P.turn) \ W).card by
            have := Finset.card_sdiff_add_card_eq_card hWsub; omega)
          obtain ⟨d1, _, rfl⟩ := Finset.mem_image.mp (hWsub hv1)
          obtain ⟨d2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv2).1
          suffices ∀ y, Relation.ReflTransGen P.adj d1 y → porbit P.turn y ∉ W →
              ∃ e : α, porbit P.turn e ∈ W ∧ porbit P.turn (P.flip e) ∉ W by
            exact this d2 (hP.2.2.2.1 d1 d2) (Finset.mem_sdiff.mp hv2).2
          intro y hwalk hyW
          induction hwalk with
          | refl => exact absurd hv1 hyW
          | @tail x z _ hstep ihw =>
            by_cases hxW : porbit P.turn x ∈ W
            · rcases hstep with hsc | rfl
              · exact absurd (_z6 hsc ▸ hxW) hyW
              · exact ⟨x, hxW, hyW⟩
            · exact ihw hxW
        obtain ⟨e, heW, hfeW⟩ := hex
        let vnew := porbit P.turn (P.flip e)
        have hvnew_not : vnew ∉ W := hfeW
        obtain ⟨ψ, hψ0, hψt⟩ := _z160 P.turn dt (P.flip e) (φ e + df e) (hdt (P.flip e))
        let φ' : α → G := fun x => if x ∈ vnew then ψ x else φ x
        have hfe_not_T : P.flip e ∉ T := fun h => hfeW (hTW _ h)
        have he_not_T : e ∉ T := fun h => hfe_not_T (hTfl _ h)
        have he_not2 : e ∉ insert (P.flip e) T := by simp [(hP.1 e).2.symm, he_not_T]
        refine ⟨insert vnew W, insert e (insert (P.flip e) T), φ',
          Finset.insert_subset_iff.mpr ⟨_z21 _ _, hWsub⟩,
          by rw [Finset.card_insert_of_notMem hvnew_not, hWcard],
          by rw [Finset.card_insert_of_notMem he_not2, Finset.card_insert_of_notMem hfe_not_T, hTcard]; omega,
          fun d hd => by
            simp only [Finset.mem_insert] at hd ⊢
            rcases hd with rfl | rfl | hdT
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (hP.1 e).1
            · exact Or.inr (Or.inr (hTfl d hdT)),
          fun d hd => by
            simp only [Finset.mem_insert] at hd
            rcases hd with rfl | rfl | hdT
            · exact Finset.mem_insert_of_mem heW
            · exact Finset.mem_insert_self vnew W
            · exact Finset.mem_insert_of_mem (hTW d hdT),
          fun B hB hBne hBfl => by
            by_cases heB : e ∈ B
            · refine ⟨vnew, Finset.mem_insert_self _ _, ?_⟩
              have hs : B ∩ vnew = {P.flip e} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
                refine ⟨fun ⟨hxB, hxv⟩ => ?_, fun h => h ▸ ⟨hBfl e heB, _z11 _ _⟩⟩
                rcases Finset.mem_insert.mp (hB hxB) with rfl | hx2
                · exact absurd (_z6 (mem_porbit.mp hxv) ▸ heW) hfeW
                · rcases Finset.mem_insert.mp hx2 with rfl | hxT
                  · rfl
                  · exact absurd (_z6 (mem_porbit.mp hxv) ▸ hTW x hxT) hfeW
              rw [hs, Finset.card_singleton]
            · obtain ⟨v, hvW, hc1⟩ := hleaf B (fun x hx => by
                rcases Finset.mem_insert.mp (hB hx) with rfl | hx2
                · exact absurd hx heB
                · rcases Finset.mem_insert.mp hx2 with rfl | hxT
                  · exact absurd ((hP.1 e).1 ▸ hBfl _ hx) heB
                  · exact hxT) hBne hBfl
              exact ⟨v, Finset.mem_insert_of_mem hvW, hc1⟩,
          fun d hdW' => by
            rcases Finset.mem_insert.mp hdW' with hdv | hdW
            · have hdm : d ∈ vnew := hdv ▸ _z11 _ _
              have htdm : P.turn d ∈ vnew := mem_porbit.mpr ((mem_porbit.mp hdm).trans Equiv.Perm.SameCycle.rfl.apply_right)
              simp only [φ', if_pos hdm, if_pos htdm]; exact hψt d hdm
            · have hdm : d ∉ vnew := fun h => hfeW (_z6 (mem_porbit.mp h) ▸ hdW)
              have htdm : P.turn d ∉ vnew := fun h =>
                hfeW (_z6 ((mem_porbit.mp h).trans Equiv.Perm.SameCycle.rfl.apply_right.symm) ▸ hdW)
              simp only [φ', if_neg hdm, if_neg htdm]; exact hφt d hdW,
          fun d hdT' => by
            have he_not : e ∉ vnew := fun h => hfeW (_z6 (mem_porbit.mp h) ▸ heW)
            have hfe_in : P.flip e ∈ vnew := _z11 _ _
            rcases Finset.mem_insert.mp hdT' with rfl | hd2
            · simp only [φ', if_neg he_not, if_pos hfe_in, hψ0]; abel
            · rcases Finset.mem_insert.mp hd2 with rfl | hdT
              · rw [(hP.1 e).1]; simp only [φ', if_neg he_not, if_pos hfe_in, hψ0, hdf e]; abel
              · have h1 : d ∉ vnew := fun h => hfeW (_z6 (mem_porbit.mp h) ▸ hTW d hdT)
                have h2 : P.flip d ∉ vnew := fun h => hfeW (_z6 (mem_porbit.mp h) ▸ hTW _ (hTfl d hdT))
                simp only [φ', if_neg h1, if_neg h2]; exact hφf d hdT⟩
  have hVp : 1 ≤ (porbits P.turn).card := by have := hP.2.2.2.2.1; omega
  obtain ⟨W, T, φ, hWsub, hWcard, hTcard, hTfl, _, hleaf, hφt, hφf⟩ := hgrow _ hVp le_rfl
  have hWeq : W = porbits P.turn := Finset.eq_of_subset_of_card_le hWsub (by omega)
  subst hWeq
  exact ⟨T, φ, hTcard, hTfl, hleaf, fun d => hφt d (_z21 _ _), hφf⟩
private lemma _z127 {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G]
    (P : PMap α) (hP : P.IsBasePatch) (df dt : α → G)
    (hdf : ∀ d, df (P.flip d) = -df d)
    (hdt : ∀ d, ∑ x ∈ porbit P.turn d, dt x = 0)
    (hface : ∀ F ∈ P.inside, ∑ d ∈ F, (df d + dt (P.flip d)) = 0) :
    ∃ φ : α → G, (∀ d, φ (P.flip d) - φ d = df d) ∧ (∀ d, φ (P.turn d) - φ d = dt d) := by
  classical
  obtain ⟨T, φ, hTcard, hTfl, hleaf, hφt, hφf⟩ := _z173 P hP df dt hdf hdt
  let δ : α → G := fun d => df d - (φ (P.flip d) - φ d)
  have hδT : ∀ d ∈ T, δ d = 0 := fun d hd => by simp [δ, hφf d hd]
  have hδfl : ∀ d, δ (P.flip d) = -δ d := fun d => by simp only [δ, hdf d, (hP.1 d).1]; abel
  have hδF : ∀ F ∈ P.inside, ∑ d ∈ F, δ d = 0 := by
    intro F hF
    have h1 : ∀ d ∈ F, δ d = (df d + dt (P.flip d)) - (φ (P.face d) - φ d) := fun d _ => by
      have ht := hφt (P.flip d); rw [← PMap._z65] at ht; simp only [δ]; rw [← ht]; abel
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hface F hF, zero_sub, Finset.sum_sub_distrib]
    have hperm : ∑ d ∈ F, φ (P.face d) = ∑ d ∈ F, φ d := by
      rw [PMap.inside, Finset.mem_erase] at hF; obtain ⟨d₀, _, rfl⟩ := Finset.mem_image.mp hF.2
      apply Finset.sum_bij (fun d _ => P.face d)
      · intro d hd; exact mem_porbit.mpr ((mem_porbit.mp hd).trans Equiv.Perm.SameCycle.rfl.apply_right)
      · intro _ _ _ _ h; exact P.face.injective h
      · intro d hd
        have hfi : P.face (P.face⁻¹ d) = d := by rw [Equiv.Perm.inv_def]; exact P.face.apply_symm_apply d
        have hsc : P.face.SameCycle d (P.face⁻¹ d) :=
          (hfi ▸ Equiv.Perm.SameCycle.rfl.apply_right (f := P.face) (x := P.face⁻¹ d)).symm
        exact ⟨P.face⁻¹ d, mem_porbit.mpr ((mem_porbit.mp hd).trans hsc), hfi⟩
      · intro _ _; rfl
    rw [hperm, sub_self, neg_zero]
  let S : Finset α := Finset.univ \ T
  have hSfl : ∀ d ∈ S, P.flip d ∈ S := fun d hd => by
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at hd ⊢
    exact fun h => hd ((hP.1 d).1 ▸ hTfl _ h)
  have hScard : S.card = 2 * ((porbits P.face).card - 1) := by
    have hs : S.card + T.card = Fintype.card α := by
      simpa [S, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    have he := hP.2.2.2.2.2.2.1; have hev := _z114 hP.1
    have hVp : 1 ≤ (porbits P.turn).card := by have := hP.2.2.2.2.1; omega
    have hFp : 1 ≤ (porbits P.face).card := Finset.card_pos.mpr ⟨P.outside, _z21 _ _⟩
    omega
  have hcut : ∀ U ⊆ P.inside, U.Nonempty →
      ∃ d ∈ S, porbit P.face d ∈ U ∧ porbit P.face (P.flip d) ∉ U := by
    intro U hU hUne
    let B : Finset α := Finset.univ.filter fun d =>
      decide (porbit P.face d ∈ U) ≠ decide (porbit P.face (P.flip d) ∈ U)
    have hBfl : ∀ d ∈ B, P.flip d ∈ B := fun d hd => by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, (hP.1 d).1] at hd ⊢; exact hd.symm
    have hBne : B.Nonempty := by
      obtain ⟨F, hFU⟩ := hUne; have hFin := hU hFU; rw [PMap.inside, Finset.mem_erase] at hFin
      obtain ⟨d0, _, rfl⟩ := Finset.mem_image.mp hFin.2
      have hroot_not : porbit P.face P.root ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
      suffices ∀ y, Relation.ReflTransGen P.adj d0 y → porbit P.face y ∉ U → B.Nonempty by
        exact this P.root (hP.2.2.2.1 d0 P.root) hroot_not
      intro y hwalk hyU
      induction hwalk with
      | refl => exact absurd hFU hyU
      | @tail x z _ hstep ih =>
        by_cases hxU : porbit P.face x ∈ U
        · rcases hstep with hsc | rfl
          · obtain ⟨k, _, rfl⟩ := _z22 P.turn hsc
            have hgo : ∀ m : ℕ, decide (porbit P.face ((P.turn ^ m) x) ∈ U) = false →
                ∃ w ∈ porbit P.turn x, decide (porbit P.face w ∈ U) ≠ decide (porbit P.face (P.turn w) ∈ U) := by
              intro m; induction m with
              | zero => simp [hxU]
              | succ m ihm =>
                intro hf
                by_cases hm : decide (porbit P.face ((P.turn ^ m) x) ∈ U) = true
                · refine ⟨(P.turn ^ m) x, mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl), ?_⟩
                  rw [hm, ← Equiv.Perm.mul_apply, ← pow_succ', hf]; decide
                · exact ihm (Bool.eq_false_iff.mpr hm)
            obtain ⟨w, _, hwc⟩ := hgo k (decide_eq_false hyU)
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by
              rw [← _z46 P.face (P.flip w), PMap._z88 hP]; exact hwc⟩⟩
          · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [hxU, hyU]⟩⟩
        · exact ih hxU
    have hnot_sub : ¬ B ⊆ T := by
      intro hsub; obtain ⟨v, hv, hcard1⟩ := hleaf B hsub hBne hBfl
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨x, hxBv⟩ := Finset.card_pos.mp (by omega : 0 < (B ∩ porbit P.turn y).card)
      have hxB : x ∈ B := (Finset.mem_inter.mp hxBv).1
      rw [← _z6 (mem_porbit.mp (Finset.mem_inter.mp hxBv).2).symm] at hcard1
      have hmemB : ∀ z, z ∈ B ↔ decide (porbit P.face z ∈ U) ≠ decide (porbit P.face (P.turn z) ∈ U) := fun z => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, ← PMap._z88 hP, _z46]
      rcases PMap._z62 hP x with h2 | h3
      · have horb := _z80 hP h2
        have hxiff : x ∈ B ↔ P.turn x ∈ B := by rw [hmemB, hmemB, PMap._z206 h2]; exact ne_comm
        have : B ∩ porbit P.turn x = {x, P.turn x} := by
          rw [horb]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h.elim (· ▸ hxB) (· ▸ hxiff.mp hxB), h⟩⟩
        rw [this, Finset.card_pair (PMap._z75 hP x).symm] at hcard1; omega
      · have horb := _z143 hP h3
        have htx3 := PMap._z78 h3
        have hne01 := (PMap._z75 hP x).symm
        have hne12 : P.turn x ≠ P.turn (P.turn x) := fun h => hne01 (P.turn.injective h)
        have hne02 : x ≠ P.turn (P.turn x) := fun h => hne01 ((congrArg P.turn h).trans htx3).symm
        set b0 := decide (porbit P.face x ∈ U); set b1 := decide (porbit P.face (P.turn x) ∈ U)
        set b2 := decide (porbit P.face (P.turn (P.turn x)) ∈ U)
        have hc0 : x ∈ B ↔ b0 ≠ b1 := hmemB x
        have hc1 : P.turn x ∈ B ↔ b1 ≠ b2 := hmemB (P.turn x)
        have hc2 : P.turn (P.turn x) ∈ B ↔ b2 ≠ b0 := by rw [hmemB, htx3]
        have hcount : (B ∩ porbit P.turn x).card =
            (if b0 ≠ b1 then 1 else 0) + (if b1 ≠ b2 then 1 else 0) + (if b2 ≠ b0 then 1 else 0) := by
          rw [horb, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
              Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
          simp only [hc0, hc1, hc2, add_assoc]
        have hpar : ∀ a b c : Bool,
            (if a ≠ b then 1 else 0) + (if b ≠ c then 1 else 0) + (if c ≠ a then 1 else 0) ≠ 1 := by decide
        exact hpar b0 b1 b2 (hcount.symm.trans hcard1)
    obtain ⟨d, hdB, hdT⟩ := Finset.not_subset.mp hnot_sub
    have hdS : d ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hdT⟩
    have hne := (Finset.mem_filter.mp hdB).2
    by_cases hU1 : porbit P.face d ∈ U
    · exact ⟨d, hdS, hU1, fun hU2 => hne (by simp [hU1, hU2])⟩
    · exact ⟨P.flip d, hSfl d hdS, by by_contra h2; exact hne (by simp [hU1, h2]), by rw [(hP.1 d).1]; exact hU1⟩
  have hpeel : ∀ (n : ℕ) (Vs : Finset (Finset α)) (Es : Finset α),
      Vs.card = n → Vs ⊆ porbits P.face → P.outside ∈ Vs →
      (∀ d ∈ Es, P.flip d ∈ Es) → (∀ d ∈ Es, porbit P.face d ∈ Vs) → Es.card = 2 * (Vs.card - 1) →
      (∀ U ⊆ Vs.erase P.outside, U.Nonempty → ∃ d ∈ Es, porbit P.face d ∈ U ∧ porbit P.face (P.flip d) ∉ U) →
      (∀ F ∈ Vs.erase P.outside, ∑ d ∈ F ∩ Es, δ d = 0) → ∀ d ∈ Es, δ d = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Vs Es hnc hVsub houtV hEfl hEV hEcard hconn hsum
      by_cases hn1 : n ≤ 1
      · intro d hd; exact absurd hd (by rw [Finset.card_eq_zero.mp (by omega : Es.card = 0)]; exact Finset.notMem_empty d)
      · have hdeg_pos : ∀ F ∈ Vs, 1 ≤ (F ∩ Es).card := by
          intro F hF; by_cases hFo : F = P.outside
          · subst hFo
            obtain ⟨d, hdE, _, hfdU⟩ := hconn _ Finset.Subset.rfl
              (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem houtV]; omega))
            have hfd_out : porbit P.face (P.flip d) = P.outside := by
              by_contra hne'; exact hfdU (Finset.mem_erase.mpr ⟨hne', hEV _ (hEfl d hdE)⟩)
            exact Finset.card_pos.mpr ⟨P.flip d, Finset.mem_inter.mpr ⟨hfd_out ▸ _z11 _ _, hEfl d hdE⟩⟩
          · obtain ⟨d, hdE, hdU, _⟩ := hconn {F}
              (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hFo, hF⟩)) (Finset.singleton_nonempty F)
            exact Finset.card_pos.mpr ⟨d, Finset.mem_inter.mpr ⟨(Finset.mem_singleton.mp hdU) ▸ _z11 _ _, hdE⟩⟩
        have hsum_deg : ∑ F ∈ Vs, (F ∩ Es).card = Es.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext d; simp only [Finset.mem_biUnion, Finset.mem_inter]
            exact ⟨fun ⟨_, _, _, hdE⟩ => hdE, fun hdE => ⟨porbit P.face d, hEV d hdE, _z11 _ _, hdE⟩⟩
          · intro F1 hF1 F2 hF2 hne
            exact (_z98 P.face (hVsub hF1) (hVsub hF2) hne).mono
              Finset.inter_subset_left Finset.inter_subset_left
        have hex_leaf : ∃ F ∈ Vs.erase P.outside, (F ∩ Es).card = 1 := by
          by_contra hno; push_neg at hno
          have hsum_ge : 2 * (Vs.erase P.outside).card ≤ ∑ F ∈ Vs.erase P.outside, (F ∩ Es).card := by
            calc 2 * (Vs.erase P.outside).card = ∑ _ ∈ Vs.erase P.outside, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ F ∈ Vs.erase P.outside, (F ∩ Es).card := Finset.sum_le_sum (fun F hF => by
                have := hdeg_pos F (Finset.mem_of_mem_erase hF); have := hno F hF; omega)
          have hsp := (Finset.add_sum_erase Vs (fun F => (F ∩ Es).card) houtV).symm
          have ho1 := hdeg_pos P.outside houtV; rw [Finset.card_erase_of_mem houtV] at hsum_ge; omega
        obtain ⟨F, hFer, hF1⟩ := hex_leaf; obtain ⟨d0, hd0_eq⟩ := Finset.card_eq_one.mp hF1
        have hd0m : d0 ∈ F ∩ Es := hd0_eq ▸ Finset.mem_singleton_self d0
        have hd0F := (Finset.mem_inter.mp hd0m).1; have hd0E := (Finset.mem_inter.mp hd0m).2
        have hF_orb : porbit P.face d0 = F := by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hVsub (Finset.mem_of_mem_erase hFer))
          exact _z6 (mem_porbit.mp hd0F).symm
        have hδ0 : δ d0 = 0 := by have := hsum F hFer; rwa [hd0_eq, Finset.sum_singleton] at this
        have hδ0f : δ (P.flip d0) = 0 := by rw [hδfl, hδ0, neg_zero]
        let Vs' := Vs.erase F; let Es' := (Es.erase d0).erase (P.flip d0)
        have hfd0_E' : P.flip d0 ∈ Es.erase d0 := Finset.mem_erase.mpr ⟨(hP.1 d0).2, hEfl d0 hd0E⟩
        have hEs'_all : ∀ d ∈ Es', δ d = 0 := by
          apply ih (n - 1) (by omega) Vs' Es' (by rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hFer), hnc])
            ((Finset.erase_subset F Vs).trans hVsub) (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hFer).1.symm, houtV⟩)
          · intro d hd; simp only [Es', Finset.mem_erase] at hd ⊢
            exact ⟨fun h => hd.2.1 (by have := congrArg P.flip h; rwa [(hP.1 d).1, (hP.1 d0).1] at this),
                   fun h => hd.1 (by have := congrArg P.flip h; rwa [(hP.1 d).1] at this), hEfl d hd.2.2⟩
          · intro d hd; simp only [Es', Finset.mem_erase] at hd
            refine Finset.mem_erase.mpr ⟨fun hF' => hd.2.1 ?_, hEV d hd.2.2⟩
            have : d ∈ ({d0} : Finset α) := hd0_eq ▸ Finset.mem_inter.mpr ⟨hF' ▸ _z11 _ _, hd.2.2⟩
            exact Finset.mem_singleton.mp this
          · rw [Finset.card_erase_of_mem hfd0_E', Finset.card_erase_of_mem hd0E,
                Finset.card_erase_of_mem (Finset.mem_of_mem_erase hFer)]; omega
          · intro U hU hUne
            have hFnotU : F ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hU h))).1 rfl
            have hUsub : U ⊆ Vs.erase P.outside := fun x hx =>
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hU hx)).1, Finset.mem_of_mem_erase (Finset.mem_erase.mp (hU hx)).2⟩
            by_cases hfdU : porbit P.face (P.flip d0) ∈ U
            · obtain ⟨d, hdE, hdIU, hfdIU⟩ := hconn (insert F U) (Finset.insert_subset_iff.mpr ⟨hFer, hUsub⟩) (Finset.insert_nonempty F U)
              have hd_neF : porbit P.face d ≠ F := fun hEq => by
                have : d ∈ ({d0} : Finset α) := hd0_eq ▸ Finset.mem_inter.mpr ⟨hEq ▸ _z11 _ _, hdE⟩
                rw [Finset.mem_singleton] at this; subst this; exact hfdIU (Finset.mem_insert_of_mem hfdU)
              exact ⟨d, Finset.mem_erase.mpr ⟨fun h => hfdIU (by rw [h, (hP.1 d0).1, hF_orb]; exact Finset.mem_insert_self _ _),
                Finset.mem_erase.mpr ⟨fun h => hd_neF (h ▸ hF_orb), hdE⟩⟩,
                (Finset.mem_insert.mp hdIU).resolve_left hd_neF, fun h => hfdIU (Finset.mem_insert_of_mem h)⟩
            · obtain ⟨d, hdE, hdU, hfdU'⟩ := hconn U hUsub hUne
              exact ⟨d, Finset.mem_erase.mpr ⟨fun h => hfdU (h ▸ hdU),
                Finset.mem_erase.mpr ⟨fun h => hFnotU (by rw [← hF_orb, ← h]; exact hdU), hdE⟩⟩, hdU, hfdU'⟩
          · intro F' hF'
            have hF'er : F' ∈ Vs.erase P.outside :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hF').1, Finset.mem_of_mem_erase (Finset.mem_erase.mp hF').2⟩
            have hd0_not : d0 ∉ F' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hF').2).1 (by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hVsub (Finset.mem_of_mem_erase hF'er))
              exact (_z6 (mem_porbit.mp h).symm).symm.trans hF_orb)
            have h1 := hsum F' hF'er
            by_cases hfd0_in : P.flip d0 ∈ F' ∩ Es
            · have heq : F' ∩ Es' = (F' ∩ Es).erase (P.flip d0) := by
                ext x; simp only [Es', Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨a, b, _, d⟩ => ⟨b, a, d⟩, fun ⟨b, a, d⟩ => ⟨a, b, fun h => hd0_not (h ▸ a), d⟩⟩
              rw [← Finset.add_sum_erase _ _ hfd0_in, hδ0f, zero_add] at h1
              rw [heq]; exact h1
            · have heq : F' ∩ Es' = F' ∩ Es := by
                ext x; simp only [Es', Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨a, _, _, d⟩ => ⟨a, d⟩,
                  fun ⟨a, d⟩ => ⟨a, fun h => hfd0_in (Finset.mem_inter.mpr ⟨h ▸ a, h ▸ d⟩), fun h => hd0_not (h ▸ a), d⟩⟩
              rw [heq]; exact h1
        intro d hd
        by_cases h1 : d = d0
        · rw [h1]; exact hδ0
        · by_cases h2 : d = P.flip d0
          · rw [h2]; exact hδ0f
          · exact hEs'_all d (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hd⟩⟩)
  have hδS : ∀ d ∈ S, δ d = 0 :=
    hpeel (porbits P.face).card (porbits P.face) S rfl Finset.Subset.rfl (_z21 _ _)
      hSfl (fun _ _ => _z21 _ _) hScard hcut (fun F hF => by
        have h1 := hδF F hF
        have hsp : ∑ d ∈ F, δ d = ∑ d ∈ F ∩ S, δ d + ∑ d ∈ F ∩ T, δ d := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2)]
          congr 1; ext d; simp [S]; tauto
        rw [hsp, Finset.sum_eq_zero (fun d hd => hδT d (Finset.mem_inter.mp hd).2), add_zero] at h1; exact h1)
  refine ⟨φ, fun d => (sub_eq_zero.mp ?_).symm, hφt⟩
  by_cases hdT : d ∈ T
  · exact hδT d hdT
  · exact hδS d (Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hdT⟩)
private lemma _z212 {α : Type*} [Fintype α] [DecidableEq α]
    (k m : ℕ) (P : PMap α) (hP : P.IsKPatch [k, m, k, m, k, m]) :
    P.Iso (hxPMap k m) := by
  classical
  have hpent0 : P.pentCount = 0 := by have hgb := PMap._z107 hP; simp at hgb; omega
  have hall6 : ∀ F ∈ P.inside, F.card = 6 := fun F hF =>
    (hP.1.2.2.2.2.2.2.2.2.2 F hF).resolve_left (fun h5 => by
      have : 0 < P.pentCount := Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, h5⟩⟩; omega)
  have hdeg2_out : ∀ d, P.deg d = 2 →
      (d ∈ P.outside ∧ P.turn d ∉ P.outside) ∨ (d ∉ P.outside ∧ P.turn d ∈ P.outside) := by
    intro d h2
    rcases hP.1.2.2.2.2.2.2.2.2.1 d with h3 | ⟨_, e, he, hsc⟩
    · omega
    · have hem : e ∈ ({d, P.turn d} : Finset α) := (_z80 hP.1 h2) ▸ mem_porbit.mpr hsc
      have hnb : ¬ (d ∈ P.outside ∧ P.turn d ∈ P.outside) := fun ⟨h1, h2'⟩ =>
        PMap._z75 hP.1 d (hP.1.2.2.2.2.2.2.2.1 (P.turn d) d
          ((mem_porbit.mp h2').symm.trans (mem_porbit.mp h1)) Equiv.Perm.SameCycle.rfl.apply_right.symm)
      rcases Finset.mem_insert.mp hem with rfl | h2'
      · exact Or.inl ⟨he, fun h => hnb ⟨he, h⟩⟩
      · rw [Finset.mem_singleton.mp h2'] at he; exact Or.inr ⟨fun h => hnb ⟨h, he⟩, he⟩
  have hcond_in : ∀ d, d ∉ P.outside → P.deg (P.flip d) = 3 ∨ P.flip d ∈ P.outside := fun d hd => by
    have hft : P.turn (P.flip d) ∉ P.outside := fun ho => by
      rw [← PMap._z65] at ho
      exact hd (mem_porbit.mpr ((mem_porbit.mp ho).trans Equiv.Perm.SameCycle.rfl.apply_right.symm))
    rcases PMap._z62 hP.1 (P.flip d) with h2 | h3
    · rcases hdeg2_out (P.flip d) h2 with ⟨ho, _⟩ | ⟨_, hto⟩
      · exact Or.inr ho
      · exact absurd hto hft
    · exact Or.inl h3
  have hd_not_out : ∀ {F}, F ∈ P.inside → ∀ d ∈ F, d ∉ P.outside := fun hF d hd ho =>
    (Finset.mem_erase.mp hF).1 (by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hF).2
      exact _z6 ((mem_porbit.mp hd).trans (mem_porbit.mp ho).symm))
  let dt_dir : α → ZMod 6 := fun d => if P.deg d = 3 ∨ d ∈ P.outside then 4 else 2
  have h23 : (2 : ℕ) ≠ 3 := by omega
  obtain ⟨dir0, hdir0_fl, hdir0_t⟩ := _z127 P hP.1 (fun _ => (3 : ZMod 6)) dt_dir
    (fun _ => by decide)
    (fun d => by
      rcases PMap._z62 hP.1 d with h2 | h3
      · have h2t : P.deg (P.turn d) = 2 := by rw [PMap.deg, _z46]; exact h2
        rw [_z80 hP.1 h2, Finset.sum_pair (PMap._z75 hP.1 d).symm]
        rcases hdeg2_out d h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
          (simp only [dt_dir, h2, h2t, h23, h1, h2', or_true, or_false, ite_true, ite_false]; decide)
      · have hall4 : ∀ z ∈ porbit P.turn d, dt_dir z = (4 : ZMod 6) := fun z hz => by
          have hz3 : P.deg z = 3 := by rw [PMap.deg, _z6 (mem_porbit.mp hz).symm]; exact h3
          simp only [dt_dir, hz3, true_or, ite_true]
        rw [Finset.sum_congr rfl hall4, Finset.sum_const, show (porbit P.turn d).card = 3 from h3]; decide)
    (fun F hF => by
      have hall1 : ∀ d ∈ F, (3 : ZMod 6) + dt_dir (P.flip d) = (1 : ZMod 6) := fun d hd => by
        simp only [dt_dir, if_pos (hcond_in d (hd_not_out hF d hd))]; decide
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, hall6 F hF]; decide)
  let dir : α → ZMod 6 := fun d => dir0 d - dir0 P.root + 5
  have hdir_root : dir P.root = 5 := by simp [dir]
  have hdir_fl : ∀ d, dir (P.flip d) = dir d + 3 := fun d => by dsimp [dir]; linear_combination hdir0_fl d
  have hdir_t : ∀ d, dir (P.turn d) = dir d + dt_dir d := fun d => by dsimp [dir]; linear_combination hdir0_t d
  let dt_hex : α → ℤ × ℤ := fun d => if P.deg d = 3 ∨ d ∈ P.outside then hvec (dir d) else hvec (dir d - 1)
  obtain ⟨hex0, hhex0_fl, hhex0_t⟩ := _z127 P hP.1 (fun d => hvec (dir d)) dt_hex
    (fun d => by simp [hdir_fl d, hvec_add3])
    (fun d => by
      rcases PMap._z62 hP.1 d with h2 | h3
      · have h2t : P.deg (P.turn d) = 2 := by rw [PMap.deg, _z46]; exact h2
        rw [_z80 hP.1 h2, Finset.sum_pair (PMap._z75 hP.1 d).symm]
        rcases hdeg2_out d h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have hd1 : dir (P.turn d) = dir d + 4 := by
            rw [hdir_t d]; simp only [dt_dir, h1, or_true, ite_true]
          simp only [dt_hex, h2, h2t, h23, h1, h2', or_true, or_false, ite_true, ite_false, hd1, z6_4m1, hvec_add3, add_neg_cancel]
        · have hd1 : dir (P.turn d) = dir d + 2 := by
            rw [hdir_t d]; simp only [dt_dir, h2, h23, h1, or_self, ite_false]
          simp only [dt_hex, h2, h2t, h23, h1, h2', or_true, or_false, ite_true, ite_false, hd1]
          rw [show dir d + 2 = (dir d - 1) + 3 by ring, hvec_add3, add_neg_cancel]
      · have hne01 := (PMap._z75 hP.1 d).symm
        have htx3 := PMap._z78 h3
        have hne12 : P.turn d ≠ P.turn (P.turn d) := fun h => hne01 (P.turn.injective h)
        have hne02 : d ≠ P.turn (P.turn d) := fun h => hne01 ((congrArg P.turn h).trans htx3).symm
        have h3t : P.deg (P.turn d) = 3 := by rw [PMap.deg, _z46]; exact h3
        have h3t2 : P.deg (P.turn (P.turn d)) = 3 := by rw [PMap.deg, _z46, _z46]; exact h3
        have hd1 : dir (P.turn d) = dir d + 4 := by rw [hdir_t d]; simp [dt_dir, h3]
        have hd2 : dir (P.turn (P.turn d)) = dir d + 2 := by
          rw [hdir_t (P.turn d), hd1]; simp only [dt_dir, h3t, true_or, ite_true]; exact z6_44 (dir d)
        rw [_z143 hP.1 h3, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12]
        simp only [dt_hex, h3, h3t, h3t2, true_or, ite_true, hd1, hd2]; rw [← add_assoc]; exact hvec_tri (dir d))
    (fun F hF => Finset.sum_eq_zero (fun d hd => by
      simp only [dt_hex, if_pos (hcond_in d (hd_not_out hF d hd)), hdir_fl d, hvec_add3, add_neg_cancel]))
  let hex : α → ℤ × ℤ := fun d => hex0 d - hex0 P.root + (-1, (k + m + 1 : ℤ))
  have hhex_fl : ∀ d, hex (P.flip d) = hex d + hvec (dir d) := fun d => by
    have h := hhex0_fl d; dsimp [hex]
    ext <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> simp at h1 h2 ⊢ <;> omega
  have hhex_t : ∀ d, hex (P.turn d) = hex d + dt_hex d := fun d => by
    have h := hhex0_t d; dsimp [hex]
    ext <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> simp at h1 h2 ⊢ <;> omega
  let Φ : α → (ℤ × ℤ) × ZMod 6 := fun d => (hex d, dir d)
  have hΦ_root : Φ P.root = (hxRoot k m).1 := Prod.ext (by simp [Φ, hex, hxRoot]) hdir_root
  have hΦ_fl : ∀ d, Φ (P.flip d) = infFlip (Φ d) := fun d => Prod.ext (hhex_fl d) (hdir_fl d)
  have hΦ_face_in : ∀ d, d ∉ P.outside → Φ (P.face d) = (hex d, dir d + 1) := fun d hd => by
    have hc := hcond_in d hd
    dsimp only [Φ]
    refine Prod.ext ?_ (by rw [PMap._z65, hdir_t, hdir_fl]; simp only [dt_dir, if_pos hc]; exact z6_34 (dir d))
    rw [PMap._z65, hhex_t, hhex_fl]
    simp only [dt_hex, if_pos hc, hdir_fl d, hvec_add3, add_neg_cancel_right]
  have hΦ_face_pow_in : ∀ d, d ∉ P.outside → ∀ j : ℕ, Φ ((P.face ^ j) d) = (hex d, dir d + (j : ZMod 6)) := by
    intro d hd j; induction j with
    | zero => simp [Φ]
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hn : (P.face ^ j) d ∉ P.outside := fun ho =>
        hd (mem_porbit.mpr ((mem_porbit.mp ho).trans (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm))
      have h1 := congrArg Prod.fst ih; have h2 := congrArg Prod.snd ih
      dsimp only [Φ] at h1 h2
      rw [hΦ_face_in _ hn, h1, h2]
      exact Prod.ext rfl (by push_cast; ring)
  let Q := hxPMap k m
  have hΦ_face_out : ∀ d, d ∈ P.outside →
      Φ (P.face d) = if P.deg (P.face d) = 3 then (hex d, dir d + 1)
        else (hex d + hvec (dir d) + hvec (dir d + 2), dir d - 1) := by
    intro d hd
    have hfd_not := PMap._z45 hP.1 hd
    have hdeq : P.deg (P.flip d) = P.deg (P.face d) := by rw [PMap.deg, PMap.deg, PMap._z65, _z46]
    dsimp only [Φ]
    split_ifs with h3
    · have h3' := hdeq.trans h3
      exact Prod.ext
        (by rw [PMap._z65, hhex_t, hhex_fl]; simp only [dt_hex, h3', true_or, ite_true, hdir_fl d, hvec_add3, add_neg_cancel_right])
        (by rw [PMap._z65, hdir_t, hdir_fl]; simp only [dt_dir, h3', true_or, ite_true]; exact z6_34 (dir d))
    · have h3' : P.deg (P.flip d) ≠ 3 := fun h => h3 (hdeq.symm.trans h)
      exact Prod.ext
        (by rw [PMap._z65, hhex_t, hhex_fl]; simp only [dt_hex, h3', hfd_not, or_self, ite_false, hdir_fl d, z6_3m1])
        (by rw [PMap._z65, hdir_t, hdir_fl]; simp only [dt_dir, h3', hfd_not, or_self, ite_false]
            rw [add_assoc, show (3 : ZMod 6) + 2 = -1 by decide, sub_eq_add_neg])
  have hQ_face_out : ∀ q : HexDart k m, q ∈ Q.outside →
      (Q.face q).1 = if Q.deg (Q.face q) = 3 then (q.1.1, q.1.2 + 1)
        else (q.1.1 + hvec q.1.2 + hvec (q.1.2 + 2), q.1.2 - 1) := by
    intro q hq
    have hdeq : Q.deg (Q.flip q) = Q.deg (Q.face q) := by rw [PMap.deg, PMap.deg, PMap._z65, _z46]
    have hfl_in : inHex k m (Q.flip q).1.1 := ((_z12 k m q.1).mp q.2).resolve_left ((_z96 k m q).mp hq)
    have ht1 : infTurn (infFlip q.1) = (q.1.1, q.1.2 + 1) := _z158 q.1
    have ht2 : infTurn (infTurn (infFlip q.1)) = (q.1.1 + hvec q.1.2 + hvec (q.1.2 + 2), q.1.2 - 1) := by
      rw [ht1]; exact Prod.ext (by simp only [infTurn, hvec_p1, add_assoc]) (z6_14 q.1.2)
    have ht2m : infTurn (infTurn (infFlip q.1)) ∈ _z24 k m :=
      (_z12 k m _).mpr (Or.inr (by rw [_z176]; exact hfl_in))
    split_ifs with h3
    · exact (_z43 k m (Q.flip q) ((_z125 k m (Q.flip q)).mp (hdeq.trans h3)).1).trans ht1
    · have hnot1 : infTurn (infFlip q.1) ∉ _z24 k m := fun h1 =>
        h3 (hdeq.symm.trans ((_z125 k m (Q.flip q)).mpr ⟨h1, ht2m⟩))
      exact (_z81 k m (Q.flip q) hnot1).trans ht2
  have hLP : (porbit P.face P.root).card = 6 * (k + m + 1) := by
    have := congrArg List.length hP.2
    rw [PMap.bdyWord, List.length_map, List.length_range, PMap._z10] at this
    change (porbit P.face P.root).card = _ at this; simp at this; omega
  have hLQ : (porbit Q.face Q.root).card = 6 * (k + m + 1) := _z177 k m
  have hdeg_m : ∀ j, P.deg ((P.face ^ j) P.root) = Q.deg ((Q.face ^ j) Q.root) := fun j => by
    have hbw : P.bdyWord P.root = Q.bdyWord Q.root := hP.2.trans (hxBdyWord k m).symm
    set r := j % (6 * (k + m + 1)); have hr : r < 6 * (k + m + 1) := Nat.mod_lt j (by omega)
    rw [show (P.face ^ j) P.root = (P.face ^ r) P.root by rw [_z8, hLP]; exact (Nat.mod_modEq j _).symm,
        show (Q.face ^ j) Q.root = (Q.face ^ r) Q.root by rw [_z8, hLQ]; exact (Nat.mod_modEq j _).symm]
    have hget := congrArg (fun l => l[r]?) hbw
    rw [List.getElem?_eq_getElem (by rw [PMap.bdyWord, List.length_map, List.length_range]; exact hLP.symm ▸ hr),
        List.getElem?_eq_getElem (by rw [PMap.bdyWord, List.length_map, List.length_range]; exact hLQ.symm ▸ hr)] at hget
    simpa [PMap.bdyWord] using Option.some.inj hget
  have hΦ_bdy : ∀ j : ℕ, Φ ((P.face ^ j) P.root) = ((Q.face ^ j) Q.root).1 := by
    intro j; induction j with
    | zero => exact hΦ_root
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      rw [hΦ_face_out _ (mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)),
          hQ_face_out _ (mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))]
      have hdm : P.deg (P.face ((P.face ^ j) P.root)) = Q.deg (Q.face ((Q.face ^ j) Q.root)) := by
        simpa [pow_succ', Equiv.Perm.mul_apply] using hdeg_m (j + 1)
      have h1 := congrArg Prod.fst ih; have h2 := congrArg Prod.snd ih
      dsimp only [Φ] at h1 h2
      rw [hdm, h1, h2]
  have hΦ_out_bij : ∀ q : (ℤ × ℤ) × ZMod 6,
      (P.outside.filter (fun d => Φ d = q)).card =
        if (¬ inHex k m q.1 ∧ inHex k m (q.1 + hvec q.2)) then 1 else 0 := by
    intro q
    let g : Fin (6 * (k + m + 1)) → α := fun i => (P.face ^ i.1) P.root
    let gQ : Fin (6 * (k + m + 1)) → HexDart k m := fun i => (Q.face ^ i.1) Q.root
    have hg_bij : ∀ x ∈ P.outside, ∃! i : Fin (6 * (k + m + 1)), g i = x := fun x hx => by
      obtain ⟨j, hj, hjeq⟩ := _z22 P.face (mem_porbit.mp hx); rw [hLP] at hj
      refine ⟨⟨j, hj⟩, hjeq, fun ⟨j', hj'⟩ hj'eq => Fin.ext (by
        have hm := (_z8 P.face P.root).mp (hj'eq.trans hjeq.symm)
        rw [Nat.ModEq, hLP, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hj] at hm; exact hm)⟩
    have hgQ_bij : ∀ y ∈ Q.outside, ∃! i : Fin (6 * (k + m + 1)), gQ i = y := fun y hy => by
      obtain ⟨j, hj, hjeq⟩ := _z22 Q.face (mem_porbit.mp hy); rw [hLQ] at hj
      refine ⟨⟨j, hj⟩, hjeq, fun ⟨j', hj'⟩ hj'eq => Fin.ext (by
        have hm := (_z8 Q.face Q.root).mp (hj'eq.trans hjeq.symm)
        rw [Nat.ModEq, hLQ, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hj] at hm; exact hm)⟩
    have hce : (P.outside.filter (fun d => Φ d = q)).card = (Q.outside.filter (fun y => y.1 = q)).card := by
      apply Finset.card_bij (fun d hd => gQ (hg_bij d (Finset.mem_filter.mp hd).1).choose)
      · intro d hd; set i := (hg_bij d (Finset.mem_filter.mp hd).1).choose
        have hi : (P.face ^ i.1) P.root = d := (hg_bij d (Finset.mem_filter.mp hd).1).choose_spec.1
        exact Finset.mem_filter.mpr ⟨mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl),
          by change ((Q.face ^ i.1) Q.root).1 = q; rw [← hΦ_bdy i.1, hi, (Finset.mem_filter.mp hd).2]⟩
      · intro d1 hd1 d2 hd2 heq
        have hi12 := (hgQ_bij _ (mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))).unique rfl heq.symm
        rw [← (hg_bij d1 (Finset.mem_filter.mp hd1).1).choose_spec.1,
            ← (hg_bij d2 (Finset.mem_filter.mp hd2).1).choose_spec.1, hi12]
      · intro y hy; obtain ⟨i, hi, _⟩ := hgQ_bij y (Finset.mem_filter.mp hy).1
        have hdo : g i ∈ P.outside := mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
        exact ⟨g i, Finset.mem_filter.mpr ⟨hdo, by rw [hΦ_bdy i.1]; dsimp only [gQ] at hi; rw [hi, (Finset.mem_filter.mp hy).2]⟩,
          by rw [((hg_bij (g i) hdo).choose_spec.2 i rfl).symm]; exact hi⟩
    rw [hce]; split_ifs with hcond
    · let y0 : HexDart k m := ⟨q, (_z12 k m q).mpr (Or.inr hcond.2)⟩
      have hs : Q.outside.filter (fun y => y.1 = q) = {y0} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => Subtype.ext h, fun h => h ▸ ⟨(_z96 k m y0).mpr hcond.1, rfl⟩⟩
      rw [hs, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy heq; have ho := (_z96 k m y).mp hy
      have hi := ((_z12 k m y.1).mp y.2).resolve_left ho; rw [heq] at ho hi; exact hcond ⟨ho, hi⟩
  let c : ℤ × ℤ → ℕ := fun h => (P.inside.filter (fun F => ∀ d ∈ F, hex d = h)).card
  have hfiber_in : ∀ (h : ℤ × ℤ) (r : ZMod 6),
      (Finset.univ.filter (fun d : α => d ∉ P.outside ∧ Φ d = (h, r))).card = c h := by
    intro h r; symm
    have hFne : ∀ {F}, F ∈ P.inside → F.Nonempty := fun hF => by
      rw [PMap.inside, Finset.mem_erase] at hF; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hF.2; exact _z242 _ _
    apply Finset.card_bij (fun F hF =>
      let d0 := (hFne (Finset.mem_filter.mp hF).1).choose
      (P.face ^ (r - dir d0).val) d0)
    · intro F hF; have hFin := (Finset.mem_filter.mp hF).1
      set d0 := (hFne hFin).choose; have hd0F := (hFne hFin).choose_spec
      have hd0n := hd_not_out hFin d0 hd0F
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ho => hd0n (mem_porbit.mpr ((mem_porbit.mp ho).trans
        (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm)), ?_⟩
      rw [hΦ_face_pow_in d0 hd0n, (Finset.mem_filter.mp hF).2 d0 hd0F, ZMod.natCast_zmod_val]; ext <;> simp
    · intro F1 hF1 F2 hF2 heq
      have h1in := (Finset.mem_filter.mp hF1).1; have h2in := (Finset.mem_filter.mp hF2).1
      have hm1 : (P.face ^ (r - dir (hFne h1in).choose).val) (hFne h1in).choose ∈ F1 := by
        have h1' := h1in; rw [PMap.inside, Finset.mem_erase] at h1'
        obtain ⟨x, _, hF1eq⟩ := Finset.mem_image.mp h1'.2
        have hd1m : (hFne h1in).choose ∈ porbit P.face x := hF1eq.symm ▸ (hFne h1in).choose_spec
        generalize (hFne h1in).choose = d1 at hd1m ⊢
        rw [← hF1eq]; exact mem_porbit.mpr ((mem_porbit.mp hd1m).trans
          (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
      have hm2 : (P.face ^ (r - dir (hFne h2in).choose).val) (hFne h2in).choose ∈ F2 := by
        have h2' := h2in; rw [PMap.inside, Finset.mem_erase] at h2'
        obtain ⟨x, _, hF2eq⟩ := Finset.mem_image.mp h2'.2
        have hd2m : (hFne h2in).choose ∈ porbit P.face x := hF2eq.symm ▸ (hFne h2in).choose_spec
        generalize (hFne h2in).choose = d2 at hd2m ⊢
        rw [← hF2eq]; exact mem_porbit.mpr ((mem_porbit.mp hd2m).trans
          (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl))
      rw [← heq] at hm2; by_contra hneF
      exact Finset.disjoint_left.mp (_z98 P.face (Finset.mem_of_mem_erase h1in) (Finset.mem_of_mem_erase h2in) hneF) hm1 hm2
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      let F := porbit P.face d
      have hFin : F ∈ P.inside := Finset.mem_erase.mpr ⟨fun heq => hd.1 (heq ▸ _z11 _ _), _z21 _ _⟩
      have hFhex : ∀ x ∈ F, hex x = h := fun x hx => by
        obtain ⟨j, _, rfl⟩ := _z22 P.face (mem_porbit.mp hx)
        exact (congrArg Prod.fst (hΦ_face_pow_in d hd.1 j)).trans (congrArg Prod.fst hd.2)
      refine ⟨F, Finset.mem_filter.mpr ⟨hFin, hFhex⟩, ?_⟩
      set d0 := (hFne hFin).choose; have hd0F := (hFne hFin).choose_spec
      have hd0n := hd_not_out hFin d0 hd0F
      obtain ⟨j, hj, hjeq⟩ := _z22 P.face (mem_porbit.mp hd0F).symm
      have hj6 : j < 6 := by rw [_z6 (mem_porbit.mp hd0F).symm, hall6 F hFin] at hj; exact hj
      have hdir_eq : dir d = dir d0 + (j : ZMod 6) := by
        have := congrArg Prod.snd (hΦ_face_pow_in d0 hd0n j); rw [hjeq] at this; exact this
      have hr_eq : dir d = r := congrArg Prod.snd hd.2
      have hv : (r - dir d0).val = j := by
        rw [← hr_eq, hdir_eq, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hj6]
      dsimp only; rw [hv]; exact hjeq
  have hstep_c : ∀ (h : ℤ × ℤ) (r : ZMod 6),
      (c h : ℤ) - (if inHex k m h then 1 else 0) = (c (h + hvec r) : ℤ) - (if inHex k m (h + hvec r) then 1 else 0) := by
    intro h r
    let A := Finset.univ.filter (fun d : α => d ∉ P.outside ∧ Φ d = (h, r))
    let B := Finset.univ.filter (fun e : α => e ∉ P.outside ∧ Φ e = (h + hvec r, r + 3))
    have hAs : (A.filter (fun d => P.flip d ∈ P.outside)).card +
        (A.filter (fun d => P.flip d ∉ P.outside)).card = A.card :=
      Finset.card_filter_add_card_filter_not (fun d => P.flip d ∈ P.outside)
    have hBs : (B.filter (fun e => P.flip e ∈ P.outside)).card +
        (B.filter (fun e => P.flip e ∉ P.outside)).card = B.card :=
      Finset.card_filter_add_card_filter_not (fun e => P.flip e ∈ P.outside)
    have hAB : (A.filter (fun d => P.flip d ∉ P.outside)).card = (B.filter (fun e => P.flip e ∉ P.outside)).card := by
      apply Finset.card_bij (fun d _ => P.flip d)
      · intro d hd; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact ⟨⟨hd.2, by rw [hΦ_fl d, hd.1.2]; rfl⟩, by rw [(hP.1.1 d).1]; exact hd.1.1⟩
      · intro _ _ _ _ heq; exact P.flip.injective heq
      · intro e he; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨P.flip e, ⟨⟨he.2, by have := hΦ_fl e; rw [he.1.2] at this; exact this.trans (_z86 (h, r))⟩,
          by rw [(hP.1.1 e).1]; exact he.1.1⟩, (hP.1.1 e).1⟩
    have hAo : (A.filter (fun d => P.flip d ∈ P.outside)).card =
        if (¬ inHex k m (h + hvec r) ∧ inHex k m h) then 1 else 0 := by
      have hb : (A.filter (fun d => P.flip d ∈ P.outside)).card = (P.outside.filter (fun e => Φ e = (h + hvec r, r + 3))).card := by
        apply Finset.card_bij (fun d _ => P.flip d)
        · intro d hd; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact ⟨hd.2, by rw [hΦ_fl d, hd.1.2]; rfl⟩
        · intro _ _ _ _ heq; exact P.flip.injective heq
        · intro e he; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨P.flip e, ⟨⟨PMap._z45 hP.1 he.1,
            by have := hΦ_fl e; rw [he.2] at this; exact this.trans (_z86 (h, r))⟩,
            by rw [(hP.1.1 e).1]; exact he.1⟩, (hP.1.1 e).1⟩
      rw [hb, hΦ_out_bij, show (h + hvec r) + hvec (r + 3) = h by rw [hvec_add3, add_neg_cancel_right]]
    have hBo : (B.filter (fun e => P.flip e ∈ P.outside)).card =
        if (¬ inHex k m h ∧ inHex k m (h + hvec r)) then 1 else 0 := by
      have hb : (B.filter (fun e => P.flip e ∈ P.outside)).card = (P.outside.filter (fun d => Φ d = (h, r))).card := by
        apply Finset.card_bij (fun e _ => P.flip e)
        · intro e he; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he.2, by have := hΦ_fl e; rw [he.1.2] at this; exact this.trans (_z86 (h, r))⟩
        · intro _ _ _ _ heq; exact P.flip.injective heq
        · intro d hd; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          exact ⟨P.flip d, ⟨⟨PMap._z45 hP.1 hd.1, by rw [hΦ_fl d, hd.2]; rfl⟩,
            by rw [(hP.1.1 d).1]; exact hd.1⟩, (hP.1.1 d).1⟩
      rw [hb, hΦ_out_bij]
    have hAc : A.card = c h := hfiber_in h r
    have hBc : B.card = c (h + hvec r) := hfiber_in (h + hvec r) (r + 3)
    rw [hAo, hAB, hAc] at hAs
    rw [hBo, hBc] at hBs
    by_cases h1 : inHex k m h <;> by_cases h2 : inHex k m (h + hvec r) <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, true_and, false_and, and_true, and_false,
        ite_true, ite_false] at hAs hBs ⊢ <;> omega
  let g : ℤ × ℤ → ℤ := fun h => (c h : ℤ) - (if inHex k m h then 1 else 0)
  have hg_const : ∀ h₁ h₂ : ℤ × ℤ, g h₁ = g h₂ := by
    have hgx : ∀ x y, g (x + 1, y) = g (x, y) := fun x y => by
      simpa only [g, hvec_0, Prod.mk_add_mk, add_zero] using (hstep_c (x, y) 0).symm
    have hgy : ∀ x y, g (x, y + 1) = g (x, y) := fun x y => by
      simpa only [g, hvec_1, Prod.mk_add_mk, add_zero] using (hstep_c (x, y) 1).symm
    have h1 : ∀ x y, g (x, y) = g (0, y) := fun x y => by
      induction x using Int.induction_on with
      | zero => rfl
      | succ n ih => exact (hgx n y).trans ih
      | pred n ih => have := hgx (-(n : ℤ) - 1) y; rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at this; rw [← ih, ← this]
    have h2 : ∀ y, g (0, y) = g (0, 0) := fun y => by
      induction y using Int.induction_on with
      | zero => rfl
      | succ n ih => exact (hgy 0 n).trans ih
      | pred n ih => have := hgy 0 (-(n : ℤ) - 1); rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at this; rw [← ih, ← this]
    intro ⟨x1, y1⟩ ⟨x2, y2⟩; rw [h1 x1 y1, h2 y1, h1 x2 y2, h2 y2]
  have hc_eq : ∀ h : ℤ × ℤ, c h = if inHex k m h then 1 else 0 := by
    let M : ℤ := (Finset.univ.image (fun d : α => (hex d).1)).sup'
      (Finset.Nonempty.image ⟨P.root, Finset.mem_univ _⟩ _) id
    let xb : ℤ := max (k + m + 1 : ℤ) (M + 1)
    have hni : ¬ inHex k m (xb, 0) := by unfold inHex; dsimp [xb]; omega
    have hcb : c (xb, 0) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro F hF hall
      rw [PMap.inside, Finset.mem_erase] at hF; obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hF.2
      have hle : (hex d).1 ≤ M := Finset.le_sup' (f := id)
        (Finset.mem_image_of_mem (fun d : α => (hex d).1) (Finset.mem_univ d))
      have h1 := congrArg Prod.fst (hall d (_z11 _ _)); dsimp [xb] at h1; omega
    intro h; have hgh : g h = 0 := (hg_const h (xb, 0)).trans (by simp [g, hcb, hni])
    dsimp only [g] at hgh; split_ifs at hgh ⊢ <;> omega
  have hΦ_mem : ∀ d : α, Φ d ∈ _z24 k m := fun d => by
    by_cases ho : d ∈ P.outside
    · have hp : 0 < (P.outside.filter (fun x => Φ x = Φ d)).card := Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨ho, rfl⟩⟩
      rw [hΦ_out_bij] at hp
      by_cases hc : ¬ inHex k m (Φ d).1 ∧ inHex k m ((Φ d).1 + hvec (Φ d).2)
      · exact (_z12 k m _).mpr (Or.inr hc.2)
      · rw [if_neg hc] at hp; omega
    · have hp : 0 < (Finset.univ.filter (fun x : α => x ∉ P.outside ∧ Φ x = (hex d, dir d))).card :=
        Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, rfl⟩⟩
      rw [hfiber_in, hc_eq] at hp
      by_cases hi : inHex k m (hex d)
      · exact (_z12 k m _).mpr (Or.inl hi)
      · rw [if_neg hi] at hp; omega
  let efun : α → HexDart k m := fun d => ⟨Φ d, hΦ_mem d⟩
  have hec1 : ∀ q : HexDart k m, (Finset.univ.filter (fun d : α => efun d = q)).card = 1 := by
    rintro ⟨⟨h, r⟩, hq⟩
    have hu : Finset.univ.filter (fun d : α => efun d = ⟨(h, r), hq⟩) =
        P.outside.filter (fun d => Φ d = (h, r)) ∪ Finset.univ.filter (fun d : α => d ∉ P.outside ∧ Φ d = (h, r)) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, efun, Subtype.ext_iff]; tauto
    rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun d h1 h2 =>
        (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).1), hΦ_out_bij, hfiber_in, hc_eq]
    by_cases hin : inHex k m h
    · simp [hin]
    · simp [hin, ((_z12 k m (h, r)).mp hq).resolve_left hin]
  let e : α ≃ HexDart k m := Equiv.ofBijective efun ⟨fun d1 d2 heq => by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hec1 (efun d1))
    have h1 : d1 ∈ Finset.univ.filter (fun d => efun d = efun d1) := Finset.mem_filter.mpr ⟨Finset.mem_univ d1, rfl⟩
    have h2 : d2 ∈ Finset.univ.filter (fun d => efun d = efun d1) := Finset.mem_filter.mpr ⟨Finset.mem_univ d2, heq.symm⟩
    rw [hx, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm,
    fun q => by
      have hpos : 0 < (Finset.univ.filter (fun d : α => efun d = q)).card := by rw [hec1 q]; omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos; exact ⟨d, (Finset.mem_filter.mp hd).2⟩⟩
  have he_fl : ∀ d, e (P.flip d) = Q.flip (e d) := fun d => Subtype.ext (hΦ_fl d)
  have he_face : ∀ d, e (P.face d) = Q.face (e d) := fun d => by
    by_cases ho : d ∈ P.outside
    · obtain ⟨j, _, rfl⟩ := _z22 P.face (mem_porbit.mp ho)
      apply Subtype.ext; change Φ (P.face ((P.face ^ j) P.root)) = (Q.face (e ((P.face ^ j) P.root))).1
      rw [show e ((P.face ^ j) P.root) = (Q.face ^ j) Q.root from Subtype.ext (hΦ_bdy j),
          ← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ']
      exact hΦ_bdy (j + 1)
    · have hin : inHex k m (e d).1.1 := by
        by_contra hout
        have hp : 0 < (Finset.univ.filter (fun x : α => x ∉ P.outside ∧ Φ x = (hex d, dir d))).card :=
          Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, rfl⟩⟩
        change ¬ inHex k m (hex d) at hout
        rw [hfiber_in, hc_eq] at hp; simp [hout] at hp
      exact Subtype.ext ((hΦ_face_in d ho).trans (_z203 k m (e d) hin).symm)
  exact ⟨e, he_fl, fun d => by
    rw [← PMap._z88 hP.1 d, he_face, he_fl, PMap._z88 (_z211 k m)],
    Subtype.ext hΦ_root⟩
theorem _z246 (k m : ℕ) (_hm : 0 < m) :
    Subsingleton (_z18 [k, m, k, m, k, m]) := by
  constructor; intro x y
  refine Quotient.inductionOn₂ x y (fun M N => Quotient.sound ((PMap._z41 M.val N.val).mp
    (PMap.iso_trans (_z212 k m (PMap.toPMap M.val) M.property)
      (PMap.iso_symm (_z212 k m (PMap.toPMap N.val) N.property)))))
end
end FlatHex
end NanoPatch
namespace NanoPatch
private def _z269 : StageB2Ops where
  deg2_neighbors_not_adj P hP hL4 w hw hw2 :=
    PMap._z213 (PMap._z202 hP) hL4 hw hw2
private lemma _z141 (k : ℕ) (M : MapData) (hM : (PMap.toPMap M).IsBasePatch)
    (hrim : (PMap.toPMap M).HasRimPent) : (PMap.toPMap (reflectMap k M)).HasRimPent := by
  have hflip : ∀ e, M.flip (M.flip e) = e := fun e => (hM.1 e).1
  rcases hrim with ⟨e, heout, F, hFin, hF5, hfeF⟩
  have hfc := _z51 k M hflip
  have hout_map := _z73 k M hflip
  refine ⟨M.flip e, ?_, F.map M.flip.toEmbedding, ?_, by rw [Finset.card_map]; exact hF5, ?_⟩
  · rw [← hout_map, Finset.mem_map] at heout
    rcases heout with ⟨z, hz, hfz⟩
    have hze : z = M.flip e := by change M.flip z = e at hfz; rw [← hfz, hflip]
    exact hze ▸ hz
  · rw [PMap.inside, Finset.mem_erase] at hFin ⊢
    rcases Finset.mem_image.mp hFin.2 with ⟨z, _, rfl⟩
    have hFm : (porbit (face M) z).map M.flip.toEmbedding = porbit (face (reflectMap k M)) (M.flip z) := by
      have h1 := _z124 M.flip (face (reflectMap k M)) (face M)⁻¹ hfc (M.flip z)
      rw [hflip, _z142] at h1
      have h1' : (porbit (face (reflectMap k M)) (M.flip z)).map M.flip.toEmbedding = porbit (face M) z := h1
      ext y; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [← h1', Finset.mem_map] at hw
        rcases hw with ⟨u, hu, hfu⟩
        change M.flip u = w at hfu
        have : M.flip w = u := by rw [← hfu, hflip]
        exact this ▸ hu
      · intro hy
        refine ⟨M.flip y, ?_, hflip y⟩
        rw [← h1', Finset.mem_map]; exact ⟨y, hy, rfl⟩
    refine ⟨fun heq => hFin.1 ?_, ?_⟩
    · have hmem : M.flip z ∈ (PMap.toPMap (reflectMap k M)).outside := by
        have hsub : porbit (face (reflectMap k M)) (M.flip z) = (PMap.toPMap (reflectMap k M)).outside :=
          hFm.symm.trans heq
        exact hsub ▸ _z11 (face (reflectMap k M)) (M.flip z)
      have hz_out : z ∈ (PMap.toPMap M).outside := by
        rw [← hout_map, Finset.mem_map]; exact ⟨M.flip z, hmem, hflip z⟩
      exact _z6 (mem_porbit.mp hz_out).symm
    · change (porbit (face M) z).map M.flip.toEmbedding ∈ porbits (face (reflectMap k M))
      rw [hFm]; exact _z21 (face (reflectMap k M)) (M.flip z)
  · rw [Finset.mem_map]; exact ⟨M.flip e, hfeF, rfl⟩
private lemma _z196 (n : ℕ) (x : _z18 [n, n, n]) :
    _z66 (_z26 n n x) ↔ _z66 x := by
  have hmp : ∀ y : _z18 [n, n, n], _z66 y → _z66 (_z26 n n y) := by
    intro y hy
    induction y using Quotient.inductionOn with
    | _ P =>
      change HasRimPent (reflectMap (2 * n + 1) P.val)
      rw [← PMap._z29]
      exact _z141 (2 * n + 1) P.val P.property.1 ((PMap._z29 P.val).mpr hy)
  exact ⟨fun h => by rw [← _z116 n n x]; exact hmp _ h, hmp x⟩
private abbrev MarkedRim3PentN (n : ℕ) : Type :=
  { x : _z18 [n, n, n] // _z66 x }
private noncomputable def rotate3RimH3 (n : ℕ) :
    MarkedRim3PentN n ≃ MarkedRim3PentN n where
  toFun x := ⟨_z16 n [n, n] x.1, (_z219 n [n, n] x.1).mpr x.2⟩
  invFun x := ⟨(_z16 n [n, n]).symm x.1, by
    have happ : _z16 n [n, n] ((_z16 n [n, n]).symm x.1) = x.1 :=
      (_z16 n [n, n]).apply_symm_apply x.1
    exact (_z219 n [n, n] _).mp (happ.symm ▸ x.2)⟩
  left_inv x := Subtype.ext ((_z16 n [n, n]).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((_z16 n [n, n]).apply_symm_apply x.1)
private noncomputable def reflect3RimH3 (n : ℕ) :
    MarkedRim3PentN n ≃ MarkedRim3PentN n where
  toFun x := ⟨_z26 n n x.1, (_z196 n x.1).mpr x.2⟩
  invFun x := ⟨_z26 n n x.1, (_z196 n x.1).mpr x.2⟩
  left_inv x := Subtype.ext (_z116 n n x.1)
  right_inv x := Subtype.ext (_z116 n n x.1)
private def _z1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private def _z4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private noncomputable def d3SmulH3 (n : ℕ) (g : Equiv.Perm (Fin 3)) (x : MarkedRim3PentN n) :
    MarkedRim3PentN n :=
  let ρ := rotate3RimH3 n
  let τ := reflect3RimH3 n
  if g = 1 then x
  else if g = _z1 then ρ x
  else if g = _z1 * _z1 then ρ (ρ x)
  else if g = _z4 then τ x
  else if g = _z4 * _z1 then τ (ρ x)
  else τ (ρ (ρ x))
private lemma _z179 (n : ℕ) :
    (∀ x, d3SmulH3 n 1 x = x) ∧
    (∀ x, d3SmulH3 n _z1 x = rotate3RimH3 n x) ∧
    (∀ x, d3SmulH3 n (_z1 * _z1) x = rotate3RimH3 n (rotate3RimH3 n x)) ∧
    (∀ x, d3SmulH3 n _z4 x = reflect3RimH3 n x) ∧
    (∀ x, d3SmulH3 n (_z4 * _z1) x = reflect3RimH3 n (rotate3RimH3 n x)) ∧
    (∀ x, d3SmulH3 n (_z4 * (_z1 * _z1)) x =
      reflect3RimH3 n (rotate3RimH3 n (rotate3RimH3 n x))) := by
  have h1 : _z1 ≠ 1 := by decide
  have h2 : _z1 * _z1 ≠ 1 := by decide
  have h3 : _z1 * _z1 ≠ _z1 := by decide
  have h4 : _z4 ≠ 1 := by decide
  have h5 : _z4 ≠ _z1 := by decide
  have h6 : _z4 ≠ _z1 * _z1 := by decide
  have h7 : _z4 * _z1 ≠ 1 := by decide
  have h8 : _z4 * _z1 ≠ _z1 := by decide
  have h9 : _z4 * _z1 ≠ _z1 * _z1 := by decide
  have h10 : _z4 * _z1 ≠ _z4 := by decide
  have h11 : _z4 * (_z1 * _z1) ≠ 1 := by decide
  have h12 : _z4 * (_z1 * _z1) ≠ _z1 := by decide
  have h13 : _z4 * (_z1 * _z1) ≠ _z1 * _z1 := by decide
  have h14 : _z4 * (_z1 * _z1) ≠ _z4 := by decide
  have h15 : _z4 * (_z1 * _z1) ≠ _z4 * _z1 := by decide
  refine ⟨fun _ => by simp [d3SmulH3],
    fun _ => by simp [d3SmulH3, h1],
    fun _ => by simp [d3SmulH3, h2, h3],
    fun _ => by simp [d3SmulH3, h4, h5, h6],
    fun _ => by simp [d3SmulH3, h7, h8, h9, h10],
    fun _ => by simp [d3SmulH3, h11, h12, h13, h14, h15]⟩
private noncomputable def action3H3 (n : ℕ) :
    MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) where
  smul := d3SmulH3 n
  one_smul x := (_z179 n).1 x
  mul_smul g₁ g₂ x := by
    have h6 : ∀ g : Equiv.Perm (Fin 3),
        g = 1 ∨ g = _z1 ∨ g = _z1 * _z1 ∨
        g = _z4 ∨ g = _z4 * _z1 ∨ g = _z4 * (_z1 * _z1) := by decide
    have hρ3 : ∀ y, rotate3RimH3 n (rotate3RimH3 n (rotate3RimH3 n y)) = y := fun y =>
      Subtype.ext (_z271 n y.1)
    have hτ2 : ∀ y, reflect3RimH3 n (reflect3RimH3 n y) = y := fun y =>
      Subtype.ext (_z116 n n y.1)
    have hτρτ : ∀ y, reflect3RimH3 n (rotate3RimH3 n (reflect3RimH3 n y)) =
        rotate3RimH3 n (rotate3RimH3 n y) := fun y =>
      Subtype.ext (_z184 n y.1)
    have hρτ : ∀ y, rotate3RimH3 n (reflect3RimH3 n y) =
        reflect3RimH3 n (rotate3RimH3 n (rotate3RimH3 n y)) := fun y => by
      have h := congrArg (reflect3RimH3 n) (hτρτ y); rwa [hτ2] at h
    have hρ2τ : ∀ y, rotate3RimH3 n (rotate3RimH3 n (reflect3RimH3 n y)) =
        reflect3RimH3 n (rotate3RimH3 n y) := fun y => by
      have h := hτρτ (reflect3RimH3 n y); rw [hτ2] at h; exact h.symm
    obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
    change d3SmulH3 n (g₁ * g₂) x = d3SmulH3 n g₁ (d3SmulH3 n g₂ x)
    rcases h6 g₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h6 g₂ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [he1]
    · simp [he1, he2]
    · simp [he1, he3]
    · simp [he1, he4]
    · simp [he1, he5]
    · simp [he1, he6]
    · simp [he1, he2]
    · simp [he2, he3]
    · rw [show _z1 * (_z1 * _z1) = 1 by decide]; simp [he1, he2, he3, hρ3]
    · rw [show _z1 * _z4 = _z4 * (_z1 * _z1) by decide]; simp [he2, he4, he6, hρτ]
    · rw [show _z1 * (_z4 * _z1) = _z4 by decide]; simp [he2, he4, he5, hρτ, hρ3]
    · rw [show _z1 * (_z4 * (_z1 * _z1)) = _z4 * _z1 by decide]; simp [he2, he5, he6, hρτ, hρ3]
    · simp [he1, he3]
    · rw [show (_z1 * _z1) * _z1 = 1 by decide]; simp [he1, he2, he3, hρ3]
    · rw [show (_z1 * _z1) * (_z1 * _z1) = _z1 by decide]; simp [he2, he3, hρ3]
    · rw [show (_z1 * _z1) * _z4 = _z4 * _z1 by decide]; simp [he3, he4, he5, hρ2τ]
    · rw [show (_z1 * _z1) * (_z4 * _z1) = _z4 * (_z1 * _z1) by decide]; simp [he3, he5, he6, hρ2τ]
    · rw [show (_z1 * _z1) * (_z4 * (_z1 * _z1)) = _z4 by decide]; simp [he3, he4, he6, hρ2τ, hρ3]
    · simp [he1, he4]
    · simp [he2, he4, he5]
    · simp [he3, he4, he6]
    · rw [show _z4 * _z4 = 1 by decide]; simp [he1, he4, hτ2]
    · rw [show _z4 * (_z4 * _z1) = _z1 by decide]; simp [he2, he4, he5, hτ2]
    · rw [show _z4 * (_z4 * (_z1 * _z1)) = _z1 * _z1 by decide]; simp [he3, he4, he6, hτ2]
    · simp [he1, he5]
    · rw [show (_z4 * _z1) * _z1 = _z4 * (_z1 * _z1) by decide]; simp [he2, he5, he6]
    · rw [show (_z4 * _z1) * (_z1 * _z1) = _z4 by decide]; simp [he3, he4, he5, hρ3]
    · rw [show (_z4 * _z1) * _z4 = _z1 * _z1 by decide]; simp [he3, he4, he5, hτρτ]
    · rw [show (_z4 * _z1) * (_z4 * _z1) = 1 by decide]; simp [he1, he5, hτρτ, hρ3]
    · rw [show (_z4 * _z1) * (_z4 * (_z1 * _z1)) = _z1 by decide]; simp [he2, he5, he6, hτρτ, hρ3]
    · simp [he1, he6]
    · rw [show (_z4 * (_z1 * _z1)) * _z1 = _z4 by decide]; simp [he2, he4, he6, hρ3]
    · rw [show (_z4 * (_z1 * _z1)) * (_z1 * _z1) = _z4 * _z1 by decide]; simp [he3, he5, he6, hρ3]
    · rw [show (_z4 * (_z1 * _z1)) * _z4 = _z1 by decide]; simp [he2, he4, he6, hρ2τ, hτ2]
    · rw [show (_z4 * (_z1 * _z1)) * (_z4 * _z1) = _z1 * _z1 by decide]; simp [he3, he5, he6, hρ2τ, hτ2]
    · rw [show (_z4 * (_z1 * _z1)) * (_z4 * (_z1 * _z1)) = 1 by decide]; simp [he1, he6, hρ2τ, hτ2, hρ3]
private lemma _z33 (n : ℕ) (x : _z18 [n, n, n]) (hx : _z66 x) :
    IsPatch (_z0 [n, n, n]) x.out.val := by
  have h1 := x.out.property
  have hgb := PMap._z107 h1
  simp only [List.length_cons, List.length_nil] at hgb
  have hpc : (PMap.toPMap x.out.val).pentCount = 3 := by omega
  have hrim : HasRimPent x.out.val := by
    have hq := hx; rw [← Quotient.out_eq x] at hq; exact hq
  rw [PMap._z91]
  exact ⟨h1.1, hpc, (PMap._z29 _).mpr hrim, x.out.val.root,
    _z11 _ _, Or.inl h1.2⟩
private lemma _z307 {w : List ℕ} {M : MapData} (hM : IsPatch w M) : _z54 M M :=
  (_z113 w).refl ⟨M, hM⟩
private lemma _z260 {w : List ℕ} {M N : MapData} (hM : IsPatch w M) (hN : IsPatch w N)
    (h : _z54 M N) : _z54 N M :=
  (_z113 w).symm (x := ⟨M, hM⟩) (y := ⟨N, hN⟩) h
private lemma _z153 {w : List ℕ} {M N K : MapData}
    (hM : IsPatch w M) (hN : IsPatch w N) (hK : IsPatch w K)
    (h1 : _z54 M N) (h2 : _z54 N K) : _z54 M K :=
  (_z113 w).trans (x := ⟨M, hM⟩) (y := ⟨N, hN⟩) (z := ⟨K, hK⟩) h1 h2
private noncomputable def classesEquivOrbits3H3 (n : ℕ) (hn : 0 < n) :
    letI := action3H3 n
    Classes (_z0 [n, n, n]) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) := by
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  have hsmul_iso : ∀ (g : Equiv.Perm (Fin 3)) (x : MarkedRim3PentN n),
      _z54 x.1.out.val (g • x).1.out.val := by
    intro g x
    obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
    have h6 : ∀ g : Equiv.Perm (Fin 3),
        g = 1 ∨ g = _z1 ∨ g = _z1 * _z1 ∨
        g = _z4 ∨ g = _z4 * _z1 ∨ g = _z4 * (_z1 * _z1) := by decide
    have hP := fun y : MarkedRim3PentN n => _z33 n y.1 y.2
    have hrot := fun y : MarkedRim3PentN n => _z257 n y.1
    have href := fun y : MarkedRim3PentN n => _z248 n n y.1
    rcases h6 g with rfl | rfl | rfl | rfl | rfl | rfl
    · change _z54 x.1.out.val (d3SmulH3 n 1 x).1.out.val; rw [he1]; exact _z307 (hP x)
    · change _z54 x.1.out.val (d3SmulH3 n _z1 x).1.out.val; rw [he2]; exact hrot x
    · change _z54 x.1.out.val (d3SmulH3 n (_z1 * _z1) x).1.out.val; rw [he3]
      exact _z153 (hP x) (hP (rotate3RimH3 n x)) (hP (rotate3RimH3 n (rotate3RimH3 n x)))
        (hrot x) (hrot (rotate3RimH3 n x))
    · change _z54 x.1.out.val (d3SmulH3 n _z4 x).1.out.val; rw [he4]; exact href x
    · change _z54 x.1.out.val (d3SmulH3 n (_z4 * _z1) x).1.out.val; rw [he5]
      exact _z153 (hP x) (hP (rotate3RimH3 n x)) (hP (reflect3RimH3 n (rotate3RimH3 n x)))
        (hrot x) (href (rotate3RimH3 n x))
    · change _z54 x.1.out.val (d3SmulH3 n (_z4 * (_z1 * _z1)) x).1.out.val; rw [he6]
      exact _z153 (hP x) (hP (rotate3RimH3 n (rotate3RimH3 n x)))
        (hP (reflect3RimH3 n (rotate3RimH3 n (rotate3RimH3 n x))))
        (_z153 (hP x) (hP (rotate3RimH3 n x)) (hP (rotate3RimH3 n (rotate3RimH3 n x)))
          (hrot x) (hrot (rotate3RimH3 n x)))
        (href (rotate3RimH3 n (rotate3RimH3 n x)))
  have horb : ∀ (x y : MarkedRim3PentN n), _z54 x.1.out.val y.1.out.val →
      MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) x y := fun x y hxy => by
    obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
    have hex : ∃ g : Equiv.Perm (Fin 3), g • x = y := by
      rcases _z233 n hn x.1 y.1 hxy with h | h | h | h | h | h
      · exact ⟨1, (one_smul (Equiv.Perm (Fin 3)) x).trans (Subtype.ext h.symm)⟩
      · exact ⟨_z1, Subtype.ext (by change (d3SmulH3 n _z1 x).1 = y.1; rw [he2]; exact h.symm)⟩
      · exact ⟨_z1 * _z1, Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he3]; exact h.symm)⟩
      · exact ⟨_z4, Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he4]; exact h.symm)⟩
      · exact ⟨_z4 * _z1, Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he5]; exact h.symm)⟩
      · exact ⟨_z4 * (_z1 * _z1), Subtype.ext (by change (d3SmulH3 n _ x).1 = y.1; rw [he6]; exact h.symm)⟩
    obtain ⟨g, hg⟩ := hex
    exact ⟨g⁻¹, (congrArg (g⁻¹ • ·) hg.symm).trans (inv_smul_smul g x)⟩
  exact
    { toFun := Quot.lift (fun P =>
        let h := _z68 n n n P.val P.property
        @Quotient.mk _ (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n))
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩) (fun P Q hPQ => by
        let hx := Classical.choose_spec (_z68 n n n P.val P.property)
        let hy := Classical.choose_spec (_z68 n n n Q.val Q.property)
        exact Quotient.sound (horb _ _ (_z153 (_z33 n _ hx.1) Q.property (_z33 n _ hy.1)
          (_z153 (_z33 n _ hx.1) P.property Q.property hx.2 hPQ)
          (_z260 (_z33 n _ hy.1) Q.property hy.2))))
      invFun := Quotient.lift (fun x => Quot.mk _ ⟨x.1.out.val, _z33 n x.1 x.2⟩) (by
        rintro x y ⟨g, hg⟩
        have hiso := hsmul_iso g y
        have hgy : (g • y).1 = x.1 := congrArg Subtype.val (hg : g • y = x)
        rw [hgy] at hiso
        exact Quot.sound (_z260 (_z33 n y.1 y.2) (_z33 n x.1 x.2) hiso))
      left_inv := fun q => by
        rcases Quot.exists_rep q with ⟨P, rfl⟩
        exact Quot.sound (Classical.choose_spec (_z68 n n n P.val P.property)).2
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ x =>
          let h := _z68 n n n x.1.out.val (_z33 n x.1 x.2)
          exact Quotient.sound (horb ⟨Classical.choose h, (Classical.choose_spec h).1⟩ x (Classical.choose_spec h).2) }
private def RimAtH3 {sides : List ℕ} (x : _z18 sides) (p : ℕ) : Prop :=
  ∃ hp : p < sides.sum, _z58 x ⟨p, hp⟩
private lemma _z197 {sides : List ℕ} {x : _z18 sides}
    {p q : Fin sides.sum} (h : p.val = q.val) : _z58 x p ↔ _z58 x q := by
  have hpq : p = q := Fin.ext h; subst hpq; exact Iff.rfl
private lemma _z50 {s t : List ℕ} (hst : s = t) (x : _z18 s) (p : ℕ) :
    RimAtH3 (_z56 hst x) p ↔ RimAtH3 x p := by subst hst; exact Iff.rfl
private lemma _z162 (sides : List ℕ) (hlen : sides.length = 6)
    (w : _z18 sides) (q : ℕ) : ¬ RimAtH3 w q := by
  rintro ⟨hq, h5⟩
  induction w using Quotient.inductionOn with
  | _ M =>
    have hgb := PMap._z107 M.property
    rw [hlen] at hgb
    have hpc0 : (PMap.toPMap M.val).pentCount = 0 := by omega
    have hmem : PMap.bdyFace (PMap.toPMap M.val) sides ⟨q, hq⟩ ∈
        (PMap.toPMap M.val).inside.filter (fun F => F.card = 5) :=
      Finset.mem_filter.mpr ⟨PMap._z156 M.property.1 ⟨q, hq⟩, h5⟩
    have hpos : 0 < (PMap.toPMap M.val).pentCount := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
private lemma _z134 {sides : List ℕ} (hsum : 0 < sides.sum)
    (x : _z18 sides) : _z66 x ↔ ∃ p, RimAtH3 x p := by
  induction x using Quotient.inductionOn with
  | _ M =>
    change HasRimPent M.val ↔ ∃ p, ∃ hp : p < sides.sum, (PMap.bdyFace (PMap.toPMap M.val) sides ⟨p, hp⟩).card = 5
    rw [← PMap._z29, PMap._z178 M.property hsum]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.isLt, hp⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
private lemma _z169 (n k : ℕ) (hk : k < n) :
    _z14 [n, n, n] (k + 2 * n) = [n, n, k, n - k] := by
  simp only [_z14]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases hk0 : k = 0
  · subst hk0; rw [if_pos (by omega)]; simp
  · rw [if_neg (by omega), if_pos (by omega)]; congr 1; congr 1; congr 1; omega; congr 1; omega
private lemma _z168 (n k : ℕ) (hk : k < n) :
    _z14 [n, n, k, n - k] (k + n) = [n, k, n - k, k, n - k] := by
  simp only [_z14]
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases hk0 : k = 0
  · subst hk0; rw [if_pos (by omega)]; simp
  · rw [if_neg (by omega), if_pos (by omega)]; congr 1; congr 1; omega; congr 1; omega
private lemma _z167 (n k : ℕ) (hk : k < n) :
    _z14 [n, k, n - k, k, n - k] k = [k, n - k, k, n - k, k, n - k] := by
  simp only [_z14]
  by_cases hk0 : k = 0
  · subst hk0; rw [if_pos rfl]; simp
  · rw [if_neg hk0, if_pos hk]
private noncomputable def promListH3 (sides : List ℕ) (hk : 3 ≤ sides.length ∧ sides.length ≤ 5)
    (p : ℕ) (hp : p < sides.sum) :
    { x : _z18 sides // RimAtH3 x p } ≃
      { y : _z18 (_z14 sides p) // ¬ RimAtH3 y p } :=
  let e0 := _z272 _z269 sides hk ⟨p, hp⟩
  let hp' : p < (_z14 sides p).sum := (_z28 sides p hp).symm ▸ hp
  { toFun := fun x =>
      let r := e0 ⟨x.1, x.2.2⟩
      ⟨r.1, fun h => r.2 h.2⟩
    invFun := fun y =>
      let r := e0.symm ⟨y.1, fun h => y.2 ⟨hp', h⟩⟩
      ⟨r.1, ⟨hp, r.2⟩⟩
    left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
      change (e0.symm (e0 ⟨x, hx.2⟩)).1 = x
      exact congrArg Subtype.val (e0.left_inv ⟨x, hx.2⟩))
    right_inv := fun ⟨y, hy⟩ => Subtype.ext (by
      change (e0 (e0.symm ⟨y, fun h => hy ⟨hp', h⟩⟩)).1 = y
      exact congrArg Subtype.val (e0.right_inv ⟨y, fun h => hy ⟨hp', h⟩⟩)) }
private lemma _z32 (sides : List ℕ) (hk : 3 ≤ sides.length ∧ sides.length ≤ 5)
    (p q : ℕ) (hp : p < sides.sum) (hpq : q ≠ p) (x : _z18 sides) (hx : RimAtH3 x p) :
    RimAtH3 (promListH3 sides hk p hp ⟨x, hx⟩).1 q ↔ RimAtH3 x q := by
  constructor
  · rintro ⟨hq', hrim⟩
    have hq : q < sides.sum := (_z28 sides p hp) ▸ hq'
    exact ⟨hq, (_z209 _z269 sides hk ⟨p, hp⟩ ⟨q, hq⟩
      (fun h => hpq (congrArg Fin.val h)) x hx.2).mp hrim⟩
  · rintro ⟨hq, hrim⟩
    have hq' : q < (_z14 sides p).sum := (_z28 sides p hp).symm ▸ hq
    exact ⟨hq', (_z209 _z269 sides hk ⟨p, hp⟩ ⟨q, hq⟩
      (fun h => hpq (congrArg Fin.val h)) x hx.2).mpr hrim⟩
private noncomputable def fixedRot3EquivFinH3
    (hNonempty : ∀ k m : ℕ, 0 < m → Nonempty (_z18 [k, m, k, m, k, m]))
    (hSubsingleton : ∀ k m : ℕ, 0 < m → Subsingleton (_z18 [k, m, k, m, k, m]))
    (n : ℕ) (hn : 0 < n) (g : Equiv.Perm (Fin 3)) (hg : g * g ≠ 1) :
    letI := action3H3 n
    MulAction.fixedBy (MarkedRim3PentN n) g ≃ Fin n := by
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  obtain ⟨_, he2, he3, _, _, _⟩ := _z179 n
  have hg_cases : g = _z1 ∨ g = _z1 * _z1 := by
    have : ∀ h : Equiv.Perm (Fin 3), h * h ≠ 1 → h = _z1 ∨ h = _z1 * _z1 := by decide
    exact this g hg
  have hrot_iff : ∀ x : MarkedRim3PentN n, g • x = x ↔ _z16 n [n, n] x.1 = x.1 := fun x => by
    rcases hg_cases with rfl | rfl
    · constructor
      · intro h; have hv := congrArg Subtype.val h; change (d3SmulH3 n _z1 x).1 = x.1 at hv
        rw [he2] at hv; exact hv
      · intro h; exact Subtype.ext (by change (d3SmulH3 n _z1 x).1 = x.1; rw [he2]; exact h)
    · constructor
      · intro h; have hv := congrArg Subtype.val h; change (d3SmulH3 n _ x).1 = x.1 at hv
        rw [he3] at hv
        change _z16 n [n, n] (_z16 n [n, n] x.1) = x.1 at hv
        have h3 := _z271 n x.1; rw [hv] at h3; exact h3
      · intro h; exact Subtype.ext (by
          change (d3SmulH3 n _ x).1 = x.1; rw [he3]
          change _z16 n [n, n] (_z16 n [n, n] x.1) = x.1; rw [h, h])
  let eRot : MulAction.fixedBy (MarkedRim3PentN n) g ≃
      { x : MarkedRim3PentN n // _z16 n [n, n] x.1 = x.1 } :=
    { toFun := fun x => ⟨x.1, (hrot_iff x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hrot_iff x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum3 : ([n, n, n] : List ℕ).sum = 3 * n := by simp; omega
  have hS3 : 0 < ([n, n, n] : List ℕ).sum := by omega
  have hrot_rim : ∀ (x : _z18 [n, n, n]) (p : ℕ), p < 3 * n →
      (RimAtH3 (_z16 n [n, n] x) ((p + 2 * n) % (3 * n)) ↔ RimAtH3 x p) := fun x p hp => by
    have hp' : p < ([n, n, n] : List ℕ).sum := by omega
    have hidx : (p + ([n, n, n] : List ℕ).sum - n) % ([n, n] ++ [n]).sum = (p + 2 * n) % (3 * n) := by
      change (p + (n + (n + (n + 0))) - n) % (n + (n + (n + 0))) = (p + 2 * n) % (3 * n)
      rw [show p + (n + (n + (n + 0))) - n = p + 2 * n by omega, show n + (n + (n + 0)) = 3 * n by omega]
    have hq' : (p + 2 * n) % (3 * n) < ([n, n] ++ [n]).sum := by
      change (p + 2 * n) % (3 * n) < n + (n + (n + 0))
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    exact ⟨fun ⟨_, h⟩ => ⟨hp', (_z207 n [n, n] hS3 x ⟨p, hp'⟩).mp
        ((_z197 hidx.symm).mp h)⟩,
      fun ⟨_, h⟩ => ⟨hq', (_z197 hidx).mp
        ((_z207 n [n, n] hS3 x ⟨p, hp'⟩).mpr h)⟩⟩
  have hrot3_uniq : ∀ (k : Fin n) (x1 x2 : _z18 [n, n, n]),
      RimAtH3 x1 k.val → RimAtH3 x1 (k.val + n) → RimAtH3 x1 (k.val + 2 * n) →
      RimAtH3 x2 k.val → RimAtH3 x2 (k.val + n) → RimAtH3 x2 (k.val + 2 * n) → x1 = x2 := by
    intro k x1 x2 h10 h11 h12 h20 h21 h22
    have hs1 : _z14 [n, n, n] (k.val + 2 * n) = [n, n, k.val, n - k.val] :=
      _z169 n k.val k.isLt
    have hs2 : _z14 [n, n, k.val, n - k.val] (k.val + n) = [n, k.val, n - k.val, k.val, n - k.val] :=
      _z168 n k.val k.isLt
    have hs3 : _z14 [n, k.val, n - k.val, k.val, n - k.val] k.val =
        [k.val, n - k.val, k.val, n - k.val, k.val, n - k.val] :=
      _z167 n k.val k.isLt
    have ha_sum : ([n, n, k.val, n - k.val] : List ℕ).sum = 3 * n := by simp; omega
    have hb_sum : ([n, k.val, n - k.val, k.val, n - k.val] : List ℕ).sum = 3 * n := by simp; omega
    let y1' := promListH3 [n, n, n] ⟨by simp, by simp⟩ (k.val + 2 * n) (by omega) ⟨x1, h12⟩
    let y2' := promListH3 [n, n, n] ⟨by simp, by simp⟩ (k.val + 2 * n) (by omega) ⟨x2, h22⟩
    let y1 := _z56 hs1 y1'.1
    let y2 := _z56 hs1 y2'.1
    have hy1_n : RimAtH3 y1 (k.val + n) := (_z50 hs1 y1'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) x1 h12).mpr h11)
    have hy2_n : RimAtH3 y2 (k.val + n) := (_z50 hs1 y2'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) x2 h22).mpr h21)
    have hy1_0 : RimAtH3 y1 k.val := (_z50 hs1 y1'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) x1 h12).mpr h10)
    have hy2_0 : RimAtH3 y2 k.val := (_z50 hs1 y2'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) x2 h22).mpr h20)
    let z1' := promListH3 [n, n, k.val, n - k.val] ⟨by simp, by simp⟩ (k.val + n) (by omega) ⟨y1, hy1_n⟩
    let z2' := promListH3 [n, n, k.val, n - k.val] ⟨by simp, by simp⟩ (k.val + n) (by omega) ⟨y2, hy2_n⟩
    let z1 := _z56 hs2 z1'.1
    let z2 := _z56 hs2 z2'.1
    have hz1_0 : RimAtH3 z1 k.val := (_z50 hs2 z1'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) y1 hy1_n).mpr hy1_0)
    have hz2_0 : RimAtH3 z2 k.val := (_z50 hs2 z2'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) y2 hy2_n).mpr hy2_0)
    let w1' := promListH3 [n, k.val, n - k.val, k.val, n - k.val] ⟨by simp, by simp⟩ k.val (by omega) ⟨z1, hz1_0⟩
    let w2' := promListH3 [n, k.val, n - k.val, k.val, n - k.val] ⟨by simp, by simp⟩ k.val (by omega) ⟨z2, hz2_0⟩
    have hw_cast : _z56 hs3 w1'.1 = _z56 hs3 w2'.1 :=
      @Subsingleton.elim _ (hSubsingleton k.val (n - k.val) (by omega)) _ _
    have hw12 : w1' = w2' := Subtype.ext ((_z56 hs3).injective hw_cast)
    have hz12 : (⟨z1, hz1_0⟩ : { z // RimAtH3 z k.val }) = ⟨z2, hz2_0⟩ :=
      (promListH3 _ _ _ _).injective hw12
    have hz'_eq : z1' = z2' := Subtype.ext ((_z56 hs2).injective (Subtype.mk.inj hz12))
    have hy12 : (⟨y1, hy1_n⟩ : { y // RimAtH3 y (k.val + n) }) = ⟨y2, hy2_n⟩ :=
      (promListH3 _ _ _ _).injective hz'_eq
    have hy'_eq : y1' = y2' := Subtype.ext ((_z56 hs1).injective (Subtype.mk.inj hy12))
    have hx12 : (⟨x1, h12⟩ : { x // RimAtH3 x (k.val + 2 * n) }) = ⟨x2, h22⟩ :=
      (promListH3 _ _ _ _).injective hy'_eq
    exact Subtype.mk.inj hx12
  have hbuildRot : ∀ k : Fin n, ∃ x : _z18 [n, n, n],
      RimAtH3 x k.val ∧ RimAtH3 x (k.val + n) ∧ RimAtH3 x (k.val + 2 * n) ∧ _z16 n [n, n] x = x := by
    intro k
    have hs1 : _z14 [n, n, n] (k.val + 2 * n) = [n, n, k.val, n - k.val] :=
      _z169 n k.val k.isLt
    have hs2 : _z14 [n, n, k.val, n - k.val] (k.val + n) = [n, k.val, n - k.val, k.val, n - k.val] :=
      _z168 n k.val k.isLt
    have hs3 : _z14 [n, k.val, n - k.val, k.val, n - k.val] k.val =
        [k.val, n - k.val, k.val, n - k.val, k.val, n - k.val] :=
      _z167 n k.val k.isLt
    have ha_sum : ([n, n, k.val, n - k.val] : List ℕ).sum = 3 * n := by simp; omega
    have hb_sum : ([n, k.val, n - k.val, k.val, n - k.val] : List ℕ).sum = 3 * n := by simp; omega
    let w0 : _z18 [k.val, n - k.val, k.val, n - k.val, k.val, n - k.val] :=
      Classical.choice (hNonempty k.val (n - k.val) (by omega))
    let w : _z18 (_z14 [n, k.val, n - k.val, k.val, n - k.val] k.val) :=
      (_z56 hs3).symm w0
    have hw_no : ∀ q, ¬ RimAtH3 w q := fun q hq => by
      have hq' : RimAtH3 w0 q := by
        have := (_z50 hs3 w q).mpr hq
        rwa [(_z56 hs3).apply_symm_apply] at this
      exact _z162 _ rfl w0 q hq'
    let z := (promListH3 [n, k.val, n - k.val, k.val, n - k.val] ⟨by simp, by simp⟩ k.val (by omega)).symm ⟨w, hw_no k.val⟩
    have hinv_z : (promListH3 _ _ _ _ z).1 = w := congrArg Subtype.val ((promListH3 _ _ _ _).apply_symm_apply _)
    have hz_no : ∀ q, q ≠ k.val → ¬ RimAtH3 z.1 q := fun q hqk hzq =>
      hw_no q (hinv_z ▸ (_z32 _ _ _ _ _ hqk z.1 z.2).mpr hzq)
    let z' := (_z56 hs2).symm z.1
    have hz'_n : ¬ RimAtH3 z' (k.val + n) := fun h => by
      have h' : RimAtH3 z.1 (k.val + n) := by
        have := (_z50 hs2 z' (k.val + n)).mpr h
        rwa [(_z56 hs2).apply_symm_apply] at this
      exact hz_no (k.val + n) (by omega) h'
    let y := (promListH3 [n, n, k.val, n - k.val] ⟨by simp, by simp⟩ (k.val + n) (by omega)).symm ⟨z', hz'_n⟩
    have hinv_y : (promListH3 _ _ _ _ y).1 = z' := congrArg Subtype.val ((promListH3 _ _ _ _).apply_symm_apply _)
    have hy2n : ¬ RimAtH3 y.1 (k.val + 2 * n) := fun hy => by
      have hz'2n : RimAtH3 z' (k.val + 2 * n) := hinv_y ▸ (_z32 _ _ _ _ _ (by omega) y.1 y.2).mpr hy
      have hz2n : RimAtH3 z.1 (k.val + 2 * n) := by
        have := (_z50 hs2 z' (k.val + 2 * n)).mpr hz'2n
        rwa [(_z56 hs2).apply_symm_apply] at this
      exact hz_no (k.val + 2 * n) (by omega) hz2n
    let y' := (_z56 hs1).symm y.1
    have hy'_2n : ¬ RimAtH3 y' (k.val + 2 * n) := fun h => by
      have h' : RimAtH3 y.1 (k.val + 2 * n) := by
        have := (_z50 hs1 y' (k.val + 2 * n)).mpr h
        rwa [(_z56 hs1).apply_symm_apply] at this
      exact hy2n h'
    let x := (promListH3 [n, n, n] ⟨by simp, by simp⟩ (k.val + 2 * n) (by omega)).symm ⟨y', hy'_2n⟩
    have hinv_x : (promListH3 _ _ _ _ x).1 = y' := congrArg Subtype.val ((promListH3 _ _ _ _).apply_symm_apply _)
    have hxn : RimAtH3 x.1 (k.val + n) := by
      have hy'_n : RimAtH3 y' (k.val + n) := by
        rw [← _z50 hs1 y' (k.val + n), (_z56 hs1).apply_symm_apply]; exact y.2
      exact (_z32 _ _ _ _ _ (by omega) x.1 x.2).mp (hinv_x ▸ hy'_n)
    have hy0 : RimAtH3 y.1 k.val := by
      have hz'_0 : RimAtH3 z' k.val := by
        rw [← _z50 hs2 z' k.val, (_z56 hs2).apply_symm_apply]; exact z.2
      exact (_z32 _ _ _ _ _ (by omega) y.1 y.2).mp (hinv_y ▸ hz'_0)
    have hx0 : RimAtH3 x.1 k.val := by
      have hy'_0 : RimAtH3 y' k.val := by
        rw [← _z50 hs1 y' k.val, (_z56 hs1).apply_symm_apply]; exact hy0
      exact (_z32 _ _ _ _ _ (by omega) x.1 x.2).mp (hinv_x ▸ hy'_0)
    have hrot_eq : _z16 n [n, n] x.1 = x.1 := by
      have h0' : RimAtH3 (_z16 n [n, n] x.1) k.val := by
        have := (hrot_rim x.1 (k.val + n) (by omega)).mpr hxn
        rwa [show k.val + n + 2 * n = 3 * n + k.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this
      have h1' : RimAtH3 (_z16 n [n, n] x.1) (k.val + n) := by
        have := (hrot_rim x.1 (k.val + 2 * n) (by omega)).mpr x.2
        rwa [show k.val + 2 * n + 2 * n = 3 * n + (k.val + n) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this
      have h2' : RimAtH3 (_z16 n [n, n] x.1) (k.val + 2 * n) := by
        have := (hrot_rim x.1 k.val (by omega)).mpr hx0
        rwa [Nat.mod_eq_of_lt (by omega)] at this
      exact hrot3_uniq k _ x.1 h0' h1' h2' hx0 hxn x.2
    exact ⟨x.1, hx0, hxn, x.2, hrot_eq⟩
  let buildRot : Fin n → { x : MarkedRim3PentN n // _z16 n [n, n] x.1 = x.1 } := fun k =>
    let h := hbuildRot k
    ⟨⟨h.choose, (_z134 hS3 h.choose).mpr ⟨k.val, h.choose_spec.1⟩⟩, h.choose_spec.2.2.2⟩
  refine eRot.trans (Equiv.ofBijective buildRot ⟨?_, ?_⟩).symm
  · intro k1 k2 heq
    have hval : (hbuildRot k1).choose = (hbuildRot k2).choose := congrArg (fun w => w.1.1) heq
    apply Fin.ext; by_contra hne
    have hs1 : _z14 [n, n, n] (k1.val + 2 * n) = [n, n, k1.val, n - k1.val] :=
      _z169 n k1.val k1.isLt
    have hs2 : _z14 [n, n, k1.val, n - k1.val] (k1.val + n) = [n, k1.val, n - k1.val, k1.val, n - k1.val] :=
      _z168 n k1.val k1.isLt
    have hs3 : _z14 [n, k1.val, n - k1.val, k1.val, n - k1.val] k1.val =
        [k1.val, n - k1.val, k1.val, n - k1.val, k1.val, n - k1.val] :=
      _z167 n k1.val k1.isLt
    have ha_sum : ([n, n, k1.val, n - k1.val] : List ℕ).sum = 3 * n := by simp; omega
    have hb_sum : ([n, k1.val, n - k1.val, k1.val, n - k1.val] : List ℕ).sum = 3 * n := by simp; omega
    let x := (hbuildRot k1).choose
    have hx_0 : RimAtH3 x k1.val := (hbuildRot k1).choose_spec.1
    have hx_n : RimAtH3 x (k1.val + n) := (hbuildRot k1).choose_spec.2.1
    have hx_2n : RimAtH3 x (k1.val + 2 * n) := (hbuildRot k1).choose_spec.2.2.1
    have hx_k2 : RimAtH3 x k2.val := by dsimp only [x]; rw [hval]; exact (hbuildRot k2).choose_spec.1
    let y' := promListH3 [n, n, n] ⟨by simp, by simp⟩ (k1.val + 2 * n) (by omega) ⟨x, hx_2n⟩
    let y := _z56 hs1 y'.1
    have hy_0 : RimAtH3 y k1.val := (_z50 hs1 y'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) x hx_2n).mpr hx_0)
    have hy_n : RimAtH3 y (k1.val + n) := (_z50 hs1 y'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) x hx_2n).mpr hx_n)
    have hy_k2 : RimAtH3 y k2.val := (_z50 hs1 y'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) x hx_2n).mpr hx_k2)
    let z' := promListH3 [n, n, k1.val, n - k1.val] ⟨by simp, by simp⟩ (k1.val + n) (by omega) ⟨y, hy_n⟩
    let z := _z56 hs2 z'.1
    have hz_0 : RimAtH3 z k1.val := (_z50 hs2 z'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) y hy_n).mpr hy_0)
    have hz_k2 : RimAtH3 z k2.val := (_z50 hs2 z'.1 _).mpr
      ((_z32 _ _ _ _ _ (by omega) y hy_n).mpr hy_k2)
    let w' := promListH3 [n, k1.val, n - k1.val, k1.val, n - k1.val] ⟨by simp, by simp⟩ k1.val (by omega) ⟨z, hz_0⟩
    have hw_k2 : RimAtH3 (_z56 hs3 w'.1) k2.val := (_z50 hs3 w'.1 _).mpr
      ((_z32 _ _ _ _ _ (fun h => hne h.symm) z hz_0).mpr hz_k2)
    exact _z162 _ rfl _ k2.val hw_k2
  · rintro ⟨⟨x, hrim⟩, hfix⟩
    obtain ⟨p, hxp⟩ := (_z134 hS3 x).mp hrim
    have hp : p < 3 * n := by have := hxp.1; omega
    let k : Fin n := ⟨p % n, Nat.mod_lt p hn⟩
    have hstep_rot : ∀ q < 3 * n, RimAtH3 x q → RimAtH3 x ((q + 2 * n) % (3 * n)) := fun q hq hxq => by
      have h := (hrot_rim x q hq).mpr hxq; rw [hfix] at h; exact h
    have hq1 : RimAtH3 x ((p + 2 * n) % (3 * n)) := hstep_rot p hp hxp
    have hq2 : RimAtH3 x (((p + 2 * n) % (3 * n) + 2 * n) % (3 * n)) := hstep_rot _ (Nat.mod_lt _ (by omega)) hq1
    have h3mod : ∀ j ∈ ({k.val, k.val + n, k.val + 2 * n} : Finset ℕ), RimAtH3 x j := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      by_cases h1 : p < n
      · have hp_eq : p = k.val := (Nat.mod_eq_of_lt h1).symm
        have h1_eq : (p + 2 * n) % (3 * n) = k.val + 2 * n := by
          rw [hp_eq, Nat.mod_eq_of_lt (by omega)]
        have h2_eq : ((p + 2 * n) % (3 * n) + 2 * n) % (3 * n) = k.val + n := by
          rw [h1_eq, show k.val + 2 * n + 2 * n = 3 * n + (k.val + n) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        rcases hj with rfl | rfl | rfl
        · rwa [← hp_eq]
        · rwa [← h2_eq]
        · rwa [← h1_eq]
      · by_cases h2 : p < 2 * n
        · have hk_eq : k.val = p - n := by
            dsimp [k]; rw [show p = n + (p - n) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          have hp_eq : p = k.val + n := by omega
          have h1_eq : (p + 2 * n) % (3 * n) = k.val := by
            rw [hp_eq, show k.val + n + 2 * n = 3 * n + k.val by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have h2_eq : ((p + 2 * n) % (3 * n) + 2 * n) % (3 * n) = k.val + 2 * n := by
            rw [h1_eq, Nat.mod_eq_of_lt (by omega)]
          rcases hj with rfl | rfl | rfl
          · rwa [← h1_eq]
          · rwa [← hp_eq]
          · rwa [← h2_eq]
        · have hk_eq : k.val = p - 2 * n := by
            dsimp [k]; rw [show p = n * 2 + (p - 2 * n) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hp_eq : p = k.val + 2 * n := by omega
          have h1_eq : (p + 2 * n) % (3 * n) = k.val + n := by
            rw [hp_eq, show k.val + 2 * n + 2 * n = 3 * n + (k.val + n) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have h2_eq : ((p + 2 * n) % (3 * n) + 2 * n) % (3 * n) = k.val := by
            rw [h1_eq, show k.val + n + 2 * n = 3 * n + k.val by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          rcases hj with rfl | rfl | rfl
          · rwa [← h2_eq]
          · rwa [← h1_eq]
          · rwa [← hp_eq]
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    exact hrot3_uniq k (hbuildRot k).choose x
      (hbuildRot k).choose_spec.1 (hbuildRot k).choose_spec.2.1 (hbuildRot k).choose_spec.2.2.1
      (h3mod k.val (by simp)) (h3mod (k.val + n) (by simp)) (h3mod (k.val + 2 * n) (by simp))
private noncomputable def orbit_sigma_fixedBy_equiv
    {G C X : Type*} [Group G] [MulAction G X]
    (e : C ≃ Quotient (MulAction.orbitRel G X))
    (S : C → Subgroup G)
    (hstab : ∀ c : C, ∃ x : X, e c = Quotient.mk (MulAction.orbitRel G X) x ∧
      S c = MulAction.stabilizer G x)
    (g : G) :
    (Σ c : C, MulAction.fixedBy (G ⧸ S c) g) ≃ MulAction.fixedBy X g := by
  let rep (c : C) : X := Classical.choose (hstab c)
  have hrep_e (c : C) : e c = Quotient.mk (MulAction.orbitRel G X) (rep c) :=
    (Classical.choose_spec (hstab c)).1
  have hrep_S (c : C) : S c = MulAction.stabilizer G (rep c) :=
    (Classical.choose_spec (hstab c)).2
  let act (c : C) : G ⧸ S c → X :=
    Quotient.lift (fun a : G => a • rep c) (fun a b hab => by
      have hmem : a⁻¹ * b ∈ S c := (QuotientGroup.leftRel_apply).mp hab
      rw [hrep_S c, MulAction.mem_stabilizer_iff] at hmem
      have : b • rep c = (a * (a⁻¹ * b)) • rep c := by rw [mul_inv_cancel_left]
      rw [this, mul_smul, hmem])
  have hact_smul (c : C) (a : G) (q : G ⧸ S c) : act c (a • q) = a • act c q := by
    induction q using Quotient.inductionOn with
    | _ b => exact mul_smul a b (rep c)
  have hrep_orb (y : X) : ∃ a : G, a • rep (e.symm (Quotient.mk (MulAction.orbitRel G X) y)) = y := by
    have hq : Quotient.mk (MulAction.orbitRel G X) (rep (e.symm (Quotient.mk (MulAction.orbitRel G X) y))) =
        Quotient.mk (MulAction.orbitRel G X) y := by
      rw [← hrep_e, e.apply_symm_apply]
    obtain ⟨b, hb⟩ := Quotient.exact hq
    exact ⟨b⁻¹, by rw [← hb, inv_smul_smul]⟩
  refine
    { toFun := fun ⟨c, ⟨q, hq⟩⟩ => ⟨act c q, by change g • act c q = act c q; rw [← hact_smul, hq]⟩
      invFun := fun ⟨y, hy⟩ =>
        let c := e.symm (Quotient.mk (MulAction.orbitRel G X) y)
        let a := Classical.choose (hrep_orb y)
        ⟨c, ⟨(a : G ⧸ S c), by
          have ha : a • rep c = y := Classical.choose_spec (hrep_orb y)
          change (QuotientGroup.mk (g * a) : G ⧸ S c) = QuotientGroup.mk a
          rw [QuotientGroup.eq, hrep_S c, MulAction.mem_stabilizer_iff]
          have hgy : g • y = y := hy
          have hginv : g⁻¹ • y = y := by
            have := congrArg (g⁻¹ • ·) hgy; rw [inv_smul_smul] at this; exact this.symm
          calc ((g * a)⁻¹ * a) • rep c
              = (a⁻¹ * g⁻¹ * a) • rep c := by rw [mul_inv_rev, mul_assoc]
            _ = a⁻¹ • (g⁻¹ • (a • rep c)) := by rw [mul_smul, mul_smul]
            _ = a⁻¹ • (g⁻¹ • y) := by rw [ha]
            _ = a⁻¹ • y := by rw [hginv]
            _ = a⁻¹ • (a • rep c) := by rw [ha]
            _ = rep c := inv_smul_smul a (rep c)⟩⟩
      left_inv := fun ⟨c, ⟨q, hq⟩⟩ => by
        induction q using Quotient.inductionOn with
        | _ b =>
          have hy_eq : Quotient.mk (MulAction.orbitRel G X) (b • rep c) = e c := by
            rw [hrep_e c]
            exact Quotient.sound ⟨b, rfl⟩
          have hc_eq : e.symm (Quotient.mk (MulAction.orbitRel G X) (b • rep c)) = c := by
            rw [hy_eq, e.symm_apply_apply]
          have hgen : ∀ (c' : C) (hc' : c' = c) (a : G) (ha : a • rep c' = b • rep c)
              (hfix : (QuotientGroup.mk a : G ⧸ S c') ∈ MulAction.fixedBy (G ⧸ S c') g),
              (⟨c', ⟨(a : G ⧸ S c'), hfix⟩⟩ : Σ c : C, MulAction.fixedBy (G ⧸ S c) g) =
              ⟨c, ⟨QuotientGroup.mk b, hq⟩⟩ := by
            rintro c' rfl a ha hfix
            refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
            rw [QuotientGroup.eq, hrep_S c', MulAction.mem_stabilizer_iff, mul_smul, ← ha, inv_smul_smul]
          exact hgen _ hc_eq _ (Classical.choose_spec (hrep_orb (b • rep c))) _
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (Classical.choose_spec (hrep_orb y)) }
open scoped Pointwise in
private lemma _z244 {n : ℕ} (hn : 0 < n) {M : MapData}
    (hM : IsPatch (_z0 [n, n, n]) M) (h : Equiv.Perm (Fin M.size)) :
    (h ∈ Subgroup.centralizer ({M.flip} : Set (Equiv.Perm (Fin M.size))) ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}) ↔
    ((∀ z, h (M.flip z) = M.flip (h z)) ∧
     (((∀ z, h (M.turn z) = M.turn (h z)) ∧ (face M).SameCycle (h M.root) M.root) ∨
      ((∀ z, h (M.turn z) = M.turn⁻¹ (h z)) ∧ (face M).SameCycle (M.flip (h M.root)) M.root))) := by
  have hbase := (PMap._z91 _ M).mp hM
  have hflip : ∀ z, M.flip (M.flip z) = z := fun z => (hbase.1.1 z).1
  have hL : (outside M).card = 6 * n + 3 := by
    rcases hbase.2.2.2 with ⟨d0, hd0, hw | hw⟩
    · have hlen := congrArg List.length hw
      simp only [PMap.bdyWord, List.length_map, List.length_range, PMap._z10,
        List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hlen
      rw [← PMap._z31]; omega
    · have hlen := congrArg List.length hw
      simp only [PMap.bdyWord, List.length_map, List.length_range, List.length_reverse,
        PMap._z10, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil] at hlen
      rw [← PMap._z31]; omega
  have hcent : h ∈ Subgroup.centralizer ({M.flip} : Set (Equiv.Perm (Fin M.size))) ↔
      ∀ z, h (M.flip z) = M.flip (h z) := by
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hc z
      have h1 := Equiv.Perm.ext_iff.mp (hc M.flip rfl) z
      exact h1.symm
    · intro hf y hy
      rw [Set.mem_singleton_iff.mp hy]
      ext z; simp [Equiv.Perm.mul_apply, hf]
  have hconj : h ∈ (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ↔
      (∀ z, h (M.turn z) = M.turn (h z)) ∨ (∀ z, h (M.turn z) = M.turn⁻¹ (h z)) := by
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    constructor
    · intro hs
      have hmem : ConjAct.toConjAct h • M.turn ∈ ({M.turn, M.turn⁻¹} : Set _) := by
        rw [← hs]; exact Set.smul_mem_smul_set (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at hmem
      rcases hmem with ht | ht
      · left; intro z
        have := Equiv.Perm.ext_iff.mp ht (h z)
        simpa [Equiv.Perm.mul_apply] using this
      · right; intro z
        have := Equiv.Perm.ext_iff.mp ht (h z)
        simpa [Equiv.Perm.mul_apply] using this
    · intro htr
      have hact : ∀ x : Equiv.Perm (Fin M.size),
          ConjAct.toConjAct h • x = h * x * h⁻¹ := fun _ => rfl
      rcases htr with ht | ht
      · have h1 : h * M.turn * h⁻¹ = M.turn := by ext z; simp [Equiv.Perm.mul_apply, ht]
        have h2 : h * M.turn⁻¹ * h⁻¹ = M.turn⁻¹ := by
          have := congrArg Inv.inv h1; simpa [mul_inv_rev, mul_assoc] using this
        ext y; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, hact]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl h1; exact Or.inr h2
        · rintro (rfl | rfl); exact ⟨M.turn, Or.inl rfl, h1⟩; exact ⟨M.turn⁻¹, Or.inr rfl, h2⟩
      · have h1 : h * M.turn * h⁻¹ = M.turn⁻¹ := by ext z; simp [Equiv.Perm.mul_apply, ht]
        have h2 : h * M.turn⁻¹ * h⁻¹ = M.turn := by
          have := congrArg Inv.inv h1; simpa [mul_inv_rev, mul_assoc] using this
        ext y; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, hact]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inr h1; exact Or.inl h2
        · rintro (rfl | rfl); exact ⟨M.turn⁻¹, Or.inr rfl, h2⟩; exact ⟨M.turn, Or.inl rfl, h1⟩
  have hstab_iff : h ∈ MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M} ↔
      ∀ z, (h z ∈ outside M ∨ M.flip (h z) ∈ outside M) ↔ (z ∈ outside M ∨ M.flip z ∈ outside M) := by
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hs z
      have hm : h z ∈ h • ({w | w ∈ outside M ∨ M.flip w ∈ outside M} : Set _) ↔
          h z ∈ {w | w ∈ outside M ∨ M.flip w ∈ outside M} := by rw [hs]
      simpa [Set.mem_smul_set_iff_inv_smul_mem] using hm.symm
    · intro hiff
      ext w
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_setOf_eq]
      have := hiff (h⁻¹ w)
      simpa [Equiv.Perm.smul_def] using this.symm
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hcent, hconj, hstab_iff]
  constructor
  · rintro ⟨⟨hf, ht | ht⟩, hst⟩
    · refine ⟨hf, Or.inl ⟨ht, ?_⟩⟩
      have hfc : ∀ z, h (face M z) = face M (h z) := fun z => by simp [face, hf, ht]
      have hrt : h M.root ∈ outside M ∨ M.flip (h M.root) ∈ outside M :=
        (hst M.root).mpr (Or.inl (by rw [← PMap._z31]; exact _z11 _ _))
      rcases hrt with hout | hflout
      · rw [← PMap._z31] at hout; exact (mem_porbit.mp hout).symm
      · exfalso
        rw [← PMap._z31] at hflout
        have hin : porbit (face M) (M.flip (M.flip (h M.root))) ∈ (PMap.toPMap M).inside :=
          PMap._z104 hbase.1 hflout
        rw [hflip] at hin
        have hcard1 : (porbit (face M) (h M.root)).card = (porbit (face M) M.root).card :=
          (_z64 h (face M) (face M) hfc M.root).symm
        have hcard2 : (porbit (face M) (h M.root)).card = 5 ∨ (porbit (face M) (h M.root)).card = 6 :=
          hbase.1.2.2.2.2.2.2.2.2.2 _ hin
        have hcard_out : (porbit (face M) M.root).card = 6 * n + 3 := by
          rw [← PMap._z31] at hL; exact hL
        omega
    · refine ⟨hf, Or.inr ⟨ht, ?_⟩⟩
      have hfinv : M.flip⁻¹ = M.flip := by
        apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
      have hfc : ∀ z, (h.trans M.flip) (face M z) = (face M)⁻¹ ((h.trans M.flip) z) := fun z => by
        change M.flip (h (M.turn (M.flip z))) = (M.turn * M.flip)⁻¹ (M.flip (h z))
        rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
      have hrt : h M.root ∈ outside M ∨ M.flip (h M.root) ∈ outside M :=
        (hst M.root).mpr (Or.inl (by rw [← PMap._z31]; exact _z11 _ _))
      rcases hrt with hout | hflout
      · exfalso
        rw [← PMap._z31] at hout
        have hin := PMap._z104 hbase.1 hout
        have hcard1 : (porbit (face M) (M.flip (h M.root))).card = (porbit (face M) M.root).card := by
          rw [← _z142]
          exact (_z64 (h.trans M.flip) (face M) (face M)⁻¹ hfc M.root).symm
        have hcard2 : (porbit (face M) (M.flip (h M.root))).card = 5 ∨
            (porbit (face M) (M.flip (h M.root))).card = 6 :=
          hbase.1.2.2.2.2.2.2.2.2.2 _ hin
        have hcard_out : (porbit (face M) M.root).card = 6 * n + 3 := by
          rw [← PMap._z31] at hL; exact hL
        omega
      · rw [← PMap._z31] at hflout; exact (mem_porbit.mp hflout).symm
  · rintro ⟨hf, ⟨ht, hsc⟩ | ⟨ht, hsc⟩⟩
    · refine ⟨⟨hf, Or.inl ht⟩, fun z => ?_⟩
      have hfc : ∀ x, h (face M x) = face M (h x) := fun x => by simp [face, hf, ht]
      have hout_iff : ∀ x, h x ∈ outside M ↔ x ∈ outside M := fun x => by
        rw [← PMap._z31, PMap.outside, mem_porbit, mem_porbit]
        constructor
        · intro hx
          have h1 := (_z23 h (face M) (face M) hfc M.root x).mpr (hsc.trans hx)
          exact h1
        · intro hx
          have h1 := (_z23 h (face M) (face M) hfc M.root x).mp hx
          exact hsc.symm.trans h1
      rw [← hf z, hout_iff z, hout_iff (M.flip z)]
    · refine ⟨⟨hf, Or.inr ht⟩, fun z => ?_⟩
      have hfinv : M.flip⁻¹ = M.flip := by
        apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
      have hfc : ∀ x, (h.trans M.flip) (face M x) = (face M)⁻¹ ((h.trans M.flip) x) := fun x => by
        change M.flip (h (M.turn (M.flip x))) = (M.turn * M.flip)⁻¹ (M.flip (h x))
        rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
      have hout_iff : ∀ x, M.flip (h x) ∈ outside M ↔ x ∈ outside M := fun x => by
        rw [← PMap._z31, PMap.outside, mem_porbit, mem_porbit]
        constructor
        · intro hx
          have h1 : (face M)⁻¹.SameCycle ((h.trans M.flip) M.root) ((h.trans M.flip) x) :=
            Equiv.Perm.sameCycle_inv.mpr (hsc.trans hx)
          exact (_z23 (h.trans M.flip) (face M) (face M)⁻¹ hfc M.root x).mpr h1
        · intro hx
          have h1 := Equiv.Perm.sameCycle_inv.mp
            ((_z23 (h.trans M.flip) (face M) (face M)⁻¹ hfc M.root x).mp hx)
          exact hsc.symm.trans h1
      have h1 := hout_iff z
      have h2 := hout_iff (M.flip z)
      rw [hf z, hflip] at h2
      exact ⟨fun h => h.elim (fun ha => Or.inr (h2.mp ha)) (fun hb => Or.inl (h1.mp hb)),
        fun h => h.elim (fun ha => Or.inr (h1.mpr ha)) (fun hb => Or.inl (h2.mpr hb))⟩
open scoped Pointwise in
private lemma _z191 {n : ℕ} (hn : 0 < n) {M0 : MapData}
    (hK : IsKPatch [n, n, n] M0) (hrim : HasRimPent M0) :
    letI := action3H3 n
    let x0 : MarkedRim3PentN n := ⟨Quotient.mk (_z9 [n, n, n]) ⟨M0, hK⟩, hrim⟩
    let corners (i : Fin 3) : Set (Fin M0.size) :=
      let z := (face M0 ^ ((2 * n + 1) * i.val)) M0.root
      {z, M0.flip z}
    let D : Subgroup (Equiv.Perm (Fin M0.size)) :=
      Subgroup.centralizer {M0.flip} ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M0.size))) ({M0.turn, M0.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M0.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M0.size)) {z | z ∈ outside M0 ∨ M0.flip z ∈ outside M0}
    Subgroup.closure {s : Equiv.Perm (Fin 3) | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)} =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (_z4 • x0) := by
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  intro x0 corners D
  have hflip : ∀ z, M0.flip (M0.flip z) = z := fun z => (hK.1.1 z).1
  have hL : (porbit (face M0) M0.root).card = 6 * n + 3 := by
    have h0 := _z49 hK
    simp only [PMap._z10, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil] at h0
    change (porbit (face M0) M0.root).card = _ at h0; omega
  have hP0 : IsPatch (_z0 [n, n, n]) M0 := by
    have hgb := PMap._z107 hK
    simp only [List.length_cons, List.length_nil] at hgb
    rw [PMap._z91]
    exact ⟨hK.1, by omega, (PMap._z29 _).mpr hrim, M0.root, _z11 _ _, Or.inl hK.2⟩
  let zc (i : Fin 3) : Fin M0.size := (face M0 ^ ((2 * n + 1) * i.val)) M0.root
  have hzc_out : ∀ i : Fin 3, zc i ∈ (PMap.toPMap M0).outside := fun i =>
    mem_porbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have hzc_flip_not_out : ∀ i : Fin 3, M0.flip (zc i) ∉ (PMap.toPMap M0).outside := fun i =>
    PMap._z45 hK.1 (hzc_out i)
  have hzc_inj : Function.Injective zc := fun i j hij => by
    have hmod := (_z8 (face M0) M0.root).mp hij
    rw [hL] at hmod
    change (2 * n + 1) * i.val % (6 * n + 3) = (2 * n + 1) * j.val % (6 * n + 3) at hmod
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.mk_one, Fin.val_one, mul_one] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.mk_one, Fin.val_one, mul_one] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rfl
    · exfalso; simp only [Fin.mk_one, Fin.val_one, mul_one, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.zero_eta, Fin.val_zero, mul_zero, Nat.zero_mod, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exfalso; simp only [Fin.mk_one, Fin.val_one, mul_one, Fin.reduceFinMk, Fin.val_two] at hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rfl
  have hzc_step : ∀ i : Fin 3, (face M0 ^ (2 * n + 1)) (zc i) = zc (_z1 i) := fun i => by
    dsimp only [zc]
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    rw [_z8, hL]
    fin_cases i
    · change (2 * n + 1 + (2 * n + 1) * 0) % (6 * n + 3) = (2 * n + 1) * (_z1 0).val % (6 * n + 3)
      have h0 : (_z1 0).val = 1 := by decide
      rw [h0]; congr 1; omega
    · change (2 * n + 1 + (2 * n + 1) * 1) % (6 * n + 3) = (2 * n + 1) * (_z1 1).val % (6 * n + 3)
      have h1 : (_z1 1).val = 2 := by decide
      rw [h1]; congr 1; omega
    · change (2 * n + 1 + (2 * n + 1) * 2) % (6 * n + 3) = (2 * n + 1) * (_z1 2).val % (6 * n + 3)
      have h2 : (_z1 2).val = 0 := by decide
      rw [h2, show 2 * n + 1 + (2 * n + 1) * 2 = 6 * n + 3 by omega, Nat.mod_self]; simp
  have hzc_step_inv : ∀ i : Fin 3, ((face M0)⁻¹ ^ (2 * n + 1)) (zc i) = zc (_z1⁻¹ i) := fun i => by
    apply (face M0 ^ (2 * n + 1)).injective
    rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hzc_step]
    simp
  have hzc_pow : ∀ (k i : Fin 3), (face M0 ^ ((2 * n + 1) * i.val)) (zc k) = zc ((_z1 ^ i.val) k) := fun k i => by
    fin_cases i
    · simp
    · change (face M0 ^ ((2 * n + 1) * 1)) (zc k) = zc ((_z1 ^ 1) k)
      rw [mul_one, pow_one, hzc_step]
    · change (face M0 ^ ((2 * n + 1) * 2)) (zc k) = zc ((_z1 ^ 2) k)
      rw [show (2 * n + 1) * 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add, Equiv.Perm.mul_apply,
        hzc_step, hzc_step, pow_two, Equiv.Perm.mul_apply]
  have hzc_pow_inv : ∀ (k i : Fin 3), ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (zc k) = zc ((_z1⁻¹ ^ i.val) k) := fun k i => by
    fin_cases i
    · simp
    · change ((face M0)⁻¹ ^ ((2 * n + 1) * 1)) (zc k) = zc ((_z1⁻¹ ^ 1) k)
      rw [mul_one, pow_one, hzc_step_inv]
    · change ((face M0)⁻¹ ^ ((2 * n + 1) * 2)) (zc k) = zc ((_z1⁻¹ ^ 2) k)
      rw [show (2 * n + 1) * 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add, Equiv.Perm.mul_apply,
        hzc_step_inv, hzc_step_inv, pow_two, Equiv.Perm.mul_apply]
  have hstab_equiv : ∀ s : Equiv.Perm (Fin 3),
      s ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (_z4 • x0) ↔
      (_z4 * s⁻¹ * _z4) • x0 = x0 := fun s => by
    rw [MulAction.mem_stabilizer_iff]
    have htau2 : _z4 * _z4 = 1 := by decide
    constructor
    · intro h
      have h1 : (_z4 * s * _z4) • x0 = x0 := by
        rw [mul_smul, mul_smul, h, ← mul_smul, htau2, one_smul]
      have h2 := congrArg ((_z4 * s * _z4)⁻¹ • ·) h1
      rw [inv_smul_smul] at h2
      have hinv : (_z4 * s * _z4)⁻¹ = _z4 * s⁻¹ * _z4 := by
        rw [mul_inv_rev, mul_inv_rev, show _z4⁻¹ = _z4 by decide, mul_assoc]
      rw [hinv] at h2; exact h2.symm
    · intro h
      have h1 := congrArg ((_z4 * s⁻¹ * _z4)⁻¹ • ·) h
      rw [inv_smul_smul] at h1
      have hinv : (_z4 * s⁻¹ * _z4)⁻¹ = _z4 * s * _z4 := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, show _z4⁻¹ = _z4 by decide, mul_assoc]
      rw [hinv] at h1
      have h2 := congrArg (_z4 • ·) h1.symm
      rw [← mul_smul, ← mul_assoc, ← mul_assoc, htau2, one_mul, mul_smul] at h2
      exact h2
  obtain ⟨he1, he2, he3, he4, he5, he6⟩ := _z179 n
  have hmk_rot : _z16 n [n, n] x0.1 =
      Quotient.mk (_z9 [n, n, n]) ⟨rotateMap n M0, _z36 n [n, n] M0 hK⟩ := rfl
  have hmk_rot2 : _z16 n [n, n] (_z16 n [n, n] x0.1) =
      Quotient.mk (_z9 [n, n, n])
        ⟨rotateMap n (rotateMap n M0), _z36 n [n, n] _ (_z36 n [n, n] M0 hK)⟩ := rfl
  have hmk_ref : _z26 n n x0.1 =
      Quotient.mk (_z9 [n, n, n])
        ⟨reflectMap (2 * n + 1) M0, _z44 [n, n, n] (2 * n + 1) (sym_3 n n) M0 hK⟩ := rfl
  have hmk_ref_rot : _z26 n n (_z16 n [n, n] x0.1) =
      Quotient.mk (_z9 [n, n, n])
        ⟨reflectMap (2 * n + 1) (rotateMap n M0),
          _z44 [n, n, n] (2 * n + 1) (sym_3 n n) _ (_z36 n [n, n] M0 hK)⟩ := rfl
  have hmk_ref_rot2 : _z26 n n (_z16 n [n, n] (_z16 n [n, n] x0.1)) =
      Quotient.mk (_z9 [n, n, n])
        ⟨reflectMap (2 * n + 1) (rotateMap n (rotateMap n M0)),
          _z44 [n, n, n] (2 * n + 1) (sym_3 n n) _
            (_z36 n [n, n] _ (_z36 n [n, n] M0 hK))⟩ := rfl
  have hset_eq : {s : Equiv.Perm (Fin 3) | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)} =
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (_z4 • x0) : Set (Equiv.Perm (Fin 3))) := by
    ext s
    rw [Set.mem_setOf_eq, SetLike.mem_coe, hstab_equiv s]
    constructor
    · rintro ⟨h, hD, hcorn⟩
      obtain ⟨hf, ⟨ht, hsc⟩ | ⟨ht, hsc⟩⟩ := (_z244 hn hP0 h).mp hD
      · have hfc : ∀ d, h (face M0 d) = face M0 (h d) := fun d => by simp [face, hf, ht]
        have hout_h : ∀ d, d ∈ (PMap.toPMap M0).outside → h d ∈ (PMap.toPMap M0).outside := fun d hd => by
          rw [PMap.outside, mem_porbit] at hd ⊢
          exact hsc.symm.trans ((_z23 h (face M0) (face M0) hfc M0.root d).mp hd)
        have hhz : ∀ i : Fin 3, h (zc i) = zc (s i) := fun i => by
          have hmem : h (zc i) ∈ corners (s i) := by
            rw [← hcorn i]; exact Set.smul_mem_smul_set (by simp [corners, zc])
          rcases hmem with heq | heq
          · exact heq
          · exact absurd (heq ▸ hout_h (zc i) (hzc_out i)) (hzc_flip_not_out (s i))
        have hstep_s : ∀ i : Fin 3, s (_z1 i) = _z1 (s i) := fun i => hzc_inj (by
          rw [← hhz, ← hzc_step, _z30 h _ _ hfc, hhz, hzc_step])
        have hs_cases : s = 1 ∨ s = _z1 ∨ s = _z1 * _z1 := by
          have hfin : ∀ t : Equiv.Perm (Fin 3), (∀ i, t (_z1 i) = _z1 (t i)) →
              t = 1 ∨ t = _z1 ∨ t = _z1 * _z1 := by decide
          exact hfin s hstep_s
        rcases hs_cases with rfl | rfl | rfl
        · rw [show _z4 * (1 : Equiv.Perm (Fin 3))⁻¹ * _z4 = 1 by decide, one_smul]
        · rw [show _z4 * _z1⁻¹ * _z4 = _z1 by decide]
          apply Subtype.ext; change (d3SmulH3 n _z1 x0).1 = x0.1; rw [he2]
          change _z16 n [n, n] x0.1 = x0.1; rw [hmk_rot]
          exact (Quotient.sound (show MarkedIso M0 (rotateMap n M0) from ⟨h, hf, ht, by
            have := hhz 0
            have h0 : (_z1 0).val = 1 := by decide
            simpa [zc, h0, rotateMap, rerootMap] using this⟩)).symm
        · rw [show _z4 * (_z1 * _z1)⁻¹ * _z4 = _z1 * _z1 by decide]
          apply Subtype.ext; change (d3SmulH3 n (_z1 * _z1) x0).1 = x0.1; rw [he3]
          change _z16 n [n, n] (_z16 n [n, n] x0.1) = x0.1; rw [hmk_rot2]
          exact (Quotient.sound (show MarkedIso M0 (rotateMap n (rotateMap n M0)) from ⟨h, hf, ht, by
            have hroot2 : (rotateMap n (rotateMap n M0)).root = zc 2 := by
              change (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root) = (face M0 ^ ((2 * n + 1) * 2)) M0.root
              calc (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)
                  = (face M0 ^ ((2 * n + 1) + (2 * n + 1))) M0.root := by simp only [pow_add, Equiv.Perm.mul_apply]
                _ = (face M0 ^ ((2 * n + 1) * 2)) M0.root := by congr 2; omega
            have hz0 : zc 0 = M0.root := by simp [zc]
            rw [hroot2, ← hz0]; convert hhz 0 using 2; decide⟩)).symm
      · have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hout_h : ∀ d, d ∈ (PMap.toPMap M0).outside → M0.flip (h d) ∈ (PMap.toPMap M0).outside := fun d hd => by
          rw [PMap.outside, mem_porbit] at hd ⊢
          have h1 := Equiv.Perm.sameCycle_inv.mp
            ((_z23 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc M0.root d).mp hd)
          exact hsc.symm.trans h1
        have hhz : ∀ i : Fin 3, h (zc i) = M0.flip (zc (s i)) := fun i => by
          have hmem : h (zc i) ∈ corners (s i) := by
            rw [← hcorn i]; exact Set.smul_mem_smul_set (by simp [corners, zc])
          rcases hmem with heq | heq
          · exfalso
            have h1 := hout_h (zc i) (hzc_out i)
            rw [heq] at h1
            exact hzc_flip_not_out (s i) h1
          · exact heq
        have hstep_s : ∀ i : Fin 3, s (_z1 i) = _z1⁻¹ (s i) := fun i => hzc_inj (by
          have h1 : M0.flip (h (zc (_z1 i))) = zc (s (_z1 i)) := by rw [hhz, hflip]
          rw [← h1, ← hzc_step]
          have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc (2 * n + 1) (zc i)
          change M0.flip (h ((face M0 ^ (2 * n + 1)) (zc i))) = ((face M0)⁻¹ ^ (2 * n + 1)) (M0.flip (h (zc i))) at h2
          rw [h2, hhz, hflip, hzc_step_inv])
        have hs_cases : s = _z4 ∨ s = _z4 * _z1 ∨ s = _z4 * (_z1 * _z1) := by
          have hfin : ∀ t : Equiv.Perm (Fin 3), (∀ i, t (_z1 i) = _z1⁻¹ (t i)) →
              t = _z4 ∨ t = _z4 * _z1 ∨ t = _z4 * (_z1 * _z1) := by decide
          exact hfin s hstep_s
        rcases hs_cases with rfl | rfl | rfl
        · rw [show _z4 * _z4⁻¹ * _z4 = _z4 by decide]
          apply Subtype.ext; change (d3SmulH3 n _z4 x0).1 = x0.1; rw [he4]
          change _z26 n n x0.1 = x0.1; rw [hmk_ref]
          exact (Quotient.sound (show MarkedIso M0 (reflectMap (2 * n + 1) M0) from ⟨h, hf, ht, by
            have := hhz 0; have h0 : (_z4 0).val = 1 := by decide
            simpa [zc, h0, reflectMap] using this⟩)).symm
        · rw [show _z4 * (_z4 * _z1)⁻¹ * _z4 =
              _z4 * (_z1 * _z1) by decide]
          apply Subtype.ext; change (d3SmulH3 n _ x0).1 = x0.1; rw [he6]
          change _z26 n n (_z16 n [n, n] (_z16 n [n, n] x0.1)) = x0.1; rw [hmk_ref_rot2]
          exact (Quotient.sound (show MarkedIso M0 (reflectMap (2 * n + 1) (rotateMap n (rotateMap n M0))) from ⟨h, hf, ht, by
            have hroot3 : (reflectMap (2 * n + 1) (rotateMap n (rotateMap n M0))).root = M0.flip (zc 0) := by
              change M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root))) =
                M0.flip ((face M0 ^ 0) M0.root)
              congr 1
              calc (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root))
                  = (face M0 ^ ((2 * n + 1) + ((2 * n + 1) + (2 * n + 1)))) M0.root := by
                      simp only [pow_add, Equiv.Perm.mul_apply]
                _ = (face M0 ^ (porbit (face M0) M0.root).card) M0.root := by congr 2; omega
                _ = M0.root := _z13 _ _
                _ = (face M0 ^ 0) M0.root := rfl
            have hz0 : zc 0 = M0.root := by simp [zc]
            rw [hroot3, ← hz0]; convert hhz 0 using 3; decide⟩)).symm
        · rw [show _z4 * (_z4 * (_z1 * _z1))⁻¹ * _z4 =
              _z4 * _z1 by decide]
          apply Subtype.ext; change (d3SmulH3 n _ x0).1 = x0.1; rw [he5]
          change _z26 n n (_z16 n [n, n] x0.1) = x0.1; rw [hmk_ref_rot]
          exact (Quotient.sound (show MarkedIso M0 (reflectMap (2 * n + 1) (rotateMap n M0)) from ⟨h, hf, ht, by
            have hroot3 : (reflectMap (2 * n + 1) (rotateMap n M0)).root = M0.flip (zc 2) := by
              change M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)) =
                M0.flip ((face M0 ^ ((2 * n + 1) * 2)) M0.root)
              congr 1
              calc (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)
                  = (face M0 ^ ((2 * n + 1) + (2 * n + 1))) M0.root := by simp only [pow_add, Equiv.Perm.mul_apply]
                _ = (face M0 ^ ((2 * n + 1) * 2)) M0.root := by congr 2; omega
            have hz0 : zc 0 = M0.root := by simp [zc]
            rw [hroot3, ← hz0]; convert hhz 0 using 3; decide⟩)).symm
    · intro hfix
      have h6 : ∀ t : Equiv.Perm (Fin 3),
          t = 1 ∨ t = _z1 ∨ t = _z1 * _z1 ∨
          t = _z4 ∨ t = _z4 * _z1 ∨ t = _z4 * (_z1 * _z1) := by decide
      have hpair_op : ∀ (h : Equiv.Perm (Fin M0.size)) (t : Equiv.Perm (Fin 3)),
          (∀ z, h (M0.flip z) = M0.flip (h z)) → (∀ z, h (M0.turn z) = M0.turn (h z)) →
          (∀ i, h (zc i) = zc (t i)) → h ∈ D ∧ ∀ i, h • corners i = corners (t i) := fun h t hf ht hhz => by
        refine ⟨(_z244 hn hP0 h).mpr ⟨hf, Or.inl ⟨ht, ?_⟩⟩, fun i => ?_⟩
        · have h0 := hhz 0; simp only [zc, Fin.val_zero, mul_zero, pow_zero, Equiv.Perm.one_apply] at h0
          rw [h0]; exact (mem_porbit.mp (hzc_out (t 0))).symm
        · ext w; simp only [Set.mem_smul_set, corners, zc, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, rfl | rfl, rfl⟩
            · exact Or.inl (hhz i)
            · exact Or.inr (by rw [Equiv.Perm.smul_def, hf, hhz i])
          · rintro (rfl | rfl)
            · exact ⟨zc i, Or.inl rfl, hhz i⟩
            · exact ⟨M0.flip (zc i), Or.inr rfl, by rw [Equiv.Perm.smul_def, hf, hhz i]⟩
      have hpair_rev : ∀ (h : Equiv.Perm (Fin M0.size)) (t : Equiv.Perm (Fin 3)),
          (∀ z, h (M0.flip z) = M0.flip (h z)) → (∀ z, h (M0.turn z) = M0.turn⁻¹ (h z)) →
          (∀ i, h (zc i) = M0.flip (zc (t i))) → h ∈ D ∧ ∀ i, h • corners i = corners (t i) := fun h t hf ht hhz => by
        refine ⟨(_z244 hn hP0 h).mpr ⟨hf, Or.inr ⟨ht, ?_⟩⟩, fun i => ?_⟩
        · have h0 := hhz 0; simp only [zc, Fin.val_zero, mul_zero, pow_zero, Equiv.Perm.one_apply] at h0
          rw [h0, hflip]; exact (mem_porbit.mp (hzc_out (t 0))).symm
        · ext w; simp only [Set.mem_smul_set, corners, zc, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨u, rfl | rfl, rfl⟩
            · exact Or.inr (hhz i)
            · exact Or.inl (by rw [Equiv.Perm.smul_def, hf, hhz i, hflip])
          · rintro (rfl | rfl)
            · exact ⟨M0.flip (zc i), Or.inr rfl, by rw [Equiv.Perm.smul_def, hf, hhz i, hflip]⟩
            · exact ⟨zc i, Or.inl rfl, hhz i⟩
      rcases h6 s with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, hpair_op 1 1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
      · rw [show _z4 * _z1⁻¹ * _z4 = _z1 by decide] at hfix
        have hq : x0.1 = _z16 n [n, n] x0.1 := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _z1 x0).1 = x0.1 at hv
          rw [he2] at hv; exact hv.symm
        rw [hmk_rot] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfc : ∀ d, h (face M0 d) = face M0 (h d) := fun d => by simp [face, hf, ht]
        have hr1 : h M0.root = zc 1 := by
          rw [hr]; change (face M0 ^ (2 * n + 1)) M0.root = (face M0 ^ ((2 * n + 1) * 1)) M0.root; rw [mul_one]
        refine ⟨h, hpair_op h _z1 hf ht fun i => ?_⟩
        change h ((face M0 ^ ((2 * n + 1) * i.val)) M0.root) = zc (_z1 i)
        rw [_z30 h _ _ hfc, hr1, hzc_pow]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * (_z1 * _z1)⁻¹ * _z4 = _z1 * _z1 by decide] at hfix
        have hq : x0.1 = _z16 n [n, n] (_z16 n [n, n] x0.1) := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he3] at hv; exact hv.symm
        rw [hmk_rot2] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfc : ∀ d, h (face M0 d) = face M0 (h d) := fun d => by simp [face, hf, ht]
        have hr2 : h M0.root = zc 2 := by
          rw [hr]; change (face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root) = (face M0 ^ ((2 * n + 1) * 2)) M0.root
          rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
        refine ⟨h, hpair_op h (_z1 * _z1) hf ht fun i => ?_⟩
        change h ((face M0 ^ ((2 * n + 1) * i.val)) M0.root) = zc ((_z1 * _z1) i)
        rw [_z30 h _ _ hfc, hr2, hzc_pow]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * _z4⁻¹ * _z4 = _z4 by decide] at hfix
        have hq : x0.1 = _z26 n n x0.1 := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he4] at hv; exact hv.symm
        rw [hmk_ref] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hr1 : M0.flip (h M0.root) = zc 1 := by
          rw [hr, reflectMap_root, hflip]; change (face M0 ^ (2 * n + 1)) M0.root = (face M0 ^ ((2 * n + 1) * 1)) M0.root; rw [mul_one]
        refine ⟨h, hpair_rev h _z4 hf ht fun i => ?_⟩
        have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc ((2 * n + 1) * i.val) M0.root
        change M0.flip (h (zc i)) = ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (M0.flip (h M0.root)) at h2
        rw [hr1, hzc_pow_inv] at h2
        apply M0.flip.injective; rw [h2, hflip]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * (_z4 * _z1)⁻¹ * _z4 =
            _z4 * (_z1 * _z1) by decide] at hfix
        have hq : x0.1 = _z26 n n (_z16 n [n, n] (_z16 n [n, n] x0.1)) := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he6] at hv; exact hv.symm
        rw [hmk_ref_rot2] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hr0 : M0.flip (h M0.root) = zc 0 := by
          rw [hr]; change M0.flip (M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root)))) = zc 0
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add,
            show (2 * n + 1) + (2 * n + 1) + (2 * n + 1) = (porbit (face M0) M0.root).card by omega,
            _z13]; simp [zc]
        refine ⟨h, hpair_rev h (_z4 * _z1) hf ht fun i => ?_⟩
        have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc ((2 * n + 1) * i.val) M0.root
        change M0.flip (h (zc i)) = ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (M0.flip (h M0.root)) at h2
        rw [hr0, hzc_pow_inv] at h2
        apply M0.flip.injective; rw [h2, hflip]
        congr 1; fin_cases i <;> decide
      · rw [show _z4 * (_z4 * (_z1 * _z1))⁻¹ * _z4 =
            _z4 * _z1 by decide] at hfix
        have hq : x0.1 = _z26 n n (_z16 n [n, n] x0.1) := by
          have hv := congrArg Subtype.val hfix; change (d3SmulH3 n _ x0).1 = x0.1 at hv
          rw [he5] at hv; exact hv.symm
        rw [hmk_ref_rot] at hq
        rcases Quotient.exact hq with ⟨h, hf, ht, hr⟩
        have hfinv : M0.flip⁻¹ = M0.flip := by
          apply inv_eq_of_mul_eq_one_right; ext x; simp [Equiv.Perm.mul_apply, hflip]
        have hfc : ∀ d, (h.trans M0.flip) (face M0 d) = (face M0)⁻¹ ((h.trans M0.flip) d) := fun d => by
          change M0.flip (h (M0.turn (M0.flip d))) = (M0.turn * M0.flip)⁻¹ (M0.flip (h d))
          rw [ht, hf, mul_inv_rev, hfinv, Equiv.Perm.mul_apply]
        have hr2 : M0.flip (h M0.root) = zc 2 := by
          rw [hr]; change M0.flip (M0.flip ((face M0 ^ (2 * n + 1)) ((face M0 ^ (2 * n + 1)) M0.root))) = zc 2
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add]; simp only [zc]; congr 2; omega
        refine ⟨h, hpair_rev h (_z4 * (_z1 * _z1)) hf ht fun i => ?_⟩
        have h2 := _z30 (h.trans M0.flip) (face M0) (face M0)⁻¹ hfc ((2 * n + 1) * i.val) M0.root
        change M0.flip (h (zc i)) = ((face M0)⁻¹ ^ ((2 * n + 1) * i.val)) (M0.flip (h M0.root)) at h2
        rw [hr2, hzc_pow_inv] at h2
        apply M0.flip.injective; rw [h2, hflip]
        congr 1; fin_cases i <;> decide
  rw [hset_eq, Subgroup.closure_eq]
private def toNP88 (M : OMA.S_oeis_a197988.MapData) : MapData :=
  ⟨M.size, M.flip, M.turn, M.root⟩
private def ofNP88 (M : MapData) : OMA.S_oeis_a197988.MapData :=
  ⟨M.size, M.flip, M.turn, M.root⟩
private lemma _z76 (n : ℕ) :
    OMA.S_oeis_a197988.boundary n = _z0 [n, n, n] := by
  simp only [OMA.S_oeis_a197988.boundary, OMA.S_oeis_a197988.side,
    _z0, side, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
private noncomputable def S88_classes_equiv_NP (n : ℕ) :
    OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n) ≃
      Classes (_z0 [n, n, n]) where
  toFun := Quot.lift
    (fun P => Quot.mk _ ⟨toNP88 P.val, _z76 n ▸ P.property⟩)
    (fun _ _ h => Quot.sound h)
  invFun := Quot.lift
    (fun P => Quot.mk _ ⟨ofNP88 P.val, (_z76 n).symm ▸ P.property⟩)
    (fun _ _ h => Quot.sound h)
  left_inv q := by rcases Quot.exists_rep q with ⟨P, rfl⟩; rfl
  right_inv q := by rcases Quot.exists_rep q with ⟨P, rfl⟩; rfl
open scoped Pointwise in
theorem _z279
    (hNonempty : ∀ k m : ℕ, 0 < m → Nonempty (_z18 [k, m, k, m, k, m]))
    (hSubsingleton : ∀ k m : ℕ, 0 < m → Subsingleton (_z18 [k, m, k, m, k, m])) :
    OMA.R_oeis_a197988_R1.H3 := by
  classical
  intro n hn g hg
  letI : MulAction (Equiv.Perm (Fin 3)) (MarkedRim3PentN n) := action3H3 n
  let symm (c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ OMA.S_oeis_a197988.outside M, OMA.S_oeis_a197988.boundaryWord M z = OMA.S_oeis_a197988.boundary n ∨
        OMA.S_oeis_a197988.boundaryWord M z = (OMA.S_oeis_a197988.boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2 * n + 1) * i.val
      let k := if OMA.S_oeis_a197988.boundaryWord M d = OMA.S_oeis_a197988.boundary n then j else (OMA.S_oeis_a197988.boundary n).length - 2 - j
      let z := (OMA.S_oeis_a197988.face M ^ k) d
      {z, M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ OMA.S_oeis_a197988.outside M ∨ M.flip z ∈ OMA.S_oeis_a197988.outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let eC : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) :=
    (S88_classes_equiv_NP n).trans (classesEquivOrbits3H3 n hn)
  have hstab : ∀ c : OMA.S_oeis_a197988.Classes (OMA.S_oeis_a197988.boundary n),
      ∃ x : MarkedRim3PentN n, eC c = Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) x ∧
        symm c = MulAction.stabilizer (Equiv.Perm (Fin 3)) x := by
    intro c
    let M : MapData := toNP88 c.out.val
    have hM_patch : IsPatch (_z0 [n, n, n]) M :=
      _z76 n ▸ c.out.property
    have hbase := (PMap._z91 _ M).mp hM_patch
    have hflip : ∀ z, M.flip (M.flip z) = z := fun z => (hbase.1.1 z).1
    have hex_d : ∃ z ∈ OMA.S_oeis_a197988.outside c.out.val,
        OMA.S_oeis_a197988.boundaryWord c.out.val z = OMA.S_oeis_a197988.boundary n ∨
        OMA.S_oeis_a197988.boundaryWord c.out.val z = (OMA.S_oeis_a197988.boundary n).reverse :=
      c.out.property.2.2.2.2.2.2.2.2.2.2.2.2
    let d : Fin M.size := Classical.choose hex_d
    have hd_spec := Classical.choose_spec hex_d
    have hd_out : d ∈ (PMap.toPMap M).outside := by
      rw [PMap._z31]; exact hd_spec.1
    obtain ⟨k0, _, hk0⟩ := (_z42 (face M) M.root).exists_pow_eq (_z11 _ _) hd_out
    have hsymm_eq : symm c = Subgroup.closure {s : Equiv.Perm (Fin 3) |
        ∃ h ∈ (Subgroup.centralizer ({M.flip} : Set (Equiv.Perm (Fin M.size))) ⊓
          (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
            (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
          MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}),
        ∀ i : Fin 3,
          let j := (2 * n + 1) * i.val
          let k := if boundaryWord M d = _z0 [n, n, n] then j else (_z0 [n, n, n]).length - 2 - j
          let z := (face M ^ k) d
          let cs : Set (Fin M.size) := {z, M.flip z}
          h • cs =
            (let j' := (2 * n + 1) * (s i).val
             let k' := if boundaryWord M d = _z0 [n, n, n] then j' else (_z0 [n, n, n]).length - 2 - j'
             let z' := (face M ^ k') d
             {z', M.flip z'})} := by
      dsimp only [symm]
      rw [dif_pos hex_d]
      have hlen : (OMA.S_oeis_a197988.boundary n).length = (_z0 [n, n, n]).length :=
        congrArg List.length (_z76 n)
      congr 1; ext s
      simp only [Set.mem_setOf_eq]
      exact exists_congr fun h => and_congr Iff.rfl (forall_congr' fun i => by
        by_cases hdir' : boundaryWord M d = _z0 [n, n, n]
        · have hdir1 : OMA.S_oeis_a197988.boundaryWord c.out.val (Classical.choose hex_d) =
              OMA.S_oeis_a197988.boundary n := hdir'.trans (_z76 n).symm
          erw [if_pos hdir1, if_pos hdir1, if_pos hdir', if_pos hdir']
          rfl
        · have hdir1 : OMA.S_oeis_a197988.boundaryWord c.out.val (Classical.choose hex_d) ≠
              OMA.S_oeis_a197988.boundary n := fun h => hdir' (h.trans (_z76 n))
          erw [if_neg hdir1, if_neg hdir1, if_neg hdir', if_neg hdir', hlen]
          rfl)
    have heC_of_iso : ∀ (x0 : MarkedRim3PentN n), _z54 x0.1.out.val M →
        eC c = Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) (_z4 • x0) := by
      intro x0 hiso
      have hsc : eC c = Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) x0 := by
        apply (classesEquivOrbits3H3 n hn).symm.injective
        have hleft : (classesEquivOrbits3H3 n hn).symm (eC c) = S88_classes_equiv_NP n c :=
          (classesEquivOrbits3H3 n hn).symm_apply_apply _
        rw [hleft]
        have hc_eq : S88_classes_equiv_NP n c =
            (Quot.mk (fun P Q : {M : MapData // IsPatch (_z0 [n, n, n]) M} => _z54 P.val Q.val)
              ⟨M, hM_patch⟩) := by
          have hc1 : c = Quot.mk _ c.out := (Quot.out_eq c).symm
          conv_lhs => rw [hc1]
          rfl
        rw [hc_eq]
        have hrhs : (classesEquivOrbits3H3 n hn).symm
            (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (MarkedRim3PentN n)) x0) =
            (Quot.mk (fun P Q : {M : MapData // IsPatch (_z0 [n, n, n]) M} => _z54 P.val Q.val)
              ⟨x0.1.out.val, _z33 n x0.1 x0.2⟩) := by
          dsimp only [classesEquivOrbits3H3]; rfl
        rw [hrhs]
        exact Quot.sound (_z260 (_z33 n x0.1 x0.2) hM_patch hiso)
      rw [hsc]
      exact Quotient.sound ⟨_z4⁻¹, inv_smul_smul _z4 x0⟩
    by_cases hdir : boundaryWord M d = _z0 [n, n, n]
    · set M0 := rerootMap k0 M
      have hM0_K : IsKPatch [n, n, n] M0 := by
        refine ⟨_z69 k0 M hbase.1, ?_⟩
        change (PMap.toPMap M0).bdyWord ((face M ^ k0) M.root) = _z0 [n, n, n]
        have hout := _z52 k0 M
        have hbw : (PMap.toPMap M0).bdyWord d = (PMap.toPMap M).bdyWord d := by
          show (List.range (PMap.toPMap M0).outside.card).map _ = (List.range (PMap.toPMap M).outside.card).map _
          rw [hout]; rfl
        rw [hk0, hbw, PMap._z215, hdir]
      have hM0_rim : HasRimPent M0 := by
        rw [← PMap._z29]
        have hout := _z52 k0 M
        have hin : (PMap.toPMap M0).inside = (PMap.toPMap M).inside := by
          show (porbits (face M0)).erase (PMap.toPMap M0).outside = (porbits (face M)).erase (PMap.toPMap M).outside
          rw [hout]; rfl
        rcases hbase.2.2.1 with ⟨e, he, F, hF, h5, hfe⟩
        exact ⟨e, hout.symm ▸ he, F, hin.symm ▸ hF, h5, hfe⟩
      let x0 : MarkedRim3PentN n := ⟨Quotient.mk (_z9 [n, n, n]) ⟨M0, hM0_K⟩, hM0_rim⟩
      refine ⟨_z4 • x0, ?_, ?_⟩
      · apply heC_of_iso x0
        rcases Quotient.exact (Quotient.out_eq x0.1) with ⟨h, hf, ht, hr⟩
        refine ⟨h, hf, Or.inl ⟨ht, ?_⟩⟩
        have hhr : h x0.1.out.val.root = (face M ^ k0) M.root := hr
        rw [hhr]; exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
      · rw [hsymm_eq, ← _z191 hn hM0_K hM0_rim]
        have hout_eq : outside M0 = outside M := by
          rw [← PMap._z31, ← PMap._z31]; exact _z52 k0 M
        congr 1; ext s
        simp only [Set.mem_setOf_eq]
        exact exists_congr fun h => and_congr (by rw [hout_eq]) (forall_congr' fun i => by
          simp only [if_pos hdir]; dsimp only [M0, rerootMap]; rw [hk0]; rfl)
    · have hrev : boundaryWord M d = (_z0 [n, n, n]).reverse := by
        have h2 : boundaryWord M d = _z0 [n, n, n] ∨
            boundaryWord M d = (_z0 [n, n, n]).reverse := by
          rw [← _z76 n]; exact hd_spec.2
        exact h2.resolve_left hdir
      set M1 := rerootMap k0 M
      have hbase1 : (PMap.toPMap M1).IsBasePatch := _z69 k0 M hbase.1
      have hout1 : (PMap.toPMap M1).outside = (PMap.toPMap M).outside := _z52 k0 M
      have hbw1 : (PMap.toPMap M1).bdyWord M1.root = (_z0 [n, n, n]).reverse := by
        have hbw : (PMap.toPMap M1).bdyWord d = (PMap.toPMap M).bdyWord d := by
          show (List.range (PMap.toPMap M1).outside.card).map _ = (List.range (PMap.toPMap M).outside.card).map _
          rw [hout1]; rfl
        change (PMap.toPMap M1).bdyWord ((face M ^ k0) M.root) = _; rw [hk0, hbw, PMap._z215, hrev]
      set L := (_z0 [n, n, n]).length
      have hLval : L = 6 * n + 3 := by
        dsimp only [L]; rw [PMap._z10]; simp; omega
      have hLcard : (PMap.toPMap M1).outside.card = L := by
        simpa [PMap.bdyWord] using congrArg List.length hbw1
      set M0 := reflectMap (L - 2) M1
      have hM0_K : IsKPatch [n, n, n] M0 := by
        refine ⟨_z112 (L - 2) M1 hbase1, List.ext_getElem ?_ fun m hm1 hm2 => ?_⟩
        · simp only [PMap.bdyWord, List.length_map, List.length_range]
          rw [_z103 (L - 2) M1 hflip]; exact hLcard
        · simp only [PMap.bdyWord, List.getElem_map, List.getElem_range]
          have hmL : m < (PMap.toPMap M1).outside.card := by omega
          rw [_z85 (L - 2) M1 hbase1 m hmL]
          have hmod : (L - 2 + (PMap.toPMap M1).outside.card + 1 - m) % (PMap.toPMap M1).outside.card = L - 1 - m := by
            rw [hLcard, show L - 2 + L + 1 - m = (L - 1 - m) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hget := congrArg (fun l => l[L - 1 - m]?) hbw1
          have hlt_m1 : L - 1 - m < (PMap.toPMap M1).outside.card := by omega
          simp only [PMap.bdyWord, List.getElem?_map, List.getElem?_range hlt_m1, Option.map_some] at hget
          have hlt_rev : L - 1 - m < (_z0 [n, n, n]).reverse.length := by
            rw [List.length_reverse]; omega
          rw [List.getElem?_eq_getElem hlt_rev] at hget
          have hd1 := Option.some.inj hget
          change (PMap.toPMap M1).deg (((PMap.toPMap M1).face ^ (L - 1 - m)) M1.root) = _
          rw [hd1, List.getElem_reverse]; congr 1; omega
      have hM0_rim : HasRimPent M0 := by
        rw [← PMap._z29]
        apply _z141 (L - 2) M1 hbase1
        have hin : (PMap.toPMap M1).inside = (PMap.toPMap M).inside := by
          show (porbits (face M1)).erase (PMap.toPMap M1).outside = (porbits (face M)).erase (PMap.toPMap M).outside
          rw [hout1]; rfl
        rcases hbase.2.2.1 with ⟨e, he, F, hF, h5, hfe⟩
        exact ⟨e, hout1.symm ▸ he, F, hin.symm ▸ hF, h5, hfe⟩
      let x0 : MarkedRim3PentN n := ⟨Quotient.mk (_z9 [n, n, n]) ⟨M0, hM0_K⟩, hM0_rim⟩
      refine ⟨_z4 • x0, ?_, ?_⟩
      · apply heC_of_iso x0
        rcases Quotient.exact (Quotient.out_eq x0.1) with ⟨h, hf, ht, hr⟩
        refine ⟨h, hf, Or.inr ⟨fun z => by have := ht z; rw [reflectMap_turn] at this; exact this, ?_⟩⟩
        have hsc0 : (face M).SameCycle (M.flip M0.root) M.root := by
          change (face M).SameCycle (M.flip (M.flip ((face M ^ (L - 2)) ((face M ^ k0) M.root)))) M.root
          rw [hflip, ← Equiv.Perm.mul_apply, ← pow_add]
          exact (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl).symm
        rw [hr]; exact hsc0
      · rw [hsymm_eq, ← _z191 hn hM0_K hM0_rim]
        have hturn_set : ({M0.turn, M0.turn⁻¹} : Set (Equiv.Perm (Fin M.size))) = {M.turn, M.turn⁻¹} := by
          change ({M.turn⁻¹, (M.turn⁻¹)⁻¹} : Set _) = {M.turn, M.turn⁻¹}
          rw [inv_inv, Set.pair_comm]
        have hout_set : {z : Fin M.size | z ∈ outside M0 ∨ M0.flip z ∈ outside M0} =
            {z | z ∈ outside M ∨ M.flip z ∈ outside M} := by
          have hout_map := _z73 (L - 2) M1 hflip
          have hmem_iff : ∀ z, z ∈ outside M0 ↔ M.flip z ∈ outside M := fun z => by
            rw [← PMap._z31, ← PMap._z31, ← hout1, ← hout_map, Finset.mem_map]
            exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨u, hu, hfu⟩ => M.flip.injective hfu ▸ hu⟩
          ext z; simp only [Set.mem_setOf_eq, hmem_iff]
          exact ⟨fun h => h.elim Or.inr (fun hb => Or.inl (by change M.flip (M.flip z) ∈ outside M at hb; rwa [hflip] at hb)),
            fun h => h.elim (fun ha => Or.inr (by change M.flip (M.flip z) ∈ outside M; rwa [hflip])) Or.inl⟩
        have hcorn_eq : ∀ i : Fin 3,
            ({(face M ^ (L - 2 - (2 * n + 1) * i.val)) d,
              M.flip ((face M ^ (L - 2 - (2 * n + 1) * i.val)) d)} : Set (Fin M.size)) =
            {(face M0 ^ ((2 * n + 1) * i.val)) M0.root,
              M0.flip ((face M0 ^ ((2 * n + 1) * i.val)) M0.root)} := fun i => by
          have hhi : (2 * n + 1) * i.val ≤ L - 2 := by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega
          have hz_eq : (face M0 ^ ((2 * n + 1) * i.val)) M0.root =
              M.flip ((face M ^ (L - 2 - (2 * n + 1) * i.val)) d) := by
            apply M.flip.injective
            rw [_z67 (L - 2) _ M1 hflip, reflectMap_root, hflip, hflip]
            change ((face M)⁻¹ ^ ((2 * n + 1) * i.val)) ((face M ^ (L - 2)) ((face M ^ k0) M.root)) =
              (face M ^ (L - 2 - (2 * n + 1) * i.val)) d
            rw [hk0]
            conv_lhs => rw [← Nat.add_sub_of_le hhi]
            rw [pow_add, Equiv.Perm.mul_apply, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel,
              Equiv.Perm.one_apply]
          rw [hz_eq, reflectMap_flip (L - 2) M1, hflip, Set.pair_comm]
        congr 1; ext s
        simp only [Set.mem_setOf_eq]
        exact exists_congr fun h => and_congr (by rw [hturn_set, hout_set])
          (forall_congr' fun i => by simp only [if_neg hdir, hcorn_eq])
  have heq := orbit_sigma_fixedBy_equiv eC symm hstab g
  have heq2 := heq.trans (fixedRot3EquivFinH3 hNonempty hSubsingleton n hn g hg)
  exact (Nat.card_congr heq2).trans (Nat.card_fin n)
end NanoPatch
theorem OMA.solution : OMA.R_oeis_a197988_R1.H3 :=
  NanoPatch._z279 NanoPatch._z277 NanoPatch._z246
