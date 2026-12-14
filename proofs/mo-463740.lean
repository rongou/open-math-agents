import OMAStatements.S_mo_463740
import Mathlib.Tactic.Group

open OMA.S_mo_463740

namespace OMA.P_mo_463740

variable {X : ℕ → Type} {G : Type} [Group G]
variable {d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n}

set_option maxHeartbeats 4000000 in
theorem bar_delta : IsDeltaSet (X := fun n => Fin n → G) (@barFace G _) := by
  intro n i j hij g
  funext k
  simp only [barFace]
  split_ifs <;> first | omega | grind [Fin.ext_iff, mul_assoc]

set_option maxHeartbeats 4000000 in
theorem spine_map (hd : IsDeltaSet d) (c : X 1 → G) (hc : IsOneCocycle d c) :
    IsDeltaMap (Y := fun n => Fin n → G) d barFace (fun _ x k => c (spineEdge d x k)) := by
  intro n
  induction n with
  | zero => intro i x; funext k; exact Fin.elim0 k
  | succ n ih =>
    intro i x
    funext k
    change c (spineEdge d (d i x) k) = barFace i (fun t => c (spineEdge d x t)) k
    cases n with
    | zero =>
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hk]
      have h : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
      rcases h with h | h | h
      · rw [show i = ⟨0, by decide⟩ from Fin.ext h] <;> rfl
      · rw [show i = ⟨1, by decide⟩ from Fin.ext h]
        exact (hc x).symm
      · rw [show i = ⟨2, by decide⟩ from Fin.ext h] <;> rfl
    | succ n =>
      have ih' (j : Fin (n + 3)) (y : X (n + 2)) (l : Fin (n + 1)) :
          c (spineEdge d (d j y) l) =
            barFace j (fun t => c (spineEdge d y t)) l :=
        congrFun (ih j y) l
      by_cases hk : (k : ℕ) = 0
      · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [hk']
        by_cases h0 : (i : ℕ) = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi] <;> rfl
        by_cases hmax : (i : ℕ) = n + 3
        · have hi : i = ⟨n + 3, by omega⟩ := Fin.ext hmax
          rw [hi, barFace, dif_pos (show 1 < n + 3 by omega)] <;> rfl
        let j : Fin (n + 3) := ⟨i, by omega⟩
        have h := hd (n + 1) j ⟨n + 3, by omega⟩ (by change (i : ℕ) < n + 3; omega) x
        change d j (d ⟨n + 3, by omega⟩ x) = d ⟨n + 2, by omega⟩ (d i x) at h
        conv_lhs => rw [spineEdge, dif_pos rfl, ← h, ih']
        simp only [barFace, j, Fin.val_mk]
        by_cases h1 : (i : ℕ) = 1
        · simp only [dif_neg (show ¬ 1 < (i : ℕ) by omega), dif_pos h1.symm]
          have hz := hd (n + 1) ⟨0, by omega⟩ ⟨n + 3, by omega⟩ (by change 0 < n + 3; omega) x
          change d ⟨0, by omega⟩ (d ⟨n + 3, by omega⟩ x) =
            d ⟨n + 2, by omega⟩ (d ⟨0, by omega⟩ x) at hz
          exact congrArg₂ (· * ·) rfl (congrArg (fun y => c (spineEdge d y ⟨0, by omega⟩)) hz)
        · simp only [dif_pos (show 1 < (i : ℕ) by omega)] <;> rfl
      · by_cases h0 : (i : ℕ) = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi, barFace, dif_neg (show ¬ (k : ℕ) + 1 < 0 by omega),
            dif_neg (show ¬ (k : ℕ) + 1 = 0 by omega)]
          simp only [spineEdge, dif_neg hk, dif_neg (show (k : ℕ) + 1 ≠ 0 by omega),
            show (k : ℕ) + 1 - 1 = k by omega]
        let j : Fin (n + 3) := ⟨(i : ℕ) - 1, by omega⟩
        have h := hd (n + 1) ⟨0, by omega⟩ i (by change 0 < (i : ℕ); omega) x
        change d ⟨0, by omega⟩ (d i x) = d j (d ⟨0, by omega⟩ x) at h
        rw [spineEdge, dif_neg hk, h, ih']
        simp only [barFace, j, Fin.val_mk]
        split_ifs <;> try omega
        all_goals
          simp only [spineEdge, Fin.val_mk, dif_neg (show (k : ℕ) ≠ 0 from hk),
            dif_neg (show (k : ℕ) + 1 ≠ 0 by omega),
            show (k : ℕ) - 1 + 1 = k by omega, show (k : ℕ) + 1 - 1 = k by omega]

theorem map_eval {f : ∀ n, X n → Fin n → G} (hf : IsDeltaMap d barFace f)
    (n : ℕ) (x : X n) (k : Fin n) : f n x k = f 1 (spineEdge d x k) ⟨0, by omega⟩ := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases n with
    | zero => congr 1; exact Fin.ext (by omega)
    | succ n =>
      by_cases hk : (k : ℕ) = 0
      · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
        have hs : spineEdge d x ⟨0, by omega⟩ =
            spineEdge d (d ⟨n + 2, by omega⟩ x) ⟨0, by omega⟩ := rfl
        rw [hk', hs, ← ih]
        have h := congrFun (hf (n + 1) ⟨n + 2, by omega⟩ x) ⟨0, by omega⟩
        simp only [barFace] at h
        rw [dif_pos (by change 1 < n + 2; omega)] at h
        exact h.symm
      · rw [spineEdge, dif_neg hk, ← ih]
        have h := congrFun (hf (n + 1) ⟨0, by omega⟩ x) ⟨(k : ℕ) - 1, by omega⟩
        simp only [barFace] at h
        rw [dif_neg (by change ¬ (k : ℕ) - 1 + 1 < 0; omega),
          dif_neg (by change ¬ (k : ℕ) - 1 + 1 = 0; omega)] at h
        have he : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (n + 2)) = k :=
          Fin.ext (show (k : ℕ) - 1 + 1 = k by omega)
        rw [he] at h
        exact h.symm

theorem map_cocycle {f : ∀ n, X n → Fin n → G} (hf : IsDeltaMap d barFace f) :
    IsOneCocycle d (fun e => f 1 e ⟨0, by omega⟩) := by
  intro x
  have h0 := congrFun (hf 1 ⟨0, by omega⟩ x) ⟨0, by omega⟩
  have h1 := congrFun (hf 1 ⟨1, by omega⟩ x) ⟨0, by omega⟩
  have h2 := congrFun (hf 1 ⟨2, by omega⟩ x) ⟨0, by omega⟩
  change f 1 (d ⟨0, by omega⟩ x) ⟨0, by omega⟩ = f 2 x ⟨1, by omega⟩ at h0
  change f 1 (d ⟨1, by omega⟩ x) ⟨0, by omega⟩ = f 2 x ⟨0, by omega⟩ * f 2 x ⟨1, by omega⟩ at h1
  change f 1 (d ⟨2, by omega⟩ x) ⟨0, by omega⟩ = f 2 x ⟨0, by omega⟩ at h2
  exact (congrArg₂ (· * ·) h2 h0).trans h1.symm

def front (d : ∀ {n : ℕ}, Fin (n + 2) → X (n + 1) → X n) : ∀ {n}, X n → X 0
  | 0, x => x
  | n + 1, x => front d (d ⟨n + 1, by omega⟩ x)

theorem front_keep (hd : IsDeltaSet d) (n : ℕ) (i : Fin (n + 2))
    (hi : (i : ℕ) ≠ 0) (x : X (n + 1)) : front d (d i x) = front d x := by
  induction n with
  | zero =>
    have hi' : (i : ℕ) = 1 := by
      have hb : (i : ℕ) < 2 := i.isLt
      omega
    exact congrArg (fun j => front d (d j x)) (Fin.ext hi')
  | succ n ih =>
    by_cases h : (i : ℕ) = n + 2
    · have h' : i = ⟨n + 2, by omega⟩ := Fin.ext h
      exact congrArg (fun j => front d (d j x)) h'
    · let j : Fin (n + 2) := ⟨i, by omega⟩
      have e := hd n j ⟨n + 2, by omega⟩ (by dsimp [j]; omega) x
      change d j (d ⟨n + 2, by omega⟩ x) = d ⟨n + 1, by omega⟩ (d i x) at e
      simp only [front]
      rw [← e, ih j hi] <;> rfl

theorem front_edge (hd : IsDeltaSet d) (n : ℕ) (x : X (n + 1)) :
    d ⟨1, by omega⟩ (spineEdge d x ⟨0, by omega⟩) = front d x ∧
    d ⟨0, by omega⟩ (spineEdge d x ⟨0, by omega⟩) = front d (d ⟨0, by omega⟩ x) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e := hd n ⟨0, by omega⟩ ⟨n + 2, by omega⟩ (by change 0 < n + 2; omega) x
    change d ⟨0, by omega⟩ (d ⟨n + 2, by omega⟩ x) =
      d ⟨n + 1, by omega⟩ (d ⟨0, by omega⟩ x) at e
    simpa only [spineEdge, Fin.val_mk, dif_pos rfl, dif_pos True.intro, front, e] using
      ih (d ⟨n + 2, by omega⟩ x)

theorem bundle_delta (hd : IsDeltaSet d) (c : X 1 → G) (hc : IsOneCocycle d c) :
    IsDeltaSet (X := fun n => X n × G) (pullbackFace d c) := by
  intro n i j hij p
  obtain ⟨x, a⟩ := p
  have hbase := hd n i j hij x
  by_cases hi : (i : ℕ) = 0
  · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
    simp only [hi', Fin.val_mk] at hbase ⊢
    have h := congrFun (spine_map hd c hc (n + 1) j x) ⟨0, by omega⟩
    simp only [barFace, Fin.val_mk, Nat.zero_add] at h
    by_cases hj : (j : ℕ) = 1
    · rw [dif_neg (by omega), dif_pos hj.symm] at h
      simp only [pullbackFace, if_neg (show (j : ℕ) ≠ 0 by omega), Fin.val_mk,
        if_pos rfl, if_true, if_pos (show (j : ℕ) - 1 = 0 by omega), hbase, h, mul_assoc] <;> rfl
    · rw [dif_pos (by omega)] at h
      simp only [pullbackFace, if_neg (show (j : ℕ) ≠ 0 by omega), Fin.val_mk,
        if_pos rfl, if_true, if_neg (show (j : ℕ) - 1 ≠ 0 by omega), hbase, h]
  · simp only [pullbackFace, if_neg hi, if_neg (show (j : ℕ) ≠ 0 by omega), Fin.val_mk,
      if_neg (show (j : ℕ) - 1 ≠ 0 by omega), hbase, Prod.mk.injEq, and_true]

theorem gauge_map (hd : IsDeltaSet d) {c₁ c₂ : X 1 → G} (a : X 0 → G)
    (ha : ∀ e : X 1, c₁ e * a (d ⟨0, by omega⟩ e) = a (d ⟨1, by omega⟩ e) * c₂ e) :
    IsDeltaMap (X := fun n => X n × G) (Y := fun n => X n × G)
      (pullbackFace d c₁) (pullbackFace d c₂) (fun _ p => (p.1, p.2 * a (front d p.1))) := by
  intro n i p
  obtain ⟨x, g⟩ := p
  by_cases hi : (i : ℕ) = 0
  · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi']
    have h := ha (spineEdge d x ⟨0, by omega⟩)
    rw [(front_edge hd n x).1, (front_edge hd n x).2] at h
    simpa only [pullbackFace, Fin.val_mk, if_pos rfl, if_true, mul_assoc, Prod.mk.injEq, true_and]
      using congrArg (g * ·) h
  · simp only [pullbackFace, if_neg hi, front_keep hd n i hi x]

theorem gauge_iso (hd : IsDeltaSet d) (c₁ c₂ : X 1 → G) :
    AreCohomologous d c₁ c₂ ↔ ∃ F, IsPrincipalBundleIso d c₁ c₂ F := by
  constructor
  · rintro ⟨a, ha⟩
    have h (e : X 1) : c₁ e * a (d ⟨0, by omega⟩ e) = a (d ⟨1, by omega⟩ e) * c₂ e := by
      rw [ha]; group
    have h' (e : X 1) : c₂ e * (a (d ⟨0, by omega⟩ e))⁻¹ =
        (a (d ⟨1, by omega⟩ e))⁻¹ * c₁ e := by
      rw [ha]; group
    refine ⟨fun _ p => (p.1, p.2 * a (front d p.1)), gauge_map hd a h, ?_, ?_,
      fun _ p => (p.1, p.2 * (a (front d p.1))⁻¹), gauge_map hd (fun v => (a v)⁻¹) h', ?_, ?_, ?_, ?_⟩
    · intros; rfl
    · intros; simp only [mul_assoc]
    · intros; rfl
    · intros; simp only [mul_assoc]
    · rintro n ⟨x, g⟩; simp [mul_inv_cancel_right]
    · rintro n ⟨x, g⟩; simp [inv_mul_cancel_right]
  · rintro ⟨F, hm, hb, he, _⟩
    refine ⟨fun v => (F 0 (v, 1)).2, ?_⟩
    intro e
    have h0 := congrArg Prod.snd (hm 0 ⟨0, by omega⟩ (e, 1))
    have h1 := congrArg Prod.snd (hm 0 ⟨1, by omega⟩ (e, 1))
    simp only [pullbackFace, Fin.val_mk, if_pos rfl, spineEdge, hb] at h0
    change (F 0 (d ⟨0, by omega⟩ e, 1 * c₁ e)).2 = (F 1 (e, 1)).2 * c₂ e at h0
    change (F 0 (d ⟨1, by omega⟩ e, 1)).2 = (F 1 (e, 1)).2 at h1
    rw [one_mul, ← mul_one (c₁ e), he, ← h1] at h0
    change c₁ e * (F 0 (d ⟨0, by omega⟩ e, 1)).2 =
      (F 0 (d ⟨1, by omega⟩ e, 1)).2 * c₂ e at h0
    change c₂ e = ((F 0 (d ⟨1, by omega⟩ e, 1)).2)⁻¹ *
      c₁ e * (F 0 (d ⟨0, by omega⟩ e, 1)).2
    rw [mul_assoc, h0, inv_mul_cancel_left]

theorem gauge_cocycle (hd : IsDeltaSet d) {c₁ c₂ : X 1 → G}
    (hc : IsOneCocycle d c₁) (hg : AreCohomologous d c₁ c₂) : IsOneCocycle d c₂ := by
  obtain ⟨a, ha⟩ := hg
  intro x
  have h01 := hd 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) x
  have h02 := hd 0 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) x
  have h12 := hd 0 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) x
  change d ⟨0, by omega⟩ (d ⟨1, by omega⟩ x) = d ⟨0, by omega⟩ (d ⟨0, by omega⟩ x) at h01
  change d ⟨0, by omega⟩ (d ⟨2, by omega⟩ x) = d ⟨1, by omega⟩ (d ⟨0, by omega⟩ x) at h02
  change d ⟨1, by omega⟩ (d ⟨2, by omega⟩ x) = d ⟨1, by omega⟩ (d ⟨1, by omega⟩ x) at h12
  calc
    _ = (a (d ⟨1, by omega⟩ (d ⟨1, by omega⟩ x)))⁻¹ *
        (c₁ (d ⟨2, by omega⟩ x) * c₁ (d ⟨0, by omega⟩ x)) *
        a (d ⟨0, by omega⟩ (d ⟨1, by omega⟩ x)) := by simp only [ha, h01, h02, h12]; group
    _ = _ := by rw [hc x, ha]

end OMA.P_mo_463740

open OMA.P_mo_463740

theorem OMA.solution : type_of% @OMA.S_mo_463740.main := by
  intro X G inst d hd
  refine ⟨bar_delta, ?_, ?_, bundle_delta hd, fun c₁ c₂ _ _ => gauge_iso hd c₁ c₂, ?_, ?_⟩
  · intro c
    constructor
    · intro hc
      exact ⟨fun _ x k => c (spineEdge d x k), spine_map hd c hc, fun _ => rfl⟩
    · rintro ⟨f, hf, h⟩
      have he : (fun e => f 1 e ⟨0, by omega⟩) = c := funext h
      rw [← he]
      exact map_cocycle hf
  · intro f₁ f₂ h₁ h₂ he n x
    funext k
    rw [map_eval h₁, map_eval h₂, he]
  · exact fun _ _ => gauge_cocycle hd
  · intro v hv c₁ c₂ _ _
    rw [← gauge_iso hd c₁ c₂]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a v, fun e => by simpa only [hv (d ⟨1, by omega⟩ e) v, hv (d ⟨0, by omega⟩ e) v] using ha e⟩
    · rintro ⟨g, hg⟩
      exact ⟨fun _ => g, hg⟩
