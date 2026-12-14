import OMAStatements.S_mo_140732
import Mathlib

-- Problem: mo-140732
-- Upstream: https://mathoverflow.net/questions/140732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_140732
open OMA.S_mo_140732 Cardinal

theorem mem_rl (v x : SurrealSeries) : x ∈ realLine v ↔ ∃ r : ℝ, x = r • v := Iff.rfl

def tw (ψ : ℝ →+ ℝ) (r : ℝ) : SurrealSeries := fun n => if n = 0 then r else if n = 1 then ψ r else 0

theorem mem_tw (ψ : ℝ →+ ℝ) (x : SurrealSeries) : x ∈ twistedArch ψ ↔ ∃ r : ℝ, x = tw ψ r := Iff.rfl

theorem noLe (a b : SurrealSeries) (m : ℕ) (ha0 : ∀ i < m, a i = 0) (ham : 0 < a m)
    (hb : ∀ i ≤ m, b i = 0) : ¬ LexLe a b := by
  rintro (h | ⟨n, hn1, hn2⟩)
  · subst h; have := hb m le_rfl; linarith
  · rcases lt_trichotomy n m with h | h | h
    · rw [ha0 n h, hb n h.le] at hn2; exact lt_irrefl _ hn2
    · subst h; rw [hb n le_rfl] at hn2; linarith
    · have := hn1 m h; rw [hb m le_rfl] at this; linarith

theorem notArch (K : AddSubgroup SurrealSeries) (x y : SurrealSeries) (hx : x ∈ K) (hy : y ∈ K)
    (hxpos : LexLt 0 x) (m : ℕ) (hx0 : ∀ i ≤ m, x i = 0) (hy0 : ∀ i < m, y i = 0) (hym : 0 < y m) :
    ¬ IsArchimedeanSubgroup K := by
  intro h
  obtain ⟨n, hn⟩ := h x hx y hy hxpos
  exact noLe y (n • x) m hy0 hym (fun i hi => by simp [hx0 i hi]) hn

theorem lead (w : SurrealSeries) (hw : w ≠ 0) : ∃ m, (∀ i < m, w i = 0) ∧ w m ≠ 0 := by
  have hex : ∃ n, w n ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  refine ⟨Nat.find hex, fun i hi => ?_, Nat.find_spec hex⟩
  have := Nat.find_min hex hi
  push Not at this; exact this

theorem signed (K : AddSubgroup SurrealSeries) (u : SurrealSeries) (hu : u ∈ K) (m : ℕ)
    (h0 : ∀ i < m, u i = 0) (hm : u m ≠ 0) :
    ∃ u' ∈ K, (∀ i < m, u' i = 0) ∧ 0 < u' m ∧ LexLt 0 u' ∧ (∀ i, u' i = 0 ↔ u i = 0) := by
  rcases lt_or_gt_of_ne hm with h | h
  · refine ⟨-u, K.neg_mem hu, fun i hi => by simp [h0 i hi], by simp; linarith,
      ⟨m, fun k hk => by simp [h0 k hk], by simp; linarith⟩, fun i => by simp⟩
  · exact ⟨u, hu, h0, h, ⟨m, fun k hk => by simp [h0 k hk], h⟩, fun i => Iff.rfl⟩

theorem rl_maxArch (v : SurrealSeries) (hv : v ≠ 0) : IsMaxArchimedean (realLine v) := by
  obtain ⟨k, hk0, hkv⟩ := lead v hv
  have hvK : v ∈ realLine v := ⟨1, by simp⟩
  refine ⟨?_, fun K hK hle => le_antisymm ?_ hle⟩
  · rintro x ⟨r, rfl⟩ y ⟨s, rfl⟩ ⟨j, hj1, hj2⟩
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hj1 hj2
    have hr : r ≠ 0 := by rintro rfl; simp at hj2
    have hjk : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · rw [hk0 j h, mul_zero] at hj2; exact absurd hj2 (lt_irrefl 0)
      · exact h
      · have := hj1 k h
        exact absurd (mul_eq_zero.mp this.symm) (by push Not; exact ⟨hr, hkv⟩)
    subst hjk
    obtain ⟨n, hn⟩ := exists_nat_gt (s * v j / (r * v j))
    refine ⟨n, Or.inr ⟨j, fun i hi => by simp [hk0 i hi], ?_⟩⟩
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    rw [div_lt_iff₀ hj2] at hn
    linarith
  · intro z hz
    set a := z k / v k
    have hw : z - a • v ∈ K := K.sub_mem hz (hle ⟨a, rfl⟩)
    have hwk : (z - a • v) k = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a]; field_simp; ring
    by_cases h0 : z - a • v = 0
    · exact ⟨a, sub_eq_zero.mp h0⟩
    exfalso
    obtain ⟨m, hm0, hmw⟩ := lead _ h0
    obtain ⟨P, hP, hP0, hPm, hPpos, hPz⟩ := signed K _ hw m hm0 hmw
    obtain ⟨Q, hQ, hQ0, hQm, hQpos, hQz⟩ := signed K v (hle hvK) k hk0 hkv
    rcases lt_trichotomy m k with h | h | h
    · exact notArch K Q P hQ hP hQpos m (fun i hi => hQ0 i (by omega)) hP0 hPm hK
    · subst h; exact hmw hwk
    · exact notArch K P Q hP hQ hPpos k (fun i hi => hP0 i (by omega)) hQ0 hQm hK

theorem tw_add (ψ : ℝ →+ ℝ) (r s : ℝ) : tw ψ (r + s) = tw ψ r + tw ψ s := by
  funext n; simp only [tw, Pi.add_apply]; split_ifs <;> simp

theorem tw_maxArch (ψ : ℝ →+ ℝ) : IsMaxArchimedean (twistedArch ψ) := by
  refine ⟨?_, fun K hK hle => le_antisymm ?_ hle⟩
  · rintro x ⟨r, rfl⟩ y ⟨s, rfl⟩ ⟨j, hj1, hj2⟩
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simpa using hj2
      · have h0 := hj1 0 h
        simp at h0
        exfalso
        rw [← h0] at hj2
        simp at hj2
    obtain ⟨n, hn⟩ := exists_nat_gt (s / r)
    refine ⟨n, Or.inr ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩⟩
    simp only [nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [div_lt_iff₀ hr] at hn
    simpa using hn
  · intro z hz
    have hw : z - tw ψ (z 0) ∈ K := K.sub_mem hz (hle ⟨z 0, rfl⟩)
    have hw0 : (z - tw ψ (z 0)) 0 = 0 := by simp [tw]
    by_cases h0 : z - tw ψ (z 0) = 0
    · exact ⟨z 0, sub_eq_zero.mp h0⟩
    exfalso
    obtain ⟨m, hm0, hmw⟩ := lead _ h0
    have hm1 : m ≠ 0 := by rintro rfl; exact hmw hw0
    obtain ⟨P, hP, hP0, hPm, hPpos, hPz⟩ := signed K _ hw m hm0 hmw
    exact notArch K P (tw ψ 1) hP (hle ⟨1, rfl⟩) hPpos 0
      (fun i hi => hP0 i (by omega)) (fun i hi => absurd hi (Nat.not_lt_zero _))
      (by simp [tw]) hK

theorem inj_tw : Function.Injective twistedArch := by
  intro ψ1 ψ2 h
  ext r
  have hm : tw ψ1 r ∈ twistedArch ψ2 := h ▸ (⟨r, rfl⟩ : tw ψ1 r ∈ twistedArch ψ1)
  obtain ⟨s, hs⟩ := hm
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  simp [tw] at h0 h1
  rw [h1, h0]

noncomputable def rlEquiv (v : SurrealSeries) (hv : v ≠ 0) : realLine v ≃+ ℝ :=
  (AddEquiv.ofBijective
    ({ toFun := fun r => ⟨r • v, r, rfl⟩
       map_zero' := Subtype.ext (by simp)
       map_add' := fun r s => Subtype.ext (by simp [add_smul]) } : ℝ →+ realLine v)
    ⟨fun r s h => smul_left_injective ℝ hv (congrArg Subtype.val h),
     by rintro ⟨x, r, rfl⟩; exact ⟨r, rfl⟩⟩).symm

noncomputable def twEquiv (ψ : ℝ →+ ℝ) : twistedArch ψ ≃+ ℝ :=
  (AddEquiv.ofBijective
    ({ toFun := fun r => ⟨tw ψ r, r, rfl⟩
       map_zero' := Subtype.ext (by funext n; simp [tw])
       map_add' := fun r s => Subtype.ext (tw_add ψ r s) } : ℝ →+ twistedArch ψ)
    ⟨fun r s h => by
      have := congrFun (congrArg Subtype.val h) 0
      simpa [tw] using this,
     by rintro ⟨x, r, rfl⟩; exact ⟨r, rfl⟩⟩).symm

theorem card_fun : #SurrealSeries = 𝔠 := by
  rw [mk_arrow]; simp [mk_real, continuum_power_aleph0]

theorem equiv_of_card (X : Type) [AddCommGroup X] [Module ℚ X] (h : #X = 𝔠) :
    Nonempty (X ≃+ SurrealSeries) := by
  have h1 : Module.rank ℚ X = #X :=
    Module.Free.rank_eq_mk_of_infinite_lt ℚ X (by simp [h, aleph0_lt_continuum])
  have h2 : Module.rank ℚ SurrealSeries = #SurrealSeries :=
    Module.Free.rank_eq_mk_of_infinite_lt ℚ SurrealSeries (by rw [card_fun]; simp [aleph0_lt_continuum])
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq (R := ℚ) (M := X) (M₁ := SurrealSeries)
    (by rw [h1, h2, h, card_fun])
  exact ⟨e.toAddEquiv⟩

theorem no_equiv (X : Type) [AddCommGroup X] (h : 𝔠 < #X) : IsEmpty (X ≃+ SurrealSeries) :=
  ⟨fun e => by
    have := mk_congr e.toEquiv
    rw [this, card_fun] at h
    exact lt_irrefl _ h⟩

theorem card_RLS_le : #RealLineSubgroup ≤ 𝔠 := by
  have hs : Function.Surjective (fun v : {v : SurrealSeries // v ≠ 0} =>
      (⟨realLine v.1, v.1, v.2, rfl⟩ : RealLineSubgroup)) := by
    rintro ⟨H, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
  calc #RealLineSubgroup ≤ #{v : SurrealSeries // v ≠ 0} := mk_le_of_surjective hs
    _ ≤ #SurrealSeries := mk_subtype_le _
    _ = 𝔠 := card_fun

theorem card_RLS_ge : 𝔠 ≤ #RealLineSubgroup := by
  let vt : ℝ → SurrealSeries := fun t n => if n = 0 then 1 else if n = 1 then t else 0
  have hne : ∀ t, vt t ≠ 0 := fun t h => by
    have := congrFun h 0; simp [vt] at this
  have inj : Function.Injective (fun t : ℝ => (⟨realLine (vt t), vt t, hne t, rfl⟩ : RealLineSubgroup)) := by
    intro t s h
    have hH := congrArg Subtype.val h
    simp only at hH
    have hm : vt t ∈ realLine (vt s) := hH ▸ (⟨1, by simp⟩ : vt t ∈ realLine (vt t))
    obtain ⟨r, hr⟩ := hm
    have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    simp [vt] at h0 h1
    rw [h1, ← h0, one_mul]
  rw [← mk_real]
  exact mk_le_of_injective inj

theorem card_addHom : 𝔠 < #(ℝ →+ ℝ) := by
  let b := Module.Free.chooseBasis ℚ ℝ
  have hι : #(Module.Free.ChooseBasisIndex ℚ ℝ) = 𝔠 := by
    rw [← Module.Free.rank_eq_card_chooseBasisIndex,
      Module.Free.rank_eq_mk_of_infinite_lt ℚ ℝ (by simp [mk_real, aleph0_lt_continuum]), mk_real]
  have inj : Function.Injective (fun f : Module.Free.ChooseBasisIndex ℚ ℝ → Bool =>
      (b.constr ℚ (fun i => if f i then (1 : ℝ) else 0)).toAddMonoidHom) := by
    intro f g h
    funext i
    have := DFunLike.congr_fun h (b i)
    simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis] at this
    cases hf : f i <;> cases hg : g i <;> simp_all
  calc 𝔠 < 2 ^ 𝔠 := cantor 𝔠
    _ = #(Module.Free.ChooseBasisIndex ℚ ℝ → Bool) := by rw [mk_arrow]; simp [hι]
    _ ≤ #(ℝ →+ ℝ) := mk_le_of_injective inj

theorem card_MA : 𝔠 < #MaxArchSubgroup :=
  lt_of_lt_of_le card_addHom
    (mk_le_of_injective (f := fun ψ => (⟨twistedArch ψ, tw_maxArch ψ⟩ : MaxArchSubgroup))
      (fun _ _ h => inj_tw (congrArg Subtype.val h)))

end OMA.Aux_mo_140732

theorem OMA.solution : type_of% @OMA.S_mo_140732.main := by
  open OMA.S_mo_140732 OMA.Aux_mo_140732 Cardinal in
  have hne : Nonempty RealLineSubgroup := ⟨⟨realLine 1, 1, one_ne_zero, rfl⟩⟩
  refine ⟨fun v hv => ⟨rl_maxArch v hv, ⟨rlEquiv v hv⟩⟩, fun ψ => ⟨tw_maxArch ψ, ⟨twEquiv ψ⟩⟩,
    inj_tw, ?_, equiv_of_card _ ?_, equiv_of_card _ ?_, no_equiv _ ?_, no_equiv _ ?_,
    no_equiv _ ?_⟩
  · refine ⟨fun _ => 1, fun f h => ?_⟩
    have hn : f.support.sup id + 1 ∉ f.support := fun hm => by
      have := Finset.le_sup (f := id) hm
      simp only [id] at this
      omega
    have := congrFun h (f.support.sup id + 1)
    rw [Finsupp.notMem_support_iff.mp hn] at this
    norm_num at this
  · rw [mk_finsupp_lift_of_infinite']; simp [mk_real, aleph0_le_continuum]
  · rw [mk_finsupp_lift_of_infinite']; simp [mk_real, card_RLS_le]
  · exact lt_of_lt_of_le card_MA
      (mk_le_of_injective (Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0)))
  · have inj : Function.Injective (fun (f : RealLineSubgroup → Bool) (x : RealLineSubgroup) =>
        if f x then (1 : ℝ) else 0) := by
      intro f g h
      funext x
      have := congrFun h x
      cases hf : f x <;> cases hg : g x <;> simp_all
    calc 𝔠 < 2 ^ 𝔠 := cantor 𝔠
      _ ≤ 2 ^ #RealLineSubgroup := power_le_power_left two_ne_zero card_RLS_ge
      _ = #(RealLineSubgroup → Bool) := by rw [mk_arrow]; simp
      _ ≤ #(RealLineSubgroup → ℝ) := mk_le_of_injective inj
  · classical
    have inj : Function.Injective (fun (m : MaxArchSubgroup) (m' : MaxArchSubgroup) =>
        if m' = m then (1 : ℝ) else 0) := by
      intro a b h
      have := congrFun h a
      by_contra hab
      simp at this
      exact hab this
    exact lt_of_lt_of_le card_MA (mk_le_of_injective inj)
