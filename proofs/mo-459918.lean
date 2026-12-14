import OMAStatements.S_mo_459918
import Mathlib

/-!
Disproof for mo-459918. Counterexample with p = 2: let M be the group of integer sequences,
S the subgroup of sequences c with 2^n | c n for all n and 2^(n+1) | c n for almost all n,
and G the 2-power torsion subgroup of M / S. (G is C / B[2], where C is the torsion subgroup of
the product of the groups Z/2^(n+1) and B is the direct sum.) The classes of the sequences
with 2^n | c n for all n form G_omega, they are killed by 2, and there are continuum many of
them; modulo G_omega the socle of G is countable.
-/

namespace OMA.P459918

open Cardinal OMA.S_mo_459918

abbrev M : Type := ℕ → ℤ

def S : AddSubgroup M where
  carrier := {c | (∀ n, (2 : ℤ) ^ n ∣ c n) ∧ ∃ N, ∀ n, N ≤ n → (2 : ℤ) ^ (n + 1) ∣ c n}
  zero_mem' := ⟨fun n => by simp, 0, fun n _ => by simp⟩
  add_mem' := by
    rintro a b ⟨ha, Na, ha'⟩ ⟨hb, Nb, hb'⟩
    exact ⟨fun n => dvd_add (ha n) (hb n), max Na Nb, fun n hn =>
      dvd_add (ha' n (le_of_max_le_left hn)) (hb' n (le_of_max_le_right hn))⟩
  neg_mem' := by
    rintro a ⟨ha, Na, ha'⟩
    exact ⟨fun n => (dvd_neg.mpr (ha n)), Na, fun n hn => dvd_neg.mpr (ha' n hn)⟩

theorem mem_S (c : M) :
    c ∈ S ↔ (∀ n, (2 : ℤ) ^ n ∣ c n) ∧ ∃ N, ∀ n, N ≤ n → (2 : ℤ) ^ (n + 1) ∣ c n := Iff.rfl

abbrev Q : Type := M ⧸ S

def mkQ (c : M) : Q := QuotientAddGroup.mk c

theorem mkQ_eq_zero (c : M) : mkQ c = 0 ↔ c ∈ S := QuotientAddGroup.eq_zero_iff c

theorem mkQ_nsmul (k : ℕ) (c : M) : mkQ (k • c) = k • mkQ c := rfl

theorem mkQ_sub (a b : M) : mkQ (a - b) = mkQ a - mkQ b := rfl

theorem mkQ_surj (x : Q) : ∃ c, mkQ c = x := QuotientAddGroup.mk_surjective x

def T : AddSubgroup Q where
  carrier := {x | ∃ k : ℕ, (2 : ℕ) ^ k • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have h1 : (2 : ℕ) ^ (k + l) • x = 0 := by rw [pow_add, mul_comm, mul_smul, hk, smul_zero]
    have h2 : (2 : ℕ) ^ (k + l) • y = 0 := by rw [pow_add, mul_smul, hl, smul_zero]
    rw [nsmul_add, h1, h2, add_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by simp [hk]⟩

abbrev G : Type := ↥T

/-- Sequences whose classes form `G_omega`. -/
def InA (c : M) : Prop := ∀ n, (2 : ℤ) ^ n ∣ c n

theorem smul_apply' (k : ℕ) (c : M) (m : ℕ) : (k • c) m = (k : ℤ) * c m := by
  simp

/-- Classes of sequences in `InA` are divisible by every power of 2 inside `G`. -/
theorem inA_pow {c : M} (hc : InA c) (n : ℕ) : ∃ y : G, (((2 : ℕ) ^ n • y : G) : Q) = mkQ c := by
  classical
  let c' : M := fun m => if n ≤ m then c m / 2 ^ n else 0
  have e1 : ∀ m, n ≤ m → (2 : ℤ) ^ n * c' m = c m := by
    intro m hm
    have hd : (2 : ℤ) ^ n ∣ c m := dvd_trans (pow_dvd_pow 2 hm) (hc m)
    simp only [c', if_pos hm]
    exact Int.mul_ediv_cancel' hd
  have e2 : ∀ m, ¬ n ≤ m → c' m = 0 := by
    intro m hm
    simp only [c', if_neg hm]
  have hT : mkQ c' ∈ T := by
    refine ⟨n + 1, ?_⟩
    rw [← mkQ_nsmul, mkQ_eq_zero, mem_S]
    have key : ∀ m, (2 : ℤ) ^ (m + 1) ∣ ((2 : ℕ) ^ (n + 1) • c') m := by
      intro m
      rw [smul_apply']
      by_cases hm : n ≤ m
      · have : ((2 ^ (n + 1) : ℕ) : ℤ) * c' m = 2 * c m := by
          rw [← e1 m hm]; push_cast; ring
        rw [this, pow_succ, mul_comm]
        exact mul_dvd_mul_left 2 (hc m)
      · rw [e2 m hm, mul_zero]; exact dvd_zero _
    exact ⟨fun m => dvd_trans (pow_dvd_pow 2 (Nat.le_succ m)) (key m), 0, fun m _ => key m⟩
  refine ⟨⟨mkQ c', hT⟩, ?_⟩
  have : (((2 : ℕ) ^ n • (⟨mkQ c', hT⟩ : G) : G) : Q) = mkQ ((2 : ℕ) ^ n • c') := rfl
  rw [this, ← sub_eq_zero, ← mkQ_sub, mkQ_eq_zero, mem_S]
  have key : ∀ m, n ≤ m → ((2 : ℕ) ^ n • c' - c) m = 0 := by
    intro m hm
    rw [Pi.sub_apply, smul_apply', ← e1 m hm]; push_cast; ring
  refine ⟨fun m => ?_, n, fun m hm => ?_⟩
  · by_cases hm : n ≤ m
    · rw [key m hm]; exact dvd_zero _
    · rw [Pi.sub_apply, smul_apply', e2 m hm, mul_zero, zero_sub]
      exact dvd_neg.mpr (hc m)
  · rw [key m hm]; exact dvd_zero _

/-- The class of a sequence in `InA` is killed by 2. -/
theorem inA_two {c : M} (hc : InA c) : (2 : ℕ) • mkQ c = 0 := by
  rw [← mkQ_nsmul, mkQ_eq_zero, mem_S]
  have key : ∀ m, (2 : ℤ) ^ (m + 1) ∣ ((2 : ℕ) • c) m := by
    intro m
    rw [smul_apply', pow_succ, mul_comm]
    exact mul_dvd_mul_left 2 (hc m)
  exact ⟨fun m => dvd_trans (pow_dvd_pow 2 (Nat.le_succ m)) (key m), 0, fun m _ => key m⟩

theorem mem_powSub (x : G) (n : ℕ) : x ∈ powSub 2 G n ↔ ∃ y : G, (2 : ℕ) ^ n • y = x := by
  simp [powSub, AddMonoidHom.mem_range]

theorem mem_socle (x : G) : x ∈ socle 2 G ↔ (2 : ℕ) • x = 0 := by
  simp [socle, AddMonoidHom.mem_ker]

theorem mem_omegaSub (x : G) : x ∈ omegaSub 2 G ↔ ∀ n, x ∈ powSub 2 G n := by
  simp [omegaSub, AddSubgroup.mem_iInf]

/-- Every representative of an element of `G_omega` lies in `InA`. -/
theorem omega_inA {x : G} (hx : x ∈ omegaSub 2 G) {c : M} (hc : (x : Q) = mkQ c) : InA c := by
  intro n
  obtain ⟨y, hy⟩ := (mem_powSub x n).mp ((mem_omegaSub x).mp hx n)
  obtain ⟨c', hc'⟩ := mkQ_surj (y : Q)
  have h1 : mkQ (c - (2 : ℕ) ^ n • c') = 0 := by
    rw [mkQ_sub, mkQ_nsmul, hc', ← hc, ← hy]; simp
  rw [mkQ_eq_zero, mem_S] at h1
  have h2 := h1.1 n
  rw [Pi.sub_apply, smul_apply'] at h2
  have h3 : (2 : ℤ) ^ n ∣ ((2 ^ n : ℕ) : ℤ) * c' n := by
    push_cast; exact dvd_mul_right _ _
  have h4 := dvd_add h2 h3
  simpa using h4

theorem omega_two {x : G} (hx : x ∈ omegaSub 2 G) : (2 : ℕ) • x = 0 := by
  obtain ⟨c, hc⟩ := mkQ_surj (x : Q)
  apply Subtype.ext
  have := inA_two (omega_inA hx hc.symm)
  rw [hc] at this
  simpa using this

/-- The element of `G` given by a sequence in `InA`, and its properties. -/
theorem inA_elem {c : M} (hc : InA c) :
    ∃ y : G, (y : Q) = mkQ c ∧ y ∈ socle 2 G ∧ y ∈ omegaSub 2 G ∧ ∀ n, y ∈ powSub 2 G n := by
  obtain ⟨y, hy⟩ := inA_pow hc 0
  have hy' : (y : Q) = mkQ c := by simpa using hy
  have hpow : ∀ n, y ∈ powSub 2 G n := by
    intro n
    obtain ⟨z, hz⟩ := inA_pow hc n
    exact (mem_powSub y n).mpr ⟨z, Subtype.ext (by rw [hz, hy'])⟩
  refine ⟨y, hy', ?_, (mem_omegaSub y).mpr hpow, hpow⟩
  rw [mem_socle]
  apply Subtype.ext
  have := inA_two hc
  rw [← hy'] at this
  simpa using this

theorem primary : IsPrimary 2 G := by
  rintro ⟨x, k, hk⟩
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

theorem reduced : IsReduced G := by
  intro D hD
  have hom : ∀ y ∈ D, y ∈ omegaSub 2 G := by
    intro y hy
    rw [mem_omegaSub]
    intro n
    obtain ⟨z, _, hz⟩ := hD (2 ^ n) (by positivity) y hy
    exact (mem_powSub y n).mpr ⟨z, hz⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨z, hzD, hz⟩ := hD 2 (by norm_num) x hx
  rw [AddSubgroup.mem_bot, ← hz]
  exact omega_two (hom z hzD)

/-- The layers are killed by 2, so passing to `ModN _ 2` changes nothing. -/
theorem layer_two (H K : AddSubgroup G) (x : Layer 2 G H K) : (2 : ℕ) • x = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hz : (2 : ℕ) • (z : G) = 0 := (mem_socle _).mp z.2.1
  have hz' : (2 : ℕ) • z = 0 := Subtype.ext (by simpa using hz)
  rw [← QuotientAddGroup.mk_nsmul, hz', QuotientAddGroup.mk_zero]

def modMk (H K : AddSubgroup G) (x : Layer 2 G H K) : ModN (Layer 2 G H K) 2 :=
  QuotientAddGroup.mk x

theorem modMk_surj (H K : AddSubgroup G) : Function.Surjective (modMk H K) :=
  QuotientAddGroup.mk_surjective

theorem modMk_inj (H K : AddSubgroup G) : Function.Injective (modMk H K) := by
  intro a b hab
  have h := QuotientAddGroup.eq.mp hab
  obtain ⟨w, hw⟩ := h
  have hw' : (2 : ℤ) • w = -a + b := by simpa using hw
  have h0 : (2 : ℤ) • w = 0 := by
    have h00 : ((2 : ℕ) : ℤ) • w = 0 := (natCast_zsmul w 2).trans (layer_two H K w)
    exact_mod_cast h00
  rw [h0] at hw'
  have : b = a := by
    have := congrArg (fun t => a + t) hw'
    simpa using this.symm
  exact this.symm

theorem countable_of_rank_le {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (h : Module.rank (ZMod 2) V ≤ ℵ₀) : Countable V := by
  let b := Module.Basis.ofVectorSpace (ZMod 2) V
  have hι : Countable (Module.Basis.ofVectorSpaceIndex (ZMod 2) V) := by
    rw [← Cardinal.mk_le_aleph0_iff, b.mk_eq_rank'']
    exact h
  exact b.repr.injective.countable

/-- The finite layers are countable. -/
theorem fin_countable (n : ℕ) :
    Countable (Layer 2 G (powSub 2 G n) (powSub 2 G (n + 1))) := by
  classical
  let H := powSub 2 G n
  let K := powSub 2 G (n + 1)
  let g : (ℕ →₀ ℤ) → Layer 2 G H K := fun f =>
    if h : ∃ z : ↥(socle 2 G ⊓ H), ((z : G) : Q) = mkQ ⇑f then QuotientAddGroup.mk h.choose else 0
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨c, hc⟩ := mkQ_surj ((z : G) : Q)
    have hz2 : (2 : ℕ) • (z : G) = 0 := (mem_socle _).mp z.2.1
    have hS : (2 : ℕ) • c ∈ S := by
      rw [← mkQ_eq_zero, mkQ_nsmul, hc]
      have := congrArg (fun t : G => (t : Q)) hz2
      simpa using this
    obtain ⟨N, hN⟩ := ((mem_S _).mp hS).2
    have hN' : ∀ m, N ≤ m → (2 : ℤ) ^ m ∣ c m := by
      intro m hm
      have h1 := hN m hm
      rw [smul_apply', pow_succ, mul_comm] at h1
      exact (mul_dvd_mul_iff_left (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)).mp h1
    let f : ℕ →₀ ℤ := Finsupp.onFinset (Finset.range N) (fun m => if m < N then c m else 0)
      (fun m hm => by
        by_contra hcon
        rw [Finset.mem_range] at hcon
        exact hm (if_neg hcon))
    have hf : ∀ m, f m = if m < N then c m else 0 := fun m => rfl
    have hA : InA (c - ⇑f) := by
      intro m
      rw [Pi.sub_apply, hf]
      by_cases hm : m < N
      · rw [if_pos hm, sub_self]; exact dvd_zero _
      · rw [if_neg hm, sub_zero]; exact hN' m (not_lt.mp hm)
    obtain ⟨y, hy, hys, -, hyp⟩ := inA_elem hA
    have hyH : y ∈ socle 2 G ⊓ H := ⟨hys, hyp n⟩
    have hyK : y ∈ socle 2 G ⊓ K := ⟨hys, hyp (n + 1)⟩
    let z' : ↥(socle 2 G ⊓ H) := z - ⟨y, hyH⟩
    have hz' : ((z' : G) : Q) = mkQ ⇑f := by
      have : ((z' : G) : Q) = ((z : G) : Q) - (y : Q) := rfl
      rw [this, hy, ← hc, ← mkQ_sub]; congr 1; abel
    have hex : ∃ w : ↥(socle 2 G ⊓ H), ((w : G) : Q) = mkQ ⇑f := ⟨z', hz'⟩
    refine ⟨f, ?_⟩
    have hw : hex.choose = z' := by
      apply Subtype.ext; apply Subtype.ext
      rw [hex.choose_spec, hz']
    simp only [g, dif_pos hex, hw]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have : ((-z' + z : ↥(socle 2 G ⊓ H)) : G) = y := by
      simp [z']
    rw [this]
    exact hyK
  exact hg.countable

/-- A sequence in `InA` for every set of naturals; distinct sets give distinct classes. -/
noncomputable def cS (s : Set ℕ) : M := by
  classical
  exact fun m => if (Nat.unpair m).1 ∈ s then (2 : ℤ) ^ m else 0

theorem cS_inA (s : Set ℕ) : InA (cS s) := by
  classical
  intro m
  simp only [cS]
  split_ifs
  · exact dvd_refl _
  · exact dvd_zero _

theorem cS_inj {s t : Set ℕ} (h : cS s - cS t ∈ S) : s = t := by
  classical
  obtain ⟨N, hN⟩ := ((mem_S _).mp h).2
  have key : ∀ m : ℕ, ¬ (2 : ℤ) ^ (m + 1) ∣ 2 ^ m := by
    intro m hm
    rw [pow_succ] at hm
    have h1 : (2 : ℤ) ^ m * 2 ∣ 2 ^ m * 1 := by simpa using hm
    have h2 := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ m ≠ 0)).mp h1
    norm_num at h2
  ext j
  have hm := hN (Nat.pair j N) (Nat.right_le_pair j N)
  rw [Pi.sub_apply] at hm
  simp only [cS, Nat.unpair_pair] at hm
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t
  · exact iff_of_true hs ht
  · rw [if_pos hs, if_neg ht, sub_zero] at hm
    exact absurd hm (key _)
  · rw [if_neg hs, if_pos ht, zero_sub] at hm
    exact absurd (dvd_neg.mp hm) (key _)
  · exact iff_of_false hs ht

theorem omega_uncountable :
    ¬ Countable (Layer 2 G (omegaSub 2 G) (omegaSuccSub 2 G)) := by
  intro hcount
  choose y hy hys hyo _ using fun s : Set ℕ => inA_elem (cS_inA s)
  let φ : Set ℕ → Layer 2 G (omegaSub 2 G) (omegaSuccSub 2 G) := fun s =>
    QuotientAddGroup.mk ⟨y s, hys s, hyo s⟩
  have hφ : Function.Injective φ := by
    intro s t hst
    have h1 := QuotientAddGroup.eq.mp hst
    rw [AddSubgroup.mem_addSubgroupOf] at h1
    have h2 : -(y s) + y t ∈ omegaSuccSub 2 G := by
      have := h1.2
      simpa using this
    obtain ⟨w, hw, hw2⟩ := h2
    have hw3 : (2 : ℕ) • w = -(y s) + y t := by simpa using hw2
    rw [omega_two hw] at hw3
    have h3 : y s = y t := by
      have := congrArg (fun u => y s + u) hw3
      simpa using this
    apply cS_inj
    rw [← mkQ_eq_zero, mkQ_sub, ← hy s, ← hy t, h3, sub_self]
  obtain ⟨e, he⟩ := hcount
  exact Function.cantor_injective (e ∘ φ) (he.comp hφ)

end OMA.P459918

open OMA.P459918 OMA.S_mo_459918 Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459918.main) := by
  intro h
  have hfin : ∀ n : ℕ, ulmFin 2 G n ≤ ℵ₀ := by
    intro n
    have hc := fin_countable n
    have hc' : Countable (ModN (Layer 2 G (powSub 2 G n) (powSub 2 G (n + 1))) 2) :=
      (modMk_surj _ _).countable
    exact (rank_le_card _ _).trans Cardinal.mk_le_aleph0
  have hω := @h 2 ⟨Nat.prime_two⟩ G _ primary reduced hfin
  have hc : Countable (ModN (Layer 2 G (omegaSub 2 G) (omegaSuccSub 2 G)) 2) :=
    countable_of_rank_le hω
  exact omega_uncountable ((modMk_inj _ _).countable)
