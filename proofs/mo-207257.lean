import OMAStatements.S_mo_207257
import Mathlib

-- Problem: mo-207257
-- Upstream: https://mathoverflow.net/questions/207257
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207257
open OMA.S_mo_207257

theorem add_right_zero (M : ArithModel) (a : M.Carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

theorem add_cancel_left (M : ArithModel) {a b c : M.Carrier}
    (h : M.add c a = M.add c b) : a = b := by
  apply M.le_antisymm
  · exact (M.add_le_add_left a b c).mpr (h ▸ M.le_refl _)
  · exact (M.add_le_add_left b a c).mpr (h ▸ M.le_refl _)

theorem le_succ_self (M : ArithModel) (a : M.Carrier) : M.le a (M.add a M.one) := by
  have h := (M.add_le_add_left M.zero M.one a).mp (M.zero_le M.one)
  simpa only [add_right_zero] using h

theorem not_succ_le_self (M : ArithModel) (a : M.Carrier) :
    ¬ M.le (M.add a M.one) a := by
  intro h
  have he := M.le_antisymm _ _ h (le_succ_self M a)
  have he' : M.add a M.one = M.add a M.zero := by rwa [add_right_zero]
  exact M.zero_ne_one (add_cancel_left M he').symm

theorem std_add (M : ArithModel) (a b : Nat) :
    M.std (a+b) = M.add (M.std a) (M.std b) := by
  induction b with
  | zero => simp only [Nat.add_zero, ArithModel.std, add_right_zero]
  | succ b ih =>
    change M.add (M.std (a+b)) M.one = M.add (M.std a) (M.add (M.std b) M.one)
    rw [ih, M.add_assoc]

theorem std_one (M : ArithModel) : M.std 1 = M.one := M.zero_add _

theorem std_mul (M : ArithModel) (a b : Nat) :
    M.std (a*b) = M.mul (M.std a) (M.std b) := by
  induction b with
  | zero => simp only [Nat.mul_zero, ArithModel.std, M.mul_comm (M.std a) M.zero, M.zero_mul]
  | succ b ih =>
    rw [Nat.mul_succ, std_add, ih, ArithModel.std, M.left_distrib, M.mul_comm (M.std a) M.one, M.one_mul]

theorem std_le (M : ArithModel) {a b : Nat} (h : a ≤ b) : M.le (M.std a) (M.std b) := by
  induction h with
  | refl => exact M.le_refl _
  | step _ ih => exact M.le_trans _ _ _ ih (le_succ_self M _)

theorem std_le_iff (M : ArithModel) (a b : Nat) :
    M.le (M.std a) (M.std b) ↔ a ≤ b := by
  refine ⟨?_, std_le M⟩
  intro h
  by_contra hn
  have hh : b+1 ≤ a := by omega
  exact not_succ_le_self M (M.std b) (M.le_trans _ _ _ (std_le M hh) h)

theorem std_inj (M : ArithModel) : Function.Injective M.std := by
  intro a b h
  apply Nat.le_antisymm
  · apply (std_le_iff M _ _).mp
    rw [h]
    exact M.le_refl _
  · apply (std_le_iff M _ _).mp
    rw [h]
    exact M.le_refl _

theorem below_std (M : ArithModel) (n : Nat) (a : M.Carrier)
    (h : M.le a (M.std n)) : ∃ k : Nat, k ≤ n ∧ a = M.std k := by
  induction n generalizing a with
  | zero => exact ⟨0, Nat.le_refl _, M.le_antisymm _ _ h (M.zero_le _)⟩
  | succ n ih =>
    rcases (M.le_iff_eq_or_succ_le _ _).mp h with he | hs
    · exact ⟨n+1, Nat.le_refl _, he⟩
    · change M.le (M.add a M.one) (M.add (M.std n) M.one) at hs
      rw [M.add_comm a, M.add_comm (M.std n)] at hs
      obtain ⟨k,hk,hk'⟩ := ih a ((M.add_le_add_left _ _ _).mpr hs)
      exact ⟨k, Nat.le.step hk, hk'⟩

theorem cons_map {α β : Type} {n : Nat} (f : α → β) (a : α) (p : Fin n → α) :
    f ∘ envCons a p = envCons (f a) (f ∘ p) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

structure Emb (A B : ArithModel) where
  f : A.Carrier → B.Carrier
  inj : Function.Injective f
  zero : f A.zero = B.zero
  one : f A.one = B.one
  add : ∀ a b, f (A.add a b) = B.add (f a) (f b)
  mul : ∀ a b, f (A.mul a b) = B.mul (f a) (f b)
  le : ∀ a b, A.le a b ↔ B.le (f a) (f b)

theorem term_emb {A B : ArithModel} (e : Emb A B) {n : Nat} (p : Fin n → A.Carrier)
    (t : ArithTerm n) : e.f (evalTerm A p t) = evalTerm B (e.f ∘ p) t := by
  induction t with
  | var => rfl
  | zero => exact e.zero
  | one => exact e.one
  | add a b ha hb => simp only [evalTerm, e.add, ha, hb]
  | mul a b ha hb => simp only [evalTerm, e.mul, ha, hb]

theorem formula_bdd_emb {A B : ArithModel} (e : Emb A B)
    (he : ∀ a b, B.le b (e.f a) → ∃ x, e.f x = b)
    {n : Nat} {φ : ArithFormula n} (h : IsBounded φ) (p : Fin n → A.Carrier) :
    evalFormula A p φ ↔ evalFormula B (e.f ∘ p) φ := by
  induction h with
  | eq a b => simp only [evalFormula, ← term_emb e, e.inj.eq_iff]
  | le a b => simp only [evalFormula, ← term_emb e, ← e.le]
  | falsum => rfl
  | imp _ _ h₁ h₂ => simp only [evalFormula, h₁, h₂]
  | bex t _ ih =>
    simp only [evalFormula, ← term_emb e]
    constructor
    · rintro ⟨x,hx,hφ⟩
      refine ⟨e.f x, (e.le _ _).mp hx, ?_⟩
      rw [← cons_map]
      exact (ih _).mp hφ
    · rintro ⟨b,hb,hφ⟩
      obtain ⟨x,rfl⟩ := he _ _ hb
      refine ⟨x,(e.le _ _).mpr hb, ?_⟩
      rw [← cons_map] at hφ
      exact (ih _).mpr hφ

def stdEmb (M : ArithModel) : Emb natModel M where
  f := M.std
  inj := std_inj M
  zero := rfl
  one := std_one M
  add := std_add M
  mul := std_mul M
  le := fun a b => (std_le_iff M a b).symm

theorem std_bdd (M : ArithModel) {n : Nat} {φ : ArithFormula n}
    (h : IsBounded φ) (p : Fin n → Nat) :
    evalFormula natModel p φ ↔ evalFormula M (M.std ∘ p) φ :=
  formula_bdd_emb (stdEmb M) (fun a b hb => by
    obtain ⟨k,_,hk⟩ := below_std M a b hb
    exact ⟨k,hk.symm⟩) h p

theorem std_bdd_two (M : ArithModel) (H : HaltingPredicate M) (e s : Nat) :
    evalFormula natModel (env2 e s) H.tau ↔
      evalFormula M (env2 (M.std e) (M.std s)) H.tau := by
  have h := std_bdd M H.tau_bounded (env2 e s)
  have he : M.std ∘ (env2 e s : Fin 2 → natModel.Carrier) =
      env2 (M.std e) (M.std s) := by
    funext i
    fin_cases i <;> rfl
  exact h.trans (Iff.of_eq (congrArg (fun p => evalFormula M p H.tau) he))

theorem std_mem (M : ArithModel) (H : HaltingPredicate M) (n : Nat) :
    SHSet M H (M.std n) := by
  obtain ⟨e,he⟩ := H.realizes_std n
  exact ⟨e,(std_bdd_two M H e n).mp he⟩

end OMA.Aux_mo_207257

namespace OMA.Aux_mo_207257
open OMA.S_mo_207257

theorem bounded_lift {n : Nat} {φ : ArithFormula n} (h : IsBounded φ)
    (k : Fin (n+1)) : IsBounded (φ.liftAt k) := by
  induction h with
  | eq => exact .eq _ _
  | le => exact .le _ _
  | falsum => exact .falsum
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ _) (ih₂ _)
  | bex t _ ih => exact .bex _ (ih _)

theorem term_lift (M : ArithModel) {n : Nat} (k : Fin (n+1)) (p : Fin (n+1) → M.Carrier)
    (t : ArithTerm n) :
    evalTerm M p (t.liftAt k) = evalTerm M (p ∘ k.succAbove) t := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add a b ha hb => simp only [ArithTerm.liftAt, evalTerm, ha, hb]
  | mul a b ha hb => simp only [ArithTerm.liftAt, evalTerm, ha, hb]

theorem succAbove_cons {n : Nat} {α : Type} (k : Fin (n+1)) (p : Fin (n+1) → α)
    (x : α) :
    envCons x p ∘ k.succ.succAbove = envCons x (p ∘ k.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : k.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · change 0 < k.val + 1
        omega
    simp only [Function.comp_apply, h, envCons, Fin.cases_zero]
  · have h : k.succ.succAbove j.succ = (k.succAbove j).succ := by
      by_cases hj : j.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa using hj),
            Fin.succAbove_of_castSucc_lt _ _ hj]
        rfl
      · have hj' : k ≤ j.castSucc := le_of_not_gt hj
        rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using hj'),
            Fin.succAbove_of_le_castSucc _ _ hj']
    simp only [Function.comp_apply, h, envCons, Fin.cases_succ]

theorem formula_lift (M : ArithModel) {n : Nat} (φ : ArithFormula n)
    (k : Fin (n+1)) (p : Fin (n+1) → M.Carrier) :
    evalFormula M p (φ.liftAt k) ↔ evalFormula M (p ∘ k.succAbove) φ := by
  induction φ with
  | eq => simp only [ArithFormula.liftAt, evalFormula, term_lift]
  | le => simp only [ArithFormula.liftAt, evalFormula, term_lift]
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp only [ArithFormula.liftAt, evalFormula, ih₁, ih₂]
  | bex t φ ih =>
    simp only [ArithFormula.liftAt, evalFormula, term_lift, ih, succAbove_cons]
  | ex φ ih => simp only [ArithFormula.liftAt, evalFormula, ih, succAbove_cons]

theorem omega_sigma (M : ArithModel) (H : HaltingPredicate M) :
    IsSigma1 (omegaDefFormula H.tau) := by
  unfold omegaDefFormula ArithFormula.ball ArithFormula.not
  exact .ex (.ofBounded (.imp (.bex _ (.imp (.imp (bounded_lift H.tau_bounded _) .falsum) .falsum)) .falsum))

theorem omega_eval (M : ArithModel) (τ : ArithFormula 2) (x : M.Carrier) :
    evalFormula M (envCons x Fin.elim0) (omegaDefFormula τ) ↔
      ∃ s : M.Carrier, ∀ e : M.Carrier, M.le e x → ¬ evalFormula M (env2 e s) τ := by
  classical
  unfold omegaDefFormula ArithFormula.ball ArithFormula.not
  simp only [evalFormula, evalTerm]
  have henv (e s : M.Carrier) :
      envCons e (envCons s (envCons x Fin.elim0)) ∘ (⟨2, by omega⟩ : Fin 3).succAbove =
        env2 e s := by
    funext i
    fin_cases i <;> rfl
  change (∃ s, ¬ ∃ e, M.le e x ∧ ¬ ¬ evalFormula M
    (envCons e (envCons s (envCons x Fin.elim0))) (τ.liftAt ⟨2, by omega⟩)) ↔ _
  simp only [formula_lift, henv, not_not, not_exists, not_and]

theorem finite_avoid (M : ArithModel) (H : HaltingPredicate M) (n : Nat) :
    ∃ k : Nat, ∀ e : Nat, e ≤ n →
      ¬ evalFormula M (env2 (M.std e) (M.std k)) H.tau := by
  classical
  let f : Nat → Nat := fun e =>
    if h : ∃ k : Nat, evalFormula M (env2 (M.std e) (M.std k)) H.tau
    then h.choose else 0
  obtain ⟨k,hk⟩ := (Finset.range (n+1) |>.image f).exists_notMem
  refine ⟨k, fun e he ht => hk ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨e,Finset.mem_range.mpr (by omega), ?_⟩
  dsimp [f]
  split
  · rename_i h
    exact std_inj M (H.functional_in_model _ _ _ h.choose_spec ht)
  · rename_i h
    exact False.elim (h ⟨k,ht⟩)

theorem omega_correct (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H)
    (hA : TauAbsolute M H hC) (x : (shModel M H hC).Carrier) :
    evalFormula (shModel M H hC) (envCons x Fin.elim0) (omegaDefFormula H.tau) ↔
      ∃ n : Nat, x.val = M.std n := by
  rw [omega_eval]
  constructor
  · rintro ⟨s,hs⟩
    by_contra hn
    obtain ⟨e,he⟩ := s.property
    let a : (shModel M H hC).Carrier := ⟨M.std e,std_mem M H e⟩
    have hle : M.le (M.std e) x.val := by
      rcases M.le_total (M.std e) x.val with h | h
      · exact h
      · exact False.elim (hn (by obtain ⟨k,_,hk⟩ := below_std M e x.val h; exact ⟨k,hk⟩))
    exact hs a hle ((hA a s).mpr he)
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := finite_avoid M H n
    let s : (shModel M H hC).Carrier := ⟨M.std k,std_mem M H k⟩
    refine ⟨s, fun e he ht => ?_⟩
    change M.le e.val x.val at he
    rw [hn] at he
    obtain ⟨j,hj,hj'⟩ := below_std M n e.val he
    have ht' := (hA e s).mp ht
    rw [hj'] at ht'
    exact hk j hj ht'

theorem all_eval (M : ArithModel) {n : Nat} (p : Fin n → M.Carrier)
    (φ : ArithFormula (n+1)) :
    evalFormula M p (.all φ) ↔ ∀ x : M.Carrier, evalFormula M (envCons x p) φ := by
  classical
  change (¬ ∃ x, ¬ evalFormula M (envCons x p) φ) ↔ _
  simp only [not_exists, not_not]

theorem induction_std_surj (M : ArithModel) (hs : Function.Surjective M.std) :
    SatisfiesISigma1 M := by
  intro k φ _ p h0 hstep x
  obtain ⟨n,rfl⟩ := hs x
  induction n with
  | zero => exact h0
  | succ n ih => exact hstep _ ih

theorem sh_std_val (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H) (n : Nat) :
    ((shModel M H hC).std n).val = M.std n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change M.add ((shModel M H hC).std n).val M.one = M.add (M.std n) M.one
    rw [ih]

theorem sh_induction_iff (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H)
    (hA : TauAbsolute M H hC) :
    SatisfiesISigma1 (shModel M H hC) ↔ SHIsStandard M H := by
  constructor
  · intro h s
    refine ⟨fun hs => ?_, ?_⟩
    · have hi := h 0 _ (omega_sigma M H) Fin.elim0
      have h0 := (omega_correct M H hC hA (shModel M H hC).zero).mpr ⟨0,rfl⟩
      have hstep : ∀ x : (shModel M H hC).Carrier,
          evalFormula (shModel M H hC) (envCons x Fin.elim0) (omegaDefFormula H.tau) →
          evalFormula (shModel M H hC) (envCons ((shModel M H hC).add x (shModel M H hC).one) Fin.elim0)
            (omegaDefFormula H.tau) := by
        intro x hx
        obtain ⟨n,hn⟩ := (omega_correct M H hC hA x).mp hx
        apply (omega_correct M H hC hA _).mpr
        exact ⟨n+1, congrArg (fun a => M.add a M.one) hn⟩
      exact (omega_correct M H hC hA ⟨s,hs⟩).mp (hi h0 hstep ⟨s,hs⟩)
    · rintro ⟨n,rfl⟩
      exact std_mem M H n
  · intro h
    apply induction_std_surj
    intro x
    obtain ⟨n,hn⟩ := (h x.val).mp x.property
    exact ⟨n,Subtype.ext ((sh_std_val M H hC n).trans hn.symm)⟩

end OMA.Aux_mo_207257

namespace OMA.Aux_mo_207257
open OMA.S_mo_207257

def num {n : Nat} : Nat → ArithTerm n
  | 0 => .zero
  | k+1 => .add (num k) .one

theorem eval_num (M : ArithModel) {n : Nat} (p : Fin n → M.Carrier) (k : Nat) :
    evalTerm M p (num k) = M.std k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [num, evalTerm, ArithModel.std, ih]

def nonhalt (τ : ArithFormula 2) (e : Nat) : ArithFormula 1 :=
  .ball (num e) (.imp (.eq (.var 0) (num e)) (.not τ))

theorem nonhalt_bdd {τ : ArithFormula 2} (h : IsBounded τ) (e : Nat) :
    IsBounded (nonhalt τ e) := by
  unfold nonhalt ArithFormula.ball ArithFormula.not
  exact .imp (.bex _ (.imp (.imp (.eq _ _) (.imp h .falsum)) .falsum)) .falsum

theorem nonhalt_eval (M : ArithModel) (τ : ArithFormula 2) (e : Nat) (s : M.Carrier) :
    evalFormula M (envCons s Fin.elim0) (nonhalt τ e) ↔
      ¬ evalFormula M (env2 (M.std e) s) τ := by
  classical
  unfold nonhalt ArithFormula.ball ArithFormula.not
  simp only [evalFormula, evalTerm, eval_num]
  change (¬ ∃ x : M.Carrier, M.le x (M.std e) ∧
    ¬ (x = M.std e → ¬ evalFormula M (env2 x s) τ)) ↔ _
  simp only [not_exists, not_and, not_not]
  constructor
  · intro h
    exact h _ (M.le_refl _) rfl
  · intro h x _ he
    rwa [he]

theorem nat_std (n : Nat) : natModel.std n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.add (natModel.std n) 1 = Nat.add n 1
    rw [ih]

theorem truepi_standard (M : ArithModel) (H : HaltingPredicate M)
    (hp : SatisfiesTruePi1 M) : SHIsStandard M H := by
  intro s
  refine ⟨?_, ?_⟩
  · rintro ⟨e,he⟩
    by_cases h : ∃ n : Nat, evalFormula natModel (env2 e n) H.tau
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,H.functional_in_model _ _ _ he ((std_bdd_two M H _ _).mp hn)⟩
    · have hn : evalFormula natModel Fin.elim0 (.all (nonhalt H.tau e)) := by
        rw [all_eval]
        intro n
        apply (nonhalt_eval _ _ _ _).mpr
        rw [nat_std]
        exact fun h' => h ⟨n,h'⟩
      have hm := hp _ (nonhalt_bdd H.tau_bounded e) hn
      exact False.elim ((nonhalt_eval M H.tau e s).mp ((all_eval _ _ _).mp hm s) he)
  · rintro ⟨n,rfl⟩
    exact std_mem M H n

theorem standard_truepi (M : ArithModel) (H : HaltingPredicate M)
    (hu : IsPi1Universal M H) (hs : SHIsStandard M H) : SatisfiesTruePi1 M := by
  intro θ hb ht
  obtain ⟨e,heN,heM⟩ := hu θ hb
  apply heM.mpr
  intro s h
  obtain ⟨n, rfl⟩ := (hs s).mp ⟨e,h⟩
  exact heN.mp ht n ((std_bdd_two M H e n).mpr h)

theorem closed_std (M : ArithModel) (H : HaltingPredicate M) (hs : SHIsStandard M H) :
    SHClosed M H where
  zero_mem := std_mem M H 0
  one_mem := by rw [← std_one M]; exact std_mem M H 1
  add_mem := by
    intro a b ha hb
    obtain ⟨n,rfl⟩ := (hs a).mp ha
    obtain ⟨m,rfl⟩ := (hs b).mp hb
    rw [← std_add]
    exact std_mem M H _
  mul_mem := by
    intro a b ha hb
    obtain ⟨n,rfl⟩ := (hs a).mp ha
    obtain ⟨m,rfl⟩ := (hs b).mp hb
    rw [← std_mul]
    exact std_mem M H _
  pred_mem := by
    intro a ha h0
    obtain ⟨n,rfl⟩ := (hs a).mp ha
    cases n with
    | zero => exact False.elim (h0 rfl)
    | succ n => exact ⟨M.std n,std_mem M H n,rfl⟩

def shEmb (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H) :
    Emb (shModel M H hC) M where
  f := Subtype.val
  inj := Subtype.val_injective
  zero := rfl
  one := rfl
  add := fun _ _ => rfl
  mul := fun _ _ => rfl
  le := fun _ _ => Iff.rfl

theorem absolute_std (M : ArithModel) (H : HaltingPredicate M) (hC : SHClosed M H)
    (hs : SHIsStandard M H) : TauAbsolute M H hC := by
  intro e s
  have hi := formula_bdd_emb (shEmb M H hC) (fun a b hb => by
    obtain ⟨n,hn⟩ := (hs a.val).mp a.property
    change M.le b a.val at hb
    rw [hn] at hb
    obtain ⟨k,_,hk⟩ := below_std M n b hb
    exact ⟨⟨b,(hs b).mpr ⟨k,hk⟩⟩,rfl⟩) H.tau_bounded (env2 e s)
  have he : (shEmb M H hC).f ∘ env2 e s = env2 e.val s.val := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at hi

def eqHalting (M : ArithModel) (h : ∀ n : Nat, ∃ e : Nat,
    evalFormula natModel (env2 e n) (.eq (.var 0) (.var 1))) : HaltingPredicate M where
  tau := .eq (.var 0) (.var 1)
  tau_bounded := .eq _ _
  functional_in_model := by
    intro e s₁ s₂ h₁ h₂
    change e = s₁ at h₁
    change e = s₂ at h₂
    exact h₁.symm.trans h₂
  realizes_std := h

theorem exists_halting (M : ArithModel) : Nonempty (HaltingPredicate M) :=
  ⟨eqHalting M (fun n => ⟨n,rfl⟩)⟩

end OMA.Aux_mo_207257

namespace OMA.Aux_mo_207257
open OMA.S_mo_207257
open Filter

noncomputable abbrev U : Ultrafilter Nat := hyperfilter Nat
abbrev G := Germ (↑U : Filter Nat) Nat

theorem gsurj (x : G) : ∃ f : Nat → Nat, (f : G) = x :=
  Germ.inductionOn x (fun f => ⟨f,rfl⟩)

theorem ultra_imp (p q : Nat → Prop) :
    (∀ᶠ i in (↑U : Filter Nat), p i → q i) ↔
      ((∀ᶠ i in (↑U : Filter Nat), p i) → (∀ᶠ i in (↑U : Filter Nat), q i)) := by
  classical
  have h : (fun i => p i → q i) = (fun i => ¬ p i ∨ q i) := by
    funext i
    exact propext (imp_iff_not_or)
  rw [h, Ultrafilter.eventually_or, Ultrafilter.eventually_not, imp_iff_not_or]

theorem ultra_exists (p : Nat → Nat → Prop) :
    (∀ᶠ i in (↑U : Filter Nat), ∃ x, p i x) ↔
      ∃ f : Nat → Nat, ∀ᶠ i in (↑U : Filter Nat), p i (f i) := by
  classical
  constructor
  · intro h
    let f := fun i => if h' : ∃ x, p i x then h'.choose else 0
    refine ⟨f,h.mono ?_⟩
    intro i hi
    simpa only [f, dif_pos hi] using hi.choose_spec
  · rintro ⟨f,hf⟩
    exact hf.mono (fun i hi => ⟨f i,hi⟩)

noncomputable abbrev ultraModel : ArithModel where
  Carrier := G
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  zero_mul := zero_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  le_antisymm := fun _ _ => le_antisymm
  le_total := fun a b => Germ.inductionOn₂ a b (fun f g => by
    change (∀ᶠ i in (↑U : Filter Nat), f i ≤ g i) ∨ (∀ᶠ i in (↑U : Filter Nat), g i ≤ f i)
    apply Ultrafilter.eventually_or.mp
    exact Eventually.of_forall (fun i => le_total (f i) (g i)))
  zero_le := fun a => Germ.inductionOn a (fun f => by
    exact Eventually.of_forall (fun i => Nat.zero_le (f i)))
  add_le_add_left := fun a b c => Germ.inductionOn₃ a b c (fun f g h => by
    simp only [← Germ.coe_add, Germ.coe_le]
    constructor <;> intro hh <;> apply hh.mono <;> intro i hi <;>
      change _ ≤ _ at hi ⊢
    · exact Nat.add_le_add_left hi (h i)
    · exact Nat.le_of_add_le_add_left hi)
  mul_le_mul_of_nonneg_left := fun a b c => Germ.inductionOn₃ a b c (fun f g h => by
    simp only [← Germ.coe_mul, Germ.coe_le]
    exact fun hh => hh.mono (fun i hi => Nat.mul_le_mul_left (h i) hi))
  le_iff_eq_or_succ_le := fun a b => Germ.inductionOn₂ a b (fun f g => by
    change (f : G) ≤ (g : G) ↔ (f : G) = (g : G) ∨ (f : G) + ((1 : Nat → Nat) : G) ≤ (g : G)
    simp only [← Germ.coe_add, Germ.coe_le, Germ.coe_eq]
    change (∀ᶠ i in (↑U : Filter Nat), f i ≤ g i) ↔
      (∀ᶠ i in (↑U : Filter Nat), f i = g i) ∨ (∀ᶠ i in (↑U : Filter Nat), f i + 1 ≤ g i)
    rw [← Ultrafilter.eventually_or]
    apply eventually_congr
    exact Eventually.of_forall (fun i => by omega))
  zero_or_succ := fun a => Germ.inductionOn a (fun f => by
    have h : ∀ᶠ i in (↑U : Filter Nat), f i = 0 ∨ f i = (f i - 1) + 1 :=
      Eventually.of_forall (fun i => by omega)
    rcases Ultrafilter.eventually_or.mp h with h₁ | h₂
    · exact Or.inl (Germ.coe_eq.mpr h₁)
    · refine Or.inr ⟨(((fun i => f i - 1) : Nat → Nat) : G), ?_⟩
      change (f : G) = (((fun i => f i - 1) : Nat → Nat) : G) + ((1 : Nat → Nat) : G)
      rw [← Germ.coe_add, Germ.coe_eq]
      exact h₂)

theorem ultra_std (n : Nat) : ultraModel.std n = ((fun _ : Nat => n) : G) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ultraModel.std n + (1 : G) = _
    rw [ih]
    rfl

theorem ultra_nonstd : IsNonstandard ultraModel := by
  refine ⟨((id : Nat → Nat) : G), fun n => ?_⟩
  unfold ArithModel.lt
  rw [ultra_std]
  constructor
  · change ((fun _ : Nat => n) : G) ≤ ((id : Nat → Nat) : G)
    rw [Germ.coe_le]
    exact Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨n,fun b hb => hb⟩)
  · intro h
    have he := Germ.coe_eq.mp h
    have hn : ∀ᶠ i in (↑U : Filter Nat), n < i :=
      Nat.hyperfilter_le_atTop (eventually_atTop.mpr ⟨n+1,fun b hb => hb⟩)
    obtain ⟨i,hi,hj⟩ := (he.and hn).exists
    exact (Nat.ne_of_lt hj) hi

noncomputable def pack {n : Nat} (p : Fin n → Nat → Nat) : Fin n → ultraModel.Carrier :=
  fun j => (p j : G)

theorem pack_cons {n : Nat} (p : Fin n → Nat → Nat) (f : Nat → Nat) :
    pack (envCons f p) = envCons (f : G) (pack p) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem eval_env_cons {n : Nat} (p : Fin n → Nat → Nat) (f : Nat → Nat) (i : Nat) :
    (fun j => envCons f p j i) = envCons (f i) (fun j => p j i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

theorem pack_surj {n : Nat} (p : Fin n → ultraModel.Carrier) : ∃ f, pack f = p := by
  classical
  choose f hf using fun j => gsurj (p j)
  exact ⟨f,funext hf⟩

theorem ultra_term {n : Nat} (t : ArithTerm n) (p : Fin n → Nat → Nat) :
    evalTerm ultraModel (pack p) t =
      (Germ.ofFun (l := (↑U : Filter Nat)) (β := Nat) (fun i => evalTerm natModel (fun j => p j i) t)) := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add a b ha hb =>
    simp only [evalTerm, ha, hb]
    rfl
  | mul a b ha hb =>
    simp only [evalTerm, ha, hb]
    rfl

theorem los {n : Nat} (φ : ArithFormula n) (p : Fin n → Nat → Nat) :
    evalFormula ultraModel (pack p) φ ↔
      ∀ᶠ i in (↑U : Filter Nat), evalFormula natModel (fun j => p j i) φ := by
  induction φ with
  | eq a b =>
    simp only [evalFormula, ultra_term]
    exact Germ.coe_eq
  | le a b =>
    simp only [evalFormula, ultra_term]
    rfl
  | falsum =>
    simp only [evalFormula]
    exact ⟨False.elim, fun h => let ⟨_,hi⟩ := h.exists; hi⟩
  | imp φ ψ ih₁ ih₂ =>
    simp only [evalFormula, ih₁, ih₂, ultra_imp]
  | bex t φ ih =>
    simp only [evalFormula, ultra_term]
    change (∃ x : G, x ≤ (Germ.ofFun (l := (↑U : Filter Nat)) (β := Nat) (fun i => evalTerm natModel (fun j => p j i) t)) ∧
      evalFormula ultraModel (envCons x (pack p)) φ) ↔
      (∀ᶠ i in (↑U : Filter Nat), ∃ x : Nat, x ≤ (evalTerm natModel (fun j => p j i) t : Nat) ∧
        evalFormula natModel (envCons x (fun j => p j i)) φ)
    rw [ultra_exists]
    constructor
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨f,rfl⟩ := gsurj x
      refine ⟨f, ?_⟩
      rw [← pack_cons] at hφ
      have hh := (ih (envCons f p)).mp hφ
      simp only [eval_env_cons] at hh
      exact hx.and hh
    · rintro ⟨f,hf⟩
      refine ⟨(f : G), hf.mono (fun i hi => hi.1), ?_⟩
      rw [← pack_cons]
      apply (ih (envCons f p)).mpr
      simp only [eval_env_cons]
      exact hf.mono (fun i hi => hi.2)
  | ex φ ih =>
    simp only [evalFormula]
    change (∃ x : G, evalFormula ultraModel (envCons x (pack p)) φ) ↔
      (∀ᶠ i in (↑U : Filter Nat), ∃ x : Nat, evalFormula natModel (envCons x (fun j => p j i)) φ)
    rw [ultra_exists]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨f,rfl⟩ := gsurj x
      refine ⟨f, ?_⟩
      rw [← pack_cons] at hx
      have hh := (ih (envCons f p)).mp hx
      simp only [eval_env_cons] at hh
      exact hh.mono (fun i hi => hi)
    · rintro ⟨f,hf⟩
      refine ⟨(f : G), ?_⟩
      rw [← pack_cons]
      apply (ih (envCons f p)).mpr
      simp only [eval_env_cons]
      exact hf.mono (fun i hi => hi)

end OMA.Aux_mo_207257

namespace OMA.Aux_mo_207257
open OMA.S_mo_207257
open Filter

theorem ultra_all (p : Nat → Nat → Prop) :
    (∀ᶠ i in (↑U : Filter Nat), ∀ x, p i x) ↔
      ∀ f : Nat → Nat, ∀ᶠ i in (↑U : Filter Nat), p i (f i) := by
  classical
  constructor
  · intro h f
    exact h.mono (fun i hi => hi (f i))
  · intro h
    by_contra hn
    have hh : ∀ᶠ i in (↑U : Filter Nat), ∃ x, ¬ p i x := by
      have hh' := Ultrafilter.eventually_not.mpr hn
      exact hh'.mono (fun i hi => not_forall.mp hi)
    obtain ⟨f,hf⟩ := (ultra_exists _).mp hh
    exact (Ultrafilter.eventually_not.mp hf) (h f)

theorem los_cons {n : Nat} (φ : ArithFormula (n+1)) (p : Fin n → Nat → Nat)
    (f : Nat → Nat) :
    evalFormula ultraModel (envCons (f : G) (pack p)) φ ↔
      ∀ᶠ i in (↑U : Filter Nat), evalFormula natModel (envCons (f i) (fun j => p j i)) φ := by
  rw [← pack_cons, los]
  simp only [eval_env_cons]
  exact Iff.rfl

theorem ultra_induction : SatisfiesISigma1 ultraModel := by
  intro k φ _ p h0 hstep x
  obtain ⟨q,rfl⟩ := pack_surj p
  obtain ⟨f,rfl⟩ := gsurj x
  apply (los_cons φ q f).mpr
  have hbase := (los_cons φ q (fun _ => 0)).mp h0
  have hs : ∀ᶠ i in (↑U : Filter Nat), ∀ n : Nat,
      evalFormula natModel (envCons n (fun j => q j i)) φ →
      evalFormula natModel (envCons (n+1) (fun j => q j i)) φ := by
    apply (ultra_all _).mpr
    intro g
    apply (ultra_imp _ _).mpr
    intro hg
    have hh := hstep (g : G) ((los_cons φ q g).mpr hg)
    exact (los_cons φ q (fun i => g i + 1)).mp hh
  filter_upwards [hbase,hs] with i hi hsi
  have hh : ∀ n : Nat, evalFormula natModel (envCons n (fun j => q j i)) φ := by
    intro n
    induction n with
    | zero => exact hi
    | succ n ih => exact hsi n ih
  exact hh (f i)

theorem ultra_truepi : SatisfiesTruePi1 ultraModel := by
  intro θ _ ht
  have h : pack (Fin.elim0 : Fin 0 → Nat → Nat) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  rw [← h, los]
  exact Eventually.of_forall (fun i => by
    have hh : (fun j : Fin 0 => (Fin.elim0 : Fin 0 → Nat → Nat) j i) =
      (Fin.elim0 : Fin 0 → natModel.Carrier) := funext (fun j => Fin.elim0 j)
    rw [hh]
    exact ht)

end OMA.Aux_mo_207257

open OMA.S_mo_207257 OMA.Aux_mo_207257 in
theorem OMA.solution : type_of% @OMA.S_mo_207257.main := by
  refine ⟨?_,?_,?_,?_,exists_halting natModel⟩
  · intro M H hC hA
    exact ⟨omega_sigma M H,omega_correct M H hC hA⟩
  · exact sh_induction_iff
  · intro M H hC hA hu
    rw [sh_induction_iff M H hC hA]
    exact ⟨standard_truepi M H hu,truepi_standard M H⟩
  · refine ⟨ultraModel,ultra_nonstd,ultra_induction,ultra_truepi,?_,exists_halting ultraModel⟩
    intro H
    have hs := truepi_standard ultraModel H ultra_truepi
    let hC := closed_std ultraModel H hs
    have ha := absolute_std ultraModel H hC hs
    exact ⟨hs,hC,ha,(sh_induction_iff ultraModel H hC ha).mpr hs⟩
