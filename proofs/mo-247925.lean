import OMAStatements.S_mo_247925
import Mathlib

open OMA.S_mo_247925

namespace OMA.P_mo_247925

lemma kzero (K : PerfectCharPField) (a : K.El) : K.mul a K.zero = K.zero := by
  let x := K.mul a K.zero
  have h : K.add x x = x := by dsimp [x]; rw [← K.left_distrib, K.zero_add]
  calc
    x = K.add K.zero x := (K.zero_add x).symm
    _ = K.add (K.add (K.neg x) x) x := by rw [K.add_left_neg]
    _ = K.add (K.neg x) (K.add x x) := K.add_assoc _ _ _
    _ = K.zero := by rw [h, K.add_left_neg]

lemma fzero (K : PerfectCharPField) : K.frobInv K.zero = K.zero := by
  calc
    K.frobInv K.zero = K.frobInv (K.frob K.zero) := congrArg K.frobInv K.frob_zero.symm
    _ = K.zero := K.frobInv_frob _

lemma szero (K : PerfectCharPField) {n : Nat} (f : Fin n → K.El)
    (h : ∀ i, f i = K.zero) : kFinSum K f = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kFinSum, ih (fun i => f i.castSucc) (fun i => h _), h, K.zero_add]

lemma sdelta (K : PerfectCharPField) (a : Nat) (x : K.El) (n : Nat) :
    kFinSum K (fun i : Fin n => if i.val = a then x else K.zero) =
      if a < n then x else K.zero := by
  induction n with
  | zero => simp [kFinSum]
  | succ n ih =>
    simp only [kFinSum, Fin.val_castSucc, Fin.val_last, ih]
    by_cases h : a < n
    · have h' : n ≠ a := by omega
      simp [h, h', show a < n + 1 by omega, K.add_comm x K.zero, K.zero_add]
    · by_cases h' : n = a
      · simp [h, h', K.zero_add]
      · simp [h, h', show ¬ a < n + 1 by omega, K.zero_add]

lemma muldeg (K : PerfectCharPField) {P Q : Poly2 K} {A B : Nat}
    (hP : HasDeg K P A) (hQ : HasDeg K Q B) :
    HasDeg K (polyMul K P Q) (A+B) := by
  intro u v h
  unfold polyMul
  apply szero
  intro a
  apply szero
  intro b
  have ha := a.isLt
  have hb := b.isLt
  by_cases hh : A < a.val+b.val
  · rw [hP _ _ hh, K.mul_comm, kzero]
  · rw [hQ _ _ (by omega), kzero]

lemma powdeg (K : PerfectCharPField) {P : Poly2 K} {d : Nat}
    (h : HasDeg K P d) (n : Nat) : HasDeg K (polyPow K P n) (n*d) := by
  induction n with
  | zero =>
    intro u v hh
    simp [polyPow, polyOne, show ¬ (u = 0 ∧ v = 0) by omega]
  | succ n ih => simpa [polyPow, Nat.succ_mul, Nat.add_comm] using muldeg K h ih

lemma monomdeg (K : PerfectCharPField) {r s D : Nat} (h : r+s ≤ D) :
    HasDeg K (polyMonomial K r s) D := by
  intro u v hh
  simp [polyMonomial, show ¬ (u=r ∧ v=s) by omega]

lemma mulmonom (K : PerfectCharPField) (P : Poly2 K) (r s u v : Nat) :
    polyMul K P (polyMonomial K r s) u v =
      if r ≤ u ∧ s ≤ v then P (u-r) (v-s) else K.zero := by
  unfold polyMul
  by_cases h : r ≤ u ∧ s ≤ v
  · rw [if_pos h]
    have hinner (a : Fin (u+1)) :
        kFinSum K (fun b : Fin (v+1) => K.mul (P a.val b.val)
          (polyMonomial K r s (u-a.val) (v-b.val))) =
        if a.val = u-r then P (u-r) (v-s) else K.zero := by
      have ha := a.isLt
      have he : (fun b : Fin (v+1) => K.mul (P a.val b.val)
          (polyMonomial K r s (u-a.val) (v-b.val))) =
          (fun b : Fin (v+1) => if b.val = v-s then
            (if a.val = u-r then P (u-r) (v-s) else K.zero) else K.zero) := by
        funext b
        have hb := b.isLt
        by_cases h1 : a.val = u-r <;> by_cases h2 : b.val = v-s
        all_goals simp [polyMonomial, h1, h2, show (u-a.val=r ↔ a.val=u-r) by omega,
          show (v-b.val=s ↔ b.val=v-s) by omega, show u-(u-r)=r by omega,
          show v-(v-s)=s by omega, K.mul_comm _ K.one, K.one_mul, kzero]
      rw [he, sdelta, if_pos (by omega)]
    simp_rw [hinner]
    rw [sdelta, if_pos (by omega)]
  · rw [if_neg h]
    apply szero
    intro a
    apply szero
    intro b
    simp [polyMonomial, show ¬ (u-a.val=r ∧ v-b.val=s) by omega, kzero]

lemma idx (d : Nat) : (regIdxList d).Nodup ∧
    (∀ r : Nat × Nat, r ∈ regIdxList d ↔ r.1+r.2+3 ≤ d) ∧
    (regIdxList d).length * 2 = (d-1)*(d-2) := by
  induction d with
  | zero => simp [regIdxList]
  | succ d ih =>
    rcases d with _ | d
    · simp [regIdxList]
    rcases d with _ | d
    · simp [regIdxList]
    change (regIdxList (d+3)).Nodup ∧ _ ∧ _
    have memnew (r : Nat × Nat) :
        r ∈ List.ofFn (fun i : Fin (d+1) => (i.val,d-i.val)) ↔ r.1+r.2=d := by
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩
        have := i.isLt
        simp
        omega
      · intro hr
        exact ⟨⟨r.1, by omega⟩, Prod.ext rfl (by simp; omega)⟩
    rw [regIdxList]
    refine ⟨List.Nodup.append ih.1 (List.nodup_ofFn_ofInjective ?_) ?_, ?_, ?_⟩
    · intro i j hij
      exact Fin.ext (congrArg Prod.fst hij)
    · intro r hr hs
      have := (ih.2.1 r).mp hr
      have := (memnew r).mp hs
      omega
    · intro r
      rw [List.mem_append, ih.2.1, memnew]
      omega
    · rw [List.length_append, List.length_ofFn, Nat.add_mul, ih.2.2]
      simp
      ring

lemma customNoDup {α : Type} (l : List α) (h : l.Nodup) : ListNoDup l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨(List.nodup_cons.mp h).1, ih (List.nodup_cons.mp h).2⟩

lemma sumapp {α M : Type} {z : M} {op : M → M → M}
    (hz : ∀ x, op z x = x) (ha : ∀ x y w, op (op x y) w = op x (op y w))
    (f : α → M) (l t : List α) :
    listSum z op f (l++t) = op (listSum z op f l) (listSum z op f t) := by
  induction l with
  | nil => simp [listSum, hz]
  | cons a l ih => simp [listSum, ih, ha]

lemma sumhom {α M N : Type} {z : M} {w : N} {op : M → M → M} {oq : N → N → N}
    (F : M → N) (hz : F z = w) (ha : ∀ a b, F (op a b) = oq (F a) (F b))
    (f : α → M) (l : List α) :
    F (listSum z op f l) = listSum w oq (fun x => F (f x)) l := by
  induction l with
  | nil => exact hz
  | cons a l ih => simp [listSum, ha, ih]

lemma sumz {α M : Type} {z : M} {op : M → M → M} (hz : op z z = z) (l : List α) :
    listSum z op (fun _ => z) l = z := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listSum, ih, hz]

lemma extract {M : Type} {z : M} {op : M → M → M}
    (hz : ∀ x, op z x = x) (hr : ∀ x, op x z = x)
    (ha : ∀ x y w, op (op x y) w = op x (op y w))
    (p : Nat) (G : Nat → M) (m : Nat) :
    listSum z op (fun t => if (t+1)%p=0 then G ((t+1)/p-1) else z) (List.range m) =
    listSum z op G (List.range (m/p)) := by
  induction m with
  | zero => simp [listSum]
  | succ m ih =>
    rw [List.range_succ, sumapp hz ha, ih]
    by_cases h : (m+1)%p=0
    · rw [Nat.succ_div_of_mod_eq_zero h, List.range_succ, sumapp hz ha]
      simp [listSum, h, hr, Nat.succ_div_of_mod_eq_zero h]
    · rw [Nat.succ_div_of_mod_ne_zero h]
      simp [listSum, h, hr]

lemma extraction_idx {p t : Nat} (h : (t+1)%p=0) :
    p*((t+1)/p-1+1)-1=t := by
  have he := Nat.div_add_mod (t+1) p
  rw [h, Nat.add_zero] at he
  have hq : (t+1)/p ≠ 0 := by intro hh; rw [hh, Nat.mul_zero] at he; omega
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq), he]
  omega

lemma cartpoly (K : PerfectCharPField) {d : Nat} (C : PlaneCurveCartier K d)
    (P : Poly2 K) (n : Nat) (hp : HasDeg K P (K.p*(n+1)-1))
    (hn : HasDeg K (nabla K P) n) :
    C.cartier2 (C.polyForm2 P) = C.polyForm2 (nabla K P) := by
  have ppos : 0 < K.p := by have := K.hp; omega
  have hlen : K.p*(n+1)-1+1=K.p*(n+1) := Nat.sub_add_cancel (Nat.mul_pos ppos (Nat.succ_pos n))
  rw [C.polyForm2_expand P _ hp, C.polyForm2_expand _ _ hn, hlen]
  simp only [sumhom C.cartier2 C.cartier2_zero C.cartier2_add, C.cartier2_smul,
    C.cartier2_monomial]
  let G := fun i j : Nat => C.f2Smul (K.frobInv (P (K.p*(i+1)-1) (K.p*(j+1)-1)))
    (C.polyForm2 (polyMonomial K i j))
  have hpoint (u v : Nat) :
      C.f2Smul (K.frobInv (P u v)) (if (u+1)%K.p=0 ∧ (v+1)%K.p=0 then
        C.polyForm2 (polyMonomial K ((u+1)/K.p-1) ((v+1)/K.p-1)) else C.f2Zero) =
      if (u+1)%K.p=0 then
        if (v+1)%K.p=0 then G ((u+1)/K.p-1) ((v+1)/K.p-1) else C.f2Zero
      else C.f2Zero := by
    by_cases hu : (u+1)%K.p=0 <;> by_cases hv : (v+1)%K.p=0
    all_goals simp [hu, hv, C.f2Smul_zero_vec, G, extraction_idx, *]
  simp_rw [hpoint]
  have hrow (u : Nat) :
      listSum C.f2Zero C.f2Add
        (fun v => if (u+1)%K.p=0 then
          if (v+1)%K.p=0 then G ((u+1)/K.p-1) ((v+1)/K.p-1) else C.f2Zero
          else C.f2Zero) (List.range (K.p*(n+1))) =
        if (u+1)%K.p=0 then listSum C.f2Zero C.f2Add (G ((u+1)/K.p-1)) (List.range (n+1))
          else C.f2Zero := by
    by_cases hu : (u+1)%K.p=0
    · simp only [hu, if_true]
      rw [extract C.f2Zero_add C.f2Add_zero C.f2Add_assoc, Nat.mul_div_cancel_left _ ppos]
    · simp [hu, sumz (C.f2Zero_add _)]
  simp_rw [hrow]
  simpa only [Nat.mul_div_cancel_left _ ppos, G, nabla] using
    (extract C.f2Zero_add C.f2Add_zero C.f2Add_assoc K.p
      (fun i => listSum C.f2Zero C.f2Add (G i) (List.range (n+1))) (K.p*(n+1)))

lemma sumpair {α β M : Type} {z : M} {op : M → M → M}
    (hz : ∀ x, op z x = x) (ha : ∀ x y w, op (op x y) w = op x (op y w))
    (f : α × β → M) (l : List α) (t : List β) :
    listSum z op f (l ×ˢ t) = listSum z op (fun a => listSum z op (fun b => f (a,b)) t) l := by
  have hm (a : α) : listSum z op f (t.map fun b => (a,b)) =
      listSum z op (fun b => f (a,b)) t := by
    induction t with
    | nil => rfl
    | cons b t ih => simp [listSum, ih]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.product_cons, sumapp hz ha, hm, ih]; rfl

lemma sumfilter {α M : Type} {z : M} {op : M → M → M}
    (hz : ∀ x, op z x = x) (f : α → M) (p : α → Bool)
    (h : ∀ a, p a = false → f a = z) (l : List α) :
    listSum z op f (l.filter p) = listSum z op f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases he : p a <;> simp [List.filter, listSum, he, ih, h, hz]

lemma sumperm {α M : Type} {z : M} {op : M → M → M}
    (ha : ∀ x y w, op (op x y) w = op x (op y w))
    (hc : ∀ x y, op x y = op y x) (f : α → M) {l t : List α}
    (h : l.Perm t) : listSum z op f l = listSum z op f t := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [listSum, ih]
  | swap a b l => simp only [listSum, ← ha]; rw [hc (f a) (f b)]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

lemma nabdeg (K : PerfectCharPField) {d : Nat} (hd : 3 ≤ d) {P : Poly2 K}
    (hP : HasDeg K P ((K.p-1)*d+(d-3))) : HasDeg K (nabla K P) (d-3) := by
  intro i j h
  have hp := K.hp
  have h1 : 0 < K.p*(i+1) := by positivity
  have h2 : 0 < K.p*(j+1) := by positivity
  have h3 := Nat.mul_le_mul_left K.p (show d ≤ i+j+2 by omega)
  have h4 : (K.p-1)*d+d=K.p*d := by
    conv_rhs => rw [← show K.p-1+1=K.p by omega, Nat.add_mul, Nat.one_mul]
  have he : (K.p-1)*d+(d-3) < (K.p*(i+1)-1)+(K.p*(j+1)-1) := by
    simp only [Nat.mul_add, Nat.mul_one] at h1 h2 h3 ⊢
    omega
  unfold nabla
  rw [hP _ _ he, fzero]

lemma formula (K : PerfectCharPField) {d : Nat} (hd : 3 ≤ d)
    (C : PlaneCurveCartier K d) (h : Poly2 K) (hh : HasDeg K h (d-3)) :
    HasDeg K (nabla K (polyMul K (polyPow K C.f (K.p-1)) h)) (d-3) ∧
    C.cartier (C.resF (C.divF h)) = C.resF (C.divF (nabla K (polyMul K (polyPow K C.f (K.p-1)) h))) := by
  have hg := muldeg K (powdeg K C.f_deg (K.p-1)) hh
  have hn := nabdeg K hd hg
  refine ⟨hn, ?_⟩
  rw [← C.resF_cartier2, C.divF_eq_divFP h]
  apply congrArg C.resF
  apply C.cartier2_divFP
  apply cartpoly K C _ d
  · intro u v huv
    apply hg u v
    have hp := K.hp
    have h1 : (K.p-1)*d+d=K.p*d := by
      conv_rhs => rw [← show K.p-1+1=K.p by omega, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_add, Nat.mul_one] at huv
    omega
  · intro u v huv
    exact hn u v (by omega)

end OMA.P_mo_247925

open OMA.P_mo_247925

theorem OMA.solution : type_of% @OMA.S_mo_247925.main := by
  intro K d hd C
  obtain ⟨hnd, hmem, hlen⟩ := idx d
  refine ⟨⟨customNoDup _ hnd, hmem, by omega⟩, formula K hd C, ?_⟩
  intro r hr
  have hdeg := monomdeg K (show r.1+r.2 ≤ d-3 by have := (hmem r).mp hr; omega)
  obtain ⟨hn, hc⟩ := formula K hd C (polyMonomial K r.1 r.2) hdeg
  rw [hc, C.divF_expand _ (d-3) hn]
  simp only [sumhom C.resF C.resF_zero C.resF_add, C.resF_smul]
  let N := nabla K (polyMul K (polyPow K C.f (K.p-1)) (polyMonomial K r.1 r.2))
  let F := fun i : Nat × Nat => C.dSmul (N i.1 i.2) (C.resF (C.divF (polyMonomial K i.1 i.2)))
  have he (i : Nat × Nat) : N i.1 i.2 = K.frobInv (cartierManinEntry K C.f r i) := by
    have hp := K.hp
    have hi : 0 < K.p*(i.1+1) := by positivity
    have hj : 0 < K.p*(i.2+1) := by positivity
    unfold N nabla cartierManinEntry
    rw [mulmonom]
    congr 1
    have hi' : K.p*(i.1+1)-1-r.1=K.p*(i.1+1)-(r.1+1) := by omega
    have hj' : K.p*(i.2+1)-1-r.2=K.p*(i.2+1)-(r.2+1) := by omega
    have hcond : (r.1 ≤ K.p*(i.1+1)-1 ∧ r.2 ≤ K.p*(i.2+1)-1) ↔
        (r.1+1 ≤ K.p*(i.1+1) ∧ r.2+1 ≤ K.p*(i.2+1)) := by omega
    simp only [hi', hj', hcond]
  simp_rw [← he]
  change listSum C.dZero C.dAdd (fun u => listSum C.dZero C.dAdd (fun v => F (u,v)) (List.range (d-3+1))) (List.range (d-3+1)) =
    listSum C.dZero C.dAdd F (regIdxList d)
  rw [← sumpair C.dZero_add C.dAdd_assoc]
  let L := List.range (d-3+1) ×ˢ List.range (d-3+1)
  let p := fun i : Nat × Nat => decide (i.1+i.2+3 ≤ d)
  have hz (a : Nat × Nat) (ha : p a = false) : F a = C.dZero := by
    have hh : ¬ a.1+a.2+3 ≤ d := by simpa [p] using ha
    change C.dSmul (N a.1 a.2) _ = _
    have hzero : N a.1 a.2 = K.zero := hn a.1 a.2 (by omega)
    rw [hzero, C.dSmul_zero_scalar]
  change listSum C.dZero C.dAdd F L = _
  rw [← sumfilter C.dZero_add F p hz L]
  apply sumperm C.dAdd_assoc C.dAdd_comm
  apply (List.perm_ext_iff_of_nodup ((List.Nodup.product (List.nodup_range) (List.nodup_range)).filter p) hnd).mpr
  rintro ⟨u,v⟩
  simp [L, p, hmem]
  omega
