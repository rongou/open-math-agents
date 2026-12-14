import OMAStatements.S_mo_322121
import Mathlib
open OMA.S_mo_322121 ContinuousMap
open scoped unitInterval
universe u
theorem OMA.solution : type_of% @OMA.S_mo_322121.main := by
  intro A X M Q S _ _ _ _ _ i hep c d s p b pj pl pv bj bl bv
  obtain ⟨H,h0,ha⟩ := hep c.j c.line c.bot
  let e : C(X,M) := ⟨fun x => H (1,x), by fun_prop⟩
  obtain ⟨r,rx,rv⟩ := d.liftMap e c.tip (fun a => (ha 1 a).trans (c.top a))
  refine ⟨b.comp H,b.comp r,r, fun x => by simp [h0,bj], fun t a => by simp [ha,bl], fun x => by simp [rx,e], by simp [rv,bv], rfl, ?_, ?_⟩
  · let f : C(X,C(I,Q)) := ContinuousMap.curry ⟨fun z : X × I => p (H (z.2,z.1)), by fun_prop⟩
    obtain ⟨K,kx,kv⟩ := d.liftMap f (ContinuousMap.const I d.pt) (fun a => by ext t; change p (H (t,i a)) = _; rw [ha,pl]; rfl)
    apply ContinuousMap.Homotopic.symm
    refine ⟨{ toFun := fun z => K z.2 z.1, continuous_toFun := by fun_prop, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro y; rcases d.cover y with rfl | ⟨x,rfl⟩
      · simp [kv]
      · change K (d.q x) 0 = _; rw [kx]; change p (H (0,x)) = _; rw [h0,pj]; rfl
    · intro y; rcases d.cover y with rfl | ⟨x,rfl⟩
      · simp [kv,rv,pv]
      · change K (d.q x) 1 = p (r (d.q x)); rw [kx,rx]; rfl
  · let f : C(X,C(I,M)) := ContinuousMap.curry ⟨fun z : X × I => H (z.2,z.1), by fun_prop⟩
    let g : C(I × A,C(I,M)) := ContinuousMap.curry ⟨fun z : (I × A) × I => c.line (max z.1.1 z.2,z.1.2), by fun_prop⟩
    obtain ⟨K,kj,kl,kv⟩ := c.glue f g (ContinuousMap.const I c.tip) (fun a => by ext t; change c.line (max 0 t,a) = H (t,i a); rw [ha]; simp) (fun a => by ext t; change c.line (max 1 t,a) = c.tip; rw [max_eq_left (show t ≤ 1 from t.2.2), c.top])
    apply ContinuousMap.Homotopic.symm
    refine ⟨{ toFun := fun z => K z.2 z.1, continuous_toFun := by fun_prop, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro y; rcases c.cover y with rfl | ⟨x,rfl⟩ | ⟨t,a,rfl⟩
      · simp [kv]
      · change K (c.j x) 0 = _; rw [kj]; exact h0 x
      · change K (c.line (t,a)) 0 = _; rw [kl]; change c.line (max t 0,a) = _; simp
    · intro y; rcases c.cover y with rfl | ⟨x,rfl⟩ | ⟨t,a,rfl⟩
      · simp [kv,pv,rv]
      · change K (c.j x) 1 = r (p (c.j x)); rw [kj,pj,rx]; rfl
      · change K (c.line (t,a)) 1 = r (p (c.line (t,a))); rw [kl,pl,rv]; change c.line (max t 1,a) = _; rw [max_eq_right (show t ≤ 1 from t.2.2), c.top]
