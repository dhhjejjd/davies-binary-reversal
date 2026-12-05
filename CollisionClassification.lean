import CycleInterface

namespace Davies.Machine
open Equiv.Perm Function

variable {n k : ℕ} {M : Machine (Fin n) (Fin k)} {p : Bool} (π : Equiv.Perm (Fin n))
    (hp : M.step p = π)

include hp in
theorem proper_iff_forward (u v : Fin n) (f : Fin n → Fin k) :
    M.Proper p u v f ↔ ∀ s : ℕ, f ((π^s) u) ≠ f ((π^s) v) := by
  have undo (s : ℕ) : ∃ t : ℕ, π^t * π^s = 1 := by
    let r := s % orderOf π
    refine ⟨orderOf π-r,?_⟩
    conv_lhs => rhs; rw [← pow_mod_orderOf π s]
    rw [← pow_add,show orderOf π-r+r=orderOf π from Nat.sub_add_cancel (Nat.mod_lt s (orderOf_pos π)).le]
    exact pow_orderOf_eq_one _
  constructor
  · intro h s
    obtain ⟨t,ht⟩ := undo s
    apply h t <;> rw [M.run_power p π hp,← mul_apply,ht]; all_goals rfl
  · intro h s q r hq hr
    obtain ⟨t,ht⟩ := undo s
    rw [M.run_power p π hp] at hq hr
    have back (q : Fin n) : (π^t) ((π^s) q) = q := by rw [← mul_apply,ht]; rfl
    simpa [← hq,← hr,back] using h t

/-- Restrict a coloring to an embedded vertex set. The remaining coordinates
are a full function space, independently of the predicate on the restriction. -/
private theorem free_vertices {E : Type} [Fintype E] (e : E ↪ Fin n)
    (P : (E → Fin k) → Prop) :
    Nat.card {f : Fin n → Fin k // P (f ∘ e)} =
      Nat.card {g : E → Fin k // P g} * k^(n-Fintype.card E) := by
  classical
  let O := {q : Fin n // q ∉ Set.range e}
  let c : E ⊕ O ≃ Fin n := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl O)).trans
    (Equiv.sumCompl (· ∈ Set.range e))
  have lef (i : E) : c (.inl i) = e i := rfl
  let split : {f : Fin n → Fin k // P (f ∘ e)} ≃ {g : E → Fin k // P g} × (O → Fin k) := {
    toFun f := (⟨f.val ∘ e,f.property⟩, fun i => f.val (c (.inr i)))
    invFun z := ⟨fun q => Sum.elim z.1.val z.2 (c.symm q),by
      have eq : (fun q => Sum.elim z.1.val z.2 (c.symm q)) ∘ e = z.1.val := by
        funext i; simp [Function.comp_def,← lef]
      rw [eq]; exact z.1.property⟩
    left_inv f := by
      apply Subtype.ext; funext q; obtain ⟨q,rfl⟩ := c.surjective q
      cases q <;> simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;> rfl
    right_inv z := by
      apply Prod.ext
      · apply Subtype.ext; funext i; simp [Function.comp_def,← lef]
      · funext i; simp }
  have dim := Fintype.card_congr c
  simp only [Fintype.card_sum,Fintype.card_fin] at dim
  have sz : Fintype.card O=n-Fintype.card E := by omega
  simpa [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := O),sz] using Nat.card_congr split

private noncomputable def orbitVertex (u : Fin n) : Fin (minimalPeriod π u) ↪ Fin n :=
  (cycleIndex π u).toEmbedding.trans (Function.Embedding.subtype _)

private theorem vertex_mod (u : Fin n) (s : ℕ) (h : 0 < minimalPeriod π u) :
    orbitVertex π u ⟨s % minimalPeriod π u,Nat.mod_lt _ h⟩ = (π^s) u :=
  iterate_mod_minimalPeriod_eq

private theorem pos (u : Fin n) : 0 < minimalPeriod π u := by
  apply minimalPeriod_pos_of_mem_periodicPts
  exact ⟨orderOf π,orderOf_pos π,by change (π^orderOf π) u=u; rw [pow_orderOf_eq_one]; rfl⟩

noncomputable def offsetCount (k a d : ℕ) :=
  Nat.card {g : Fin a → Fin k // ∀ i, g i ≠ g (shift i d)}

include hp in
theorem same_cycle_count (u v : Fin n) (same : π.SameCycle u v) :
    ∃ d : Fin (minimalPeriod π u), (π^d.val) u = v ∧
      (M.properColors p u v).card = offsetCount k (minimalPeriod π u) d.val *
        k^(n-minimalPeriod π u) := by
  classical
  let a := minimalPeriod π u
  let e := orbitVertex π u
  obtain ⟨d,hd⟩ := (cycleIndex π u).surjective ⟨v,same⟩
  have hit : (π^d.val) u=v := congrArg Subtype.val hd
  refine ⟨d,hit,?_⟩
  let P (g : Fin a → Fin k) := ∀ i, g i ≠ g (shift i d.val)
  have nxt (i : Fin a) : e (shift i d.val) = (π^i.val) v := by
    rw [← hit,← mul_apply,← pow_add]
    exact vertex_mod π u _ (pos π u)
  have iff (f) : f ∈ M.properColors p u v ↔ P (f ∘ e) := by
    simp only [properColors,Finset.mem_filter,Finset.mem_univ,true_and,proper_iff_forward π hp]
    constructor
    · intro h i
      change f (e i) ≠ f (e (shift i d.val))
      rw [nxt]; exact h i.val
    · intro h s
      let i : Fin a := ⟨s%a,Nat.mod_lt _ (pos π u)⟩
      have eq : e i=(π^s) u := vertex_mod π u _ (pos π u)
      have eq' : e (shift i d.val)=(π^s) v := by
        rw [← hit,← mul_apply,← pow_add]
        change (π ^ ((s%a+d.val)%a)) u = _
        rw [Nat.mod_add_mod]
        exact iterate_mod_minimalPeriod_eq
      simpa only [Function.comp_apply,eq,eq'] using h i
  have card := Nat.card_congr (Equiv.subtypeEquivRight iff)
  rw [free_vertices e P] at card
  simpa [offsetCount,P,a] using card

private theorem vertex_next (u : Fin n) (i : Fin (minimalPeriod π u)) :
    π (orbitVertex π u i) = orbitVertex π u (shift i 1) := by
  change π (π^[i.val] u) = π^[(i.val+1)%minimalPeriod π u] u
  rw [iterate_mod_minimalPeriod_eq,iterate_succ_apply']

include hp in
theorem cross_cycle_count (u v : Fin n) (dif : ¬ π.SameCycle u v) :
    let a := minimalPeriod π u
    let b := minimalPeriod π v
    let g := a.gcd b
    (M.properColors p u v).card = (bipartiteCount k (a/g) (b/g))^g * k^(n-(a+b)) := by
  classical
  let a := minimalPeriod π u
  let b := minimalPeriod π v
  let c : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let l := orbitVertex π u
  let r := orbitVertex π v
  have dis (i : Fin a) (j : Fin b) : l i ≠ r j := by
    intro eq
    have hu := (cycleIndex π u i).property
    have hv := (cycleIndex π v j).property
    change π.SameCycle u (l i) at hu
    change π.SameCycle v (r j) at hv
    exact dif (hu.trans (eq.symm ▸ hv.symm))
  let embed : Fin a ⊕ Fin b ↪ Fin n := {
    toFun := Sum.elim l r
    inj' := by
      intro x y eq
      cases x <;> cases y
      · exact congrArg Sum.inl (l.injective eq)
      · exact False.elim (dis _ _ eq)
      · exact False.elim (dis _ _ eq.symm)
      · exact congrArg Sum.inr (r.injective eq) }
  let e := c.symm.toEmbedding.trans embed
  let spin (d : ℕ) : Equiv.Perm (Fin d) := Equiv.ofBijective (fun i => shift i 1)
    (Finite.surjective_iff_bijective.mp (shift_onto 1))
  let σ := ((c.symm.trans ((spin a).sumCongr (spin b))).trans c)
  let N : Machine (Fin (a+b)) (Fin k) := ⟨c (.inl ⟨0,pos π u⟩),fun _ => σ,M.out ∘ e⟩
  let coords : CycleCoordinates N p a b := ⟨c,fun i => by simp [N,σ,spin],fun j => by simp [N,σ,spin]⟩
  have mapl (i) : e (c (.inl i))=l i := by simp [e,embed]; rfl
  have mapr (j) : e (c (.inr j))=r j := by simp [e,embed]; rfl
  have comm (x) : e (σ x)=π (e x) := by
    obtain ⟨x,rfl⟩ := c.surjective x
    cases x with
    | inl i => rw [show σ (c (.inl i))=c (.inl (shift i 1)) from coords.left_step i,mapl,mapl]; exact (vertex_next π u i).symm
    | inr j => rw [show σ (c (.inr j))=c (.inr (shift j 1)) from coords.right_step j,mapr,mapr]; exact (vertex_next π v j).symm
  have powmap (s : ℕ) (x) : e ((σ^s) x) = (π^s) (e x) := by
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ',mul_apply,comm,ih,pow_succ',mul_apply]
  let U := c (.inl ⟨0,pos π u⟩)
  let V := c (.inr ⟨0,pos π v⟩)
  have eu : e U = u := mapl _
  have ev : e V = v := mapr _
  let P (f : Fin (a+b) → Fin k) := f ∈ N.properColors p U V
  have iff (f : Fin n → Fin k) : f ∈ M.properColors p u v ↔ P (f ∘ e) := by
    simp only [P,properColors,Finset.mem_filter,Finset.mem_univ,true_and,proper_iff_forward π hp,
      proper_iff_forward σ (show N.step p=σ from rfl),Function.comp_apply,powmap,eu,ev]
  have h := Nat.card_congr (Equiv.subtypeEquivRight iff)
  rw [free_vertices e P] at h
  have active := residue_count coords (⟨0,pos π u⟩) (⟨0,pos π v⟩)
  change (N.properColors p U V).card = _ at active
  simpa [P,active] using h

end Davies.Machine
