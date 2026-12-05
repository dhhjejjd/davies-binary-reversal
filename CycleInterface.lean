import ResidueCycles
import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace Davies.Machine
open Function Equiv.Perm

variable {n k : ℕ} (π : Equiv.Perm (Fin n))

private theorem period_pos (q : Fin n) : 0 < minimalPeriod π q := by
  apply minimalPeriod_pos_of_mem_periodicPts
  exact ⟨orderOf π, orderOf_pos π, by
    change (π ^ orderOf π) q = q
    rw [pow_orderOf_eq_one]; rfl⟩

/-- Number an actual permutation cycle starting at the selected collision point. -/
noncomputable def cycleIndex (q : Fin n) :
    Fin (minimalPeriod π q) ≃ {z // π.SameCycle q z} :=
  Equiv.ofBijective (fun i => ⟨(π ^ i.val) q, sameCycle_pow_right.mpr (SameCycle.refl π q)⟩) (by
    constructor
    · intro i j h
      exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp (congrArg Subtype.val h))
    · rintro ⟨z,hz⟩
      obtain ⟨j,rfl⟩ := hz.exists_nat_pow_eq
      exact ⟨⟨j % minimalPeriod π q,Nat.mod_lt _ (period_pos π q)⟩,
        Subtype.ext iterate_mod_minimalPeriod_eq⟩)

variable {M : Machine (Fin n) (Fin k)} {p : Bool} (hp : M.step p = π)
variable (u v : Fin n) (different : ¬ π.SameCycle u v)
    (exhaust : ∀ z, π.SameCycle u z ∨ π.SameCycle v z)

private noncomputable def joinCycles :
    {z // π.SameCycle u z} ⊕ {z // π.SameCycle v z} ≃ Fin n :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · intro i j h
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (Subtype.ext h)
        | inr j =>
          change i.val = j.val at h
          exact False.elim (different (i.property.trans (h.symm ▸ j.property.symm)))
      | inr i =>
        cases j with
        | inl j =>
          change i.val = j.val at h
          exact False.elim (different (j.property.trans (h ▸ i.property.symm)))
        | inr j => exact congrArg Sum.inr (Subtype.ext h)
    · intro z
      rcases exhaust z with h | h
      · exact ⟨.inl ⟨z,h⟩,rfl⟩
      · exact ⟨.inr ⟨z,h⟩,rfl⟩)

noncomputable def collisionCoordinates :
    CycleCoordinates M p (minimalPeriod π u) (minimalPeriod π v) where
  coord := ((cycleIndex π u).sumCongr (cycleIndex π v)).trans (joinCycles π u v different exhaust)
  left_step i := by
    change M.step p (π^[i.val] u) = π^[(i.val+1) % minimalPeriod π u] u
    rw [hp, iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  right_step i := by
    change M.step p (π^[i.val] v) = π^[(i.val+1) % minimalPeriod π v] v
    rw [hp, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

include hp different exhaust in
theorem coprime_bound_of_cycles
    (hc : Nat.Coprime (minimalPeriod π u) (minimalPeriod π v))
    (hlt : minimalPeriod π u < minimalPeriod π v) (hn : 7 ≤ n) (hk : 3 ≤ k)
    (merge : M.step (!p) u = M.step (!p) v) :
    M.reachableColors.card ≤ constructionSize n k :=
  coprime_machine_bound (collisionCoordinates π hp u v different exhaust) hc
    ⟨0,period_pos π u⟩ ⟨0,period_pos π v⟩ hlt hn hk merge

include hp different exhaust in
theorem two_block_bound_of_cycles (s : ℕ) (hs : 32 ≤ s) (hk : 5 ≤ k)
    (hu : minimalPeriod π u = 2*s) (hv : minimalPeriod π v = 2*s+2)
    (merge : M.step (!p) u = M.step (!p) v) :
    M.reachableColors.card ≤ constructionSize n k := by
  let c := collisionCoordinates π hp u v different exhaust
  have apply_bound {a b : ℕ} (coord : CycleCoordinates M p a b) (i : Fin a) (j : Fin b)
      (h : M.step (!p) (coord.coord (.inl i)) = M.step (!p) (coord.coord (.inr j)))
      (ha : a = 2*s) (hb : b = 2*s+2) : M.reachableColors.card ≤ constructionSize n k := by
    subst a b
    exact two_block_machine_bound s hs hk coord i j h
  exact apply_bound c ⟨0,period_pos π u⟩ ⟨0,period_pos π v⟩ merge hu hv

#print axioms two_block_bound_of_cycles
#print axioms coprime_bound_of_cycles
end Davies.Machine
