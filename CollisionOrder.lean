import RingComponents

namespace Davies.Machine
open Equiv.Perm Function

variable {n k : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n)

abbrev Outside := {q : Fin n // ¬(π.SameCycle u q ∨ π.SameCycle v q)}

def outsidePerm : Equiv.Perm (Outside π u v) :=
  π.subtypePerm (fun q => by simp only [sameCycle_apply_right])

open Classical in
theorem collision_dimension :
    Nat.card (Outside π u v) + (if π.SameCycle u v then minimalPeriod π u else
      minimalPeriod π u + minimalPeriod π v) = n := by
  classical
  let cycle (w : Fin n) := Finset.univ.filter (π.SameCycle w)
  have card (w) : (cycle w).card = minimalPeriod π w := by
    let e := (cycleIndex π w).trans (Equiv.subtypeEquivRight (fun q =>
      (by simp [cycle] : π.SameCycle w q ↔ q ∈ cycle w)))
    simpa using (Fintype.card_congr e).symm
  have out := Equiv.subtypeEquivRight (fun q => (by simp [cycle] :
    ¬(π.SameCycle u q ∨ π.SameCycle v q) ↔ q ∈ (cycle u ∪ cycle v)ᶜ))
  have h := Nat.card_congr out
  change Nat.card (Outside π u v) = _ at h
  rw [h]; simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
  have le : (cycle u ∪ cycle v).card ≤ n := by simpa using (Finset.card_le_univ (cycle u ∪ cycle v))
  by_cases same : π.SameCycle u v
  · have sub : cycle v ⊆ cycle u := by
      intro x hx; simpa [cycle] using same.trans (show π.SameCycle v x by simpa [cycle] using hx)
    rw [Finset.union_eq_left.mpr sub,card] at le
    rw [if_pos same,Finset.union_eq_left.mpr sub,card]; omega
  · have dis : Disjoint (cycle u) (cycle v) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [cycle,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
      exact same (hx.trans hy.symm)
    rw [Finset.card_union_of_disjoint dis,card,card] at le
    rw [if_neg same,Finset.card_union_of_disjoint dis,card,card]; omega

open Classical in
theorem outside_card :
    Nat.card (Outside π u v) = n - (if π.SameCycle u v then minimalPeriod π u else
      minimalPeriod π u + minimalPeriod π v) := by
  have := collision_dimension π u v
  omega

theorem order_with_outside :
    orderOf π = ((minimalPeriod π u).lcm (minimalPeriod π v)).lcm (orderOf (outsidePerm π u v)) := by
  classical
  let ρ := outsidePerm π u v
  have rest (s : ℕ) (q : Outside π u v) : ((ρ^s) q).val = (π^s) q.val := by
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ',mul_apply,pow_succ',mul_apply]; exact congrArg π ih
  have eq (s : ℕ) : π^s=1 ↔ minimalPeriod π u ∣ s ∧ minimalPeriod π v ∣ s ∧ ρ^s=1 := by
    constructor
    · intro h
      have fixed (q : Fin n) : (π^s) q=q := by rw [h]; rfl
      refine ⟨isPeriodicPt_iff_minimalPeriod_dvd.mp (fixed u),
        isPeriodicPt_iff_minimalPeriod_dvd.mp (fixed v),?_⟩
      apply Equiv.ext; intro q; exact Subtype.ext ((rest s q).trans (fixed q.val))
    · rintro ⟨hu,hv,ho⟩
      have allOn {w q : Fin n} (d : minimalPeriod π w ∣ s) (hq : π.SameCycle w q) : (π^s) q=q := by
        obtain ⟨j,rfl⟩ := hq.exists_nat_pow_eq
        have fixed : (π^s) w=w := isPeriodicPt_iff_minimalPeriod_dvd.mpr d
        rw [← mul_apply,← pow_add,Nat.add_comm,pow_add,mul_apply,fixed]
      apply Equiv.ext; intro q
      by_cases active : π.SameCycle u q ∨ π.SameCycle v q
      · exact active.elim (allOn hu) (allOn hv)
      · have r := rest s ⟨q,active⟩; rw [ho] at r; exact r.symm
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one,eq]
    exact ⟨(Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _),
      (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)⟩
  · obtain ⟨hu,hv,hr⟩ := (eq _).mp (pow_orderOf_eq_one π)
    exact Nat.lcm_dvd (Nat.lcm_dvd hu hv) (orderOf_dvd_iff_pow_eq_one.mpr hr)

end Davies.Machine
