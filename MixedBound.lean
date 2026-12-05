import CollisionOrder
import RingCounting
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Davies.Machine
open Equiv.Perm Function

/-- Maximum product of positive parts of a partition, using the recurrence in verify.py. -/
def partitionProduct : ℕ → ℕ
  | 0 => 1
  | h+1 => (Finset.range (h+1)).sup fun j => (j+1)*partitionProduct (h-j)
termination_by h => h
decreasing_by omega

private theorem part_step {d h : ℕ} (hd : 0<d) (le : d≤h) :
    d*partitionProduct (h-d) ≤ partitionProduct h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  rw [partitionProduct]
  simpa only [Nat.succ_sub_succ_eq_sub] using
    (Finset.le_sup (f := fun i => (i+1)*partitionProduct (b-i)) (Finset.mem_range.mpr (by omega : j<b+1)))

private theorem parts_bound (s : Multiset ℕ) (h : ℕ) (total : s.sum≤h)
    (pos : ∀ j∈s,0<j) : s.prod ≤ partitionProduct h := by
  induction s using Multiset.induction_on generalizing h with
  | empty =>
    simp only [Multiset.prod_zero]
    induction h with
    | zero => simp [partitionProduct]
    | succ h ih =>
      have step := part_step (d:=1) (h:=h+1) (by decide) (by omega)
      simp at step; exact (ih (by simp)).trans step
  | cons d s ih =>
    simp only [Multiset.sum_cons] at total
    rw [Multiset.prod_cons]
    exact (Nat.mul_le_mul_left d (ih (h-d) (by omega)
      (fun j hj => pos j (Multiset.mem_cons_of_mem hj)))).trans
      (part_step (pos d (Multiset.mem_cons_self ..)) (by omega))

theorem order_le_partitionProduct {Q : Type} [Finite Q] (ρ : Equiv.Perm Q) :
    orderOf ρ ≤ partitionProduct (Nat.card Q) := by
  classical
  letI := Fintype.ofFinite Q
  have pos (j) (hj : j ∈ ρ.cycleType) := two_le_of_mem_cycleType hj
  have prodpos : 0 < ρ.cycleType.prod := Multiset.prod_pos (fun j hj => by have := pos j hj; omega)
  have div : orderOf ρ ∣ ρ.cycleType.prod := by
    rw [← lcm_cycleType,Multiset.lcm_dvd]
    exact fun j hj => Multiset.dvd_prod hj
  apply (Nat.le_of_dvd prodpos div).trans
  exact parts_bound _ _ (by simpa using ρ.sum_cycleType_le) (fun j hj => by have := pos j hj; omega)

/-- Number of proper colorings of a cyclic component of length t for k positive colors. -/
def cycleColorings (k t : ℕ) : ℕ :=
  (((k-1 : ℕ) : ℤ)^t + (-1:ℤ)^t * (k-1 : ℕ)).toNat

private theorem ring_eval (k t : ℕ) (hk : 0<k) (ht : 0<t) :
    Nat.card (RingColor k t) = cycleColorings k t := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa [cycleColorings] using congrArg Int.toNat (RingCounting.ring_count c t ht)

variable {n k : ℕ} {M : Machine (Fin n) (Fin k)} {p : Bool} (π : Equiv.Perm (Fin n))
    (hp : M.step p=π) (u v : Fin n)

open Classical in
include hp in
/-- The two numerical branches for a merged pair, with all remaining cycles allowed. -/
theorem mixed_collision_bound (ne : u≠v) (merge : M.step (!p) u=M.step (!p) v) (hk : 0<k) :
    let a := minimalPeriod π u
    let b := minimalPeriod π v
    if π.SameCycle u v then
      ∃ t, 2≤t ∧ t∣a ∧ M.reachableColors.card ≤ k^n -
        k^(n-a)*cycleColorings k t^(a/t) + a*partitionProduct (n-a)
    else
      let g := a.gcd b
      M.reachableColors.card ≤ k^n - k^(n-(a+b))*
        bipartiteCount k (a/g) (b/g)^g + a.lcm b * partitionProduct (n-(a+b)) := by
  classical
  let a := minimalPeriod π u
  let b := minimalPeriod π v
  have ha : 0<a := by
    apply minimalPeriod_pos_of_mem_periodicPts
    exact ⟨orderOf π,orderOf_pos π,by change (π^orderOf π) u=u; rw [pow_orderOf_eq_one]; rfl⟩
  have bound := M.collision_bound p π hp u v merge
  have size := outside_card π u v
  have order := order_le_partitionProduct (outsidePerm π u v)
  rw [size] at order
  rw [order_with_outside π u v] at bound
  have hb : 0<b := by
    apply minimalPeriod_pos_of_mem_periodicPts
    exact ⟨orderOf π,orderOf_pos π,by change (π^orderOf π) v=v; rw [pow_orderOf_eq_one]; rfl⟩
  have pure := Nat.lcm_le_mul (Nat.lcm_pos ha hb) (orderOf_pos (outsidePerm π u v))
  have maxPure := pure.trans (Nat.mul_le_mul_left _ order)
  dsimp only
  split
  next same =>
    obtain ⟨d,hit,count⟩ := same_cycle_count π hp u v same
    have db : b=a := by
      have hu : u∈periodicPts π := ⟨orderOf π,orderOf_pos π,by
        change (π^orderOf π) u=u; rw [pow_orderOf_eq_one]; rfl⟩
      change minimalPeriod π v=minimalPeriod π u
      rw [← hit]; exact minimalPeriod_apply_iterate hu d.val
    have dn : 0<d.val := by
      by_contra! h
      rw [show d.val=0 by omega,pow_zero,one_apply] at hit; exact ne hit
    let g := a.gcd d.val
    let t := a/g
    have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
    have lt : g<a := (Nat.le_of_dvd dn (Nat.gcd_dvd_right _ _)).trans_lt d.isLt
    have fact : t*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have ht : 2≤t := by by_contra! h; interval_cases t <;> simp_all
    have gt : a/t=g := by rw [← fact,Nat.mul_comm,Nat.mul_div_cancel _ (by omega : 0<t)]
    refine ⟨t,ht,⟨g,fact.symm⟩,?_⟩
    rw [offset_components k _ _ ha,ring_eval k _ hk (by omega : 0<t)] at count
    change (M.properColors p u v).card=cycleColorings k t^g*k^(n-a) at count
    rw [count] at bound
    rw [if_pos same] at maxPure
    change _ ≤ k^n - cycleColorings k t^g*k^(n-a) + (a.lcm b).lcm (orderOf (outsidePerm π u v)) at bound
    rw [db,Nat.lcm_self] at bound maxPure
    change M.reachableColors.card ≤ k^n - k^(n-a)*cycleColorings k t^(a/t) + a*partitionProduct (n-a)
    rw [gt]
    exact (by simpa only [Nat.mul_comm (cycleColorings k t^g)] using
      bound.trans (Nat.add_le_add_left maxPure _))
  next diff =>
    have count := cross_cycle_count π hp u v diff
    rw [count] at bound
    rw [if_neg diff] at maxPure
    exact (by simpa only [Nat.mul_comm (bipartiteCount _ _ _ ^ _)] using
      bound.trans (Nat.add_le_add_left maxPure _))

#print axioms mixed_collision_bound
end Davies.Machine
