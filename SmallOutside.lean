import MixedBound
import IsolatedLarge

namespace Davies.Machine
open Equiv.Perm Function

variable {n : ℕ} {M : Machine (Fin n) (Fin 3)} {p : Bool} (π : Equiv.Perm (Fin n))
    (hp : M.step p=π) (u v : Fin n)

private theorem orbit_mod (q : Fin n) {s t : ℕ} (h : Nat.ModEq (minimalPeriod π q) s t) :
    (π^s) q = (π^t) q := by
  change π^[s] q = π^[t] q
  calc _ = π^[s % minimalPeriod π q] q := iterate_mod_minimalPeriod_eq.symm
       _ = π^[t % minimalPeriod π q] q := by rw [show s % _ = t % _ from h]
       _ = _ := iterate_mod_minimalPeriod_eq

include hp in
theorem three_small_outside (diff : ¬π.SameCycle u v)
    (cop : Nat.Coprime (minimalPeriod π u) (minimalPeriod π v))
    (small : n-(minimalPeriod π u + minimalPeriod π v) ≤ 1)
    (merge : M.step (!p) u = M.step (!p) v) :
    let a := minimalPeriod π u
    let b := minimalPeriod π v
    M.reachableColors.card ≤ 3^n - 3^(n-(a+b))*bipartiteCount 3 a b + max a b := by
  classical
  let a := minimalPeriod π u
  let b := minimalPeriod π v
  let good := M.properColors p u v
  let S := M.reachableColors ∩ good
  let rot (s : ℕ) (q : Fin n) := M.out ((π^s) q)
  have pure (f) (hf : f∈S) : ∃ s, f=rot s := by
    obtain ⟨reach,prop⟩ := Finset.mem_inter.mp hf
    have onto (s : ℕ) (q : Fin n) : ∃ r, M.run r (List.replicate s p)=q :=
      ⟨(π^s).symm q,(M.run_power p π hp _ s).trans ((π^s).apply_symm_apply _)⟩
    obtain ⟨s,h⟩ := M.proper_orbit_pure p u v onto merge ⟨f,(M.mem_reachable f).mp reach⟩
      (Finset.mem_filter.mp prop).2
    exact ⟨s,by simpa [rot,M.run_power p π hp] using h⟩
  have sub : M.reachableColors ⊆ goodᶜ ∪ S := by
    intro f hf
    by_cases h : f∈good
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hf,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
  have out := outside_card π u v
  rw [if_neg diff] at out
  have ss : Subsingleton (Outside π u v) := Finite.card_le_one_iff_subsingleton.mp (out.trans_le small)
  have fixed (q : Fin n) (hu : ¬π.SameCycle u q) (hv : ¬π.SameCycle v q) (s : ℕ) :
      (π^s) q=q := by
    let i : Outside π u v := ⟨q,not_or.mpr ⟨hu,hv⟩⟩
    let j : Outside π u v := ⟨(π^s) q,by simpa only [sameCycle_pow_right] using i.property⟩
    exact congrArg Subtype.val (ss.elim j i)
  have periodic {w z : Fin n} (mono : ∀ q, π.SameCycle w q → M.out q=M.out w)
      (outside : ∀ q, ¬π.SameCycle w q → ¬π.SameCycle z q → ∀ s : ℕ, (π^s) q=q) :
      S.card ≤ minimalPeriod π z := by
    let t := minimalPeriod π z
    have ht : 0<t := minimalPeriod_pos_of_mem_periodicPts
      ⟨orderOf π,orderOf_pos π,by change (π^orderOf π) z=z; rw [pow_orderOf_eq_one]; rfl⟩
    have pool : S ⊆ (Finset.range t).image rot := by
      intro f hf
      obtain ⟨s,rfl⟩ := pure _ hf
      refine Finset.mem_image.mpr ⟨s%t,Finset.mem_range.mpr (Nat.mod_lt _ ht),funext fun q => ?_⟩
      by_cases hw : π.SameCycle w q
      · exact (mono _ (sameCycle_pow_right.mpr hw)).trans (mono _ (sameCycle_pow_right.mpr hw)).symm
      by_cases hz : π.SameCycle z q
      · obtain ⟨j,rfl⟩ := hz.exists_nat_pow_eq
        apply congrArg M.out
        rw [← mul_apply,← pow_add,← mul_apply,← pow_add]
        exact orbit_mod π z ((Nat.mod_modEq s t).add_right j)
      · simp only [rot,outside q hw hz]
    exact (Finset.card_le_card pool).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have cap : S.card ≤ max a b := by
    by_cases empty : S=∅
    · simp [empty]
    obtain ⟨f,hf⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨s,eq⟩ := pure _ hf
    have prop := (proper_iff_forward π hp u v f).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2
    have sep (q r : Fin n) (hq : π.SameCycle u q) (hr : π.SameCycle v r) : M.out q ≠ M.out r := by
      let P := π^s
      have back {w x : Fin n} (h : π.SameCycle w x) : π.SameCycle w (P.symm x) := by
        apply (sameCycle_pow_right (n:=s)).mp
        simpa [P] using h
      obtain ⟨i,hi⟩ := (back hq).exists_nat_pow_eq
      obtain ⟨j,hj⟩ := (back hr).exists_nat_pow_eq
      let z := Nat.chineseRemainder cop i j
      have lhs := (orbit_mod π u z.prop.1).trans hi
      have rhs := (orbit_mod π v z.prop.2).trans hj
      have h := prop z.val
      rw [eq,lhs,rhs] at h
      change M.out (P (P.symm q)) ≠ M.out (P (P.symm r)) at h
      simpa using h
    rcases mono_three (fun q : {q // π.SameCycle u q} => M.out q.val)
      (fun r : {r // π.SameCycle v r} => M.out r.val) ⟨u,SameCycle.refl _ _⟩ ⟨v,SameCycle.refl _ _⟩
      (fun q r => sep _ _ q.property r.property) with left | right
    · exact (periodic (fun q h => left ⟨q,h⟩) fixed).trans (le_max_right _ _)
    · exact (periodic (fun q h => right ⟨q,h⟩) (fun q hv hu => fixed q hu hv)).trans (le_max_left _ _)
  have bound := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left cap goodᶜ.card))
  have cg := cross_cycle_count π hp u v diff
  simp only [cop.gcd_eq_one,Nat.div_one,pow_one] at cg
  simpa [good,Finset.card_compl,cg,Nat.mul_comm (bipartiteCount 3 _ _),a,b] using bound

/-- Apply the isolated-vertex comparison to the original machine. -/
theorem isolated_machine_bound {k s : ℕ} {N : Machine (Fin n) (Fin k)}
    (hpN : N.step p=π) (diff : ¬π.SameCycle u v)
    (merge : N.step (!p) u=N.step (!p) v) (hn : n=4*s+2) (hs : 32≤s) (hk : 5≤k)
    (hu : minimalPeriod π u=2*s) (hv : minimalPeriod π v=2*s+1) :
    N.reachableColors.card ≤ constructionSize n k := by
  have bound := mixed_collision_bound π hpN u v (fun eq => diff (eq ▸ SameCycle.refl _ _)) merge (by omega)
  rw [if_neg diff,hu,hv] at bound
  have cop : Nat.Coprime (2*s) (2*s+1) := by simp
  have h : partitionProduct 1=1 := by simp [partitionProduct]
  conv_rhs => rw [hn]
  apply le_trans _ (exceptional_bounds s k hs hk).1
  simpa only [hn,show 4*s+2-(2*s+(2*s+1))=1 by omega,h,cop.gcd_eq_one,cop.lcm_eq_mul,
    Nat.div_one,mul_one,pow_one] using bound

#print axioms three_small_outside
#print axioms isolated_machine_bound
end Davies.Machine
