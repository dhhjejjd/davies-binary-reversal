import WitnessGroup

namespace Davies.Machine.WitnessGroup
open Equiv Equiv.Perm

variable {X : Type} [DecidableEq X] {l m : ℕ}

noncomputable def chartCycle {d : ℕ} (a : Fin d ↪ X) : Perm X := by
  classical
  let spin : Perm (Fin d) := Equiv.ofBijective (fun i : Fin d => shift i 1)
    (Finite.surjective_iff_bijective.mp (shift_onto 1))
  exact spin.extendDomain (Equiv.ofInjective a a.injective)

theorem chart_step {d : ℕ} (a : Fin d ↪ X) (i : Fin d) :
    chartCycle a (a i) = a (shift i 1) := by
  unfold chartCycle
  apply Equiv.Perm.extendDomain_apply_image (f := Equiv.ofInjective a a.injective)

theorem chart_fixed {d : ℕ} (a : Fin d ↪ X) {x : X} (h : x ∉ Set.range a) :
    chartCycle a x = x := by
  unfold chartCycle
  exact extendDomain_apply_not_subtype _ _ h

private theorem chart_period {d : ℕ} (a : Fin d ↪ X) : (chartCycle a)^d=1 := by
  ext1 x
  by_cases h : x ∈ Set.range a
  · obtain ⟨i,rfl⟩ := h
    rw [cycle_power a (chart_step a)]
    change a (shift i d)=a i; apply congrArg a; apply Fin.ext; simp [shift,Nat.mod_eq_of_lt i.isLt]
  · exact fixed_power (chart_fixed a h) _

private theorem same_conjugate {d : ℕ} (a : Fin d ↪ X) (P T : Perm X)
    (agree : ∀ i, P (a i) = T (a i)) :
    P * chartCycle a * P⁻¹ = T * chartCycle a * T⁻¹ := by
  ext1 z
  obtain ⟨q,rfl⟩ := P.surjective z
  by_cases h : q ∈ Set.range a
  · obtain ⟨i,rfl⟩ := h
    change P (chartCycle a (P.symm (P (a i)))) = T (chartCycle a (T.symm (P (a i))))
    rw [P.symm_apply_apply,chart_step,agree i,T.symm_apply_apply,chart_step,agree]
  · have ht : T.symm (P q) ∉ Set.range a := by
      rintro ⟨i,hi⟩
      have eq := congrArg T hi
      change T (a i) = T (T.symm (P q)) at eq
      rw [T.apply_symm_apply,← agree] at eq
      exact h ⟨i,P.injective eq⟩
    change P (chartCycle a (P.symm (P q))) = T (chartCycle a (T.symm (P q)))
    rw [P.symm_apply_apply,chart_fixed a h,chart_fixed a ht,T.apply_symm_apply]

/-- Orbit charts start at the common vertex, and the optional transposition
is on the two vertices following it on the left. -/
theorem chart_swaps (H : Subgroup (Perm X)) (a : Fin l ↪ X) (b : Fin m ↪ X)
    (hl : 2 ≤ l) (hm : l<m)
    (glue : a ⟨0,by omega⟩ = b ⟨0,by omega⟩)
    (meet : ∀ i j, a i = b j → i.val=0 ∧ j.val=0)
    (hL : chartCycle a ∈ H)
    (hV : (if h : 2<l ∧ m%2=1 then
      swap (a ⟨1,hl⟩) (a ⟨2,h.1⟩) * chartCycle b else chartCycle b) ∈ H) :
    ∀ x y, x ∈ Set.range a ∪ Set.range b → y ∈ Set.range a ∪ Set.range b → swap x y ∈ H := by
  let c := a ⟨0,by omega⟩
  let x := a ⟨1,hl⟩
  let L := chartCycle a
  let R := chartCycle b
  have cx : L c=x := (chart_step a ⟨0,by omega⟩).trans (congrArg a (Fin.ext (Nat.mod_eq_of_lt hl)))
  have nx {i : Fin l} (hi : i.val≠0) : a i ∉ Set.range b := by
    rintro ⟨j,h⟩; exact hi (meet i j h.symm).1
  have ny {j : Fin m} (hj : j.val≠0) : b j ∉ Set.range a := by
    rintro ⟨i,h⟩; exact hj (meet i j h).2
  have rx : R x=x := chart_fixed b (nx (by decide : (1:ℕ) ≠ 0))
  have both : R∈H ∧ swap c x∈H := by
    by_cases odd : 2<l ∧ m%2=1
    · let y := a ⟨2,odd.1⟩
      let T := swap x y
      have V : T*R∈H := by simpa only [dif_pos odd] using hV
      have ry : R y=y := chart_fixed b (nx (by decide : (2:ℕ) ≠ 0))
      have commute : Commute R T := by
        change R*swap x y = swap x y*R
        rw [mul_swap_eq_swap_mul,rx,ry]
      have tm : T^m=T := by
        rw [show m=2*(m/2)+1 by omega,pow_succ,pow_mul]
        simp [T,pow_two]
      have th := H.pow_mem V m
      rw [commute.symm.mul_pow,tm,show R^m=1 from chart_period b,mul_one] at th
      have lx : L x=y := (chart_step a ⟨1,hl⟩).trans (congrArg a (Fin.ext (Nat.mod_eq_of_lt odd.1)))
      refine ⟨?_,?_⟩
      · simpa [T,← mul_assoc] using H.mul_mem th V
      · have h := H.mul_mem (H.mul_mem (H.inv_mem hL) th) hL
        have form : T = L * swap c x * L⁻¹ := by rw [← swap_apply_apply,cx,lx]
        change L⁻¹*T*L ∈ H at h
        simpa [form,mul_assoc] using h
    · have rh : R∈H := by simpa only [dif_neg odd] using hV
      refine ⟨rh,?_⟩
      by_cases two : l=2
      · have form : L=swap c x := by
          ext1 z
          by_cases h : z∈Set.range a
          · obtain ⟨i,rfl⟩ := h
            rw [show L=chartCycle a from rfl,chart_step]
            rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
            · have eq : i=⟨0,by omega⟩ := Fin.ext h
              rw [eq,show a ⟨0,by omega⟩=c from rfl,swap_apply_left]; exact congrArg a (Fin.ext (Nat.mod_eq_of_lt hl))
            · have eq : i=⟨1,hl⟩ := Fin.ext h
              rw [eq,show a ⟨1,hl⟩=x from rfl,swap_apply_right]
              apply congrArg a; apply Fin.ext; simp [shift,two]
          · rw [show L z=z from chart_fixed a h,swap_apply_of_ne_of_ne]
            · exact fun eq => h ⟨_,eq.symm⟩
            · exact fun eq => h ⟨_,eq.symm⟩
        exact form ▸ hL
      · let t := swap x c
        have agree (j : Fin m) : L (b j)=t (b j) := by
          by_cases zero : j.val=0
          · have eq : j=⟨0,by omega⟩ := Fin.ext zero
            rw [eq,← glue]; exact cx.trans (swap_apply_right x c).symm
          · rw [show L (b j)=b j from chart_fixed a (ny zero)]
            symm; apply swap_apply_of_ne_of_ne
            · exact fun eq => ny zero ⟨_,eq.symm⟩
            · exact fun eq => ny zero ⟨_,eq.symm⟩
        have conj := same_conjugate b L t agree
        have sq : t*R*t=L*R*L⁻¹ := by simpa [t,R] using conj.symm
        have per := splice_period (by omega : 0<m) b b.injective R (chart_step b)
          (fun _ h => chart_fixed b h) x (nx (by decide : (1:ℕ)≠0))
        rw [← glue] at per
        rw [swap_comm]
        exact recover_swap H (by omega : m%2=0) rh (H.mul_mem (H.mul_mem hL rh) (H.inv_mem hL)) sq per
  have reach {d : ℕ} (f : Fin d ↪ X) (z : Fin d) (hz : z.val=0) (i : Fin d) :
      (chartCycle f ^ i.val) (f z) = f i := by
    rw [cycle_power f (chart_step f)]; apply congrArg f; apply Fin.ext
    simp [shift,hz,Nat.mod_eq_of_lt i.isLt]
  have orbit (z) (h : z ∈ Set.range a ∪ Set.range b) :
      (∃ i : ℕ, (L^i) c=z) ∨ (∃ i : ℕ, (R^i) c=z) := by
    rcases h with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inl ⟨_,reach a _ rfl i⟩
    · exact Or.inr ⟨_,by unfold c; rw [glue]; exact reach b _ rfl j⟩
  intro q r hq hr
  exact swaps_on_union H hL both.1 (cx ▸ rx) (cx ▸ both.2) q r (orbit _ hq) (orbit _ hr)

end Davies.Machine.WitnessGroup
