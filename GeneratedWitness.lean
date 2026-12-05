import OverlapCycles

namespace Davies.Machine
open Equiv Equiv.Perm WitnessGroup
variable {n k l m : ℕ}

/-- Rotate the two cycles independently by a single positive-word power. -/
private theorem separateTime {A : Machine (Fin n) (Fin k)} (c : CycleCoordinates A false l m)
    (hc : Nat.Coprime l m) (a b : ℕ) : ∃ w,
    (∀ i, A.run (c.coord (.inl i)) w = c.coord (.inl (shift i a))) ∧
    (∀ j, A.run (c.coord (.inr j)) w = c.coord (.inr (shift j b))) := by
  let t := Nat.chineseRemainder hc a b
  refine ⟨List.replicate t.val false,fun i => ?_,fun j => ?_⟩
  · rw [iter _ c.left_step,shift_mod i t.prop.1]
  · rw [iter _ c.right_step,shift_mod j t.prop.2]

theorem davies_permutations (e : Fin l ⊕ Fin m ≃ Fin n)
    (hl : 2 ≤ l) (hm : l < m) (hk : 3 ≤ k) (hkn : k < l+m) (hc : Nat.Coprime l m) :
    PermutesComplement (daviesWitness e hl hm hk hkn) (e (.inr ⟨m-1,by omega⟩)) := by
  classical
  let A := daviesWitness e hl hm hk hkn
  let hole := e (.inr ⟨m-1,by omega⟩)
  let H := wordSubgroup A id hole
  let c : CycleCoordinates A false l m := ⟨e,fun i => by simp [A,daviesWitness],
    fun j => by simp [A,daviesWitness]⟩
  let a : Fin l ↪ Fin n := ⟨fun i => e (.inl i),e.injective.comp Sum.inl_injective⟩
  let z : Fin l := ⟨0,by omega⟩
  let bfun (j : Fin m) := if j.val=0 then a z else e (.inr ⟨j.val-1,by omega⟩)
  have bi : Function.Injective bfun := by
    intro i j eq
    unfold bfun at eq
    split_ifs at eq <;> simp_all [a,Fin.ext_iff]; omega
  let b : Fin m ↪ Fin n := ⟨bfun,bi⟩
  have glue : a z=b ⟨0,by omega⟩ := by simp [b,bfun]
  have meet (i : Fin l) (j : Fin m) (eq : a i=b j) : i.val=0 ∧ j.val=0 := by
    change a i=bfun j at eq
    unfold bfun at eq
    split_ifs at eq <;> simp_all [a,z,Fin.ext_iff]
  have fixedL (j : Fin m) : chartCycle a (e (.inr j)) = e (.inr j) := by
    apply chart_fixed; rintro ⟨i,eq⟩; simp [a] at eq
  have fixedR (i : Fin l) (hi : i.val≠0) : chartCycle b (a i) = a i := by
    apply chart_fixed; rintro ⟨j,eq⟩; exact hi (meet _ _ eq.symm).1
  have missing : hole ∉ Set.range b := by
    rintro ⟨j,eq⟩
    change bfun j=hole at eq
    unfold bfun at eq
    split_ifs at eq <;> simp_all [hole,a,Fin.ext_iff]; omega
  have hL : chartCycle a ∈ H := by
    obtain ⟨w,left,right⟩ := separateTime c hc 1 0
    refine ⟨fixedL _,w,fun q _ => ?_⟩
    obtain ⟨q,rfl⟩ := e.surjective q
    cases q with
    | inl i => exact (left i).trans (chart_step a i).symm
    | inr j => simpa [c,shift,Nat.mod_eq_of_lt j.isLt,fixedL] using right j
  let T := if h : 2<l ∧ m%2=1 then swap (a ⟨1,hl⟩) (a ⟨2,h.1⟩) else (1 : Perm (Fin n))
  have tRight (j : Fin m) : T (e (.inr j))=e (.inr j) := by
    dsimp [T]; split <;> simp [a,swap_apply_def]
  have tZero : T (a z)=a z := by
    dsimp [T]; split <;> simp [a,z,swap_apply_def,Fin.ext_iff]
  have betaLeft (i : Fin l) (hi : i.val≠0) : A.step true (a i)=T (a i) := by
    simp only [A,daviesWitness,a,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,if_neg hi,T]
    split_ifs <;> simp_all [swap_apply_def,Fin.ext_iff]
  have hV : T*chartCycle b ∈ H := by
    obtain ⟨w,left,right⟩ := separateTime c hc 0 1
    refine ⟨by rw [mul_apply,chart_fixed b missing]; exact tRight _,w++[true],fun q hq => ?_⟩
    change A.run q (w++[true]) = T (chartCycle b q)
    rw [run_append]
    obtain ⟨q,rfl⟩ := e.surjective q
    cases q with
    | inl i =>
      have first : A.run (a i) w = a i := by simpa [c,a,shift,Nat.mod_eq_of_lt i.isLt] using left i
      change A.step true (A.run (a i) w) = T (chartCycle b (a i))
      rw [first]
      by_cases zero : i.val=0
      · have eq : i=z := Fin.ext zero
        rw [eq,glue,chart_step]
        have dest : b (shift ⟨0,by omega⟩ 1)=e (.inr ⟨0,by omega⟩) := by
          simp [b,bfun,shift,Nat.mod_eq_of_lt (show 1<m by omega)]
        rw [dest,tRight,← glue]
        simp [A,a,z,daviesWitness]
      · rw [fixedR i zero,betaLeft i zero]
    | inr j =>
      have short : j.val+1<m := by
        by_contra! bad
        exact hq (congrArg (fun r => e (.inr r)) (Fin.ext (show j.val=m-1 by omega)))
      let i : Fin m := ⟨j.val+1,short⟩
      have eq : b i=e (.inr j) := by simp [b,bfun,i]
      have first : A.run (e (.inr j)) w=e (.inr i) :=
        (right j).trans (congrArg (fun x => e (.inr x)) (Fin.ext (Nat.mod_eq_of_lt short)))
      change A.step true (A.run (e (.inr j)) w)=T (chartCycle b (e (.inr j)))
      rw [first,← eq,chart_step]
      by_cases last : i.val+1=m
      · have dest : shift i 1=⟨0,by omega⟩ := Fin.ext (by simp [shift,last])
        rw [dest,← glue,tZero]; simp [A,daviesWitness,last,a,z]
      · have less : i.val+1<m := by omega
        have dest : b (shift i 1)=e (.inr i) := by simp [b,bfun,shift,Nat.mod_eq_of_lt less]
        rw [dest,tRight]; simp [A,daviesWitness,last]
  have V : (if h : 2<l ∧ m%2=1 then swap (a ⟨1,hl⟩) (a ⟨2,h.1⟩)*chartCycle b
      else chartCycle b) ∈ H := by
    dsimp [T] at hV; split <;> rename_i h <;> simpa [h] using hV
  have cover (q : Fin n) (hq : q≠hole) : q ∈ Set.range a ∪ Set.range b := by
    obtain ⟨q,rfl⟩ := e.surjective q
    cases q with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr j =>
      have short : j.val+1<m := by
        by_contra! bad; exact hq (congrArg (fun r => e (.inr r)) (Fin.ext (show j.val=m-1 by omega)))
      exact Or.inr ⟨⟨j.val+1,short⟩,by simp [b,bfun]⟩
  let D := {q : Fin n // q≠hole}
  change ∀ P : Perm D, ∃ w, ∀ q : D, A.run q.val w = (P q).val
  intro P
  induction P using swap_induction_on with
  | one => exact ⟨[],fun _ => rfl⟩
  | swap_mul P x y _ ih =>
    obtain ⟨w,hw⟩ := ih
    have mem := chart_swaps H a b hl hm glue meet hL V x.val y.val (cover _ x.property) (cover _ y.property)
    obtain ⟨_,v,hv⟩ := mem
    refine ⟨w++v,fun q => ?_⟩
    rw [run_append,hw]
    apply (hv (P q).val (P q).property).trans
    change swap x.val y.val (P q).val = (swap x y (P q)).val
    exact (Subtype.val_injective.map_swap x y (P q)).symm

theorem davies_full_complement (e : Fin l ⊕ Fin m ≃ Fin n)
    (hl : 2 ≤ l) (hm : l<m) (hk : 3 ≤ k) (hkn : k<l+m) (hc : Nat.Coprime l m) :
    FullOnComplement (daviesWitness e hl hm hk hkn) (e (.inr ⟨m-1,by omega⟩)) :=
  davies_full_of_permutations e hl hm hk hkn (davies_permutations e hl hm hk hkn hc)

theorem witness_generation (hn : 7 ≤ n) (hk : 3 ≤ k) (hkn : k<n) :
    WitnessGeneration n k hn hk hkn := by
  unfold WitnessGeneration extremalWitness
  apply davies_generation_of_complement
  · exact (Palette.nearest_split n hn).2.2
  · apply davies_full_complement
    exact (Palette.nearest_split n hn).2.2

theorem attained_lower_bound (hn : 7 ≤ n) (hk : 3 ≤ k) (hkn : k<n) :
    ∃ M : Machine (Fin n) (Fin k), Eligible M ∧
      Complexity (fun w => M.value w.reverse) (constructionSize n k) :=
  lower_of_generation hn hk hkn (witness_generation hn hk hkn)

#print axioms davies_full_complement
#print axioms witness_generation
#print axioms attained_lower_bound
end Davies.Machine
