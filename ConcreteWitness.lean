import CoprimeCycles

namespace Davies.Machine

variable {l m n k : ℕ}

/-- Zero-based generators of Krawetz, Section 3.3.2. The optional swap depends on the right cycle length.
The output palettes have size t and k-t. -/
def daviesWitness (e : Fin l ⊕ Fin m ≃ Fin n) (hl : 2 ≤ l) (hm : l < m)
    (hk : 3 ≤ k) (hkn : k < l+m) : Machine (Fin n) (Fin k) where
  initial := e (.inl ⟨0,by omega⟩)
  step b q := e (match b, e.symm q with
    | false, .inl i => .inl (shift i 1)
    | false, .inr j => .inr (shift j 1)
    | true, .inl i =>
      if i.val = 0 then .inr ⟨0,by omega⟩
      else if h : 2 < l ∧ m % 2 = 1 ∧ i.val = 1 then .inl ⟨2,by omega⟩
      else if 2 < l ∧ m % 2 = 1 ∧ i.val = 2 then .inl ⟨1,by omega⟩
      else .inl i
    | true, .inr j => if j.val+1=m then .inl ⟨0,by omega⟩ else .inr j)
  out q :=
    let t := if k = 3 then 1 else min l (k-2)
    match e.symm q with
    | .inl i => ⟨min i.val (t-1), by dsimp [t]; split <;> omega⟩
    | .inr j => ⟨t + min j.val (k-t-1), by dsimp [t]; split <;> omega⟩

variable (e : Fin l ⊕ Fin m ≃ Fin n) (hl : 2 ≤ l) (hm : l < m)
    (hk : 3 ≤ k) (hkn : k < l+m)

private abbrev W : Machine (Fin n) (Fin k) := daviesWitness e hl hm hk hkn

theorem davies_accessible : (W e hl hm hk hkn).accessible := by
  let M := W e hl hm hk hkn
  have walk {d : ℕ} (a : Fin d → Fin n) (z : Fin d) (hz : z.val = 0)
      (step : ∀ i, M.step false (a i) = a (shift i 1)) (i : Fin d) :
      M.run (a z) (List.replicate i.val false) = a i := by
    rw [iter a step]; congr 1; apply Fin.ext; simp [shift,hz,Nat.mod_eq_of_lt i.isLt]
  intro q
  obtain ⟨i,rfl⟩ := e.surjective q
  cases i with
  | inl i =>
    exact ⟨_,walk (fun x => e (.inl x)) ⟨0,by omega⟩ rfl
      (fun x => by simp [M,daviesWitness]) i⟩
  | inr i =>
    refine ⟨true :: List.replicate i.val false,?_⟩
    change M.run (M.step true M.initial) _ = _
    have cross : M.step true M.initial = e (.inr ⟨0,by omega⟩) := by simp [M,daviesWitness]
    rw [cross]
    exact walk (fun x => e (.inr x)) ⟨0,by omega⟩ rfl (fun x => by simp [M,daviesWitness]) i

/-- Each color has a representative outside the last right state. -/
theorem davies_section (c : Fin k) : ∃ q, (W e hl hm hk hkn).out q = c ∧
    q ≠ e (.inr ⟨m-1,by omega⟩) := by
  let t := if k=3 then 1 else min l (k-2)
  have bounds : 0 < t ∧ t ≤ l ∧ k-t < m ∧ t < k := by dsimp [t]; split <;> omega
  by_cases h : c.val < t
  · refine ⟨e (.inl ⟨c.val,by omega⟩),?_,fun eq => by cases e.injective eq⟩
    apply Fin.ext
    simp only [W,daviesWitness,Equiv.symm_apply_apply]
    change min c.val (t-1) = c.val
    omega
  · let j : Fin m := ⟨c.val-t,by omega⟩
    refine ⟨e (.inr j),?_,?_⟩
    · apply Fin.ext
      simp only [W,daviesWitness,Equiv.symm_apply_apply]
      change t + min (c.val-t) (k-t-1) = c.val
      omega
    · intro eq
      have val := congrArg Fin.val (Sum.inr.inj (e.injective eq))
      change c.val-t=m-1 at val
      omega

/-- The singular part of the Holzer–König generation theorem, in word semantics. -/
def GeneratesCrossMaps (M : Machine (Fin n) (Fin k)) (e : Fin l ⊕ Fin m ≃ Fin n) :=
  ∀ f : Fin n → Fin n, (∃ i j, f (e (.inl i)) = f (e (.inr j))) →
    (∃ j, ∀ q, f q ≠ e (.inr j)) → ∃ w, ∀ q, M.run q w = f q

theorem davies_cover (gen : GeneratesCrossMaps (W e hl hm hk hkn) e) :
    (disjointColors e)ᶜ ⊆ (W e hl hm hk hkn).reachableColors := by
  classical
  intro f hf
  have h := Finset.mem_compl.mp hf
  simp [disjointColors] at h
  obtain ⟨i,j,eq⟩ := h
  choose rep color avoid using davies_section e hl hm hk hkn
  obtain ⟨w,hw⟩ := gen (rep ∘ f) ⟨i,j,congrArg rep eq⟩ ⟨_,fun q => avoid (f q)⟩
  apply (mem_reachable _ _).mpr
  exact ⟨w.reverse, funext fun q => by simp [Machine.color,hw,color]⟩

theorem davies_eligible (gen : GeneratesCrossMaps (W e hl hm hk hkn) e) :
    Eligible (W e hl hm hk hkn) := by
  have acc := davies_accessible e hl hm hk hkn
  exact ⟨acc,fun c => (davies_section e hl hm hk hkn c).imp (fun _ h => h.1),
    witness_minimal _ e hl (by omega) (by omega) acc (davies_cover e hl hm hk hkn gen)⟩





private def witnessCoords : CycleCoordinates (W e hl hm hk hkn) false l m where
  coord := e
  left_step i := by simp [W,daviesWitness]
  right_step j := by simp [W,daviesWitness]

private theorem marker_period {d : ℕ} (hd : 0 < d) {i j : ℕ}
    (mark : ∀ r : Fin d, (shift r i).val = 0 → (shift r j).val = 0) : Nat.ModEq d i j := by
  obtain ⟨r,hr⟩ := shift_onto i (⟨0,hd⟩ : Fin d)
  have hi := congrArg Fin.val hr
  exact Nat.ModEq.add_left_cancel' r.val (hi.trans (mark r hi).symm)

theorem davies_pure_lower (hc : Nat.Coprime l m) :
    (if k=3 then m else l*m) ≤
    ((W e hl hm hk hkn).reachableColors ∩ disjointColors e).card := by
  classical
  let M := W e hl hm hk hkn
  let c := witnessCoords e hl hm hk hkn
  let t := if k=3 then 1 else min l (k-2)
  have bounds : 0<t ∧ t≤l ∧ t+2≤k ∧ (k≠3 → 2≤t) := by dsimp [t]; split <;> omega
  let rot (s : ℕ) (q : Fin n) := M.out (M.run q (List.replicate s false))
  have left (s) (i : Fin l) : (rot s (e (.inl i))).val = min (shift i s).val (t-1) := by
    unfold rot
    rw [show M.run (e (.inl i)) (List.replicate s false) = e (.inl (shift i s)) from iter _ c.left_step i s]
    simp [M,daviesWitness,t]
  have right (s) (j : Fin m) : (rot s (e (.inr j))).val = t+min (shift j s).val (k-t-1) := by
    unfold rot
    rw [show M.run (e (.inr j)) (List.replicate s false) = e (.inr (shift j s)) from iter _ c.right_step j s]
    simp [M,daviesWitness,t]
  let G := M.reachableColors ∩ disjointColors e
  have mem (s) : rot s ∈ G := by
    apply Finset.mem_inter.mpr
    constructor
    · apply (M.mem_reachable _).mpr
      exact ⟨(List.replicate s false).reverse,funext fun q => by simp [Machine.color,rot]⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,fun i j eq => ?_⟩
      have h := congrArg Fin.val eq
      rw [left,right] at h
      omega
  let d := if k=3 then m else l*m
  let f (i : Fin d) : ↥G := ⟨rot i.val,mem _⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : rot i.val = rot j.val := congrArg Subtype.val eq
    have rmod : Nat.ModEq m i.val j.val := by
      apply marker_period (by omega)
      intro r hr
      have h := congrArg Fin.val (congrFun same (e (.inr r)))
      rw [right,right,hr] at h
      omega
    apply Fin.ext
    by_cases h3 : k = 3
    · exact rmod.eq_of_lt_of_lt (by simpa [d,h3] using i.isLt) (by simpa [d,h3] using j.isLt)
    · have lmod : Nat.ModEq l i.val j.val := by
        apply marker_period (by omega)
        intro r hr
        have h := congrArg Fin.val (congrFun same (e (.inl r)))
        rw [left,left,hr] at h
        have := bounds.2.2.2 h3
        omega
      have both := Nat.mod_lcm lmod rmod
      rw [hc.lcm_eq_mul] at both
      exact both.eq_of_lt_of_lt (by simpa [d,h3] using i.isLt) (by simpa [d,h3] using j.isLt)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- With generation proved, the concrete machine attains the extremal split. -/
theorem davies_witness_exact (hn : 7 ≤ n) (split : l = leftPart n) (hc : Nat.Coprime l m)
    (gen : GeneratesCrossMaps (W e hl hm hk hkn) e) :
    Eligible (W e hl hm hk hkn) ∧
      Complexity (fun w => (W e hl hm hk hkn).value w.reverse) (constructionSize n k) := by
  let M := W e hl hm hk hkn
  let c := witnessCoords e hl hm hk hkn
  have merge : M.step true (e (.inl ⟨0,by omega⟩)) = M.step true (e (.inr ⟨0,by omega⟩)) := by
    simp [M,daviesWitness,show 1 ≠ m by omega]
  have upper := coprime_machine_bound c hc ⟨0,by omega⟩ ⟨0,by omega⟩ hm hn hk merge
  have size : l+m=n := by simpa using Fintype.card_congr e
  have count := witness_count M e _ (davies_cover e hl hm hk hkn gen) rfl
  have lo := davies_pure_lower e hl hm hk hkn hc
  have lower : constructionSize n k ≤ M.reachableColors.card := by
    rw [count]
    simpa [constructionSize,← split,show n-l=m by omega,M] using
      Nat.add_le_add_left lo (k^n-bipartiteCount k l m)
  have exactSize := M.exact_reverse_size (davies_accessible e hl hm hk hkn)
  rw [Nat.le_antisymm upper lower] at exactSize
  exact ⟨davies_eligible e hl hm hk hkn gen,exactSize⟩

private theorem split_size (n : ℕ) (hn : 7 ≤ n) : leftPart n + (n-leftPart n) = n := by
  have := (Palette.nearest_split n hn).2.1
  omega

private def splitEquiv (n : ℕ) (hn : 7 ≤ n) :
    Fin (leftPart n) ⊕ Fin (n-leftPart n) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (split_size n hn))

def extremalWitness (n k : ℕ) (hn : 7 ≤ n) (hk : 3 ≤ k) (hkn : k < n) :
    Machine (Fin n) (Fin k) :=
  daviesWitness (splitEquiv n hn) (Palette.nearest_split n hn).1
    (Palette.nearest_split n hn).2.1 hk (by rwa [split_size n hn])

/-- The remaining generation statement involves only the explicit transitions at n,k. -/
def WitnessGeneration (n k : ℕ) (hn : 7 ≤ n) (hk : 3 ≤ k) (hkn : k < n) : Prop :=
  GeneratesCrossMaps (extremalWitness n k hn hk hkn) (splitEquiv n hn)

theorem lower_of_generation (hn : 7 ≤ n) (hk : 3 ≤ k) (hkn : k < n)
    (gen : WitnessGeneration n k hn hk hkn) :
    ∃ M : Machine (Fin n) (Fin k), Eligible M ∧
      Complexity (fun w => M.value w.reverse) (constructionSize n k) := by
  obtain ⟨hl,hm,hc⟩ := Palette.nearest_split n hn
  exact ⟨extremalWitness n k hn hk hkn, davies_witness_exact (splitEquiv n hn)
    hl hm hk (by rwa [split_size n hn]) hn rfl hc gen⟩

#print axioms lower_of_generation
end Davies.Machine
