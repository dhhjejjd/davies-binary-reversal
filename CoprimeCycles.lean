import Witness
import Balance
import Mathlib.Data.Nat.ModEq

namespace Davies.Machine

def shift {a : ℕ} (i : Fin a) (j : ℕ) : Fin a :=
  ⟨(i.val+j)%a, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem shift_comp {a : ℕ} (i : Fin a) (p q : ℕ) :
    shift (shift i p) q = shift i (p+q) := by
  apply Fin.ext
  simp [shift,Nat.mod_add_mod,Nat.add_assoc]

private theorem shift_mod {a : ℕ} (i : Fin a) {p q : ℕ} (h : Nat.ModEq a p q) :
    shift i p = shift i q := Fin.ext ((Nat.ModEq.refl i.val).add h)

private theorem shift_onto {a : ℕ} (j : ℕ) (u : Fin a) : ∃ i, shift i j = u := by
  have ha : 0 < a := Nat.zero_lt_of_lt u.isLt
  let r := j%a
  have hr : r < a := Nat.mod_lt _ ha
  refine ⟨⟨(u.val+a-r)%a,Nat.mod_lt _ ha⟩,?_⟩
  rw [shift_mod _ (show Nat.ModEq a j r by simp [Nat.ModEq,r])]
  apply Fin.ext
  simp [shift,Nat.mod_add_mod,show u.val+a-r+r=u.val+a by omega,Nat.mod_eq_of_lt u.isLt]

structure CycleCoordinates {n k : ℕ} (M : Machine (Fin n) (Fin k)) (p : Bool) (a b : ℕ) where
  coord : Fin a ⊕ Fin b ≃ Fin n
  left_step : ∀ i, M.step p (coord (.inl i)) = coord (.inl (shift i 1))
  right_step : ∀ i, M.step p (coord (.inr i)) = coord (.inr (shift i 1))

variable {n k a b : ℕ} {p : Bool} {M : Machine (Fin n) (Fin k)}

private theorem iter {d : ℕ} (v : Fin d → Fin n)
    (step : ∀ i, M.step p (v i) = v (shift i 1)) (i : Fin d) (j : ℕ) :
    M.run (v i) (List.replicate j p) = v (shift i j) := by
  induction j generalizing i with
  | zero => simp [run,shift,Nat.mod_eq_of_lt i.isLt]
  | succ j ih => rw [List.replicate_succ,run,step,ih,shift_comp,Nat.add_comm 1 j]

theorem coprime_collision_graph (c : CycleCoordinates M p a b) (hc : Nat.Coprime a b)
    (u : Fin a) (v : Fin b) : M.properColors p (c.coord (.inl u)) (c.coord (.inr v)) =
      disjointColors c.coord := by
  classical
  ext f
  simp only [properColors,disjointColors,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro prop i j
    let z := Nat.chineseRemainder hc (u.val+a-i.val) (v.val+b-j.val)
    have back {d : ℕ} (i u : Fin d) (s : ℕ) (eq : Nat.ModEq d s (u.val+d-i.val)) :
        shift i s = u := by
      rw [shift_mod i eq]
      apply Fin.ext
      simp [shift,show i.val+(u.val+d-i.val)=u.val+d by omega,Nat.mod_eq_of_lt u.isLt]
    apply prop z.val (c.coord (.inl i)) (c.coord (.inr j))
    · rw [iter _ c.left_step,back i u z.val z.property.1]
    · rw [iter _ c.right_step,back j v z.val z.property.2]
  · intro dis s r t hr ht
    obtain ⟨r,rfl⟩ := c.coord.surjective r
    obtain ⟨t,rfl⟩ := c.coord.surjective t
    cases r with
    | inr r => rw [iter _ c.right_step] at hr; have h := c.coord.injective hr; cases h
    | inl r =>
      cases t with
      | inl t => rw [iter _ c.left_step] at ht; have h := c.coord.injective ht; cases h
      | inr t => exact dis r t

private def rotation (c : CycleCoordinates M p a b) (i : Fin a) (j : Fin b) (q : Fin n) :=
  Sum.elim (fun r => M.out (c.coord (.inl (shift r i.val))))
    (fun t => M.out (c.coord (.inr (shift t j.val)))) (c.coord.symm q)

private theorem proper_rotation (c : CycleCoordinates M p a b) (hc : Nat.Coprime a b)
    (u : Fin a) (v : Fin b)
    (merge : M.step (!p) (c.coord (.inl u)) = M.step (!p) (c.coord (.inr v)))
    (f : M.Orbit) (good : f.val ∈ disjointColors c.coord) :
    ∃ i j, f.val = rotation c i j := by
  classical
  rw [← coprime_collision_graph c hc u v] at good
  have onto (s : ℕ) (q : Fin n) : ∃ r, M.run r (List.replicate s p) = q := by
    obtain ⟨q,rfl⟩ := c.coord.surjective q
    cases q with
    | inl t =>
      obtain ⟨i,hi⟩ := shift_onto s t
      exact ⟨c.coord (.inl i),by rw [iter _ c.left_step,hi]⟩
    | inr t =>
      obtain ⟨i,hi⟩ := shift_onto s t
      exact ⟨c.coord (.inr i),by rw [iter _ c.right_step,hi]⟩
  obtain ⟨s,hs⟩ := M.proper_orbit_pure p _ _ onto merge f (Finset.mem_filter.mp good).2
  refine ⟨⟨s%a,Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩,⟨s%b,Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩,?_⟩
  rw [hs]
  funext q
  obtain ⟨q,rfl⟩ := c.coord.surjective q
  cases q with
  | inl q => simp [rotation,iter _ c.left_step,shift,Nat.add_mod_mod]
  | inr q => simp [rotation,iter _ c.right_step,shift,Nat.add_mod_mod]

private theorem rotation_reflects (c : CycleCoordinates M p a b) (i : Fin a) (j : Fin b)
    (h : rotation c i j ∈ disjointColors c.coord) : M.out ∈ disjointColors c.coord := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun r t => ?_⟩
  obtain ⟨r',e₁⟩ := shift_onto i.val r
  obtain ⟨t',e₂⟩ := shift_onto j.val t
  simpa [rotation,e₁,e₂] using (Finset.mem_filter.mp h).2 r' t'

private theorem mono_three {α β : Type} (L : α → Fin 3) (R : β → Fin 3) (u : α) (v : β)
    (sep : ∀ i j, L i ≠ R j) : (∀ i, L i = L u) ∨ (∀ j, R j = R v) := by
  classical
  by_contra! h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  have h₁ := sep i j
  have h₂ := sep i v
  have h₃ := sep u j
  have h₄ := sep u v
  omega

theorem coprime_machine_bound (c : CycleCoordinates M p a b) (hc : Nat.Coprime a b)
    (u : Fin a) (v : Fin b) (hab : a < b) (hn : 7 ≤ n) (hk : 3 ≤ k)
    (merge : M.step (!p) (c.coord (.inl u)) = M.step (!p) (c.coord (.inr v))) :
    M.reachableColors.card ≤ constructionSize n k := by
  classical
  let G := disjointColors (k := k) c.coord
  let S := M.reachableColors ∩ G
  have rotations (f : Fin n → Fin k) (hf : f ∈ S) : ∃ i j, f = rotation c i j :=
    proper_rotation c hc u v merge ⟨f,(M.mem_reachable f).mp (Finset.mem_inter.mp hf).1⟩
      (Finset.mem_inter.mp hf).2
  have pure : S.card ≤ (if k=3 then b else a*b) := by
    by_cases eq : k=3
    · subst k
      simp only [if_true]
      by_cases empty : S = ∅
      · simp [empty]
      obtain ⟨f,hf⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨i,j,ef⟩ := rotations _ hf
      have out := rotation_reflects c i j (ef ▸ (Finset.mem_inter.mp hf).2)
      rcases mono_three (fun r => M.out (c.coord (.inl r))) (fun t => M.out (c.coord (.inr t)))
        u v (Finset.mem_filter.mp out).2 with mono | mono
      · let pool := Finset.univ.image (fun t : Fin b => rotation c u t)
        have sub : S ⊆ pool := by
          intro g hg
          obtain ⟨r,t,rfl⟩ := rotations _ hg
          refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,funext fun q => ?_⟩
          obtain ⟨q,rfl⟩ := c.coord.surjective q
          cases q with
          | inl q => simpa [rotation] using (mono (shift q u.val)).trans (mono (shift q r.val)).symm
          | inr q => simp [rotation]
        exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))
      · let pool := Finset.univ.image (fun r : Fin a => rotation c r v)
        have sub : S ⊆ pool := by
          intro g hg
          obtain ⟨r,t,rfl⟩ := rotations _ hg
          refine Finset.mem_image.mpr ⟨r,Finset.mem_univ _,funext fun q => ?_⟩
          obtain ⟨q,rfl⟩ := c.coord.surjective q
          cases q with
          | inl q => simp [rotation]
          | inr q => simpa [rotation] using (mono (shift q v.val)).trans (mono (shift q t.val)).symm
        exact (Finset.card_le_card sub).trans
          ((Finset.card_image_le.trans_eq (by simp : (Finset.univ : Finset (Fin a)).card=a)).trans hab.le)
    · simp only [if_neg eq]
      let pool := Finset.univ.image (fun t : Fin a × Fin b => rotation c t.1 t.2)
      have sub : S ⊆ pool := by
        intro f hf
        obtain ⟨r,t,e⟩ := rotations f hf
        exact Finset.mem_image.mpr ⟨(r,t),Finset.mem_univ _,e.symm⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))
  have sub : M.reachableColors ⊆ Gᶜ ∪ S := by
    intro f hf
    by_cases h : f ∈ G
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hf,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
  have bound := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left pure Gᶜ.card))
  have size : a+b=n := by simpa using Fintype.card_congr c.coord
  apply le_trans _ (Palette.coprime_split_bound n k a b hn hk (Nat.zero_lt_of_lt u.isLt) hab size hc)
  simpa [G,Finset.card_compl,disjoint_card] using bound

#print axioms coprime_machine_bound
end Davies.Machine
