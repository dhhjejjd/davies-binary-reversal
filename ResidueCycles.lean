import CoprimeCycles
import Mathlib.Logic.Equiv.Fin.Basic

namespace Davies.Machine

-- Position indexed by the number of steps still needed to reach u.
private def before {d : ℕ} (u t : Fin d) : Fin d :=
  ⟨(u.val+d-t.val)%d, Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)⟩

private theorem hits {d : ℕ} (u t : Fin d) (s : ℕ) :
    shift (before u t) s = u ↔ Nat.ModEq d s t.val := by
  have hit : shift (before u t) t.val = u := by
    apply Fin.ext
    simp [shift,before,Nat.mod_add_mod,show u.val+d-t.val+t.val=u.val+d by omega,
      Nat.mod_eq_of_lt u.isLt]
  constructor
  · intro h
    apply Nat.ModEq.add_left_cancel' (before u t).val
    exact congrArg Fin.val (h.trans hit.symm)
  · intro h
    apply Eq.trans _ hit
    apply Fin.ext
    exact (Nat.ModEq.refl (before u t).val).add h

private noncomputable def backwards {d : ℕ} (u : Fin d) : Fin d ≃ Fin d :=
  Equiv.ofBijective (before u) (Finite.injective_iff_bijective.mp (by
    intro t s eq
    have h := (hits u t t.val).mpr (Nat.ModEq.refl _)
    rw [eq] at h
    have m := (hits u s t.val).mp h
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt t.isLt,Nat.mod_eq_of_lt s.isLt] using m)))

variable {n k a b : ℕ} {p : Bool} {M : Machine (Fin n) (Fin k)}

theorem residue_collision (c : CycleCoordinates M p a b) (u : Fin a) (v : Fin b)
    (f : Fin n → Fin k) :
    M.Proper p (c.coord (.inl u)) (c.coord (.inr v)) f ↔
    ∀ (i : Fin a) (j : Fin b), Nat.ModEq (a.gcd b) i.val j.val →
      f (c.coord (.inl (backwards u i))) ≠ f (c.coord (.inr (backwards v j))) := by
  constructor
  · intro h i j compatible
    let s := Nat.chineseRemainder' compatible
    apply h s.val
    · rw [iter _ c.left_step]
      exact congrArg _ (congrArg Sum.inl ((hits u i s.val).mpr s.property.1))
    · rw [iter _ c.right_step]
      exact congrArg _ (congrArg Sum.inr ((hits v j s.val).mpr s.property.2))
  · intro h s q r hq hr
    obtain ⟨q,rfl⟩ := c.coord.surjective q
    obtain ⟨r,rfl⟩ := c.coord.surjective r
    cases q with
    | inr q => rw [iter _ c.right_step] at hq; cases c.coord.injective hq
    | inl q =>
      cases r with
      | inl r => rw [iter _ c.left_step] at hr; cases c.coord.injective hr
      | inr r =>
        obtain ⟨i,rfl⟩ := (backwards u).surjective q
        obtain ⟨j,rfl⟩ := (backwards v).surjective r
        rw [iter _ c.left_step] at hq
        rw [iter _ c.right_step] at hr
        have h₁ := (hits u i s).mp (Sum.inl.inj (c.coord.injective hq))
        have h₂ := (hits v j s).mp (Sum.inr.inj (c.coord.injective hr))
        exact h i j ((h₁.of_dvd (Nat.gcd_dvd_left a b)).symm.trans
          (h₂.of_dvd (Nat.gcd_dvd_right a b)))

private def index {d g : ℕ} (div : g ∣ d) :
    Fin (d/g) × Fin g ≃ Fin d :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel div))

private theorem residue {d g : ℕ} (div : g ∣ d) (w : Fin (d/g) × Fin g) :
    (index div w).val % g = w.2.val := by
  change (w.2.val+g*w.1.val)%g=w.2.val
  simp [Nat.mod_eq_of_lt w.2.isLt]

private def properBlocks {g x y : ℕ} (e : ((Fin x × Fin g) ⊕ (Fin y × Fin g)) ≃ Fin n) :=
  {f : Fin n → Fin k // ∀ r i j, f (e (.inl (i,r))) ≠ f (e (.inr (j,r)))}

private def separate {g x y : ℕ} (e : ((Fin x × Fin g) ⊕ (Fin y × Fin g)) ≃ Fin n) :
    properBlocks (k := k) e ≃ (Fin g → Bicol (Fin x) (Fin y) (Fin k)) where
  toFun f r := ⟨(fun i => f.val (e (.inl (i,r))),fun j => f.val (e (.inr (j,r)))),f.property r⟩
  invFun h := ⟨fun q => Sum.elim (fun z => (h z.2).val.1 z.1)
    (fun z => (h z.2).val.2 z.1) (e.symm q),fun r i j => by simpa using (h r).property i j⟩
  left_inv f := by
    apply Subtype.ext
    funext q
    obtain ⟨q,rfl⟩ := e.surjective q
    cases q <;> simp
  right_inv h := by funext r; apply Subtype.ext; apply Prod.ext <;> funext i <;> simp

theorem residue_count (c : CycleCoordinates M p a b) (u : Fin a) (v : Fin b) :
    (M.properColors p (c.coord (.inl u)) (c.coord (.inr v))).card =
    (bipartiteCount k (a/(a.gcd b)) (b/(a.gcd b)))^(a.gcd b) := by
  classical
  let da := Nat.gcd_dvd_left a b
  let db := Nat.gcd_dvd_right a b
  let e := (Equiv.sumCongr ((index da).trans (backwards u))
    ((index db).trans (backwards v))).trans c.coord
  have iff (f : Fin n → Fin k) : f ∈ M.properColors p (c.coord (.inl u)) (c.coord (.inr v)) ↔
      ∀ r i j, f (e (.inl (i,r))) ≠ f (e (.inr (j,r))) := by
    simp only [properColors,Finset.mem_filter,Finset.mem_univ,true_and,residue_collision]
    constructor
    · intro h r i j
      exact h (index da (i,r)) (index db (j,r)) ((residue da (i,r)).trans (residue db (j,r)).symm)
    · intro h i j m
      obtain ⟨⟨i,r⟩,rfl⟩ := (index da).surjective i
      obtain ⟨⟨j,t⟩,rfl⟩ := (index db).surjective j
      change _ % _ = _ % _ at m
      rw [residue,residue] at m
      cases Fin.ext m
      exact h r i j
  let eqv := (Equiv.subtypeEquivRight iff).trans (separate e)
  rw [count_eq_graphCount,graphCount]
  have h := Nat.card_congr eqv
  simpa [Nat.card_fun] using h

#print axioms residue_count

theorem residue_orbit_bound (c : CycleCoordinates M p a b) (u : Fin a) (v : Fin b)
    (merge : M.step (!p) (c.coord (.inl u)) = M.step (!p) (c.coord (.inr v))) :
    M.reachableColors.card ≤ k^n -
      (bipartiteCount k (a/a.gcd b) (b/a.gcd b))^(a.gcd b) + a.lcm b := by
  classical
  let P (s : ℕ) := fun q => M.out (M.run q (List.replicate s p))
  let good := M.properColors p (c.coord (.inl u)) (c.coord (.inr v))
  let pure := (Finset.range (a.lcm b)).image P
  have onto (s : ℕ) (q : Fin n) : ∃ r, M.run r (List.replicate s p) = q := by
    obtain ⟨q,rfl⟩ := c.coord.surjective q
    cases q with
    | inl t =>
      obtain ⟨i,h⟩ := shift_onto s t
      exact ⟨c.coord (.inl i),by rw [iter _ c.left_step,h]⟩
    | inr t =>
      obtain ⟨i,h⟩ := shift_onto s t
      exact ⟨c.coord (.inr i),by rw [iter _ c.right_step,h]⟩
  have cover : M.reachableColors ⊆ goodᶜ ∪ pure := by
    intro f hf
    by_cases hg : f ∈ good
    · apply Finset.mem_union_right
      let o : M.Orbit := ⟨f,(M.mem_reachable f).mp hf⟩
      obtain ⟨s,h⟩ := M.proper_orbit_pure p _ _ onto merge o (Finset.mem_filter.mp hg).2
      have pos := Nat.lcm_pos (Nat.zero_lt_of_lt u.isLt) (Nat.zero_lt_of_lt v.isLt)
      refine Finset.mem_image.mpr ⟨s%(a.lcm b),Finset.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
      change f = P s at h
      rw [h]
      have mod : Nat.ModEq (a.lcm b) (s%(a.lcm b)) s := by simp [Nat.ModEq]
      funext q
      obtain ⟨q,rfl⟩ := c.coord.surjective q
      cases q with
      | inl i => simp only [P,iter _ c.left_step,shift_mod i (mod.of_dvd (Nat.dvd_lcm_left a b))]
      | inr i => simp only [P,iter _ c.right_step,shift_mod i (mod.of_dvd (Nat.dvd_lcm_right a b))]
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hg)
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have card : pure.card ≤ a.lcm b := Finset.card_image_le.trans_eq (Finset.card_range _)
  simpa [good,Finset.card_compl,residue_count] using bound.trans (Nat.add_le_add_left card goodᶜ.card)

theorem two_block_machine_bound (s : ℕ) (hs : 32 ≤ s) (hk : 5 ≤ k)
    (c : CycleCoordinates M p (2*s) (2*s+2)) (u : Fin (2*s)) (v : Fin (2*s+2))
    (merge : M.step (!p) (c.coord (.inl u)) = M.step (!p) (c.coord (.inr v))) :
    M.reachableColors.card ≤ constructionSize n k := by
  have dim := Fintype.card_congr c.coord
  simp only [Fintype.card_sum,Fintype.card_fin] at dim
  have gd : Nat.gcd (2*s) (2*s+2) = 2 := by
    rw [Nat.add_comm (2*s) 2, Nat.gcd_add_self_right]
    simp
  have lc := Nat.gcd_mul_lcm (2*s) (2*s+2)
  rw [gd] at lc
  have bound := residue_orbit_bound c u v merge
  rw [gd,show (2*s)/2=s by omega,show (2*s+2)/2=s+1 by omega,
    show Nat.lcm (2*s) (2*s+2)=2*s*(s+1) by nlinarith [lc]] at bound
  apply bound.trans
  rw [show n=4*s+2 by omega]
  have pair := two_block_count k s (by omega)
  simp only [← count_eq_graphCount] at pair
  have lp : leftPart (4*s+2) = 2*s-1 := by unfold leftPart; split <;> (try split) <;> omega
  simp only [constructionSize,lp,show 4*s+2-(2*s-1)=2*s+3 by omega,
    if_neg (by omega : k ≠ 3)]
  apply Nat.add_le_add (Nat.sub_le_sub_left pair _) _
  rw [Nat.sub_mul, Nat.one_mul]
  apply Nat.le_sub_of_add_le
  nlinarith

#print axioms two_block_machine_bound
end Davies.Machine
