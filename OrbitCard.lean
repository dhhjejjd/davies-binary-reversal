import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.OrderOfElement
import Reversal

namespace Davies.Machine

variable {n k : ℕ} (M : Machine (Fin n) (Fin k))

noncomputable def reachableColors : Finset (Fin n → Fin k) := by
  classical exact Finset.univ.filter (fun f => ∃ w, M.color w = f)

theorem mem_reachable (f : Fin n → Fin k) :
    f ∈ M.reachableColors ↔ ∃ w, M.color w = f := by
  classical simp [reachableColors]

noncomputable def orbitNumbering : Numbering M.Orbit M.reachableColors.card := by
  classical
  let e : M.Orbit ≃ ↥M.reachableColors :=
    Equiv.subtypeEquivRight (fun f => (M.mem_reachable f).symm)
  let d := e.trans (Fintype.equivFinOfCardEq (by simp : Fintype.card (↥M.reachableColors) = M.reachableColors.card))
  exact ⟨d,d.symm,d.symm_apply_apply,d.apply_symm_apply⟩

theorem exact_reverse_size (h : M.accessible) :
    Complexity (fun w => M.value w.reverse) M.reachableColors.card :=
  reversal_complexity M h M.orbitNumbering

theorem run_power (b : Bool) (p : Equiv.Perm (Fin n)) (hp : M.step b = p)
    (q : Fin n) (j : ℕ) : M.run q (List.replicate j b) = (p^j) q := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,run,ih,hp,pow_succ]
    rfl

noncomputable def properColors (b : Bool) (u v : Fin n) : Finset (Fin n → Fin k) := by
  classical exact Finset.univ.filter (M.Proper b u v)

theorem collision_bound (b : Bool) (p : Equiv.Perm (Fin n)) (hp : M.step b = p)
    (u v : Fin n) (merge : M.step (!b) u = M.step (!b) v) :
    M.reachableColors.card ≤ k^n - (M.properColors b u v).card + orderOf p := by
  classical
  let good := M.properColors b u v
  let pure := (Finset.range (orderOf p)).image (fun j q => M.out ((p^j) q))
  have cover : M.reachableColors ⊆ goodᶜ ∪ pure := by
    intro f hf
    by_cases h : f ∈ good
    · apply Finset.mem_union_right
      have prop : M.Proper b u v f := (Finset.mem_filter.mp h).2
      let orb : M.Orbit := ⟨f,(M.mem_reachable f).mp hf⟩
      have onto : ∀ (j : ℕ) (z : Fin n), ∃ a, M.run a (List.replicate j b) = z := by
        intro j z
        exact ⟨(p^j).symm z, (M.run_power b p hp _ j).trans ((p^j).apply_symm_apply z)⟩
      obtain ⟨j,hj⟩ := M.proper_orbit_pure b u v onto merge orb prop
      apply Finset.mem_image.mpr
      refine ⟨j % orderOf p, Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos p)), ?_⟩
      funext q
      rw [pow_mod_orderOf]
      exact (congrArg M.out (M.run_power b p hp q j)).symm.trans (congrFun hj q).symm
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr h)
  have cardPure : pure.card ≤ orderOf p := by
    exact (Finset.card_image_le).trans_eq (Finset.card_range _)
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_union_le goodᶜ pure
    _ ≤ _ := by simpa [good,Finset.card_compl] using Nat.add_le_add_left cardPure goodᶜ.card

theorem run_surjective (h : ∀ b, Function.Surjective (M.step b)) (w : Word) :
    Function.Surjective (fun q => M.run q w) := by
  induction w with
  | nil => exact Function.surjective_id
  | cons b w ih => exact ih.comp (h b)

theorem permutation_pair_bound (N : Machine (Fin n) (Fin (k+1)))
    (h : ∀ b, Function.Surjective (N.step b)) (hout : Function.Surjective N.out) :
    N.reachableColors.card ≤ (k+1)^n-k^n := by
  classical
  let lift : (Fin n → Fin k) → (Fin n → Fin (k+1)) := fun f q => (f q).succ
  let missing := Finset.univ.image lift
  have hi : Function.Injective lift := fun _ _ e => funext fun q =>
    Fin.succ_injective _ (congrFun e q)
  have subset : N.reachableColors ⊆ missingᶜ := by
    intro f hf
    apply Finset.mem_compl.mpr
    rintro hmem
    obtain ⟨w,rfl⟩ := (N.mem_reachable _).mp hf
    obtain ⟨g, _, eq⟩ := Finset.mem_image.mp hmem
    have sur : Function.Surjective (N.color w) := hout.comp (N.run_surjective h w.reverse)
    obtain ⟨q,hq⟩ := sur 0
    exact Fin.succ_ne_zero (g q) ((congrFun eq q).trans hq)
  simpa [Finset.card_compl,missing, Finset.card_image_of_injective _ hi] using
    Finset.card_le_card subset

noncomputable def properTwo (u v : Bool → Fin n) : Finset (Fin n → Fin k) := by
  classical exact Finset.univ.filter fun f => ∀ b, f (u b) ≠ f (v b)

theorem singular_pair_bound (u v : Bool → Fin n)
    (merge : ∀ b, M.step b (u b) = M.step b (v b)) :
    M.reachableColors.card ≤ k^n-(properTwo (k := k) u v).card+1 := by
  classical
  let good := properTwo (k := k) u v
  have cover : M.reachableColors ⊆ goodᶜ ∪ {M.out} := by
    intro f hf
    obtain ⟨w,rfl⟩ := (M.mem_reachable _).mp hf
    cases e : w.reverse with
    | nil => exact Finset.mem_union_right _ (Finset.mem_singleton.mpr
        (funext fun q => by simp [color, e, run]))
    | cons b t =>
      apply Finset.mem_union_left
      apply Finset.mem_compl.mpr
      intro hgood
      have ne := (Finset.mem_filter.mp hgood).2 b
      exact ne (by simp [color,e,run,merge])
  have union := Finset.card_union_le goodᶜ {M.out}
  simpa [good,Finset.card_compl] using (Finset.card_le_card cover).trans union

end Davies.Machine

namespace Davies

-- In both directions: the extremal machine theorem and an extremal orbit
-- cardinal theorem now have precisely the same mathematical content.
theorem optimal_iff_cardinal (n k : ℕ) :
    Optimal n k ↔
    (∀ M : Machine (Fin n) (Fin k), Eligible M →
      M.reachableColors.card ≤ constructionSize n k) ∧
    (∃ M : Machine (Fin n) (Fin k), Eligible M ∧
      M.reachableColors.card = constructionSize n k) := by
  constructor
  · rintro ⟨upper, M, h, achieved⟩
    constructor
    · intro N hN
      obtain ⟨m, hm, realises⟩ := upper N hN
      exact ((N.exact_reverse_size hN.1).2 m realises).trans hm
    · have exactSize := M.exact_reverse_size h.1
      exact ⟨M, h, le_antisymm (exactSize.2 _ achieved.1) (achieved.2 _ exactSize.1)⟩
  · rintro ⟨upper, M, h, achieved⟩
    constructor
    · intro N hN
      exact ⟨_, upper N hN, (N.exact_reverse_size hN.1).1⟩
    · exact ⟨M, h, achieved ▸ M.exact_reverse_size h.1⟩

end Davies
