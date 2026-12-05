import OrbitCard
import Bipartite

namespace Davies.Machine

theorem minimal_of_separation {n k : ℕ} (M : Machine (Fin n) (Fin k))
    (acc : M.accessible)
    (sep : ∀ q r, q ≠ r → ∃ w, M.out (M.run q w) ≠ M.out (M.run r w)) :
    Complexity M.value n := by
  constructor
  · exact ⟨M,fun _ => rfl⟩
  · rintro m ⟨N,corr⟩
    let w := fun q => Classical.choose (acc q)
    have hw (q) : M.run M.initial (w q) = q := Classical.choose_spec (acc q)
    apply fin_injection_bound (fun q => N.run N.initial (w q))
    intro q r e
    by_contra neq
    obtain ⟨t,diff⟩ := sep q r neq
    have same : N.value (w q ++ t) = N.value (w r ++ t) := by simp only [value,run_append,e]
    rw [corr, corr] at same
    exact diff (by simpa only [value,run_append,hw] using same)

variable {l m n k : ℕ}

noncomputable def disjointColors (e : Fin l ⊕ Fin m ≃ Fin n) :
    Finset (Fin n → Fin k) := by
  classical exact Finset.univ.filter fun f => ∀ i j, f (e (.inl i)) ≠ f (e (.inr j))

private def sides (e : Fin l ⊕ Fin m ≃ Fin n) :
    ↥(disjointColors (k := k) e) ≃ Bicol (Fin l) (Fin m) (Fin k) where
  toFun f := ⟨(fun i => f.val (e (.inl i)), fun j => f.val (e (.inr j))),
    (Finset.mem_filter.mp f.property).2⟩
  invFun p := ⟨fun q => Sum.elim p.val.1 p.val.2 (e.symm q), by
    classical
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,fun i j => by simpa using p.property i j⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext q
    obtain ⟨q,rfl⟩ := e.surjective q
    cases q <;> simp
  right_inv p := by ext <;> simp

theorem disjoint_card (e : Fin l ⊕ Fin m ≃ Fin n) :
    (disjointColors (k := k) e).card = bipartiteCount k l m := by
  rw [count_eq_graphCount, graphCount, ← Nat.card_congr (sides e)]
  simp

-- These are the two orbit properties that a concrete pair of generators and
-- its output map must establish. Here they imply the claimed exact count.
theorem witness_count (M : Machine (Fin n) (Fin k)) (e : Fin l ⊕ Fin m ≃ Fin n)
    (G : ℕ) (cover : (disjointColors e)ᶜ ⊆ M.reachableColors)
    (pure : (M.reachableColors ∩ disjointColors e).card = G) :
    M.reachableColors.card = k^n - bipartiteCount k l m + G := by
  classical
  let good := disjointColors (k := k) e
  have h : M.reachableColors \ good = goodᶜ := by
    ext f
    constructor
    · intro h
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2
    · intro h
      exact Finset.mem_sdiff.mpr ⟨cover h,Finset.mem_compl.mp h⟩
  have card := Finset.card_sdiff_add_card_inter M.reachableColors good
  rw [h,Finset.card_compl,pure] at card
  simpa [good,disjoint_card] using card.symm

theorem witness_minimal (M : Machine (Fin n) (Fin k)) (e : Fin l ⊕ Fin m ≃ Fin n)
    (hl : 2 ≤ l) (hm : 2 ≤ m) (hk : 2 ≤ k) (acc : M.accessible)
    (cover : (disjointColors e)ᶜ ⊆ M.reachableColors) : Complexity M.value n := by
  classical
  apply M.minimal_of_separation acc
  intro q r ne
  let f := fun z : Fin n => if z = q then (⟨1,by omega⟩ : Fin k) else ⟨0,by omega⟩
  have avoid {d : ℕ} (hd : 2 ≤ d) (a : Fin d → Fin n) (ha : Function.Injective a) :
      ∃ i, a i ≠ q := by
    let u : Fin d := ⟨0,by omega⟩
    let v : Fin d := ⟨1,by omega⟩
    by_cases h : a u = q
    · exact ⟨v, fun hv => (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val (ha (hv.trans h.symm)))⟩
    · exact ⟨u,h⟩
  obtain ⟨i,hi⟩ := avoid hl (fun i => e (.inl i)) (e.injective.comp Sum.inl_injective)
  obtain ⟨j,hj⟩ := avoid hm (fun j => e (.inr j)) (e.injective.comp Sum.inr_injective)
  have hf : f ∈ (disjointColors e)ᶜ := by
    apply Finset.mem_compl.mpr
    intro h
    apply (Finset.mem_filter.mp h).2 i j
    simp [f,hi,hj]
  obtain ⟨w,hw⟩ := (M.mem_reachable _).mp (cover hf)
  refine ⟨w.reverse, ?_⟩
  change M.color w q ≠ M.color w r
  rw [hw]
  simp only [f, if_pos rfl, if_neg (Ne.symm ne)]
  intro bad
  exact (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val bad)

end Davies.Machine
