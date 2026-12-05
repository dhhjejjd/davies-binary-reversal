import ConcreteWitness
import Mathlib.Logic.Equiv.Fintype

namespace Davies.Machine

variable {n k l m : ℕ} {M : Machine (Fin n) (Fin k)} {p : Bool}

/-- A power of the permutation letter moves one prescribed point on each cycle. -/
private theorem align (c : CycleCoordinates M p l m) (hc : Nat.Coprime l m)
    (i u : Fin l) (j v : Fin m) :
    ∃ (w : Word) (P : Equiv.Perm (Fin n)), (∀ q, M.run q w = P q) ∧
      P (c.coord (.inl i)) = c.coord (.inl u) ∧ P (c.coord (.inr j)) = c.coord (.inr v) := by
  let t := Nat.chineseRemainder hc (u.val+l-i.val) (v.val+m-j.val)
  let w := List.replicate t.val p
  have onto : Function.Surjective (fun q => M.run q w) := by
    intro z
    obtain ⟨z,rfl⟩ := c.coord.surjective z
    cases z with
    | inl a =>
      obtain ⟨r,hr⟩ := shift_onto t.val a
      exact ⟨_,(iter _ c.left_step r t.val).trans (congrArg (fun x => c.coord (.inl x)) hr)⟩
    | inr b =>
      obtain ⟨r,hr⟩ := shift_onto t.val b
      exact ⟨_,(iter _ c.right_step r t.val).trans (congrArg (fun x => c.coord (.inr x)) hr)⟩
  let P := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp onto)
  have hit {d} (x y : Fin d) (h : Nat.ModEq d t.val (y.val+d-x.val)) : shift x t.val = y := by
    rw [shift_mod _ h]
    apply Fin.ext
    simp [shift,show x.val+(y.val+d-x.val)=y.val+d by omega,Nat.mod_eq_of_lt y.isLt]
  refine ⟨w,P,fun _ => rfl,?_,?_⟩
  · exact (iter _ c.left_step i t.val).trans (congrArg (fun x => c.coord (.inl x)) (hit i u t.prop.1))
  · exact (iter _ c.right_step j t.val).trans (congrArg (fun x => c.coord (.inr x)) (hit j v t.prop.2))

/-- The collision and the omitted image point may all be fixed before proving generation. -/
theorem generation_iff_fixed (c : CycleCoordinates M p l m) (hc : Nat.Coprime l m)
    (u : Fin l) (v h : Fin m) :
    GeneratesCrossMaps M c.coord ↔ ∀ f : Fin n → Fin n,
      f (c.coord (.inl u)) = f (c.coord (.inr v)) →
      (∀ q, f q ≠ c.coord (.inr h)) → ∃ w, ∀ q, M.run q w = f q := by
  constructor
  · intro gen f eq miss
    exact gen f ⟨u,v,eq⟩ ⟨h,miss⟩
  · intro fixed f ⟨i,j,eq⟩ ⟨r,miss⟩
    obtain ⟨a,P,ha,hi,hj⟩ := align c hc i u j v
    obtain ⟨b,S,hb,_,hr⟩ := align c hc u u h r
    let g (q : Fin n) := S.symm (f (P.symm q))
    obtain ⟨w,hw⟩ := fixed g (by simp [g,← hi,← hj,eq]) (by
      intro q bad
      apply miss (P.symm q)
      rw [← hr,← bad]; simp [g])
    refine ⟨a ++ w ++ b,fun q => ?_⟩
    simp only [run_append,ha,hw,hb,g,P.symm_apply_apply,S.apply_symm_apply]



/-- Word realization of the full transformation monoid on the complement of one point. -/
def FullOnComplement (A : Machine (Fin n) (Fin k)) (hole : Fin n) :=
  ∀ g : {q // q ≠ hole} → {q // q ≠ hole}, ∃ w, ∀ q, A.run q.val w = (g q).val

theorem davies_generation_of_complement (e : Fin l ⊕ Fin m ≃ Fin n)
    (hl : 2 ≤ l) (hm : l < m) (hk : 3 ≤ k) (hkn : k < l+m) (hc : Nat.Coprime l m)
    (full : FullOnComplement (daviesWitness e hl hm hk hkn) (e (.inr ⟨m-1,by omega⟩))) :
    GeneratesCrossMaps (daviesWitness e hl hm hk hkn) e := by
  classical
  let A := daviesWitness e hl hm hk hkn
  let c : CycleCoordinates A false l m := ⟨e,fun i => by simp [A,daviesWitness],
    fun j => by simp [A,daviesWitness]⟩
  let u : Fin l := ⟨0,by omega⟩
  let v : Fin m := ⟨0,by omega⟩
  let h : Fin m := ⟨m-1,by omega⟩
  let hole := e (.inr h)
  apply (generation_iff_fixed c hc u v h).mpr
  intro f merged omitted
  change f (e (.inl u)) = f (e (.inr v)) at merged
  have nohole (q) : A.step true q ≠ hole := by
    obtain ⟨q,rfl⟩ := e.surjective q
    cases q with
    | inl i =>
      simp only [A,daviesWitness,Equiv.symm_apply_apply,hole]
      split_ifs <;> simp [h,Fin.ext_iff]; omega
    | inr j =>
      simp only [A,daviesWitness,Equiv.symm_apply_apply,hole]
      split_ifs <;> simp_all [h,Fin.ext_iff]; omega
  let D := {q : Fin n // q ≠ hole}
  let B : Fin n → D := fun q => ⟨A.step true q,nohole q⟩
  let F : Fin n → D := fun q => ⟨f q,omitted q⟩
  have factor : Function.FactorsThrough F B := by
    intro q r eq
    apply Subtype.ext
    obtain ⟨q,rfl⟩ := e.surjective q
    obtain ⟨r,rfl⟩ := e.surjective r
    have eq' := congrArg Subtype.val eq
    change A.step true (e q) = A.step true (e r) at eq'
    change f (e q) = f (e r)
    cases q with
    | inl i =>
      cases r with
      | inl j =>
        simp only [A,daviesWitness,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] at eq'
        split_ifs at eq' <;> simp_all [Fin.ext_iff] <;> grind [Fin.ext_iff]
      | inr j =>
        simp only [A,daviesWitness,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] at eq'
        split_ifs at eq' <;> simp_all [Fin.ext_iff,u,v]; grind [Fin.ext_iff]
    | inr i =>
      cases r with
      | inl j =>
        simp only [A,daviesWitness,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] at eq'
        split_ifs at eq' <;> simp_all [Fin.ext_iff,u,v]; grind [Fin.ext_iff]
      | inr j =>
        simp only [A,daviesWitness,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] at eq'
        split_ifs at eq' <;> simp_all [Fin.ext_iff] <;> grind [Fin.ext_iff]
  let : Nonempty D := ⟨F (e (.inl u))⟩
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff F).mp factor
  obtain ⟨w,hw⟩ := full g
  exact ⟨true :: w, fun q => (hw (B q)).trans (congrArg Subtype.val (congrFun hg q)).symm⟩



private theorem all_maps_of_perms_and_merge {D : Type} [Fintype D] [DecidableEq D]
    (R : (D → D) → Prop) (perms : ∀ P : Equiv.Perm D, R P)
    (comp : ∀ {a b}, R a → R b → R (b ∘ a))
    (u v : D) (ne : u ≠ v) (oneMerge : R (fun q => if q=u then v else q)) :
    ∀ f, R f := by
  classical
  have merge (a b : D) (ab : a ≠ b) : R (fun q => if q=a then b else q) := by
    let pair (x y : D) (i : Bool) := if i then y else x
    have inj (x y : D) (h : x ≠ y) : Function.Injective (pair x y) := by
      intro i j eq; cases i <;> cases j <;> simp_all [pair]
    obtain ⟨P,hP⟩ := Equiv.Perm.exists_extending_pair (pair a b) (pair u v) (inj _ _ ab) (inj _ _ ne)
    have ha : P a = u := hP false
    have hb : P b = v := hP true
    convert comp (comp (perms P) oneMerge) (perms P.symm) using 1
    funext q
    by_cases hq : q=a <;> simp [Function.comp_def,← ha,← hb,hq]
  intro f
  let img := Set.range f
  let out (q : D) : img := ⟨f q,⟨q,rfl⟩⟩
  let rep (y : img) := Classical.choose y.property
  have section_eq (y : img) : f (rep y) = y := Classical.choose_spec y.property
  have rinj : Function.Injective rep := by
    intro a b h
    exact Subtype.ext ((section_eq a).symm.trans ((congrArg f h).trans (section_eq b)))
  obtain ⟨P,hP⟩ := Equiv.Perm.exists_extending_pair rep Subtype.val rinj Subtype.val_injective
  let r (q : D) := rep (out q)
  have idem (q : D) : r (r q) = r q := by
    apply congrArg rep
    exact Subtype.ext (section_eq (out q))
  have collapseSet (s : Finset D) : R (fun q => if q ∈ s then r q else q) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty,if_false]; exact perms (Equiv.refl D)
    | @insert a s ha ih =>
      by_cases fixed : a = r a
      · convert ih using 1
        funext q
        by_cases eq : q=a <;> simp [eq,ha,← fixed]
      · convert comp ih (merge a (r a) fixed) using 1
        funext q
        have avoid : r q ≠ a := fun h => fixed (by simpa [h] using (idem q).symm)
        by_cases hq : q∈s <;> by_cases eq : q=a <;> simp_all [Function.comp_def]
  have hr : R r := by simpa using collapseSet Finset.univ
  convert comp hr (perms P) using 1
  exact funext (fun q => (hP (out q)).symm)

def PermutesComplement (A : Machine (Fin n) (Fin k)) (hole : Fin n) :=
  ∀ P : Equiv.Perm {q // q ≠ hole}, ∃ w, ∀ q, A.run q.val w = (P q).val

theorem davies_full_of_permutations (e : Fin l ⊕ Fin m ≃ Fin n)
    (hl : 2 ≤ l) (hm : l < m) (hk : 3 ≤ k) (hkn : k < l+m)
    (perms : PermutesComplement (daviesWitness e hl hm hk hkn) (e (.inr ⟨m-1,by omega⟩))) :
    FullOnComplement (daviesWitness e hl hm hk hkn) (e (.inr ⟨m-1,by omega⟩)) := by
  classical
  let A := daviesWitness e hl hm hk hkn
  let h : Fin m := ⟨m-1,by omega⟩
  let D := {q : Fin n // q ≠ e (.inr h)}
  let u : D := ⟨e (.inl ⟨0,by omega⟩),by simp⟩
  let v : D := ⟨e (.inr ⟨0,by omega⟩),by simp [h,Fin.ext_iff]; omega⟩
  let R (f : D → D) := ∃ w, ∀ q : D, A.run q.val w = (f q).val
  refine all_maps_of_perms_and_merge R perms ?_ u v (by intro he; have := congrArg Subtype.val he; simp [u,v] at this) ?_
  · intro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x++y,fun q => by rw [run_append,hx,hy]; rfl⟩
  · refine ⟨[true,true],?_⟩
    rintro ⟨q,miss⟩
    obtain ⟨q,rfl⟩ := e.surjective q
    cases q with
    | inl i =>
      by_cases h0 : i.val = 0
      · have ei : i = ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 2) hl⟩ := Fin.ext h0
        subst i
        simp [A,run,daviesWitness,D,u,v,show 1 ≠ m by omega]
      · have neq : i ≠ ⟨0,by omega⟩ := fun he => h0 (congrArg Fin.val he)
        by_cases odd : 2 < l ∧ m%2=1
        · by_cases h1 : i.val=1
          · have ei : i = ⟨1,hl⟩ := Fin.ext h1
            subst i; simp [A,run,daviesWitness,D,u,v,odd.1,odd.2]
          · by_cases h2 : i.val=2
            · have ei : i = ⟨2,odd.1⟩ := Fin.ext h2
              subst i; simp [A,run,daviesWitness,D,u,v,odd.1,odd.2]
            · simp [A,run,daviesWitness,D,u,v,h0,h1,h2,neq]
        · simp [A,run,daviesWitness,D,u,v,h0,neq,show ¬(2<l ∧ m%2=1 ∧ i.val=1) by tauto,
            show ¬(2<l ∧ m%2=1 ∧ i.val=2) by tauto]
    | inr j =>
      have short : j.val+1 ≠ m := by
        intro eq; apply miss; congr 2; apply Fin.ext; dsimp [h]; omega
      simp [A,run,daviesWitness,D,u,v,short]

theorem davies_generation_of_permutations (e : Fin l ⊕ Fin m ≃ Fin n)
    (hl : 2 ≤ l) (hm : l < m) (hk : 3 ≤ k) (hkn : k < l+m) (hc : Nat.Coprime l m)
    (perms : PermutesComplement (daviesWitness e hl hm hk hkn) (e (.inr ⟨m-1,by omega⟩))) :
    GeneratesCrossMaps (daviesWitness e hl hm hk hkn) e := by
  classical
  apply davies_generation_of_complement e hl hm hk hkn hc
  exact davies_full_of_permutations e hl hm hk hkn perms

/-- Realizing all cross maps also realizes each permutation on the punctured state set. -/
theorem davies_generation_iff_permutations (e : Fin l ⊕ Fin m ≃ Fin n)
    (hl : 2 ≤ l) (hm : l < m) (hk : 3 ≤ k) (hkn : k < l+m) (hc : Nat.Coprime l m) :
    GeneratesCrossMaps (daviesWitness e hl hm hk hkn) e ↔
    PermutesComplement (daviesWitness e hl hm hk hkn) (e (.inr ⟨m-1,by omega⟩)) := by
  classical
  refine ⟨?_,davies_generation_of_permutations e hl hm hk hkn hc⟩
  intro gen P
  let h : Fin m := ⟨m-1,by omega⟩
  let hole := e (.inr h)
  let i : Fin l := ⟨0,by omega⟩
  let u : {q // q ≠ hole} := ⟨e (.inl i),by simp [hole]⟩
  let r (q : Fin n) : {q // q ≠ hole} := if he : q=hole then u else ⟨q,he⟩
  let f (q : Fin n) := (P (r q)).val
  obtain ⟨w,hw⟩ := gen f ⟨i,h,by simp [f,r,hole,u]⟩ ⟨h,fun q => (P (r q)).property⟩
  refine ⟨w,fun q => ?_⟩
  have hq : q.val ≠ hole := q.property
  simpa [f,r,hq] using hw q.val

#print axioms davies_generation_iff_permutations
end Davies.Machine
