import WitnessNormalization
import Mathlib.GroupTheory.Perm.Sign

namespace Davies.Machine.WitnessGroup
open Equiv Equiv.Perm

/-- A word need only agree with the permutation away from the missing state. -/
def wordSubgroup {Q X C : Type} [Finite X] (M : Machine Q C) (lab : X → Q) (h : X) :
    Subgroup (Perm X) := by
  let H : Submonoid (Perm X) := {
    carrier := {P | P h = h ∧ ∃ w, ∀ q, q ≠ h → M.run (lab q) w = lab (P q)}
    one_mem' := ⟨rfl,[],fun _ _ => rfl⟩
    mul_mem' := by
      rintro P R ⟨hp,w,hw⟩ ⟨hr,v,hv⟩
      refine ⟨by simp [mul_apply,hr,hp],v++w,fun q hq => ?_⟩
      rw [run_append,hv q hq,hw (R q) (fun eq => hq (R.injective (eq.trans hr.symm)))]
      rfl }
  refine { H with inv_mem' := ?_ }
  intro P hP
  have eq : P^(orderOf P-1) = P⁻¹ := by
    apply mul_right_cancel (b := P)
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos P),pow_orderOf_eq_one,inv_mul_cancel]
  rw [← eq]
  exact H.pow_mem hP _

variable {X : Type} [DecidableEq X] (H : Subgroup (Perm X))

private theorem transport {a b : X} {P : Perm X} (p : P ∈ H) (h : swap a b ∈ H) :
    swap (P a) (P b) ∈ H := by rw [swap_apply_apply]; exact H.mul_mem (H.mul_mem p h) (H.inv_mem p)

private theorem join {a b c : X} (ab : swap a b ∈ H) (bc : swap b c ∈ H) : swap a c ∈ H := by
  by_cases e : a=b
  · simpa [e] using bc
  by_cases f : a=c
  · rw [f,swap_self]; exact H.one_mem
  by_cases g : b=c
  · simpa [g] using ab
  have t := transport H ab bc
  simpa [swap_apply_def,e,Ne.symm e,f,Ne.symm f,g,Ne.symm g] using t

/-- Two cycles intersecting in c. One edge to its successor on the left
propagates to every transposition on the union of their orbits. -/
theorem swaps_on_union {L R : Perm X} {c : X} (hL : L ∈ H) (hR : R ∈ H)
    (fixed : R (L c) = L c) (edge : swap c (L c) ∈ H) :
    ∀ a b, ((∃ i : ℕ, (L^i) c = a) ∨ (∃ i : ℕ, (R^i) c = a)) →
      ((∃ i : ℕ, (L^i) c = b) ∨ (∃ i : ℕ, (R^i) c = b)) → swap a b ∈ H := by
  have left (i : ℕ) : swap c ((L^i) c) ∈ H := by
    induction i with
    | zero => simp only [pow_zero,one_apply,swap_self]; exact H.one_mem
    | succ i ih =>
      exact join H ih (by simpa [pow_succ,mul_apply] using transport H (H.pow_mem hL i) edge)
  have imm (i : ℕ) : (R^i) (L c) = L c := by
    induction i with
    | zero => rfl
    | succ i ih => simpa [pow_succ,mul_apply,fixed] using ih
  have spoke (z : X) (hz : (∃ i : ℕ, (L^i) c=z) ∨ (∃ i : ℕ, (R^i) c=z)) : swap c z ∈ H := by
    rcases hz with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact left i
    · apply join H edge
      rw [swap_comm]
      simpa [imm] using transport H (H.pow_mem hR i) edge
  intro a b ha hb
  exact join H (by rw [swap_comm]; exact spoke a ha) (spoke b hb)

omit [DecidableEq X] in
/-- If t is an involution splicing a point into an even cycle R, then tR
has odd period. Its square already belongs to the generated group. -/
theorem recover_swap {t R R' : Perm X} {m : ℕ} (hm : m%2=0) (r : R∈H) (r' : R'∈H)
    (conj : t*R*t=R') (period : (t*R)^(m+1)=1) : t∈H := by
  let D := t*R
  have sq : D^2 ∈ H := by
    simpa only [D,pow_two,← mul_assoc,conj] using (show R'*R∈H from H.mul_mem r' r)
  have pow : D^(m+2) ∈ H := by
    rw [show m+2=2*(m/2+1) by omega,pow_mul]
    exact H.pow_mem sq _
  rw [pow_succ,show D^(m+1)=1 from period,one_mul] at pow
  simpa [D,mul_assoc] using H.mul_mem pow (H.inv_mem r)

omit [DecidableEq X] in
theorem cycle_power {d : ℕ} {P : Perm X} (a : Fin d → X)
    (step : ∀ i, P (a i) = a (shift i 1)) (s : ℕ) (i : Fin d) :
    (P^s) (a i) = a (shift i s) := by
  induction s generalizing i with
  | zero => simp [shift,Nat.mod_eq_of_lt i.isLt]
  | succ s ih =>
    rw [pow_succ,mul_apply,step,ih]
    congr 1; apply Fin.ext
    simp [shift,Nat.mod_add_mod]; congr 1; omega

omit [DecidableEq X] in
theorem fixed_power {P : Perm X} {z : X} (hz : P z = z) (s : ℕ) : (P^s) z = z := by
  induction s with
  | zero => rfl
  | succ s ih => simpa [pow_succ,mul_apply,hz] using ih

/-- Insert x immediately before a(0) in a cycle of length m. -/
theorem splice_period {m : ℕ} (hm : 0<m) (a : Fin m → X) (inj : Function.Injective a)
    (R : Perm X) (step : ∀ i, R (a i) = a (shift i 1))
    (outside : ∀ z, z ∉ Set.range a → R z = z)
    (x : X) (hx : x ∉ Set.range a) :
    (swap x (a ⟨0,hm⟩)*R)^(m+1) = 1 := by
  let D := swap x (a ⟨0,hm⟩)*R
  let b (i : Fin (m+1)) := if h : i.val<m then a ⟨i.val,h⟩ else x
  have miss (i : Fin m) : a i ≠ x := fun e => hx ⟨i,e⟩
  have next (i : Fin (m+1)) : D (b i) = b (shift i 1) := by
    by_cases small : i.val+1<m
    · let j : Fin m := ⟨i.val,by omega⟩
      let k : Fin m := ⟨i.val+1,small⟩
      have bj : b i = a j := dif_pos j.isLt
      have sj : shift j 1 = k := Fin.ext (Nat.mod_eq_of_lt small)
      have bk : b (shift i 1) = a k := by
        simp [b,shift,Nat.mod_eq_of_lt (show i.val+1 < m+1 by omega),small,k]
      rw [bj,bk]
      change swap x (a ⟨0,hm⟩) (R (a j)) = a k
      rw [step,sj]
      apply swap_apply_of_ne_of_ne (miss k)
      exact fun e => (Nat.succ_ne_zero i.val) (congrArg Fin.val (inj e))
    · by_cases hi : i.val<m
      · have last : i.val+1=m := by omega
        simp [D,b,hi,shift,last,step,mul_apply,Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
      · have last : i.val=m := by omega
        simp [D,b,shift,last,mul_apply,outside x hx,hm]
  apply Equiv.ext; intro z
  by_cases inb : z∈Set.range b
  · obtain ⟨i,rfl⟩ := inb
    change (D^(m+1)) (b i) = b i
    rw [cycle_power b next]; congr 1; apply Fin.ext
    simp [shift,Nat.mod_eq_of_lt i.isLt]
  · have ax : z≠x := fun e => inb ⟨⟨m,by omega⟩,by simp [b,e]⟩
    have az : z∉Set.range a := by
      rintro ⟨i,rfl⟩
      exact inb ⟨⟨i.val,by omega⟩,by simp [b,i.isLt]⟩
    apply fixed_power
    simp [mul_apply,outside z az,swap_apply_def,ax,show z≠a ⟨0,hm⟩ from fun e => az ⟨_,e.symm⟩]

end Davies.Machine.WitnessGroup
