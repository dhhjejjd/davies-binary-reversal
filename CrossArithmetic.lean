import UpperInterface
import CrossCertificate

namespace Davies.CrossArithmetic
open Machine Palette


private theorem mono_bound (k a b : ℕ) (ha : 0<a) (hk : 0<k) :
    k*(k-1)^b ≤ bipartiteCount k a b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [bipartite_palette_sum]
  have h := Finset.single_le_sum (f:= fun i => k.choose i*(ontoWords (a+1) i*(k-i)^b))
    (fun i _ => Nat.zero_le _) (show 1∈Finset.range (k+1) by simp; omega)
  simpa [one_color] using h

private theorem area (b : ℕ) : b^2≤3*2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    by_cases h : b<3
    · interval_cases b <;> decide
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul_left b (by omega : 3≤b)]

private theorem area_bound (k a b : ℕ) (hk : 3≤k) (ha : 0<a) (hab : a≤b) :
    a*b≤bipartiteCount k a b := by
  calc
    _ ≤ b^2 := by simpa [pow_two] using Nat.mul_le_mul_right b hab
    _ ≤ 3*2^b := area b
    _ ≤ k*(k-1)^b := Nat.mul_le_mul hk (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := mono_bound _ _ _ ha (by omega)

private theorem extra_right (k a b h : ℕ) (ha : 0<a) :
    bipartiteCount k a (b+h) ≤ (k-1)^h*bipartiteCount k a b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp only [bipartite_palette_sum,Finset.mul_sum,pow_add]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | zero => simp [ontoWords]
  | succ i =>
    have e := Nat.pow_le_pow_left (by omega : k-(i+1)≤k-1) h
    calc
      _ = (k.choose (i+1)*(ontoWords (a+1) (i+1)*(k-(i+1))^b))*(k-(i+1))^h := by ring
      _ ≤ _ := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left (k.choose (i+1)*(ontoWords (a+1) (i+1)*(k-(i+1))^b)) e

private theorem blocks (k x y g : ℕ) :
    bipartiteCount k (g*x) (g*y) ≤ bipartiteCount k x y^g := by
  classical
  let A := Fin g × Fin x
  let B := Fin g × Fin y
  let encode (c : Bicol A B (Fin k)) (i : Fin g) : Bicol (Fin x) (Fin y) (Fin k) :=
    ⟨⟨fun j => c.val.1 (i,j),fun j => c.val.2 (i,j)⟩,fun j m => c.property _ _⟩
  have inj : Function.Injective encode := by
    intro c d eq
    apply Subtype.ext
    apply Prod.ext <;> funext ⟨i,j⟩
    · exact congrArg (fun f => (f i : Bicol (Fin x) (Fin y) (Fin k)).val.1 j) eq
    · exact congrArg (fun f => (f i : Bicol (Fin x) (Fin y) (Fin k)).val.2 j) eq
  have h := Nat.card_le_card_of_injective _ inj
  let ea : A ≃ Fin (g*x) := Fintype.equivFinOfCardEq (by simp [A])
  let eb : B ≃ Fin (g*y) := Fintype.equivFinOfCardEq (by simp [B])
  simpa only [count_eq_graphCount,graphCount,Nat.card_fun,Nat.card_fin,
    Nat.card_congr (changeSides (C:=Fin k) ea eb)] using h

private theorem outside_gain (k h : ℕ) (hk : 3≤k) (hh : 0<h) :
    (k-1)^h+partitionProduct h ≤ k^h := by
  cases h with
  | zero => omega
  | succ h =>
    cases h with
    | zero => simp [partitionProduct]; omega
    | succ h =>
      have part : partitionProduct (h+2)≤2^(h+2) := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
        apply (CycleArithmetic.partition_square _).trans
        rw [← pow_mul,Nat.mul_comm (h+2) 2,pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      suffices grow : (k-1)^(h+2)+2^(h+2)≤k^(h+2) from (Nat.add_le_add_left part _).trans grow
      clear part hh
      induction h with
      | zero =>
        obtain ⟨v,rfl⟩ : ∃ v,k=v+3 := ⟨k-3,by omega⟩
        simp; ring_nf; omega
      | succ h ih =>
        have m := Nat.mul_le_mul_right k ih
        rw [Nat.add_mul] at m
        have b := Nat.mul_le_mul_left (2^(h+2)) (by omega : 2≤k)
        have c := Nat.mul_le_mul_left ((k-1)^(h+2)) (Nat.sub_le k 1)
        simpa only [pow_succ _ (h+2),Nat.add_mul] using
          (Nat.add_le_add c b).trans m

private theorem full_le (k a b : ℕ) : bipartiteCount k a b≤k^(a+b) := by
  rw [count_eq_graphCount,graphCount]
  have h := Nat.card_le_card_of_injective (@Subtype.val _ (fun p : (Fin a → Fin k) ×
      (Fin b → Fin k) => ∀ i j, p.1 i ≠ p.2 j)) Subtype.val_injective
  simpa [pow_add] using h

/-- Ordinary splits with an external state, uniform in the number of colors. -/
theorem with_outside (n k a b : ℕ) (hn : 7≤n) (hk : 3≤k) (ha : 0<a)
    (hab : a≤b) (hl : a≤leftPart n) (space : a+b<n) :
    crossUpper n k a b ≤ constructionSize n k := by
  let h := n-(a+b)
  let g := a.gcd b
  let T := bipartiteCount k (a/g) (b/g)^g
  let F := bipartiteCount k (leftPart n) (n-leftPart n)
  have ax : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have by' : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have block : bipartiteCount k a b≤T := by
    simpa only [ax,by'] using blocks k (a/g) (b/g) g
  have half := (nearest_split n hn).2.1
  have balance := bipartite_balance k n a (leftPart n) hl (by omega)
  have join : n-a=b+h := by dsimp [h]; omega
  rw [join] at balance
  have gain := outside_gain k h hk (by dsimp [h]; omega)
  have sum : F+a*b*partitionProduct h ≤ k^h*T := by
    calc
      _ ≤ (k-1)^h*bipartiteCount k a b+bipartiteCount k a b*partitionProduct h :=
        Nat.add_le_add (balance.trans (extra_right _ _ _ _ ha)) (Nat.mul_le_mul_right _ (area_bound _ _ _ hk ha hab))
      _ = ((k-1)^h+partitionProduct h)*bipartiteCount k a b := by ring
      _ ≤ _ := Nat.mul_le_mul gain block
  have Pbound : k^h*T≤k^n := by
    have c := Nat.pow_le_pow_left (full_le k (a/g) (b/g)) g
    apply (Nat.mul_le_mul_left _ c).trans_eq
    rw [← pow_mul,← pow_add,Nat.add_mul,Nat.mul_comm (a/g),Nat.mul_comm (b/g),ax,by']
    congr 1; dsimp [h]; omega
  have ord : a.lcm b*partitionProduct h≤a*b*partitionProduct h :=
    Nat.mul_le_mul_right _ (Nat.lcm_le_mul ha (by omega))
  unfold crossUpper
  change k^n-k^h*T+(if _ then _ else _)≤k^n-F+_
  split
  · next special =>
      obtain ⟨_,_,hs⟩ := special
      have one : h=1 := by dsimp [h] at *; omega
      have part : partitionProduct h=1 := by simp [one,partitionProduct]
      rw [part,mul_one] at sum
      rw [max_eq_right hab]
      have := Nat.mul_le_mul_right b ha
      omega
  · change k^n-k^h*T+a.lcm b*partitionProduct h≤k^n-F+_
    omega

private theorem three_many (x y g : ℕ) (hx : 0<x) (hy : 0<y) (hg : 2≤g) :
    9*2^(g*y)≤bipartiteCount 3 x y^g := by
  have f := three_count x y hx hy
  have two : 2≤2^x := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hx
  have p := Nat.pow_le_pow_left (by omega : 3*2^y ≤ bipartiteCount 3 x y) g
  rw [mul_pow,← pow_mul,Nat.mul_comm y g] at p
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) hg)).trans p

private theorem fits_product (a b l n : ℕ) (hal : a≤l) (half : 2*l≤n) (eq : a+b=n) :
    a*b≤l*(n-l) := by
  have m := Nat.mul_le_mul_left (l-a) (show a≤n-l by omega)
  zify [show a≤l by omega,show l≤n by omega] at m ⊢
  zify at eq
  nlinarith

theorem without_outside (n k a b : ℕ) (hn : 7≤n) (hk : 3≤k) (ha : 0<a)
    (hab : a≤b) (hl : a≤leftPart n) (fill : a+b=n) (lt : a<b) :
    crossUpper n k a b ≤ constructionSize n k := by
  let g := a.gcd b
  have hb : 0<b := by omega
  have ax : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have by' : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have zero : n-(a+b)=0 := by omega
  simp only [crossUpper,zero,pow_zero,one_mul,partitionProduct,mul_one]
  by_cases cop : g=1
  · have co : Nat.Coprime a b := cop
    simpa only [show a.gcd b=1 from cop,Nat.div_one,pow_one,le_refl,
      Nat.zero_le,true_and,and_true,max_eq_right hab,co.lcm_eq_mul] using
      (coprime_split_bound n k a b hn hk ha lt fill co)
  · have ng : a.gcd b≠1 := cop
    simp only [ng,false_and,and_false,if_false]
    have half := (nearest_split n hn).2.1
    have balance := bipartite_balance k n a (leftPart n) hl (by omega)
    rw [show n-a=b by omega] at balance
    have block : bipartiteCount k a b≤bipartiteCount k (a/g) (b/g)^g := by
      simpa only [ax,by'] using blocks k (a/g) (b/g) g
    have ord := Nat.lcm_le_mul ha hb
    by_cases three : k=3
    · subst k
      have gp : 0<g := Nat.gcd_pos_of_pos_left _ ha
      have big := three_many (a/g) (b/g) g (Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) gp)
        (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)) gp) (by omega)
      rw [by'] at big
      have f := three_count a b ha hb
      have powab := Nat.pow_le_pow_right (by decide : 0<2) hab
      have ar := (Nat.mul_le_mul_right b hab).trans (by simpa [pow_two] using area b)
      have upper := Nat.pow_le_pow_left (full_le 3 (a/g) (b/g)) g
      rw [← pow_mul,Nat.add_mul,Nat.mul_comm (a/g),Nat.mul_comm (b/g),ax,by',fill] at upper
      change 3^n-bipartiteCount 3 (a/g) (b/g)^g+a.lcm b ≤ 3^n-bipartiteCount 3 _ _+(n-leftPart n)
      omega
    · have prod := fits_product a b (leftPart n) n hl (by omega) fill
      simp only [constructionSize,if_neg three]
      exact Nat.add_le_add (Nat.sub_le_sub_left (balance.trans block) _) (ord.trans prod)

private theorem equal_sides (n k a : ℕ) (hn : 7≤n) (hk : 3≤k) (hkn : k<n)
    (ha : 0<a) (fits : a+a≤n) : crossUpper n k a a≤constructionSize n k := by
  have h := (CycleArithmetic.ordinary_bounds n k hn hk hkn).1 (2*a) 2 (by decide)
    (dvd_mul_right ..) (by omega) (by omega)
  have root : bipartiteCount k 1 1=k*(k-1) := by
    rw [bipartite_palette_sum]
    have eq : ∀ i, ontoWords 1 i=if i=1 then 1 else 0 := by
      intro i; cases i with
      | zero => rfl
      | succ i => cases i <;> simp [ontoWords]
    simp [eq,mul_ite,ite_mul,show 1<k+1 by omega]
  have cc : cycleColorings k 2=k*(k-1) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp only [cycleColorings,Nat.add_one_sub_one]
    norm_num
    exact congrArg Int.toNat (by push_cast; ring : (v:ℤ)^2+v = ((v+1)*v:ℕ))
  rw [cc,Nat.mul_div_cancel_left _ (by decide : 0<2)] at h
  simp only [crossUpper,Nat.gcd_self,Nat.div_self ha,root,Nat.lcm_self,max_self,← two_mul]
  split
  · next cond =>
      have : a=1 := cond.2.1
      subst a
      have := cond.2.2
      omega
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : a≤2*a)) _).trans h

private theorem four_row (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    bipartiteCount 4 a b =
      4*3^b+6*(ontoWords a 2*2^b)+4*ontoWords a 3 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [bipartite_palette_sum]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  have z : ontoWords (v+1) 0=0 := rfl
  norm_num [z,one_color,zero_pow hb.ne',show Nat.choose 4 2=6 by decide]

private theorem four_isolated (x : ℕ) (hx : 8≤x) :
    bipartiteCount 4 x (x+4)≤4*bipartiteCount 4 (x+1) (x+2) := by
  have small (j : ℕ) : ontoWords x j≤j^x := by
    rw [ontoWords_card]
    simpa using Nat.card_le_card_of_injective
      (@Subtype.val _ (fun f : Fin x → Fin j => Function.Surjective f)) Subtype.val_injective
  have two := two_colors x
  have power : 4≤2^x := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤x)
  have term : 4*2^x≤2^x*2^x := Nat.mul_le_mul_right _ power
  have gain : 328*3^x≤48*4^x := by
    clear small two power term
    induction x,hx using Nat.le_induction with
    | base => decide
    | succ x _ ih =>
      rw [pow_succ 3,pow_succ 4]
      nlinarith only [Nat.mul_le_mul_right 3 ih,Nat.zero_le (4^x)]
  rw [show 4^x=2^x*2^x by rw [← mul_pow]; rfl] at gain
  rw [four_row _ _ (by omega) (by omega),four_row _ _ (by omega) (by omega)]
  simp only [pow_add,pow_one] at two ⊢
  norm_num at two ⊢
  nlinarith only [Nat.mul_le_mul_right (2^x) (small 2),small 3,gain,term,
    congrArg (· * 2^x) two,Nat.zero_le (3^x),Nat.zero_le (ontoWords (x+1) 3)]

private theorem three_isolated (x : ℕ) (hx : 3≤x) :
    bipartiteCount 3 x (x+4)≤3*bipartiteCount 3 (x+1) (x+2) := by
  have left := three_count x (x+4) (by omega) (by omega)
  have right := three_count (x+1) (x+2) (by omega) (by omega)
  have p : 8≤2^x := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤x)
  simp only [pow_add,pow_one] at left right
  norm_num at left right
  omega

private theorem exceptional_one (s k : ℕ) (hs : 2≤s) (hk : 3≤k) (hkn : k<4*s+2) :
    crossUpper (4*s+2) k (2*s) (2*s+1) ≤ constructionSize (4*s+2) k := by
  have lp : leftPart (4*s+2)=2*s-1 := by unfold leftPart; split_ifs <;> omega
  have cop : Nat.Coprime (2*s) (2*s+1) := by simp
  have outside : 4*s+2-(2*s+(2*s+1))=1 := by omega
  have rest : 4*s+2-(2*s-1)=2*s+3 := by omega
  have prod : 2*s*(2*s+1)≤(2*s-1)*(2*s+3) := by
    zify [show 1≤2*s by omega]; nlinarith
  have one : partitionProduct 1=1 := by simp [partitionProduct]
  simp only [crossUpper,constructionSize,lp,rest,outside,cop.gcd_eq_one,cop.lcm_eq_mul,
    Nat.div_one,pow_one,one,mul_one,le_refl,and_true,max_eq_right (by omega : 2*s≤2*s+1)]
  have shift {k m : ℕ} (e : bipartiteCount k (2*s-1) (2*s-1+4) ≤
      m*bipartiteCount k (2*s-1+1) (2*s-1+2)) :
      bipartiteCount k (2*s-1) (2*s+3)≤m*bipartiteCount k (2*s) (2*s+1) := by
    simpa only [show 2*s-1+4=2*s+3 by omega,show 2*s-1+1=2*s by omega,
      show 2*s-1+2=2*s+1 by omega] using e
  by_cases tr : k=3
  · subst k
    simp only [if_true]
    exact Nat.add_le_add (Nat.sub_le_sub_left (shift (three_isolated _ (by omega))) _) (by omega)
  · simp only [if_neg tr]
    apply Nat.add_le_add _ prod
    apply Nat.sub_le_sub_left
    by_cases sm : s<32
    · exact CrossCertificate.isolated s k hs sm (by omega) hkn
    by_cases four : k=4
    · subst k; exact shift (four_isolated _ (by omega))
    · exact shift (isolated_count k _ (by omega) (by omega))

private theorem exceptional_two (s k : ℕ) (hs : 2≤s) (hk : 3≤k) :
    crossUpper (4*s+2) k (2*s) (2*s+2) ≤ constructionSize (4*s+2) k := by
  have lp : leftPart (4*s+2)=2*s-1 := by unfold leftPart; split_ifs <;> omega
  have g : (2*s).gcd (2*s+2)=2 := by rw [show 2*s+2=2*(s+1) by ring,Nat.gcd_mul_left]; simp
  have order : (2*s).lcm (2*s+2)=2*s*(s+1) := by
    have e := Nat.gcd_mul_lcm (2*s) (2*s+2)
    rw [g] at e
    nlinarith
  have prod : 2*s*(s+1)≤(2*s-1)*(2*s+3) := by
    zify [show 1≤2*s by omega]; nlinarith
  simp only [crossUpper,constructionSize,lp,show 4*s+2-(2*s-1)=2*s+3 by omega,
    show 4*s+2-(2*s+(2*s+2))=0 by omega,g,order,show 2*s/2=s by omega,
    show (2*s+2)/2=s+1 by omega,pow_zero,one_mul,partitionProduct,mul_one,
    show ¬(2=1) by decide,false_and,and_false,if_false]
  by_cases tr : k=3
  · subst k; simp only [if_true]
    have P := three_many s (s+1) 2 (by omega) (by omega) (by decide)
    have F := three_count (2*s-1) (2*s+3) (by omega) (by omega)
    let j := 2*s-1
    have b : 2*(s+1)=j+3 := by dsimp [j]; omega
    have m : 2*s+3=j+4 := by dsimp [j]; omega
    rw [b,pow_add] at P
    change bipartiteCount 3 (2*s-1) (2*s+3)+6=3*(2^j+2^(2*s+3)) at F
    rw [m,pow_add] at F
    have ar := area (s+1)
    have le : s+1≤j := by dsimp [j]; omega
    have pw := Nat.pow_le_pow_right (by decide : 0<2) le
    have U := Nat.pow_le_pow_left (full_le 3 s (s+1)) 2
    rw [← pow_mul,show (s+(s+1))*2=4*s+2 by ring] at U
    rw [← m] at F
    norm_num at P F
    have gain : bipartiteCount 3 (2*s-1) (2*s+3)+2*s*(s+1)≤bipartiteCount 3 s (s+1)^2 := by
      nlinarith only [P,F,ar,pw,Nat.zero_le (2^j)]
    omega
  · simp only [if_neg tr]
    have pair := two_block_count k s (by omega)
    simp only [← count_eq_graphCount] at pair
    exact Nat.add_le_add (Nat.sub_le_sub_left pair _) prod

theorem cross_bound (n k a b : ℕ) (hn : 7≤n) (hk : 3≤k) (hkn : k<n)
    (ha : 0<a) (hab : a≤b) (fits : a+b≤n) : crossUpper n k a b≤constructionSize n k := by
  by_cases eq : a=b
  · subst b; exact equal_sides n k a hn hk hkn ha fits
  by_cases low : a≤leftPart n
  · by_cases fill : a+b=n
    · exact without_outside n k a b hn hk ha hab low fill (by omega)
    · exact with_outside n k a b hn hk ha hab low (by omega)
  let s := n/4
  have shape : n=4*s+2 ∧ a=2*s ∧ (b=2*s+1 ∨ b=2*s+2) := by
    dsimp [s]; unfold leftPart at low; split_ifs at low <;> omega
  obtain ⟨nn,aa,bb⟩ := shape
  have hs : 2≤s := by omega
  rcases bb with bb|bb
  · rw [nn,aa,bb]; exact exceptional_one s k hs hk (by omega)
  · rw [nn,aa,bb]; exact exceptional_two s k hs hk

end Davies.CrossArithmetic

namespace Davies
theorem numerical_upper {n k : ℕ} (hn : 7≤n) (hk : 3≤k) (hkn : k<n) : NumericalUpper n k := by
  obtain ⟨same,perms,sing⟩ := CycleArithmetic.ordinary_bounds n k hn hk hkn
  exact ⟨perms,sing,same,fun a b => CrossArithmetic.cross_bound n k a b hn hk hkn⟩

/-- Universal upper bound, also for accessible presentations with redundant states. -/
theorem upper_bound {n k : ℕ} (hn : 7≤n) (hk : 3≤k) (hkn : k<n)
    (M : Machine (Fin n) (Fin k)) (acc : M.accessible) (hout : Function.Surjective M.out) :
    ∃ m ≤ constructionSize n k, Complexity (fun w => M.value w.reverse) m :=
  ⟨M.reachableColors.card,orbit_upper_of_numerical hn hk (numerical_upper hn hk hkn) M hout,
    M.exact_reverse_size acc⟩

theorem optimal {n k : ℕ} (hn : 7≤n) (hk : 3≤k) (hkn : k<n) : Optimal n k :=
  optimal_of_numerical_upper hn hk hkn (numerical_upper hn hk hkn)
#print axioms optimal
end Davies
