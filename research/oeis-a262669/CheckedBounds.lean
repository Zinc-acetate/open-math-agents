import FareyForward
import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

-- uses note #935294
-- The imported forward Farey lemmas are available from the public note.
-- This supplement proves intermediate results for the original registered functions.
-- Tool attribution: codex · gpt-6.2-astra

-- FareyNeighbors
namespace FareyGapResearch

open Finset OMA.S_oeis_a262669

/-- Translate a Bézout solution to the unique denominator residue in a
prescribed interval of `q` consecutive integers. -/
theorem unimodular_window (a q : ℕ) (N : ℤ) (hq : 0<q) (cop : a.Coprime q) :
    ∃ c s : ℤ, N-q < s ∧ s ≤ N ∧ (q:ℤ)*c-(a:ℤ)*s=1 := by
  have bez := Nat.gcd_eq_gcd_ab a q
  rw [cop.gcd_eq_one] at bez
  push_cast at bez
  let b := -Nat.gcdA a q
  let g := Nat.gcdB a q
  let t := (N-b)/(q:ℤ)
  let s := b+t*q
  let c := g+t*a
  have qpos : (0:ℤ)<q := by exact_mod_cast hq
  have rem := Int.emod_add_mul_ediv (N-b) (q:ℤ)
  have hrem := Int.emod_nonneg (N-b) qpos.ne'
  have lrem := Int.emod_lt_of_pos (N-b) qpos
  have eq : s = N-(N-b)%(q:ℤ) := by dsimp [s,t]; linarith [rem]
  refine ⟨c,s,by omega,by omega,?_⟩
  dsimp [c,s,g,b]
  linear_combination -bez

theorem fraction_den_le (a q : ℕ) (hq : 0<q) : ((a:ℚ)/q).den ≤ q := by
  have z := Rat.den_dvd (a:ℤ) (q:ℤ)
  rw [Rat.divInt_eq_div] at z
  have dv : ((a:ℚ)/q).den ∣ q := by
    simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using z
  exact Nat.le_of_dvd hq dv

theorem farey_bounds {n : ℕ} {x : ℚ} (hx : x ∈ farey n) :
    0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ n := by
  obtain ⟨⟨a,q⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hb,ha⟩ := mem_filter.mp hp
  have bound := mem_Icc.mp (mem_product.mp hb).2
  have positive : 0<q := by omega
  have qQ : (0:ℚ)<q := by exact_mod_cast positive
  exact ⟨div_nonneg (by positivity) qQ.le,
    (div_le_one qQ).mpr (by exact_mod_cast ha), (fraction_den_le a q positive).trans bound.2⟩

private theorem nonneg_fraction {x : ℚ} (hx : 0≤x) :
    ((x.num.natAbs:ℕ):ℚ)/x.den=x := by
  have xi : (x.num.natAbs:ℤ)=x.num := by
    rw [Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr hx)]
  have xq : ((x.num.natAbs:ℕ):ℚ)=(x.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) xi
  rw [xq,x.num_div_den]

theorem coprime_of_combination {u v : ℕ} (h k : ℤ)
    (eq : h*(u:ℤ)+k*(v:ℤ)=1) : u.Coprime v := by
  have hu : (u.gcd v:ℤ) ∣ (u:ℤ) := by exact_mod_cast Nat.gcd_dvd_left u v
  have hv : (u.gcd v:ℤ) ∣ (v:ℤ) := by exact_mod_cast Nat.gcd_dvd_right u v
  have one : (u.gcd v:ℤ) ∣ (1:ℤ) := eq ▸ dvd_add (dvd_mul_of_dvd_right hu h) (dvd_mul_of_dvd_right hv k)
  have natOne : u.gcd v ∣ 1 := by exact_mod_cast one
  exact Nat.dvd_one.mp natOne

theorem successor_witness {n a q : ℕ} (hq : 0<q) (cap : q≤n) (ha : a<q) (cop : a.Coprime q) :
    ∃ c s : ℕ, 0 < s ∧ s ≤ n ∧ c ≤ s ∧ n < q + s ∧ (q : ℤ) * c - (a : ℤ) * s = 1 := by
  obtain ⟨c,s,lower,upper,det⟩ := unimodular_window a q n hq cop
  have sp : 0<s := by omega
  have qp : (0:ℤ)<q := by exact_mod_cast hq
  have ca : 0≤c := by
    by_contra! z
    nlinarith only [det,mul_neg_of_pos_of_neg qp z,mul_nonneg (Int.natCast_nonneg a) sp.le]
  have cs : c ≤ s := by
    by_contra! z
    have aq : (a:ℤ)+1≤q := by exact_mod_cast ha
    have one : s+1≤c := by omega
    nlinarith only [det,mul_le_mul_of_nonneg_right aq sp.le,
      mul_le_mul_of_nonneg_left one qp.le,qp,sp]
  have sc := Int.toNat_of_nonneg sp.le
  have cc := Int.toNat_of_nonneg ca
  refine ⟨c.toNat,s.toNat,by omega,by omega,by omega,by omega,?_⟩
  rwa [sc,cc]

theorem equal_adjacent_successors {n : ℕ} {x y z : ℚ}
    (xy : (x,y) ∈ adjPairs n) (xz : (x,z) ∈ adjPairs n) : y=z := by
  obtain ⟨my,xylt,noneY⟩ := mem_filter.mp xy
  obtain ⟨mz,xzlt,noneZ⟩ := mem_filter.mp xz
  by_contra different
  rcases lt_or_gt_of_ne different with yz|zy
  · exact noneZ y (mem_product.mp my).2 ⟨xylt,yz⟩
  · exact noneY z (mem_product.mp mz).2 ⟨xzlt,zy⟩

/-- Reverse correspondence, at the actual registered `adjPairs` predicate. -/
theorem adjacent_denominators {n : ℕ} {x y : ℚ} (xy : (x,y) ∈ adjPairs n) :
    n<x.den+y.den ∧ x.den.Coprime y.den ∧
    (x.den:ℤ)*y.num-x.num*y.den=1 ∧ y-x=1/((x.den:ℚ)*y.den) := by
  obtain ⟨hm,lt,_⟩ := mem_filter.mp xy
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨x0,_,xn⟩ := farey_bounds hx
  obtain ⟨_,y1,_⟩ := farey_bounds hy
  have xlt : x<1 := lt_of_lt_of_le lt y1
  have xv := nonneg_fraction x0
  have xp : (0:ℚ)<x.den := by exact_mod_cast x.pos
  have ax : x.num.natAbs < x.den := by
    have frac : ((x.num.natAbs:ℕ):ℚ)/x.den < 1 := xv.trans_lt xlt
    exact_mod_cast (div_lt_one xp).mp frac
  obtain ⟨c,s,sp,sn,cs,total,det⟩ := successor_witness x.pos xn ax x.reduced
  have adj := unimodular_pair_mem_adjPairs x.pos sp xn sn ax.le cs det total
  rw [xv] at adj
  have yv : y=(c:ℚ)/s := equal_adjacent_successors xy adj
  have copCS : c.Coprime s := coprime_of_combination _ _ (show (x.den:ℤ)*c+(-(x.num.natAbs:ℤ))*s=1 by linarith)
  have copQS : x.den.Coprime s := coprime_of_combination _ _ (show (c:ℤ)*x.den+(-(x.num.natAbs:ℤ))*s=1 by nlinarith only [det])
  have cs0 : (0:ℤ)<s := by exact_mod_cast sp
  have denc := @Rat.den_div_eq_of_coprime (c:ℤ) (s:ℤ) cs0 (by simpa using copCS)
  have numc := @Rat.num_div_eq_of_coprime (c:ℤ) (s:ℤ) cs0 (by simpa using copCS)
  have yd : y.den = s := by
    rw [yv]
    exact Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using denc)
  have yn : y.num = (c:ℤ) := by
    rw [yv]
    simpa only [Int.cast_natCast] using numc
  have xi : (x.num.natAbs:ℤ)=x.num := by rw [Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr x0)]
  rw [yd,yn]
  refine ⟨total,copQS,by rwa [←xi],?_⟩
  have gap := unimodular_gap x.pos sp det
  rwa [xv,←yv] at gap


end FareyGapResearch

-- DenominatorBijection
namespace FareyGapResearch

open Finset OMA.S_oeis_a262669

def denominatorMap (xy : ℚ × ℚ) : ℕ × ℕ := (xy.1.den, xy.2.den)

def denominatorPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun x => x.1.Coprime x.2 ∧ n < x.1+x.2

theorem numerator_witness {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (cp : u.Coprime v) :
    ∃ a c : ℕ, a < u ∧ c ≤ v ∧ (u : ℤ)*c-(a : ℤ)*v=1 := by
  obtain ⟨c,a,alow,ahigh,det⟩ := unimodular_window v u ((u:ℤ)-1) hu cp.symm
  have ai : 0 ≤ a := by omega
  have up : (0:ℤ)<u := by exact_mod_cast hu
  have vp : (0:ℤ)<v := by exact_mod_cast hv
  have ci : 0 ≤ c := by
    by_contra! neg
    nlinarith only [det,mul_neg_of_pos_of_neg up neg,mul_nonneg vp.le ai]
  have cv : c ≤ (v:ℤ) := by
    by_contra! z
    have vc : (v:ℤ)+1 ≤ c := by omega
    have au : a+1 ≤ (u:ℤ) := by omega
    nlinarith only [mul_le_mul_of_nonneg_left vc up.le,mul_le_mul_of_nonneg_right au vp.le,
      det,up,vp]
  refine ⟨a.toNat,c.toNat,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg ai,Int.toNat_of_nonneg ci]
  nlinarith only [det]

private theorem denominator_of_reduced {a u : ℕ} (hu : 0 < u) (cp : a.Coprime u) :
    ((a:ℚ)/u).den = u := by
  have v := @Rat.den_div_eq_of_coprime (a:ℤ) (u:ℤ) (by exact_mod_cast hu) (by simpa using cp)
  exact Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using v)

private theorem left_num_range {n : ℕ} {x y : ℚ} (h : (x,y) ∈ adjPairs n) :
    0 ≤ x.num ∧ x.num < (x.den:ℤ) := by
  obtain ⟨hm,lt,_⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  have ltOne : x < 1 := lt_of_lt_of_le lt (farey_bounds hy).2.1
  have frac : (x.num:ℚ)/x.den < 1 := x.num_div_den.trans_lt ltOne
  exact ⟨Rat.num_nonneg.mpr (farey_bounds hx).1,
    by exact_mod_cast (div_lt_one (show (0:ℚ)<x.den by exact_mod_cast x.pos)).mp frac⟩

private theorem bounded_numerators_unique {u v a c A C : ℤ}
    (up : 0 < u) (a0 : 0 ≤ a) (a1 : a < u) (A0 : 0 ≤ A) (A1 : A < u)
    (one : u*c-a*v=1) (two : u*C-A*v=1) : a=A ∧ c=C := by
  have diff : a-A=u*(a*C-A*c) := by linear_combination A*one-a*two
  have zero : a*C-A*c=0 := by
    rcases lt_trichotomy (a*C-A*c) 0 with left|eq|right
    · have neg : a*C-A*c ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left neg up.le
      omega
    · exact eq
    · have pos : 1 ≤ a*C-A*c := by omega
      have := mul_le_mul_of_nonneg_left pos up.le
      omega
  rw [zero,mul_zero] at diff
  have same : a=A := by omega
  rw [←same] at two
  exact ⟨same,mul_left_cancel₀ up.ne' (show u*c=u*C by linarith)⟩

/-- Mapping a pair of neighbors to its reduced denominators is a bijection,
including the endpoint gaps and the empty order zero. -/
theorem denominator_bij (n : ℕ) : Set.BijOn denominatorMap (↑(adjPairs n)) (↑(denominatorPairs n)) := by
  constructor
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨sum,cop,_⟩ := adjacent_denominators h
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨x.pos,(farey_bounds hx).2.2⟩,
       mem_Icc.mpr ⟨y.pos,(farey_bounds hy).2.2⟩⟩,cop,sum⟩
  constructor
  · rintro ⟨x,y⟩ hxy ⟨X,Y⟩ hXY same
    have u : x.den=X.den := congrArg Prod.fst same
    have v : y.den=Y.den := congrArg Prod.snd same
    have one := (adjacent_denominators hxy).2.2.1
    have two := (adjacent_denominators hXY).2.2.1
    have bx := left_num_range hxy
    have bX := left_num_range hXY
    rw [←u,←v] at two
    rw [←u] at bX
    have ns := bounded_numerators_unique (by exact_mod_cast x.pos) bx.1 bx.2 bX.1 bX.2 one two
    apply Prod.ext
    · calc x = (x.num:ℚ)/x.den := x.num_div_den.symm
           _ = (X.num:ℚ)/X.den := by rw [ns.1,u]
           _ = X := X.num_div_den
    · calc y = (y.num:ℚ)/y.den := y.num_div_den.symm
           _ = (Y.num:ℚ)/Y.den := by rw [ns.2,v]
           _ = Y := Y.num_div_den
  · rintro ⟨u,v⟩ h
    obtain ⟨bounds,cop,total⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp bounds
    obtain ⟨up,un⟩ := mem_Icc.mp h₁
    obtain ⟨vp,vn⟩ := mem_Icc.mp h₂
    obtain ⟨a,c,au,cv,det⟩ := numerator_witness up vp cop
    have cpA := coprime_of_combination (u:=a) (v:=u) (-(v:ℤ)) (c:ℤ) (by nlinarith only [det])
    have cpC := coprime_of_combination (u:=c) (v:=v) (u:ℤ) (-(a:ℤ)) (by nlinarith only [det])
    refine ⟨((a:ℚ)/u,(c:ℚ)/v),unimodular_pair_mem_adjPairs up vp un vn au.le cv det total,?_⟩
    exact Prod.ext (denominator_of_reduced up cpA) (denominator_of_reduced vp cpC)

theorem filtered_denominator_count (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((adjPairs n).filter (fun x => P (denominatorMap x))).card = ((denominatorPairs n).filter P).card := by
  refine Finset.card_bij (fun x _ => denominatorMap x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hm,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(denominator_bij n).mapsTo hm,hp⟩
  · intro x hx y hy eq
    exact (denominator_bij n).injOn (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq
  · intro z hz
    obtain ⟨hm,hp⟩ := mem_filter.mp hz
    obtain ⟨x,hx,eq⟩ := (denominator_bij n).surjOn hm
    exact ⟨x,mem_filter.mpr ⟨hx,eq ▸ hp⟩,eq⟩


end FareyGapResearch

-- GapCountBridge
namespace FareyGapResearch

open Finset OMA.S_oeis_a262669

def total (n : ℕ) : ℕ := ∑ j ∈ Icc 1 n, j.totient

theorem total_positive {n : ℕ} (hn : 0 < n) : 0 < total n := by
  have h := Finset.single_le_sum (s:=Icc 1 n) (f:=Nat.totient)
    (fun i _ => Nat.zero_le i.totient) (a:=1) (mem_Icc.mpr ⟨le_rfl,hn⟩)
  change 0 < ∑ j ∈ Icc 1 n, j.totient
  simp only [Nat.totient_one] at h
  omega

private theorem denominator_fiber {n u : ℕ} (hu : u ∈ Icc 1 n) :
    ((Icc 1 n).filter fun v => u.Coprime v ∧ n < u+v).card = u.totient := by
  have range := mem_Icc.mp hu
  have sets : (Icc 1 n).filter (fun v => u.Coprime v ∧ n < u+v) =
      (Ico (n+1-u) ((n+1-u)+u)).filter (fun v => u.Coprime v) := by
    ext v
    simp only [mem_filter, mem_Icc, mem_Ico]
    omega
  rw [sets, Nat.filter_coprime_Ico_eq_totient]

theorem all_denominator_count (n : ℕ) : (denominatorPairs n).card = total n := by
  classical
  rw [denominatorPairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  simpa only [Finset.card_eq_sum_ones,Finset.sum_filter] using denominator_fiber hu

private theorem compare_gap {n : ℕ} {z : ℚ × ℚ} (hz : z ∈ adjPairs n) :
    (avg n < z.2-z.1 ↔ (denominatorMap z).1*(denominatorMap z).2 < total n) ∧
    (avg n ≤ z.2-z.1 ↔ (denominatorMap z).1*(denominatorMap z).2 ≤ total n) := by
  rcases z with ⟨x,y⟩
  have den := adjacent_denominators hz
  have fx := (mem_product.mp (mem_filter.mp hz).1).1
  have xn := (farey_bounds fx).2.2
  have hn : 0 < n := lt_of_lt_of_le x.pos xn
  have tp : (0:ℚ)<total n := by exact_mod_cast total_positive hn
  have xp : (0:ℚ)<x.den := by exact_mod_cast x.pos
  have yp : (0:ℚ)<y.den := by exact_mod_cast y.pos
  have dp := mul_pos xp yp
  change (1/(total n:ℚ)<y-x ↔ x.den*y.den<total n) ∧
    (1/(total n:ℚ)≤y-x ↔ x.den*y.den≤total n)
  rw [den.2.2.2,one_div_lt_one_div tp dp, one_div_le_one_div tp dp]
  constructor <;> exact_mod_cast Iff.rfl

private theorem three_classes {α : Type*} (s : Finset α) (g : α → ℚ) (t : ℚ) :
    ((s.filter (fun x => t<g x)).card + (s.filter (fun x => g x=t)).card =
      (s.filter (fun x => t≤g x)).card) ∧
    ((s.filter (fun x => t<g x)).card + (s.filter (fun x => g x=t)).card +
      (s.filter (fun x => g x<t)).card = s.card) := by
  classical
  let w := s.filter (fun x => t≤g x)
  have h1 : w.filter (fun x => t<g x) = s.filter (fun x => t<g x) := by
    ext x
    simp only [w,mem_filter]
    grind
  have h2 : w.filter (fun x => ¬t<g x) = s.filter (fun x => g x=t) := by
    ext x
    simp only [w,mem_filter]
    grind
  have split := Finset.card_filter_add_card_filter_not (s:=w) (fun x => t<g x)
  rw [h1,h2] at split
  refine ⟨split,?_⟩
  rw [split]
  simpa [w] using Finset.card_filter_add_card_filter_not (s:=s) (fun x => t≤g x)

/-- Unconditional translation of the original rational gap counts. This is
also the exact counting hypothesis of the published first reduction. -/
theorem registered_counts (n : ℕ) :
    a n = ((denominatorPairs n).filter (fun z => z.1*z.2 < total n)).card ∧
    a n+e n = ((denominatorPairs n).filter (fun z => z.1*z.2 ≤ total n)).card ∧
    a n+e n+c n = total n := by
  classical
  have strictSet : (adjPairs n).filter (fun z => avg n < z.2-z.1) =
      (adjPairs n).filter (fun z => (denominatorMap z).1*(denominatorMap z).2 < total n) := by
    apply Finset.filter_congr
    intro z hz; exact (compare_gap hz).1
  have weakSet : (adjPairs n).filter (fun z => avg n ≤ z.2-z.1) =
      (adjPairs n).filter (fun z => (denominatorMap z).1*(denominatorMap z).2 ≤ total n) := by
    apply Finset.filter_congr
    intro z hz; exact (compare_gap hz).2
  have part := three_classes (adjPairs n) (fun z => z.2-z.1) (avg n)
  have ca : (adjPairs n).card = (denominatorPairs n).card := by
    simpa only [Finset.filter_true_of_mem, Finset.filter_true] using
      filtered_denominator_count n (fun _ => True)
  constructor
  · rw [a,strictSet]
    exact filtered_denominator_count n (fun z => z.1*z.2 < total n)
  constructor
  · rw [a,e,part.1,weakSet]
    exact filtered_denominator_count n (fun z => z.1*z.2 ≤ total n)
  · rw [a,e,c,part.2,ca,all_denominator_count]


end FareyGapResearch

-- FareyUpdate
namespace FareyGapResearch

open Finset OMA.S_oeis_a262669

def longDenoms (n : ℕ) :=
  (denominatorPairs n).filter (fun z => z.1*z.2 < total n)

def parents (n : ℕ) := (longDenoms n).filter (fun z => z.1+z.2=n+1)

def children (n : ℕ) := (longDenoms (n+1)).filter (fun z => z.1=n+1 ∨ z.2=n+1)

def strip (n : ℕ) := (denominatorPairs n).filter
  (fun z => n+1 < z.1+z.2 ∧ total n ≤ z.1*z.2 ∧ z.1*z.2 < total (n+1))

theorem total_succ (n : ℕ) : total (n+1) = total n + (n+1).totient := by
  have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have missing : n+1 ∉ Icc 1 n := by simp
  simp only [total,eq,Finset.sum_insert missing]
  omega

theorem update_count (n : ℕ) :
    a (n+1) + (parents n).card = a n + (children n).card + (strip n).card := by
  classical
  have mono : total n ≤ total (n+1) := by rw [total_succ]; omega
  have lost : longDenoms n \ longDenoms (n+1) = parents n := by
    ext ⟨u,v⟩
    simp only [parents,longDenoms,denominatorPairs,mem_sdiff,mem_filter,mem_product,mem_Icc]
    omega
  have gain : longDenoms (n+1) \ longDenoms n = children n ∪ strip n := by
    ext ⟨u,v⟩
    simp only [children,strip,longDenoms,denominatorPairs,mem_sdiff,mem_union,mem_filter,mem_product,mem_Icc]
    omega
  have disj : Disjoint (children n) (strip n) := by
    rw [Finset.disjoint_left]
    rintro ⟨u,v⟩ hx hy
    simp only [children,strip,longDenoms,denominatorPairs,mem_filter,mem_product,mem_Icc] at hx hy
    omega
  have l := Finset.card_sdiff_add_card_inter (longDenoms n) (longDenoms (n+1))
  have r := Finset.card_sdiff_add_card_inter (longDenoms (n+1)) (longDenoms n)
  rw [lost] at l
  rw [gain,Finset.card_union_of_disjoint disj,Finset.inter_comm] at r
  have old : a n=(longDenoms n).card := (registered_counts n).1
  have newc : a (n+1)=(longDenoms (n+1)).card := (registered_counts _).1
  omega

private theorem diagonal_lt {u v t : ℕ} (bound : (u+v)^2 < 4*t) : u*v < t := by
  have diff := sq_nonneg ((u:ℤ)-(v:ℤ))
  zify at bound ⊢
  nlinarith

theorem parents_count (n : ℕ) (hn : 1≤n) (large : (n+1)^2 < 4*total n) :
    (parents n).card = (n+1).totient := by
  let units := (Icc 1 n).filter (fun u => u.Coprime (n+1))
  have count : units.card=(n+1).totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext u
    simp only [units,mem_filter,mem_Icc,mem_range]
    rw [@Nat.coprime_comm (n+1) u]
    by_cases zero : u=0
    · subst u; simp [show n ≠ 0 by omega]
    · omega
  rw [←count]
  refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
  · rintro ⟨u,v⟩ hz
    simp only [parents,longDenoms,denominatorPairs,mem_filter,mem_product,mem_Icc] at hz
    obtain ⟨⟨⟨⟨⟨up,un⟩,⟨_,_⟩⟩,cop,_⟩,_⟩,s⟩ := hz
    change u ∈ (Icc 1 n).filter _
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨up,un⟩, (Nat.coprime_sub_self_right (show u≤n+1 by omega)).mp ?_⟩
    rwa [show n+1-u=v by omega]
  · rintro ⟨u,v⟩ hv ⟨w,z⟩ hz eq
    have a := (mem_filter.mp hv).2
    have b := (mem_filter.mp hz).2
    change u=w at eq
    change u+v=n+1 at a
    change w+z=n+1 at b
    exact Prod.ext eq (by omega)
  · intro u hu
    obtain ⟨ur,cop⟩ := mem_filter.mp hu
    obtain ⟨up,un⟩ := mem_Icc.mp ur
    let v := n+1-u
    have vp : 1 ≤ v := by dsimp [v]; omega
    have vn : v ≤ n := by dsimp [v]; omega
    have sum : u+v=n+1 := by dsimp [v]; omega
    have cv : u.Coprime v := (Nat.coprime_sub_self_right (show u≤n+1 by omega)).mpr cop
    refine ⟨(u,v),?_,rfl⟩
    simp only [parents,longDenoms,denominatorPairs,mem_filter,mem_product,mem_Icc]
    exact ⟨⟨⟨⟨⟨up,un⟩,⟨vp,vn⟩⟩,cv,by omega⟩,diagonal_lt (by rwa [sum])⟩,sum⟩


end FareyGapResearch

-- Substrip
namespace FareyGapResearch

open Finset OMA.S_oeis_a262669

def shortResidues (n : ℕ) := (Icc 1 n).filter
  (fun u => u.Coprime (n+1) ∧ (n+1)*u < total (n+1))

theorem children_count (n : ℕ) (hn : 1 ≤ n) :
    (children n).card = 2 * (shortResidues n).card := by
  let left (j : ℕ) := (n+1,j)
  let right (j : ℕ) := (j,n+1)
  let s := shortResidues n
  have bad : ¬(n+1).Coprime (n+1) := by simp [Nat.Coprime]; omega
  have sets : children n = s.image left ∪ s.image right := by
    ext ⟨u,v⟩
    simp only [children,longDenoms,denominatorPairs,mem_filter,mem_product,mem_Icc,
      s,shortResidues,mem_union,mem_image,left,right]
    constructor
    · rintro ⟨⟨⟨⟨⟨up,un⟩,⟨vp,vn⟩⟩,cop,cap⟩,prod⟩,corner⟩
      rcases corner with eq|eq
      · subst u
        have bound : v ≤ n := by
          by_contra! h
          have h' : v=n+1 := by omega
          exact bad (h' ▸ cop)
        exact Or.inl ⟨v,⟨⟨vp,bound⟩,cop.symm,prod⟩,rfl⟩
      · subst v
        have bound : u ≤ n := by
          by_contra! h
          have h' : u=n+1 := by omega
          exact bad (h' ▸ cop)
        exact Or.inr ⟨u,⟨⟨up,bound⟩,cop,by simpa [Nat.mul_comm] using prod⟩,rfl⟩
    · rintro (⟨j,⟨⟨jp,jn⟩,cp,prod⟩,eq⟩|⟨j,⟨⟨jp,jn⟩,cp,prod⟩,eq⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨⟨⟨⟨⟨by omega,le_rfl⟩,⟨jp,by omega⟩⟩,cp.symm,by omega⟩,prod⟩,Or.inl rfl⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨⟨⟨⟨⟨jp,by omega⟩,⟨by omega,le_rfl⟩⟩,cp,by omega⟩,
          by simpa only [Nat.mul_comm] using prod⟩,Or.inr rfl⟩
  have apart : Disjoint (s.image left) (s.image right) := by
    rw [Finset.disjoint_left]
    intro pair hl hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨j,hj,eq⟩ := mem_image.mp hr
    have lim := (mem_Icc.mp (mem_filter.mp hj).1).2
    have same : j=n+1 := congrArg Prod.fst eq
    omega
  have lc := Finset.card_image_of_injective s (f:=left) (fun i j eq => congrArg Prod.snd eq)
  have rc := Finset.card_image_of_injective s (f:=right) (fun i j eq => congrArg Prod.fst eq)
  calc
    _ = (s.image left).card + (s.image right).card := by rw [sets,card_union_of_disjoint apart]
    _ = s.card + s.card := congrArg₂ (· + ·) lc rc
    _ = _ := by change s.card+s.card = 2*s.card; omega

/-- Counting one open half of a symmetric strip supplies two distinct
ordered pairs, including when only part of that half has been enumerated. -/
theorem double_half (S F : Finset (ℕ × ℕ)) (inside : F ⊆ S)
    (forward : ∀ z ∈ F, z.1 < z.2) (stable : ∀ z ∈ S, z.swap ∈ S) :
    2*F.card ≤ S.card := by
  have apart : Disjoint F (F.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ hm hs
    obtain ⟨⟨b',a'⟩,h',eq⟩ := mem_image.mp hs
    change (a',b')=(a,b) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact lt_asymm (forward _ hm) (forward _ h')
  have both : F ∪ F.image Prod.swap ⊆ S := by
    intro z hz
    rcases mem_union.mp hz with left|right
    · exact inside left
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp right
      exact stable _ (inside hp)
  have h := Finset.card_le_card both
  rw [card_union_of_disjoint apart, Finset.card_image_of_injective _ Prod.swap_injective] at h
  omega

theorem strip_swap (n : ℕ) (z : ℕ × ℕ) (hz : z ∈ strip n) : z.swap ∈ strip n := by
  rcases z with ⟨u,v⟩
  simp only [strip,denominatorPairs,mem_filter,mem_product,mem_Icc,Prod.swap] at hz ⊢
  obtain ⟨⟨⟨ur,vr⟩,cp,cap⟩,strictCap,lo,hi⟩ := hz
  exact ⟨⟨⟨vr,ur⟩,cp.symm,by simpa [Nat.add_comm] using cap⟩,
    by simpa [Nat.add_comm] using strictCap,
    by simpa [Nat.mul_comm] using lo,by simpa [Nat.mul_comm] using hi⟩

/-- The integer inequality stated in the finite certificate implies strict
growth of the original rational-gap count. -/
theorem strict_from_selected (n : ℕ) (hn : 1 ≤ n) (large : (n+1)^2 < 4*total n)
    (F : Finset (ℕ × ℕ)) (inside : F ⊆ strip n) (oriented : ∀ z ∈ F, z.1 < z.2)
    (boundary : 607*(n+1).totient ≤ 2000*(shortResidues n).card+512000)
    (certificate : 393*(n+1).totient+512000 < 2000*F.card) : a n < a (n+1) := by
  have step := update_count n
  rw [parents_count n hn large,children_count n hn] at step
  have half := double_half (strip n) F inside oriented (strip_swap n)
  omega


end FareyGapResearch

-- ResidueDiscrepancy
namespace FareyGapBound

open Finset

def survivors (P : Finset ℕ) (x : ℚ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter (fun j => ∀ p ∈ P, ¬p ∣ j)

def density (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1-1/(p:ℚ))

theorem mem_survivors {P : Finset ℕ} {x : ℚ} {j : ℕ} (hx : 0≤x) :
    j ∈ survivors P x ↔ 1≤j ∧ (j:ℚ)≤x ∧ ∀ p ∈ P, ¬p ∣ j := by
  simp only [survivors,mem_filter,mem_Icc,Nat.le_floor_iff hx,and_assoc]

theorem split_survivors (P : Finset ℕ) (p : ℕ) (hp : p.Prime) (fresh : p ∉ P)
    (primes : ∀ q ∈ P, q.Prime) (x : ℚ) (hx : 0≤x) :
    (survivors (insert p P) x).card + (survivors P (x/p)).card = (survivors P x).card := by
  have pp : (0:ℚ)<p := by exact_mod_cast hp.pos
  have nonneg := div_nonneg hx pp.le
  have divisible : (survivors P x).filter (fun j => p ∣ j) =
      (survivors P (x/p)).image (fun j => p*j) := by
    ext j
    simp only [mem_filter, mem_image, mem_survivors hx, mem_survivors nonneg]
    constructor
    · rintro ⟨⟨jp,jx,clean⟩,⟨m,rfl⟩⟩
      refine ⟨m,⟨?_,?_,?_⟩,rfl⟩
      · by_contra! h
        have hz : m=0 := by omega
        simp [hz] at jp
      · apply (le_div_iff₀ pp).mpr
        simpa [Nat.cast_mul,mul_comm] using jx
      · intro q hq div
        exact clean q hq (dvd_mul_of_dvd_right div p)
    · rintro ⟨m,⟨mp,mx,clean⟩,rfl⟩
      refine ⟨⟨Nat.mul_pos hp.pos mp,?_,?_⟩,dvd_mul_right _ _⟩
      · simpa [Nat.cast_mul,mul_comm] using (le_div_iff₀ pp).mp mx
      · intro q hq div
        rcases (primes q hq).dvd_mul.mp div with bad|bad
        · have eq := (Nat.prime_dvd_prime_iff_eq (primes q hq) hp).mp bad
          exact fresh (eq ▸ hq)
        · exact clean q hq bad
  have other : (survivors P x).filter (fun j => ¬p ∣ j) = survivors (insert p P) x := by
    ext j
    simp only [mem_filter,mem_survivors hx,mem_insert]
    constructor
    · rintro ⟨⟨jp,jx,clean⟩,avoid⟩
      refine ⟨jp,jx,?_⟩
      rintro q (rfl|hq)
      · exact avoid
      · exact clean q hq
    · rintro ⟨jp,jx,clean⟩
      exact ⟨⟨jp,jx,fun q hq => clean q (Or.inr hq)⟩,clean p (Or.inl rfl)⟩
  have h := Finset.card_filter_add_card_filter_not (s:=survivors P x) (fun j => p ∣ j)
  rw [divisible,other,card_image_of_injective _ (fun i j e => Nat.eq_of_mul_eq_mul_left hp.pos e)] at h
  omega

/-- The usual inclusion-exclusion discrepancy on a real interval, restricted
here to the rational endpoints of the registered counting problem. -/
theorem survivors_error (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime) (x : ℚ) (hx : 0≤x) :
    |((survivors P x).card:ℚ)-x*density P| ≤ (2:ℚ)^P.card := by
  classical
  induction P using Finset.induction_on generalizing x with
  | empty =>
    have floorle := Nat.floor_le hx
    have floorlt := Nat.lt_floor_add_one x
    simp only [survivors,Finset.notMem_empty,false_implies,implies_true,Finset.filter_true,
      Nat.card_Icc,Nat.add_sub_cancel,density,Finset.prod_empty,mul_one,Finset.card_empty,pow_zero]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  | @insert p P fresh ih =>
    have hp := primes p (mem_insert_self p P)
    have pp : (0:ℚ)<p := by exact_mod_cast hp.pos
    have prior : ∀ q ∈ P, q.Prime := fun q hq => primes q (mem_insert_of_mem hq)
    have old := ih prior x hx
    have scaled := ih prior (x/p) (div_nonneg hx pp.le)
    have cut := split_survivors P p hp fresh prior x hx
    have e : ((survivors (insert p P) x).card:ℚ)+(survivors P (x/p)).card=(survivors P x).card := by
      exact_mod_cast cut
    have den : density (insert p P)=(1-1/(p:ℚ))*density P := Finset.prod_insert fresh
    have delta : ((survivors (insert p P) x).card:ℚ)-x*density (insert p P) =
        (((survivors P x).card:ℚ)-x*density P) - (((survivors P (x/p)).card:ℚ)-(x/p)*density P) := by
      rw [den,←e]
      ring
    rw [delta, Finset.card_insert_of_notMem fresh,pow_succ]
    exact (abs_sub _ _).trans (by linarith)


end FareyGapBound

-- BoundaryResidues
namespace FareyGapResearch

open Finset FareyGapBound

theorem total_le_square (q : ℕ) : total q ≤ q*q := by
  calc
    _ ≤ ∑ j ∈ Icc 1 q, q := Finset.sum_le_sum fun j hj =>
       (Nat.totient_le j).trans (mem_Icc.mp hj).2
    _ = _ := by simp [Nat.card_Icc]

def boundaryCut (q : ℕ) : ℚ := ((total q-1 : ℕ) : ℚ)/q

private theorem coprime_factors {j q : ℕ} (hq : q ≠ 0) :
    j.Coprime q ↔ ∀ p ∈ q.primeFactors, ¬p ∣ j := by
  constructor
  · intro cop p hp div
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,Nat.prime_of_mem_primeFactors hp,div,Nat.dvd_of_mem_primeFactors hp⟩ cop
  · intro all
    by_contra bad
    obtain ⟨p,hp,hj,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact all p ((Nat.mem_primeFactors).mpr ⟨hp,hd,hq⟩) hj

theorem boundary_survivors (n : ℕ) : shortResidues n =
    survivors (n+1).primeFactors (boundaryCut (n+1)) := by
  let q := n+1
  have qp : 0<q := by dsimp [q]; omega
  have pos : (0:ℚ)<q := by exact_mod_cast qp
  have tp := total_positive qp
  have bound := total_le_square q
  have cutpos : 0≤boundaryCut q := div_nonneg (Nat.cast_nonneg _) pos.le
  have equiv (j : ℕ) : (j:ℚ)≤boundaryCut q ↔ q*j<total q := by
    rw [boundaryCut,le_div_iff₀ pos]
    have eq : (j:ℚ)*q≤((total q-1:ℕ):ℚ) ↔ j*q≤total q-1 := by exact_mod_cast Iff.rfl
    rw [eq,Nat.mul_comm j q]
    omega
  ext j
  change j ∈ (Icc 1 n).filter (fun u => u.Coprime q ∧ q*u<total q) ↔ _
  rw [mem_filter,mem_Icc,mem_survivors cutpos,equiv,coprime_factors qp.ne']
  constructor
  · exact fun h => ⟨h.1.1,h.2.2,h.2.1⟩
  · rintro ⟨jp,jx,clean⟩
    have small : j<q := (Nat.mul_lt_mul_left qp).mp (jx.trans_le bound)
    exact ⟨⟨jp,by dsimp [q] at small; omega⟩,clean,jx⟩

theorem totient_density (q : ℕ) (hq : 0<q) : density q.primeFactors = (q.totient:ℚ)/q := by
  have e : (q.totient:ℚ) = q*density q.primeFactors := by
    simpa [density,one_div] using Nat.totient_eq_mul_prod_factors q
  have pos : (0:ℚ)<q := by exact_mod_cast hq
  exact (eq_div_iff pos.ne').mpr (by rw [mul_comm,e])

/-- A summatory totient bound and a bound on the number of distinct primes
give the boundary charge used by every middle-range certificate. -/
theorem boundary_lower (n : ℕ) (cut : 607*(n+1)^2 ≤ 2000*(total (n+1)-1))
    (factors : 2^((n+1).primeFactors.card) ≤ 256) :
    607*(n+1).totient ≤ 2000*(shortResidues n).card+512000 := by
  let q := n+1
  have qp : 0<q := by dsimp [q]; omega
  have pos : (0:ℚ)<q := by exact_mod_cast qp
  have nonneg : 0≤boundaryCut q := div_nonneg (Nat.cast_nonneg _) pos.le
  have discrepancy := survivors_error q.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (boundaryCut q) nonneg
  change 607*q^2 ≤ 2000*(total q-1) at cut
  have cutQ : (607:ℚ)*q^2 ≤ 2000*((total q-1:ℕ):ℚ) := by exact_mod_cast cut
  have facQ : (2:ℚ)^q.primeFactors.card ≤ 256 := by exact_mod_cast factors
  have frac : (607:ℚ)/2000 ≤ boundaryCut q/q := by
    rw [boundaryCut,div_div,le_div_iff₀ (mul_pos pos pos)]
    nlinarith only [cutQ]
  have mainBound := mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg q.totient : (0:ℚ)≤q.totient)
  have err := (abs_le.mp (discrepancy.trans facQ)).1
  rw [totient_density q qp,←boundary_survivors n] at err
  have id : boundaryCut q*((q.totient:ℚ)/q) = (boundaryCut q/q)*q.totient := by ring
  rw [id] at err
  have result : (607:ℚ)*q.totient ≤ 2000*((shortResidues n).card:ℚ)+512000 := by linarith
  exact_mod_cast result


end FareyGapResearch

-- PrimeCountBounds
namespace FareyGapBound

open Finset

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def primesThrough (k : ℕ) := (range (k+1)).filter Nat.Prime

private theorem complementary_card {s t : Finset ℕ} (h : s.card ≤ t.card) :
    (s \ t).card ≤ (t \ s).card := by
  have a := card_sdiff_add_card_inter s t
  have b := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at b
  omega

/-- Among sets with at least as many primes as there are up to k, the
product is minimized by taking the primes up to k. -/
theorem primorial_le (n k : ℕ) (hn : 0<n) (hk : 0<k)
    (size : (primesThrough k).card ≤ n.primeFactors.card) :
    (∏ p ∈ primesThrough k, p) ≤ n := by
  let s := primesThrough k
  let t := n.primeFactors
  have low : (∏ p ∈ s \ t, p) ≤ k^(s \ t).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1)
  have high : k^(t \ s).card ≤ ∏ p ∈ t \ s, p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    obtain ⟨pt,ps⟩ := mem_sdiff.mp hp
    by_contra! h
    exact ps (mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors pt⟩)
  have e := Nat.pow_le_pow_right hk (complementary_card size)
  have combined := Nat.mul_le_mul_left (∏ p ∈ s ∩ t, p) (low.trans (e.trans high))
  rw [Finset.prod_inter_mul_prod_sdiff,inter_comm s t,Finset.prod_inter_mul_prod_sdiff] at combined
  exact combined.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

theorem prime_count_eight {n : ℕ} (hn : 0<n) (limit : n<223092870) : n.primeFactors.card≤8 := by
  by_contra! h
  have s : (primesThrough 23).card = 9 := by decide
  have prod : (∏ p ∈ primesThrough 23, p) = 223092870 := by decide
  have contradiction := primorial_le n 23 hn (by decide) (by omega)
  omega

private def unitWeight (p : ℕ) : ℚ := 1-1/(p:ℚ)

private theorem weight_nonneg {p : ℕ} (hp : 0<p) : 0≤unitWeight p := by
  have h : (1:ℚ)≤p := by exact_mod_cast hp
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h)

private theorem weight_mono {p q : ℕ} (hp : 0<p) (h : p≤q) : unitWeight p≤unitWeight q := by
  have pos : (0:ℚ)<p := by exact_mod_cast hp
  have less : (p:ℚ)≤q := by exact_mod_cast h
  exact sub_le_sub_left (one_div_le_one_div_of_le pos less) _

/-- The Euler product for n is at least the product over the smallest
primes whenever their number bounds the number of distinct factors of n. -/
theorem totient_density_min (n k : ℕ) (hn : 0<n) (hk : 0<k)
    (size : n.primeFactors.card ≤ (primesThrough k).card) :
    density (primesThrough k) ≤ (n.totient:ℚ)/n := by
  let s := primesThrough k
  let t := n.primeFactors
  have low : (∏ p ∈ s \ t, unitWeight p) ≤ (unitWeight k)^(s \ t).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => weight_nonneg (mem_filter.mp (mem_sdiff.mp hp).1).2.pos) ?_
    intro p hp
    have hp' := mem_filter.mp (mem_sdiff.mp hp).1
    exact weight_mono hp'.2.pos (Nat.lt_succ_iff.mp (mem_range.mp hp'.1))
  have high : (unitWeight k)^(t \ s).card ≤ ∏ p ∈ t \ s, unitWeight p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => weight_nonneg hk) fun p hp => weight_mono hk ?_
    obtain ⟨pt,ps⟩ := mem_sdiff.mp hp
    by_contra! h
    exact ps (mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors pt⟩)
  have wle : unitWeight k ≤ 1 := sub_le_self _ (by positivity)
  have e := pow_le_pow_of_le_one (weight_nonneg hk) wle (complementary_card size)
  have pos : 0 ≤ ∏ p ∈ s ∩ t, unitWeight p := Finset.prod_nonneg fun p hp =>
    weight_nonneg (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2).pos
  have combined := mul_le_mul_of_nonneg_left (low.trans (e.trans high)) pos
  rw [Finset.prod_inter_mul_prod_sdiff,inter_comm s t,Finset.prod_inter_mul_prod_sdiff] at combined
  exact combined.trans_eq (FareyGapResearch.totient_density n hn)

private theorem density_numerical (k a b : ℕ) (hb : 0<b)
    (arith : a*(∏ p ∈ primesThrough k, p) ≤ (∏ p ∈ primesThrough k, (p-1))*b) :
    (a:ℚ)/b ≤ density (primesThrough k) := by
  let s := primesThrough k
  have pp (p : ℕ) (hp : p ∈ s) : 0<p := (mem_filter.mp hp).2.pos
  have e : density s = ((s.prod (fun p => p-1) : ℕ):ℚ)/((s.prod id : ℕ):ℚ) := by
    unfold density
    push_cast only [Nat.cast_prod]
    rw [←Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (pp p hp)]
    have nonzero : (p:ℚ) ≠ 0 := by exact_mod_cast (pp p hp).ne'
    change 1-1/(p:ℚ) = ((p:ℚ)-1)/(p:ℚ)
    field_simp
  change (a:ℚ)/b ≤ density s
  rw [e,div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast Finset.prod_pos (s:=s) pp)]
  exact_mod_cast arith

theorem density_through_ten_billion {n : ℕ} (hn : 0<n) (limit : n≤10^10) :
    (1575:ℚ)/10000 ≤ n.totient/(n:ℚ) := by
  have big : 10^10 < ∏ p ∈ primesThrough 31, p := by decide
  have cards : (primesThrough 31).card = (primesThrough 29).card+1 := by decide
  have count : n.primeFactors.card ≤ (primesThrough 29).card := by
    by_contra! bad
    exact (not_le_of_gt (limit.trans_lt big)) (primorial_le n 31 hn (by decide) (by omega))
  have v := density_numerical 29 1575 10000 (by decide) (by decide)
  exact v.trans (totient_density_min n 29 hn (by decide) count)

theorem density_through_ten45 {n : ℕ} (hn : 0<n) (limit : n≤10^45) :
    (110:ℚ)/1000 ≤ n.totient/(n:ℚ) := by
  have big : 10^45 < ∏ p ∈ primesThrough 113, p := by decide
  have cards : (primesThrough 113).card = (primesThrough 109).card+1 := by decide
  have count : n.primeFactors.card ≤ (primesThrough 109).card := by
    by_contra! bad
    exact (not_le_of_gt (limit.trans_lt big)) (primorial_le n 113 hn (by decide) (by omega))
  have v := density_numerical 109 110 1000 (by decide) (by decide)
  exact v.trans (totient_density_min n 109 hn (by decide) count)


end FareyGapBound

-- CertificateArithmetic
namespace FareyCertificate

/-- Primitivity is preserved when the thin strip is sliced in an integral
coordinate system of determinant one. -/
theorem common_divisors_after_change (h k c d u v p : ℤ) (det : h*d-k*c=1) :
    (p ∣ u ∧ p ∣ v) ↔ (p ∣ h*u+k*v ∧ p ∣ c*u+d*v) := by
  constructor
  · rintro ⟨pu,pv⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_right pu _) (dvd_mul_of_dvd_right pv _),
           dvd_add (dvd_mul_of_dvd_right pu _) (dvd_mul_of_dvd_right pv _)⟩
  · rintro ⟨pl,pt⟩
    have first : d*(h*u+k*v)-k*(c*u+d*v)=u := by linear_combination u*det
    have second : h*(c*u+d*v)-c*(h*u+k*v)=v := by linear_combination v*det
    constructor
    · rw [←first]; exact dvd_sub (dvd_mul_of_dvd_right pl _) (dvd_mul_of_dvd_right pt _)
    · rw [←second]; exact dvd_sub (dvd_mul_of_dvd_right pt _) (dvd_mul_of_dvd_right pl _)

/-- The odd-prime divisibility test used by the finite checker. Instantiate
`M = 2^32`; wraparound multiplication returns exactly this remainder. -/
theorem inverse_divisibility {M p v inv : ℕ} (hM : 0<M) (hp : 0<p) (hv : v<M)
    (inverse : p*inv ≡ 1 [MOD M]) : p ∣ v ↔ (v*inv)%M ≤ (M-1)/p := by
  constructor
  · rintro ⟨t,rfl⟩
    have bound : t ≤ p*t := Nat.le_mul_of_pos_left t hp
    have ht : t<M := by omega
    have congr : p*t*inv ≡ t [MOD M] := by
      simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using inverse.mul_right t
    have eq : (p*t*inv)%M = t := by
      change (p*t*inv)%M = t%M at congr
      rwa [Nat.mod_eq_of_lt ht] at congr
    rw [eq,Nat.le_div_iff_mul_le hp,Nat.mul_comm]
    omega
  · intro h
    let t := (v*inv)%M
    have prodBound : t*p ≤ M-1 := (Nat.le_div_iff_mul_le hp).mp h
    have cong : t*p ≡ v [MOD M] := by
      apply ((Nat.mod_modEq (v*inv) M).mul_right p).trans
      simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using inverse.mul_left v
    have eq := cong.eq_of_lt_of_lt (by omega) hv
    exact ⟨t,by rw [←eq,Nat.mul_comm]⟩

/-- A machine quotient estimated with an upward fixed-point reciprocal is at
most one above the true quotient. An exact multiplication decides the correction. -/
theorem reciprocal_estimate {M u A R : ℕ} (hM : 0<M) (hu : 0<u) (hA : A<M)
    (low : M ≤ R*u) (high : R*u < M+u) :
    A/u ≤ A*R/M ∧ A*R/M ≤ A/u+1 := by
  have divu := Nat.div_add_mod A u
  have divM := Nat.div_add_mod (A*R) M
  have ru := Nat.mod_lt A hu
  have rM := Nat.mod_lt (A*R) hM
  constructor
  · apply (Nat.le_div_iff_mul_le hM).mpr
    have h₁ := Nat.mul_le_mul_left (A/u) low
    have h₂ := Nat.mul_le_mul_right R (Nat.div_mul_le_self A u)
    calc
      A/u*M ≤ A/u*(R*u) := h₁
      _ = (A/u*u)*R := by ring
      _ ≤ A*R := h₂
  · have hprod : A*R*u < (A/u+2)*M*u := by
      have hh := Nat.mul_le_mul_left A (Nat.le_of_lt high)
      have small := Nat.mul_lt_mul_of_pos_right hA hu
      have next := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ A hu) hM
      nlinarith only [hh,small,next]
    have hq : A*R < (A/u+2)*M := (Nat.mul_lt_mul_right hu).mp hprod
    have quotient := (Nat.div_lt_iff_lt_mul hM).mpr hq
    omega

/-- The rectangular substrip used for the remaining finite orders lies in the
larger Farey strip. Reflecting it supplies the other orientation. -/
theorem selected_pair {n T H u v : ℕ} (uLo : 31*n≤100*u) (uHi : 1000*u≤445*n)
    (bottom : T≤u*v) (top : u*v<T+H) (diagonal : n*n<4*T)
    (box : 1000*(T+H)<310*n*(n-1)) (small : (445*n)^2<1000^2*T) :
    u<v ∧ v<n ∧ n<u+v := by
  have uSq := Nat.pow_le_pow_left uHi 2
  have lesser : u^2 < T := by nlinarith only [uSq,small]
  have uv : u<v := by
    by_contra! bad
    nlinarith only [Nat.mul_le_mul_left u bad,lesser,bottom]
  have pos : 0<n := by by_contra! hn; simp_all
  have vbound : v<n := by
    by_contra! bad
    have t1 := Nat.mul_le_mul_right v uLo
    have t2 := Nat.mul_le_mul_left (31*n) bad
    have t3 := Nat.mul_le_mul_left (310*n) (Nat.sub_le n 1)
    nlinarith only [top,box,t1,t2,t3]
  have tri : n<u+v := by
    by_contra! bad
    have sq := Nat.pow_le_pow_left bad 2
    have diff : 0 ≤ ((u:ℤ)-(v:ℤ))^2 := sq_nonneg _
    zify at sq diagonal bottom
    nlinarith only [sq,diagonal,bottom,diff]
  exact ⟨uv,vbound,tri⟩


end FareyCertificate

-- SelectedOrders
namespace FareyGapResearch

open Finset OMA.S_oeis_a262669 FareyGapBound

set_option maxRecDepth 12000

def numeratorWindow (q : ℕ) := Icc ((31*q+99)/100) (445*q/1000)

def partners (T H u : ℕ) := (Icc ((T-1)/u+1) ((T+H-1)/u)).filter (fun v => u.Coprime v)

def halfCount (q T H : ℕ) := ∑ u ∈ numeratorWindow q, (partners T H u).card

private def selectedPairs (n : ℕ) := ((numeratorWindow (n+1)) ×ˢ (Icc 1 n)).filter
  (fun z => z.1.Coprime z.2 ∧ total n≤z.1*z.2 ∧ z.1*z.2<total (n+1))

private theorem numerator_inequalities {q u : ℕ} (hu : u∈numeratorWindow q) :
    31*q≤100*u ∧ 1000*u≤445*q := by
  rcases mem_Icc.mp hu with ⟨h1,h2⟩
  omega

theorem partner_interval {T H u v : ℕ} (ht : 0<T) (hu : 0<u) :
    v ∈ partners T H u ↔ u.Coprime v ∧ T≤u*v ∧ u*v<T+H := by
  simp only [partners,mem_filter,mem_Icc,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hu,
    Nat.le_div_iff_mul_le hu]
  rw [Nat.mul_comm v u]
  omega

/-- In all selected density bands the quotient loop can examine only the
first and second integers after floor((T-1)/u). -/
theorem at_most_two_partners {T H u v : ℕ} (ht : 0<T) (hu : 0<u)
    (thin : H<2*u) (mem : v∈partners T H u) :
    v=(T-1)/u+1 ∨ v=(T-1)/u+2 := by
  have vlim := mem_Icc.mp (mem_filter.mp mem).1
  have top := Nat.lt_mul_div_succ (T-1) hu
  have bound : (T+H-1)/u < (T-1)/u+3 := by
    apply (Nat.div_lt_iff_lt_mul hu).mpr
    have sub : T+H-1=(T-1)+H := by omega
    rw [sub]
    nlinarith only [top,thin]
  omega

/-- A half-strip certificate uses just the row counts accessible to the
integer verifier. The conclusion is the registered Farey-gap inequality. -/
theorem strict_of_half_count (n : ℕ) (hn : 1≤n) (range : n+1<223092870)
    (large : (n+1)^2 < 4*total n)
    (box : 1000*(total n+(n+1).totient)<310*(n+1)*n)
    (corner : (445*(n+1))^2<1000^2*total n)
    (cut : 607*(n+1)^2≤2000*(total (n+1)-1))
    (counts : 393*(n+1).totient+512000 < 2000*halfCount (n+1) (total n) (n+1).totient) :
    a n < a (n+1) := by
  let q := n+1
  let T := total n
  let H := (n+1).totient
  have tp : 0<T := total_positive hn
  have sq : q*q<4*T := by simpa [q,T,pow_two] using large
  have bnd : 1000*(T+H)<310*q*(q-1) := by simpa [T,H,q] using box
  have crnr : (445*q)^2<1000^2*T := corner
  have newT : total (n+1)=T+H := total_succ n
  have geom {u v : ℕ} (hw : u∈numeratorWindow q) (lo : T≤u*v) (hi : u*v<T+H) :
      u<v ∧ v<q ∧ q<u+v := by
    obtain ⟨h1,h2⟩ := numerator_inequalities hw
    exact FareyCertificate.selected_pair h1 h2 lo hi sq bnd crnr
  have up {u : ℕ} (hw : u∈numeratorWindow q) : 0<u := by
    have h := (numerator_inequalities hw).1
    dsimp [q] at h
    omega
  have membership (u v : ℕ) : (u,v)∈selectedPairs n ↔
      u∈numeratorWindow q ∧ 1≤v ∧ v≤n ∧ u.Coprime v ∧ T≤u*v ∧ u*v<T+H := by
    simp only [selectedPairs,mem_filter,mem_product,mem_Icc,newT,q,T]
    tauto
  have inside : selectedPairs n ⊆ strip n := by
    rintro ⟨u,v⟩ hz
    obtain ⟨hw,vp,vn,cp,lo,hi⟩ := (membership u v).mp hz
    obtain ⟨ltv,_,sum⟩ := geom hw lo hi
    simp only [strip,denominatorPairs,mem_filter,mem_product,mem_Icc,newT]
    exact ⟨⟨⟨⟨up hw,by omega⟩,vp,vn⟩,cp,by dsimp [q] at sum; omega⟩,sum,lo,hi⟩
  have oriented : ∀ z∈selectedPairs n, z.1<z.2 := by
    rintro ⟨u,v⟩ hz
    obtain ⟨hw,_,_,_,lo,hi⟩ := (membership u v).mp hz
    exact (geom hw lo hi).1
  have tally : (selectedPairs n).card=halfCount q T H := by
    rw [selectedPairs,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product,halfCount]
    apply Finset.sum_congr rfl
    intro u hw
    have fiber : (Icc 1 n).filter (fun v => u.Coprime v ∧ T≤u*v ∧ u*v<total (n+1)) =
        partners T H u := by
      ext v
      rw [mem_filter,mem_Icc,partner_interval tp (up hw),newT]
      constructor
      · exact fun h => h.2
      · intro h
        obtain ⟨ltv,vq,_⟩ := geom hw h.2.1 h.2.2
        exact ⟨⟨by omega,by dsimp [q] at vq; omega⟩,h⟩
    simpa only [Finset.card_eq_sum_ones,Finset.sum_filter] using congrArg Finset.card fiber
  have primes := prime_count_eight (n:=q) (by dsimp [q]; omega) range
  have powBound : 2^q.primeFactors.card≤256 := Nat.pow_le_pow_right (by decide : 0<2) primes
  apply strict_from_selected n hn large (selectedPairs n) inside oriented (boundary_lower n cut powBound)
  rw [tally]
  exact counts


end FareyGapResearch

-- HyperbolaBridge
namespace FareyGapResearch

open Finset OMA.S_oeis_a262669

def hyperbola (n t : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter
    (fun z => z.1.Coprime z.2 ∧ z.1*z.2 ≤ t)

private def triangle (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter
    (fun z => z.1.Coprime z.2 ∧ z.1+z.2 ≤ n)

private def lowerBox (n : ℕ) := ((Icc 2 n) ×ˢ (Icc 1 n)).filter
    (fun z => z.1.Coprime z.2 ∧ z.2 < z.1)

private theorem diagonal_change (n : ℕ) : (triangle n).card = (lowerBox n).card := by
  refine Finset.card_bij (fun z _ => (z.1+z.2,z.1)) ?_ ?_ ?_
  · rintro ⟨u,v⟩ hz
    simp only [triangle,lowerBox,mem_filter,mem_product,mem_Icc] at hz ⊢
    obtain ⟨⟨⟨up,un⟩,⟨vp,vn⟩⟩,cp,lim⟩ := hz
    refine ⟨⟨⟨by omega,lim⟩,up,un⟩,?_,by omega⟩
    simpa [Nat.add_comm] using cp.symm
  · rintro ⟨u,v⟩ _ ⟨a,b⟩ _ eq
    obtain ⟨e1,e2⟩ := Prod.mk.inj eq
    exact Prod.ext e2 (by omega)
  · rintro ⟨s,j⟩ hz
    simp only [lowerBox,mem_filter,mem_product,mem_Icc] at hz
    obtain ⟨⟨⟨sp,sn⟩,⟨jp,jn⟩⟩,cp,js⟩ := hz
    refine ⟨(j,s-j),?_,Prod.ext (by change j+(s-j)=s; omega) rfl⟩
    simp only [triangle,mem_filter,mem_product,mem_Icc]
    exact ⟨⟨⟨jp,jn⟩,⟨by omega,by omega⟩⟩,(Nat.coprime_sub_self_right js.le).mpr cp.symm,by omega⟩

private theorem lower_fiber {n s : ℕ} (hs : s ∈ Icc 2 n) :
    ((Icc 1 n).filter (fun j => s.Coprime j ∧ j<s)).card = s.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext j
  simp only [mem_filter,mem_Icc,mem_range]
  have bounds := mem_Icc.mp hs
  by_cases zero : j=0
  · subst j; simp [show s ≠ 1 by omega]
  · omega

/-- The removed triangle contains one reduced numerator for each totient
residue of denominators 2 through n. -/
theorem triangle_count (n : ℕ) (hn : 1≤n) : (triangle n).card+1 = total n := by
  have lower : (lowerBox n).card = ∑ s ∈ Icc 2 n, s.totient := by
    rw [lowerBox,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s hs
    simpa only [Finset.card_eq_sum_ones,Finset.sum_filter] using lower_fiber hs
  have cut : Icc 1 n = insert 1 (Icc 2 n) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  have fresh : 1 ∉ Icc 2 n := by simp
  rw [diagonal_change,lower,total,cut,Finset.sum_insert fresh,Nat.totient_one,add_comm]

private theorem product_le_of_sum {u v n t : ℕ} (hs : u+v≤n) (h : n^2≤4*t) : u*v≤t := by
  have sq := Nat.pow_le_pow_left hs 2
  have diff : 0≤((u:ℤ)-(v:ℤ))^2 := sq_nonneg _
  zify at sq h ⊢
  nlinarith only [sq,h,diff]

theorem hyperbola_decomposition (n t : ℕ) (hn : 1≤n) (cap : n^2≤4*t) :
    (hyperbola n t).card+1 =
      ((denominatorPairs n).filter (fun z => z.1*z.2≤t)).card+total n := by
  let box := hyperbola n t
  have small : box.filter (fun z => z.1+z.2≤n) = triangle n := by
    ext ⟨u,v⟩
    simp only [box,hyperbola,triangle,mem_filter,mem_product,mem_Icc]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.1,product_le_of_sum h.2.2 cap⟩,h.2.2⟩
  have big : box.filter (fun z => ¬z.1+z.2≤n) =
      (denominatorPairs n).filter (fun z => z.1*z.2≤t) := by
    ext ⟨u,v⟩
    simp only [box,hyperbola,denominatorPairs,mem_filter,mem_product,mem_Icc]
    omega
  have split := card_filter_add_card_filter_not (s:=box) (fun z => z.1+z.2≤n)
  rw [small,big] at split
  have count := triangle_count n hn
  change box.card+1 = _
  omega

/-- NOELOO6's integer hyperbola criterion implies the inequality on the
three registered kinds of Farey gaps. -/
theorem registered_size_of_hyperbola (n : ℕ) (hn : 1≤n) (diagonal : n^2≤4*total n)
    (upper : 3*(hyperbola n (total n)).card+3 ≤ 4*total n) : 2*a n+e n≤c n := by
  have h := hyperbola_decomposition n (total n) hn diagonal
  have b := (registered_counts n).2.1
  have s := (registered_counts n).2.2
  omega


end FareyGapResearch

-- MobiusBox
namespace FareyGapResearch

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem moebius_divisor_sum (j : ℕ) :
    (∑ d ∈ j.divisors, μ d) = if j=1 then (1:ℤ) else 0 := by
  rw [←ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

private theorem primitive_indicator {n u v : ℕ} (up : 0<u) (un : u≤n) :
    (if u.Coprime v then (1:ℤ) else 0) =
      ∑ d ∈ Icc 1 n, if d∣u ∧ d∣v then μ d else 0 := by
  have support : (Icc 1 n).filter (fun d => d∣u ∧ d∣v) = (u.gcd v).divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨_,du,dv⟩
      exact ⟨Nat.dvd_gcd du dv,(Nat.gcd_pos_of_pos_left v up).ne'⟩
    · rintro ⟨hd,_⟩
      have du := hd.trans (Nat.gcd_dvd_left u v)
      have dv := hd.trans (Nat.gcd_dvd_right u v)
      exact ⟨⟨Nat.pos_of_dvd_of_pos du up,(Nat.le_of_dvd up du).trans un⟩,du,dv⟩
  rw [←Finset.sum_filter,support,moebius_divisor_sum]

/-- Möbius inversion for any finite region whose first coordinate lies
between 1 and n. It applies to both an entire square and a clipped hyperbola. -/
theorem primitive_expansion (n : ℕ) (S : Finset (ℕ × ℕ))
    (box : ∀ z ∈ S, 0<z.1 ∧ z.1≤n) :
    ((S.filter (fun z => z.1.Coprime z.2)).card:ℤ) =
      ∑ d ∈ Icc 1 n, μ d*((S.filter (fun z => d∣z.1 ∧ d∣z.2)).card:ℤ) := by
  classical
  calc
    _ = ∑ z ∈ S, if z.1.Coprime z.2 then (1:ℤ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ z ∈ S, ∑ d ∈ Icc 1 n, if d∣z.1 ∧ d∣z.2 then μ d else 0 :=
      Finset.sum_congr rfl fun z hz => primitive_indicator (box z hz).1 (box z hz).2
    _ = ∑ d ∈ Icc 1 n, ∑ z ∈ S, if d∣z.1 ∧ d∣z.2 then μ d else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [←Finset.sum_filter]
      simp [mul_comm]


end FareyGapResearch

-- ScaledBoxes
namespace FareyGapResearch

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def plainBox (n t : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun z => z.1*z.2≤t)

def scaledBox (n t d : ℕ) := ((Icc 1 (n/d)) ×ˢ (Icc 1 (n/d))).filter
  (fun z => d^2*(z.1*z.2)≤t)

private theorem box_scaled_count (n t d : ℕ) (hd : 0<d) :
    (scaledBox n t d).card =
      ((plainBox n t).filter (fun z => d∣z.1 ∧ d∣z.2)).card := by
  refine Finset.card_bij (fun z _ => (d*z.1,d*z.2)) ?_ ?_ ?_
  · rintro ⟨u,v⟩ h
    simp only [scaledBox,plainBox,mem_filter,mem_product,mem_Icc] at h ⊢
    obtain ⟨⟨⟨up,ub⟩,⟨vp,vb⟩⟩,lim⟩ := h
    have au : d*u≤n := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp ub
    have av : d*v≤n := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp vb
    have mult : d*u*(d*v)=d^2*(u*v) := by ring
    exact ⟨⟨⟨⟨Nat.mul_pos hd up,au⟩,Nat.mul_pos hd vp,av⟩,by rwa [mult]⟩,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨u,v⟩ _ ⟨x,y⟩ _ eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd a) (Nat.eq_of_mul_eq_mul_left hd b)
  · rintro ⟨u,v⟩ hz
    simp only [plainBox,mem_filter,mem_product,mem_Icc] at hz
    obtain ⟨⟨⟨⟨up,un⟩,⟨vp,vn⟩⟩,lim⟩,⟨x,rfl⟩,⟨y,rfl⟩⟩ := hz
    refine ⟨(x,y),?_,rfl⟩
    simp only [scaledBox,mem_filter,mem_product,mem_Icc]
    have xp : 1≤x := by
      by_contra! h
      have zero : x=0 := by omega
      simp [zero] at up
    have yp : 1≤y := by
      by_contra! h
      have zero : y=0 := by omega
      simp [zero] at vp
    exact ⟨⟨⟨xp,(Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using un)⟩,
      yp,(Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using vn)⟩,by nlinarith only [lim]⟩

theorem hyperbola_expansion (n t : ℕ) :
    ((hyperbola n t).card:ℤ) = ∑ d ∈ Icc 1 n, μ d*((scaledBox n t d).card:ℤ) := by
  have set_eq : hyperbola n t = (plainBox n t).filter (fun z => z.1.Coprime z.2) := by
    ext z
    simp only [hyperbola,plainBox,mem_filter,mem_product]
    tauto
  have fits : ∀ z∈plainBox n t, 0<z.1 ∧ z.1≤n := by
    intro z hz
    exact mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1
  rw [set_eq,primitive_expansion n _ fits]
  apply Finset.sum_congr rfl
  intro d hd
  rw [box_scaled_count n t d (mem_Icc.mp hd).1]

private theorem scaled_square (n d : ℕ) : (scaledBox n (n^2) d).card = (n/d)^2 := by
  have both : scaledBox n (n^2) d = (Icc 1 (n/d)) ×ˢ (Icc 1 (n/d)) := by
    apply Finset.filter_true_of_mem
    rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    have scale : d*(n/d)≤n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have x := (Nat.mul_le_mul_left d (mem_Icc.mp hu).2).trans scale
    have y := (Nat.mul_le_mul_left d (mem_Icc.mp hv).2).trans scale
    change d^2*(u*v) ≤ n^2
    simpa [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul x y
  rw [both]
  simp [Nat.card_Icc,pow_two]

theorem primitive_square_count {n : ℕ} (hn : 1≤n) : (hyperbola n (n^2)).card+1=2*total n := by
  have box : (denominatorPairs n).filter (fun z => z.1*z.2≤n^2) = denominatorPairs n := by
    apply Finset.filter_true_of_mem
    rintro ⟨u,v⟩ h
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp h).1
    simp only [pow_two]
    exact Nat.mul_le_mul (mem_Icc.mp a).2 (mem_Icc.mp b).2
  have eq := hyperbola_decomposition n (n^2) hn (by omega)
  rw [box,all_denominator_count] at eq
  omega

theorem square_moebius_sum (n : ℕ) : ((hyperbola n (n^2)).card:ℤ) =
    ∑ d ∈ Icc 1 n, μ d*(((n/d)^2:ℕ):ℤ) := by
  rw [hyperbola_expansion]
  apply Finset.sum_congr rfl
  intro d _
  rw [scaled_square n d]


end FareyGapResearch

-- GridPacking
namespace FareyGrid

open Finset

abbrev Point := ℕ × ℕ

def Downward (s : Finset Point) : Prop :=
  ∀ {a b x y : ℕ}, (x,y)∈s → a≤x → b≤y → (a,b)∈s

def coarse (s : Finset Point) (L h : ℕ) :=
  ((range (L/h)) ×ˢ (range (L/h))).filter
    (fun z => (h*(z.1+1)-1,h*(z.2+1)-1)∈s)

private def paint (h : ℕ) (z : Point × Point) : Point :=
  (h*z.1.1+z.2.1,h*z.1.2+z.2.2)

private def readCell (h : ℕ) (z : Point) : Point × Point :=
  ((z.1/h,z.2/h),(z.1%h,z.2%h))

private theorem read_painted {h : ℕ} (hh : 0<h) (z : Point × Point)
    (hr : z.2 ∈ (range h) ×ˢ (range h)) : readCell h (paint h z)=z := by
  obtain ⟨rx,ry⟩ := mem_product.mp hr
  have x := mem_range.mp rx
  have y := mem_range.mp ry
  simp [readCell,paint,Nat.mul_add_div hh,Nat.div_eq_of_lt x,Nat.div_eq_of_lt y,
    Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y]

private def shiftCell (h : ℕ) (z : Point) : Point × Point :=
  ((z.1/h-1,z.2/h-1),(z.1%h,z.2%h))

private def undoShift (h : ℕ) (z : Point × Point) : Point :=
  (h*(z.1.1+1)+z.2.1,h*(z.1.2+1)+z.2.2)

private theorem div_positive {h x : ℕ} (hh : 0<h) (hx : h≤x) : 1≤x/h :=
  (Nat.le_div_iff_mul_le hh).mpr (by simpa using hx)

private theorem undo_shifted {h : ℕ} (hh : 0<h) (z : Point) (hx : h≤z.1) (hy : h≤z.2) :
    undoShift h (shiftCell h z)=z := by
  simp [undoShift,shiftCell,Nat.sub_add_cancel (div_positive hh hx),
    Nat.sub_add_cancel (div_positive hh hy),Nat.div_add_mod]

/-- An inner grid tiles part of a downward-closed set with full h-by-h cells.
Only two boundary strips of width h are needed in the reverse inequality. -/
theorem packing (s : Finset Point) (L h : ℕ) (hh : 0<h) (down : Downward s)
    (fits : s ⊆ (range L) ×ˢ (range L)) :
    h^2*(coarse s L h).card ≤ s.card ∧
      s.card ≤ h^2*(coarse s L h).card+2*h*L := by
  let c := coarse s L h
  let cells := c ×ˢ ((range h) ×ˢ (range h))
  have count : cells.card=h^2*c.card := by simp [cells,pow_two,Nat.mul_comm,Nat.mul_left_comm]
  have forward : cells.card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (paint h)
    · intro z hz
      obtain ⟨hc,hr⟩ := mem_product.mp hz
      have corner := (mem_filter.mp hc).2
      obtain ⟨x,y⟩ := mem_product.mp hr
      have xpos := mem_range.mp x
      have ypos := mem_range.mp y
      apply down corner
      · change h*z.1.1+z.2.1 ≤ h*(z.1.1+1)-1
        rw [Nat.mul_succ]; omega
      · change h*z.1.2+z.2.2 ≤ h*(z.1.2+1)-1
        rw [Nat.mul_succ]; omega
    · intro z hz w hw eq
      calc z = readCell h (paint h z) := (read_painted hh z (mem_product.mp hz).2).symm
           _ = readCell h (paint h w) := congrArg (readCell h) eq
           _ = w := read_painted hh w (mem_product.mp hw).2
  let interior := s.filter (fun z => h≤z.1 ∧ h≤z.2)
  have interior_count : interior.card≤cells.card := by
    apply Finset.card_le_card_of_injOn (shiftCell h)
    · intro z hz
      obtain ⟨member,hx,hy⟩ := mem_filter.mp hz
      obtain ⟨x,y⟩ := mem_product.mp (fits member)
      have xl := Nat.div_le_div_right (mem_range.mp x).le (c:=h)
      have yl := Nat.div_le_div_right (mem_range.mp y).le (c:=h)
      have xp := div_positive hh hx
      have yp := div_positive hh hy
      have xu := Nat.div_add_mod z.1 h
      have yu := Nat.div_add_mod z.2 h
      apply mem_product.mpr
      constructor
      · apply mem_filter.mpr
        constructor
        · apply mem_product.mpr
          exact ⟨mem_range.mpr (by dsimp [shiftCell]; omega),mem_range.mpr (by dsimp [shiftCell]; omega)⟩
        · dsimp [shiftCell]
          rw [Nat.sub_add_cancel xp,Nat.sub_add_cancel yp]
          apply down (show (z.1,z.2)∈s from member) <;> omega
      · exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh),mem_range.mpr (Nat.mod_lt _ hh)⟩
    · intro z hz w hw eq
      have a := (mem_filter.mp hz).2
      have b := (mem_filter.mp hw).2
      calc z = undoShift h (shiftCell h z) := (undo_shifted hh z a.1 a.2).symm
           _ = undoShift h (shiftCell h w) := congrArg (undoShift h) eq
           _ = w := undo_shifted hh w b.1 b.2
  let edge := s.filter (fun z => ¬(h≤z.1 ∧ h≤z.2))
  have belt : edge ⊆ ((range h) ×ˢ (range L)) ∪ ((range L) ×ˢ (range h)) := by
    intro z hz
    obtain ⟨member,outside⟩ := mem_filter.mp hz
    obtain ⟨x,y⟩ := mem_product.mp (fits member)
    by_cases left : z.1<h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_range.mpr left,y⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨x,mem_range.mpr (by omega)⟩)
  have edge_count := (card_le_card belt).trans (card_union_le _ _)
  simp only [card_product,card_range] at edge_count
  have partition := card_filter_add_card_filter_not (s:=s) (fun z => h≤z.1 ∧ h≤z.2)
  change interior.card+edge.card=s.card at partition
  rw [count] at forward interior_count
  refine ⟨forward,?_⟩
  change s.card≤h^2*c.card+2*h*L
  nlinarith only [partition,edge_count,interior_count]


end FareyGrid

-- GridHyperbola
namespace FareyGrid

open Finset

def sampled (n d A B : ℕ) :=
  ((range (n/d)) ×ˢ (range (n/d))).filter
    (fun z => B*d^2*((z.1+1)*(z.2+1)) ≤ A*n^2)

def raster (n A B : ℕ) :=
  ((range n) ×ˢ (range n)).filter
    (fun z => B*((z.1+1)*(z.2+1)) ≤ A*n^2)

private theorem raster_down (n A B : ℕ) : Downward (raster n A B) := by
  intro a b x y hz ax by'
  obtain ⟨sq,bound⟩ := mem_filter.mp hz
  obtain ⟨xl,yl⟩ := mem_product.mp sq
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (ax.trans_lt (mem_range.mp xl)),
    mem_range.mpr (by'.trans_lt (mem_range.mp yl))⟩,
    (Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.succ_le_succ ax) (Nat.succ_le_succ by'))).trans bound⟩

private theorem sampled_one (n A B : ℕ) : sampled n 1 A B = raster n A B := by
  simp [sampled,raster]

private theorem coarse_sampled (L h A B : ℕ) (hh : 0<h) :
    coarse (raster L A B) L h = sampled L h A B := by
  ext ⟨u,v⟩
  simp only [coarse,sampled,mem_filter,mem_product,mem_range]
  apply and_congr_right
  rintro ⟨ul,vl⟩
  have ux : h*(u+1)≤L := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hh).mp ul
  have vx : h*(v+1)≤L := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hh).mp vl
  have pu : 0<h*(u+1) := Nat.mul_pos hh (Nat.succ_pos u)
  have pv : 0<h*(v+1) := Nat.mul_pos hh (Nat.succ_pos v)
  simp only [raster,mem_filter,mem_product,mem_range,Nat.sub_add_cancel pu,Nat.sub_add_cancel pv]
  have a : h*(u+1)-1<L := by omega
  have b : h*(v+1)-1<L := by omega
  have identity : B*(h*(u+1)*(h*(v+1)))=B*h^2*((u+1)*(v+1)) := by ring
  simp only [a,b,and_self,true_and,identity]

private theorem scale_sampled (n d A B k : ℕ) (hk : 0<k) :
    sampled (k*n) (k*d) A B = sampled n d A B := by
  ext ⟨u,v⟩
  simp only [sampled,mem_filter,mem_product,mem_range,Nat.mul_div_mul_left _ _ hk]
  apply and_congr_right
  intro _
  have l : B*(k*d)^2*((u+1)*(v+1)) = k^2*(B*d^2*((u+1)*(v+1))) := by ring
  have r : A*(k*n)^2=k^2*(A*n^2) := by ring
  rw [l,r]
  exact ⟨fun e => Nat.le_of_mul_le_mul_left e (Nat.pow_pos hk),Nat.mul_le_mul_left (k^2)⟩

/-- Compare an arbitrary sample scale d with a fixed rational grid of
resolution k. All quantities are integers, so this entails no quadrature axiom. -/
theorem compare_grids (n d k A B : ℕ) (hn : 0<n) (hd : 0<d) (hk : 0<k) :
    n^2*(raster k A B).card ≤ (k*d)^2*(sampled n d A B).card + 2*(k*d)*(n*k) ∧
    (k*d)^2*(sampled n d A B).card ≤ n^2*(raster k A B).card+2*n*(n*k) := by
  let S := raster (n*k) A B
  have fits : S ⊆ (range (n*k)) ×ˢ (range (n*k)) := Finset.filter_subset _ _
  have one := packing S (n*k) n hn (raster_down _ _ _) fits
  have two := packing S (n*k) (k*d) (Nat.mul_pos hk hd) (raster_down _ _ _) fits
  have t1 : coarse S (n*k) n = raster k A B := by
    rw [coarse_sampled _ _ _ _ hn]
    simpa only [Nat.mul_one,sampled_one] using scale_sampled k 1 A B n hn
  have t2 : coarse S (n*k) (k*d) = sampled n d A B := by
    rw [coarse_sampled _ _ _ _ (Nat.mul_pos hk hd),Nat.mul_comm n k,scale_sampled _ _ _ _ _ hk]
  rw [t1] at one
  rw [t2] at two
  exact ⟨one.1.trans two.2,two.1.trans one.2⟩

theorem sampled_box_count (n d A B : ℕ) (hB : 0<B) :
    (sampled n d A B).card=(FareyGapResearch.scaledBox n (A*n^2/B) d).card := by
  refine Finset.card_bij (fun z _ => (z.1+1,z.2+1)) ?_ ?_ ?_
  · rintro ⟨u,v⟩ h
    simp only [sampled,FareyGapResearch.scaledBox,mem_filter,mem_product,mem_range,mem_Icc] at h ⊢
    obtain ⟨⟨ul,vl⟩,bound⟩ := h
    exact ⟨⟨⟨by omega,ul⟩,by omega,vl⟩,(Nat.le_div_iff_mul_le hB).mpr (by nlinarith only [bound])⟩
  · rintro ⟨u,v⟩ _ ⟨x,y⟩ _ eq
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨x,y⟩ h
    simp only [FareyGapResearch.scaledBox,mem_filter,mem_product,mem_Icc] at h
    obtain ⟨⟨⟨xp,xl⟩,⟨yp,yl⟩⟩,bound⟩ := h
    refine ⟨(x-1,y-1),?_,Prod.ext (Nat.sub_add_cancel xp) (Nat.sub_add_cancel yp)⟩
    simp only [sampled,mem_filter,mem_product,mem_range,Nat.sub_add_cancel xp,Nat.sub_add_cancel yp]
    have cap := (Nat.le_div_iff_mul_le hB).mp bound
    exact ⟨⟨by omega,by omega⟩,by nlinarith only [cap]⟩


end FareyGrid

-- GridRows
namespace FareyGrid

open Finset

def gridRow (n A B i : ℕ) := min n (A*n^2/(B*(i+1)))

def rowSum (n A B start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => rowSum n A B start k + gridRow n A B (start+k)

theorem rowSum_eq (n A B start len : ℕ) :
    rowSum n A B start len = ∑ j ∈ range len, gridRow n A B (start+j) := by
  induction len with
  | zero => simp [rowSum]
  | succ k ih => rw [rowSum,ih,sum_range_succ]

theorem rowSum_split (n A B start a b : ℕ) :
    rowSum n A B start (a+b) = rowSum n A B start a + rowSum n A B (start+a) b := by
  induction b with
  | zero => simp [rowSum]
  | succ j ih =>
    rw [Nat.add_succ,rowSum,rowSum,ih]
    simp only [Nat.add_assoc]

theorem raster_rows (n A B : ℕ) (hB : 0<B) : (raster n A B).card = rowSum n A B 0 n := by
  rw [raster,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product,rowSum_eq]
  apply Finset.sum_congr rfl
  intro u hu
  have s : (range n).filter (fun v => B*((u+1)*(v+1))≤A*n^2) = range (gridRow n A B u) := by
    ext v
    simp only [mem_filter,mem_range,gridRow,lt_min_iff]
    apply and_congr_right
    intro _
    change _ ↔ v+1 ≤ A*n^2/(B*(u+1))
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hB (Nat.succ_pos u))]
    simp only [Nat.mul_assoc,Nat.mul_comm]
  have cnt := congrArg Finset.card s
  simp only [card_range] at cnt
  simpa only [Finset.card_eq_sum_ones,Finset.sum_filter,Nat.zero_add] using cnt


end FareyGrid

-- GridCertificate
namespace FareyGrid

-- Generated by build_grid_certificate.py. Each leaf is evaluated by the Lean kernel.
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private theorem joinRows (n A B start middle len leftLen rightLen value leftVal rightVal : ℕ)
    (cut : len=leftLen+rightLen) (next : middle=start+leftLen) (sum : leftVal+rightVal=value)
    (left : rowSum n A B start leftLen=leftVal) (right : rowSum n A B middle rightLen=rightVal) :
    rowSum n A B start len=value := by
  rw [cut,rowSum_split,←next,left,right,sum]

private theorem grid_0_256 : rowSum 65536 3041 10000 0 256 = 16777216 :=
  by decide

private theorem grid_256_512 : rowSum 65536 3041 10000 256 256 = 16777216 :=
  by decide

private theorem grid_0_512 : rowSum 65536 3041 10000 0 512 = 33554432 :=
  joinRows 65536 3041 10000 0 256 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_0_256 grid_256_512

private theorem grid_512_768 : rowSum 65536 3041 10000 512 256 = 16777216 :=
  by decide

private theorem grid_768_1024 : rowSum 65536 3041 10000 768 256 = 16777216 :=
  by decide

private theorem grid_512_1024 : rowSum 65536 3041 10000 512 512 = 33554432 :=
  joinRows 65536 3041 10000 512 768 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_512_768 grid_768_1024

private theorem grid_0_1024 : rowSum 65536 3041 10000 0 1024 = 67108864 :=
  joinRows 65536 3041 10000 0 512 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_0_512 grid_512_1024

private theorem grid_1024_1280 : rowSum 65536 3041 10000 1024 256 = 16777216 :=
  by decide

private theorem grid_1280_1536 : rowSum 65536 3041 10000 1280 256 = 16777216 :=
  by decide

private theorem grid_1024_1536 : rowSum 65536 3041 10000 1024 512 = 33554432 :=
  joinRows 65536 3041 10000 1024 1280 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_1024_1280 grid_1280_1536

private theorem grid_1536_1792 : rowSum 65536 3041 10000 1536 256 = 16777216 :=
  by decide

private theorem grid_1792_2048 : rowSum 65536 3041 10000 1792 256 = 16777216 :=
  by decide

private theorem grid_1536_2048 : rowSum 65536 3041 10000 1536 512 = 33554432 :=
  joinRows 65536 3041 10000 1536 1792 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_1536_1792 grid_1792_2048

private theorem grid_1024_2048 : rowSum 65536 3041 10000 1024 1024 = 67108864 :=
  joinRows 65536 3041 10000 1024 1536 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_1024_1536 grid_1536_2048

private theorem grid_0_2048 : rowSum 65536 3041 10000 0 2048 = 134217728 :=
  joinRows 65536 3041 10000 0 1024 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_0_1024 grid_1024_2048

private theorem grid_2048_2304 : rowSum 65536 3041 10000 2048 256 = 16777216 :=
  by decide

private theorem grid_2304_2560 : rowSum 65536 3041 10000 2304 256 = 16777216 :=
  by decide

private theorem grid_2048_2560 : rowSum 65536 3041 10000 2048 512 = 33554432 :=
  joinRows 65536 3041 10000 2048 2304 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_2048_2304 grid_2304_2560

private theorem grid_2560_2816 : rowSum 65536 3041 10000 2560 256 = 16777216 :=
  by decide

private theorem grid_2816_3072 : rowSum 65536 3041 10000 2816 256 = 16777216 :=
  by decide

private theorem grid_2560_3072 : rowSum 65536 3041 10000 2560 512 = 33554432 :=
  joinRows 65536 3041 10000 2560 2816 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_2560_2816 grid_2816_3072

private theorem grid_2048_3072 : rowSum 65536 3041 10000 2048 1024 = 67108864 :=
  joinRows 65536 3041 10000 2048 2560 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_2048_2560 grid_2560_3072

private theorem grid_3072_3328 : rowSum 65536 3041 10000 3072 256 = 16777216 :=
  by decide

private theorem grid_3328_3584 : rowSum 65536 3041 10000 3328 256 = 16777216 :=
  by decide

private theorem grid_3072_3584 : rowSum 65536 3041 10000 3072 512 = 33554432 :=
  joinRows 65536 3041 10000 3072 3328 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_3072_3328 grid_3328_3584

private theorem grid_3584_3840 : rowSum 65536 3041 10000 3584 256 = 16777216 :=
  by decide

private theorem grid_3840_4096 : rowSum 65536 3041 10000 3840 256 = 16777216 :=
  by decide

private theorem grid_3584_4096 : rowSum 65536 3041 10000 3584 512 = 33554432 :=
  joinRows 65536 3041 10000 3584 3840 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_3584_3840 grid_3840_4096

private theorem grid_3072_4096 : rowSum 65536 3041 10000 3072 1024 = 67108864 :=
  joinRows 65536 3041 10000 3072 3584 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_3072_3584 grid_3584_4096

private theorem grid_2048_4096 : rowSum 65536 3041 10000 2048 2048 = 134217728 :=
  joinRows 65536 3041 10000 2048 3072 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_2048_3072 grid_3072_4096

private theorem grid_0_4096 : rowSum 65536 3041 10000 0 4096 = 268435456 :=
  joinRows 65536 3041 10000 0 2048 4096 2048 2048 268435456 134217728 134217728
    (by decide) (by decide) (by decide) grid_0_2048 grid_2048_4096

private theorem grid_4096_4352 : rowSum 65536 3041 10000 4096 256 = 16777216 :=
  by decide

private theorem grid_4352_4608 : rowSum 65536 3041 10000 4352 256 = 16777216 :=
  by decide

private theorem grid_4096_4608 : rowSum 65536 3041 10000 4096 512 = 33554432 :=
  joinRows 65536 3041 10000 4096 4352 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_4096_4352 grid_4352_4608

private theorem grid_4608_4864 : rowSum 65536 3041 10000 4608 256 = 16777216 :=
  by decide

private theorem grid_4864_5120 : rowSum 65536 3041 10000 4864 256 = 16777216 :=
  by decide

private theorem grid_4608_5120 : rowSum 65536 3041 10000 4608 512 = 33554432 :=
  joinRows 65536 3041 10000 4608 4864 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_4608_4864 grid_4864_5120

private theorem grid_4096_5120 : rowSum 65536 3041 10000 4096 1024 = 67108864 :=
  joinRows 65536 3041 10000 4096 4608 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_4096_4608 grid_4608_5120

private theorem grid_5120_5376 : rowSum 65536 3041 10000 5120 256 = 16777216 :=
  by decide

private theorem grid_5376_5632 : rowSum 65536 3041 10000 5376 256 = 16777216 :=
  by decide

private theorem grid_5120_5632 : rowSum 65536 3041 10000 5120 512 = 33554432 :=
  joinRows 65536 3041 10000 5120 5376 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_5120_5376 grid_5376_5632

private theorem grid_5632_5888 : rowSum 65536 3041 10000 5632 256 = 16777216 :=
  by decide

private theorem grid_5888_6144 : rowSum 65536 3041 10000 5888 256 = 16777216 :=
  by decide

private theorem grid_5632_6144 : rowSum 65536 3041 10000 5632 512 = 33554432 :=
  joinRows 65536 3041 10000 5632 5888 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_5632_5888 grid_5888_6144

private theorem grid_5120_6144 : rowSum 65536 3041 10000 5120 1024 = 67108864 :=
  joinRows 65536 3041 10000 5120 5632 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_5120_5632 grid_5632_6144

private theorem grid_4096_6144 : rowSum 65536 3041 10000 4096 2048 = 134217728 :=
  joinRows 65536 3041 10000 4096 5120 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_4096_5120 grid_5120_6144

private theorem grid_6144_6400 : rowSum 65536 3041 10000 6144 256 = 16777216 :=
  by decide

private theorem grid_6400_6656 : rowSum 65536 3041 10000 6400 256 = 16777216 :=
  by decide

private theorem grid_6144_6656 : rowSum 65536 3041 10000 6144 512 = 33554432 :=
  joinRows 65536 3041 10000 6144 6400 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_6144_6400 grid_6400_6656

private theorem grid_6656_6912 : rowSum 65536 3041 10000 6656 256 = 16777216 :=
  by decide

private theorem grid_6912_7168 : rowSum 65536 3041 10000 6912 256 = 16777216 :=
  by decide

private theorem grid_6656_7168 : rowSum 65536 3041 10000 6656 512 = 33554432 :=
  joinRows 65536 3041 10000 6656 6912 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_6656_6912 grid_6912_7168

private theorem grid_6144_7168 : rowSum 65536 3041 10000 6144 1024 = 67108864 :=
  joinRows 65536 3041 10000 6144 6656 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_6144_6656 grid_6656_7168

private theorem grid_7168_7424 : rowSum 65536 3041 10000 7168 256 = 16777216 :=
  by decide

private theorem grid_7424_7680 : rowSum 65536 3041 10000 7424 256 = 16777216 :=
  by decide

private theorem grid_7168_7680 : rowSum 65536 3041 10000 7168 512 = 33554432 :=
  joinRows 65536 3041 10000 7168 7424 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_7168_7424 grid_7424_7680

private theorem grid_7680_7936 : rowSum 65536 3041 10000 7680 256 = 16777216 :=
  by decide

private theorem grid_7936_8192 : rowSum 65536 3041 10000 7936 256 = 16777216 :=
  by decide

private theorem grid_7680_8192 : rowSum 65536 3041 10000 7680 512 = 33554432 :=
  joinRows 65536 3041 10000 7680 7936 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_7680_7936 grid_7936_8192

private theorem grid_7168_8192 : rowSum 65536 3041 10000 7168 1024 = 67108864 :=
  joinRows 65536 3041 10000 7168 7680 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_7168_7680 grid_7680_8192

private theorem grid_6144_8192 : rowSum 65536 3041 10000 6144 2048 = 134217728 :=
  joinRows 65536 3041 10000 6144 7168 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_6144_7168 grid_7168_8192

private theorem grid_4096_8192 : rowSum 65536 3041 10000 4096 4096 = 268435456 :=
  joinRows 65536 3041 10000 4096 6144 4096 2048 2048 268435456 134217728 134217728
    (by decide) (by decide) (by decide) grid_4096_6144 grid_6144_8192

private theorem grid_0_8192 : rowSum 65536 3041 10000 0 8192 = 536870912 :=
  joinRows 65536 3041 10000 0 4096 8192 4096 4096 536870912 268435456 268435456
    (by decide) (by decide) (by decide) grid_0_4096 grid_4096_8192

private theorem grid_8192_8448 : rowSum 65536 3041 10000 8192 256 = 16777216 :=
  by decide

private theorem grid_8448_8704 : rowSum 65536 3041 10000 8448 256 = 16777216 :=
  by decide

private theorem grid_8192_8704 : rowSum 65536 3041 10000 8192 512 = 33554432 :=
  joinRows 65536 3041 10000 8192 8448 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_8192_8448 grid_8448_8704

private theorem grid_8704_8960 : rowSum 65536 3041 10000 8704 256 = 16777216 :=
  by decide

private theorem grid_8960_9216 : rowSum 65536 3041 10000 8960 256 = 16777216 :=
  by decide

private theorem grid_8704_9216 : rowSum 65536 3041 10000 8704 512 = 33554432 :=
  joinRows 65536 3041 10000 8704 8960 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_8704_8960 grid_8960_9216

private theorem grid_8192_9216 : rowSum 65536 3041 10000 8192 1024 = 67108864 :=
  joinRows 65536 3041 10000 8192 8704 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_8192_8704 grid_8704_9216

private theorem grid_9216_9472 : rowSum 65536 3041 10000 9216 256 = 16777216 :=
  by decide

private theorem grid_9472_9728 : rowSum 65536 3041 10000 9472 256 = 16777216 :=
  by decide

private theorem grid_9216_9728 : rowSum 65536 3041 10000 9216 512 = 33554432 :=
  joinRows 65536 3041 10000 9216 9472 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_9216_9472 grid_9472_9728

private theorem grid_9728_9984 : rowSum 65536 3041 10000 9728 256 = 16777216 :=
  by decide

private theorem grid_9984_10240 : rowSum 65536 3041 10000 9984 256 = 16777216 :=
  by decide

private theorem grid_9728_10240 : rowSum 65536 3041 10000 9728 512 = 33554432 :=
  joinRows 65536 3041 10000 9728 9984 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_9728_9984 grid_9984_10240

private theorem grid_9216_10240 : rowSum 65536 3041 10000 9216 1024 = 67108864 :=
  joinRows 65536 3041 10000 9216 9728 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_9216_9728 grid_9728_10240

private theorem grid_8192_10240 : rowSum 65536 3041 10000 8192 2048 = 134217728 :=
  joinRows 65536 3041 10000 8192 9216 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_8192_9216 grid_9216_10240

private theorem grid_10240_10496 : rowSum 65536 3041 10000 10240 256 = 16777216 :=
  by decide

private theorem grid_10496_10752 : rowSum 65536 3041 10000 10496 256 = 16777216 :=
  by decide

private theorem grid_10240_10752 : rowSum 65536 3041 10000 10240 512 = 33554432 :=
  joinRows 65536 3041 10000 10240 10496 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_10240_10496 grid_10496_10752

private theorem grid_10752_11008 : rowSum 65536 3041 10000 10752 256 = 16777216 :=
  by decide

private theorem grid_11008_11264 : rowSum 65536 3041 10000 11008 256 = 16777216 :=
  by decide

private theorem grid_10752_11264 : rowSum 65536 3041 10000 10752 512 = 33554432 :=
  joinRows 65536 3041 10000 10752 11008 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_10752_11008 grid_11008_11264

private theorem grid_10240_11264 : rowSum 65536 3041 10000 10240 1024 = 67108864 :=
  joinRows 65536 3041 10000 10240 10752 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_10240_10752 grid_10752_11264

private theorem grid_11264_11520 : rowSum 65536 3041 10000 11264 256 = 16777216 :=
  by decide

private theorem grid_11520_11776 : rowSum 65536 3041 10000 11520 256 = 16777216 :=
  by decide

private theorem grid_11264_11776 : rowSum 65536 3041 10000 11264 512 = 33554432 :=
  joinRows 65536 3041 10000 11264 11520 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_11264_11520 grid_11520_11776

private theorem grid_11776_12032 : rowSum 65536 3041 10000 11776 256 = 16777216 :=
  by decide

private theorem grid_12032_12288 : rowSum 65536 3041 10000 12032 256 = 16777216 :=
  by decide

private theorem grid_11776_12288 : rowSum 65536 3041 10000 11776 512 = 33554432 :=
  joinRows 65536 3041 10000 11776 12032 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_11776_12032 grid_12032_12288

private theorem grid_11264_12288 : rowSum 65536 3041 10000 11264 1024 = 67108864 :=
  joinRows 65536 3041 10000 11264 11776 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_11264_11776 grid_11776_12288

private theorem grid_10240_12288 : rowSum 65536 3041 10000 10240 2048 = 134217728 :=
  joinRows 65536 3041 10000 10240 11264 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_10240_11264 grid_11264_12288

private theorem grid_8192_12288 : rowSum 65536 3041 10000 8192 4096 = 268435456 :=
  joinRows 65536 3041 10000 8192 10240 4096 2048 2048 268435456 134217728 134217728
    (by decide) (by decide) (by decide) grid_8192_10240 grid_10240_12288

private theorem grid_12288_12544 : rowSum 65536 3041 10000 12288 256 = 16777216 :=
  by decide

private theorem grid_12544_12800 : rowSum 65536 3041 10000 12544 256 = 16777216 :=
  by decide

private theorem grid_12288_12800 : rowSum 65536 3041 10000 12288 512 = 33554432 :=
  joinRows 65536 3041 10000 12288 12544 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_12288_12544 grid_12544_12800

private theorem grid_12800_13056 : rowSum 65536 3041 10000 12800 256 = 16777216 :=
  by decide

private theorem grid_13056_13312 : rowSum 65536 3041 10000 13056 256 = 16777216 :=
  by decide

private theorem grid_12800_13312 : rowSum 65536 3041 10000 12800 512 = 33554432 :=
  joinRows 65536 3041 10000 12800 13056 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_12800_13056 grid_13056_13312

private theorem grid_12288_13312 : rowSum 65536 3041 10000 12288 1024 = 67108864 :=
  joinRows 65536 3041 10000 12288 12800 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_12288_12800 grid_12800_13312

private theorem grid_13312_13568 : rowSum 65536 3041 10000 13312 256 = 16777216 :=
  by decide

private theorem grid_13568_13824 : rowSum 65536 3041 10000 13568 256 = 16777216 :=
  by decide

private theorem grid_13312_13824 : rowSum 65536 3041 10000 13312 512 = 33554432 :=
  joinRows 65536 3041 10000 13312 13568 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_13312_13568 grid_13568_13824

private theorem grid_13824_14080 : rowSum 65536 3041 10000 13824 256 = 16777216 :=
  by decide

private theorem grid_14080_14336 : rowSum 65536 3041 10000 14080 256 = 16777216 :=
  by decide

private theorem grid_13824_14336 : rowSum 65536 3041 10000 13824 512 = 33554432 :=
  joinRows 65536 3041 10000 13824 14080 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_13824_14080 grid_14080_14336

private theorem grid_13312_14336 : rowSum 65536 3041 10000 13312 1024 = 67108864 :=
  joinRows 65536 3041 10000 13312 13824 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_13312_13824 grid_13824_14336

private theorem grid_12288_14336 : rowSum 65536 3041 10000 12288 2048 = 134217728 :=
  joinRows 65536 3041 10000 12288 13312 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_12288_13312 grid_13312_14336

private theorem grid_14336_14592 : rowSum 65536 3041 10000 14336 256 = 16777216 :=
  by decide

private theorem grid_14592_14848 : rowSum 65536 3041 10000 14592 256 = 16777216 :=
  by decide

private theorem grid_14336_14848 : rowSum 65536 3041 10000 14336 512 = 33554432 :=
  joinRows 65536 3041 10000 14336 14592 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_14336_14592 grid_14592_14848

private theorem grid_14848_15104 : rowSum 65536 3041 10000 14848 256 = 16777216 :=
  by decide

private theorem grid_15104_15360 : rowSum 65536 3041 10000 15104 256 = 16777216 :=
  by decide

private theorem grid_14848_15360 : rowSum 65536 3041 10000 14848 512 = 33554432 :=
  joinRows 65536 3041 10000 14848 15104 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_14848_15104 grid_15104_15360

private theorem grid_14336_15360 : rowSum 65536 3041 10000 14336 1024 = 67108864 :=
  joinRows 65536 3041 10000 14336 14848 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_14336_14848 grid_14848_15360

private theorem grid_15360_15616 : rowSum 65536 3041 10000 15360 256 = 16777216 :=
  by decide

private theorem grid_15616_15872 : rowSum 65536 3041 10000 15616 256 = 16777216 :=
  by decide

private theorem grid_15360_15872 : rowSum 65536 3041 10000 15360 512 = 33554432 :=
  joinRows 65536 3041 10000 15360 15616 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_15360_15616 grid_15616_15872

private theorem grid_15872_16128 : rowSum 65536 3041 10000 15872 256 = 16777216 :=
  by decide

private theorem grid_16128_16384 : rowSum 65536 3041 10000 16128 256 = 16777216 :=
  by decide

private theorem grid_15872_16384 : rowSum 65536 3041 10000 15872 512 = 33554432 :=
  joinRows 65536 3041 10000 15872 16128 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_15872_16128 grid_16128_16384

private theorem grid_15360_16384 : rowSum 65536 3041 10000 15360 1024 = 67108864 :=
  joinRows 65536 3041 10000 15360 15872 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_15360_15872 grid_15872_16384

private theorem grid_14336_16384 : rowSum 65536 3041 10000 14336 2048 = 134217728 :=
  joinRows 65536 3041 10000 14336 15360 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_14336_15360 grid_15360_16384

private theorem grid_12288_16384 : rowSum 65536 3041 10000 12288 4096 = 268435456 :=
  joinRows 65536 3041 10000 12288 14336 4096 2048 2048 268435456 134217728 134217728
    (by decide) (by decide) (by decide) grid_12288_14336 grid_14336_16384

private theorem grid_8192_16384 : rowSum 65536 3041 10000 8192 8192 = 536870912 :=
  joinRows 65536 3041 10000 8192 12288 8192 4096 4096 536870912 268435456 268435456
    (by decide) (by decide) (by decide) grid_8192_12288 grid_12288_16384

private theorem grid_0_16384 : rowSum 65536 3041 10000 0 16384 = 1073741824 :=
  joinRows 65536 3041 10000 0 8192 16384 8192 8192 1073741824 536870912 536870912
    (by decide) (by decide) (by decide) grid_0_8192 grid_8192_16384

private theorem grid_16384_16640 : rowSum 65536 3041 10000 16384 256 = 16777216 :=
  by decide

private theorem grid_16640_16896 : rowSum 65536 3041 10000 16640 256 = 16777216 :=
  by decide

private theorem grid_16384_16896 : rowSum 65536 3041 10000 16384 512 = 33554432 :=
  joinRows 65536 3041 10000 16384 16640 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_16384_16640 grid_16640_16896

private theorem grid_16896_17152 : rowSum 65536 3041 10000 16896 256 = 16777216 :=
  by decide

private theorem grid_17152_17408 : rowSum 65536 3041 10000 17152 256 = 16777216 :=
  by decide

private theorem grid_16896_17408 : rowSum 65536 3041 10000 16896 512 = 33554432 :=
  joinRows 65536 3041 10000 16896 17152 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_16896_17152 grid_17152_17408

private theorem grid_16384_17408 : rowSum 65536 3041 10000 16384 1024 = 67108864 :=
  joinRows 65536 3041 10000 16384 16896 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_16384_16896 grid_16896_17408

private theorem grid_17408_17664 : rowSum 65536 3041 10000 17408 256 = 16777216 :=
  by decide

private theorem grid_17664_17920 : rowSum 65536 3041 10000 17664 256 = 16777216 :=
  by decide

private theorem grid_17408_17920 : rowSum 65536 3041 10000 17408 512 = 33554432 :=
  joinRows 65536 3041 10000 17408 17664 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_17408_17664 grid_17664_17920

private theorem grid_17920_18176 : rowSum 65536 3041 10000 17920 256 = 16777216 :=
  by decide

private theorem grid_18176_18432 : rowSum 65536 3041 10000 18176 256 = 16777216 :=
  by decide

private theorem grid_17920_18432 : rowSum 65536 3041 10000 17920 512 = 33554432 :=
  joinRows 65536 3041 10000 17920 18176 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_17920_18176 grid_18176_18432

private theorem grid_17408_18432 : rowSum 65536 3041 10000 17408 1024 = 67108864 :=
  joinRows 65536 3041 10000 17408 17920 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_17408_17920 grid_17920_18432

private theorem grid_16384_18432 : rowSum 65536 3041 10000 16384 2048 = 134217728 :=
  joinRows 65536 3041 10000 16384 17408 2048 1024 1024 134217728 67108864 67108864
    (by decide) (by decide) (by decide) grid_16384_17408 grid_17408_18432

private theorem grid_18432_18688 : rowSum 65536 3041 10000 18432 256 = 16777216 :=
  by decide

private theorem grid_18688_18944 : rowSum 65536 3041 10000 18688 256 = 16777216 :=
  by decide

private theorem grid_18432_18944 : rowSum 65536 3041 10000 18432 512 = 33554432 :=
  joinRows 65536 3041 10000 18432 18688 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_18432_18688 grid_18688_18944

private theorem grid_18944_19200 : rowSum 65536 3041 10000 18944 256 = 16777216 :=
  by decide

private theorem grid_19200_19456 : rowSum 65536 3041 10000 19200 256 = 16777216 :=
  by decide

private theorem grid_18944_19456 : rowSum 65536 3041 10000 18944 512 = 33554432 :=
  joinRows 65536 3041 10000 18944 19200 512 256 256 33554432 16777216 16777216
    (by decide) (by decide) (by decide) grid_18944_19200 grid_19200_19456

private theorem grid_18432_19456 : rowSum 65536 3041 10000 18432 1024 = 67108864 :=
  joinRows 65536 3041 10000 18432 18944 1024 512 512 67108864 33554432 33554432
    (by decide) (by decide) (by decide) grid_18432_18944 grid_18944_19456

private theorem grid_19456_19712 : rowSum 65536 3041 10000 19456 256 = 16777216 :=
  by decide

private theorem grid_19712_19968 : rowSum 65536 3041 10000 19712 256 = 16774699 :=
  by decide

private theorem grid_19456_19968 : rowSum 65536 3041 10000 19456 512 = 33551915 :=
  joinRows 65536 3041 10000 19456 19712 512 256 256 33551915 16777216 16774699
    (by decide) (by decide) (by decide) grid_19456_19712 grid_19712_19968

private theorem grid_19968_20224 : rowSum 65536 3041 10000 19968 256 = 16637892 :=
  by decide

private theorem grid_20224_20480 : rowSum 65536 3041 10000 20224 256 = 16428611 :=
  by decide

private theorem grid_19968_20480 : rowSum 65536 3041 10000 19968 512 = 33066503 :=
  joinRows 65536 3041 10000 19968 20224 512 256 256 33066503 16637892 16428611
    (by decide) (by decide) (by decide) grid_19968_20224 grid_20224_20480

private theorem grid_19456_20480 : rowSum 65536 3041 10000 19456 1024 = 66618418 :=
  joinRows 65536 3041 10000 19456 19968 1024 512 512 66618418 33551915 33066503
    (by decide) (by decide) (by decide) grid_19456_19968 grid_19968_20480

private theorem grid_18432_20480 : rowSum 65536 3041 10000 18432 2048 = 133727282 :=
  joinRows 65536 3041 10000 18432 19456 2048 1024 1024 133727282 67108864 66618418
    (by decide) (by decide) (by decide) grid_18432_19456 grid_19456_20480

private theorem grid_16384_20480 : rowSum 65536 3041 10000 16384 4096 = 267945010 :=
  joinRows 65536 3041 10000 16384 18432 4096 2048 2048 267945010 134217728 133727282
    (by decide) (by decide) (by decide) grid_16384_18432 grid_18432_20480

private theorem grid_20480_20736 : rowSum 65536 3041 10000 20480 256 = 16224529 :=
  by decide

private theorem grid_20736_20992 : rowSum 65536 3041 10000 20736 256 = 16025432 :=
  by decide

private theorem grid_20480_20992 : rowSum 65536 3041 10000 20480 512 = 32249961 :=
  joinRows 65536 3041 10000 20480 20736 512 256 256 32249961 16224529 16025432
    (by decide) (by decide) (by decide) grid_20480_20736 grid_20736_20992

private theorem grid_20992_21248 : rowSum 65536 3041 10000 20992 256 = 15831204 :=
  by decide

private theorem grid_21248_21504 : rowSum 65536 3041 10000 21248 256 = 15641603 :=
  by decide

private theorem grid_20992_21504 : rowSum 65536 3041 10000 20992 512 = 31472807 :=
  joinRows 65536 3041 10000 20992 21248 512 256 256 31472807 15831204 15641603
    (by decide) (by decide) (by decide) grid_20992_21248 grid_21248_21504

private theorem grid_20480_21504 : rowSum 65536 3041 10000 20480 1024 = 63722768 :=
  joinRows 65536 3041 10000 20480 20992 1024 512 512 63722768 32249961 31472807
    (by decide) (by decide) (by decide) grid_20480_20992 grid_20992_21504

private theorem grid_21504_21760 : rowSum 65536 3041 10000 21504 256 = 15456492 :=
  by decide

private theorem grid_21760_22016 : rowSum 65536 3041 10000 21760 256 = 15275715 :=
  by decide

private theorem grid_21504_22016 : rowSum 65536 3041 10000 21504 512 = 30732207 :=
  joinRows 65536 3041 10000 21504 21760 512 256 256 30732207 15456492 15275715
    (by decide) (by decide) (by decide) grid_21504_21760 grid_21760_22016

private theorem grid_22016_22272 : rowSum 65536 3041 10000 22016 256 = 15099120 :=
  by decide

private theorem grid_22272_22528 : rowSum 65536 3041 10000 22272 256 = 14926556 :=
  by decide

private theorem grid_22016_22528 : rowSum 65536 3041 10000 22016 512 = 30025676 :=
  joinRows 65536 3041 10000 22016 22272 512 256 256 30025676 15099120 14926556
    (by decide) (by decide) (by decide) grid_22016_22272 grid_22272_22528

private theorem grid_21504_22528 : rowSum 65536 3041 10000 21504 1024 = 60757883 :=
  joinRows 65536 3041 10000 21504 22016 1024 512 512 60757883 30732207 30025676
    (by decide) (by decide) (by decide) grid_21504_22016 grid_22016_22528

private theorem grid_20480_22528 : rowSum 65536 3041 10000 20480 2048 = 124480651 :=
  joinRows 65536 3041 10000 20480 21504 2048 1024 1024 124480651 63722768 60757883
    (by decide) (by decide) (by decide) grid_20480_21504 grid_21504_22528

private theorem grid_22528_22784 : rowSum 65536 3041 10000 22528 256 = 14757893 :=
  by decide

private theorem grid_22784_23040 : rowSum 65536 3041 10000 22784 256 = 14592993 :=
  by decide

private theorem grid_22528_23040 : rowSum 65536 3041 10000 22528 512 = 29350886 :=
  joinRows 65536 3041 10000 22528 22784 512 256 256 29350886 14757893 14592993
    (by decide) (by decide) (by decide) grid_22528_22784 grid_22784_23040

private theorem grid_23040_23296 : rowSum 65536 3041 10000 23040 256 = 14431746 :=
  by decide

private theorem grid_23296_23552 : rowSum 65536 3041 10000 23296 256 = 14274018 :=
  by decide

private theorem grid_23040_23552 : rowSum 65536 3041 10000 23040 512 = 28705764 :=
  joinRows 65536 3041 10000 23040 23296 512 256 256 28705764 14431746 14274018
    (by decide) (by decide) (by decide) grid_23040_23296 grid_23296_23552

private theorem grid_22528_23552 : rowSum 65536 3041 10000 22528 1024 = 58056650 :=
  joinRows 65536 3041 10000 22528 23040 1024 512 512 58056650 29350886 28705764
    (by decide) (by decide) (by decide) grid_22528_23040 grid_23040_23552

private theorem grid_23552_23808 : rowSum 65536 3041 10000 23552 256 = 14119702 :=
  by decide

private theorem grid_23808_24064 : rowSum 65536 3041 10000 23808 256 = 13968693 :=
  by decide

private theorem grid_23552_24064 : rowSum 65536 3041 10000 23552 512 = 28088395 :=
  joinRows 65536 3041 10000 23552 23808 512 256 256 28088395 14119702 13968693
    (by decide) (by decide) (by decide) grid_23552_23808 grid_23808_24064

private theorem grid_24064_24320 : rowSum 65536 3041 10000 24064 256 = 13820877 :=
  by decide

private theorem grid_24320_24576 : rowSum 65536 3041 10000 24320 256 = 13676150 :=
  by decide

private theorem grid_24064_24576 : rowSum 65536 3041 10000 24064 512 = 27497027 :=
  joinRows 65536 3041 10000 24064 24320 512 256 256 27497027 13820877 13676150
    (by decide) (by decide) (by decide) grid_24064_24320 grid_24320_24576

private theorem grid_23552_24576 : rowSum 65536 3041 10000 23552 1024 = 55585422 :=
  joinRows 65536 3041 10000 23552 24064 1024 512 512 55585422 28088395 27497027
    (by decide) (by decide) (by decide) grid_23552_24064 grid_24064_24576

private theorem grid_22528_24576 : rowSum 65536 3041 10000 22528 2048 = 113642072 :=
  joinRows 65536 3041 10000 22528 23552 2048 1024 1024 113642072 58056650 55585422
    (by decide) (by decide) (by decide) grid_22528_23552 grid_23552_24576

private theorem grid_20480_24576 : rowSum 65536 3041 10000 20480 4096 = 238122723 :=
  joinRows 65536 3041 10000 20480 22528 4096 2048 2048 238122723 124480651 113642072
    (by decide) (by decide) (by decide) grid_20480_22528 grid_22528_24576

private theorem grid_16384_24576 : rowSum 65536 3041 10000 16384 8192 = 506067733 :=
  joinRows 65536 3041 10000 16384 20480 8192 4096 4096 506067733 267945010 238122723
    (by decide) (by decide) (by decide) grid_16384_20480 grid_20480_24576

private theorem grid_24576_24832 : rowSum 65536 3041 10000 24576 256 = 13534429 :=
  by decide

private theorem grid_24832_25088 : rowSum 65536 3041 10000 24832 256 = 13395612 :=
  by decide

private theorem grid_24576_25088 : rowSum 65536 3041 10000 24576 512 = 26930041 :=
  joinRows 65536 3041 10000 24576 24832 512 256 256 26930041 13534429 13395612
    (by decide) (by decide) (by decide) grid_24576_24832 grid_24832_25088

private theorem grid_25088_25344 : rowSum 65536 3041 10000 25088 256 = 13259617 :=
  by decide

private theorem grid_25344_25600 : rowSum 65536 3041 10000 25344 256 = 13126357 :=
  by decide

private theorem grid_25088_25600 : rowSum 65536 3041 10000 25088 512 = 26385974 :=
  joinRows 65536 3041 10000 25088 25344 512 256 256 26385974 13259617 13126357
    (by decide) (by decide) (by decide) grid_25088_25344 grid_25344_25600

private theorem grid_24576_25600 : rowSum 65536 3041 10000 24576 1024 = 53316015 :=
  joinRows 65536 3041 10000 24576 25088 1024 512 512 53316015 26930041 26385974
    (by decide) (by decide) (by decide) grid_24576_25088 grid_25088_25600

private theorem grid_25600_25856 : rowSum 65536 3041 10000 25600 256 = 12995739 :=
  by decide

private theorem grid_25856_26112 : rowSum 65536 3041 10000 25856 256 = 12867703 :=
  by decide

private theorem grid_25600_26112 : rowSum 65536 3041 10000 25600 512 = 25863442 :=
  joinRows 65536 3041 10000 25600 25856 512 256 256 25863442 12995739 12867703
    (by decide) (by decide) (by decide) grid_25600_25856 grid_25856_26112

private theorem grid_26112_26368 : rowSum 65536 3041 10000 26112 256 = 12742166 :=
  by decide

private theorem grid_26368_26624 : rowSum 65536 3041 10000 26368 256 = 12619051 :=
  by decide

private theorem grid_26112_26624 : rowSum 65536 3041 10000 26112 512 = 25361217 :=
  joinRows 65536 3041 10000 26112 26368 512 256 256 25361217 12742166 12619051
    (by decide) (by decide) (by decide) grid_26112_26368 grid_26368_26624

private theorem grid_25600_26624 : rowSum 65536 3041 10000 25600 1024 = 51224659 :=
  joinRows 65536 3041 10000 25600 26112 1024 512 512 51224659 25863442 25361217
    (by decide) (by decide) (by decide) grid_25600_26112 grid_26112_26624

private theorem grid_24576_26624 : rowSum 65536 3041 10000 24576 2048 = 104540674 :=
  joinRows 65536 3041 10000 24576 25600 2048 1024 1024 104540674 53316015 51224659
    (by decide) (by decide) (by decide) grid_24576_25600 grid_25600_26624

private theorem grid_26624_26880 : rowSum 65536 3041 10000 26624 256 = 12498293 :=
  by decide

private theorem grid_26880_27136 : rowSum 65536 3041 10000 26880 256 = 12379828 :=
  by decide

private theorem grid_26624_27136 : rowSum 65536 3041 10000 26624 512 = 24878121 :=
  joinRows 65536 3041 10000 26624 26880 512 256 256 24878121 12498293 12379828
    (by decide) (by decide) (by decide) grid_26624_26880 grid_26880_27136

private theorem grid_27136_27392 : rowSum 65536 3041 10000 27136 256 = 12263581 :=
  by decide

private theorem grid_27392_27648 : rowSum 65536 3041 10000 27392 256 = 12149502 :=
  by decide

private theorem grid_27136_27648 : rowSum 65536 3041 10000 27136 512 = 24413083 :=
  joinRows 65536 3041 10000 27136 27392 512 256 256 24413083 12263581 12149502
    (by decide) (by decide) (by decide) grid_27136_27392 grid_27392_27648

private theorem grid_26624_27648 : rowSum 65536 3041 10000 26624 1024 = 49291204 :=
  joinRows 65536 3041 10000 26624 27136 1024 512 512 49291204 24878121 24413083
    (by decide) (by decide) (by decide) grid_26624_27136 grid_27136_27648

private theorem grid_27648_27904 : rowSum 65536 3041 10000 27648 256 = 12037522 :=
  by decide

private theorem grid_27904_28160 : rowSum 65536 3041 10000 27904 256 = 11927595 :=
  by decide

private theorem grid_27648_28160 : rowSum 65536 3041 10000 27648 512 = 23965117 :=
  joinRows 65536 3041 10000 27648 27904 512 256 256 23965117 12037522 11927595
    (by decide) (by decide) (by decide) grid_27648_27904 grid_27904_28160

private theorem grid_28160_28416 : rowSum 65536 3041 10000 28160 256 = 11819649 :=
  by decide

private theorem grid_28416_28672 : rowSum 65536 3041 10000 28416 256 = 11713641 :=
  by decide

private theorem grid_28160_28672 : rowSum 65536 3041 10000 28160 512 = 23533290 :=
  joinRows 65536 3041 10000 28160 28416 512 256 256 23533290 11819649 11713641
    (by decide) (by decide) (by decide) grid_28160_28416 grid_28416_28672

private theorem grid_27648_28672 : rowSum 65536 3041 10000 27648 1024 = 47498407 :=
  joinRows 65536 3041 10000 27648 28160 1024 512 512 47498407 23965117 23533290
    (by decide) (by decide) (by decide) grid_27648_28160 grid_28160_28672

private theorem grid_26624_28672 : rowSum 65536 3041 10000 26624 2048 = 96789611 :=
  joinRows 65536 3041 10000 26624 27648 2048 1024 1024 96789611 49291204 47498407
    (by decide) (by decide) (by decide) grid_26624_27648 grid_27648_28672

private theorem grid_24576_28672 : rowSum 65536 3041 10000 24576 4096 = 201330285 :=
  joinRows 65536 3041 10000 24576 26624 4096 2048 2048 201330285 104540674 96789611
    (by decide) (by decide) (by decide) grid_24576_26624 grid_26624_28672

private theorem grid_28672_28928 : rowSum 65536 3041 10000 28672 256 = 11609522 :=
  by decide

private theorem grid_28928_29184 : rowSum 65536 3041 10000 28928 256 = 11507235 :=
  by decide

private theorem grid_28672_29184 : rowSum 65536 3041 10000 28672 512 = 23116757 :=
  joinRows 65536 3041 10000 28672 28928 512 256 256 23116757 11609522 11507235
    (by decide) (by decide) (by decide) grid_28672_28928 grid_28928_29184

private theorem grid_29184_29440 : rowSum 65536 3041 10000 29184 256 = 11406732 :=
  by decide

private theorem grid_29440_29696 : rowSum 65536 3041 10000 29440 256 = 11307988 :=
  by decide

private theorem grid_29184_29696 : rowSum 65536 3041 10000 29184 512 = 22714720 :=
  joinRows 65536 3041 10000 29184 29440 512 256 256 22714720 11406732 11307988
    (by decide) (by decide) (by decide) grid_29184_29440 grid_29440_29696

private theorem grid_28672_29696 : rowSum 65536 3041 10000 28672 1024 = 45831477 :=
  joinRows 65536 3041 10000 28672 29184 1024 512 512 45831477 23116757 22714720
    (by decide) (by decide) (by decide) grid_28672_29184 grid_29184_29696

private theorem grid_29696_29952 : rowSum 65536 3041 10000 29696 256 = 11210907 :=
  by decide

private theorem grid_29952_30208 : rowSum 65536 3041 10000 29952 256 = 11115493 :=
  by decide

private theorem grid_29696_30208 : rowSum 65536 3041 10000 29696 512 = 22326400 :=
  joinRows 65536 3041 10000 29696 29952 512 256 256 22326400 11210907 11115493
    (by decide) (by decide) (by decide) grid_29696_29952 grid_29952_30208

private theorem grid_30208_30464 : rowSum 65536 3041 10000 30208 256 = 11021691 :=
  by decide

private theorem grid_30464_30720 : rowSum 65536 3041 10000 30464 256 = 10929463 :=
  by decide

private theorem grid_30208_30720 : rowSum 65536 3041 10000 30208 512 = 21951154 :=
  joinRows 65536 3041 10000 30208 30464 512 256 256 21951154 11021691 10929463
    (by decide) (by decide) (by decide) grid_30208_30464 grid_30464_30720

private theorem grid_29696_30720 : rowSum 65536 3041 10000 29696 1024 = 44277554 :=
  joinRows 65536 3041 10000 29696 30208 1024 512 512 44277554 22326400 21951154
    (by decide) (by decide) (by decide) grid_29696_30208 grid_30208_30720

private theorem grid_28672_30720 : rowSum 65536 3041 10000 28672 2048 = 90109031 :=
  joinRows 65536 3041 10000 28672 29696 2048 1024 1024 90109031 45831477 44277554
    (by decide) (by decide) (by decide) grid_28672_29696 grid_29696_30720

private theorem grid_30720_30976 : rowSum 65536 3041 10000 30720 256 = 10838758 :=
  by decide

private theorem grid_30976_31232 : rowSum 65536 3041 10000 30976 256 = 10749552 :=
  by decide

private theorem grid_30720_31232 : rowSum 65536 3041 10000 30720 512 = 21588310 :=
  joinRows 65536 3041 10000 30720 30976 512 256 256 21588310 10838758 10749552
    (by decide) (by decide) (by decide) grid_30720_30976 grid_30976_31232

private theorem grid_31232_31488 : rowSum 65536 3041 10000 31232 256 = 10661801 :=
  by decide

private theorem grid_31488_31744 : rowSum 65536 3041 10000 31488 256 = 10575468 :=
  by decide

private theorem grid_31232_31744 : rowSum 65536 3041 10000 31232 512 = 21237269 :=
  joinRows 65536 3041 10000 31232 31488 512 256 256 21237269 10661801 10575468
    (by decide) (by decide) (by decide) grid_31232_31488 grid_31488_31744

private theorem grid_30720_31744 : rowSum 65536 3041 10000 30720 1024 = 42825579 :=
  joinRows 65536 3041 10000 30720 31232 1024 512 512 42825579 21588310 21237269
    (by decide) (by decide) (by decide) grid_30720_31232 grid_31232_31744

private theorem grid_31744_32000 : rowSum 65536 3041 10000 31744 256 = 10490521 :=
  by decide

private theorem grid_32000_32256 : rowSum 65536 3041 10000 32000 256 = 10406933 :=
  by decide

private theorem grid_31744_32256 : rowSum 65536 3041 10000 31744 512 = 20897454 :=
  joinRows 65536 3041 10000 31744 32000 512 256 256 20897454 10490521 10406933
    (by decide) (by decide) (by decide) grid_31744_32000 grid_32000_32256

private theorem grid_32256_32512 : rowSum 65536 3041 10000 32256 256 = 10324668 :=
  by decide

private theorem grid_32512_32768 : rowSum 65536 3041 10000 32512 256 = 10243685 :=
  by decide

private theorem grid_32256_32768 : rowSum 65536 3041 10000 32256 512 = 20568353 :=
  joinRows 65536 3041 10000 32256 32512 512 256 256 20568353 10324668 10243685
    (by decide) (by decide) (by decide) grid_32256_32512 grid_32512_32768

private theorem grid_31744_32768 : rowSum 65536 3041 10000 31744 1024 = 41465807 :=
  joinRows 65536 3041 10000 31744 32256 1024 512 512 41465807 20897454 20568353
    (by decide) (by decide) (by decide) grid_31744_32256 grid_32256_32768

private theorem grid_30720_32768 : rowSum 65536 3041 10000 30720 2048 = 84291386 :=
  joinRows 65536 3041 10000 30720 31744 2048 1024 1024 84291386 42825579 41465807
    (by decide) (by decide) (by decide) grid_30720_31744 grid_31744_32768

private theorem grid_28672_32768 : rowSum 65536 3041 10000 28672 4096 = 174400417 :=
  joinRows 65536 3041 10000 28672 30720 4096 2048 2048 174400417 90109031 84291386
    (by decide) (by decide) (by decide) grid_28672_30720 grid_30720_32768

private theorem grid_24576_32768 : rowSum 65536 3041 10000 24576 8192 = 375730702 :=
  joinRows 65536 3041 10000 24576 28672 8192 4096 4096 375730702 201330285 174400417
    (by decide) (by decide) (by decide) grid_24576_28672 grid_28672_32768

private theorem grid_16384_32768 : rowSum 65536 3041 10000 16384 16384 = 881798435 :=
  joinRows 65536 3041 10000 16384 24576 16384 8192 8192 881798435 506067733 375730702
    (by decide) (by decide) (by decide) grid_16384_24576 grid_24576_32768

private theorem grid_0_32768 : rowSum 65536 3041 10000 0 32768 = 1955540259 :=
  joinRows 65536 3041 10000 0 16384 32768 16384 16384 1955540259 1073741824 881798435
    (by decide) (by decide) (by decide) grid_0_16384 grid_16384_32768

private theorem grid_32768_33024 : rowSum 65536 3041 10000 32768 256 = 10163964 :=
  by decide

private theorem grid_33024_33280 : rowSum 65536 3041 10000 33024 256 = 10085482 :=
  by decide

private theorem grid_32768_33280 : rowSum 65536 3041 10000 32768 512 = 20249446 :=
  joinRows 65536 3041 10000 32768 33024 512 256 256 20249446 10163964 10085482
    (by decide) (by decide) (by decide) grid_32768_33024 grid_33024_33280

private theorem grid_33280_33536 : rowSum 65536 3041 10000 33280 256 = 10008198 :=
  by decide

private theorem grid_33536_33792 : rowSum 65536 3041 10000 33536 256 = 9932091 :=
  by decide

private theorem grid_33280_33792 : rowSum 65536 3041 10000 33280 512 = 19940289 :=
  joinRows 65536 3041 10000 33280 33536 512 256 256 19940289 10008198 9932091
    (by decide) (by decide) (by decide) grid_33280_33536 grid_33536_33792

private theorem grid_32768_33792 : rowSum 65536 3041 10000 32768 1024 = 40189735 :=
  joinRows 65536 3041 10000 32768 33280 1024 512 512 40189735 20249446 19940289
    (by decide) (by decide) (by decide) grid_32768_33280 grid_33280_33792

private theorem grid_33792_34048 : rowSum 65536 3041 10000 33792 256 = 9857129 :=
  by decide

private theorem grid_34048_34304 : rowSum 65536 3041 10000 34048 256 = 9783295 :=
  by decide

private theorem grid_33792_34304 : rowSum 65536 3041 10000 33792 512 = 19640424 :=
  joinRows 65536 3041 10000 33792 34048 512 256 256 19640424 9857129 9783295
    (by decide) (by decide) (by decide) grid_33792_34048 grid_34048_34304

private theorem grid_34304_34560 : rowSum 65536 3041 10000 34304 256 = 9710554 :=
  by decide

private theorem grid_34560_34816 : rowSum 65536 3041 10000 34560 256 = 9638887 :=
  by decide

private theorem grid_34304_34816 : rowSum 65536 3041 10000 34304 512 = 19349441 :=
  joinRows 65536 3041 10000 34304 34560 512 256 256 19349441 9710554 9638887
    (by decide) (by decide) (by decide) grid_34304_34560 grid_34560_34816

private theorem grid_33792_34816 : rowSum 65536 3041 10000 33792 1024 = 38989865 :=
  joinRows 65536 3041 10000 33792 34304 1024 512 512 38989865 19640424 19349441
    (by decide) (by decide) (by decide) grid_33792_34304 grid_34304_34816

private theorem grid_32768_34816 : rowSum 65536 3041 10000 32768 2048 = 79179600 :=
  joinRows 65536 3041 10000 32768 33792 2048 1024 1024 79179600 40189735 38989865
    (by decide) (by decide) (by decide) grid_32768_33792 grid_33792_34816

private theorem grid_34816_35072 : rowSum 65536 3041 10000 34816 256 = 9568272 :=
  by decide

private theorem grid_35072_35328 : rowSum 65536 3041 10000 35072 256 = 9498683 :=
  by decide

private theorem grid_34816_35328 : rowSum 65536 3041 10000 34816 512 = 19066955 :=
  joinRows 65536 3041 10000 34816 35072 512 256 256 19066955 9568272 9498683
    (by decide) (by decide) (by decide) grid_34816_35072 grid_35072_35328

private theorem grid_35328_35584 : rowSum 65536 3041 10000 35328 256 = 9430102 :=
  by decide

private theorem grid_35584_35840 : rowSum 65536 3041 10000 35584 256 = 9362501 :=
  by decide

private theorem grid_35328_35840 : rowSum 65536 3041 10000 35328 512 = 18792603 :=
  joinRows 65536 3041 10000 35328 35584 512 256 256 18792603 9430102 9362501
    (by decide) (by decide) (by decide) grid_35328_35584 grid_35584_35840

private theorem grid_34816_35840 : rowSum 65536 3041 10000 34816 1024 = 37859558 :=
  joinRows 65536 3041 10000 34816 35328 1024 512 512 37859558 19066955 18792603
    (by decide) (by decide) (by decide) grid_34816_35328 grid_35328_35840

private theorem grid_35840_36096 : rowSum 65536 3041 10000 35840 256 = 9295886 :=
  by decide

private theorem grid_36096_36352 : rowSum 65536 3041 10000 36096 256 = 9230217 :=
  by decide

private theorem grid_35840_36352 : rowSum 65536 3041 10000 35840 512 = 18526103 :=
  joinRows 65536 3041 10000 35840 36096 512 256 256 18526103 9295886 9230217
    (by decide) (by decide) (by decide) grid_35840_36096 grid_36096_36352

private theorem grid_36352_36608 : rowSum 65536 3041 10000 36352 256 = 9165392 :=
  by decide

private theorem grid_36608_36864 : rowSum 65536 3041 10000 36608 256 = 9101528 :=
  by decide

private theorem grid_36352_36864 : rowSum 65536 3041 10000 36352 512 = 18266920 :=
  joinRows 65536 3041 10000 36352 36608 512 256 256 18266920 9165392 9101528
    (by decide) (by decide) (by decide) grid_36352_36608 grid_36608_36864

private theorem grid_35840_36864 : rowSum 65536 3041 10000 35840 1024 = 36793023 :=
  joinRows 65536 3041 10000 35840 36352 1024 512 512 36793023 18526103 18266920
    (by decide) (by decide) (by decide) grid_35840_36352 grid_36352_36864

private theorem grid_34816_36864 : rowSum 65536 3041 10000 34816 2048 = 74652581 :=
  joinRows 65536 3041 10000 34816 35840 2048 1024 1024 74652581 37859558 36793023
    (by decide) (by decide) (by decide) grid_34816_35840 grid_35840_36864

private theorem grid_32768_36864 : rowSum 65536 3041 10000 32768 4096 = 153832181 :=
  joinRows 65536 3041 10000 32768 34816 4096 2048 2048 153832181 79179600 74652581
    (by decide) (by decide) (by decide) grid_32768_34816 grid_34816_36864

private theorem grid_36864_37120 : rowSum 65536 3041 10000 36864 256 = 9038536 :=
  by decide

private theorem grid_37120_37376 : rowSum 65536 3041 10000 37120 256 = 8976415 :=
  by decide

private theorem grid_36864_37376 : rowSum 65536 3041 10000 36864 512 = 18014951 :=
  joinRows 65536 3041 10000 36864 37120 512 256 256 18014951 9038536 8976415
    (by decide) (by decide) (by decide) grid_36864_37120 grid_37120_37376

private theorem grid_37376_37632 : rowSum 65536 3041 10000 37376 256 = 8915142 :=
  by decide

private theorem grid_37632_37888 : rowSum 65536 3041 10000 37632 256 = 8854702 :=
  by decide

private theorem grid_37376_37888 : rowSum 65536 3041 10000 37376 512 = 17769844 :=
  joinRows 65536 3041 10000 37376 37632 512 256 256 17769844 8915142 8854702
    (by decide) (by decide) (by decide) grid_37376_37632 grid_37632_37888

private theorem grid_36864_37888 : rowSum 65536 3041 10000 36864 1024 = 35784795 :=
  joinRows 65536 3041 10000 36864 37376 1024 512 512 35784795 18014951 17769844
    (by decide) (by decide) (by decide) grid_36864_37376 grid_37376_37888

private theorem grid_37888_38144 : rowSum 65536 3041 10000 37888 256 = 8795074 :=
  by decide

private theorem grid_38144_38400 : rowSum 65536 3041 10000 38144 256 = 8736244 :=
  by decide

private theorem grid_37888_38400 : rowSum 65536 3041 10000 37888 512 = 17531318 :=
  joinRows 65536 3041 10000 37888 38144 512 256 256 17531318 8795074 8736244
    (by decide) (by decide) (by decide) grid_37888_38144 grid_38144_38400

private theorem grid_38400_38656 : rowSum 65536 3041 10000 38400 256 = 8678195 :=
  by decide

private theorem grid_38656_38912 : rowSum 65536 3041 10000 38656 256 = 8620914 :=
  by decide

private theorem grid_38400_38912 : rowSum 65536 3041 10000 38400 512 = 17299109 :=
  joinRows 65536 3041 10000 38400 38656 512 256 256 17299109 8678195 8620914
    (by decide) (by decide) (by decide) grid_38400_38656 grid_38656_38912

private theorem grid_37888_38912 : rowSum 65536 3041 10000 37888 1024 = 34830427 :=
  joinRows 65536 3041 10000 37888 38400 1024 512 512 34830427 17531318 17299109
    (by decide) (by decide) (by decide) grid_37888_38400 grid_38400_38912

private theorem grid_36864_38912 : rowSum 65536 3041 10000 36864 2048 = 70615222 :=
  joinRows 65536 3041 10000 36864 37888 2048 1024 1024 70615222 35784795 34830427
    (by decide) (by decide) (by decide) grid_36864_37888 grid_37888_38912

private theorem grid_38912_39168 : rowSum 65536 3041 10000 38912 256 = 8564381 :=
  by decide

private theorem grid_39168_39424 : rowSum 65536 3041 10000 39168 256 = 8508587 :=
  by decide

private theorem grid_38912_39424 : rowSum 65536 3041 10000 38912 512 = 17072968 :=
  joinRows 65536 3041 10000 38912 39168 512 256 256 17072968 8564381 8508587
    (by decide) (by decide) (by decide) grid_38912_39168 grid_39168_39424

private theorem grid_39424_39680 : rowSum 65536 3041 10000 39424 256 = 8453510 :=
  by decide

private theorem grid_39680_39936 : rowSum 65536 3041 10000 39680 256 = 8399149 :=
  by decide

private theorem grid_39424_39936 : rowSum 65536 3041 10000 39424 512 = 16852659 :=
  joinRows 65536 3041 10000 39424 39680 512 256 256 16852659 8453510 8399149
    (by decide) (by decide) (by decide) grid_39424_39680 grid_39680_39936

private theorem grid_38912_39936 : rowSum 65536 3041 10000 38912 1024 = 33925627 :=
  joinRows 65536 3041 10000 38912 39424 1024 512 512 33925627 17072968 16852659
    (by decide) (by decide) (by decide) grid_38912_39424 grid_39424_39936

private theorem grid_39936_40192 : rowSum 65536 3041 10000 39936 256 = 8345480 :=
  by decide

private theorem grid_40192_40448 : rowSum 65536 3041 10000 40192 256 = 8292495 :=
  by decide

private theorem grid_39936_40448 : rowSum 65536 3041 10000 39936 512 = 16637975 :=
  joinRows 65536 3041 10000 39936 40192 512 256 256 16637975 8345480 8292495
    (by decide) (by decide) (by decide) grid_39936_40192 grid_40192_40448

private theorem grid_40448_40704 : rowSum 65536 3041 10000 40448 256 = 8240174 :=
  by decide

private theorem grid_40704_40960 : rowSum 65536 3041 10000 40704 256 = 8188511 :=
  by decide

private theorem grid_40448_40960 : rowSum 65536 3041 10000 40448 512 = 16428685 :=
  joinRows 65536 3041 10000 40448 40704 512 256 256 16428685 8240174 8188511
    (by decide) (by decide) (by decide) grid_40448_40704 grid_40704_40960

private theorem grid_39936_40960 : rowSum 65536 3041 10000 39936 1024 = 33066660 :=
  joinRows 65536 3041 10000 39936 40448 1024 512 512 33066660 16637975 16428685
    (by decide) (by decide) (by decide) grid_39936_40448 grid_40448_40960

private theorem grid_38912_40960 : rowSum 65536 3041 10000 38912 2048 = 66992287 :=
  joinRows 65536 3041 10000 38912 39936 2048 1024 1024 66992287 33925627 33066660
    (by decide) (by decide) (by decide) grid_38912_39936 grid_39936_40960

private theorem grid_36864_40960 : rowSum 65536 3041 10000 36864 4096 = 137607509 :=
  joinRows 65536 3041 10000 36864 38912 4096 2048 2048 137607509 70615222 66992287
    (by decide) (by decide) (by decide) grid_36864_38912 grid_38912_40960

private theorem grid_32768_40960 : rowSum 65536 3041 10000 32768 8192 = 291439690 :=
  joinRows 65536 3041 10000 32768 36864 8192 4096 4096 291439690 153832181 137607509
    (by decide) (by decide) (by decide) grid_32768_36864 grid_36864_40960

private theorem grid_40960_41216 : rowSum 65536 3041 10000 40960 256 = 8137489 :=
  by decide

private theorem grid_41216_41472 : rowSum 65536 3041 10000 41216 256 = 8087105 :=
  by decide

private theorem grid_40960_41472 : rowSum 65536 3041 10000 40960 512 = 16224594 :=
  joinRows 65536 3041 10000 40960 41216 512 256 256 16224594 8137489 8087105
    (by decide) (by decide) (by decide) grid_40960_41216 grid_41216_41472

private theorem grid_41472_41728 : rowSum 65536 3041 10000 41472 256 = 8037338 :=
  by decide

private theorem grid_41728_41984 : rowSum 65536 3041 10000 41728 256 = 7988179 :=
  by decide

private theorem grid_41472_41984 : rowSum 65536 3041 10000 41472 512 = 16025517 :=
  joinRows 65536 3041 10000 41472 41728 512 256 256 16025517 8037338 7988179
    (by decide) (by decide) (by decide) grid_41472_41728 grid_41728_41984

private theorem grid_40960_41984 : rowSum 65536 3041 10000 40960 1024 = 32250111 :=
  joinRows 65536 3041 10000 40960 41472 1024 512 512 32250111 16224594 16025517
    (by decide) (by decide) (by decide) grid_40960_41472 grid_41472_41984

private theorem grid_41984_42240 : rowSum 65536 3041 10000 41984 256 = 7939618 :=
  by decide

private theorem grid_42240_42496 : rowSum 65536 3041 10000 42240 256 = 7891643 :=
  by decide

private theorem grid_41984_42496 : rowSum 65536 3041 10000 41984 512 = 15831261 :=
  joinRows 65536 3041 10000 41984 42240 512 256 256 15831261 7939618 7891643
    (by decide) (by decide) (by decide) grid_41984_42240 grid_42240_42496

private theorem grid_42496_42752 : rowSum 65536 3041 10000 42496 256 = 7844246 :=
  by decide

private theorem grid_42752_43008 : rowSum 65536 3041 10000 42752 256 = 7797414 :=
  by decide

private theorem grid_42496_43008 : rowSum 65536 3041 10000 42496 512 = 15641660 :=
  joinRows 65536 3041 10000 42496 42752 512 256 256 15641660 7844246 7797414
    (by decide) (by decide) (by decide) grid_42496_42752 grid_42752_43008

private theorem grid_41984_43008 : rowSum 65536 3041 10000 41984 1024 = 31472921 :=
  joinRows 65536 3041 10000 41984 42496 1024 512 512 31472921 15831261 15641660
    (by decide) (by decide) (by decide) grid_41984_42496 grid_42496_43008

private theorem grid_40960_43008 : rowSum 65536 3041 10000 40960 2048 = 63723032 :=
  joinRows 65536 3041 10000 40960 41984 2048 1024 1024 63723032 32250111 31472921
    (by decide) (by decide) (by decide) grid_40960_41984 grid_41984_43008

private theorem grid_43008_43264 : rowSum 65536 3041 10000 43008 256 = 7751137 :=
  by decide

private theorem grid_43264_43520 : rowSum 65536 3041 10000 43264 256 = 7705405 :=
  by decide

private theorem grid_43008_43520 : rowSum 65536 3041 10000 43008 512 = 15456542 :=
  joinRows 65536 3041 10000 43008 43264 512 256 256 15456542 7751137 7705405
    (by decide) (by decide) (by decide) grid_43008_43264 grid_43264_43520

private theorem grid_43520_43776 : rowSum 65536 3041 10000 43520 256 = 7660214 :=
  by decide

private theorem grid_43776_44032 : rowSum 65536 3041 10000 43776 256 = 7615547 :=
  by decide

private theorem grid_43520_44032 : rowSum 65536 3041 10000 43520 512 = 15275761 :=
  joinRows 65536 3041 10000 43520 43776 512 256 256 15275761 7660214 7615547
    (by decide) (by decide) (by decide) grid_43520_43776 grid_43776_44032

private theorem grid_43008_44032 : rowSum 65536 3041 10000 43008 1024 = 30732303 :=
  joinRows 65536 3041 10000 43008 43520 1024 512 512 30732303 15456542 15275761
    (by decide) (by decide) (by decide) grid_43008_43520 grid_43520_44032

private theorem grid_44032_44288 : rowSum 65536 3041 10000 44032 256 = 7571410 :=
  by decide

private theorem grid_44288_44544 : rowSum 65536 3041 10000 44288 256 = 7527763 :=
  by decide

private theorem grid_44032_44544 : rowSum 65536 3041 10000 44032 512 = 15099173 :=
  joinRows 65536 3041 10000 44032 44288 512 256 256 15099173 7571410 7527763
    (by decide) (by decide) (by decide) grid_44032_44288 grid_44288_44544

private theorem grid_44544_44800 : rowSum 65536 3041 10000 44544 256 = 7484620 :=
  by decide

private theorem grid_44800_45056 : rowSum 65536 3041 10000 44800 256 = 7441974 :=
  by decide

private theorem grid_44544_45056 : rowSum 65536 3041 10000 44544 512 = 14926594 :=
  joinRows 65536 3041 10000 44544 44800 512 256 256 14926594 7484620 7441974
    (by decide) (by decide) (by decide) grid_44544_44800 grid_44800_45056

private theorem grid_44032_45056 : rowSum 65536 3041 10000 44032 1024 = 30025767 :=
  joinRows 65536 3041 10000 44032 44544 1024 512 512 30025767 15099173 14926594
    (by decide) (by decide) (by decide) grid_44032_44544 grid_44544_45056

private theorem grid_43008_45056 : rowSum 65536 3041 10000 43008 2048 = 60758070 :=
  joinRows 65536 3041 10000 43008 44032 2048 1024 1024 60758070 30732303 30025767
    (by decide) (by decide) (by decide) grid_43008_44032 grid_44032_45056

private theorem grid_40960_45056 : rowSum 65536 3041 10000 40960 4096 = 124481102 :=
  joinRows 65536 3041 10000 40960 43008 4096 2048 2048 124481102 63723032 60758070
    (by decide) (by decide) (by decide) grid_40960_43008 grid_43008_45056

private theorem grid_45056_45312 : rowSum 65536 3041 10000 45056 256 = 7399807 :=
  by decide

private theorem grid_45312_45568 : rowSum 65536 3041 10000 45312 256 = 7358119 :=
  by decide

private theorem grid_45056_45568 : rowSum 65536 3041 10000 45056 512 = 14757926 :=
  joinRows 65536 3041 10000 45056 45312 512 256 256 14757926 7399807 7358119
    (by decide) (by decide) (by decide) grid_45056_45312 grid_45312_45568

private theorem grid_45568_45824 : rowSum 65536 3041 10000 45568 256 = 7316894 :=
  by decide

private theorem grid_45824_46080 : rowSum 65536 3041 10000 45824 256 = 7276132 :=
  by decide

private theorem grid_45568_46080 : rowSum 65536 3041 10000 45568 512 = 14593026 :=
  joinRows 65536 3041 10000 45568 45824 512 256 256 14593026 7316894 7276132
    (by decide) (by decide) (by decide) grid_45568_45824 grid_45824_46080

private theorem grid_45056_46080 : rowSum 65536 3041 10000 45056 1024 = 29350952 :=
  joinRows 65536 3041 10000 45056 45568 1024 512 512 29350952 14757926 14593026
    (by decide) (by decide) (by decide) grid_45056_45568 grid_45568_46080

private theorem grid_46080_46336 : rowSum 65536 3041 10000 46080 256 = 7235821 :=
  by decide

private theorem grid_46336_46592 : rowSum 65536 3041 10000 46336 256 = 7195952 :=
  by decide

private theorem grid_46080_46592 : rowSum 65536 3041 10000 46080 512 = 14431773 :=
  joinRows 65536 3041 10000 46080 46336 512 256 256 14431773 7235821 7195952
    (by decide) (by decide) (by decide) grid_46080_46336 grid_46336_46592

private theorem grid_46592_46848 : rowSum 65536 3041 10000 46592 256 = 7156527 :=
  by decide

private theorem grid_46848_47104 : rowSum 65536 3041 10000 46848 256 = 7117521 :=
  by decide

private theorem grid_46592_47104 : rowSum 65536 3041 10000 46592 512 = 14274048 :=
  joinRows 65536 3041 10000 46592 46848 512 256 256 14274048 7156527 7117521
    (by decide) (by decide) (by decide) grid_46592_46848 grid_46848_47104

private theorem grid_46080_47104 : rowSum 65536 3041 10000 46080 1024 = 28705821 :=
  joinRows 65536 3041 10000 46080 46592 1024 512 512 28705821 14431773 14274048
    (by decide) (by decide) (by decide) grid_46080_46592 grid_46592_47104

private theorem grid_45056_47104 : rowSum 65536 3041 10000 45056 2048 = 58056773 :=
  joinRows 65536 3041 10000 45056 46080 2048 1024 1024 58056773 29350952 28705821
    (by decide) (by decide) (by decide) grid_45056_46080 grid_46080_47104

private theorem grid_47104_47360 : rowSum 65536 3041 10000 47104 256 = 7078946 :=
  by decide

private theorem grid_47360_47616 : rowSum 65536 3041 10000 47360 256 = 7040781 :=
  by decide

private theorem grid_47104_47616 : rowSum 65536 3041 10000 47104 512 = 14119727 :=
  joinRows 65536 3041 10000 47104 47360 512 256 256 14119727 7078946 7040781
    (by decide) (by decide) (by decide) grid_47104_47360 grid_47360_47616

private theorem grid_47616_47872 : rowSum 65536 3041 10000 47616 256 = 7003027 :=
  by decide

private theorem grid_47872_48128 : rowSum 65536 3041 10000 47872 256 = 6965682 :=
  by decide

private theorem grid_47616_48128 : rowSum 65536 3041 10000 47616 512 = 13968709 :=
  joinRows 65536 3041 10000 47616 47872 512 256 256 13968709 7003027 6965682
    (by decide) (by decide) (by decide) grid_47616_47872 grid_47872_48128

private theorem grid_47104_48128 : rowSum 65536 3041 10000 47104 1024 = 28088436 :=
  joinRows 65536 3041 10000 47104 47616 1024 512 512 28088436 14119727 13968709
    (by decide) (by decide) (by decide) grid_47104_47616 grid_47616_48128

private theorem grid_48128_48384 : rowSum 65536 3041 10000 48128 256 = 6928728 :=
  by decide

private theorem grid_48384_48640 : rowSum 65536 3041 10000 48384 256 = 6892164 :=
  by decide

private theorem grid_48128_48640 : rowSum 65536 3041 10000 48128 512 = 13820892 :=
  joinRows 65536 3041 10000 48128 48384 512 256 256 13820892 6928728 6892164
    (by decide) (by decide) (by decide) grid_48128_48384 grid_48384_48640

private theorem grid_48640_48896 : rowSum 65536 3041 10000 48640 256 = 6855981 :=
  by decide

private theorem grid_48896_49152 : rowSum 65536 3041 10000 48896 256 = 6820181 :=
  by decide

private theorem grid_48640_49152 : rowSum 65536 3041 10000 48640 512 = 13676162 :=
  joinRows 65536 3041 10000 48640 48896 512 256 256 13676162 6855981 6820181
    (by decide) (by decide) (by decide) grid_48640_48896 grid_48896_49152

private theorem grid_48128_49152 : rowSum 65536 3041 10000 48128 1024 = 27497054 :=
  joinRows 65536 3041 10000 48128 48640 1024 512 512 27497054 13820892 13676162
    (by decide) (by decide) (by decide) grid_48128_48640 grid_48640_49152

private theorem grid_47104_49152 : rowSum 65536 3041 10000 47104 2048 = 55585490 :=
  joinRows 65536 3041 10000 47104 48128 2048 1024 1024 55585490 28088436 27497054
    (by decide) (by decide) (by decide) grid_47104_48128 grid_48128_49152

private theorem grid_45056_49152 : rowSum 65536 3041 10000 45056 4096 = 113642263 :=
  joinRows 65536 3041 10000 45056 47104 4096 2048 2048 113642263 58056773 55585490
    (by decide) (by decide) (by decide) grid_45056_47104 grid_47104_49152

private theorem grid_40960_49152 : rowSum 65536 3041 10000 40960 8192 = 238123365 :=
  joinRows 65536 3041 10000 40960 45056 8192 4096 4096 238123365 124481102 113642263
    (by decide) (by decide) (by decide) grid_40960_45056 grid_45056_49152

private theorem grid_32768_49152 : rowSum 65536 3041 10000 32768 16384 = 529563055 :=
  joinRows 65536 3041 10000 32768 40960 16384 8192 8192 529563055 291439690 238123365
    (by decide) (by decide) (by decide) grid_32768_40960 grid_40960_49152

private theorem grid_49152_49408 : rowSum 65536 3041 10000 49152 256 = 6784753 :=
  by decide

private theorem grid_49408_49664 : rowSum 65536 3041 10000 49408 256 = 6749685 :=
  by decide

private theorem grid_49152_49664 : rowSum 65536 3041 10000 49152 512 = 13534438 :=
  joinRows 65536 3041 10000 49152 49408 512 256 256 13534438 6784753 6749685
    (by decide) (by decide) (by decide) grid_49152_49408 grid_49408_49664

private theorem grid_49664_49920 : rowSum 65536 3041 10000 49664 256 = 6714986 :=
  by decide

private theorem grid_49920_50176 : rowSum 65536 3041 10000 49920 256 = 6680635 :=
  by decide

private theorem grid_49664_50176 : rowSum 65536 3041 10000 49664 512 = 13395621 :=
  joinRows 65536 3041 10000 49664 49920 512 256 256 13395621 6714986 6680635
    (by decide) (by decide) (by decide) grid_49664_49920 grid_49920_50176

private theorem grid_49152_50176 : rowSum 65536 3041 10000 49152 1024 = 26930059 :=
  joinRows 65536 3041 10000 49152 49664 1024 512 512 26930059 13534438 13395621
    (by decide) (by decide) (by decide) grid_49152_49664 grid_49664_50176

private theorem grid_50176_50432 : rowSum 65536 3041 10000 50176 256 = 6646637 :=
  by decide

private theorem grid_50432_50688 : rowSum 65536 3041 10000 50432 256 = 6612985 :=
  by decide

private theorem grid_50176_50688 : rowSum 65536 3041 10000 50176 512 = 13259622 :=
  joinRows 65536 3041 10000 50176 50432 512 256 256 13259622 6646637 6612985
    (by decide) (by decide) (by decide) grid_50176_50432 grid_50432_50688

private theorem grid_50688_50944 : rowSum 65536 3041 10000 50688 256 = 6579669 :=
  by decide

private theorem grid_50944_51200 : rowSum 65536 3041 10000 50944 256 = 6546688 :=
  by decide

private theorem grid_50688_51200 : rowSum 65536 3041 10000 50688 512 = 13126357 :=
  joinRows 65536 3041 10000 50688 50944 512 256 256 13126357 6579669 6546688
    (by decide) (by decide) (by decide) grid_50688_50944 grid_50944_51200

private theorem grid_50176_51200 : rowSum 65536 3041 10000 50176 1024 = 26385979 :=
  joinRows 65536 3041 10000 50176 50688 1024 512 512 26385979 13259622 13126357
    (by decide) (by decide) (by decide) grid_50176_50688 grid_50688_51200

private theorem grid_49152_51200 : rowSum 65536 3041 10000 49152 2048 = 53316038 :=
  joinRows 65536 3041 10000 49152 50176 2048 1024 1024 53316038 26930059 26385979
    (by decide) (by decide) (by decide) grid_49152_50176 grid_50176_51200

private theorem grid_51200_51456 : rowSum 65536 3041 10000 51200 256 = 6514031 :=
  by decide

private theorem grid_51456_51712 : rowSum 65536 3041 10000 51456 256 = 6481706 :=
  by decide

private theorem grid_51200_51712 : rowSum 65536 3041 10000 51200 512 = 12995737 :=
  joinRows 65536 3041 10000 51200 51456 512 256 256 12995737 6514031 6481706
    (by decide) (by decide) (by decide) grid_51200_51456 grid_51456_51712

private theorem grid_51712_51968 : rowSum 65536 3041 10000 51712 256 = 6449697 :=
  by decide

private theorem grid_51968_52224 : rowSum 65536 3041 10000 51968 256 = 6418002 :=
  by decide

private theorem grid_51712_52224 : rowSum 65536 3041 10000 51712 512 = 12867699 :=
  joinRows 65536 3041 10000 51712 51968 512 256 256 12867699 6449697 6418002
    (by decide) (by decide) (by decide) grid_51712_51968 grid_51968_52224

private theorem grid_51200_52224 : rowSum 65536 3041 10000 51200 1024 = 25863436 :=
  joinRows 65536 3041 10000 51200 51712 1024 512 512 25863436 12995737 12867699
    (by decide) (by decide) (by decide) grid_51200_51712 grid_51712_52224

private theorem grid_52224_52480 : rowSum 65536 3041 10000 52224 256 = 6386617 :=
  by decide

private theorem grid_52480_52736 : rowSum 65536 3041 10000 52480 256 = 6355539 :=
  by decide

private theorem grid_52224_52736 : rowSum 65536 3041 10000 52224 512 = 12742156 :=
  joinRows 65536 3041 10000 52224 52480 512 256 256 12742156 6386617 6355539
    (by decide) (by decide) (by decide) grid_52224_52480 grid_52480_52736

private theorem grid_52736_52992 : rowSum 65536 3041 10000 52736 256 = 6324761 :=
  by decide

private theorem grid_52992_53248 : rowSum 65536 3041 10000 52992 256 = 6294279 :=
  by decide

private theorem grid_52736_53248 : rowSum 65536 3041 10000 52736 512 = 12619040 :=
  joinRows 65536 3041 10000 52736 52992 512 256 256 12619040 6324761 6294279
    (by decide) (by decide) (by decide) grid_52736_52992 grid_52992_53248

private theorem grid_52224_53248 : rowSum 65536 3041 10000 52224 1024 = 25361196 :=
  joinRows 65536 3041 10000 52224 52736 1024 512 512 25361196 12742156 12619040
    (by decide) (by decide) (by decide) grid_52224_52736 grid_52736_53248

private theorem grid_51200_53248 : rowSum 65536 3041 10000 51200 2048 = 51224632 :=
  joinRows 65536 3041 10000 51200 52224 2048 1024 1024 51224632 25863436 25361196
    (by decide) (by decide) (by decide) grid_51200_52224 grid_52224_53248

private theorem grid_49152_53248 : rowSum 65536 3041 10000 49152 4096 = 104540670 :=
  joinRows 65536 3041 10000 49152 51200 4096 2048 2048 104540670 53316038 51224632
    (by decide) (by decide) (by decide) grid_49152_51200 grid_51200_53248

private theorem grid_53248_53504 : rowSum 65536 3041 10000 53248 256 = 6264093 :=
  by decide

private theorem grid_53504_53760 : rowSum 65536 3041 10000 53504 256 = 6234190 :=
  by decide

private theorem grid_53248_53760 : rowSum 65536 3041 10000 53248 512 = 12498283 :=
  joinRows 65536 3041 10000 53248 53504 512 256 256 12498283 6264093 6234190
    (by decide) (by decide) (by decide) grid_53248_53504 grid_53504_53760

private theorem grid_53760_54016 : rowSum 65536 3041 10000 53760 256 = 6204574 :=
  by decide

private theorem grid_54016_54272 : rowSum 65536 3041 10000 54016 256 = 6175241 :=
  by decide

private theorem grid_53760_54272 : rowSum 65536 3041 10000 53760 512 = 12379815 :=
  joinRows 65536 3041 10000 53760 54016 512 256 256 12379815 6204574 6175241
    (by decide) (by decide) (by decide) grid_53760_54016 grid_54016_54272

private theorem grid_53248_54272 : rowSum 65536 3041 10000 53248 1024 = 24878098 :=
  joinRows 65536 3041 10000 53248 53760 1024 512 512 24878098 12498283 12379815
    (by decide) (by decide) (by decide) grid_53248_53760 grid_53760_54272

private theorem grid_54272_54528 : rowSum 65536 3041 10000 54272 256 = 6146179 :=
  by decide

private theorem grid_54528_54784 : rowSum 65536 3041 10000 54528 256 = 6117388 :=
  by decide

private theorem grid_54272_54784 : rowSum 65536 3041 10000 54272 512 = 12263567 :=
  joinRows 65536 3041 10000 54272 54528 512 256 256 12263567 6146179 6117388
    (by decide) (by decide) (by decide) grid_54272_54528 grid_54528_54784

private theorem grid_54784_55040 : rowSum 65536 3041 10000 54784 256 = 6088870 :=
  by decide

private theorem grid_55040_55296 : rowSum 65536 3041 10000 55040 256 = 6060610 :=
  by decide

private theorem grid_54784_55296 : rowSum 65536 3041 10000 54784 512 = 12149480 :=
  joinRows 65536 3041 10000 54784 55040 512 256 256 12149480 6088870 6060610
    (by decide) (by decide) (by decide) grid_54784_55040 grid_55040_55296

private theorem grid_54272_55296 : rowSum 65536 3041 10000 54272 1024 = 24413047 :=
  joinRows 65536 3041 10000 54272 54784 1024 512 512 24413047 12263567 12149480
    (by decide) (by decide) (by decide) grid_54272_54784 grid_54784_55296

private theorem grid_53248_55296 : rowSum 65536 3041 10000 53248 2048 = 49291145 :=
  joinRows 65536 3041 10000 53248 54272 2048 1024 1024 49291145 24878098 24413047
    (by decide) (by decide) (by decide) grid_53248_54272 grid_54272_55296

private theorem grid_55296_55552 : rowSum 65536 3041 10000 55296 256 = 6032621 :=
  by decide

private theorem grid_55552_55808 : rowSum 65536 3041 10000 55552 256 = 6004882 :=
  by decide

private theorem grid_55296_55808 : rowSum 65536 3041 10000 55296 512 = 12037503 :=
  joinRows 65536 3041 10000 55296 55552 512 256 256 12037503 6032621 6004882
    (by decide) (by decide) (by decide) grid_55296_55552 grid_55552_55808

private theorem grid_55808_56064 : rowSum 65536 3041 10000 55808 256 = 5977400 :=
  by decide

private theorem grid_56064_56320 : rowSum 65536 3041 10000 56064 256 = 5950169 :=
  by decide

private theorem grid_55808_56320 : rowSum 65536 3041 10000 55808 512 = 11927569 :=
  joinRows 65536 3041 10000 55808 56064 512 256 256 11927569 5977400 5950169
    (by decide) (by decide) (by decide) grid_55808_56064 grid_56064_56320

private theorem grid_55296_56320 : rowSum 65536 3041 10000 55296 1024 = 23965072 :=
  joinRows 65536 3041 10000 55296 55808 1024 512 512 23965072 12037503 11927569
    (by decide) (by decide) (by decide) grid_55296_55808 grid_55808_56320

private theorem grid_56320_56576 : rowSum 65536 3041 10000 56320 256 = 5923183 :=
  by decide

private theorem grid_56576_56832 : rowSum 65536 3041 10000 56576 256 = 5896441 :=
  by decide

private theorem grid_56320_56832 : rowSum 65536 3041 10000 56320 512 = 11819624 :=
  joinRows 65536 3041 10000 56320 56576 512 256 256 11819624 5923183 5896441
    (by decide) (by decide) (by decide) grid_56320_56576 grid_56576_56832

private theorem grid_56832_57088 : rowSum 65536 3041 10000 56832 256 = 5869939 :=
  by decide

private theorem grid_57088_57344 : rowSum 65536 3041 10000 57088 256 = 5843675 :=
  by decide

private theorem grid_56832_57344 : rowSum 65536 3041 10000 56832 512 = 11713614 :=
  joinRows 65536 3041 10000 56832 57088 512 256 256 11713614 5869939 5843675
    (by decide) (by decide) (by decide) grid_56832_57088 grid_57088_57344

private theorem grid_56320_57344 : rowSum 65536 3041 10000 56320 1024 = 23533238 :=
  joinRows 65536 3041 10000 56320 56832 1024 512 512 23533238 11819624 11713614
    (by decide) (by decide) (by decide) grid_56320_56832 grid_56832_57344

private theorem grid_55296_57344 : rowSum 65536 3041 10000 55296 2048 = 47498310 :=
  joinRows 65536 3041 10000 55296 56320 2048 1024 1024 47498310 23965072 23533238
    (by decide) (by decide) (by decide) grid_55296_56320 grid_56320_57344

private theorem grid_53248_57344 : rowSum 65536 3041 10000 53248 4096 = 96789455 :=
  joinRows 65536 3041 10000 53248 55296 4096 2048 2048 96789455 49291145 47498310
    (by decide) (by decide) (by decide) grid_53248_55296 grid_55296_57344

private theorem grid_49152_57344 : rowSum 65536 3041 10000 49152 8192 = 201330125 :=
  joinRows 65536 3041 10000 49152 53248 8192 4096 4096 201330125 104540670 96789455
    (by decide) (by decide) (by decide) grid_49152_53248 grid_53248_57344

private theorem grid_57344_57600 : rowSum 65536 3041 10000 57344 256 = 5817648 :=
  by decide

private theorem grid_57600_57856 : rowSum 65536 3041 10000 57600 256 = 5791848 :=
  by decide

private theorem grid_57344_57856 : rowSum 65536 3041 10000 57344 512 = 11609496 :=
  joinRows 65536 3041 10000 57344 57600 512 256 256 11609496 5817648 5791848
    (by decide) (by decide) (by decide) grid_57344_57600 grid_57600_57856

private theorem grid_57856_58112 : rowSum 65536 3041 10000 57856 256 = 5766277 :=
  by decide

private theorem grid_58112_58368 : rowSum 65536 3041 10000 58112 256 = 5740931 :=
  by decide

private theorem grid_57856_58368 : rowSum 65536 3041 10000 57856 512 = 11507208 :=
  joinRows 65536 3041 10000 57856 58112 512 256 256 11507208 5766277 5740931
    (by decide) (by decide) (by decide) grid_57856_58112 grid_58112_58368

private theorem grid_57344_58368 : rowSum 65536 3041 10000 57344 1024 = 23116704 :=
  joinRows 65536 3041 10000 57344 57856 1024 512 512 23116704 11609496 11507208
    (by decide) (by decide) (by decide) grid_57344_57856 grid_57856_58368

private theorem grid_58368_58624 : rowSum 65536 3041 10000 58368 256 = 5715805 :=
  by decide

private theorem grid_58624_58880 : rowSum 65536 3041 10000 58624 256 = 5690899 :=
  by decide

private theorem grid_58368_58880 : rowSum 65536 3041 10000 58368 512 = 11406704 :=
  joinRows 65536 3041 10000 58368 58624 512 256 256 11406704 5715805 5690899
    (by decide) (by decide) (by decide) grid_58368_58624 grid_58624_58880

private theorem grid_58880_59136 : rowSum 65536 3041 10000 58880 256 = 5666210 :=
  by decide

private theorem grid_59136_59392 : rowSum 65536 3041 10000 59136 256 = 5641733 :=
  by decide

private theorem grid_58880_59392 : rowSum 65536 3041 10000 58880 512 = 11307943 :=
  joinRows 65536 3041 10000 58880 59136 512 256 256 11307943 5666210 5641733
    (by decide) (by decide) (by decide) grid_58880_59136 grid_59136_59392

private theorem grid_58368_59392 : rowSum 65536 3041 10000 58368 1024 = 22714647 :=
  joinRows 65536 3041 10000 58368 58880 1024 512 512 22714647 11406704 11307943
    (by decide) (by decide) (by decide) grid_58368_58880 grid_58880_59392

private theorem grid_57344_59392 : rowSum 65536 3041 10000 57344 2048 = 45831351 :=
  joinRows 65536 3041 10000 57344 58368 2048 1024 1024 45831351 23116704 22714647
    (by decide) (by decide) (by decide) grid_57344_58368 grid_58368_59392

private theorem grid_59392_59648 : rowSum 65536 3041 10000 59392 256 = 5617464 :=
  by decide

private theorem grid_59648_59904 : rowSum 65536 3041 10000 59648 256 = 5593408 :=
  by decide

private theorem grid_59392_59904 : rowSum 65536 3041 10000 59392 512 = 11210872 :=
  joinRows 65536 3041 10000 59392 59648 512 256 256 11210872 5617464 5593408
    (by decide) (by decide) (by decide) grid_59392_59648 grid_59648_59904

private theorem grid_59904_60160 : rowSum 65536 3041 10000 59904 256 = 5569555 :=
  by decide

private theorem grid_60160_60416 : rowSum 65536 3041 10000 60160 256 = 5545905 :=
  by decide

private theorem grid_59904_60416 : rowSum 65536 3041 10000 59904 512 = 11115460 :=
  joinRows 65536 3041 10000 59904 60160 512 256 256 11115460 5569555 5545905
    (by decide) (by decide) (by decide) grid_59904_60160 grid_60160_60416

private theorem grid_59392_60416 : rowSum 65536 3041 10000 59392 1024 = 22326332 :=
  joinRows 65536 3041 10000 59392 59904 1024 512 512 22326332 11210872 11115460
    (by decide) (by decide) (by decide) grid_59392_59904 grid_59904_60416

private theorem grid_60416_60672 : rowSum 65536 3041 10000 60416 256 = 5522453 :=
  by decide

private theorem grid_60672_60928 : rowSum 65536 3041 10000 60672 256 = 5499201 :=
  by decide

private theorem grid_60416_60928 : rowSum 65536 3041 10000 60416 512 = 11021654 :=
  joinRows 65536 3041 10000 60416 60672 512 256 256 11021654 5522453 5499201
    (by decide) (by decide) (by decide) grid_60416_60672 grid_60672_60928

private theorem grid_60928_61184 : rowSum 65536 3041 10000 60928 256 = 5476144 :=
  by decide

private theorem grid_61184_61440 : rowSum 65536 3041 10000 61184 256 = 5453277 :=
  by decide

private theorem grid_60928_61440 : rowSum 65536 3041 10000 60928 512 = 10929421 :=
  joinRows 65536 3041 10000 60928 61184 512 256 256 10929421 5476144 5453277
    (by decide) (by decide) (by decide) grid_60928_61184 grid_61184_61440

private theorem grid_60416_61440 : rowSum 65536 3041 10000 60416 1024 = 21951075 :=
  joinRows 65536 3041 10000 60416 60928 1024 512 512 21951075 11021654 10929421
    (by decide) (by decide) (by decide) grid_60416_60928 grid_60928_61440

private theorem grid_59392_61440 : rowSum 65536 3041 10000 59392 2048 = 44277407 :=
  joinRows 65536 3041 10000 59392 60416 2048 1024 1024 44277407 22326332 21951075
    (by decide) (by decide) (by decide) grid_59392_60416 grid_60416_61440

private theorem grid_57344_61440 : rowSum 65536 3041 10000 57344 4096 = 90108758 :=
  joinRows 65536 3041 10000 57344 59392 4096 2048 2048 90108758 45831351 44277407
    (by decide) (by decide) (by decide) grid_57344_59392 grid_59392_61440

private theorem grid_61440_61696 : rowSum 65536 3041 10000 61440 256 = 5430605 :=
  by decide

private theorem grid_61696_61952 : rowSum 65536 3041 10000 61696 256 = 5408115 :=
  by decide

private theorem grid_61440_61952 : rowSum 65536 3041 10000 61440 512 = 10838720 :=
  joinRows 65536 3041 10000 61440 61696 512 256 256 10838720 5430605 5408115
    (by decide) (by decide) (by decide) grid_61440_61696 grid_61696_61952

private theorem grid_61952_62208 : rowSum 65536 3041 10000 61952 256 = 5385816 :=
  by decide

private theorem grid_62208_62464 : rowSum 65536 3041 10000 62208 256 = 5363695 :=
  by decide

private theorem grid_61952_62464 : rowSum 65536 3041 10000 61952 512 = 10749511 :=
  joinRows 65536 3041 10000 61952 62208 512 256 256 10749511 5385816 5363695
    (by decide) (by decide) (by decide) grid_61952_62208 grid_62208_62464

private theorem grid_61440_62464 : rowSum 65536 3041 10000 61440 1024 = 21588231 :=
  joinRows 65536 3041 10000 61440 61952 1024 512 512 21588231 10838720 10749511
    (by decide) (by decide) (by decide) grid_61440_61952 grid_61952_62464

private theorem grid_62464_62720 : rowSum 65536 3041 10000 62464 256 = 5341739 :=
  by decide

private theorem grid_62720_62976 : rowSum 65536 3041 10000 62720 256 = 5319998 :=
  by decide

private theorem grid_62464_62976 : rowSum 65536 3041 10000 62464 512 = 10661737 :=
  joinRows 65536 3041 10000 62464 62720 512 256 256 10661737 5341739 5319998
    (by decide) (by decide) (by decide) grid_62464_62720 grid_62720_62976

private theorem grid_62976_63232 : rowSum 65536 3041 10000 62976 256 = 5298416 :=
  by decide

private theorem grid_63232_63488 : rowSum 65536 3041 10000 63232 256 = 5277009 :=
  by decide

private theorem grid_62976_63488 : rowSum 65536 3041 10000 62976 512 = 10575425 :=
  joinRows 65536 3041 10000 62976 63232 512 256 256 10575425 5298416 5277009
    (by decide) (by decide) (by decide) grid_62976_63232 grid_63232_63488

private theorem grid_62464_63488 : rowSum 65536 3041 10000 62464 1024 = 21237162 :=
  joinRows 65536 3041 10000 62464 62976 1024 512 512 21237162 10661737 10575425
    (by decide) (by decide) (by decide) grid_62464_62976 grid_62976_63488

private theorem grid_61440_63488 : rowSum 65536 3041 10000 61440 2048 = 42825393 :=
  joinRows 65536 3041 10000 61440 62464 2048 1024 1024 42825393 21588231 21237162
    (by decide) (by decide) (by decide) grid_61440_62464 grid_62464_63488

private theorem grid_63488_63744 : rowSum 65536 3041 10000 63488 256 = 5255772 :=
  by decide

private theorem grid_63744_64000 : rowSum 65536 3041 10000 63744 256 = 5234705 :=
  by decide

private theorem grid_63488_64000 : rowSum 65536 3041 10000 63488 512 = 10490477 :=
  joinRows 65536 3041 10000 63488 63744 512 256 256 10490477 5255772 5234705
    (by decide) (by decide) (by decide) grid_63488_63744 grid_63744_64000

private theorem grid_64000_64256 : rowSum 65536 3041 10000 64000 256 = 5213809 :=
  by decide

private theorem grid_64256_64512 : rowSum 65536 3041 10000 64256 256 = 5193079 :=
  by decide

private theorem grid_64000_64512 : rowSum 65536 3041 10000 64000 512 = 10406888 :=
  joinRows 65536 3041 10000 64000 64256 512 256 256 10406888 5213809 5193079
    (by decide) (by decide) (by decide) grid_64000_64256 grid_64256_64512

private theorem grid_63488_64512 : rowSum 65536 3041 10000 63488 1024 = 20897365 :=
  joinRows 65536 3041 10000 63488 64000 1024 512 512 20897365 10490477 10406888
    (by decide) (by decide) (by decide) grid_63488_64000 grid_64000_64512

private theorem grid_64512_64768 : rowSum 65536 3041 10000 64512 256 = 5172510 :=
  by decide

private theorem grid_64768_65024 : rowSum 65536 3041 10000 64768 256 = 5152106 :=
  by decide

private theorem grid_64512_65024 : rowSum 65536 3041 10000 64512 512 = 10324616 :=
  joinRows 65536 3041 10000 64512 64768 512 256 256 10324616 5172510 5152106
    (by decide) (by decide) (by decide) grid_64512_64768 grid_64768_65024

private theorem grid_65024_65280 : rowSum 65536 3041 10000 65024 256 = 5131859 :=
  by decide

private theorem grid_65280_65536 : rowSum 65536 3041 10000 65280 256 = 5111775 :=
  by decide

private theorem grid_65024_65536 : rowSum 65536 3041 10000 65024 512 = 10243634 :=
  joinRows 65536 3041 10000 65024 65280 512 256 256 10243634 5131859 5111775
    (by decide) (by decide) (by decide) grid_65024_65280 grid_65280_65536

private theorem grid_64512_65536 : rowSum 65536 3041 10000 64512 1024 = 20568250 :=
  joinRows 65536 3041 10000 64512 65024 1024 512 512 20568250 10324616 10243634
    (by decide) (by decide) (by decide) grid_64512_65024 grid_65024_65536

private theorem grid_63488_65536 : rowSum 65536 3041 10000 63488 2048 = 41465615 :=
  joinRows 65536 3041 10000 63488 64512 2048 1024 1024 41465615 20897365 20568250
    (by decide) (by decide) (by decide) grid_63488_64512 grid_64512_65536

private theorem grid_61440_65536 : rowSum 65536 3041 10000 61440 4096 = 84291008 :=
  joinRows 65536 3041 10000 61440 63488 4096 2048 2048 84291008 42825393 41465615
    (by decide) (by decide) (by decide) grid_61440_63488 grid_63488_65536

private theorem grid_57344_65536 : rowSum 65536 3041 10000 57344 8192 = 174399766 :=
  joinRows 65536 3041 10000 57344 61440 8192 4096 4096 174399766 90108758 84291008
    (by decide) (by decide) (by decide) grid_57344_61440 grid_61440_65536

private theorem grid_49152_65536 : rowSum 65536 3041 10000 49152 16384 = 375729891 :=
  joinRows 65536 3041 10000 49152 57344 16384 8192 8192 375729891 201330125 174399766
    (by decide) (by decide) (by decide) grid_49152_57344 grid_57344_65536

private theorem grid_32768_65536 : rowSum 65536 3041 10000 32768 32768 = 905292946 :=
  joinRows 65536 3041 10000 32768 49152 32768 16384 16384 905292946 529563055 375729891
    (by decide) (by decide) (by decide) grid_32768_49152 grid_49152_65536

private theorem grid_0_65536 : rowSum 65536 3041 10000 0 65536 = 2860833205 :=
  joinRows 65536 3041 10000 0 32768 65536 32768 32768 2860833205 1955540259 905292946
    (by decide) (by decide) (by decide) grid_0_32768 grid_32768_65536

theorem reference_grid : (raster 65536 3041 10000).card = 2860833205 :=
  (raster_rows 65536 3041 10000 (by decide)).trans grid_0_65536


end FareyGrid

-- MobiusDensity
namespace FareyGapResearch

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius Topology

noncomputable def muTerm (n : ℕ) : ℝ := (μ n:ℝ)/(n:ℝ)^2

theorem density_series : HasSum muTerm (6/Real.pi^2) := by
  have hs : 1 < (2:ℂ).re := by norm_num
  let f : ℕ → ℂ := fun n => (μ n:ℂ)
  have prod := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs,riemannZeta_two] at prod
  change (Real.pi:ℂ)^2/6 * LSeries f 2 = 1 at prod
  have pi_ne : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have val : LSeries f 2 = 6/(Real.pi:ℂ)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 pi_ne)).mpr
    linear_combination 6*prod
  have ser := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  change HasSum (LSeries.term f 2) (LSeries f 2) at ser
  rw [val] at ser
  apply Complex.hasSum_ofReal.mp
  have tf : (fun n => (muTerm n:ℂ)) = LSeries.term f 2 := by
    funext n
    by_cases zero : n=0
    · simp [zero,muTerm,LSeries.term]
    · simp [muTerm,LSeries.term,zero,f,Complex.cpow_ofNat]
  rw [tf]
  simpa using ser

private theorem point_tail (n : ℕ) (hn : 0<n) :
    |muTerm (n+1)| ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs : (0:ℝ) < (n:ℝ)+1 := by positivity
  have bound : |(μ (n+1):ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n+1)
  rw [muTerm,abs_div,abs_of_nonneg (sq_nonneg ((n+1:ℕ):ℝ)),Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 1/((n:ℝ)+1)^2 := div_le_div_of_nonneg_right bound (sq_nonneg _)
    _ ≤ _ := by
      field_simp [hp.ne',hs.ne']
      nlinarith

private theorem finite_mu_tail (D k : ℕ) (hD : 0<D) :
    |∑ j ∈ range k, muTerm (D+j+1)| ≤ 1/(D:ℝ) - 1/((D+k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have step := point_tail (D+k) (by omega)
    calc
      _ ≤ |∑ j ∈ range k, muTerm (D+j+1)|+|muTerm (D+k+1)| := abs_add_le _ _
      _ ≤ _ := by
        push_cast at ih step ⊢
        simp only [add_assoc] at ih step ⊢
        linarith

/-- A cutoff on the Möbius density has error at most the telescoping tail
of the reciprocal squares. The Euler-product value is supplied by Mathlib. -/
theorem partial_mu_density (D : ℕ) (hD : 0<D) :
    |6/Real.pi^2 - ∑ j ∈ range (D+1), muTerm j| ≤ 1/(D:ℝ) := by
  let s := ∑ j ∈ range (D+1), muTerm j
  have partialSumLimit := density_series.tendsto_sum_nat
  have shift : Tendsto (fun k : ℕ => D+1+k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => show k≤D+1+k by omega) tendsto_id
  have tend : Tendsto (fun k : ℕ => ∑ j ∈ range (D+1+k), muTerm j) atTop (𝓝 (6/Real.pi^2)) :=
    partialSumLimit.comp shift
  have norm := (tend.sub (tendsto_const_nhds (x:=s))).abs
  apply le_of_tendsto norm
  apply Filter.Eventually.of_forall
  intro k
  change |(∑ j ∈ range (D+1+k), muTerm j)-s| ≤ 1/(D:ℝ)
  rw [Finset.sum_range_add]
  change |s+_ - s| ≤ _
  rw [add_sub_cancel_left]
  have sub : |∑ j ∈ range k, muTerm (D+1+j)| ≤ 1/(D:ℝ)-1/((D+k:ℕ):ℝ) := by
    simpa only [Nat.add_right_comm D 1] using finite_mu_tail D k hD
  exact sub.trans (sub_le_self _ (by positivity))

theorem density_decimal :
    (607926:ℝ)/1000000 < 6/Real.pi^2 ∧ 6/Real.pi^2 < 607929/1000000 := by
  have l := Real.pi_gt_d6
  have u := Real.pi_lt_d6
  have positive := Real.pi_pos
  have low_sq : (3.141592:ℝ)^2 < Real.pi^2 := by nlinarith
  have high_sq : Real.pi^2 < (3.141593:ℝ)^2 := by nlinarith
  constructor
  · apply (lt_div_iff₀ (sq_pos_of_pos positive)).mpr
    nlinarith only [high_sq]
  · apply (div_lt_iff₀ (sq_pos_of_pos positive)).mpr
    nlinarith only [low_sq]


end FareyGapResearch

-- RasterEstimates
namespace FareyGrid

open Finset

noncomputable def harmonic (n : ℕ) : ℝ := ∑ j ∈ range n, 1/((j:ℝ)+1)

theorem harmonic_double (n : ℕ) : harmonic (n+n) ≤ harmonic n+1 := by
  rw [harmonic,sum_range_add]
  change harmonic n + _ ≤ harmonic n+1
  apply add_le_add (le_refl _)
  by_cases hz : n=0
  · simp [hz]
  have pos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hz
  calc
    _ ≤ ∑ _j ∈ range n, 1/(n:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply one_div_le_one_div_of_le pos
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    _ = 1 := by simp [nsmul_eq_mul,pos.ne']

theorem harmonic_power_two (k : ℕ) : harmonic (2^k) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    have h := harmonic_double (2^k)
    rw [pow_succ,mul_two]
    push_cast
    linarith

theorem floor_square_error (n d : ℕ) (hd : 0<d) :
    |(((n/d:ℕ):ℝ))^2-((n:ℝ)/d)^2| ≤ 2*(n:ℝ)/d := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have orig := Nat.div_mul_le_self n d
  have next := Nat.lt_mul_div_succ n hd
  have lo : ((n/d:ℕ):ℝ)≤(n:ℝ)/d := (le_div_iff₀ dp).mpr (by exact_mod_cast orig)
  have hi : (n:ℝ)/d<((n/d:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ dp).mpr
    have nat : n<(n/d+1)*d := by simpa [Nat.mul_comm] using next
    exact_mod_cast nat
  have nonneg : (0:ℝ)≤((n/d:ℕ):ℝ) := Nat.cast_nonneg _
  have upper : ((n/d:ℕ):ℝ)^2 ≤ ((n:ℝ)/d)^2 := by nlinarith only [lo,nonneg,sq_nonneg ((n:ℝ)/d-((n/d:ℕ):ℝ))]
  rw [abs_of_nonpos (by linarith only [upper])]
  have prod := mul_le_mul_of_nonneg_right (le_of_lt (sub_lt_iff_lt_add.mpr hi))
      (add_nonneg (div_nonneg (Nat.cast_nonneg n) dp.le) nonneg)
  rw [mul_div_assoc]
  nlinarith only [prod,lo]

theorem raster_error (n d k A B : ℕ) (hn : 0<n) (hd : 0<d) (hk : 0<k) :
    |((sampled n d A B).card:ℝ) -
      (n:ℝ)^2*(raster k A B).card/((k:ℝ)^2*(d:ℝ)^2)| ≤
    2*(n:ℝ)/d + 2*(n:ℝ)^2/((k:ℝ)*(d:ℝ)^2) := by
  let s : ℝ := (sampled n d A B).card
  let v : ℝ := (raster k A B).card
  let m : ℝ := (k:ℝ)^2*(d:ℝ)^2
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have mp : 0 < m := mul_pos (sq_pos_of_pos kp) (sq_pos_of_pos dp)
  obtain ⟨low,high⟩ := compare_grids n d k A B hn hd hk
  have l : (n:ℝ)^2*v ≤ ((k:ℝ)*d)^2*s+2*(k*d)*(n*k:ℝ) := by dsimp [s,v]; exact_mod_cast low
  have h : ((k:ℝ)*d)^2*s ≤ (n:ℝ)^2*v+2*n*(n*k:ℝ) := by dsimp [s,v]; exact_mod_cast high
  have low' : (n:ℝ)^2*v/m ≤ s+2*(n:ℝ)/d := by
    apply (div_le_iff₀ mp).mpr
    calc
      _ ≤ _ := l
      _ = _ := by dsimp [m]; field_simp
  have high' : s ≤ ((n:ℝ)^2*v+2*n*(n*k:ℝ))/m := by
    apply (le_div_iff₀ mp).mpr
    calc
      s*m = ((k:ℝ)*d)^2*s := by dsimp [m]; ring
      _ ≤ _ := h
  have split : ((n:ℝ)^2*v+2*n*(n*k:ℝ))/m =
      (n:ℝ)^2*v/m+2*(n:ℝ)^2/((k:ℝ)*(d:ℝ)^2) := by
    dsimp [m]; field_simp
  rw [split] at high'
  change |s-(n:ℝ)^2*v/m| ≤ _
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ)≤2*(n:ℝ)/d by positivity,
    show (0:ℝ)≤2*(n:ℝ)^2/((k:ℝ)*(d:ℝ)^2) by positivity]


end FareyGrid

-- BoundedExpansion
namespace FareyGapResearch

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def positiveSum (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range n, f (j+1)

theorem sum_Icc_positive (n : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Icc 1 n, f j = positiveSum n f := by
  have eq : insert 0 (Icc 1 n) = range (n+1) := by
    ext j
    simp only [mem_insert,mem_Icc,mem_range]
    omega
  have all := congrArg (fun s : Finset ℕ => ∑ j ∈ s, f j) eq
  simp only [sum_insert (by simp : 0∉Icc 1 n),sum_range_succ'] at all
  dsimp [positiveSum]
  linarith

theorem positive_density_error (D : ℕ) (hD : 0<D) :
    |6/Real.pi^2-positiveSum D muTerm|≤1/(D:ℝ) := by
  simpa [Finset.sum_range_succ',muTerm,positiveSum] using partial_mu_density D hD

private theorem inv_square_step {d : ℕ} (hd : 0<d) :
    1/((d:ℝ)+1)^2 ≤ 1/(d:ℝ)-1/((d:ℝ)+1) := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  have nextpos : (0:ℝ)<(d:ℝ)+1 := by positivity
  field_simp [pos.ne',nextpos.ne']
  nlinarith

theorem inverse_square_tail (D k : ℕ) (hD : 0<D) :
    ∑ j ∈ range k, 1/((D+j+1:ℕ):ℝ)^2 ≤ 1/(D:ℝ)-1/((D+k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := inv_square_step (d:=D+k) (by omega)
    push_cast at ih h ⊢
    simp only [add_assoc] at ih h ⊢
    linarith

theorem sum_inverse_square (D : ℕ) : positiveSum D (fun d => 1/(d:ℝ)^2)≤2 := by
  cases D with
  | zero => simp [positiveSum]
  | succ k =>
    have h := inverse_square_tail 1 k (by decide)
    have nn : 0 ≤ 1/((1+k:ℕ):ℝ) := by positivity
    change (∑ j ∈ range (k+1), 1/((j+1:ℕ):ℝ)^2)≤2
    rw [sum_range_succ']
    simp only [Nat.zero_add,Nat.cast_one,one_pow,div_one]
    have tail := h.trans (sub_le_self _ nn)
    simp only [Nat.add_comm 1,Nat.cast_one,div_one] at tail
    linarith

private theorem mu_bound (d : ℕ) : |(μ d:ℝ)|≤1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)

/-- After a finite Möbius truncation, every omitted scaled box is bounded
by the corresponding reciprocal square. Only the approximation errors of
the retained boxes are charged individually. -/
theorem weighted_region_bound (D k : ℕ) (hD : 0<D) (M z : ℝ) (hM : 0≤M)
    (box cost : ℕ → ℝ)
    (small : ∀ j ∈ range D, |box (j+1)-M*z/((j+1:ℕ):ℝ)^2| ≤ cost (j+1))
    (big : ∀ j ∈ range k, |box (D+j+1)| ≤ M/((D+j+1:ℕ):ℝ)^2) :
    |positiveSum (D+k) (fun d => (μ d:ℝ)*box d)-M*z*positiveSum D muTerm|
      ≤ positiveSum D cost + M/(D:ℝ) := by
  have old : |positiveSum D (fun d => (μ d:ℝ)*box d)-M*z*positiveSum D muTerm| ≤ positiveSum D cost := by
    unfold positiveSum
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    let d := j+1
    have factor : (μ d:ℝ)*box d-M*z*muTerm d = (μ d:ℝ)*(box d-M*z/(d:ℝ)^2) := by
      unfold muTerm
      ring
    rw [factor,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound _)).trans (small j hj)
  have last : |∑ j ∈ range k, (μ (D+j+1):ℝ)*box (D+j+1)| ≤ M/(D:ℝ) := by
    calc
      _ ≤ ∑ j ∈ range k, |(μ (D+j+1):ℝ)*box (D+j+1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range k, M*(1/((D+j+1:ℕ):ℝ)^2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul,mul_one_div]
        exact (mul_le_of_le_one_left (abs_nonneg _) (mu_bound _)).trans (big j hj)
      _ ≤ _ := by
        rw [←Finset.mul_sum,div_eq_mul_inv M]
        apply mul_le_mul_of_nonneg_left _ hM
        simpa only [one_div] using (inverse_square_tail D k hD).trans (sub_le_self _ (by positivity))
  have split : positiveSum (D+k) (fun d => (μ d:ℝ)*box d)-M*z*positiveSum D muTerm =
      (positiveSum D (fun d => (μ d:ℝ)*box d)-M*z*positiveSum D muTerm)+
      ∑ j ∈ range k, (μ (D+j+1):ℝ)*box (D+j+1) := by
    unfold positiveSum
    rw [sum_range_add]
    ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add old last)


end FareyGapResearch

-- SizeSeries
namespace FareyGapResearch

open Finset ArithmeticFunction FareyGrid
open scoped ArithmeticFunction.Moebius

private theorem floor_sq_upper (n d : ℕ) (hd : 0<d) :
    ((n/d:ℕ):ℝ)^2 ≤ (n:ℝ)^2/(d:ℝ)^2 := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have lower : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := (le_div_iff₀ dp).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  rw [←div_pow]
  gcongr

private theorem square_real (n : ℕ) :
    ((hyperbola n (n^2)).card:ℝ)=positiveSum n (fun d => (μ d:ℝ)*((n/d:ℕ):ℝ)^2) := by
  rw [←sum_Icc_positive]
  have integral := congrArg (fun z : ℤ => (z:ℝ)) (square_moebius_sum n)
  push_cast at integral
  exact integral

private theorem hyperbola_real (n t : ℕ) :
    ((hyperbola n t).card:ℝ)=positiveSum n (fun d => (μ d:ℝ)*((scaledBox n t d).card:ℝ)) := by
  rw [←sum_Icc_positive]
  exact_mod_cast hyperbola_expansion n t

private theorem positive_harmonic (n : ℕ) (c : ℝ) :
    positiveSum n (fun d => c/(d:ℝ)) = c*FareyGrid.harmonic n := by
  simp only [positiveSum,FareyGrid.harmonic,Finset.mul_sum,Nat.cast_add,Nat.cast_one,mul_one_div]

private theorem scaled_le_square (n t d : ℕ) (hd : 0<d) :
    |((scaledBox n t d).card:ℝ)| ≤ (n:ℝ)^2/(d:ℝ)^2 := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have cardBound := Finset.card_le_card (Finset.filter_subset
    (fun z : ℕ × ℕ => d^2*(z.1*z.2)≤t) ((Icc 1 (n/d)) ×ˢ Icc 1 (n/d)))
  have num : (scaledBox n t d).card ≤ (n/d)^2 := by
    simpa [scaledBox,Nat.card_Icc,pow_two] using cardBound
  have real : ((scaledBox n t d).card:ℝ)≤((n/d:ℕ):ℝ)^2 := by exact_mod_cast num
  exact real.trans (floor_sq_upper n d hd)

theorem square_truncation (n D : ℕ) (hd : 0<D) (fit : D≤n) :
    |((hyperbola n (n^2)).card:ℝ)-(n:ℝ)^2*positiveSum D muTerm| ≤
      2*(n:ℝ)*FareyGrid.harmonic D+(n:ℝ)^2/D := by
  let box (d : ℕ) := ((n/d:ℕ):ℝ)^2
  have small (j : ℕ) (_ : j∈range D) :
      |box (j+1)-(n:ℝ)^2*1/((j+1:ℕ):ℝ)^2|≤2*(n:ℝ)/((j+1:ℕ):ℝ) := by
    simpa only [box,mul_one,div_pow] using floor_square_error n (j+1) (Nat.succ_pos j)
  have big (j : ℕ) (_ : j∈range (n-D)) :
      |box (D+j+1)|≤(n:ℝ)^2/((D+j+1:ℕ):ℝ)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact floor_sq_upper n _ (by omega)
  have est := weighted_region_bound D (n-D) hd ((n:ℝ)^2) 1 (sq_nonneg _) box
    (fun d => 2*(n:ℝ)/d) small big
  rw [Nat.add_sub_of_le fit,mul_one,positive_harmonic] at est
  rw [square_real]
  exact est

theorem hyperbola_truncation (n D k A B : ℕ) (hD : 0<D) (fit : D≤n)
    (hk : 0<k) (hB : 0<B) :
    |((hyperbola n (A*n^2/B)).card:ℝ) -
      (n:ℝ)^2*(((raster k A B).card:ℝ)/(k:ℝ)^2)*positiveSum D muTerm| ≤
      2*(n:ℝ)*FareyGrid.harmonic D+4*(n:ℝ)^2/k+(n:ℝ)^2/D := by
  let z : ℝ := ((raster k A B).card:ℝ)/(k:ℝ)^2
  let box (d : ℕ) : ℝ := (scaledBox n (A*n^2/B) d).card
  let cost (d : ℕ) : ℝ := 2*(n:ℝ)/d+2*(n:ℝ)^2/((k:ℝ)*(d:ℝ)^2)
  have small (j : ℕ) (_ : j∈range D) :
      |box (j+1)-(n:ℝ)^2*z/((j+1:ℕ):ℝ)^2|≤cost (j+1) := by
    have raw := raster_error n (j+1) k A B (hD.trans_le fit) (Nat.succ_pos j) hk
    rw [sampled_box_count _ _ _ _ hB] at raw
    have e : (n:ℝ)^2*z/((j+1:ℕ):ℝ)^2 =
        (n:ℝ)^2*(raster k A B).card/((k:ℝ)^2*((j+1:ℕ):ℝ)^2) := by dsimp [z]; ring
    rw [e]
    exact raw
  have big (j : ℕ) (_ : j∈range (n-D)) :
      |box (D+j+1)|≤(n:ℝ)^2/((D+j+1:ℕ):ℝ)^2 := scaled_le_square _ _ _ (by omega)
  have est := weighted_region_bound D (n-D) hD ((n:ℝ)^2) z (sq_nonneg _) box cost small big
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have normCost : positiveSum D cost =
      positiveSum D (fun d => 2*(n:ℝ)/d) + (2*(n:ℝ)^2/k)*positiveSum D (fun d => 1/(d:ℝ)^2) := by
    simp only [positiveSum,cost,sum_add_distrib,mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have err := mul_le_mul_of_nonneg_left (sum_inverse_square D) (by positivity : 0≤2*(n:ℝ)^2/k)
  rw [Nat.add_sub_of_le fit,normCost,positive_harmonic] at est
  rw [hyperbola_real]
  change |positiveSum n (fun d => (μ d:ℝ)*box d)-(n:ℝ)^2*z*positiveSum D muTerm| ≤ _
  apply est.trans
  have scale : 2*(n:ℝ)^2/k*2 = 4*(n:ℝ)^2/k := by ring
  rw [scale] at err
  linarith only [err]


end FareyGapResearch

-- SizeTail
namespace FareyGapResearch

open Finset FareyGrid OMA.S_oeis_a262669

private theorem hyperbola_mono (n : ℕ) {a b : ℕ} (h : a≤b) :
    (hyperbola n a).card ≤ (hyperbola n b).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨sq,cop,prod⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨sq,cop,prod.trans h⟩

private theorem density_at_cutoff :
    (607895:ℝ)/1000000 ≤ positiveSum 32768 muTerm ∧
    positiveSum 32768 muTerm ≤ 607960/1000000 := by
  have d := positive_density_error 32768 (by decide)
  have lower := (abs_le.mp d).1
  have upper := (abs_le.mp d).2
  obtain ⟨amin,amax⟩ := density_decimal
  norm_num only [Nat.cast_ofNat] at lower upper
  constructor <;> linarith

private theorem harmonic_at_cutoff : FareyGrid.harmonic 32768 ≤ 16 := by
  have h := harmonic_power_two 15
  norm_num at h
  exact h

/-- The uniform bounds used both by the long-gap monotonicity argument and
by the second inequality. The variable M is the full primitive-square count. -/
theorem square_decimal (n : ℕ) (hn : 500000≤n) :
    (607800:ℝ)/1000000*(n:ℝ)^2 ≤ (hyperbola n (n^2)).card ∧
    ((hyperbola n (n^2)).card:ℝ) ≤ (608055:ℝ)/1000000*(n:ℝ)^2 := by
  let x := (n:ℝ)^2
  let w := positiveSum 32768 muTerm
  let p : ℝ := (hyperbola n (n^2)).card
  have nb : (500000:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)≤n := Nat.cast_nonneg _
  have pos : 0 ≤ x := sq_nonneg _
  have xq : 500000*(n:ℝ)≤x := by
    dsimp [x]
    nlinarith only [mul_nonneg np (sub_nonneg.mpr nb)]
  have h := square_truncation n 32768 (by decide) (by omega)
  change |p-x*w| ≤ 2*(n:ℝ)*FareyGrid.harmonic 32768+x/32768 at h
  obtain ⟨a,b⟩ := abs_le.mp h
  have wl := mul_le_mul_of_nonneg_left density_at_cutoff.1 pos
  have wu := mul_le_mul_of_nonneg_left density_at_cutoff.2 pos
  change x*(607895/1000000) ≤ x*w at wl
  change x*w ≤ x*(607960/1000000) at wu
  have harm := mul_le_mul_of_nonneg_left harmonic_at_cutoff (by positivity : (0:ℝ)≤2*n)
  change 607800/1000000*x ≤ p ∧ p ≤ 608055/1000000*x
  constructor <;> linarith

/-- A rational-grid formalization of the large-order part of the second
conjecture, following the primitive-box criterion in the earlier manuscript. -/
theorem registered_size_from_500000 (n : ℕ) (hn : 500000≤n) : 2*a n+e n≤c n := by
  let x := (n:ℝ)^2
  let w := positiveSum 32768 muTerm
  let p : ℝ := (hyperbola n (n^2)).card
  let s : ℝ := (hyperbola n (3041*n^2/10000)).card
  let z : ℝ := 2860833205/(65536:ℝ)^2
  have nb : (500000:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)≤n := Nat.cast_nonneg _
  have xp : 0 ≤ x := sq_nonneg _
  have xq : 500000*(n:ℝ)≤x := by
    dsimp [x]
    nlinarith only [mul_nonneg np (sub_nonneg.mpr nb)]
  have identity : p+1=2*(total n:ℝ) := by dsimp [p]; exact_mod_cast primitive_square_count (n:=n) (by omega)
  obtain ⟨pl,ph⟩ := square_decimal n hn
  change 607800/1000000*x ≤ p at pl
  change p ≤ 608055/1000000*x at ph
  have diagonal : n^2≤4*total n := by
    have real : (n:ℝ)^2≤4*(total n:ℝ) := by change x≤_; linarith
    exact_mod_cast real
  have cap : total n≤3041*n^2/10000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000)).mpr
    have real : (total n:ℝ)*10000≤3041*(n:ℝ)^2 := by change _≤3041*x; linarith
    exact_mod_cast real
  have area := hyperbola_truncation n 32768 65536 3041 10000 (by decide) (by omega) (by decide) (by decide)
  rw [reference_grid] at area
  change |s-x*z*w| ≤ 2*(n:ℝ)*FareyGrid.harmonic 32768+4*x/65536+x/32768 at area
  have ub := (abs_le.mp area).2
  have zn : 0 ≤ z := by norm_num [z]
  have bound := mul_le_mul_of_nonneg_left density_at_cutoff.2 (mul_nonneg xp zn)
  change x*z*w ≤ x*z*(607960/1000000) at bound
  have harm := mul_le_mul_of_nonneg_left harmonic_at_cutoff (by positivity : (0:ℝ)≤2*n)
  have sh : s≤405112/1000000*x := by
    dsimp [z] at bound ub
    linarith only [ub,bound,harm,xq,xp]
  have num : 3*(hyperbola n (3041*n^2/10000)).card+3≤4*total n := by
    have real : 3*s+3 ≤ 4*(total n:ℝ) := by linarith
    dsimp [s] at real
    exact_mod_cast real
  have mono := hyperbola_mono n cap
  apply registered_size_of_hyperbola n (by omega) diagonal
  omega


end FareyGapResearch

#print axioms FareyGapResearch.registered_counts

#print axioms FareyGapResearch.update_count

#print axioms FareyGapResearch.strict_of_half_count

#print axioms FareyGrid.reference_grid

#print axioms FareyGapResearch.registered_size_from_500000
