import OMAStatements.S_mo_447880
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Order.Lemmas

namespace OMA.PartialMultiplicity

noncomputable def seedDiff (p : ℝ) : ℝ :=
  3 + 2 ^ p - 8 * 3 ^ p + 5 * 4 ^ p + 7 ^ p - 8 ^ p

noncomputable def tilt (l a c t : ℝ) : ℝ :=
  3 * Real.exp (3*l*t) + 2 * Real.exp (2*l*t) + 20 * Real.exp (l*t) +
    7 * Real.exp (c*t) - 24 * Real.exp (a*t) - 8

noncomputable def tiltSlope (l a c t : ℝ) : ℝ :=
  9*l * Real.exp (3*l*t) + 4*l * Real.exp (2*l*t) + 20*l * Real.exp (l*t) +
    7*c * Real.exp (c*t) - 24*a * Real.exp (a*t)

theorem hasDerivAt_tilt (l a c t : ℝ) : HasDerivAt (tilt l a c) (tiltSlope l a c t) t := by
  have h (b : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (b*x)) (Real.exp (b*t)*b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).exp
  unfold tilt tiltSlope
  convert ((((((h (3*l)).const_mul 3).add ((h (2*l)).const_mul 2)).add
    ((h l).const_mul 20)).add ((h c).const_mul 7)).sub ((h a).const_mul 24)).sub_const 8 using 1 <;>
    first | rfl | ring

theorem tiltSlope_pos {l a c t : ℝ} (hl : 0 < l) (hc : 0 < c)
    (ha' : a < 3*l/2) (hc' : c < l/2) (hconst : 0 < 33*l + 7*c - 24*a)
    (ht : 0 ≤ t) : 0 < tiltSlope l a c t := by
  have hs : 33*l + 7*c < 73*l/2 := by linarith
  have hprod := mul_lt_mul_of_pos_right ha' (show 0 < 33*l + 7*c by positivity)
  have hprod' := mul_lt_mul_of_pos_left hs (show 0 < 3*l/2 by positivity)
  have hlin : 0 < 55*l^2 + 7*c^2 - a*(33*l + 7*c) := by
    nlinarith [sq_pos_of_pos hl, sq_nonneg c]
  have bound (u v : ℝ) (hu : 0 ≤ u) : u * (1 + (v-a)*t) ≤ u * Real.exp ((v-a)*t) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((v-a)*t)]) hu
  have b₁ := bound (9*l) (3*l) (by positivity)
  have b₂ := bound (4*l) (2*l) (by positivity)
  have b₃ := bound (20*l) l (by positivity)
  have b₄ := bound (7*c) c (by positivity)
  have hscaled : 0 < 9*l * Real.exp ((3*l-a)*t) + 4*l * Real.exp ((2*l-a)*t) +
      20*l * Real.exp ((l-a)*t) + 7*c * Real.exp ((c-a)*t) - 24*a := by
    nlinarith only [b₁, b₂, b₃, b₄, hconst, mul_nonneg ht hlin.le]
  have hshift (v : ℝ) : Real.exp ((v-a)*t) = Real.exp (v*t) / Real.exp (a*t) := by
    rw [sub_mul, Real.exp_sub]
  unfold tiltSlope
  apply sub_pos.mpr
  apply (lt_div_iff₀ (Real.exp_pos (a*t))).mp
  simpa only [hshift, ← mul_div_assoc, ← add_div, sub_pos] using hscaled

theorem seedDiff_pos {p : ℝ} (hp : p < 1) : 0 < seedDiff p := by
  let l := Real.log 2
  let a := Real.log (8/3)
  let c := Real.log (8/7)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have log8 : Real.log 8 = 3*l := by
    have h := Real.log_pow (2 : ℝ) 3
    norm_num [l] at h ⊢
    exact h
  have log4 : Real.log 4 = 2*l := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num [l] at h ⊢
    exact h
  have ha' : a < 3*l/2 := by
    have h := Real.log_lt_log (by norm_num : 0 < (8/3 : ℝ)^2)
      (by norm_num : (8/3 : ℝ)^2 < 2^3)
    rw [Real.log_pow, Real.log_pow] at h
    dsimp [a, l]
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have hc' : c < l/2 := by
    have h := Real.log_lt_log (by norm_num : 0 < (8/7 : ℝ)^2)
      (by norm_num : (8/7 : ℝ)^2 < 2)
    rw [Real.log_pow] at h
    dsimp [c, l]
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have hsum : 0 < 33*l + 7*c - 24*a := by
    have h := Real.log_lt_log (by positivity : 0 < (2 : ℝ)^18 * 7^7)
      (by norm_num : (2 : ℝ)^18 * 7^7 < 3^24)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    dsimp [a, c]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num), log8]
    dsimp [l] at *
    linarith
  have mono : StrictMonoOn (tilt l a c) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    · exact fun x _ => (hasDerivAt_tilt l a c x).continuousAt.continuousWithinAt
    · intro x hx
      rw [(hasDerivAt_tilt l a c x).deriv]
      exact tiltSlope_pos hl hc ha' hc' hsum (interior_subset hx)
  let t := 1-p
  have ht : 0 < t := sub_pos.mpr hp
  have htilt := mono (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr ht.le) ht
  have hz : tilt l a c 0 = 0 := by norm_num [tilt]
  rw [hz] at htilt
  have pair (u : ℝ) (hu : 0 < u) : (8:ℝ)^t * u^(1-t) = u*(8/u)^t := by
    rw [Real.rpow_sub hu, Real.rpow_one, Real.div_rpow (by norm_num) hu.le]
    ring
  have htId : (8:ℝ)^t * seedDiff (1-t) = tilt l a c t := by
    unfold seedDiff
    calc
      _ = 3* (8:ℝ)^t + (8:ℝ)^t*2^(1-t) - 8*((8:ℝ)^t*3^(1-t)) +
          5*((8:ℝ)^t*4^(1-t)) + (8:ℝ)^t*7^(1-t) - (8:ℝ)^t*8^(1-t) := by ring
      _ = _ := by
        rw [pair 2 (by norm_num), pair 3 (by norm_num), pair 4 (by norm_num),
          pair 7 (by norm_num), pair 8 (by norm_num)]
        norm_num only [show (8:ℝ)/2 = 4 by norm_num, show (8:ℝ)/4 = 2 by norm_num,
          show (8:ℝ)/8 = 1 by norm_num, Real.one_rpow]
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<8),
          Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),
          Real.rpow_def_of_pos (by norm_num : (0:ℝ)<8/3),
          Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
          Real.rpow_def_of_pos (by norm_num : (0:ℝ)<8/7), log8, log4]
        dsimp [tilt, a, c, l]
        ring
  rw [← htId, show 1-t = p by dsimp [t]; ring] at htilt
  exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos (by norm_num) t)).mp htilt

end OMA.PartialMultiplicity

open scoped BigOperators

namespace OMA.PartialMultiplicity

def fiberCount {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (y : β) : ℕ :=
  (s.filter (fun x => f x = y)).card

noncomputable def countWeight (p : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ)^p

noncomputable def law {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (p : ℝ) (w : β → ℝ) : ℝ := ∑ y ∈ s.image f, countWeight p (fiberCount s f y) * w y

theorem countWeight_nonneg (p : ℝ) (n : ℕ) : 0 ≤ countWeight p n := by
  unfold countWeight
  split <;> positivity

theorem countWeight_mul (p : ℝ) (m n : ℕ) : countWeight p (m*n) = countWeight p m * countWeight p n := by
  by_cases hm : m = 0
  · simp [hm, countWeight]
  by_cases hn : n = 0
  · simp [hn, countWeight]
  simp [countWeight, hm, hn, Nat.cast_mul, Real.mul_rpow]

theorem fiberCount_pos {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → β} {y : β} :
    0 < fiberCount s f y ↔ y ∈ s.image f := by
  simp [fiberCount, Finset.card_pos, Finset.Nonempty, Finset.mem_image]

theorem law_sum_over {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (p : ℝ)
    (w : β → ℝ) {t : Finset β} (ht : s.image f ⊆ t) :
    law s f p w = ∑ y ∈ t, countWeight p (fiberCount s f y) * w y := by
  apply Finset.sum_subset ht
  intro y _ hy
  have hz : fiberCount s f y = 0 := Nat.eq_zero_of_not_pos (fun h => hy (fiberCount_pos.mp h))
  simp [hz, countWeight]

theorem law_add {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (p : ℝ)
    (v w : β → ℝ) : law s f p (fun y => v y + w y) = law s f p v + law s f p w := by
  simp [law, mul_add, Finset.sum_add_distrib]

theorem law_mono {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (p : ℝ)
    {v w : β → ℝ} (h : ∀ y ∈ s.image f, v y ≤ w y) : law s f p v ≤ law s f p w := by
  exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (countWeight_nonneg _ _)

theorem fiberCount_product {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (s : Finset α) (t : Finset β) (f : α → γ) (g : β → δ) (x : γ) (y : δ) :
    fiberCount (s ×ˢ t) (fun z => (f z.1, g z.2)) (x,y) = fiberCount s f x * fiberCount t g y := by
  have h : (s ×ˢ t).filter (fun z => (f z.1, g z.2) = (x,y)) =
      s.filter (fun a => f a = x) ×ˢ t.filter (fun b => g b = y) := by
    ext ⟨i,j⟩
    simp [and_assoc, and_left_comm, and_comm]
  simp only [fiberCount, h, Finset.card_product]

theorem law_product {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (s : Finset α) (t : Finset β) (f : α → γ) (g : β → δ) (p : ℝ) (v : γ → ℝ) (w : δ → ℝ) :
    law (s ×ˢ t) (fun z => (f z.1, g z.2)) p (fun z => v z.1 * w z.2) =
      law s f p v * law t g p w := by
  have h : (s ×ˢ t).image (fun z => (f z.1, g z.2)) = s.image f ×ˢ t.image g := by
    ext ⟨x,y⟩
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq]
    aesop
  simp only [law, h, Finset.sum_product, fiberCount_product, countWeight_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem fiberCount_post {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : β → γ) (hg : Set.InjOn g (s.image f))
    {y : β} (hy : y ∈ s.image f) : fiberCount s (g ∘ f) (g y) = fiberCount s f y := by
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Function.comp_apply]
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, hg (Finset.mem_image_of_mem _ hx) hy he⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, congrArg g he⟩

theorem law_post {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : β → γ) (hg : Set.InjOn g (s.image f))
    (p : ℝ) (w : γ → ℝ) : law s (g ∘ f) p w = law s f p (w ∘ g) := by
  unfold law
  rw [← Finset.image_image, Finset.sum_image hg]
  exact Finset.sum_congr rfl fun y hy => by rw [fiberCount_post s f g hg hy]; rfl

theorem fiberCount_pre {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (e : α → β) (he : Set.InjOn e s) (f : β → γ) (y : γ) :
    fiberCount (s.image e) f y = fiberCount s (f ∘ e) y := by
  have h : (s.image e).filter (fun b => f b = y) = (s.filter (fun a => f (e a) = y)).image e := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩, hf⟩
      exact ⟨a, ⟨ha,hf⟩, rfl⟩
    · rintro ⟨a, ⟨ha,hf⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,hf⟩
  unfold fiberCount
  rw [h, Finset.card_image_of_injOn (he.mono (Finset.filter_subset _ _))]
  rfl

theorem law_pre {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (e : α → β) (he : Set.InjOn e s) (f : β → γ) (p : ℝ) (w : γ → ℝ) :
    law (s.image e) f p w = law s (f ∘ e) p w := by
  simp only [law, Finset.image_image]
  exact Finset.sum_congr rfl fun y _ => by rw [fiberCount_pre s e he f y]

theorem law_one_exp {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (w : β → ℝ) :
    law s f 1 w = ∑ x ∈ s, w (f x) := by
  have h := Finset.sum_fiberwise_of_maps_to' (s := s) (t := s.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx) w
  calc
    _ = ∑ y ∈ s.image f, ∑ _x ∈ s.filter (fun x => f x = y), w y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hp := (fiberCount_pos.mpr hy).ne'
      rw [countWeight, if_neg hp, Real.rpow_one, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := h

theorem law_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (p : ℝ)
    {w : β → ℝ} (h : ∀ y ∈ s.image f, 0 ≤ w y) : 0 ≤ law s f p w := by
  exact Finset.sum_nonneg fun y hy => mul_nonneg (countWeight_nonneg _ _) (h y hy)

theorem law_pos {α β : Type*} [DecidableEq β] {s : Finset α} (hs : s.Nonempty) (f : α → β) (p : ℝ)
    {w : β → ℝ} (h : ∀ y ∈ s.image f, 0 < w y) : 0 < law s f p w := by
  apply Finset.sum_pos _ (hs.image f)
  intro y hy
  apply mul_pos _ (h y hy)
  have hpos := fiberCount_pos.mpr hy
  simp only [countWeight, if_neg hpos.ne']
  exact Real.rpow_pos_of_pos (by exact_mod_cast hpos) p

end OMA.PartialMultiplicity

namespace OMA.PartialMultiplicity

def pack (m : ℤ) (x : ℤ × ℤ) : ℤ := x.1 + m*x.2

theorem pack_add (m : ℤ) (x y : ℤ × ℤ) : pack m (x+y) = pack m x + pack m y := by
  simp [pack, mul_add]
  ring

theorem pack_sub (m : ℤ) (x y : ℤ × ℤ) : pack m (x-y) = pack m x - pack m y := by
  simp [pack, mul_sub]
  ring

theorem pack_nonneg {m : ℤ} (hm : 0 ≤ m) {x : ℤ × ℤ} (h₁ : 0 ≤ x.1) (h₂ : 0 ≤ x.2) :
    0 ≤ pack m x := add_nonneg h₁ (mul_nonneg hm h₂)

theorem pack_pos {m : ℤ} (hm : 0 < m) {x : ℤ × ℤ} (h₁ : 0 ≤ x.1) (h₂ : 0 ≤ x.2)
    (hne : 0 < x.1 ∨ 0 < x.2) : 0 < pack m x := by
  rcases hne with h | h
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hm.le h₂)
  · exact add_pos_of_nonneg_of_pos h₁ (mul_pos hm h)

theorem exists_pack (v : Finset (ℤ × ℤ)) : ∃ m : ℤ, 0 < m ∧ Set.InjOn (pack m) v ∧
    ∀ x ∈ v, x.2 < 0 → pack m x < 0 := by
  let r : ℕ := v.sup fun x => x.1.natAbs
  let m : ℤ := 2*(r : ℤ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have bounds {x : ℤ × ℤ} (hx : x ∈ v) : -(r : ℤ) ≤ x.1 ∧ x.1 ≤ (r : ℤ) := by
    have hh : x.1.natAbs ≤ r := Finset.le_sup (f := fun z : ℤ × ℤ => z.1.natAbs) hx
    have hz : |x.1| ≤ (r : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact abs_le.mp hz
  have lt_of_height {x y : ℤ × ℤ} (hx : x ∈ v) (hy : y ∈ v) (hxy : x.2 < y.2) :
      pack m x < pack m y := by
    have hstep := mul_le_mul_of_nonneg_left (show x.2 + 1 ≤ y.2 by omega) hm.le
    have hxb := (bounds hx).2
    have hyb := (bounds hy).1
    change x.1 + m*x.2 < y.1 + m*y.2
    dsimp [m] at hstep ⊢
    nlinarith
  refine ⟨m, hm, ?_, ?_⟩
  · intro x hx y hy he
    have he₂ : x.2 = y.2 := by
      rcases lt_trichotomy x.2 y.2 with h | h | h
      · exact False.elim ((lt_of_height hx hy h).ne he)
      · exact h
      · exact False.elim ((lt_of_height hy hx h).ne he.symm)
    apply Prod.ext _ he₂
    simpa [pack, he₂] using he
  · intro x hx hneg
    have hh := mul_le_mul_of_nonneg_left (show x.2 ≤ -1 by omega) hm.le
    have hb := (bounds hx).2
    change x.1 + m*x.2 < 0
    dsimp [m] at hh ⊢
    nlinarith

end OMA.PartialMultiplicity

open scoped BigOperators

namespace OMA.PartialMultiplicity

def prodMap {α β γ δ : Type*} (f : α → γ) (g : β → δ) (z : α × β) : γ × δ := (f z.1, g z.2)

theorem prodMap_image {α β γ δ : Type*} [DecidableEq γ] [DecidableEq δ]
    (s : Finset α) (t : Finset β) (f : α → γ) (g : β → δ) :
    (s ×ˢ t).image (prodMap f g) = s.image f ×ˢ t.image g := by
  ext ⟨x,y⟩
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists, prodMap, Prod.mk.injEq]
  aesop

theorem prodMap_injOn {α β γ δ : Type*} {s : Finset α} {t : Finset β} {f : α → γ} {g : β → δ}
    (hf : Set.InjOn f s) (hg : Set.InjOn g t) : Set.InjOn (prodMap f g) (s ×ˢ t : Finset _) := by
  intro x hx y hy he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Prod.ext (hf (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1 h₁)
    (hg (Finset.mem_product.mp hx).2 (Finset.mem_product.mp hy).2 h₂)

def pairSet {α : Type*} (s : Finset α) := s ×ˢ s
def tripleSet {α : Type*} (s : Finset α) := s ×ˢ (s ×ˢ s)

def pairValues {α : Type*} [DecidableEq α] (s : Finset α) (op : α → α → α) :=
  (pairSet s).image fun z => op z.1 z.2

def tripleValue {α : Type*} [AddCommGroup α] (t : α × (α × α)) : α := t.1 + t.2.1 - t.2.2

def tripleValues {α : Type*} [DecidableEq α] [AddCommGroup α] (s : Finset α) :=
  (tripleSet s).image tripleValue

noncomputable def pairMass {α : Type*} [DecidableEq α] (s : Finset α) (op : α → α → α) (p : ℝ) :=
  law (pairSet s) (fun z => op z.1 z.2) p (fun _ => 1)

noncomputable def tripleMass {α : Type*} [DecidableEq α] [AddCommGroup α] (s : Finset α) (p : ℝ)
    (w : α → ℝ) := law (tripleSet s) tripleValue p w

theorem pairMass_map {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (op : α → α → α) (op' : β → β → β) (e : α → β) (p : ℝ)
    (he : Set.InjOn e s) (hv : Set.InjOn e (pairValues s op))
    (hop : ∀ x y, op' (e x) (e y) = e (op x y)) :
    pairMass (s.image e) op' p = pairMass s op p := by
  unfold pairMass pairSet
  rw [← prodMap_image, law_pre _ _ (prodMap_injOn he he)]
  have h : ((fun z : β × β => op' z.1 z.2) ∘ prodMap e e) = e ∘ (fun z : α × α => op z.1 z.2) := by
    funext z
    exact hop _ _
  rw [h]
  exact law_post (pairSet s) (fun z => op z.1 z.2) e hv p (fun _ => 1)

theorem tripleMass_map {α β : Type*} [DecidableEq α] [DecidableEq β] [AddCommGroup α]
    [AddCommGroup β] (s : Finset α) (e : α → β) (p : ℝ) (w : β → ℝ) (he : Set.InjOn e s)
    (hv : Set.InjOn e (tripleValues s)) (hop : ∀ x y z, e x + e y - e z = e (x+y-z)) :
    tripleMass (s.image e) p w = tripleMass s p (w ∘ e) := by
  unfold tripleMass tripleSet
  rw [← prodMap_image, ← prodMap_image, law_pre _ _ (prodMap_injOn he (prodMap_injOn he he))]
  have h : (tripleValue ∘ prodMap e (prodMap e e)) = e ∘ tripleValue := by
    funext z
    exact hop _ _ _
  rw [h]
  exact law_post (tripleSet s) tripleValue e hv p w

def shufflePair {α β : Type*} (z : (α × α) × (β × β)) : (α × β) × (α × β) :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

def shuffleTriple {α β : Type*} (z : (α × (α × α)) × (β × (β × β))) :
    (α × β) × ((α × β) × (α × β)) :=
  ((z.1.1,z.2.1),((z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2)))

theorem pairMass_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → α → α) (g : β → β → β) (p : ℝ) :
    pairMass (s ×ˢ t) (fun x y => (f x.1 y.1, g x.2 y.2)) p = pairMass s f p * pairMass t g p := by
  have h : (pairSet s ×ˢ pairSet t).image shufflePair = pairSet (s ×ˢ t) := by
    ext ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp only [pairSet, Finset.mem_image, Prod.exists, Finset.mem_product, shufflePair, Prod.mk.injEq]
    aesop
  have hi : Function.Injective (shufflePair (α := α) (β := β)) := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩ he
    simp only [shufflePair, Prod.mk.injEq] at he ⊢
    tauto
  unfold pairMass
  rw [← h, law_pre _ _ hi.injOn]
  simpa only [one_mul, Function.comp_def, shufflePair] using law_product (pairSet s) (pairSet t) (fun z => f z.1 z.2)
    (fun z => g z.1 z.2) p (fun _ => 1) (fun _ => 1)

theorem tripleMass_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommGroup α] [AddCommGroup β] (s : Finset α) (t : Finset β) (p : ℝ) (v : α → ℝ) (w : β → ℝ) :
    tripleMass (s ×ˢ t) p (fun z => v z.1 * w z.2) = tripleMass s p v * tripleMass t p w := by
  have h : (tripleSet s ×ˢ tripleSet t).image shuffleTriple = tripleSet (s ×ˢ t) := by
    ext ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩
    simp only [tripleSet, Finset.mem_image, Prod.exists, Finset.mem_product, shuffleTriple, Prod.mk.injEq]
    aesop
  have hi : Function.Injective (shuffleTriple (α := α) (β := β)) := by
    rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ ⟨⟨g,h,i⟩,⟨j,k,l⟩⟩ he
    simp only [shuffleTriple, Prod.mk.injEq] at he ⊢
    tauto
  unfold tripleMass
  rw [← h, law_pre _ _ hi.injOn]
  exact law_product (tripleSet s) (tripleSet t) tripleValue tripleValue p v w

end OMA.PartialMultiplicity

open scoped BigOperators

namespace OMA.PartialMultiplicity

def seedSet : Finset ℤ := {1,3,4,5,8,12,13,15}
def padSet : Finset ℤ := {1,2}

def addPair (z : ℤ × ℤ) : ℤ := z.1 + z.2
def subPair (z : ℤ × ℤ) : ℤ := z.1 - z.2

def hist {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (n : ℕ) : ℕ :=
  ((s.image f).filter (fun y => fiberCount s f y = n)).card

theorem group_counts {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (p : ℝ)
    (ks : Finset ℕ) (h : ∀ y ∈ s.image f, fiberCount s f y ∈ ks) :
    law s f p (fun _ => 1) = ∑ k ∈ ks, (hist s f k : ℝ) * countWeight p k := by
  have hg := Finset.sum_fiberwise_of_maps_to' (s := s.image f) (t := ks) h (countWeight p)
  simpa [law, hist, nsmul_eq_mul] using hg.symm

def keys : Finset ℕ := {1,2,3,4,7,8}

theorem seed_gap (p : ℝ) : pairMass seedSet (·+·) p - pairMass seedSet (·-·) p = seedDiff p := by
  let d := pairSet seedSet
  let row := fun k => (hist d addPair k, hist d subPair k)
  have rows : [row 1, row 2, row 3, row 4, row 7, row 8] =
      [(5,2),(13,12),(2,10),(5,0),(1,0),(0,1)] := by decide +kernel
  simp only [row, List.cons.injEq, Prod.mk.injEq, and_true] at rows
  obtain ⟨⟨p₁,m₁⟩,⟨p₂,m₂⟩,⟨p₃,m₃⟩,⟨p₄,m₄⟩,⟨p₇,m₇⟩,p₈,m₈⟩ := rows
  have kp : ∀ y ∈ d.image addPair, fiberCount d addPair y ∈ keys := by decide +kernel
  have km : ∀ y ∈ d.image subPair, fiberCount d subPair y ∈ keys := by decide +kernel
  change law d addPair p _ - law d subPair p _ = _
  rw [group_counts d addPair p keys kp, group_counts d subPair p keys km]
  norm_num [keys, p₁,m₁,p₂,m₂,p₃,m₃,p₄,m₄,p₇,m₇,p₈,m₈,countWeight,seedDiff]
  ring

theorem pad_masses (p : ℝ) : pairMass padSet (·+·) p = 2+2^p ∧ pairMass padSet (·-·) p = 2+2^p := by
  let d := pairSet padSet
  have boundP : ∀ y ∈ d.image addPair, fiberCount d addPair y ∈ ({1,2} : Finset ℕ) := by decide +kernel
  have boundM : ∀ y ∈ d.image subPair, fiberCount d subPair y ∈ ({1,2} : Finset ℕ) := by decide +kernel
  have hp1 : hist d addPair 1 = 2 := by decide +kernel
  have hp2 : hist d addPair 2 = 1 := by decide +kernel
  have hm1 : hist d subPair 1 = 2 := by decide +kernel
  have hm2 : hist d subPair 2 = 1 := by decide +kernel
  change law d addPair p _ = _ ∧ law d subPair p _ = _
  rw [group_counts d addPair p _ boundP, group_counts d subPair p _ boundM]
  norm_num [hp1,hp2,hm1,hm2,countWeight]

end OMA.PartialMultiplicity

namespace OMA.PartialMultiplicity

def PositiveInts (s : Finset ℤ) : Prop := s.Nonempty ∧ ∀ x ∈ s, 0 < x
noncomputable abbrev plusMass (s : Finset ℤ) (p : ℝ) := pairMass s (·+·) p
noncomputable abbrev diffMass (s : Finset ℤ) (p : ℝ) := pairMass s (·-·) p

theorem pairMass_pos {s : Finset ℤ} (hs : s.Nonempty) (op : ℤ → ℤ → ℤ) (p : ℝ) :
    0 < pairMass s op p :=
  law_pos (hs.product hs) _ p (fun _ _ => zero_lt_one)

theorem pairMass_singleton (x : ℤ) (op : ℤ → ℤ → ℤ) (p : ℝ) : pairMass {x} op p = 1 := by
  simp [pairMass, pairSet, law, countWeight, fiberCount, Finset.filter_singleton]

theorem realize_pair_product {s t : Finset ℤ} (hs : PositiveInts s) (ht : PositiveInts t) (p : ℝ) :
    ∃ b : Finset ℤ, PositiveInts b ∧ (b.card : ℝ) = (s.card : ℝ)*t.card ∧
      plusMass b p = plusMass s p * plusMass t p ∧ diffMass b p = diffMass s p * diffMass t p := by
  let u := s ×ˢ t
  let v := u ∪ (pairValues u (·+·) ∪ pairValues u (·-·))
  obtain ⟨m,hm,hi,_⟩ := exists_pack v
  have hu : Set.InjOn (pack m) u := hi.mono (fun _ hx => Finset.mem_union_left _ hx)
  have ha : Set.InjOn (pack m) (pairValues u (·+·)) :=
    hi.mono (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))
  have hd : Set.InjOn (pack m) (pairValues u (·-·)) :=
    hi.mono (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  refine ⟨u.image (pack m), ⟨(hs.1.product ht.1).image _,?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    have h₁ := hs.2 v.1 (Finset.mem_product.mp hv).1
    have h₂ := ht.2 v.2 (Finset.mem_product.mp hv).2
    exact pack_pos hm h₁.le h₂.le (Or.inl h₁)
  · rw [Finset.card_image_of_injOn hu]
    simp [u]
  · calc
      _ = pairMass u (·+·) p := pairMass_map u _ _ _ p hu ha (fun x y => (pack_add m x y).symm)
      _ = _ := pairMass_product s t (·+·) (·+·) p
  · calc
      _ = pairMass u (·-·) p := pairMass_map u _ _ _ p hu hd (fun x y => (pack_sub m x y).symm)
      _ = _ := pairMass_product s t (·-·) (·-·) p

theorem realize_pair_power {s : Finset ℤ} (hs : PositiveInts s) (p : ℝ) (n : ℕ) :
    ∃ b : Finset ℤ, PositiveInts b ∧ (b.card : ℝ) = (s.card : ℝ)^n ∧
      plusMass b p = (plusMass s p)^n ∧ diffMass b p = (diffMass s p)^n := by
  induction n with
  | zero =>
    refine ⟨{1}, ?_, ?_, ?_, ?_⟩
    · simp [PositiveInts]
    · simp
    · simpa using pairMass_singleton 1 (·+·) p
    · simpa using pairMass_singleton 1 (·-·) p
  | succ n ih =>
    obtain ⟨b,hb,hcard,hplus,hdiff⟩ := ih
    obtain ⟨a,ha,h₁,h₂,h₃⟩ := realize_pair_product hb hs p
    exact ⟨a,ha,by rw [h₁, hcard, pow_succ], by rw [h₂, hplus, pow_succ],
      by rw [h₃, hdiff, pow_succ]⟩

theorem power_beats (a b k : ℝ) (hb : 0 < b) (hab : b < a) : ∃ n : ℕ, k*b^n < a^n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt k ((one_lt_div hb).mpr hab)
  rw [div_pow] at hn
  exact ⟨n,(lt_div_iff₀ (pow_pos hb n)).mp hn⟩

theorem amplify_seed {s : Finset ℤ} (hs : PositiveInts s) (p C : ℝ) (hC : 0 < C)
    (hgap : diffMass s p < plusMass s p) :
    ∃ b : Finset ℤ, PositiveInts b ∧ C * diffMass b p + C * (b.card : ℝ) < plusMass b p := by
  have hp : 0 < plusMass s p := pairMass_pos hs.1 _ p
  have padpos : PositiveInts padSet := by norm_num [PositiveInts,padSet]
  have padcard : (padSet.card : ℝ) = 2 := by norm_num [padSet]
  let v : ℝ := 2+2^p
  have hv : 2 < v := lt_add_of_pos_right _ (Real.rpow_pos_of_pos (by norm_num) p)
  obtain ⟨k,hk⟩ := power_beats v 2 (s.card / plusMass s p) (by norm_num) hv
  have hk' : (s.card : ℝ)*2^k < plusMass s p*v^k := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp] at hk
    simpa [mul_comm] using hk
  obtain ⟨t,ht,tc,ta,td⟩ := realize_pair_power padpos p k
  have pt : plusMass padSet p = v ∧ diffMass padSet p = v := pad_masses p
  rw [padcard] at tc
  rw [pt.1] at ta
  rw [pt.2] at td
  obtain ⟨u,hu,uc,ua,ud⟩ := realize_pair_product hs ht p
  have vu : 0 < v^k := by
    have hv' : 0 < v := by linarith
    exact pow_pos hv' k
  have udlt : diffMass u p < plusMass u p := by
    rw [ud, ua, ta, td]
    exact mul_lt_mul_of_pos_right hgap vu
  have uclt : (u.card : ℝ) < plusMass u p := by
    rw [uc, ua, ta, tc]
    exact hk'
  let m := max (diffMass u p) (u.card : ℝ)
  have hm : 0 < m := lt_of_lt_of_le (pairMass_pos hu.1 (·-·) p) (le_max_left _ _)
  obtain ⟨j,hj⟩ := power_beats (plusMass u p) m (2*C) hm (max_lt udlt uclt)
  obtain ⟨b,hb,bc,ba,bd⟩ := realize_pair_power hu p j
  refine ⟨b,hb,?_⟩
  rw [bd,bc,ba]
  have h₁ := pow_le_pow_left₀ (pairMass_pos hu.1 (·-·) p).le (le_max_left (diffMass u p) (u.card : ℝ)) j
  have h₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ u.card by positivity) (le_max_right (diffMass u p) (u.card : ℝ)) j
  nlinarith [mul_le_mul_of_nonneg_left h₁ hC.le, mul_le_mul_of_nonneg_left h₂ hC.le]

end OMA.PartialMultiplicity

open scoped BigOperators

namespace OMA.PartialMultiplicity

abbrev Tag := ℤ × ℤ
def low (z : ℤ) : Tag := (0,z)
def tip : Tag := (1,0)
def layer (b : Finset ℤ) : Finset Tag := insert tip (b.image low)

theorem layer_sum {R : Type*} [AddCommMonoid R] (b : Finset ℤ) (f : Tag → R) :
    ∑ x ∈ layer b, f x = f tip + ∑ z ∈ b, f (low z) := by
  have h : tip ∉ b.image low := by simp [tip,low,Finset.mem_image]
  have hi : Function.Injective low := fun _ _ he => congrArg Prod.snd he
  rw [layer,Finset.sum_insert h,Finset.sum_image hi.injOn]

theorem fiber_as_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (y : β) :
    fiberCount s f y = ∑ x ∈ s, if f x = y then 1 else 0 := by
  change (s.filter (fun x => f x = y)).card = _
  calc
    _ = ∑ _x ∈ s.filter (fun x => f x = y), (1:ℕ) := by simp
    _ = _ := Finset.sum_filter _ _

theorem tri_count_sum {α : Type*} [DecidableEq α] [AddCommGroup α] (s : Finset α) (v : α) :
    fiberCount (tripleSet s) tripleValue v =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, if a+b-c=v then 1 else 0 := by
  simp only [fiber_as_sum, tripleSet, Finset.sum_product, tripleValue]
  rfl

theorem pair_count_sum {α : Type*} [DecidableEq α] (s : Finset α) (op : α → α → α) (v : α) :
    fiberCount (pairSet s) (fun z => op z.1 z.2) v =
      ∑ a ∈ s, ∑ b ∈ s, if op a b = v then 1 else 0 := by
  simp only [fiber_as_sum, pairSet, Finset.sum_product]

def triCount (b : Finset ℤ) (h z : ℤ) : ℕ := fiberCount (tripleSet (layer b)) tripleValue (h,z)
def plusCount (b : Finset ℤ) (z : ℤ) : ℕ := fiberCount (pairSet b) (fun v => v.1+v.2) z
def minusCount (b : Finset ℤ) (z : ℤ) : ℕ := fiberCount (pairSet b) (fun v => v.1-v.2) z

theorem triCount_neg_one (b : Finset ℤ) (z : ℤ) : triCount b (-1) z = plusCount b z := by
  unfold triCount plusCount
  rw [tri_count_sum, pair_count_sum b (·+·)]
  simp only [layer_sum]
  norm_num [tip,low,Finset.sum_add_distrib]

theorem triCount_one (b : Finset ℤ) (z : ℤ) :
    triCount b 1 z = 2 * minusCount b z + (if z=0 then 1 else 0) := by
  unfold triCount minusCount
  rw [tri_count_sum, pair_count_sum b (·-·)]
  simp only [layer_sum]
  norm_num [tip,low,Finset.sum_add_distrib,eq_comm, two_mul, add_comm, add_left_comm, add_assoc]

theorem triCount_two (b : Finset ℤ) (z : ℤ) : triCount b 2 z = if -z ∈ b then 1 else 0 := by
  unfold triCount
  rw [tri_count_sum]
  simp only [layer_sum]
  norm_num [tip,low,Finset.sum_add_distrib,neg_eq_iff_eq_neg]

def heights : Finset ℤ := {-1,0,1,2}
def coords (b : Finset ℤ) : Finset ℤ :=
  (tripleValues (layer b)).image Prod.snd ∪
    (pairValues b (·+·) ∪ (pairValues b (·-·) ∪ b.image Neg.neg))

theorem triple_support_layer (b : Finset ℤ) : tripleValues (layer b) ⊆ heights ×ˢ coords b := by
  intro y hy
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)⟩
  obtain ⟨⟨a,c,d⟩,hm,rfl⟩ := Finset.mem_image.mp hy
  have hc := Finset.mem_product.mp hm
  have hd := Finset.mem_product.mp hc.2
  have hv {x : Tag} (hh : x ∈ layer b) : x.1=0 ∨ x.1=1 := by
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact Or.inr rfl
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
      exact Or.inl rfl
  have va : a.1=0 ∨ a.1=1 := hv hc.1
  have vc : c.1=0 ∨ c.1=1 := hv hd.1
  have vd : d.1=0 ∨ d.1=1 := hv hd.2
  rcases va with h₁ | h₁ <;> rcases vc with h₂ | h₂ <;> rcases vd with h₃ | h₃ <;>
    norm_num [heights,tripleValue,h₁,h₂,h₃]

noncomputable def slice (b : Finset ℤ) (p : ℝ) (h : ℤ) : ℝ :=
  ∑ z ∈ coords b, countWeight p (triCount b h z)

theorem layer_law (b : Finset ℤ) (p : ℝ) (f : ℤ → ℝ) :
    tripleMass (layer b) p (fun x => f x.1) = ∑ h ∈ heights, slice b p h * f h := by
  unfold tripleMass
  rw [law_sum_over _ _ _ _ (triple_support_layer b), Finset.sum_product]
  simp only [slice, triCount, Finset.sum_mul]

theorem slice_neg_one (b : Finset ℤ) (p : ℝ) : slice b p (-1) = pairMass b (·+·) p := by
  have h : pairValues b (·+·) ⊆ coords b := fun _ hz =>
    Finset.mem_union_right _ (Finset.mem_union_left _ hz)
  unfold pairMass
  rw [law_sum_over _ _ _ _ h]
  simp only [slice, triCount_neg_one, plusCount, mul_one]

theorem slice_two (b : Finset ℤ) (p : ℝ) : slice b p 2 = (b.card : ℝ) := by
  have h : b.image Neg.neg ⊆ coords b := fun _ hz =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hz))
  have equiv (z : ℤ) : -z ∈ b ↔ z ∈ b.image Neg.neg := by
    constructor
    · intro hz
      exact Finset.mem_image.mpr ⟨-z,hz,neg_neg z⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      simpa using ha
  calc
    _ = ∑ z ∈ coords b, (if z ∈ b.image Neg.neg then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : -z ∈ b <;> simp [triCount_two, countWeight, hz, ← equiv]
    _ = ∑ _z ∈ b.image Neg.neg, (1:ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext z
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hz => h hz)
    _ = _ := by simp [Finset.card_image_of_injective _ (fun _ _ he => neg_inj.mp he)]

theorem countWeight_ratio {m n : ℕ} {p : ℝ} (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 3*m)
    (hp : p ≤ 1) : countWeight p n ≤ 3 * countWeight p m := by
  have hx : (0:ℝ) < m := by exact_mod_cast hm
  have hy : 0 < n := lt_of_lt_of_le hm hmn
  simp only [countWeight, if_neg hm.ne', if_neg hy.ne']
  let u : ℝ := n/m
  have hu : 1 ≤ u := (one_le_div hx).mpr (by exact_mod_cast hmn)
  have hu' : u ≤ 3 := (div_le_iff₀ hx).mpr (by exact_mod_cast hn)
  have hp' : u^p ≤ 3 := (Real.rpow_le_rpow_of_exponent_le hu hp).trans (by simpa using hu')
  have he : u * m = (n:ℝ) := div_mul_cancel₀ _ hx.ne'
  calc
    (n:ℝ)^p = (u*m)^p := by rw [he]
    _ = u^p * (m:ℝ)^p := Real.mul_rpow (by linarith) hx.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hx.le _)

theorem slice_one_le {b : Finset ℤ} (hb : b.Nonempty) {p : ℝ} (hp : p ≤ 1) :
    slice b p 1 ≤ 3*pairMass b (·-·) p := by
  have hsub : pairValues b (·-·) ⊆ coords b := fun _ hz =>
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hz))
  have hm0 : 0 < minusCount b 0 := by
    obtain ⟨x,hx⟩ := hb
    apply fiberCount_pos.mpr
    exact Finset.mem_image.mpr ⟨(x,x),Finset.mem_product.mpr ⟨hx,hx⟩,sub_self x⟩
  unfold pairMass
  rw [law_sum_over _ _ _ _ hsub, Finset.mul_sum]
  unfold slice
  apply Finset.sum_le_sum
  intro z hz
  rw [triCount_one, mul_one]
  change countWeight p (2*minusCount b z + (if z=0 then 1 else 0)) ≤ 3*countWeight p (minusCount b z)
  by_cases hzero : z = 0
  · subst z
    simp only [if_true]
    exact countWeight_ratio hm0 (by omega) (by omega) hp
  · simp only [if_neg hzero,add_zero]
    by_cases hm : minusCount b z = 0
    · simp [hm,countWeight]
    · exact countWeight_ratio (Nat.pos_of_ne_zero hm) (by omega) (by omega) hp

theorem layer_biased {b : Finset ℤ} (hb : b.Nonempty) {p : ℝ} (hp : p ≤ 1)
    (hgap : 6*pairMass b (·-·) p + 6*(b.card:ℝ) < pairMass b (·+·) p) :
    tripleMass (layer b) p (fun x => (2:ℝ)^x.1) < tripleMass (layer b) p (fun _ => 1) := by
  rw [layer_law b p (fun h => (2:ℝ)^h), layer_law b p (fun _ => 1)]
  norm_num [heights, slice_neg_one, slice_two]
  linarith [slice_one_le hb (p := p) hp]

end OMA.PartialMultiplicity

namespace OMA.PartialMultiplicity

def TagPositive (s : Finset (ℤ × ℤ)) : Prop := s.Nonempty ∧
  ∀ v ∈ s, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ (0 < v.1 ∨ 0 < v.2)

noncomputable abbrev totalMass (s : Finset (ℤ × ℤ)) (p : ℝ) := tripleMass s p (fun _ => 1)
noncomputable abbrev tiltedMass (s : Finset (ℤ × ℤ)) (p : ℝ) := tripleMass s p (fun x => (2:ℝ)^x.1)

def joinTags (a b c : ℤ) (z : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  (z.1.1 + z.2.1, pack c (pack a z.1,pack b z.2))

theorem joinTags_signed (a b c : ℤ) (x y z : (ℤ × ℤ) × (ℤ × ℤ)) :
    joinTags a b c x + joinTags a b c y - joinTags a b c z = joinTags a b c (x+y-z) := by
  apply Prod.ext <;> simp [joinTags,pack,mul_add,mul_sub] <;> ring

theorem exists_joinTags (v : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : ∃ a b c : ℤ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ Set.InjOn (joinTags a b c) v := by
  obtain ⟨a,ha,ia,_⟩ := exists_pack (v.image Prod.fst)
  obtain ⟨b,hb,ib,_⟩ := exists_pack (v.image Prod.snd)
  let f := prodMap (pack a) (pack b)
  have hsub : v ⊆ (v.image Prod.fst) ×ˢ (v.image Prod.snd) := fun _ hv =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ hv⟩
  have fi : Set.InjOn f v := (prodMap_injOn ia ib).mono hsub
  obtain ⟨c,hc,ic,_⟩ := exists_pack (v.image f)
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  intro x hx y hy he
  apply fi hx hy
  apply ic (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy)
  exact congrArg Prod.snd he

theorem realize_tag_product {s t : Finset (ℤ × ℤ)} (hs : TagPositive s) (ht : TagPositive t) (p : ℝ) :
    ∃ d : Finset (ℤ × ℤ), TagPositive d ∧ totalMass d p = totalMass s p * totalMass t p ∧
      tiltedMass d p = tiltedMass s p * tiltedMass t p := by
  let u := s ×ˢ t
  obtain ⟨a,b,c,ha,hb,hc,hi⟩ := exists_joinTags (u ∪ tripleValues u)
  let e := joinTags a b c
  have hu : Set.InjOn e u := hi.mono (fun _ hx => Finset.mem_union_left _ hx)
  have hv : Set.InjOn e (tripleValues u) := hi.mono (fun _ hx => Finset.mem_union_right _ hx)
  have commute := joinTags_signed a b c
  refine ⟨u.image e, ⟨(hs.1.product ht.1).image _,?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨y,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy,hz'⟩ := Finset.mem_product.mp hz
    obtain ⟨y₁,y₂,yn⟩ := hs.2 y hy
    obtain ⟨z₁,z₂,zn⟩ := ht.2 z hz'
    have py := pack_pos ha y₁ y₂ yn
    have pz := pack_pos hb z₁ z₂ zn
    have pc : 0 < pack c (pack a y, pack b z) := pack_pos hc py.le pz.le (Or.inl py)
    exact ⟨add_nonneg y₁ z₁, pc.le, Or.inr pc⟩
  · unfold totalMass
    rw [tripleMass_map u e p _ hu hv commute]
    simpa only [one_mul, Function.comp_def] using tripleMass_product s t p (fun _ => 1) (fun _ => 1)
  · unfold tiltedMass
    rw [tripleMass_map u e p _ hu hv commute]
    have hw : ((fun x : ℤ × ℤ => (2:ℝ)^x.1) ∘ e) =
        (fun z => (2:ℝ)^z.1.1 * (2:ℝ)^z.2.1) := by
      funext z
      exact zpow_add₀ (by norm_num) _ _
    rw [hw]
    exact tripleMass_product s t p (fun x : ℤ × ℤ => (2:ℝ)^x.1) (fun x : ℤ × ℤ => (2:ℝ)^x.1)

theorem tripleMass_singleton {α : Type*} [AddCommGroup α] [DecidableEq α]
    (x : α) (p : ℝ) (w : α → ℝ) : tripleMass {x} p w = w x := by
  simp [tripleMass,tripleSet,law,tripleValue,countWeight,fiberCount,Finset.filter_singleton]

theorem realize_tag_power {s : Finset (ℤ × ℤ)} (hs : TagPositive s) (p : ℝ) (n : ℕ) :
    ∃ b : Finset (ℤ × ℤ), TagPositive b ∧ totalMass b p = (totalMass s p)^n ∧
      tiltedMass b p = (tiltedMass s p)^n := by
  induction n with
  | zero =>
    refine ⟨{(0,1)}, ?_, ?_, ?_⟩
    · norm_num [TagPositive]
    · simpa [totalMass] using tripleMass_singleton ((0,1) : ℤ×ℤ) p (fun _ => (1:ℝ))
    · simpa [tiltedMass] using tripleMass_singleton ((0,1) : ℤ×ℤ) p (fun x => (2:ℝ)^x.1)
  | succ n ih =>
    obtain ⟨b,hb,h₁,h₂⟩ := ih
    obtain ⟨c,hc,h₃,h₄⟩ := realize_tag_product hb hs p
    exact ⟨c,hc,by rw [h₃,h₁,pow_succ],by rw [h₄,h₂,pow_succ]⟩

end OMA.PartialMultiplicity

namespace OMA.PartialMultiplicity

noncomputable def negInd {α : Type*} [Zero α] [LT α] [DecidableLT α] (x : α) : ℝ :=
  if x < 0 then 1 else 0

noncomputable def posInd {α : Type*} [Zero α] [LT α] [DecidableLT α] (x : α) : ℝ :=
  if 0 < x then 1 else 0

theorem project_tag {s : Finset (ℤ × ℤ)} (hs : TagPositive s) (p : ℝ) :
    ∃ b : Finset ℤ, PositiveInts b ∧ totalMass s p ≤ tripleMass b p negInd + tiltedMass s p ∧
      tripleMass b p posInd ≤ tiltedMass s p := by
  let v := s ∪ tripleValues s
  obtain ⟨m,hm,hi,hneg⟩ := exists_pack (v.image Prod.swap)
  let e := fun x : ℤ×ℤ => pack m x.swap
  have he : Set.InjOn e v := by
    intro x hx y hy hxy
    have hswap := hi (Finset.mem_image_of_mem Prod.swap hx) (Finset.mem_image_of_mem Prod.swap hy) hxy
    exact Prod.ext (congrArg Prod.snd hswap) (congrArg Prod.fst hswap)
  have heS : Set.InjOn e s := he.mono (fun _ hx => Finset.mem_union_left _ hx)
  have heV : Set.InjOn e (tripleValues s) := he.mono (fun _ hx => Finset.mem_union_right _ hx)
  have ec (x y z : ℤ×ℤ) : e x + e y - e z = e (x+y-z) := by
    simp [e,pack,mul_add,mul_sub]
    ring
  have hn {y : ℤ×ℤ} (hy : y ∈ tripleValues s) (hh : y.1 < 0) : e y < 0 :=
    hneg y.swap (Finset.mem_image_of_mem _ (Finset.mem_union_right s hy)) hh
  have tag_le (y : ℤ×ℤ) (hy : y ∈ tripleValues s) :
      (1:ℝ) ≤ negInd (e y) + 2^y.1 ∧ posInd (e y) ≤ (2:ℝ)^y.1 := by
    by_cases h : y.1 < 0
    · have hz := hn hy h
      have ht : (0:ℝ) < (2:ℝ)^y.1 := zpow_pos (by norm_num) _
      simp [negInd, posInd, hz, not_lt.mpr hz.le, ht.le]
    · have ht : (1:ℝ) ≤ (2:ℝ)^y.1 := one_le_zpow₀ (by norm_num) (le_of_not_gt h)
      unfold negInd posInd
      split <;> split <;> constructor <;> linarith
  refine ⟨s.image e,⟨hs.1.image _,?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h₁,h₂,hn₀⟩ := hs.2 x hx
    exact pack_pos hm h₂ h₁ hn₀.symm
  · rw [tripleMass_map s e p negInd heS heV ec]
    calc
      _ ≤ tripleMass s p (fun y => negInd (e y) + (2:ℝ)^y.1) :=
        law_mono _ _ _ fun y hy => (tag_le y hy).1
      _ = _ := law_add _ _ _ (negInd ∘ e) (fun y : ℤ×ℤ => (2:ℝ)^y.1)
  · rw [tripleMass_map s e p posInd heS heV ec]
    exact law_mono _ _ _ fun y hy => (tag_le y hy).2

theorem amplify_negative {s : Finset (ℤ×ℤ)} (hs : TagPositive s) (p C : ℝ) (hC : 0 < C)
    (h : tiltedMass s p < totalMass s p) :
    ∃ b : Finset ℤ, PositiveInts b ∧ C * tripleMass b p posInd < tripleMass b p negInd := by
  have ht : 0 < tiltedMass s p :=
    law_pos (hs.1.product (hs.1.product hs.1)) tripleValue p (fun y _ => zpow_pos (by norm_num) y.1)
  obtain ⟨n,hn⟩ := power_beats _ _ (C+1) ht h
  obtain ⟨t,ht',hw,hh⟩ := realize_tag_power hs p n
  obtain ⟨b,hb,hminus,hplus⟩ := project_tag ht' p
  rw [← hw, ← hh] at hn
  exact ⟨b,hb,by nlinarith [mul_le_mul_of_nonneg_left hplus hC.le]⟩

end OMA.PartialMultiplicity

open scoped BigOperators

namespace OMA.PartialMultiplicity

theorem layer_pos {b : Finset ℤ} (hb : PositiveInts b) : TagPositive (layer b) := by
  refine ⟨⟨tip, Finset.mem_insert_self _ _⟩, ?_⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · norm_num [tip]
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    have hh := hb.2 z hz
    exact ⟨le_rfl,hh.le,Or.inr hh⟩

theorem int_unbounded (p C : ℝ) (hp : p < 1) (hC : 0 < C) :
    ∃ b : Finset ℤ, PositiveInts b ∧ C * tripleMass b p posInd < tripleMass b p negInd := by
  have hs : PositiveInts seedSet := ⟨⟨1,by decide⟩,by decide +kernel⟩
  have hgap : diffMass seedSet p < plusMass seedSet p := by
    have h := seed_gap p
    change plusMass seedSet p - diffMass seedSet p = seedDiff p at h
    linarith [seedDiff_pos hp]
  obtain ⟨b,hb,hh⟩ := amplify_seed hs p 6 (by norm_num) hgap
  exact amplify_negative (layer_pos hb) p C hC (layer_biased hb.1 hp.le hh)

theorem registered_mass (s : Finset ℝ) (p : ℝ) (side : ℝ → Prop) [DecidablePred side] :
    OMA.S_mo_447880.mass s p side = tripleMass s p (fun z => if side z then 1 else 0) := by
  classical
  unfold OMA.S_mo_447880.mass tripleMass law
  rw [Finset.sum_filter]
  apply Finset.sum_congr
  · ext y
    simp [OMA.S_mo_447880.triples, OMA.S_mo_447880.signedValue, tripleSet, tripleValue]
  intro y hy
  have hc : OMA.S_mo_447880.multiplicity s y = fiberCount (tripleSet s) tripleValue y := by
    unfold OMA.S_mo_447880.multiplicity fiberCount
    congr 1
  rw [hc]
  have hz := (fiberCount_pos.mpr hy).ne'
  by_cases h : side y <;> simp [h,countWeight,hz]

theorem registered_positive (s : Finset ℝ) (p : ℝ) :
    OMA.S_mo_447880.positiveMass s p = tripleMass s p posInd :=
  registered_mass s p (fun x => 0 < x)

theorem registered_negative (s : Finset ℝ) (p : ℝ) :
    OMA.S_mo_447880.negativeMass s p = tripleMass s p negInd :=
  registered_mass s p (fun x => x < 0)

theorem registered_unbounded (p C : ℝ) (hp : p < 1) (hC : 0 < C) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧
      (let A := B.image (fun n : ℕ => (n : ℝ))
       C * OMA.S_mo_447880.positiveMass A p < OMA.S_mo_447880.negativeMass A p) := by
  classical
  obtain ⟨s,hs,hstar⟩ := int_unbounded p C hp hC
  refine ⟨s.image Int.toNat, ?_, ?_⟩
  · intro b hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    have := hs.2 z hz
    omega
  · let e := fun z : ℤ => (z:ℝ)
    have ie : Function.Injective e := by
      intro x y he
      change (x:ℝ) = (y:ℝ) at he
      exact_mod_cast he
    have he (x y z : ℤ) : e x + e y - e z = e (x+y-z) := by simp [e]
    have himg : (s.image Int.toNat).image (fun n : ℕ => (n:ℝ)) = s.image e := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro z hz
      change (z.toNat : ℝ) = (z : ℝ)
      exact_mod_cast Int.toNat_of_nonneg (hs.2 z hz).le
    dsimp only
    rw [himg, registered_positive, registered_negative,
      tripleMass_map s e p posInd ie.injOn ie.injOn he,
      tripleMass_map s e p negInd ie.injOn ie.injOn he]
    have hposCast : (posInd ∘ e) = (posInd : ℤ → ℝ) := by
      funext z
      simp [posInd,e]
    have hnegCast : (negInd ∘ e) = (negInd : ℤ → ℝ) := by
      funext z
      simp [negInd,e]
    rw [hposCast,hnegCast]
    exact hstar

def reverseTriple {α : Type*} (v : α × (α × α)) := (v.2.2,v.2.1,v.1)

theorem registered_endpoint (s : Finset ℝ) (hs : ∀ a ∈ s, 0 < a) :
    OMA.S_mo_447880.negativeMass s 1 ≤ OMA.S_mo_447880.positiveMass s 1 := by
  classical
  let neg := (tripleSet s).filter fun t => tripleValue t < 0
  let pos := (tripleSet s).filter fun t => 0 < tripleValue t
  have hm : Set.MapsTo (@reverseTriple ℝ) (neg : Set (ℝ × ℝ × ℝ)) (pos : Set (ℝ × ℝ × ℝ)) := by
    intro t ht
    obtain ⟨hv,hlt⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha,hbc⟩ := Finset.mem_product.mp hv
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hc,Finset.mem_product.mpr ⟨hb,ha⟩⟩,?_⟩
    change t.1 + t.2.1 - t.2.2 < 0 at hlt
    change 0 < t.2.2 + t.2.1 - t.1
    linarith [hs _ hb]
  have injective : Function.Injective (reverseTriple (α := ℝ)) := by
    intro x y he
    exact congrArg reverseTriple he
  have hcard : neg.card ≤ pos.card := Finset.card_le_card_of_injOn reverseTriple hm injective.injOn
  rw [registered_negative,registered_positive]
  unfold tripleMass
  rw [law_one_exp,law_one_exp]
  simpa only [negInd,posInd,← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using
    (show (neg.card : ℝ) ≤ (pos.card : ℝ) by exact_mod_cast hcard)

end OMA.PartialMultiplicity

theorem OMA.solution : type_of% @OMA.S_mo_447880.main :=
  ⟨OMA.PartialMultiplicity.registered_endpoint,
    fun p C hp hC => OMA.PartialMultiplicity.registered_unbounded p C hp hC⟩
