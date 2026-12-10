import OMAReductions.R_mo_319175_R1_H1_R1

-- Problem: step H2 of mo-319175.R1.H1.R1 (large primes)
-- Credit: @TheUnicat
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Large primes: few multiples of `p²` along a path when `N(p)^10 > l^7`
-/

open Finset
open Classical

namespace MoatLeaf

/-- `z` lies in the `K × K` box with index `q`. -/
def inBox (K : ℕ) (q : ℤ × ℤ) (z : GaussianInt) : Prop :=
  (K : ℤ) * q.1 ≤ z.re ∧ z.re < (K : ℤ) * (q.1 + 1) ∧
    (K : ℤ) * q.2 ≤ z.im ∧ z.im < (K : ℤ) * (q.2 + 1)

/-- The first `l` terms of `b` form a nearest-neighbour path. -/
def IsPath (b : ℕ → ℤ × ℤ) (l : ℕ) : Prop :=
  ∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1

lemma norm_eq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma norm_nonneg' (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [norm_eq]; positivity

lemma one_le_norm {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ Zsqrtd.norm z := by
  have := GaussianInt.norm_pos.2 hz
  omega

lemma path_dist {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) :
    ∀ d j : ℕ, j + d < l →
      |(b (j + d)).1 - (b j).1| ≤ d ∧ |(b (j + d)).2 - (b j).2| ≤ d := by
  intro d
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    obtain ⟨h1, h2⟩ := ih j (by omega)
    have hs := hb (j + d) (by omega)
    have e : j + (d + 1) = j + d + 1 := by omega
    rw [e]
    have n1 := abs_nonneg ((b (j + d + 1)).1 - (b (j + d)).1)
    have n2 := abs_nonneg ((b (j + d + 1)).2 - (b (j + d)).2)
    constructor
    · calc |(b (j + d + 1)).1 - (b j).1|
          = |((b (j + d + 1)).1 - (b (j + d)).1) + ((b (j + d)).1 - (b j).1)| := by ring_nf
        _ ≤ |(b (j + d + 1)).1 - (b (j + d)).1| + |(b (j + d)).1 - (b j).1| := abs_add_le _ _
        _ ≤ 1 + d := by linarith
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    · calc |(b (j + d + 1)).2 - (b j).2|
          = |((b (j + d + 1)).2 - (b (j + d)).2) + ((b (j + d)).2 - (b j).2)| := by ring_nf
        _ ≤ |(b (j + d + 1)).2 - (b (j + d)).2| + |(b (j + d)).2 - (b j).2| := abs_add_le _ _
        _ ≤ 1 + d := by linarith
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Points in boxes `j₁ ≤ j₂` of a path are close. -/
lemma pts_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : inBox K (b j₁) z) (hz' : inBox K (b j₂) z') :
    |z'.re - z.re| < ((j₂ - j₁ + 1 : ℕ) : ℤ) * K ∧ |z'.im - z.im| < ((j₂ - j₁ + 1 : ℕ) : ℤ) * K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨h1, h2'⟩ := path_dist hb d j₁ h2
  have e : j₁ + d - j₁ + 1 = d + 1 := by omega
  rw [e]
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hz'
  have hK : (0 : ℤ) ≤ (K : ℤ) := by positivity
  rw [abs_le] at h1 h2'
  have u1 := mul_le_mul_of_nonneg_left h1.1 hK
  have u2 := mul_le_mul_of_nonneg_left h1.2 hK
  have u3 := mul_le_mul_of_nonneg_left h2'.1 hK
  have u4 := mul_le_mul_of_nonneg_left h2'.2 hK
  push_cast
  constructor
  · rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> nlinarith

lemma norm_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : inBox K (b j₁) z) (hz' : inBox K (b j₂) z') :
    Zsqrtd.norm (z' - z) < 2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K) ^ 2 := by
  obtain ⟨h1, h2⟩ := pts_close hb h12 h2 hz hz'
  rw [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub]
  have s1 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  have s2 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  linarith

/-- Sup norm of a Gaussian integer. -/
def sup (u : GaussianInt) : ℕ := max u.re.natAbs u.im.natAbs

/-- The nine Gaussian integers with coordinates in `[-1, 1]`. -/
noncomputable def ebox1 : Finset GaussianInt :=
  ((Icc (-1 : ℤ) 1) ×ˢ (Icc (-1 : ℤ) 1)).image (fun t : ℤ × ℤ => (⟨t.1, t.2⟩ : GaussianInt))

lemma card_ebox1 : #ebox1 ≤ 9 := by
  unfold ebox1
  refine card_image_le.trans ?_
  rw [card_product]; simp

lemma mem_ebox1 {e : GaussianInt} (he : Zsqrtd.norm e ≤ 1) : e ∈ ebox1 := by
  rw [norm_eq] at he
  have h1 : -1 ≤ e.re ∧ e.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg e.im]
  have h2 : -1 ≤ e.im ∧ e.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg e.re]
  exact mem_image.2 ⟨(e.re, e.im), mem_product.2 ⟨mem_Icc.2 h1, mem_Icc.2 h2⟩, Zsqrtd.ext rfl rfl⟩

lemma sup_sq_le (u : GaussianInt) : ((sup u : ℕ) : ℤ) ^ 2 ≤ Zsqrtd.norm u := by
  rw [norm_eq]
  unfold sup
  rcases le_total u.re.natAbs u.im.natAbs with h | h
  · rw [max_eq_right h, Int.natCast_natAbs, sq_abs]; nlinarith [sq_nonneg u.re]
  · rw [max_eq_left h, Int.natCast_natAbs, sq_abs]; nlinarith [sq_nonneg u.im]

lemma sup_pos {u : GaussianInt} (hu : u ≠ 0) : 1 ≤ sup u := by
  unfold sup
  by_contra h
  push Not at h
  have h1 : u.re.natAbs = 0 := by omega
  have h2 : u.im.natAbs = 0 := by omega
  exact hu (Zsqrtd.ext (Int.natAbs_eq_zero.1 h1) (Int.natAbs_eq_zero.1 h2))

/-- Two square roots of nearby multiples of `u` differ, up to sign, by a tiny amount. -/
lemma two_roots {m : ℤ} {w w₀ u : GaussianInt} (hm : 0 ≤ m) (hw : m < Zsqrtd.norm w)
    (hw₀ : m < Zsqrtd.norm w₀) (hu : u ≠ 0)
    (h : Zsqrtd.norm (w ^ 2 * u - w₀ ^ 2 * u) < 8 * m * Zsqrtd.norm u) :
    Zsqrtd.norm (w - w₀) ≤ 1 ∨ Zsqrtd.norm (w + w₀) ≤ 1 := by
  have e : w ^ 2 * u - w₀ ^ 2 * u = (w - w₀) * (w + w₀) * u := by ring
  rw [e, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at h
  have hu1 := one_le_norm hu
  have n1 := norm_nonneg' (w - w₀)
  have n2 := norm_nonneg' (w + w₀)
  have hprod : Zsqrtd.norm (w - w₀) * Zsqrtd.norm (w + w₀) < 8 * m := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon (norm_nonneg' u)
    linarith
  have par : Zsqrtd.norm (w - w₀) + Zsqrtd.norm (w + w₀) =
      2 * Zsqrtd.norm w + 2 * Zsqrtd.norm w₀ := by
    simp only [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]; ring
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ Zsqrtd.norm (w - w₀) - 2)
    (by linarith : (0 : ℤ) ≤ Zsqrtd.norm (w + w₀) - 2)]

lemma div_eq_lt {g a c : ℕ} (hg : 0 < g) (h : a / g = c / g) : c < a + g := by
  have h1 := Nat.div_mul_le_self a g
  have h2 := Nat.lt_div_mul_add (a := c) hg
  rw [← h] at h2
  omega

/-- For a fixed `u` and a fixed block of the path, the points `w² u` with `N(w) > m` lie in a
set of at most 18 elements. -/
lemma block_set {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) {m g : ℕ} (hg0 : 0 < g)
    (hg : (g * K) ^ 2 ≤ 4 * m) {u : GaussianInt} (hu : u ≠ 0) (r : ℕ) :
    ∃ F : Finset GaussianInt, #F ≤ 18 ∧ ∀ (w : GaussianInt) (j : ℕ), (m : ℤ) < Zsqrtd.norm w →
      j < l → j / (sup u * g) = r → inBox K (b j) (w ^ 2 * u) → w ^ 2 * u ∈ F := by
  have hs := sup_pos hu
  have hsg : 0 < sup u * g := Nat.mul_pos hs hg0
  by_cases hex : ∃ (w₀ : GaussianInt) (j₀ : ℕ), (m : ℤ) < Zsqrtd.norm w₀ ∧ j₀ < l ∧
      j₀ / (sup u * g) = r ∧ inBox K (b j₀) (w₀ ^ 2 * u)
  · obtain ⟨w₀, j₀, hw₀, hj₀, hr₀, hbox₀⟩ := hex
    refine ⟨ebox1.image (fun e => (w₀ + e) ^ 2 * u) ∪ ebox1.image (fun e => (-w₀ + e) ^ 2 * u),
      ?_, ?_⟩
    · calc #(ebox1.image (fun e => (w₀ + e) ^ 2 * u) ∪ ebox1.image (fun e => (-w₀ + e) ^ 2 * u))
          ≤ #(ebox1.image (fun e => (w₀ + e) ^ 2 * u)) +
            #(ebox1.image (fun e => (-w₀ + e) ^ 2 * u)) := card_union_le _ _
        _ ≤ 9 + 9 := add_le_add (card_image_le.trans card_ebox1) (card_image_le.trans card_ebox1)
    · intro w j hw hj hr hbox
      have c1 := div_eq_lt hsg (hr.trans hr₀.symm)
      have c2 := div_eq_lt hsg (hr₀.trans hr.symm)
      -- the two points are close
      have hclose : Zsqrtd.norm (w ^ 2 * u - w₀ ^ 2 * u) <
          2 * (((sup u * g : ℕ) : ℤ) * K) ^ 2 := by
        rcases le_total j₀ j with h | h
        · have h1 := norm_close hb h hj hbox₀ hbox
          have h2 : ((j - j₀ + 1 : ℕ) : ℤ) ≤ ((sup u * g : ℕ) : ℤ) := by
            exact_mod_cast (by omega : j - j₀ + 1 ≤ sup u * g)
          have h3 : (((j - j₀ + 1 : ℕ) : ℤ) * K) ^ 2 ≤ (((sup u * g : ℕ) : ℤ) * K) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (by positivity)) 2
          linarith
        · have h1 := norm_close hb h hj₀ hbox hbox₀
          have h2 : ((j₀ - j + 1 : ℕ) : ℤ) ≤ ((sup u * g : ℕ) : ℤ) := by
            exact_mod_cast (by omega : j₀ - j + 1 ≤ sup u * g)
          have h3 : (((j₀ - j + 1 : ℕ) : ℤ) * K) ^ 2 ≤ (((sup u * g : ℕ) : ℤ) * K) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (by positivity)) 2
          have e : w ^ 2 * u - w₀ ^ 2 * u = -(w₀ ^ 2 * u - w ^ 2 * u) := by ring
          rw [e, Zsqrtd.norm_neg]
          linarith
      have hgz : ((g : ℤ) * K) ^ 2 ≤ 4 * (m : ℤ) := by exact_mod_cast hg
      have hsq := sup_sq_le u
      have hbound : Zsqrtd.norm (w ^ 2 * u - w₀ ^ 2 * u) < 8 * (m : ℤ) * Zsqrtd.norm u := by
        have h4 : 2 * (((sup u * g : ℕ) : ℤ) * K) ^ 2 =
            2 * ((sup u : ℤ) ^ 2 * ((g : ℤ) * K) ^ 2) := by push_cast; ring
        have h5 : (sup u : ℤ) ^ 2 * ((g : ℤ) * K) ^ 2 ≤ (sup u : ℤ) ^ 2 * (4 * (m : ℤ)) :=
          mul_le_mul_of_nonneg_left hgz (by positivity)
        have h6 : (sup u : ℤ) ^ 2 * (4 * (m : ℤ)) ≤ Zsqrtd.norm u * (4 * (m : ℤ)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
        linarith
      rcases two_roots (by positivity) hw hw₀ hu hbound with h | h
      · have e : w = w₀ + (w - w₀) := by ring
        rw [e]
        exact mem_union_left _ (mem_image.2 ⟨w - w₀, mem_ebox1 h, rfl⟩)
      · have e : w = -w₀ + (w + w₀) := by ring
        rw [e]
        exact mem_union_right _ (mem_image.2 ⟨w + w₀, mem_ebox1 h, rfl⟩)
  · refine ⟨∅, by simp, ?_⟩
    intro w j hw hj hr hbox
    exact absurd ⟨w, j, hw, hj, hr, hbox⟩ hex

/-- The Gaussian integers of sup norm `σ`. -/
noncomputable def shell (σ : ℕ) : Finset GaussianInt :=
  (Icc (-(σ : ℤ)) σ).image (fun y => (⟨(σ : ℤ), y⟩ : GaussianInt)) ∪
  (Icc (-(σ : ℤ)) σ).image (fun y => (⟨-(σ : ℤ), y⟩ : GaussianInt)) ∪
  ((Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, (σ : ℤ)⟩ : GaussianInt)) ∪
  (Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, -(σ : ℤ)⟩ : GaussianInt)))

lemma card_shell (σ : ℕ) : #(shell σ) ≤ 4 * (2 * σ + 1) := by
  have hI : #(Icc (-(σ : ℤ)) σ) = 2 * σ + 1 := by
    rw [Int.card_Icc]; omega
  unfold shell
  calc _ ≤ #((Icc (-(σ : ℤ)) σ).image (fun y => (⟨(σ : ℤ), y⟩ : GaussianInt)) ∪
          (Icc (-(σ : ℤ)) σ).image (fun y => (⟨-(σ : ℤ), y⟩ : GaussianInt))) +
        #((Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, (σ : ℤ)⟩ : GaussianInt)) ∪
          (Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, -(σ : ℤ)⟩ : GaussianInt))) := card_union_le _ _
    _ ≤ ((2 * σ + 1) + (2 * σ + 1)) + ((2 * σ + 1) + (2 * σ + 1)) := by
        refine add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_))
          ((card_union_le _ _).trans (add_le_add ?_ ?_)) <;>
        exact card_image_le.trans (le_of_eq hI)
    _ = 4 * (2 * σ + 1) := by ring

lemma mem_shell (u : GaussianInt) : u ∈ shell (sup u) := by
  unfold shell sup
  have h1 : |u.re| = ((u.re.natAbs : ℕ) : ℤ) := (Int.natCast_natAbs _).symm
  have h2 : |u.im| = ((u.im.natAbs : ℕ) : ℤ) := (Int.natCast_natAbs _).symm
  rcases le_total u.re.natAbs u.im.natAbs with h | h
  · rw [max_eq_right h]
    have hre : -((u.im.natAbs : ℕ) : ℤ) ≤ u.re ∧ u.re ≤ ((u.im.natAbs : ℕ) : ℤ) := by
      have := abs_le.1 (show |u.re| ≤ ((u.im.natAbs : ℕ) : ℤ) by rw [h1]; exact_mod_cast h)
      exact this
    refine mem_union_right _ ?_
    rcases le_or_gt 0 u.im with hp | hn
    · exact mem_union_left _ (mem_image.2 ⟨u.re, mem_Icc.2 hre,
        Zsqrtd.ext rfl (by simp; omega)⟩)
    · exact mem_union_right _ (mem_image.2 ⟨u.re, mem_Icc.2 hre,
        Zsqrtd.ext rfl (by simp; omega)⟩)
  · rw [max_eq_left h]
    have him : -((u.re.natAbs : ℕ) : ℤ) ≤ u.im ∧ u.im ≤ ((u.re.natAbs : ℕ) : ℤ) := by
      have := abs_le.1 (show |u.im| ≤ ((u.re.natAbs : ℕ) : ℤ) by rw [h2]; exact_mod_cast h)
      exact this
    refine mem_union_left _ ?_
    rcases le_or_gt 0 u.re with hp | hn
    · exact mem_union_left _ (mem_image.2 ⟨u.im, mem_Icc.2 him,
        Zsqrtd.ext (by simp; omega) rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨u.im, mem_Icc.2 him,
        Zsqrtd.ext (by simp; omega) rfl⟩)

set_option maxHeartbeats 2000000 in
/-- **Large primes.** Along a long path, few points are divisible by `p²` with `N(p)^10 > l^7`. -/
theorem large_primes :
    ∀ K : ℕ, 0 < K → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
    Set.InjOn b (Set.Iio l) →
    (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
    (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →
    10 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧ p ^ 2 ∣ z}
      ≤ ((l * K ^ 2 : ℕ) : ℕ∞) := by
  intro K hK
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 ^ 50 := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀a, hX₀b⟩ : ∃ X₀ : ℕ, 25920 * c * c ≤ X₀ ∧ K + 2 ≤ X₀ :=
    ⟨25920 * c * c + K + 2, by omega, by omega⟩
  refine ⟨X₀ ^ 50, fun l hl b _ hb hbd => ?_⟩
  have hbp : IsPath b l := hb
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ℕ, X₀ ≤ x ∧ x ^ 50 ≤ l ∧ l < (x + 1) ^ 50 := by
    have hX : X₀ ≤ l := le_trans (Nat.le_self_pow (by norm_num) _) hl
    refine ⟨Nat.findGreatest (fun x => x ^ 50 ≤ l) l, Nat.le_findGreatest hX hl,
      Nat.findGreatest_spec (P := fun x => x ^ 50 ≤ l) hX hl, ?_⟩
    by_contra hcon
    push Not at hcon
    have hle : Nat.findGreatest (fun x => x ^ 50 ≤ l) l + 1 ≤ l :=
      le_trans (Nat.le_self_pow (by norm_num) _) hcon
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := fun x => x ^ 50 ≤ l) hle hcon)
  clear hl
  have hx0 : 1 ≤ x := by linarith
  have hKx : K ≤ x := by linarith
  have hxc : 25920 * c * c ≤ x := hX₀a.trans hx1
  have hl2 : l < c * x ^ 50 := by
    calc l < (x + 1) ^ 50 := hx3
      _ ≤ (2 * x) ^ 50 := Nat.pow_le_pow_left (by linarith) 50
      _ = 2 ^ 50 * x ^ 50 := by ring
      _ = c * x ^ 50 := by rw [hc]
  clear hx3 hc hX₀a hX₀b hx1
  have hl1 : 1 ≤ l := le_trans (Nat.one_le_pow _ _ hx0) hx2
  have hgK : 2 * x ^ 17 / K * K ≤ 2 * x ^ 17 := Nat.div_mul_le_self _ _
  have hgK2 : x ^ 17 ≤ 2 * x ^ 17 / K * K := by
    have h1 := Nat.lt_div_mul_add (a := 2 * x ^ 17) hK
    have h2 : K ≤ x ^ 17 := le_trans hKx (Nat.le_self_pow (by norm_num) x)
    linarith
  obtain ⟨g, hgdef⟩ : ∃ g, g = 2 * x ^ 17 / K := ⟨_, rfl⟩
  rw [← hgdef] at hgK hgK2
  have hg0 : 0 < g := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, zero_mul] at hgK2
    exact absurd hgK2 (Nat.not_le.2 (by positivity))
  have hgm : (g * K) ^ 2 ≤ 4 * x ^ 34 := by
    calc (g * K) ^ 2 ≤ (2 * x ^ 17) ^ 2 := Nat.pow_le_pow_left hgK 2
      _ = 4 * x ^ 34 := by ring
  have hL1b : l / g ≤ c * K * x ^ 33 := by
    have h1 : l / g * g ≤ l := Nat.div_mul_le_self _ _
    have h3 : l / g * x ^ 17 < (c * K * x ^ 33) * x ^ 17 := by
      calc l / g * x ^ 17 ≤ l / g * (g * K) := Nat.mul_le_mul_left _ hgK2
        _ = (l / g * g) * K := by ring
        _ ≤ l * K := Nat.mul_le_mul_right _ h1
        _ < c * x ^ 50 * K := Nat.mul_lt_mul_of_pos_right hl2 hK
        _ = (c * K * x ^ 33) * x ^ 17 := by ring
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  -- the finite sets attached to the pairs (u, block)
  have hFex : ∀ i : GaussianInt × ℕ, ∃ F : Finset GaussianInt, #F ≤ 18 ∧
      (i.1 ≠ 0 → ∀ (w : GaussianInt) (j : ℕ), ((x ^ 34 : ℕ) : ℤ) < Zsqrtd.norm w → j < l →
        j / (sup i.1 * g) = i.2 → inBox K (b j) (w ^ 2 * i.1) → w ^ 2 * i.1 ∈ F) := by
    intro i
    by_cases hi : i.1 = 0
    · exact ⟨∅, by simp, fun h => absurd hi h⟩
    · obtain ⟨F, hF1, hF2⟩ := block_set (K := K) hbp hg0 hgm hi i.2
      exact ⟨F, hF1, fun _ => hF2⟩
  choose F hF using hFex
  have hIcard : #((Icc 1 (3 * c * K * x ^ 16)).biUnion
      (fun σ => shell σ ×ˢ range (l / g / σ + 1))) ≤
      (3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ σ ∈ Icc 1 (3 * c * K * x ^ 16), #(shell σ ×ˢ range (l / g / σ + 1))
        ≤ ∑ _σ ∈ Icc 1 (3 * c * K * x ^ 16), 12 * (l / g + 3 * c * K * x ^ 16) := by
          apply sum_le_sum
          intro σ hσ
          rw [mem_Icc] at hσ
          rw [card_product, card_range]
          have h1 := card_shell σ
          have h2 : σ * (l / g / σ) ≤ l / g := Nat.mul_div_le _ _
          have h3 : #(shell σ) ≤ 12 * σ := h1.trans (by linarith [hσ.1])
          calc #(shell σ) * (l / g / σ + 1) ≤ 12 * σ * (l / g / σ + 1) :=
                Nat.mul_le_mul_right _ h3
            _ = 12 * (σ * (l / g / σ)) + 12 * σ := by ring
            _ ≤ 12 * (l / g) + 12 * (3 * c * K * x ^ 16) :=
                add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ hσ.2)
            _ = 12 * (l / g + 3 * c * K * x ^ 16) := by ring
      _ = (3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16)) := by
          rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hcover : {z : GaussianInt | z ≠ 0 ∧
      (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
        (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
      ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧ p ^ 2 ∣ z} ⊆
      ((((Icc 1 (3 * c * K * x ^ 16)).biUnion
        (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F : Finset GaussianInt) :
          Set GaussianInt) := by
    rintro z ⟨hz0, ⟨j, hj, a1, a2, a3, a4⟩, p, _, hpn, u, rfl⟩
    have hu : u ≠ 0 := by
      rintro rfl
      exact hz0 (mul_zero _)
    have hpn' : ((x ^ 34 : ℕ) : ℤ) < Zsqrtd.norm p := by
      have h1 : (((x ^ 34 : ℕ) : ℤ)) ^ 10 ≤ (l : ℤ) ^ 7 := by
        have : (x ^ 34) ^ 10 ≤ l ^ 7 := by
          calc (x ^ 34) ^ 10 = x ^ 340 := by ring
            _ ≤ x ^ 350 := Nat.pow_le_pow_right hx0 (by norm_num)
            _ = (x ^ 50) ^ 7 := by ring
            _ ≤ l ^ 7 := Nat.pow_le_pow_left hx2 7
        exact_mod_cast this
      exact lt_of_pow_lt_pow_left₀ 10 (norm_nonneg' p) (lt_of_le_of_lt h1 hpn)
    obtain ⟨d1, d2⟩ := hbd j hj
    rw [abs_le] at d1 d2
    have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
    have hlz : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl1
    have r1 : -((K : ℤ) * (l + 1)) ≤ (p ^ 2 * u).re ∧ (p ^ 2 * u).re ≤ (K : ℤ) * (l + 1) := by
      constructor <;> nlinarith
    have r2 : -((K : ℤ) * (l + 1)) ≤ (p ^ 2 * u).im ∧ (p ^ 2 * u).im ≤ (K : ℤ) * (l + 1) := by
      constructor <;> nlinarith
    have hN : Zsqrtd.norm (p ^ 2 * u) ≤ 8 * ((K : ℤ) * l) ^ 2 := by
      rw [norm_eq]
      have s1 : (p ^ 2 * u).re ^ 2 ≤ ((K : ℤ) * (l + 1)) ^ 2 := sq_le_sq' r1.1 r1.2
      have s2 : (p ^ 2 * u).im ^ 2 ≤ ((K : ℤ) * (l + 1)) ^ 2 := sq_le_sq' r2.1 r2.2
      have s3 : ((K : ℤ) * (l + 1)) ^ 2 ≤ 4 * ((K : ℤ) * l) ^ 2 := by
        have : (K : ℤ) * (l + 1) ≤ 2 * ((K : ℤ) * l) := by nlinarith
        calc ((K : ℤ) * (l + 1)) ^ 2 ≤ (2 * ((K : ℤ) * l)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) this 2
          _ = 4 * ((K : ℤ) * l) ^ 2 := by ring
      linarith
    have hNmul : Zsqrtd.norm (p ^ 2 * u) = Zsqrtd.norm p * Zsqrtd.norm p * Zsqrtd.norm u := by
      rw [Zsqrtd.norm_mul, show p ^ 2 = p * p from pow_two p, Zsqrtd.norm_mul]
    have hsq := sup_sq_le u
    have hsup1 : (sup u : ℤ) * ((x ^ 34 : ℕ) : ℤ) < 3 * (K : ℤ) * l := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      have hx34 : (0 : ℤ) ≤ ((x ^ 34 : ℕ) : ℤ) := by positivity
      have h5 : (((x ^ 34 : ℕ) : ℤ)) ^ 2 ≤ Zsqrtd.norm p * Zsqrtd.norm p := by nlinarith
      have h6 : (sup u : ℤ) ^ 2 * (((x ^ 34 : ℕ) : ℤ)) ^ 2 ≤
          Zsqrtd.norm u * (Zsqrtd.norm p * Zsqrtd.norm p) :=
        mul_le_mul hsq h5 (by positivity) (norm_nonneg' u)
      have h7 : (0 : ℤ) < ((K : ℤ) * l) ^ 2 := by positivity
      rw [mul_pow]
      nlinarith
    have hsupt : sup u ≤ 3 * c * K * x ^ 16 := by
      have h8 : sup u * x ^ 34 < 3 * K * l := by exact_mod_cast hsup1
      have h9 : sup u * x ^ 34 < (3 * c * K * x ^ 16) * x ^ 34 := by
        calc sup u * x ^ 34 < 3 * K * l := h8
          _ ≤ 3 * K * (c * x ^ 50) := Nat.mul_le_mul_left _ hl2.le
          _ = (3 * c * K * x ^ 16) * x ^ 34 := by ring
      exact (Nat.lt_of_mul_lt_mul_right h9).le
    have hs1 := sup_pos hu
    refine mem_coe.2 (mem_biUnion.2 ⟨(u, j / (sup u * g)),
      mem_biUnion.2 ⟨sup u, mem_Icc.2 ⟨hs1, hsupt⟩,
        mem_product.2 ⟨mem_shell u, mem_range.2 ?_⟩⟩,
      (hF (u, j / (sup u * g))).2 hu p j hpn' hj rfl ⟨a1, a2, a3, a4⟩⟩)
    rw [Nat.div_div_eq_div_mul, mul_comm g (sup u)]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  have hcardF : #(((Icc 1 (3 * c * K * x ^ 16)).biUnion
      (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F) ≤
      18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16))) := by
    refine card_biUnion_le.trans ?_
    calc ∑ i ∈ (Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1)), #(F i)
        ≤ ∑ _i ∈ (Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1)), 18 := sum_le_sum (fun i _ => (hF i).1)
      _ = 18 * #((Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1))) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16))) :=
          Nat.mul_le_mul_left _ hIcard
  have harith : 10 * (18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16)))) ≤
      l * K ^ 2 := by
    have h1 : l / g + 3 * c * K * x ^ 16 ≤ 4 * c * K * x ^ 33 := by
      have h0 : x ^ 16 ≤ x ^ 33 := Nat.pow_le_pow_right hx0 (by norm_num)
      have h2 : 3 * c * K * x ^ 16 ≤ 3 * c * K * x ^ 33 := Nat.mul_le_mul_left _ h0
      linarith
    calc 10 * (18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16))))
        ≤ 10 * (18 * ((3 * c * K * x ^ 16) * (12 * (4 * c * K * x ^ 33)))) := by gcongr
      _ = (25920 * c * c) * (K ^ 2 * x ^ 49) := by ring
      _ ≤ x * (K ^ 2 * x ^ 49) := Nat.mul_le_mul_right _ hxc
      _ = x ^ 50 * K ^ 2 := by ring
      _ ≤ l * K ^ 2 := Nat.mul_le_mul_right _ hx2
  calc 10 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧ p ^ 2 ∣ z}
      ≤ 10 * ((#(((Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F) : ℕ) : ℕ∞) := by
        refine mul_le_mul' le_rfl ?_
        refine (Set.encard_le_encard hcover).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
    _ = ((10 * #(((Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F) : ℕ) : ℕ∞) := by
        push_cast; rfl
    _ ≤ ((l * K ^ 2 : ℕ) : ℕ∞) := by
        exact_mod_cast (Nat.mul_le_mul_left 10 hcardF).trans harith

end MoatLeaf

theorem OMA.solution : OMA.R_mo_319175_R1_H1_R1.H2 := MoatLeaf.large_primes
