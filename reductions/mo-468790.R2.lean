import OMAStatements.S_mo_468790
import Mathlib

-- Reduction mo-468790.R2 of "Exceptional gaps between 5-smooth integers"
-- Credit: @TheUnicat
-- Each H becomes its own step once this file is accepted. Proving both closes the problem.
--
-- H1 and H2 together say: for integers (a, b, c) not all zero,
--   |a log 2 + b log 3 + c log 5| >= C * max(|a|,|b|,|c|)^(-21/10).
-- H1 is the case of three nonzero coefficients, H2 the case where one coefficient vanishes
-- (a form in two of the logarithms). Any exponent below 3 would do; the classical exponent is 3 + eps.
--
-- Where H1 and H2 come from. Both follow from the subspace theorem with curve-period coefficients
-- (`integer_subspace` in lean/ComparatorChallenges/CurvePeriodSubspace.lean of github.com/openai/math,
-- release of 12 December 2026, family 382 "Arithmetic tensor geometry, periods and transcendence"),
-- applied in dimensions 3 and 2 to the rows (log 2, log 3, log 5), (0,1,0), (0,0,1); it gives every
-- exponent above 2. That theorem and the theory behind it are due to OpenAI and its internal model
-- (GPT-6.x "Astra"; the exact version is not public). This file does not prove H1 or H2.
--
-- Sketch of main (alpha = log_2 3, beta = log_2 5):
--  * pigeon: a two-variable Dirichlet pigeonhole gives (b, c) of size <= Q with
--    |a + b alpha + c beta| <= 1/Q^2; H1 and H2 bound the same quantity from below (lower).
--  * cover: two such vectors, at scales n^30 and (k n^5)^10, and two rounding steps show that every
--    real number is within eta/n^100 of some a + b alpha + c beta with 0 < b, c <= n^100.
--  * gap: so above every large Y there is a 5-smooth number within eps * Y / log_2 Y.
--  * count_bound: an exceptional n lies in [lo, next smooth number) with lo = 3^b 5^c <= n; summing
--    the gap lengths over the O(log^2 N) such lo below N (geometric sum in c) gives O(eps N).

namespace OMA.R_mo_468790_R2

open Finset
open OMA.S_mo_468790

/-- H1: three logarithms. A lower bound with exponent 21/10 for `a log 2 + b log 3 + c log 5`
when all three coefficients are nonzero. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10)

/-- H2: two logarithms. The same bound when at least one coefficient is zero (and not all are). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → (a = 0 ∨ b = 0 ∨ c = 0) →
    C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10)

/-- H1 and H2 together: the bound for all nonzero integer triples. -/
lemma h12_of (h1 : H1) (h2 : H2) : (∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10)) := by
  obtain ⟨C1, hC1, k1⟩ := h1
  obtain ⟨C2, hC2, k2⟩ := h2
  refine ⟨min C1 C2, lt_min hC1 hC2, ?_⟩
  intro a b c hne
  by_cases hz : a = 0 ∨ b = 0 ∨ c = 0
  · exact le_trans (min_le_right _ _) (k2 a b c hne hz)
  · push Not at hz
    exact le_trans (min_le_left _ _) (k1 a b c hz.1 hz.2.1 hz.2.2)

lemma al_pos : 0 < (Real.logb 2 3) := Real.logb_pos (by norm_num) (by norm_num)
lemma be_pos : 0 < (Real.logb 2 5) := Real.logb_pos (by norm_num) (by norm_num)
lemma al_lt : (Real.logb 2 3) < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
lemma be_lt : (Real.logb 2 5) < 3 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

lemma form_eq (a b c : ℤ) :
    a * Real.log 2 + b * Real.log 3 + c * Real.log 5 = Real.log 2 * (a + b * (Real.logb 2 3) + c * (Real.logb 2 5)) := by
  have h2 : Real.log 2 ≠ 0 := by positivity
  simp only [Real.logb]; field_simp

/-- Dirichlet's pigeonhole in two variables. -/
lemma pigeon (x y : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ a b c : ℤ, (b ≠ 0 ∨ c ≠ 0) ∧ |b| ≤ Q ∧ |c| ≤ Q ∧ |a + b * x + c * y| ≤ 1 / (Q : ℝ) ^ 2 := by
  classical
  have hQ0 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  let f : ℕ × ℕ → ℕ := fun p => ⌊Int.fract (p.1 * x + p.2 * y) * (Q : ℝ) ^ 2⌋₊
  let S : Finset (ℕ × ℕ) := Finset.range (Q + 1) ×ˢ Finset.range (Q + 1)
  have hmap : ∀ p ∈ S, f p ∈ Finset.range (Q ^ 2) := by
    intro p _
    simp only [f, Finset.mem_range]
    rw [Nat.floor_lt (by positivity)]
    have := Int.fract_lt_one (p.1 * x + p.2 * y)
    push_cast
    nlinarith
  have hcard : (Finset.range (Q ^ 2)).card < S.card := by
    simp only [S, Finset.card_product, Finset.card_range]; nlinarith
  obtain ⟨p, hp, q, hq, hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  simp only [S, Finset.mem_product, Finset.mem_range] at hp hq
  set u := p.1 * x + p.2 * y with hu
  set v := q.1 * x + q.2 * y with hv
  have hclose : |Int.fract u - Int.fract v| < 1 / (Q : ℝ) ^ 2 := by
    have h1 := Nat.floor_le (a := Int.fract u * (Q : ℝ) ^ 2) (by have := Int.fract_nonneg u; positivity)
    have h2 := Nat.lt_floor_add_one (Int.fract u * (Q : ℝ) ^ 2)
    have h3 := Nat.floor_le (a := Int.fract v * (Q : ℝ) ^ 2) (by have := Int.fract_nonneg v; positivity)
    have h4 := Nat.lt_floor_add_one (Int.fract v * (Q : ℝ) ^ 2)
    have he : (⌊Int.fract u * (Q : ℝ) ^ 2⌋₊ : ℝ) = ⌊Int.fract v * (Q : ℝ) ^ 2⌋₊ := by
      have := congrArg (Nat.cast (R := ℝ)) hfe
      simpa [f] using this
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hQ0]; nlinarith
    · rw [lt_div_iff₀ hQ0]; nlinarith
  refine ⟨⌊v⌋ - ⌊u⌋, (p.1 : ℤ) - q.1, (p.2 : ℤ) - q.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hne
    ext <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · have : ((⌊v⌋ - ⌊u⌋ : ℤ) : ℝ) + ((p.1 : ℤ) - (q.1 : ℤ) : ℤ) * x + ((p.2 : ℤ) - (q.2 : ℤ) : ℤ) * y
        = Int.fract u - Int.fract v := by
      simp only [Int.fract, hu, hv]; push_cast; ring
    rw [this]; exact hclose.le

lemma round_step (δ t : ℝ) (hδ : δ ≠ 0) :
    ∃ k : ℤ, |t - k * δ| ≤ |δ| / 2 ∧ |(k : ℝ)| ≤ |t| / |δ| + 1 := by
  refine ⟨round (t / δ), ?_, ?_⟩
  · have h := abs_sub_round (t / δ)
    have : t - round (t / δ) * δ = (t / δ - round (t / δ)) * δ := by field_simp
    rw [this, abs_mul]
    have := abs_nonneg δ
    nlinarith
  · have h := abs_sub_round (t / δ)
    have h2 : |(round (t / δ) : ℝ)| ≤ |t / δ| + |t / δ - round (t / δ)| := by
      have := abs_sub_abs_le_abs_sub ((round (t / δ) : ℝ)) (t / δ)
      rw [abs_sub_comm] at this; linarith
    rw [abs_div] at h2; linarith

lemma lower (h1 : (∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10))) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ h : ℕ, 1 ≤ h → ∀ a b c : ℤ, (b ≠ 0 ∨ c ≠ 0) →
    |b| ≤ (h : ℤ) ^ 10 → |c| ≤ (h : ℤ) ^ 10 → c0 / (h : ℝ) ^ 21 ≤ |(a : ℝ) + b * (Real.logb 2 3) + c * (Real.logb 2 5)| := by
  obtain ⟨C, hC, hH⟩ := h1
  refine ⟨min 1 (C / 216), lt_min one_pos (by positivity), ?_⟩
  intro h hh a b c hbc hb hc
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hp21 : (1 : ℝ) ≤ (h : ℝ) ^ 21 := one_le_pow₀ hhR
  have hp10 : (1 : ℝ) ≤ (h : ℝ) ^ 10 := one_le_pow₀ hhR
  have hbR : |(b : ℝ)| ≤ (h : ℝ) ^ 10 := by exact_mod_cast hb
  have hcR : |(c : ℝ)| ≤ (h : ℝ) ^ 10 := by exact_mod_cast hc
  set L : ℝ := (a : ℝ) + b * (Real.logb 2 3) + c * (Real.logb 2 5) with hLdef
  have hL := abs_nonneg L
  by_cases ha : |a| ≤ 6 * (h : ℤ) ^ 10
  · have h10 : (0 : ℤ) ≤ (h : ℤ) ^ 10 := by positivity
    have hmax : max |a| (max |b| |c|) ≤ 6 * (h : ℤ) ^ 10 :=
      max_le ha (max_le (by linarith) (by linarith))
    have hmax0 : (0 : ℤ) ≤ max |a| (max |b| |c|) := le_max_of_le_left (abs_nonneg a)
    have key := hH a b c (Or.inr hbc)
    rw [form_eq, abs_mul] at key
    have hpow : ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10) ≤ 216 * (h : ℝ) ^ 21 := by
      have h6 : ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ 6 * (h : ℝ) ^ 10 := by exact_mod_cast hmax
      calc ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10)
          ≤ (6 * (h : ℝ) ^ 10) ^ ((21 : ℝ) / 10) :=
            Real.rpow_le_rpow (by exact_mod_cast hmax0) h6 (by norm_num)
        _ = (6 : ℝ) ^ ((21 : ℝ) / 10) * ((h : ℝ) ^ 10) ^ ((21 : ℝ) / 10) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (6 : ℝ) ^ ((21 : ℝ) / 10) * (h : ℝ) ^ 21 := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
            norm_num
        _ ≤ 216 * (h : ℝ) ^ 21 := by
            gcongr
            calc (6 : ℝ) ^ ((21 : ℝ) / 10) ≤ (6 : ℝ) ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 216 := by norm_num
    have hlog : |Real.log 2| ≤ 1 := by
      rw [abs_of_pos (Real.log_pos (by norm_num))]
      have := Real.log_two_lt_d9; linarith
    have hCb : C ≤ |L| * (216 * (h : ℝ) ^ 21) := by
      calc C ≤ |Real.log 2| * |L| * ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10) := key
        _ ≤ 1 * |L| * (216 * (h : ℝ) ^ 21) := by gcongr
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    calc min 1 (C / 216) ≤ C / 216 := min_le_right _ _
      _ ≤ |L| * (h : ℝ) ^ 21 := by rw [div_le_iff₀ (by norm_num)]; linarith
  · push Not at ha
    have haR : 6 * (h : ℝ) ^ 10 < |(a : ℝ)| := by exact_mod_cast ha
    have t1 : |(b : ℝ) * (Real.logb 2 3)| ≤ 2 * (h : ℝ) ^ 10 := by
      rw [abs_mul, abs_of_pos al_pos]; nlinarith [al_lt, abs_nonneg (b : ℝ), al_pos]
    have t2 : |(c : ℝ) * (Real.logb 2 5)| ≤ 3 * (h : ℝ) ^ 10 := by
      rw [abs_mul, abs_of_pos be_pos]; nlinarith [be_lt, abs_nonneg (c : ℝ), be_pos]
    have h3 : |(a : ℝ)| ≤ |L| + |(b : ℝ) * (Real.logb 2 3)| + |(c : ℝ) * (Real.logb 2 5)| := by
      calc |(a : ℝ)| = |L - b * (Real.logb 2 3) - c * (Real.logb 2 5)| := by rw [hLdef]; ring_nf
        _ ≤ |L - b * (Real.logb 2 3)| + |(c : ℝ) * (Real.logb 2 5)| := abs_sub _ _
        _ ≤ |L| + |(b : ℝ) * (Real.logb 2 3)| + |(c : ℝ) * (Real.logb 2 5)| := by gcongr; exact abs_sub _ _
    have h1L : 1 ≤ |L| := by linarith
    calc min 1 (C / 216) / (h : ℝ) ^ 21 ≤ 1 / 1 := by
          apply div_le_div₀ (by norm_num) (min_le_left _ _) (by norm_num) hp21
      _ ≤ |L| := by simpa using h1L

lemma arithA (p c0 d T x B : ℝ) (hp : 1 ≤ p) (hc : 0 < c0) (hd : c0 / p ^ 63 ≤ d)
    (hT : |T| ≤ 1 / 2) (hx : |x| ≤ |T| / d + 1) (hB : |B| ≤ p ^ 30) :
    |x * B| ≤ (1 / (2 * c0) + 1) * p ^ 95 := by
  have hp0 : 0 < p := by linarith
  have dpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hd' : c0 ≤ d * p ^ 63 := by rwa [div_le_iff₀ (by positivity)] at hd
  have e1 : |T| / d ≤ p ^ 63 / (2 * c0) := by
    rw [div_le_div_iff₀ dpos (by positivity)]
    have := mul_le_mul_of_nonneg_right hT hc.le
    nlinarith
  have h63 : (1 : ℝ) ≤ p ^ 63 := one_le_pow₀ hp
  have e2 : |x| ≤ (1 / (2 * c0) + 1) * p ^ 63 := by
    have : p ^ 63 / (2 * c0) = 1 / (2 * c0) * p ^ 63 := by ring
    nlinarith
  have hcoef : 0 ≤ 1 / (2 * c0) + 1 := by positivity
  calc |x * B| = |x| * |B| := abs_mul _ _
    _ ≤ ((1 / (2 * c0) + 1) * p ^ 63) * p ^ 30 := by gcongr
    _ = (1 / (2 * c0) + 1) * p ^ 93 := by ring
    _ ≤ (1 / (2 * c0) + 1) * p ^ 95 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by norm_num)) hcoef

lemma arithB (p c0 kk d1 d2 r x B : ℝ) (hp : 1 ≤ p) (hc : 0 < c0) (hk : 1 ≤ kk)
    (hd1 : d1 ≤ 1 / p ^ 60) (hr : |r| ≤ d1 / 2) (hd2 : c0 / (kk * p ^ 5) ^ 21 ≤ d2)
    (hx : |x| ≤ |r| / d2 + 1) (hB : |B| ≤ (kk * p ^ 5) ^ 10) :
    |x * B| ≤ (kk ^ 31 / (2 * c0) + kk ^ 10) * p ^ 95 := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < kk := by linarith
  have dpos : 0 < d2 := lt_of_lt_of_le (by positivity) hd2
  have hd' : c0 ≤ d2 * (kk ^ 21 * p ^ 105) := by
    rw [div_le_iff₀ (by positivity)] at hd2
    calc c0 ≤ d2 * (kk * p ^ 5) ^ 21 := hd2
      _ = _ := by ring
  have hr' : |r| * (2 * p ^ 60) ≤ 1 := by
    have h1 : |r| ≤ 1 / p ^ 60 / 2 := by linarith
    have h60 : 0 < p ^ 60 := by positivity
    calc |r| * (2 * p ^ 60) ≤ (1 / p ^ 60 / 2) * (2 * p ^ 60) := by gcongr
      _ = 1 := by field_simp
  have e1 : |r| / d2 ≤ kk ^ 21 * p ^ 45 / (2 * c0) := by
    rw [div_le_div_iff₀ dpos (by positivity)]
    have hq : 0 ≤ d2 * (kk ^ 21 * p ^ 45) := by positivity
    calc |r| * (2 * c0) ≤ |r| * (2 * (d2 * (kk ^ 21 * p ^ 105))) := by gcongr
      _ = (|r| * (2 * p ^ 60)) * (d2 * (kk ^ 21 * p ^ 45)) := by ring
      _ ≤ 1 * (d2 * (kk ^ 21 * p ^ 45)) := by gcongr
      _ = kk ^ 21 * p ^ 45 * d2 := by ring
  have e2 : |x| ≤ kk ^ 21 * p ^ 45 / (2 * c0) + 1 := by linarith
  have h45 : (1 : ℝ) ≤ p ^ 45 := one_le_pow₀ hp
  have h50 : p ^ 50 ≤ p ^ 95 := pow_le_pow_right₀ hp (by norm_num)
  calc |x * B| = |x| * |B| := abs_mul _ _
    _ ≤ (kk ^ 21 * p ^ 45 / (2 * c0) + 1) * (kk * p ^ 5) ^ 10 := by gcongr
    _ = kk ^ 31 / (2 * c0) * p ^ 95 + kk ^ 10 * p ^ 50 := by ring
    _ ≤ kk ^ 31 / (2 * c0) * p ^ 95 + kk ^ 10 * p ^ 95 := by gcongr
    _ = _ := by ring

/-- Every real number is approximated within `η / n^100` by `a + b α + c β` with `0 < b, c ≤ n^100`. -/
lemma cover (h1 : (∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10))) (η : ℝ) (hη : 0 < η) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ θ : ℝ,
    ∃ a b c : ℤ, 0 < b ∧ 0 < c ∧ (b : ℝ) ≤ (n : ℝ) ^ 100 ∧ (c : ℝ) ≤ (n : ℝ) ^ 100 ∧
      |(a : ℝ) + b * (Real.logb 2 3) + c * (Real.logb 2 5) - θ| ≤ η / (n : ℝ) ^ 100 := by
  obtain ⟨c0, hc0, hlow⟩ := lower h1
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌈1 / η⌉₊ + 1 := ⟨_, rfl⟩
  have hkη : 1 / η ≤ (k : ℝ) := by
    have := Nat.le_ceil (1 / η); rw [hkdef]; push_cast; linarith
  have hk1 : (1 : ℝ) ≤ k := by rw [hkdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / η⌉₊]
  have hk1' : 1 ≤ k := by exact_mod_cast hk1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (2 * c0) + 1 + (k : ℝ) ^ 31 / (2 * c0) + (k : ℝ) ^ 10 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  refine ⟨⌈2 * K + 4⌉₊ + 1, ?_⟩
  intro n hn θ
  have hnK : 2 * K + 4 ≤ (n : ℝ) := by
    have h0 := Nat.le_ceil (2 * K + 4)
    have h2 : ((⌈2 * K + 4⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hp : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (n : ℝ) := by linarith
  -- first vector, at scale n^30
  obtain ⟨a1, b1, c1, hne1, hb1, hc1, hd1⟩ := pigeon (Real.logb 2 3) (Real.logb 2 5) (n ^ 30) (Nat.one_le_pow _ _ hn1)
  have e30 : (((n ^ 3 : ℕ) : ℤ)) ^ 10 = ((n ^ 30 : ℕ) : ℤ) := by push_cast; ring
  have low1 := hlow (n ^ 3) (Nat.one_le_pow _ _ hn1) a1 b1 c1 hne1 (e30 ▸ hb1) (e30 ▸ hc1)
  obtain ⟨δ1, hδ1⟩ : ∃ δ : ℝ, δ = (a1 : ℝ) + b1 * (Real.logb 2 3) + c1 * (Real.logb 2 5) := ⟨_, rfl⟩
  rw [← hδ1] at hd1 low1
  have hd1' : |δ1| ≤ 1 / (n : ℝ) ^ 60 := by
    have e : (((n ^ 30 : ℕ) : ℝ)) ^ 2 = (n : ℝ) ^ 60 := by push_cast; ring
    rwa [e] at hd1
  have low1' : c0 / (n : ℝ) ^ 63 ≤ |δ1| := by
    have e : (((n ^ 3 : ℕ) : ℝ)) ^ 21 = (n : ℝ) ^ 63 := by push_cast; ring
    rwa [e] at low1
  have hδ1ne : δ1 ≠ 0 := by
    intro h; rw [h, abs_zero] at low1'
    have : 0 < c0 / (n : ℝ) ^ 63 := by positivity
    linarith
  -- second vector, at scale (k n^5)^10
  obtain ⟨a2, b2, c2, hne2, hb2, hc2, hd2⟩ :=
    pigeon (Real.logb 2 3) (Real.logb 2 5) ((k * n ^ 5) ^ 10) (Nat.one_le_pow _ _ (Nat.mul_pos hk1' (pow_pos hn1 5)))
  have low2 := hlow (k * n ^ 5) (Nat.mul_pos hk1' (pow_pos hn1 5)) a2 b2 c2 hne2
    (by exact_mod_cast hb2) (by exact_mod_cast hc2)
  obtain ⟨δ2, hδ2⟩ : ∃ δ : ℝ, δ = (a2 : ℝ) + b2 * (Real.logb 2 3) + c2 * (Real.logb 2 5) := ⟨_, rfl⟩
  rw [← hδ2] at hd2 low2
  have hd2' : |δ2| ≤ 1 / ((k : ℝ) * (n : ℝ) ^ 5) ^ 20 := by
    have e : ((((k * n ^ 5) ^ 10 : ℕ) : ℝ)) ^ 2 = ((k : ℝ) * (n : ℝ) ^ 5) ^ 20 := by push_cast; ring
    rwa [e] at hd2
  have low2' : c0 / ((k : ℝ) * (n : ℝ) ^ 5) ^ 21 ≤ |δ2| := by
    have e : (((k * n ^ 5 : ℕ) : ℝ)) = (k : ℝ) * (n : ℝ) ^ 5 := by push_cast; ring
    rwa [e] at low2
  have hδ2ne : δ2 ≠ 0 := by
    intro h; rw [h, abs_zero] at low2'
    have : 0 < c0 / ((k : ℝ) * (n : ℝ) ^ 5) ^ 21 := by positivity
    linarith
  -- base point
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n ^ 100 / 2 := ⟨_, rfl⟩
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 100 / 2 := by
    have : 2 * m ≤ n ^ 100 := by rw [hm]; omega
    have : (2 : ℝ) * m ≤ (n : ℝ) ^ 100 := by exact_mod_cast this
    linarith
  have hm_ge : (n : ℝ) ^ 100 / 2 - 1 ≤ (m : ℝ) := by
    have : n ^ 100 ≤ 2 * m + 1 := by rw [hm]; omega
    have : (n : ℝ) ^ 100 ≤ 2 * m + 1 := by exact_mod_cast this
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (θ - m * (Real.logb 2 3) - m * (Real.logb 2 5)) - round (θ - m * (Real.logb 2 3) - m * (Real.logb 2 5)) := ⟨_, rfl⟩
  have htabs : |t| ≤ 1 / 2 := by rw [ht]; exact abs_sub_round _
  obtain ⟨k1, hk1a, hk1b⟩ := round_step δ1 t hδ1ne
  obtain ⟨k2, hk2a, hk2b⟩ := round_step δ2 (t - k1 * δ1) hδ2ne
  have B1b := arithA (n : ℝ) c0 |δ1| t k1 b1 hp hc0 low1' htabs hk1b
    (by have : |(b1 : ℝ)| ≤ ((n ^ 30 : ℕ) : ℝ) := by exact_mod_cast hb1
        simpa using this)
  have B1c := arithA (n : ℝ) c0 |δ1| t k1 c1 hp hc0 low1' htabs hk1b
    (by have : |(c1 : ℝ)| ≤ ((n ^ 30 : ℕ) : ℝ) := by exact_mod_cast hc1
        simpa using this)
  have B2b := arithB (n : ℝ) c0 k |δ1| |δ2| (t - k1 * δ1) k2 b2 hp hc0 hk1 hd1' hk1a low2' hk2b
    (by have : |(b2 : ℝ)| ≤ (((k * n ^ 5) ^ 10 : ℕ) : ℝ) := by exact_mod_cast hb2
        simpa using this)
  have B2c := arithB (n : ℝ) c0 k |δ1| |δ2| (t - k1 * δ1) k2 c2 hp hc0 hk1 hd1' hk1a low2' hk2b
    (by have : |(c2 : ℝ)| ≤ (((k * n ^ 5) ^ 10 : ℕ) : ℝ) := by exact_mod_cast hc2
        simpa using this)
  have h95 : K * (n : ℝ) ^ 95 + 1 ≤ (n : ℝ) ^ 100 / 2 - 1 := by
    have h95p : (1 : ℝ) ≤ (n : ℝ) ^ 95 := one_le_pow₀ hp
    have h5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ hp (by norm_num)
    have e : (n : ℝ) ^ 100 = (n : ℝ) ^ 5 * (n : ℝ) ^ 95 := by ring
    have : (2 * K + 4) * (n : ℝ) ^ 95 ≤ (n : ℝ) ^ 100 := by
      rw [e]; gcongr; linarith
    nlinarith
  have hsumb : |(k1 : ℝ) * b1 + k2 * b2| ≤ K * (n : ℝ) ^ 95 := by
    calc |(k1 : ℝ) * b1 + k2 * b2| ≤ |(k1 : ℝ) * b1| + |(k2 : ℝ) * b2| := abs_add_le _ _
      _ ≤ (1 / (2 * c0) + 1) * (n : ℝ) ^ 95 + ((k : ℝ) ^ 31 / (2 * c0) + (k : ℝ) ^ 10) * (n : ℝ) ^ 95 :=
          add_le_add B1b B2b
      _ = K * (n : ℝ) ^ 95 := by rw [hK]; ring
  have hsumc : |(k1 : ℝ) * c1 + k2 * c2| ≤ K * (n : ℝ) ^ 95 := by
    calc |(k1 : ℝ) * c1 + k2 * c2| ≤ |(k1 : ℝ) * c1| + |(k2 : ℝ) * c2| := abs_add_le _ _
      _ ≤ (1 / (2 * c0) + 1) * (n : ℝ) ^ 95 + ((k : ℝ) ^ 31 / (2 * c0) + (k : ℝ) ^ 10) * (n : ℝ) ^ 95 :=
          add_le_add B1c B2c
      _ = K * (n : ℝ) ^ 95 := by rw [hK]; ring
  rw [abs_le] at hsumb hsumc
  refine ⟨round (θ - m * (Real.logb 2 3) - m * (Real.logb 2 5)) + k1 * a1 + k2 * a2, (m : ℤ) + k1 * b1 + k2 * b2,
    (m : ℤ) + k1 * c1 + k2 * c2, ?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((m : ℤ) + k1 * b1 + k2 * b2 : ℤ) := by push_cast; linarith [hsumb.1]
    exact_mod_cast this
  · have : (0 : ℝ) < ((m : ℤ) + k1 * c1 + k2 * c2 : ℤ) := by push_cast; linarith [hsumc.1]
    exact_mod_cast this
  · push_cast; linarith [hsumb.2]
  · push_cast; linarith [hsumc.2]
  · have e : ((round (θ - m * (Real.logb 2 3) - m * (Real.logb 2 5)) + k1 * a1 + k2 * a2 : ℤ) : ℝ)
        + ((m : ℤ) + k1 * b1 + k2 * b2 : ℤ) * (Real.logb 2 3) + ((m : ℤ) + k1 * c1 + k2 * c2 : ℤ) * (Real.logb 2 5) - θ
        = -((t - k1 * δ1) - k2 * δ2) := by
      rw [ht, hδ1, hδ2]; push_cast; ring
    rw [e, abs_neg]
    refine hk2a.trans ?_
    have hkn : (0 : ℝ) < ((k : ℝ) * (n : ℝ) ^ 5) ^ 20 := by positivity
    have e20 : ((k : ℝ) * (n : ℝ) ^ 5) ^ 20 = (k : ℝ) ^ 20 * (n : ℝ) ^ 100 := by ring
    have hk20 : 1 / η ≤ (k : ℝ) ^ 20 := by
      calc 1 / η ≤ (k : ℝ) := hkη
        _ = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ hk1 (by norm_num)
    have hη1 : 1 ≤ η * (k : ℝ) ^ 20 := by
      rw [div_le_iff₀ hη] at hk20; linarith
    calc |δ2| / 2 ≤ (1 / ((k : ℝ) * (n : ℝ) ^ 5) ^ 20) / 2 := by gcongr
      _ = 1 / (2 * (k : ℝ) ^ 20 * (n : ℝ) ^ 100) := by rw [e20]; ring
      _ ≤ η / (n : ℝ) ^ 100 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h100 : 0 < (n : ℝ) ^ 100 := by positivity
          have := mul_le_mul_of_nonneg_right hη1 h100.le
          generalize (n : ℝ) ^ 100 = X at this h100 ⊢
          generalize (k : ℝ) ^ 20 = Y at this ⊢
          linarith

lemma logb_smooth (a b c : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c) = (a : ℝ) + b * (Real.logb 2 3) + c * (Real.logb 2 5) := by
  have h2 : (2 : ℝ) ^ a ≠ 0 := by positivity
  have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
  have h5 : (5 : ℝ) ^ c ≠ 0 := by positivity
  rw [Real.logb_mul (mul_ne_zero h2 h3) h5, Real.logb_mul h2 h3, Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

lemma gap_final (Y y L ε ε' : ℝ) (a b c : ℕ) (hYy : (2 : ℝ) ^ y = Y)
    (hlog : Real.logb 2 ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c) = L) (hyL : y < L)
    (hDle : L - y ≤ ε' / y) (hy1 : 1 ≤ y) (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hε'ε : 2 * ε' ≤ ε) :
    Y < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧ (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / y := by
  have hy0 : 0 < y := by linarith
  have hYpos : 0 < Y := by rw [← hYy]; positivity
  have hspos : (0 : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c := by positivity
  have hs : (2 : ℝ) ^ a * 3 ^ b * 5 ^ c = (2 : ℝ) ^ L := by
    rw [← hlog]; exact (Real.rpow_logb (by norm_num) (by norm_num) hspos).symm
  rw [hs]
  constructor
  · rw [← hYy]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hyL
  · obtain ⟨D, hD⟩ : ∃ D : ℝ, D = L - y := ⟨_, rfl⟩
    rw [← hD] at hDle
    have hD0 : 0 ≤ D := by rw [hD]; linarith
    have hD1 : D ≤ 1 := by
      have : ε' / y ≤ 1 := by rw [div_le_one hy0]; linarith
      linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hexp : (2 : ℝ) ^ D ≤ 1 + 2 * D := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have hx1 : |Real.log 2 * D| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        calc Real.log 2 * D ≤ 1 * 1 := mul_le_mul hl2' hD1 hD0 (by norm_num)
          _ = 1 := by norm_num
      have := Real.abs_exp_sub_one_le hx1
      rw [abs_le] at this
      have h4 : |Real.log 2 * D| ≤ D := by
        rw [abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_left hD0 hl2'
      linarith [this.2]
    have hsY : (2 : ℝ) ^ L = Y * (2 : ℝ) ^ D := by
      rw [← hYy, ← Real.rpow_add (by norm_num), hD]; ring_nf
    rw [hsY]
    have h5 : Y * (2 : ℝ) ^ D ≤ Y * (1 + 2 * D) := by gcongr
    have h6 : Y * (2 * D) ≤ ε * Y / y := by
      have : 2 * D ≤ ε / y := by
        calc 2 * D ≤ 2 * (ε' / y) := by gcongr
          _ = (2 * ε') / y := by ring
          _ ≤ ε / y := by gcongr
      calc Y * (2 * D) ≤ Y * (ε / y) := by gcongr
        _ = ε * Y / y := by ring
    linarith

/-- Short gaps: above every large `Y` there is a 5-smooth number within `ε Y / log₂ Y`. -/
lemma gap (h1 : (∃ C : ℝ, 0 < C ∧ ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    C ≤ |a * Real.log 2 + b * Real.log 3 + c * Real.log 5| *
      ((max |a| (max |b| |c|) : ℤ) : ℝ) ^ ((21 : ℝ) / 10))) (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ,
    (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
    (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y := by
  obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = min ε 1 / 2 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; have := lt_min hε one_pos; positivity
  have hε'1 : ε' ≤ 1 := by rw [hε']; have := min_le_right ε 1; linarith
  have hε'ε : 2 * ε' ≤ ε := by rw [hε']; have := min_le_left ε 1; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ 100 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  obtain ⟨η, hη⟩ : ∃ e : ℝ, e = ε' / (18 * T) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨n0, hn0⟩ := cover h1 η hη0
  refine ⟨2 ^ (6 * (n0 + 1) ^ 100), ?_⟩
  intro Y hY
  have hYpos : (0 : ℝ) < Y := by
    have : 0 < Y := lt_of_lt_of_le (by positivity) hY
    exact_mod_cast this
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.logb 2 Y := ⟨_, rfl⟩
  have hYy : (2 : ℝ) ^ y = Y := by rw [hy]; exact Real.rpow_logb (by norm_num) (by norm_num) hYpos
  have hy_big : (6 : ℝ) * ((n0 : ℝ) + 1) ^ 100 ≤ y := by
    rw [hy, Real.le_logb_iff_rpow_le (by norm_num) hYpos]
    have : ((2 ^ (6 * (n0 + 1) ^ 100) : ℕ) : ℝ) ≤ Y := by exact_mod_cast hY
    have e : (2 : ℝ) ^ ((6 : ℝ) * ((n0 : ℝ) + 1) ^ 100) = ((2 ^ (6 * (n0 + 1) ^ 100) : ℕ) : ℝ) := by
      have e2 : ((6 : ℝ) * ((n0 : ℝ) + 1) ^ 100) = ((6 * (n0 + 1) ^ 100 : ℕ) : ℝ) := by norm_cast
      rw [e2, Real.rpow_natCast]; norm_cast
    exact le_trans (le_of_eq e) this
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hy1 : 1 ≤ y := by
    have : (1 : ℝ) ≤ ((n0 : ℝ) + 1) ^ 100 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n0])
    linarith only [this, hy_big]
  -- choose n with 6 n^100 ≤ y < 6 (n+1)^100
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (y / 6) ^ ((1 : ℝ) / 100) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx100 : x ^ 100 = y / 6 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊x⌋₊ := ⟨_, rfl⟩
  have hnx : (n : ℝ) ≤ x := by rw [hn]; exact Nat.floor_le hx0
  have hxn : x < (n : ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one x
  have hlo : 6 * (n : ℝ) ^ 100 ≤ y := by
    have : (n : ℝ) ^ 100 ≤ x ^ 100 := pow_le_pow_left₀ (by positivity) hnx 100
    linarith only [this, hx100]
  have hhi : y < 6 * ((n : ℝ) + 1) ^ 100 := by
    have : x ^ 100 < ((n : ℝ) + 1) ^ 100 := pow_lt_pow_left₀ hxn hx0 (by norm_num)
    linarith only [this, hx100]
  have hnn0 : n0 ≤ n := by
    have h : ((n0 : ℝ) + 1) ^ 100 < ((n : ℝ) + 1) ^ 100 := by linarith only [hy_big, hhi]
    have h' := lt_of_pow_lt_pow_left₀ 100 (by positivity) h
    have : (n0 : ℝ) < n := by linarith only [h']
    exact_mod_cast this.le
  have hn1 : (1 : ℝ) ≤ n := by
    by_contra hcon
    have hz : n = 0 := by
      have : (n : ℝ) < 1 := not_le.mp hcon
      have : n < 1 := by exact_mod_cast this
      omega
    have h1' : (1 : ℝ) ≤ ((n0 : ℝ) + 1) ^ 100 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n0])
    rw [hz] at hhi; norm_num at hhi; linarith only [hhi, hy_big, h1']
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) ^ 100 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact one_le_pow₀ hn1
  have hN0 : 0 < N := by linarith only [hN1]
  have hyN : y < 6 * T * N := by
    have : ((n : ℝ) + 1) ^ 100 ≤ (2 * (n : ℝ)) ^ 100 := pow_le_pow_left₀ (by positivity) (by linarith only [hn1]) 100
    rw [mul_pow, ← hT, ← hN] at this
    linarith only [this, hhi]
  have hlo' : 6 * N ≤ y := by rw [hN]; exact hlo
  clear hy_big hhi hY hlo
  obtain ⟨a, b, c, hb, hc, hbN, hcN, habs⟩ := hn0 n hnn0 (y + 2 * η / N)
  rw [← hN] at hbN hcN habs
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (a : ℝ) + b * (Real.logb 2 3) + c * (Real.logb 2 5) := ⟨_, rfl⟩
  rw [← hL] at habs
  rw [abs_le] at habs
  have hηN : 0 < η / N := by positivity
  have hL1 : y + η / N ≤ L := by
    have : 2 * η / N = 2 * (η / N) := by ring
    linarith only [habs.1, this]
  have hL2 : L ≤ y + 3 * (η / N) := by
    have : 2 * η / N = 2 * (η / N) := by ring
    linarith only [habs.2, this]
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hapos : (0 : ℝ) < a := by
    have e1 : (b : ℝ) * (Real.logb 2 3) ≤ N * 2 := mul_le_mul hbN al_lt.le al_pos.le hN0.le
    have e2 : (c : ℝ) * (Real.logb 2 5) ≤ N * 3 := mul_le_mul hcN be_lt.le be_pos.le hN0.le
    rw [hL] at hL1
    linarith only [e1, e2, hlo', hL1, hN1, hηN]
  have ha0 : 0 ≤ a := by have : (0 : ℝ) ≤ a := hapos.le; exact_mod_cast this
  have hlog : Real.logb 2 ((2 : ℝ) ^ a.toNat * 3 ^ b.toNat * 5 ^ c.toNat) = L := by
    rw [logb_smooth, hL]
    have ea : ((a.toNat : ℕ) : ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha0
    have eb : ((b.toNat : ℕ) : ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg hb.le
    have ec : ((c.toNat : ℕ) : ℝ) = c := by exact_mod_cast Int.toNat_of_nonneg hc.le
    rw [ea, eb, ec]
  have hyL : y < L := lt_of_lt_of_le (lt_add_of_pos_right y hηN) hL1
  have h3 : 3 * (η / N) ≤ ε' / y := by
    rw [hη, le_div_iff₀ hy0]
    have e : 3 * (ε' / (18 * T) / N) * y = ε' * (y / (6 * T * N)) := by
      field_simp; ring
    rw [e]
    have : y / (6 * T * N) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hyN.le
    calc ε' * (y / (6 * T * N)) ≤ ε' * 1 := by gcongr
      _ = ε' := mul_one _
  have hDle : L - y ≤ ε' / y := (sub_le_iff_le_add'.2 hL2).trans h3
  have := gap_final (Y : ℝ) y L ε ε' a.toNat b.toNat c.toNat hYy hlog hyL hDle hy1 hε'0 hε'1 hε'ε
  rw [← hy]
  exact ⟨a.toNat, b.toNat, c.toNat, this⟩

lemma smooth_mem (a b c : ℕ) : 2 ^ a * 3 ^ b * 5 ^ c ∈ Nat.smoothNumbers 6 := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega

lemma odd_smooth : ∀ m : ℕ, m ∈ Nat.smoothNumbers 6 → Odd m → ∃ b c : ℕ, m = 3 ^ b * 5 ^ c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm ho
    by_cases h1 : m = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, q = m.minFac := ⟨_, rfl⟩
      have hp : q.Prime := hq ▸ Nat.minFac_prime h1
      have hd : q ∣ m := hq ▸ Nat.minFac_dvd m
      have hlt : q < 6 := (Nat.mem_smoothNumbers'.1 hm) _ hp hd
      have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hm
      have hq2 : q ≠ 2 := by
        intro h
        rw [h] at hd
        exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hd)
      obtain ⟨m', hm'⟩ := hd
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h] at hm'; simp at hm'; exact absurd hm' hm0
        · exact h
      have hm'lt : m' < m := by
        have := hp.two_le
        nlinarith
      have hsm' : m' ∈ Nat.smoothNumbers 6 := Nat.mem_smoothNumbers_of_dvd hm ⟨q, by rw [hm']; ring⟩
      have hodd' : Odd m' := Odd.of_dvd_nat ho ⟨q, by rw [hm']; ring⟩
      obtain ⟨b, c, hbc⟩ := ih m' hm'lt hsm' hodd'
      have h35 : q = 3 ∨ q = 5 := by
        have := hp.two_le
        interval_cases q <;> first | omega | exact absurd hp (by decide)
      rcases h35 with h | h
      · exact ⟨b + 1, c, by rw [hm', hbc, h]; ring⟩
      · exact ⟨b, c + 1, by rw [hm', hbc, h]; ring⟩

lemma J_card_le (lo : ℕ) : (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card ≤ lo := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]; omega

lemma J_card_le_of_smooth (lo s : ℕ) (hs : s ∈ Nat.smoothNumbers 6) (h : lo < s) :
    (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card ≤ s - lo := by
  classical
  have : (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))) ⊆ Finset.Ico lo s := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_Ico]
    exact ⟨hn.1.1, hn.2 s hs h⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Nat.card_Ico]

lemma exceptional_mem_J {n : ℕ} (hn : n ∈ exceptional) :
    ∃ b c : ℕ, 3 ^ b * 5 ^ c ≤ n ∧ n ∈ (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ b * 5 ^ c < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ b * 5 ^ c) (2 * (3 ^ b * 5 ^ c)))) := by
  classical
  obtain ⟨lo, hi, hlo, hhi, hodd, hmem, hno⟩ := hn
  obtain ⟨b, c, hbc⟩ := odd_smooth lo hlo hodd
  rw [Set.mem_Ico] at hmem
  have hlo0 : 0 < lo := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hlo)
  have key : ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m := by
    intro m hm hlm
    have := hno m hm
    rw [Set.mem_Ioo] at this
    have : hi ≤ m := by
      by_contra hcon
      exact this ⟨hlm, not_le.mp hcon⟩
    omega
  have h2 : 2 * lo ∈ Nat.smoothNumbers 6 :=
    Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt (by norm_num) (by norm_num)) hlo
  refine ⟨b, c, hbc ▸ hmem.1, ?_⟩
  rw [← hbc]
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hmem.1, key _ h2 (by omega)⟩, key⟩

/-- Geometric sum of the terms `u 5^c` below `N`. -/
lemma geo (u N : ℝ) (hu : 0 < u) (hN : 0 ≤ N) (B : ℕ) :
    ∑ c ∈ Finset.range B, (if u * 5 ^ c < N then u * 5 ^ c else 0) ≤ 5 / 4 * N := by
  have hfull : ∀ B : ℕ, ∑ c ∈ Finset.range B, u * (5 : ℝ) ^ c ≤ u * 5 ^ B / 4 := by
    intro B
    induction B with
    | zero => simp; positivity
    | succ B ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  induction B with
  | zero => simp; positivity
  | succ B ih =>
    rw [Finset.sum_range_succ]
    by_cases h : u * 5 ^ B < N
    · rw [if_pos h]
      have h1 : ∑ c ∈ Finset.range B, (if u * (5 : ℝ) ^ c < N then u * 5 ^ c else 0)
          ≤ ∑ c ∈ Finset.range B, u * (5 : ℝ) ^ c := by
        apply Finset.sum_le_sum
        intro c _
        split_ifs
        · exact le_rfl
        · positivity
      have h2 := hfull B
      linarith
    · rw [if_neg h]; linarith


lemma card_le_sum (N : ℕ) [DecidablePred (· ∈ exceptional)] :
    ((range N).filter (· ∈ exceptional)).card ≤ ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2)))).card := by
  classical
  have hsub : (range N).filter (· ∈ exceptional) ⊆ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).biUnion (fun p => (@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2))))) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    obtain ⟨b, c, hle, hJ⟩ := exceptional_mem_J hn.2
    rw [mem_biUnion]
    refine ⟨(b, c), ?_, hJ⟩
    have hlt : 3 ^ b * 5 ^ c < N := lt_of_le_of_lt hle hn.1
    have hB : ∀ e : ℕ, 2 ^ e < N → e < Nat.log 2 N + 1 := by
      intro e he
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_trans he this)
    have h5 : 0 < 5 ^ c := by positivity
    have h3 : 0 < 3 ^ b := by positivity
    have hb : 2 ^ b < N := by
      calc 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
        _ ≤ 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_right _ h5
        _ < N := hlt
    have hc : 2 ^ c < N := by
      calc 2 ^ c ≤ 5 ^ c := Nat.pow_le_pow_left (by norm_num) c
        _ ≤ 3 ^ b * 5 ^ c := Nat.le_mul_of_pos_left _ h3
        _ < N := hlt
    rw [mem_filter, mem_product, mem_range, mem_range]
    exact ⟨⟨hB b hb, hB c hc⟩, hlt⟩
  exact (card_le_card hsub).trans card_biUnion_le

lemma J_card_gap (ε : ℝ) (Y0 : ℕ)
    (hY0 : ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ, (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
      (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)
    (lo : ℕ) (hlo : Y0 ≤ lo) : ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ ε * lo / Real.logb 2 lo := by
  obtain ⟨a, b, c, h1, h2⟩ := hY0 lo hlo
  have hS : lo < 2 ^ a * 3 ^ b * 5 ^ c := by exact_mod_cast h1
  have h3 := J_card_le_of_smooth lo _ (smooth_mem a b c) hS
  have h4 : ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ ((2 ^ a * 3 ^ b * 5 ^ c - lo : ℕ) : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_sub hS.le] at h4
  push_cast at h4
  linarith

/-- Bound for one term: `w^4` plays the role of `√N`, and `l = log₂ N`. -/
lemma term_bound (ε : ℝ) (hε : 0 < ε) (Y0 : ℕ)
    (hY0 : ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ, (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
      (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)
    (N : ℕ) (hN4 : 4 ≤ N) (hNY : Y0 * Y0 ≤ N) (w : ℝ) (hw : 0 ≤ w) (hw8 : w ^ 8 = N) (lo : ℕ) :
    ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ w ^ 4 + 2 * ε / Real.logb 2 N * lo := by
  have hNpos : (0 : ℝ) < N := by have : 0 < N := by omega
                                 exact_mod_cast this
  have hl : 1 ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hNpos]
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    simpa using (by linarith : (2 : ℝ) ≤ N)
  have hl0 : 0 < Real.logb 2 N := by linarith
  have hlo0 : (0 : ℝ) ≤ lo := Nat.cast_nonneg lo
  by_cases hcase : lo * lo < N
  · have h1 : ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, lo < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (lo) (2 * (lo)))).card : ℝ) ≤ lo := by exact_mod_cast J_card_le lo
    have h2 : (lo : ℝ) ≤ w ^ 4 := by
      by_contra hcon
      push Not at hcon
      have : (w ^ 4) ^ 2 < (lo : ℝ) ^ 2 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
      have e : (w ^ 4) ^ 2 = N := by rw [← hw8]; ring
      have : (N : ℝ) < (lo : ℝ) * lo := by rw [e] at this; nlinarith
      have : N < lo * lo := by exact_mod_cast this
      omega
    have h3 : 0 ≤ 2 * ε / Real.logb 2 N * lo := by positivity
    linarith
  · push Not at hcase
    have hloY : Y0 ≤ lo := by
      by_contra hcon
      push Not at hcon
      have : lo * lo < Y0 * Y0 := Nat.mul_self_lt_mul_self hcon
      omega
    have hlo2 : 2 ≤ lo := by
      by_contra hcon
      push Not at hcon
      have : lo * lo ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hlopos : (0 : ℝ) < lo := by have : 0 < lo := by omega
                                     exact_mod_cast this
    have h1 := J_card_gap ε Y0 hY0 lo hloY
    have hlog : Real.logb 2 N ≤ 2 * Real.logb 2 lo := by
      have : (N : ℝ) ≤ (lo : ℝ) ^ 2 := by
        have : (N : ℝ) ≤ ((lo * lo : ℕ) : ℝ) := by exact_mod_cast hcase
        push_cast at this; nlinarith
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hNpos this
      rwa [Real.logb_pow] at h
    have hlolog : 0 < Real.logb 2 lo := by linarith
    have h2 : ε * lo / Real.logb 2 lo ≤ 2 * ε / Real.logb 2 N * lo := by
      rw [div_le_iff₀ hlolog]
      have e : 2 * ε / Real.logb 2 N * lo * Real.logb 2 lo
          = ε * lo * (2 * Real.logb 2 lo / Real.logb 2 N) := by field_simp
      rw [e]
      have : 1 ≤ 2 * Real.logb 2 lo / Real.logb 2 N := by rw [le_div_iff₀ hl0]; linarith
      have hε' : 0 ≤ ε * lo := by positivity
      nlinarith
    have h3 : 0 ≤ w ^ 4 := by positivity
    linarith


lemma sum_lo_le (N : ℕ) :
    ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * (5 / 4 * N) := by
  rw [sum_filter, sum_product]
  have hinner : ∀ b ∈ range (Nat.log 2 N + 1),
      ∑ c ∈ range (Nat.log 2 N + 1),
        (if 3 ^ (b, c).1 * 5 ^ (b, c).2 < N then ((3 ^ (b, c).1 * 5 ^ (b, c).2 : ℕ) : ℝ) else 0)
        ≤ 5 / 4 * N := by
    intro b _
    have hgeo := geo ((3 : ℝ) ^ b) N (by positivity) (Nat.cast_nonneg N) (Nat.log 2 N + 1)
    refine le_trans (le_of_eq ?_) hgeo
    apply sum_congr rfl
    intro c _
    have hiff : (3 ^ b * 5 ^ c < N) ↔ ((3 : ℝ) ^ b * 5 ^ c < (N : ℝ)) := by
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    by_cases h : 3 ^ b * 5 ^ c < N
    · rw [if_pos h, if_pos (hiff.1 h)]; push_cast; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  calc _ ≤ ∑ _b ∈ range (Nat.log 2 N + 1), (5 / 4 * (N : ℝ)) := sum_le_sum hinner
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma card_P_le (N : ℕ) : ((((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
  have : (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card ≤ (Nat.log 2 N + 1) * (Nat.log 2 N + 1) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_range]
  exact_mod_cast this

lemma count_bound (hg : (∀ ε : ℝ, 0 < ε → ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ,
    (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
    (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)) (ε : ℝ) (hε : 0 < ε) [DecidablePred (· ∈ exceptional)] :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (((range N).filter (· ∈ exceptional)).card : ℝ) ≤ 6 * ε * N := by
  obtain ⟨Y0, hY0⟩ := hg ε hε
  refine ⟨max (max 4 (Y0 * Y0)) ⌈(1024 / ε) ^ 8⌉₊, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNY : Y0 * Y0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : (1024 / ε) ^ 8 ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil ((1024 / ε) ^ 8)
    have h2 : ((⌈(1024 / ε) ^ 8⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have hNR4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (N : ℝ) ^ ((1 : ℝ) / 8) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; positivity
  have hw8 : w ^ 8 = N := by
    rw [hwdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hwbig : 1024 / ε ≤ w := by
    by_contra hcon
    push Not at hcon
    have : w ^ 8 < (1024 / ε) ^ 8 := pow_lt_pow_left₀ hcon hw0.le (by norm_num)
    linarith
  have hw1 : 1 ≤ w := by
    by_contra hcon
    push Not at hcon
    have : w ^ 8 < 1 ^ 8 := pow_lt_pow_left₀ hcon hw0.le (by norm_num)
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.logb 2 N := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_logb_iff_rpow_le (by norm_num) hNpos]
    simpa using (by linarith : (2 : ℝ) ≤ N)
  have hl16 : l ≤ 16 * w := by
    have hlogw : Real.log N = 8 * Real.log w := by
      rw [hwdef, Real.log_rpow hNpos]; ring
    have h1 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw0
    have h2 : (0.5 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    rw [hl, Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((Nat.log 2 N + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hB2 : B ≤ 2 * l := by
    have := Real.natLog_le_logb N 2
    rw [hB, hl]; push_cast at this ⊢; linarith
  have h1 : (((range N).filter (· ∈ exceptional)).card : ℝ)
      ≤ ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2)))).card : ℝ) := by
    exact_mod_cast card_le_sum N
  have h2 : ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((@Finset.filter ℕ (fun n => ∀ m ∈ Nat.smoothNumbers 6, 3 ^ p.1 * 5 ^ p.2 < m → n < m) (fun _ => Classical.propDecidable _) (Finset.Ico (3 ^ p.1 * 5 ^ p.2) (2 * (3 ^ p.1 * 5 ^ p.2)))).card : ℝ)
      ≤ ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), (w ^ 4 + 2 * ε / l * ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ)) := by
    apply sum_le_sum
    intro p _
    rw [hl]
    exact term_bound ε hε Y0 hY0 N hN4 hNY w hw0.le hw8 _
  have h3 : ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), (w ^ 4 + 2 * ε / l * ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ))
      = (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card * w ^ 4 + 2 * ε / l * ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
  have h4 := card_P_le N
  have h5 := sum_lo_le N
  rw [← hB] at h4 h5
  have hl0 : 0 < l := by linarith
  have hw4 : 0 ≤ w ^ 4 := by positivity
  have hc : 0 ≤ 2 * ε / l := by positivity
  have t1 : ((((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card : ℝ) * w ^ 4 ≤ ε * N := by
    calc ((((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)).card : ℝ) * w ^ 4 ≤ (B * B) * w ^ 4 := by gcongr
      _ ≤ ((2 * l) * (2 * l)) * w ^ 4 := by gcongr
      _ ≤ ((2 * (16 * w)) * (2 * (16 * w))) * w ^ 4 := by gcongr
      _ = 1024 * w ^ 6 := by ring
      _ ≤ (ε * w ^ 2) * w ^ 6 := by
          gcongr
          have : 1024 ≤ ε * w := by rw [div_le_iff₀ hε] at hwbig; linarith
          nlinarith
      _ = ε * w ^ 8 := by ring
      _ = ε * N := by rw [hw8]
  have t2 : 2 * ε / l * ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ) ≤ 5 * ε * N := by
    calc 2 * ε / l * ∑ p ∈ (((range (Nat.log 2 N + 1)) ×ˢ (range (Nat.log 2 N + 1))).filter (fun p : ℕ × ℕ => 3 ^ p.1 * 5 ^ p.2 < N)), ((3 ^ p.1 * 5 ^ p.2 : ℕ) : ℝ)
        ≤ 2 * ε / l * (B * (5 / 4 * N)) := by gcongr
      _ ≤ 2 * ε / l * ((2 * l) * (5 / 4 * N)) := by gcongr
      _ = 5 * ε * N := by field_simp; ring
  linarith

theorem main_of_gap (hg : (∀ ε : ℝ, 0 < ε → ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y → ∃ a b c : ℕ,
    (Y : ℝ) < (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ∧
    (2 : ℝ) ^ a * 3 ^ b * 5 ^ c ≤ Y + ε * Y / Real.logb 2 Y)) : Filter.Tendsto exceptionalProportion Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨N0, hN0⟩ := count_bound hg (e / 12) (by positivity)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have h := hN0 N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [Real.dist_eq, sub_zero]
  unfold exceptionalProportion
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  calc (((range N).filter (· ∈ exceptional)).card : ℝ) ≤ 6 * (e / 12) * N := by convert h
    _ < e * N := by nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_468790.main := by
  intro h1 h2
  exact main_of_gap (fun ε hε => gap (h12_of h1 h2) ε hε)

end OMA.R_mo_468790_R2
