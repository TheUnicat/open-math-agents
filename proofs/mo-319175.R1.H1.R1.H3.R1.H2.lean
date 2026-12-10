import OMAReductions.R_mo_319175_R1_H1_R1_H3_R1

-- Problem: step H2 of mo-319175.R1.H1.R1.H3.R1 (Chebyshev bound for Gaussian primes)
-- Credit: @TheUnicat
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Chebyshev bound for Gaussian primes
-/

open Finset
open Classical

namespace MoatLeaf

/-- Dyadic Chebyshev bound for rational primes, from `primorial n < 4 ^ n`. -/
lemma rat_cheb (j : ℕ) : j * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) ≤ 16 * 2 ^ j := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hc : #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) ≤ 2 ^ (j + 1) + 1 :=
      (card_filter_le _ _).trans (by simp)
    interval_cases j
    · simp
    · norm_num at hc ⊢; omega
  -- h = j / 2 ≥ 1
  obtain ⟨h, hh⟩ : ∃ h, h = j / 2 := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := by omega
  have hsplit := card_filter_add_card_filter_not (s := (range (2 ^ (j + 1) + 1)).filter Nat.Prime)
    (fun p => 2 ^ h < p)
  have hsmall : #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => ¬ 2 ^ h < p)) ≤
      2 ^ h + 1 := by
    have hsub : ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => ¬ 2 ^ h < p) ⊆
        range (2 ^ h + 1) := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_range]
      omega
    exact (card_le_card hsub).trans (by simp)
  have hbig : h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p)) <
      2 * 2 ^ (j + 1) := by
    have h1 : (2 ^ h) ^ #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
        (fun p => 2 ^ h < p)) ≤
        ∏ p ∈ ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p), p := by
      rw [← prod_const]
      apply prod_le_prod'
      intro p hp
      rw [mem_filter] at hp
      exact hp.2.le
    have h2 : ∏ p ∈ ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p), p ≤
        primorial (2 ^ (j + 1)) := by
      unfold primorial
      apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      intro p hp _
      rw [mem_filter] at hp
      exact hp.2.one_lt.le
    have h3 := primorial_lt_four_pow (2 ^ (j + 1)) (by positivity)
    have h4 : (2 : ℕ) ^ (h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
        (fun p => 2 ^ h < p))) < 2 ^ (2 * 2 ^ (j + 1)) := by
      calc (2 : ℕ) ^ (h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
            (fun p => 2 ^ h < p))) = (2 ^ h) ^ #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
            (fun p => 2 ^ h < p)) := pow_mul _ _ _
        _ ≤ primorial (2 ^ (j + 1)) := h1.trans h2
        _ < 4 ^ (2 ^ (j + 1)) := h3
        _ = 2 ^ (2 * 2 ^ (j + 1)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
  have hx1 : h < 2 ^ h := Nat.lt_two_pow_self
  have hx2 : 2 ^ h * 2 ^ h ≤ 2 ^ j := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx3 : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh1
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hj3 : j ≤ 3 * h := by omega
  have hj2 : j ≤ 2 * h + 1 := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ h := ⟨_, rfl⟩
  rw [← hx] at hsmall hx1 hx2 hx3 hsplit hbig
  obtain ⟨B, hB⟩ : ∃ B, B = #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
    (fun p => x < p)) := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
    (fun p => ¬ x < p)) := ⟨_, rfl⟩
  rw [← hB] at hbig hsplit
  rw [← hSm] at hsmall hsplit
  rw [← hsplit, mul_add]
  have a1 : j * B ≤ 3 * h * B := Nat.mul_le_mul_right B hj3
  have a2 : j * Sm ≤ (2 * h + 1) * (x + 1) := Nat.mul_le_mul hj2 hsmall
  have a3 : (2 * h + 1) * (x + 1) ≤ 2 * x * (x + 1) := Nat.mul_le_mul_right _ (by omega)
  have a4 : 2 * x * (x + 1) ≤ 3 * (x * x) := by nlinarith
  rw [hpow] at hbig
  have a5 : 3 * h * B = 3 * (h * B) := by ring
  linarith

/-- Norm of a Gaussian integer as a natural number. -/
def nn (z : GaussianInt) : ℕ := (Zsqrtd.norm z).natAbs

lemma nn_mul (a b : GaussianInt) : nn (a * b) = nn a * nn b := by
  unfold nn; rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma nn_natCast (q : ℕ) : nn (q : GaussianInt) = q * q := by
  unfold nn; rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast]

lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := Zsqrtd.norm_nonneg (by norm_num) z

lemma norm_eq_nn (z : GaussianInt) : Zsqrtd.norm z = ((nn z : ℕ) : ℤ) := by
  unfold nn; rw [Int.natAbs_of_nonneg (gnorm_nonneg z)]

/-- The nine Gaussian integers with coordinates in `[-1, 1]`. -/
noncomputable def ebox1 : Finset GaussianInt :=
  ((Icc (-1 : ℤ) 1) ×ˢ (Icc (-1 : ℤ) 1)).image (fun t : ℤ × ℤ => (⟨t.1, t.2⟩ : GaussianInt))

lemma card_ebox1 : #ebox1 ≤ 9 := by
  unfold ebox1
  refine card_image_le.trans ?_
  rw [card_product]; simp

lemma mem_ebox1 {u : GaussianInt} (hu : Zsqrtd.norm u = 1) : u ∈ ebox1 := by
  have h : u.re * u.re + u.im * u.im = 1 := by
    have := hu
    simp [Zsqrtd.norm_def] at this
    linarith
  have h1 : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg u.im]
  have h2 : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg u.re]
  exact mem_image.2 ⟨(u.re, u.im), mem_product.2 ⟨mem_Icc.2 h1, mem_Icc.2 h2⟩, Zsqrtd.ext rfl rfl⟩

lemma mul_star_of_norm_one {e : GaussianInt} (h : Zsqrtd.norm e = 1) : e * star e = 1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, h]; simp

/-- At most 18 Gaussian primes divide a rational prime. -/
lemma fiber (q : ℕ) : ∃ F : Finset GaussianInt, #F ≤ 18 ∧
    (q.Prime → ∀ π : GaussianInt, Prime π → π ∣ (q : GaussianInt) → π ∈ F) := by
  by_cases hex : ∃ π₁ : GaussianInt, Prime π₁ ∧ π₁ ∣ (q : GaussianInt)
  · obtain ⟨π₁, hp₁, c₁, hc₁⟩ := hex
    refine ⟨ebox1.image (fun u => π₁ * u) ∪ ebox1.image (fun u => c₁ * u), ?_, ?_⟩
    · calc #(ebox1.image (fun u => π₁ * u) ∪ ebox1.image (fun u => c₁ * u))
          ≤ #(ebox1.image (fun u => π₁ * u)) + #(ebox1.image (fun u => c₁ * u)) :=
            card_union_le _ _
        _ ≤ 9 + 9 := add_le_add (card_image_le.trans card_ebox1) (card_image_le.trans card_ebox1)
    · intro hq π hπ hdvd
      have hn : nn π₁ * nn c₁ = q * q := by rw [← nn_mul, ← hc₁, nn_natCast]
      have hdvd' : π ∣ π₁ * c₁ := hc₁ ▸ hdvd
      rcases hπ.dvd_or_dvd hdvd' with h | h
      · obtain ⟨u, hu⟩ := hπ.associated_of_dvd hp₁ h
        have hnu : Zsqrtd.norm (u : GaussianInt) = 1 :=
          (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit
        have h1 := mul_star_of_norm_one hnu
        have e : π = π₁ * star (u : GaussianInt) := by
          calc π = π * ((u : GaussianInt) * star (u : GaussianInt)) := by rw [h1, mul_one]
            _ = π₁ * star (u : GaussianInt) := by rw [← mul_assoc, hu]
        rw [e]
        exact mem_union_left _ (mem_image.2 ⟨star (u : GaussianInt),
          mem_ebox1 (by rw [Zsqrtd.norm_conj]; exact hnu), rfl⟩)
      · obtain ⟨e, he⟩ := h
        have hdiv : ∀ ρ : GaussianInt, Prime ρ → ρ ∣ (q : GaussianInt) → q ∣ nn ρ := by
          rintro ρ hρ ⟨d, hd⟩
          have h1 : nn ρ ∣ q ^ 2 := ⟨nn d, by rw [← nn_mul, ← hd, nn_natCast, pow_two]⟩
          obtain ⟨m, _, hmeq⟩ := (Nat.dvd_prime_pow hq).1 h1
          have hne1 : nn ρ ≠ 1 := fun h => hρ.not_unit (Zsqrtd.norm_eq_one_iff.1 h)
          rcases m with _ | m
          · rw [pow_zero] at hmeq; exact absurd hmeq hne1
          · rw [hmeq, pow_succ]; exact dvd_mul_left _ _
        obtain ⟨s, hs⟩ := hdiv π₁ hp₁ ⟨c₁, hc₁⟩
        obtain ⟨t, ht⟩ := hdiv π hπ hdvd
        have hprod : nn π₁ * (nn π * nn e) = q * q := by rw [← nn_mul, ← he]; exact hn
        have hq0 := hq.pos
        have hste : s * t * nn e = 1 := by
          have h2 : q * q * (s * t * nn e) = q * q * 1 := by
            rw [hs, ht] at hprod
            calc q * q * (s * t * nn e) = q * s * (q * t * nn e) := by ring
              _ = q * q := hprod
              _ = q * q * 1 := (mul_one _).symm
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq0 hq0) h2
        have hne : nn e = 1 := Nat.dvd_one.1 ⟨s * t, by rw [mul_comm]; exact hste.symm⟩
        have hnorm : Zsqrtd.norm e = 1 := by rw [norm_eq_nn, hne]; rfl
        have h1 := mul_star_of_norm_one hnorm
        have e' : π = c₁ * star e := by rw [he, mul_assoc, h1, mul_one]
        rw [e']
        exact mem_union_right _ (mem_image.2 ⟨star e,
          mem_ebox1 (by rw [Zsqrtd.norm_conj]; exact hnorm), rfl⟩)
  · exact ⟨∅, by simp, fun _ π hπ hd => absurd ⟨π, hπ, hd⟩ hex⟩

/-- **Chebyshev bound for Gaussian primes**, in dyadic form. -/
theorem cheb_gauss : ∃ C : ℕ, ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
    Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞) := by
  choose F hF using fiber
  refine ⟨288, fun j => ?_⟩
  have hsub : {p : GaussianInt | Prime p ∧ Zsqrtd.norm p ≤ 2 ^ (j + 1)} ⊆
      ((((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F : Finset GaussianInt) :
        Set GaussianInt) := by
    rintro π ⟨hπ, hn⟩
    have hnn0 : nn π ≠ 0 := by
      intro h
      have h1 := Zsqrtd.norm_eq_one_iff (x := π)
      have h2 : Zsqrtd.norm π = 0 := by rw [norm_eq_nn, h]; rfl
      exact hπ.ne_zero ((Zsqrtd.norm_eq_zero_iff (by norm_num) π).1 h2)
    have hcast : ((nn π : ℕ) : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj, norm_eq_nn]; push_cast; rfl
    have hdvd : π ∣ ((nn π).primeFactorsList.map (fun q : ℕ => (q : GaussianInt))).prod := by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hnn0, hcast]
      exact dvd_mul_right _ _
    obtain ⟨a, ha, hda⟩ := hπ.dvd_prod_iff.1 hdvd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqle : q ≤ nn π := Nat.le_of_dvd (Nat.pos_of_ne_zero hnn0) (Nat.dvd_of_mem_primeFactorsList hq)
    have hle : nn π ≤ 2 ^ (j + 1) := by
      have : ((nn π : ℕ) : ℤ) ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by rw [← norm_eq_nn]; exact_mod_cast hn
      exact_mod_cast this
    exact mem_coe.2 (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_range.2 (by omega), hqp⟩,
      (hF q).2 hqp π hπ hda⟩)
  have hcard : #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) ≤
      18 * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) := by
    refine card_biUnion_le.trans ?_
    calc ∑ q ∈ (range (2 ^ (j + 1) + 1)).filter Nat.Prime, #(F q)
        ≤ ∑ _q ∈ (range (2 ^ (j + 1) + 1)).filter Nat.Prime, 18 := sum_le_sum (fun q _ => (hF q).1)
      _ = 18 * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) := by
          rw [sum_const, smul_eq_mul, mul_comm]
  have hnat : j * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) ≤ 288 * 2 ^ j := by
    calc j * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F)
        ≤ j * (18 * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime)) := Nat.mul_le_mul_left _ hcard
      _ = 18 * (j * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime)) := by ring
      _ ≤ 18 * (16 * 2 ^ j) := Nat.mul_le_mul_left _ (rat_cheb j)
      _ = 288 * 2 ^ j := by ring
  calc (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧ Zsqrtd.norm p ≤ 2 ^ (j + 1)}
      ≤ (j : ℕ∞) * (#(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) : ℕ∞) := by
        refine mul_le_mul' le_rfl ?_
        refine (Set.encard_le_encard hsub).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
    _ = ((j * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) : ℕ) : ℕ∞) := by
        push_cast; rfl
    _ ≤ ((288 * 2 ^ j : ℕ) : ℕ∞) := by exact_mod_cast hnat

end MoatLeaf

theorem OMA.solution : OMA.R_mo_319175_R1_H1_R1_H3_R1.H2 := MoatLeaf.cheb_gauss
