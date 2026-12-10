import OMAReductions.R_mo_319175_R1_H1_R1

-- Problem: step H1 of mo-319175.R1.H1.R1 (small primes)
-- Credit: @TheUnicat
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Small primes: at most 3/5 of a box is divisible by `p²` with `N(p) ≤ 64 K²`
-/

open Finset
open Classical

namespace MoatLeaf

lemma norm_eq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [norm_eq]; positivity

lemma gnorm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < Zsqrtd.norm z :=
  GaussianInt.norm_pos.2 hz

lemma eq_zero_of_dvd_of_abs_lt {m x : ℤ} (hm : 0 < m) (h1 : m ∣ x) (h2 : |x| < m) : x = 0 := by
  obtain ⟨k, rfl⟩ := h1
  have hk : k = 0 := by
    by_contra hk
    have h3 : 1 ≤ |k| := Int.one_le_abs hk
    rw [abs_mul, abs_of_pos hm] at h2
    nlinarith
  rw [hk, mul_zero]

lemma div_eq_lt {g a c : ℕ} (hg : 0 < g) (h : a / g = c / g) : c < a + g := by
  have h1 := Nat.div_mul_le_self a g
  have h2 := Nat.lt_div_mul_add (a := c) hg
  rw [← h] at h2
  omega

/-- The points of the `K × K` box with corner `(K a, K c)`. -/
noncomputable def boxF (K : ℕ) (a c : ℤ) : Finset GaussianInt :=
  ((Ico ((K : ℤ) * a) ((K : ℤ) * a + K)) ×ˢ (Ico ((K : ℤ) * c) ((K : ℤ) * c + K))).image
    (fun t : ℤ × ℤ => (⟨t.1, t.2⟩ : GaussianInt))

lemma mem_boxF {K : ℕ} {a c : ℤ} {z : GaussianInt} : z ∈ boxF K a c ↔
    (K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * a + K ∧ (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * c + K := by
  unfold boxF
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.1 h
    rw [mem_product, mem_Ico, mem_Ico] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact mem_image.2 ⟨(z.re, z.im), mem_product.2 ⟨mem_Ico.2 ⟨h1, h2⟩, mem_Ico.2 ⟨h3, h4⟩⟩,
      Zsqrtd.ext rfl rfl⟩

/-- A set of box points whose rows are `e` apart and whose points in a row are `d` apart. -/
lemma count_rows {K : ℕ} {a c : ℤ} {d e : ℕ} (hd : 0 < d) (he : 0 < e) {T : Finset GaussianInt}
    (hT : T ⊆ boxF K a c) (hrow : ∀ z ∈ T, ∀ z' ∈ T, (e : ℤ) ∣ z'.im - z.im)
    (hcol : ∀ z ∈ T, ∀ z' ∈ T, z.im = z'.im → (d : ℤ) ∣ z'.re - z.re) :
    #T ≤ ((K - 1) / e + 1) * ((K - 1) / d + 1) := by
  have hmaps : ∀ z ∈ T, ((z.im - (K : ℤ) * c).toNat / e, (z.re - (K : ℤ) * a).toNat / d) ∈
      range ((K - 1) / e + 1) ×ˢ range ((K - 1) / d + 1) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := mem_boxF.1 (hT hz)
    refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)),
      mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))⟩ <;> omega
  have hinj : Set.InjOn (fun z : GaussianInt =>
      ((z.im - (K : ℤ) * c).toNat / e, (z.re - (K : ℤ) * a).toNat / d)) (T : Set GaussianInt) := by
    intro z hz z' hz' heq
    have hz1 := mem_boxF.1 (hT (by exact_mod_cast hz))
    have hz2 := mem_boxF.1 (hT (by exact_mod_cast hz'))
    have e1 := (Prod.mk.inj heq).1
    have e2 := (Prod.mk.inj heq).2
    have c1 := div_eq_lt he e1
    have c2 := div_eq_lt he e1.symm
    have c3 := div_eq_lt hd e2
    have c4 := div_eq_lt hd e2.symm
    have him : z'.im - z.im = 0 := by
      apply eq_zero_of_dvd_of_abs_lt (by exact_mod_cast he : (0 : ℤ) < e)
        (hrow z (by exact_mod_cast hz) z' (by exact_mod_cast hz'))
      rw [abs_lt]; constructor <;> omega
    have him' : z.im = z'.im := by omega
    have hre : z'.re - z.re = 0 := by
      apply eq_zero_of_dvd_of_abs_lt (by exact_mod_cast hd : (0 : ℤ) < d)
        (hcol z (by exact_mod_cast hz) z' (by exact_mod_cast hz') him')
      rw [abs_lt]; constructor <;> omega
    exact Zsqrtd.ext (by omega) him'
  have := card_le_card_of_injOn _ hmaps hinj
  simpa using this

/-- Multiples of `β ≠ 0`: rows are `e` apart, points in a row are `d` apart, and `N(β) ≤ d e`. -/
lemma lattice_rows {β : GaussianInt} (hβ : β ≠ 0) : ∃ d e : ℕ, 0 < d ∧ 0 < e ∧
    Zsqrtd.norm β ≤ (d : ℤ) * e ∧
    (∀ x y : ℤ, β ∣ (⟨x, y⟩ : GaussianInt) → (e : ℤ) ∣ y) ∧
    (∀ x x' y : ℤ, β ∣ (⟨x, y⟩ : GaussianInt) → β ∣ (⟨x', y⟩ : GaussianInt) →
      (d : ℤ) ∣ x' - x) := by
  have hnpos := gnorm_pos hβ
  have hβn : β ∣ ((Zsqrtd.norm β : ℤ) : GaussianInt) := by
    rw [Zsqrtd.norm_eq_mul_conj]; exact dvd_mul_right _ _
  -- the smallest positive integer divisible by `β`
  have hPd : ∃ d : ℕ, 0 < d ∧ β ∣ ((d : ℤ) : GaussianInt) :=
    ⟨(Zsqrtd.norm β).toNat, by omega, by rw [Int.toNat_of_nonneg hnpos.le]; exact hβn⟩
  -- the smallest positive height of a multiple of `β`
  have hPe : ∃ e : ℕ, 0 < e ∧ ∃ x : ℤ, β ∣ (⟨x, (e : ℤ)⟩ : GaussianInt) := by
    refine ⟨(Zsqrtd.norm β).toNat, by omega, 0, ?_⟩
    rw [Int.toNat_of_nonneg hnpos.le]
    have e : (⟨0, Zsqrtd.norm β⟩ : GaussianInt) =
        (⟨0, 1⟩ : GaussianInt) * ((Zsqrtd.norm β : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext <;> simp
    rw [e]
    exact dvd_mul_of_dvd_right hβn _
  obtain ⟨hd0, hdβ⟩ := Nat.find_spec hPd
  obtain ⟨he0, x₀, hx₀⟩ := Nat.find_spec hPe
  refine ⟨Nat.find hPd, Nat.find hPe, hd0, he0, ?_, ?_, ?_⟩
  · -- determinant
    obtain ⟨s₁, hs₁⟩ := hdβ
    obtain ⟨s₂, hs₂⟩ := hx₀
    have r1 := congrArg Zsqrtd.re hs₁
    have i1 := congrArg Zsqrtd.im hs₁
    have r2 := congrArg Zsqrtd.re hs₂
    have i2 := congrArg Zsqrtd.im hs₂
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] at r1 i1 r2 i2
    have hdet : ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) =
        Zsqrtd.norm β * (s₁.re * s₂.im - s₁.im * s₂.re) := by
      rw [norm_eq]
      have : ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) =
          ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) - 0 * x₀ := by ring
      rw [this]
      nth_rewrite 1 [r1]
      nth_rewrite 1 [i2]
      nth_rewrite 1 [i1]
      nth_rewrite 1 [r2]
      ring
    have hpos : (0 : ℤ) < ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) := by positivity
    exact Int.le_of_dvd hpos ⟨_, hdet⟩
  · intro x y hxy
    have hk : β ∣ (⟨x - y / (Nat.find hPe : ℕ) * x₀, y % (Nat.find hPe : ℕ)⟩ : GaussianInt) := by
      have e : (⟨x - y / (Nat.find hPe : ℕ) * x₀, y % (Nat.find hPe : ℕ)⟩ : GaussianInt) =
          ⟨x, y⟩ - ((y / (Nat.find hPe : ℕ) : ℤ) : GaussianInt) * ⟨x₀, (Nat.find hPe : ℕ)⟩ := by
        apply Zsqrtd.ext
        · simp
        · simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
          have := Int.mul_ediv_add_emod y (Nat.find hPe : ℕ)
          linarith
      rw [e]
      exact dvd_sub hxy (dvd_mul_of_dvd_right hx₀ _)
    have hr0 := Int.emod_nonneg y (by exact_mod_cast he0.ne' : ((Nat.find hPe : ℕ) : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos y (by exact_mod_cast he0 : (0 : ℤ) < ((Nat.find hPe : ℕ) : ℤ))
    by_contra hnd
    have hrne : y % (Nat.find hPe : ℕ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    have hmin := Nat.find_min hPe (m := (y % (Nat.find hPe : ℕ)).toNat) (by omega)
    apply hmin
    refine ⟨by omega, x - y / (Nat.find hPe : ℕ) * x₀, ?_⟩
    rw [Int.toNat_of_nonneg hr0]
    exact hk
  · intro x x' y h1 h2
    have hk : β ∣ ((x' - x : ℤ) : GaussianInt) := by
      have e : ((x' - x : ℤ) : GaussianInt) = (⟨x', y⟩ : GaussianInt) - ⟨x, y⟩ := by
        apply Zsqrtd.ext <;> simp
      rw [e]
      exact dvd_sub h2 h1
    have hk2 : β ∣ (((x' - x) % (Nat.find hPd : ℕ) : ℤ) : GaussianInt) := by
      have e : (((x' - x) % (Nat.find hPd : ℕ) : ℤ) : GaussianInt) =
          ((x' - x : ℤ) : GaussianInt) - (((x' - x) / (Nat.find hPd : ℕ) : ℤ) : GaussianInt) *
            (((Nat.find hPd : ℕ) : ℤ) : GaussianInt) := by
        have := Int.mul_ediv_add_emod (x' - x) (Nat.find hPd : ℕ)
        have h3 : (x' - x) % (Nat.find hPd : ℕ) =
            (x' - x) - (x' - x) / (Nat.find hPd : ℕ) * (Nat.find hPd : ℕ) := by linarith
        rw [h3]
        push_cast
        ring
      rw [e]
      exact dvd_sub hk (dvd_mul_of_dvd_right hdβ _)
    have hr0 := Int.emod_nonneg (x' - x)
      (by exact_mod_cast hd0.ne' : ((Nat.find hPd : ℕ) : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos (x' - x)
      (by exact_mod_cast hd0 : (0 : ℤ) < ((Nat.find hPd : ℕ) : ℤ))
    by_contra hnd
    have hrne : (x' - x) % (Nat.find hPd : ℕ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    have hmin := Nat.find_min hPd (m := ((x' - x) % (Nat.find hPd : ℕ)).toNat) (by omega)
    apply hmin
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg hr0]
    exact hk2

/-- Exact count, up to boundary terms, of the multiples of `β` in a box. -/
lemma lattice_count {β : GaussianInt} (hβ : β ≠ 0) {K : ℕ} (hK : 1 ≤ K) (a c : ℤ) :
    (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) ≤
      (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) + 2 * K + 1 := by
  obtain ⟨d, e, hd, he, hde, hrow, hcol⟩ := lattice_rows hβ
  have hcount := count_rows (K := K) (a := a) (c := c) hd he
    (T := (boxF K a c).filter (fun z => β ∣ z)) (filter_subset _ _)
    (fun z hz z' hz' => dvd_sub (hrow z'.re z'.im (mem_filter.1 hz').2)
      (hrow z.re z.im (mem_filter.1 hz).2))
    (fun z hz z' hz' him => hcol z.re z'.re z.im (mem_filter.1 hz).2
      (by rw [him]; exact (mem_filter.1 hz').2))
  have hnpos : (0 : ℚ) < (Zsqrtd.norm β : ℚ) := by exact_mod_cast gnorm_pos hβ
  have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have heq : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hdeq : (Zsqrtd.norm β : ℚ) ≤ (d : ℚ) * e := by exact_mod_cast hde
  have hKq : (0 : ℚ) ≤ K := by positivity
  have h1 : (((K - 1) / e + 1 : ℕ) : ℚ) ≤ (K : ℚ) / e + 1 := by
    push_cast
    have : (((K - 1) / e : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) / e := Nat.cast_div_le
    have h2 : ((K - 1 : ℕ) : ℚ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    have h3 : ((K - 1 : ℕ) : ℚ) / e ≤ (K : ℚ) / e := by gcongr
    linarith
  have h2 : (((K - 1) / d + 1 : ℕ) : ℚ) ≤ (K : ℚ) / d + 1 := by
    push_cast
    have : (((K - 1) / d : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) / d := Nat.cast_div_le
    have h2 : ((K - 1 : ℕ) : ℚ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    have h3 : ((K - 1 : ℕ) : ℚ) / d ≤ (K : ℚ) / d := by gcongr
    linarith
  have h3 : (K : ℚ) / e ≤ K := div_le_self hKq heq
  have h4 : (K : ℚ) / d ≤ K := div_le_self hKq hdq
  have h5 : (K : ℚ) / e * ((K : ℚ) / d) ≤ (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) := by
    rw [div_mul_div_comm, ← pow_two]
    apply div_le_div_of_nonneg_left (by positivity) hnpos
    linarith [mul_comm (d : ℚ) (e : ℚ)]
  calc (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)
      ≤ ((((K - 1) / e + 1) * ((K - 1) / d + 1) : ℕ) : ℚ) := by exact_mod_cast hcount
    _ = (((K - 1) / e + 1 : ℕ) : ℚ) * (((K - 1) / d + 1 : ℕ) : ℚ) := by push_cast; ring
    _ ≤ ((K : ℚ) / e + 1) * ((K : ℚ) / d + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (K : ℚ) / e * ((K : ℚ) / d) + (K : ℚ) / e + (K : ℚ) / d + 1 := by ring
    _ ≤ (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) + 2 * K + 1 := by linarith

/-- A lattice of large covolume has at most one point in a box. -/
lemma far_count {β : GaussianInt} {K : ℕ} (hβ : 2 * (K : ℤ) ^ 2 ≤ Zsqrtd.norm β) (a c : ℤ) :
    #((boxF K a c).filter (fun z => β ∣ z)) ≤ 1 := by
  rw [card_le_one]
  intro z hz z' hz'
  rw [mem_filter] at hz hz'
  by_contra hne
  obtain ⟨t, ht⟩ := dvd_sub hz'.2 hz.2
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ht
    exact hne (sub_eq_zero.1 ht).symm
  have h1 : Zsqrtd.norm β ≤ Zsqrtd.norm (z' - z) := by
    rw [ht, Zsqrtd.norm_mul]
    have := gnorm_pos ht0
    have hb := gnorm_nonneg β
    nlinarith
  obtain ⟨a1, a2, a3, a4⟩ := mem_boxF.1 hz.1
  obtain ⟨b1, b2, b3, b4⟩ := mem_boxF.1 hz'.1
  rw [norm_eq (z' - z), Zsqrtd.re_sub, Zsqrtd.im_sub] at h1
  have s1 : (z'.re - z.re) ^ 2 < (K : ℤ) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have s2 : (z'.im - z.im) ^ 2 < (K : ℤ) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  linarith

/-- Multiples of a rational integer `N` in a box. -/
lemma int_count {N K : ℕ} (hN : 0 < N) (a c : ℤ) :
    #((boxF K a c).filter (fun z => ((N : ℤ) : GaussianInt) ∣ z)) ≤
      ((K - 1) / N + 1) * ((K - 1) / N + 1) := by
  apply count_rows hN hN (filter_subset _ _)
  · intro z hz z' hz'
    exact dvd_sub ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz').2).2
      ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz).2).2
  · intro z hz z' hz' _
    exact dvd_sub ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz').2).1
      ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz).2).1

/-- Norm of a Gaussian integer as a natural number. -/
def nn (z : GaussianInt) : ℕ := (Zsqrtd.norm z).natAbs

lemma nn_mul (a b : GaussianInt) : nn (a * b) = nn a * nn b := by
  unfold nn; rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma nn_natCast (q : ℕ) : nn (q : GaussianInt) = q * q := by
  unfold nn; rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast]

lemma norm_eq_nn (z : GaussianInt) : Zsqrtd.norm z = ((nn z : ℕ) : ℤ) := by
  unfold nn; rw [Int.natAbs_of_nonneg (gnorm_nonneg z)]

lemma nn_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < nn z := by
  have := gnorm_pos hz
  rw [norm_eq_nn] at this
  exact_mod_cast this

lemma mul_star_of_nn_one {e : GaussianInt} (h : nn e = 1) : e * star e = 1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, norm_eq_nn, h]; simp

/-- Every Gaussian prime divides a rational prime not exceeding its norm. -/
lemma prime_dvd_rat {π : GaussianInt} (hπ : Prime π) :
    ∃ q : ℕ, q.Prime ∧ π ∣ (q : GaussianInt) ∧ q ≤ nn π := by
  have hnn0 : nn π ≠ 0 := (nn_pos hπ.ne_zero).ne'
  have hcast : ((nn π : ℕ) : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, norm_eq_nn]; push_cast; rfl
  have hdvd : π ∣ ((nn π).primeFactorsList.map (fun q : ℕ => (q : GaussianInt))).prod := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hnn0, hcast]
    exact dvd_mul_right _ _
  obtain ⟨a, ha, hda⟩ := hπ.dvd_prod_iff.1 hdvd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  exact ⟨q, Nat.prime_of_mem_primeFactorsList hq, hda,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hnn0) (Nat.dvd_of_mem_primeFactorsList hq)⟩

lemma rat_dvd_nn {q : ℕ} (hq : q.Prime) {ρ : GaussianInt} (hρ : Prime ρ)
    (h : ρ ∣ (q : GaussianInt)) : q ∣ nn ρ := by
  obtain ⟨d, hd⟩ := h
  have h1 : nn ρ ∣ q ^ 2 := ⟨nn d, by rw [← nn_mul, ← hd, nn_natCast, pow_two]⟩
  obtain ⟨m, _, hmeq⟩ := (Nat.dvd_prime_pow hq).1 h1
  have hne1 : nn ρ ≠ 1 := fun h => hρ.not_unit (Zsqrtd.norm_eq_one_iff.1 h)
  rcases m with _ | m
  · rw [pow_zero] at hmeq; exact absurd hmeq hne1
  · rw [hmeq, pow_succ]; exact dvd_mul_left _ _

/-- The squares of the Gaussian primes above a rational prime `q` generate at most two
lattices, each of covolume at least `q²`. -/
lemma gens (q : ℕ) : ∃ B : Finset GaussianInt, #B ≤ 2 ∧
    (∀ β ∈ B, β ≠ 0 ∧ (q : ℤ) ^ 2 ≤ Zsqrtd.norm β) ∧
    (q.Prime → ∀ π : GaussianInt, Prime π → π ∣ (q : GaussianInt) → ∀ z : GaussianInt,
      π ^ 2 ∣ z → ∃ β ∈ B, β ∣ z) := by
  by_cases hex : q.Prime ∧ ∃ π₁ : GaussianInt, Prime π₁ ∧ π₁ ∣ (q : GaussianInt)
  · obtain ⟨hq, π₁, hp₁, c₁, hc₁⟩ := hex
    refine ⟨({π₁ ^ 2, c₁ ^ 2} : Finset GaussianInt).filter
      (fun β => β ≠ 0 ∧ (q : ℤ) ^ 2 ≤ Zsqrtd.norm β), (card_filter_le _ _).trans card_le_two,
      fun β hβ => (mem_filter.1 hβ).2, ?_⟩
    intro _ π hπ hdvd z hz
    have hn : nn π₁ * nn c₁ = q * q := by rw [← nn_mul, ← hc₁, nn_natCast]
    have hqπ := rat_dvd_nn hq hπ hdvd
    have hnormsq : ∀ w : GaussianInt, w ≠ 0 → q ≤ nn w → (q : ℤ) ^ 2 ≤ Zsqrtd.norm (w ^ 2) := by
      intro w _ hw
      rw [pow_two w, Zsqrtd.norm_mul, norm_eq_nn, pow_two]
      have : (q : ℤ) ≤ ((nn w : ℕ) : ℤ) := by exact_mod_cast hw
      exact mul_le_mul this this (by positivity) (by positivity)
    rcases hπ.dvd_or_dvd (hc₁ ▸ hdvd : π ∣ π₁ * c₁) with h | h
    · have hassoc := hπ.associated_of_dvd hp₁ h
      have h1 : π₁ ^ 2 ∣ z := (pow_dvd_pow_of_dvd hassoc.symm.dvd 2).trans hz
      have hq1 : q ≤ nn π₁ :=
        Nat.le_of_dvd (nn_pos hp₁.ne_zero) (rat_dvd_nn hq hp₁ ⟨c₁, hc₁⟩)
      exact ⟨π₁ ^ 2, mem_filter.2 ⟨by simp, pow_ne_zero 2 hp₁.ne_zero,
        hnormsq π₁ hp₁.ne_zero hq1⟩, h1⟩
    · obtain ⟨e, he⟩ := h
      obtain ⟨s, hs⟩ := rat_dvd_nn hq hp₁ ⟨c₁, hc₁⟩
      obtain ⟨t, ht⟩ := hqπ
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
      have h1 := mul_star_of_nn_one hne
      have e' : π = c₁ * star e := by rw [he, mul_assoc, h1, mul_one]
      have hc0 : c₁ ≠ 0 := by
        intro hc
        rw [hc, zero_mul] at e'
        exact hπ.ne_zero e'
      have hc1 : c₁ ^ 2 ∣ z := (pow_dvd_pow_of_dvd ⟨star e, e'⟩ 2).trans hz
      have hqc : q ≤ nn c₁ := by
        have : nn c₁ = nn π := by rw [he, nn_mul, hne, mul_one]
        rw [this]
        exact Nat.le_of_dvd (nn_pos hπ.ne_zero) ⟨t, ht⟩
      exact ⟨c₁ ^ 2, mem_filter.2 ⟨by simp, pow_ne_zero 2 hc0, hnormsq c₁ hc0 hqc⟩, hc1⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro hq π hπ hdvd
    exact absurd ⟨hq, π, hπ, hdvd⟩ hex

/-- Primes above 2: their squares are multiples of 2. -/
lemma two_case {π : GaussianInt} (hπ : Prime π) (h : π ∣ ((2 : ℕ) : GaussianInt))
    {z : GaussianInt} (hz : π ^ 2 ∣ z) : ((2 : ℤ) : GaussianInt) ∣ z := by
  obtain ⟨c, hc⟩ := h
  have hn : nn π * nn c = 2 * 2 := by rw [← nn_mul, ← hc, nn_natCast]
  obtain ⟨t, ht⟩ := rat_dvd_nn Nat.prime_two hπ ⟨c, hc⟩
  have hπ2 : ((2 : ℤ) : GaussianInt) ∣ π ^ 2 := by
    have htc : t * nn c = 2 := by
      rw [ht] at hn
      have : 2 * (t * nn c) = 2 * 2 := by linarith
      omega
    have ht12 : t = 1 ∨ t = 2 := by
      have h1 : t ∣ 2 := ⟨nn c, htc.symm⟩
      have h2 := Nat.le_of_dvd (by norm_num) h1
      have h3 : t ≠ 0 := by rintro rfl; omega
      omega
    rcases ht12 with rfl | rfl
    · -- nn π = 2
      have h2 : π.re ^ 2 + π.im ^ 2 = 2 := by
        have := norm_eq_nn π
        rw [norm_eq, ht] at this
        exact_mod_cast this
      have hr : -1 ≤ π.re ∧ π.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.im]
      have hi : -1 ≤ π.im ∧ π.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.re]
      have hr1 : π.re ^ 2 = 1 := by
        have : π.re = -1 ∨ π.re = 0 ∨ π.re = 1 := by omega
        rcases this with h | h | h <;> rw [h] at h2 ⊢ <;> norm_num at h2 ⊢
        have : π.im = -1 ∨ π.im = 0 ∨ π.im = 1 := by omega
        rcases this with h' | h' | h' <;> rw [h'] at h2 <;> norm_num at h2
      have hi1 : π.im ^ 2 = 1 := by linarith
      refine ⟨⟨0, π.re * π.im⟩, ?_⟩
      apply Zsqrtd.ext
      · simp only [pow_two, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
        nlinarith
      · simp only [pow_two, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
        ring
    · -- nn π = 4, so π is 2 times a unit
      have hc1 : nn c = 1 := by omega
      have h1 := mul_star_of_nn_one hc1
      have e : π = ((2 : ℕ) : GaussianInt) * star c := by rw [hc, mul_assoc, h1, mul_one]
      have h2 : ((2 : ℤ) : GaussianInt) ∣ π := ⟨star c, by rw [e]; push_cast; ring⟩
      exact h2.trans (dvd_pow_self π (by norm_num))
  exact hπ2.trans hz

/-- Primes above 3: their squares are multiples of 9. -/
lemma three_case {π : GaussianInt} (hπ : Prime π) (h : π ∣ ((3 : ℕ) : GaussianInt))
    {z : GaussianInt} (hz : π ^ 2 ∣ z) : ((9 : ℤ) : GaussianInt) ∣ z := by
  obtain ⟨c, hc⟩ := h
  have hn : nn π * nn c = 3 * 3 := by rw [← nn_mul, ← hc, nn_natCast]
  obtain ⟨t, ht⟩ := rat_dvd_nn Nat.prime_three hπ ⟨c, hc⟩
  have htc : t * nn c = 3 := by
    rw [ht] at hn
    have : 3 * (t * nn c) = 3 * 3 := by linarith
    omega
  have ht13 : t = 1 ∨ t = 3 := by
    have h1 : t ∣ 3 := ⟨nn c, htc.symm⟩
    exact (Nat.dvd_prime Nat.prime_three).1 h1
  rcases ht13 with rfl | rfl
  · -- nn π = 3 is impossible
    exfalso
    have h2 : π.re ^ 2 + π.im ^ 2 = 3 := by
      have := norm_eq_nn π
      rw [norm_eq, ht] at this
      exact_mod_cast this
    have hr : -1 ≤ π.re ∧ π.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.im]
    have hi : -1 ≤ π.im ∧ π.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.re]
    nlinarith
  · have hc1 : nn c = 1 := by omega
    have h1 := mul_star_of_nn_one hc1
    have e : π = ((3 : ℕ) : GaussianInt) * star c := by rw [hc, mul_assoc, h1, mul_one]
    have h2 : ((3 : ℤ) : GaussianInt) ∣ π := ⟨star c, by rw [e]; push_cast; ring⟩
    have h3 : ((9 : ℤ) : GaussianInt) = ((3 : ℤ) : GaussianInt) ^ 2 := by push_cast; norm_num
    rw [h3]
    exact (pow_dvd_pow_of_dvd h2 2).trans hz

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

/-- Chebyshev: the number of rational primes up to `X` is at most `16 X / m` when `2^m ≤ X`. -/
lemma pi_bound {m X : ℕ} (hX : 2 ^ m ≤ X) : m * #((range (X + 1)).filter Nat.Prime) ≤ 16 * X := by
  have hX0 : X ≠ 0 := by
    have : 0 < 2 ^ m := by positivity
    omega
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX0
  have h2 : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have h3 : m ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by norm_num) hX0).2 hX
  have hsub : (range (X + 1)).filter Nat.Prime ⊆
      (range (2 ^ (Nat.log 2 X + 1) + 1)).filter Nat.Prime := by
    intro q hq
    rw [mem_filter, mem_range] at hq ⊢
    exact ⟨by omega, hq.2⟩
  calc m * #((range (X + 1)).filter Nat.Prime)
      ≤ Nat.log 2 X * #((range (2 ^ (Nat.log 2 X + 1) + 1)).filter Nat.Prime) :=
        Nat.mul_le_mul h3 (card_le_card hsub)
    _ ≤ 16 * 2 ^ Nat.log 2 X := rat_cheb _
    _ ≤ 16 * X := Nat.mul_le_mul_left _ h1

lemma tele (X : ℕ) (hX : 10 ≤ X) : ∑ n ∈ Icc 11 X, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / 10 - 1 / X := by
  induction X, hX using Nat.le_induction with
  | base => norm_num
  | succ X hX ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hXq : (10 : ℚ) ≤ X := by exact_mod_cast hX
    have hstep : (1 : ℚ) / ((X + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (X : ℚ) - 1 / ((X + 1 : ℕ) : ℚ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The sum of `1/q²` over primes `q ≥ 5`. -/
lemma prime_sum (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ 5 ≤ q) :
    ∑ q ∈ P, (1 : ℚ) / (q : ℚ) ^ 2 ≤ 1 / 25 + 1 / 49 + 1 / 10 := by
  have hsub : P ⊆ ({5, 7} : Finset ℕ) ∪ Icc 11 (P.sup id + 10) := by
    intro q hq
    obtain ⟨hqp, hq5⟩ := hP q hq
    have hle : q ≤ P.sup id := le_sup (f := id) hq
    by_cases h11 : 11 ≤ q
    · exact mem_union_right _ (mem_Icc.2 ⟨h11, by omega⟩)
    · refine mem_union_left _ ?_
      have : q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd hqp (by norm_num)
      · simp
      · exact absurd hqp (by norm_num)
      · exact absurd hqp (by norm_num)
      · exact absurd hqp (by norm_num)
  have hdisj : Disjoint ({5, 7} : Finset ℕ) (Icc 11 (P.sup id + 10)) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_Icc] at hx'
    simp at hx
    omega
  calc ∑ q ∈ P, (1 : ℚ) / (q : ℚ) ^ 2
      ≤ ∑ q ∈ ({5, 7} : Finset ℕ) ∪ Icc 11 (P.sup id + 10), (1 : ℚ) / (q : ℚ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ q ∈ ({5, 7} : Finset ℕ), (1 : ℚ) / (q : ℚ) ^ 2 +
        ∑ q ∈ Icc 11 (P.sup id + 10), (1 : ℚ) / (q : ℚ) ^ 2 := sum_union hdisj
    _ ≤ (1 / 25 + 1 / 49) + 1 / 10 := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [sum_pair (by norm_num)]; norm_num
        · have h := tele (P.sup id + 10) (by omega)
          have hpos : (0 : ℚ) ≤ 1 / ((P.sup id + 10 : ℕ) : ℚ) := by positivity
          linarith

lemma cast_half_le (K N : ℕ) : (((K - 1) / N + 1 : ℕ) : ℚ) ≤ (K : ℚ) / N + 1 := by
  push_cast
  have h1 : (((K - 1) / N : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) / N := Nat.cast_div_le
  have h2 : ((K - 1 : ℕ) : ℚ) ≤ K := by exact_mod_cast Nat.sub_le K 1
  have h3 : ((K - 1 : ℕ) : ℚ) / N ≤ (K : ℚ) / N := by gcongr
  linarith

set_option maxHeartbeats 2000000 in
/-- **Small primes.** In any `K × K` box, at most `3/5` of the points are divisible by `p²` for
a Gaussian prime `p` of norm at most `64 K²`, once `K` is large. -/
theorem small_primes : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ a c : ℤ,
    5 * Set.encard {z : GaussianInt |
        ((K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * (a + 1) ∧
          (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * (c + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z}
      ≤ ((3 * K ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1000000 ≤ m := ⟨1000000, le_refl _⟩
  refine ⟨2 ^ m, fun K hK a c => ?_⟩
  have hK1 : 1 ≤ K := le_trans Nat.one_le_two_pow hK
  have hKm : m < K := lt_of_lt_of_le Nat.lt_two_pow_self hK
  choose B hB using gens
  have hcover : {z : GaussianInt |
      ((K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * (a + 1) ∧
        (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * (c + 1)) ∧
      ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z} ⊆
      (((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        ((Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime).biUnion
          (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : Set GaussianInt) := by
    rintro z ⟨⟨a1, a2, a3, a4⟩, p, hp, hpn, hpz⟩
    have hzbox : z ∈ boxF K a c := mem_boxF.2 ⟨a1, by linarith, a3, by linarith⟩
    obtain ⟨q, hq, hpq, hqle⟩ := prime_dvd_rat hp
    have hq64 : q ≤ 64 * K ^ 2 := by
      have h1 : ((nn p : ℕ) : ℤ) ≤ ((64 * K ^ 2 : ℕ) : ℤ) := by
        rw [← norm_eq_nn]; push_cast; exact hpn
      have h2 : nn p ≤ 64 * K ^ 2 := by exact_mod_cast h1
      exact hqle.trans h2
    have h2le := hq.two_le
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q) with rfl | rfl | rfl | h5
    · exact mem_coe.2 (mem_union_left _ (mem_union_left _
        (mem_filter.2 ⟨hzbox, two_case hp hpq hpz⟩)))
    · exact mem_coe.2 (mem_union_left _ (mem_union_right _
        (mem_filter.2 ⟨hzbox, three_case hp hpq hpz⟩)))
    · exact absurd hq (by norm_num)
    · obtain ⟨β, hβ, hβz⟩ := (hB q).2.2 hq p hp hpq z hpz
      exact mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨q,
        mem_filter.2 ⟨mem_Ico.2 ⟨h5, by omega⟩, hq⟩,
        mem_biUnion.2 ⟨β, hβ, mem_filter.2 ⟨hzbox, hβz⟩⟩⟩))
  -- cardinality of the cover
  have hcard : #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        ((Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime).biUnion
          (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z)))) ≤
      #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) +
      #((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) +
      ∑ q ∈ (Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime,
        ∑ β ∈ B q, #((boxF K a c).filter (fun z => β ∣ z)) :=
    (card_union_le _ _).trans (add_le_add (card_union_le _ _)
      (card_biUnion_le.trans (sum_le_sum (fun q _ => card_biUnion_le))))
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK1
  have c2 : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
      ((K : ℚ) / 2 + 1) ^ 2 := by
    have h := int_count (N := 2) (K := K) (by norm_num) a c
    have h' : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
        (((K - 1) / 2 + 1 : ℕ) : ℚ) * (((K - 1) / 2 + 1 : ℕ) : ℚ) := by exact_mod_cast h
    have h1 := cast_half_le K 2
    have h0 : (0 : ℚ) ≤ (((K - 1) / 2 + 1 : ℕ) : ℚ) := by positivity
    calc _ ≤ (((K - 1) / 2 + 1 : ℕ) : ℚ) * (((K - 1) / 2 + 1 : ℕ) : ℚ) := h'
      _ ≤ ((K : ℚ) / (2 : ℕ) + 1) * ((K : ℚ) / (2 : ℕ) + 1) :=
          mul_le_mul h1 h1 h0 (by positivity)
      _ = ((K : ℚ) / 2 + 1) ^ 2 := by push_cast; ring
  have c9 : (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
      ((K : ℚ) / 9 + 1) ^ 2 := by
    have h := int_count (N := 9) (K := K) (by norm_num) a c
    have h' : (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
        (((K - 1) / 9 + 1 : ℕ) : ℚ) * (((K - 1) / 9 + 1 : ℕ) : ℚ) := by exact_mod_cast h
    have h1 := cast_half_le K 9
    have h0 : (0 : ℚ) ≤ (((K - 1) / 9 + 1 : ℕ) : ℚ) := by positivity
    calc _ ≤ (((K - 1) / 9 + 1 : ℕ) : ℚ) * (((K - 1) / 9 + 1 : ℕ) : ℚ) := h'
      _ ≤ ((K : ℚ) / (9 : ℕ) + 1) * ((K : ℚ) / (9 : ℕ) + 1) :=
          mul_le_mul h1 h1 h0 (by positivity)
      _ = ((K : ℚ) / 9 + 1) ^ 2 := by push_cast; ring
  -- one rational prime
  have hq : ∀ q ∈ (Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime,
      (∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)) ≤
      if q < 2 * K then 2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2) else 2 := by
    intro q hqQ
    rw [mem_filter, mem_Ico] at hqQ
    have hq5 : (5 : ℚ) ≤ q := by exact_mod_cast hqQ.1.1
    have hBc : (#(B q) : ℚ) ≤ 2 := by exact_mod_cast (hB q).1
    split_ifs with hlt
    · have hb : ∀ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) ≤
          (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1) := by
        intro β hβ
        obtain ⟨hβ0, hβn⟩ := (hB q).2.1 β hβ
        have h1 := lattice_count hβ0 hK1 a c
        have hnq : (q : ℚ) ^ 2 ≤ (Zsqrtd.norm β : ℚ) := by exact_mod_cast hβn
        have h2 : (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) ≤ (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnq
        linarith
      calc (∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ))
          ≤ ∑ _β ∈ B q, ((K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1)) := sum_le_sum hb
        _ = #(B q) * ((K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1)) :=
            mul_le_mul_of_nonneg_right hBc (by positivity)
        _ = 2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2) := by ring
    · have hb : ∀ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) ≤ 1 := by
        intro β hβ
        obtain ⟨_, hβn⟩ := (hB q).2.1 β hβ
        have hqK : (2 * K : ℤ) ≤ q := by exact_mod_cast (not_lt.1 hlt)
        have h2 : 2 * (K : ℤ) ^ 2 ≤ Zsqrtd.norm β := by
          have hK0 : (0 : ℤ) ≤ K := by positivity
          nlinarith
        exact_mod_cast far_count h2 a c
      calc (∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ))
          ≤ ∑ _β ∈ B q, (1 : ℚ) := sum_le_sum hb
        _ = #(B q) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 2 := hBc
  -- split the primes at `2 K`
  set Q := (Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime with hQdef
  have hsumq : (∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)) ≤
      2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) +
        (4 * K + 2) * #(Q.filter (fun q => q < 2 * K)) +
        2 * #(Q.filter (fun q => ¬ q < 2 * K)) := by
    have hps := prime_sum (Q.filter (fun q => q < 2 * K)) (fun q hq' => by
      have h := mem_filter.1 (mem_of_mem_filter q hq')
      rw [mem_Ico] at h
      exact ⟨h.2, h.1.1⟩)
    have hps' : 2 * (K : ℚ) ^ 2 * ∑ q ∈ Q.filter (fun q => q < 2 * K), (1 / (q : ℚ) ^ 2) ≤
        2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) :=
      mul_le_mul_of_nonneg_left hps (by positivity)
    calc (∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ))
        ≤ ∑ q ∈ Q, (if q < 2 * K then 2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2)
            else 2) := sum_le_sum hq
      _ = ∑ q ∈ Q.filter (fun q => q < 2 * K),
            (2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2)) +
          ∑ q ∈ Q.filter (fun q => ¬ q < 2 * K), (2 : ℚ) := sum_ite _ _
      _ = 2 * (K : ℚ) ^ 2 * ∑ q ∈ Q.filter (fun q => q < 2 * K), (1 / (q : ℚ) ^ 2) +
          (4 * K + 2) * #(Q.filter (fun q => q < 2 * K)) +
          2 * #(Q.filter (fun q => ¬ q < 2 * K)) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
      _ ≤ 2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) +
          (4 * K + 2) * #(Q.filter (fun q => q < 2 * K)) +
          2 * #(Q.filter (fun q => ¬ q < 2 * K)) := by linarith
  have hπ1 : (m : ℚ) * #(Q.filter (fun q => q < 2 * K)) ≤ 32 * K := by
    have hsub : Q.filter (fun q => q < 2 * K) ⊆ (range (2 * K + 1)).filter Nat.Prime := by
      intro q hq'
      rw [mem_filter] at hq'
      have h := mem_filter.1 hq'.1
      exact mem_filter.2 ⟨mem_range.2 (by omega), h.2⟩
    have h1 := pi_bound (m := m) (X := 2 * K) (le_trans hK (by omega))
    have h2 := (Nat.mul_le_mul_left m (card_le_card hsub)).trans h1
    have h3 : ((m * #(Q.filter (fun q => q < 2 * K)) : ℕ) : ℚ) ≤ ((16 * (2 * K) : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  have hπ2 : (m : ℚ) * #(Q.filter (fun q => ¬ q < 2 * K)) ≤ 1024 * (K : ℚ) ^ 2 := by
    have hsub : Q.filter (fun q => ¬ q < 2 * K) ⊆
        (range (64 * K ^ 2 + 1)).filter Nat.Prime := by
      intro q hq'
      have h := mem_filter.1 (mem_of_mem_filter q hq')
      rw [mem_Ico] at h
      exact mem_filter.2 ⟨mem_range.2 h.1.2, h.2⟩
    have hX : 2 ^ m ≤ 64 * K ^ 2 := le_trans hK (by nlinarith)
    have h1 := pi_bound (m := m) (X := 64 * K ^ 2) hX
    have h2 := (Nat.mul_le_mul_left m (card_le_card hsub)).trans h1
    have h3 : ((m * #(Q.filter (fun q => ¬ q < 2 * K)) : ℕ) : ℚ) ≤
        ((16 * (64 * K ^ 2) : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hm6 : (1000000 : ℚ) ≤ m := by exact_mod_cast hm
  have hK6 : (1000000 : ℚ) ≤ K := by exact_mod_cast (le_trans hm hKm.le)
  have hn1 : (0 : ℚ) ≤ #(Q.filter (fun q => q < 2 * K)) := by positivity
  have hn2 : (0 : ℚ) ≤ #(Q.filter (fun q => ¬ q < 2 * K)) := by positivity
  have a1 : 1000000 * (#(Q.filter (fun q => q < 2 * K)) : ℚ) ≤ 32 * K := by
    have := mul_le_mul_of_nonneg_right hm6 hn1
    linarith
  have a2 : 1000000 * (#(Q.filter (fun q => ¬ q < 2 * K)) : ℚ) ≤ 1024 * (K : ℚ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm6 hn2
    linarith
  have a3 : 1000000 * ((4 * (K : ℚ) + 2) * #(Q.filter (fun q => q < 2 * K))) ≤
      (4 * (K : ℚ) + 2) * (32 * K) := by
    have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℚ) ≤ 4 * (K : ℚ) + 2)
    linarith
  have hKK : 1000000 * (K : ℚ) ≤ (K : ℚ) ^ 2 := by nlinarith
  have h0 : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℚ) ≤
      (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) +
      (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) +
      ∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) := by
    exact_mod_cast hcard
  have hfinalQ : 5 * (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℚ) ≤ 3 * (K : ℚ) ^ 2 := by
    have e2 : ((K : ℚ) / 2 + 1) ^ 2 = (K : ℚ) ^ 2 / 4 + K + 1 := by ring
    have e9 : ((K : ℚ) / 9 + 1) ^ 2 = (K : ℚ) ^ 2 / 81 + 2 * K / 9 + 1 := by ring
    have e3 : (4 * (K : ℚ) + 2) * (32 * K) = 128 * (K : ℚ) ^ 2 + 64 * K := by ring
    rw [e2] at c2
    rw [e9] at c9
    rw [e3] at a3
    have hK2 : (0 : ℚ) ≤ (K : ℚ) ^ 2 := by positivity
    have b3 : (4 * (K : ℚ) + 2) * #(Q.filter (fun q => q < 2 * K)) ≤ (K : ℚ) ^ 2 / 5000 := by
      linarith only [a3, hKK, hK2]
    have b4 : 2 * (#(Q.filter (fun q => ¬ q < 2 * K)) : ℚ) ≤ (K : ℚ) ^ 2 / 400 := by
      linarith only [a2, hK2]
    have b5 : (K : ℚ) + 1 + (2 * K / 9 + 1) ≤ (K : ℚ) ^ 2 / 100000 := by
      linarith only [hKK, hK6, hK2]
    have b6 : 2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) = (786 / 2450) * (K : ℚ) ^ 2 := by ring
    rw [b6] at hsumq
    have t1 : (∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)) ≤
        (786 / 2450) * (K : ℚ) ^ 2 + (K : ℚ) ^ 2 / 5000 + (K : ℚ) ^ 2 / 400 := by
      linarith only [hsumq, b3, b4]
    have t2 : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) +
        (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
        (K : ℚ) ^ 2 / 4 + (K : ℚ) ^ 2 / 81 + (K : ℚ) ^ 2 / 100000 := by
      linarith only [c2, c9, b5]
    have t3 := h0.trans (add_le_add t2 t1)
    have t4 : (K : ℚ) ^ 2 / 4 + (K : ℚ) ^ 2 / 81 + (K : ℚ) ^ 2 / 100000 +
        ((786 / 2450) * (K : ℚ) ^ 2 + (K : ℚ) ^ 2 / 5000 + (K : ℚ) ^ 2 / 400) ≤
        (3 / 5) * (K : ℚ) ^ 2 := by linarith only [hK2]
    have t5 := t3.trans t4
    have t6 := mul_le_mul_of_nonneg_left t5 (by norm_num : (0 : ℚ) ≤ 5)
    exact le_trans t6 (le_of_eq (by ring))
  have hfinalN : 5 * #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z)))) ≤
      3 * K ^ 2 := by exact_mod_cast hfinalQ
  calc 5 * Set.encard {z : GaussianInt |
        ((K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * (a + 1) ∧
          (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * (c + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z}
      ≤ 5 * ((#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℕ) : ℕ∞) := by
        refine mul_le_mul' le_rfl ?_
        refine (Set.encard_le_encard hcover).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
    _ = ((5 * #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((3 * K ^ 2 : ℕ) : ℕ∞) := by exact_mod_cast hfinalN

end MoatLeaf

theorem OMA.solution : OMA.R_mo_319175_R1_H1_R1.H1 := MoatLeaf.small_primes
