import OMAStatements.S_oeis_a308838

-- Credit: @theunicat
-- Proof found and formalized by Claude (Anthropic) with Matthew He (GitHub: theunicat).

/-!
# OEIS A308838 is complete

A finite field `F` of odd characteristic is Parker (no 3 x 3 magic square of nine distinct squares)
if and only if `|F|` is one of `3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 31, 43, 47, 67, 243`.

Every magic square is a Lucas square `c + u x + v y` (`u, v ∈ {-1, 0, 1}`); `Good c x y` says its nine
entries are distinct squares.

* Listed fields are Parker: an exhaustive kernel check in explicit models `𝔽_p[X] / (f)`. The model is
  tied to `F` through a generator `g` of `Fˣ`. For `|F| = 243` the model is `𝔽_3[X] / (X^5 + 2X + 1)`:
  this polynomial divides `X^243 - X`, so it has a root `θ` in `F`, and `θ` has degree 5. In
  characteristic 3 the nine entries form an affine plane, so the check visits one centre per coset of
  `𝔽_3 x` and one `y` per plane through `x`.
* Other fields are not Parker. Let `p` be the characteristic and `|F| = p^k`.
  - `p` not a listed prime: a witness in `𝔽_p` is pushed into `F`. For `p > 176` the witness comes from a
    covering certificate: 20 integer Lucas squares built from 13-smooth numbers cover all 128 patterns of
    Legendre symbols of `-1, 2, 3, 5, 7, 11, 13`. Primes below 177 have explicit witnesses.
  - `k` even: the subfield of index two consists of squares (or, for `p ≥ 11`, the prime field does);
    `|F| = 49` has an explicit witness.
  - `k` odd, `p` a listed prime: covering certificates over `𝔽_p[X]`, evaluated at a generator of `Fˣ`
    (which is not a root of any nonzero polynomial of degree `< k`). For `p ≠ 3` the grids have linear
    entries (`k ≥ 3`); for `p = 3` the entries have degree at most 6 and factors of degree at most 3
    (`k ≥ 7`). Decision trees certify that every colouring of the small irreducibles is covered.

No Weil bound is needed.
-/

-- ===== Basic =====
namespace PK
open OMA.S_oeis_a308838

section
variable {F : Type*} [Field F]

/-- The Lucas magic square with center `c`. -/
def luc (c x y : F) : Fin 3 → Fin 3 → F :=
  ![![c - y, c + x + y, c - x], ![c - x + y, c, c + x - y], ![c + x, c - x - y, c + y]]

theorem luc_magic (c x y : F) : IsMagic (luc c x y) := by
  simp only [IsMagic, luc]
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> ring
  · fin_cases j <;> simp <;> ring
  · simp; ring
  · simp; ring

theorem magic_eq_luc (M : Fin 3 → Fin 3 → F) (h : IsMagic M) :
    M = luc (M 1 1) (M 2 0 - M 1 1) (M 2 2 - M 1 1) := by
  simp only [IsMagic] at h
  obtain ⟨hr, hc, d1, d2⟩ := h
  have r2 := hr 2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have hs : M 0 0 + M 0 1 + M 0 2 = 3 * M 1 1 := by linear_combination r2 - c1 - d1 - d2
  funext i j
  fin_cases i <;> fin_cases j <;> simp [luc]
  · linear_combination d1 + hs
  · linear_combination -d1 - d2 - hs
  · linear_combination d2 + hs
  · linear_combination c0 - d1
  · linear_combination c2 - d2
  · linear_combination r2 + hs

/-- offsets of the Lucas square: entry `(i,j)` is `c + u x + v y`. -/
def off : Fin 3 → Fin 3 → ℤ × ℤ :=
  ![![(0, -1), (1, 1), (-1, 0)], ![(-1, 1), (0, 0), (1, -1)], ![(1, 0), (-1, -1), (0, 1)]]

theorem luc_eq (c x y : F) (i j : Fin 3) :
    luc c x y i j = c + ((off i j).1 : F) * x + ((off i j).2 : F) * y := by
  fin_cases i <;> fin_cases j <;> simp [luc, off] <;> ring

/-- the nine offsets -/
def T9 : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)

theorem off_mem (i j : Fin 3) : off i j ∈ T9 := by
  fin_cases i <;> fin_cases j <;> decide

theorem off_inj : Function.Injective (fun q : Fin 3 × Fin 3 => off q.1 q.2) := by
  decide

theorem off_surj (q : ℤ × ℤ) (hq : q ∈ T9) : ∃ i j, off i j = q := by
  have : ∀ q ∈ T9, ∃ i j, off i j = q := by decide
  exact this q hq

/-- entry at offset `q` -/
def ent (c x y : F) (q : ℤ × ℤ) : F := c + (q.1 : F) * x + (q.2 : F) * y

/-- a good triple: nine distinct squares -/
def Good (c x y : F) : Prop :=
  (∀ q ∈ T9, IsSquare (ent c x y q)) ∧ (∀ q ∈ T9, ∀ q' ∈ T9, ent c x y q = ent c x y q' → q = q')

theorem not_parker_of_good {c x y : F} (h : Good c x y) : ¬ IsParker F := by
  intro hP
  apply hP
  refine ⟨luc c x y, ?_, ?_, luc_magic c x y⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    simp only [luc_eq] at hij
    have := h.2 _ (off_mem i j) _ (off_mem i' j') hij
    exact off_inj this
  · intro i j
    rw [luc_eq]
    exact h.1 _ (off_mem i j)

theorem good_of_magic (M : Fin 3 → Fin 3 → F)
    (hinj : Function.Injective (fun p : Fin 3 × Fin 3 => M p.1 p.2)) (hsq : ∀ i j, IsSquare (M i j))
    (hM : IsMagic M) : Good (M 1 1) (M 2 0 - M 1 1) (M 2 2 - M 1 1) := by
  have he := magic_eq_luc M hM
  set c := M 1 1
  set x := M 2 0 - M 1 1
  set y := M 2 2 - M 1 1
  have key : ∀ i j, M i j = ent c x y (off i j) := by
    intro i j
    rw [ent, ← luc_eq, ← he]
  constructor
  · intro q hq
    obtain ⟨i, j, rfl⟩ := off_surj q hq
    rw [← key]; exact hsq i j
  · intro q hq q' hq' hqq
    obtain ⟨i, j, rfl⟩ := off_surj q hq
    obtain ⟨i', j', rfl⟩ := off_surj q' hq'
    rw [← key, ← key] at hqq
    have := hinj (a₁ := (i, j)) (a₂ := (i', j')) hqq
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]

theorem good_scale {c x y t : F} (h : Good c x y) (ht : t ≠ 0) (hts : IsSquare t) :
    Good (t * c) (t * x) (t * y) := by
  have he : ∀ q, ent (t * c) (t * x) (t * y) q = t * ent c x y q := by
    intro q; simp [ent]; ring
  constructor
  · intro q hq
    rw [he]
    obtain ⟨r, hr⟩ := h.1 q hq
    obtain ⟨s, hs⟩ := hts
    exact ⟨s * r, by rw [hr, hs]; ring⟩
  · intro q hq q' hq' heq
    rw [he, he] at heq
    exact h.2 q hq q' hq' (mul_left_cancel₀ ht heq)

theorem good_x_ne_zero {c x y : F} (h : Good c x y) : x ≠ 0 := by
  intro hx
  have := h.2 (1, 0) (by decide) (0, 0) (by decide) (by simp [ent, hx])
  simp at this

theorem parker_of (h : ∀ c x y : F, Good c x y → False) : IsParker F := by
  rintro ⟨M, hinj, hsq, hM⟩
  exact h _ _ _ (good_of_magic M hinj hsq hM)

/-- transport along an injective ring hom -/
theorem good_map {K : Type*} [Field K] (φ : K →+* F) (hφ : Function.Injective φ) {c x y : K}
    (h : Good c x y) : Good (φ c) (φ x) (φ y) := by
  have hent : ∀ q, ent (φ c) (φ x) (φ y) q = φ (ent c x y q) := by
    intro q; simp [ent, map_add, map_mul, map_intCast]
  constructor
  · intro q hq
    rw [hent]
    obtain ⟨r, hr⟩ := h.1 q hq
    exact ⟨φ r, by rw [hr, map_mul]⟩
  · intro q hq q' hq' hqq
    rw [hent, hent] at hqq
    exact h.2 q hq q' hq' (hφ hqq)

/-- transport back along an injective ring hom: a ring iso. -/
theorem good_map_symm {K : Type*} [Field K] (e : K ≃+* F) {c x y : F}
    (h : Good c x y) : Good (e.symm c) (e.symm x) (e.symm y) :=
  good_map e.symm.toRingHom e.symm.injective h

theorem parker_of_equiv {K : Type*} [Field K] (e : K ≃+* F) (hK : IsParker K) : IsParker F := by
  apply parker_of
  intro c x y h
  exact (not_parker_of_good (good_map_symm e h)) hK

end

end PK

-- ===== Sq =====
namespace PK

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem isSquare_mul_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [← quadraticChar_one_iff_isSquare hab, ← quadraticChar_one_iff_isSquare ha,
    ← quadraticChar_one_iff_isSquare hb, map_mul]
  rcases quadraticChar_dichotomy ha with h1 | h1 <;>
    rcases quadraticChar_dichotomy hb with h2 | h2 <;> rw [h1, h2] <;> decide

theorem isSquare_mul_of_not {a b : F} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (IsSquare.zero)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (IsSquare.zero)
  rw [isSquare_mul_iff ha0 hb0]; tauto

end

theorem pow_two_mul_modEq (p j : ℕ) (hp : Odd p) : p ^ (2 * j) ≡ 1 [MOD 2 * (p - 1)] := by
  have h2 : p ^ 2 ≡ 1 [MOD 2 * (p - 1)] := by
    obtain ⟨m, rfl⟩ := hp
    simp only [Nat.add_sub_cancel]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (by positivity))).2
    refine ⟨m + 1, ?_⟩
    ring_nf; omega
  rw [pow_mul]
  simpa using h2.pow j

theorem pow_two_mul_add_one_modEq (p j : ℕ) (hp : Odd p) :
    p ^ (2 * j + 1) ≡ p [MOD 2 * (p - 1)] := by
  rw [pow_succ]
  simpa using (pow_two_mul_modEq p j hp).mul_right p

/-- exponent reduction in `ZMod p` -/
theorem zmod_pow_half (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (a : ZMod p) (ha : a ≠ 0) :
    a ^ (p ^ k / 2) = if Odd k then a ^ (p / 2) else 1 := by
  have hpo : Odd p := hp.out.odd_of_ne_two hp2
  have hp1 : 2 ≤ p := hp.out.two_le
  have hord : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
  have hN : Odd (p ^ k) := hpo.pow
  have key : ∀ m, p ^ k ≡ m [MOD 2 * (p - 1)] → Odd m → p ^ k / 2 ≡ m / 2 [MOD p - 1] := by
    intro m hm hmo
    have e1 : p ^ k = 2 * (p ^ k / 2) + 1 := by
      have := Nat.div_add_mod (p ^ k) 2; rw [Nat.odd_iff.mp hN] at this; omega
    have e2 : m = 2 * (m / 2) + 1 := by
      have := Nat.div_add_mod m 2; rw [Nat.odd_iff.mp hmo] at this; omega
    rw [e1, e2] at hm
    have hm' : 2 * (p ^ k / 2) ≡ 2 * (m / 2) [MOD 2 * (p - 1)] := Nat.ModEq.add_right_cancel' 1 hm
    exact Nat.ModEq.mul_left_cancel' (by norm_num) hm'
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hnot : ¬ Odd (j + j) := by rw [Nat.not_odd_iff_even]; exact ⟨j, rfl⟩
    rw [if_neg hnot]
    have h := key 1 (by rw [← two_mul]; exact pow_two_mul_modEq p j hpo) odd_one
    rw [pow_eq_pow_mod _ hord, h, pow_eq_pow_mod _ hord] at *
    simp
  · have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
    rw [if_pos hodd]
    have h := key p (pow_two_mul_add_one_modEq p j hpo) hpo
    rw [pow_eq_pow_mod _ hord, h, ← pow_eq_pow_mod _ hord]

section cast
variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [CharP F p]

/-- the canonical embedding of the prime field -/
abbrev ι (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] : ZMod p →+* F :=
  ZMod.castHom (dvd_refl p) F



theorem ringChar_ne_two (hp2 : p ≠ 2) : ringChar F ≠ 2 := by
  rw [ringChar.eq F p]; exact hp2

/-- an element of the prime field is a square in `F` iff (`k` odd ⇒ it is a square in `𝔽_p`). -/
theorem isSquare_ι_iff (hp2 : p ≠ 2) {k : ℕ} (hq : Fintype.card F = p ^ k) {a : ZMod p}
    (ha : a ≠ 0) : IsSquare (ι p F a) ↔ (Odd k → IsSquare a) := by
  classical
  have hz : ι p F a ≠ 0 := by
    intro h; apply ha; apply (ι p F).injective; rw [h, map_zero]
  rw [FiniteField.isSquare_iff (ringChar_ne_two hp2) hz, hq, ← map_pow, zmod_pow_half p hp2 k a ha]
  by_cases hk : Odd k
  · rw [if_pos hk, ZMod.euler_criterion p ha]
    constructor
    · intro h _; apply (ι p F).injective; rw [h, map_one]
    · intro h; rw [h hk, map_one]
  · rw [if_neg hk]; simp [hk]

end cast

end PK

-- ===== Poly =====
namespace PK

/-! Polynomials over `𝔽_p` as little-endian lists of naturals. -/

def padd (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], l => l.map (· % p)
  | a :: l, [] => (a % p) :: l.map (· % p)
  | a :: l, b :: m => (a + b) % p :: padd p l m

def psmul (p a : ℕ) (l : List ℕ) : List ℕ := l.map (fun b => a * b % p)

def pmul (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l, m => padd p (psmul p a m) (0 :: pmul p l m)

def pprod (p : ℕ) : List (List ℕ) → List ℕ
  | [] => [1]
  | f :: fs => pmul p f (pprod p fs)

/-- drop trailing zeros -/
def pnorm (l : List ℕ) : List ℕ := (l.reverse.dropWhile (fun a => a == 0)).reverse

def peval {F : Type*} [Semiring F] (α : F) : List ℕ → F
  | [] => 0
  | a :: l => (a : F) + α * peval α l

section
variable {F : Type*} [CommRing F] (p : ℕ) [CharP F p] (α : F)

theorem cast_mod (a : ℕ) : ((a % p : ℕ) : F) = (a : F) := by
  rw [CharP.natCast_eq_natCast_mod F p a]

theorem peval_map_mod (l : List ℕ) : peval α (l.map (· % p)) = peval α l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [peval, ih, cast_mod p]

theorem peval_padd (l m : List ℕ) : peval α (padd p l m) = peval α l + peval α m := by
  induction l generalizing m with
  | nil => simp [padd, peval, peval_map_mod]
  | cons a l ih =>
    cases m with
    | nil => simp [padd, peval, peval_map_mod, cast_mod p]
    | cons b m => simp [padd, peval, ih, cast_mod p]; ring

theorem peval_psmul (a : ℕ) (l : List ℕ) : peval α (psmul p a l) = (a : F) * peval α l := by
  induction l with
  | nil => simp [psmul, peval]
  | cons b l ih =>
    simp only [psmul, List.map_cons, peval] at ih ⊢
    rw [ih, cast_mod p]; push_cast; ring

theorem peval_pmul (l m : List ℕ) : peval α (pmul p l m) = peval α l * peval α m := by
  induction l with
  | nil => simp [pmul, peval]
  | cons a l ih =>
    simp only [pmul, peval_padd, peval_psmul, peval, ih]; push_cast; ring

theorem peval_pprod (fs : List (List ℕ)) : peval α (pprod p fs) = (fs.map (peval α)).prod := by
  induction fs with
  | nil => simp [pprod, peval]
  | cons f fs ih => simp [pprod, peval_pmul, ih]

theorem peval_append_zeros (l : List ℕ) (n : ℕ) :
    peval α (l ++ List.replicate n 0) = peval α l := by
  induction l with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, peval] at ih ⊢; rw [ih, mul_zero]
  | cons a l ih => simp [peval, ih]

theorem peval_pnorm (l : List ℕ) : peval α (pnorm l) = peval α l := by
  have h : l = pnorm l ++ List.replicate (l.length - (pnorm l).length) 0 := by
    unfold pnorm
    set r := l.reverse
    have hr : l = r.reverse := by simp [r]
    rw [hr]
    simp only [List.reverse_reverse, List.length_reverse]
    have key : ∀ s : List ℕ, s = List.replicate (s.length - (s.dropWhile (fun a => a == 0)).length) 0 ++
        s.dropWhile (fun a => a == 0) := by
      intro s
      induction s with
      | nil => simp
      | cons a s ih =>
        by_cases ha : a = 0
        · subst ha
          simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
          conv_lhs => rw [ih]
          rw [Nat.succ_sub (by
            have := (List.dropWhile_sublist (p := fun a => a == 0) (l := s)).length_le
            omega), List.replicate_succ, List.cons_append]
        · have : (a == 0) = false := by simpa using ha
          simp [List.dropWhile_cons, this]
    conv_lhs => rw [key r]
    rw [List.reverse_append, List.reverse_replicate]
  conv_rhs => rw [h]
  rw [peval_append_zeros]

end

end PK

-- ===== Gen =====
namespace PK
open Polynomial

/-- list polynomial as a Mathlib polynomial over `ZMod p` -/
noncomputable def toPoly (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | a :: l => C (a : ZMod p) + X * toPoly p l

theorem toPoly_coeff (p : ℕ) (l : List ℕ) (i : ℕ) : (toPoly p l).coeff i = (l.getD i 0 : ZMod p) := by
  induction l generalizing i with
  | nil => simp [toPoly]
  | cons a l ih =>
    cases i with
    | zero => simp [toPoly]
    | succ i => simp [toPoly, coeff_X_mul, ih]

theorem toPoly_natDegree (p : ℕ) (l : List ℕ) : (toPoly p l).natDegree < max l.length 1 := by
  induction l with
  | nil => simp [toPoly]
  | cons a l ih =>
    rcases eq_or_ne l [] with rfl | hl
    · simp [toPoly]
    have hlen : 1 ≤ l.length := List.length_pos_iff.mpr hl
    have ih' : (toPoly p l).natDegree < l.length := by
      have := ih; rw [max_eq_left hlen] at this; exact this
    simp only [toPoly, List.length_cons]
    rw [max_eq_left (by omega)]
    calc (C (a : ZMod p) + X * toPoly p l).natDegree
        ≤ max (C (a : ZMod p)).natDegree (X * toPoly p l).natDegree := natDegree_add_le _ _
      _ ≤ max 0 (1 + (toPoly p l).natDegree) := by
          apply max_le_max (by simp)
          calc (X * toPoly p l).natDegree ≤ (X : (ZMod p)[X]).natDegree + (toPoly p l).natDegree :=
                natDegree_mul_le
            _ ≤ 1 + (toPoly p l).natDegree := by gcongr; exact natDegree_X_le
      _ = 1 + (toPoly p l).natDegree := max_eq_right (Nat.zero_le _)
      _ < l.length + 1 := by omega

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [CharP F p]

theorem aeval_toPoly (l : List ℕ) (g : F) :
    @Polynomial.aeval (ZMod p) F _ _ (ZMod.algebra F p) g (toPoly p l) = peval g l := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  induction l with
  | nil => simp [toPoly, peval]
  | cons a l ih => simp [toPoly, peval, ih]

/-- a generator of the unit group is not a root of a nonzero polynomial of degree `< k`. -/
theorem generic_of_generator [Fintype F] {k : ℕ} (hq : Fintype.card F = p ^ k) (g : F)
    (hg : ∀ x : F, x ≠ 0 → ∃ n : ℕ, g ^ n = x) (l : List ℕ) (hl : l.length ≤ k)
    (hnz : ∃ i, (l.getD i 0 : ZMod p) ≠ 0) : peval g l ≠ 0 := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  intro h0
  have hint : IsIntegral (ZMod p) g := Algebra.IsIntegral.isIntegral g
  have htop : IntermediateField.adjoin (ZMod p) {g} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    obtain ⟨n, rfl⟩ := hg x hx
    exact pow_mem (IntermediateField.mem_adjoin_simple_self (ZMod p) g) n
  have hfr : Module.finrank (ZMod p) F = (minpoly (ZMod p) g).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hk : Module.finrank (ZMod p) F = k := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [hq, ZMod.card] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  have hP0 : toPoly p l ≠ 0 := by
    obtain ⟨i, hi⟩ := hnz
    intro h; apply hi; rw [← toPoly_coeff, h, coeff_zero]
  have hPg : Polynomial.aeval g (toPoly p l) = 0 := by rw [aeval_toPoly]; exact h0
  have hdeg := minpoly.degree_le_of_ne_zero (ZMod p) g hP0 hPg
  have hdeg' : (minpoly (ZMod p) g).natDegree ≤ (toPoly p l).natDegree :=
    natDegree_le_natDegree hdeg
  have hlt := toPoly_natDegree p l
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hq; exact absurd hq (Fintype.one_lt_card).ne'
    · exact h
  omega

end

end PK

-- ===== PGrid =====
namespace PK
open OMA.S_oeis_a308838

/-! ## Covering certificates by grids of polynomials -/

/-- the nine offsets as a list -/
def offs : List (ℤ × ℤ) := [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]

theorem mem_T9_iff (q : ℤ × ℤ) : q ∈ T9 ↔ q ∈ offs := by
  have : T9 = offs.toFinset := by decide
  rw [this, List.mem_toFinset]

/-- natural representative of an offset coefficient -/
def cf (p : ℕ) (u : ℤ) : ℕ := if u = -1 then p - 1 else u.toNat

theorem cast_cf {F : Type*} [CommRing F] (p : ℕ) [CharP F p] (hp : 1 ≤ p) {u : ℤ}
    (hu : u ∈ ({-1, 0, 1} : Finset ℤ)) : ((cf p u : ℕ) : F) = (u : F) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · simp [cf, Nat.cast_sub hp, CharP.cast_eq_zero]
  · simp [cf]
  · simp [cf]

def pent (p : ℕ) (c x y : List ℕ) (q : ℤ × ℤ) : List ℕ :=
  padd p (padd p c (psmul p (cf p q.1) x)) (psmul p (cf p q.2) y)

theorem peval_pent {F : Type*} [Field F] (p : ℕ) [CharP F p] (hp : 1 ≤ p) (α : F)
    (c x y : List ℕ) {q : ℤ × ℤ} (hq : q ∈ T9) :
    peval α (pent p c x y q) = ent (peval α c) (peval α x) (peval α y) q := by
  have hq' := hq
  simp only [T9, Finset.mem_product] at hq'
  simp only [pent, peval_padd, peval_psmul, ent, cast_cf p hp hq'.1, cast_cf p hp hq'.2]

theorem length_padd (p : ℕ) (l m : List ℕ) : (padd p l m).length = max l.length m.length := by
  induction l generalizing m with
  | nil => simp [padd]
  | cons a l ih =>
    cases m with
    | nil => simp [padd]
    | cons b m => simp [padd, ih, Nat.succ_max_succ]

theorem length_psmul (p a : ℕ) (l : List ℕ) : (psmul p a l).length = l.length := by
  simp [psmul]

theorem getD_map_mod (p : ℕ) (l : List ℕ) (i : ℕ) : (l.map (· % p)).getD i 0 = l.getD i 0 % p := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ, ih]

theorem getD_padd (p : ℕ) (l m : List ℕ) (i : ℕ) :
    (padd p l m).getD i 0 = (l.getD i 0 + m.getD i 0) % p := by
  induction l generalizing m i with
  | nil => simp only [padd, getD_map_mod, List.getD_nil, Nat.zero_add]
  | cons a l ih =>
    cases m with
    | nil =>
      cases i with
      | zero => simp [padd]
      | succ i => simp only [padd, List.getD_cons_succ, getD_map_mod, List.getD_nil, Nat.add_zero]
    | cons b m =>
      cases i with
      | zero => simp [padd]
      | succ i => simp only [padd, List.getD_cons_succ, ih]

theorem getD_psmul (p a : ℕ) (l : List ℕ) (i : ℕ) :
    (psmul p a l).getD i 0 = a * l.getD i 0 % p := by
  induction l generalizing i with
  | nil => simp [psmul]
  | cons b l ih =>
    cases i with
    | zero => simp [psmul]
    | succ i => simp only [psmul, List.map_cons, List.getD_cons_succ] at ih ⊢; exact ih i

/-- two coefficient lists differ modulo `p` in one of the first `D + 1` places -/
def pdistinct (p D : ℕ) (l m : List ℕ) : Bool :=
  (List.range (D + 1)).any (fun i => l.getD i 0 % p != m.getD i 0 % p)

/-- `α` is not a root of a nonzero polynomial of degree `≤ D` -/
def Generic {F : Type*} [Field F] (p D : ℕ) (α : F) : Prop :=
  ∀ l : List ℕ, l.length ≤ D + 1 → (∃ i, (l.getD i 0 : ZMod p) ≠ 0) → peval α l ≠ 0

theorem peval_ne_of_pdistinct {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (D : ℕ)
    (α : F) (hα : Generic p D α) (l m : List ℕ) (hl : l.length ≤ D + 1) (hm : m.length ≤ D + 1)
    (h : pdistinct p D l m = true) : peval α l ≠ peval α m := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  intro heq
  set d := padd p l (psmul p (p - 1) m)
  have hd : peval α d = 0 := by
    simp only [d, peval_padd, peval_psmul, Nat.cast_sub hp1, CharP.cast_eq_zero, heq]
    ring
  apply hα d (by simp [d, length_padd, length_psmul]; omega) _ hd
  simp only [pdistinct, List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨i, _, hi⟩ := h
  refine ⟨i, ?_⟩
  simp only [d, getD_padd, getD_psmul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hp1, ZMod.natCast_self]
  intro h0
  apply hi
  rw [← ZMod.natCast_eq_natCast_iff']
  have : ((l.getD i 0 : ℕ) : ZMod p) = (m.getD i 0 : ℕ) := by linear_combination h0
  simpa using this

/-! Parity of a list of bits. -/
def xb (f : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | j :: js => xor (f j) (xb f js)

theorem isSquare_prod_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] (v : ℕ → F)
    (js : List ℕ) (hv : ∀ j ∈ js, v j ≠ 0) :
    IsSquare (js.map v).prod ↔ xb (fun j => !decide (IsSquare (v j))) js = false := by
  induction js with
  | nil => simp [xb]
  | cons j js ih =>
    have h1 : v j ≠ 0 := hv j (by simp)
    have h2 : (js.map v).prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]
      intro h; obtain ⟨j', hj', hz⟩ := List.mem_map.mp h; exact hv j' (by simp [hj']) hz
    simp only [List.map_cons, List.prod_cons, xb]
    rw [isSquare_mul_iff h1 h2, ih (fun j' hj' => hv j' (by simp [hj']))]
    by_cases hs : IsSquare (v j) <;> simp [hs]

/-- bit list to natural -/
def bitsOf : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (bitsOf l)

theorem testBit_bitsOf (l : List Bool) (i : ℕ) : (bitsOf l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [bitsOf]
  | cons b l ih =>
    cases i with
    | zero => simp [bitsOf]
    | succ i => simp [bitsOf, Nat.testBit_bit_succ, ih]

theorem bitsOf_lt (l : List Bool) : bitsOf l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsOf]
  | cons b l ih =>
    simp only [bitsOf, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

theorem of_allBelow {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true) {m : ℕ} (hm : m < n) :
    f m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h' | rfl
    · exact ih h.2 h'
    · exact h.1

/-- a polynomial grid: `(c, x, y)` and, for each of the nine offsets in `offs` order, either
`none` (the entry is zero) or `some (κ, κ nonsquare, factor indices)`. -/
abbrev PG := (List ℕ × List ℕ × List ℕ) × List (Option (ℕ × Bool × List ℕ))

def factOK (p : ℕ) [NeZero p] (I : List (List ℕ)) (e : List ℕ) : Option (ℕ × Bool × List ℕ) → Bool
  | none => pnorm e == []
  | some (κ, b, js) =>
    (κ % p != 0) && (b == !decide (IsSquare (κ : ZMod p))) && js.all (fun j => j < I.length) &&
      (pnorm (pmul p [κ] (pprod p (js.map (fun j => I.getD j [])))) == pnorm e)

def gridOK (p D : ℕ) [NeZero p] (I : List (List ℕ)) (g : PG) : Bool :=
  let c := g.1.1
  let x := g.1.2.1
  let y := g.1.2.2
  (c.length ≤ D + 1) && (x.length ≤ D + 1) && (y.length ≤ D + 1) && (g.2.length == 9) &&
  offs.all (fun q => offs.all (fun q' => q == q' || pdistinct p D (pent p c x y q) (pent p c x y q'))) &&
  (List.zip offs g.2).all (fun qf => factOK p I (pent p c x y qf.1) qf.2)

def gridSat (n : ℕ) (g : PG) : Bool :=
  g.2.all (fun f => match f with
    | none => true
    | some (_, b, js) => xb (fun j => n.testBit j) js == b)

def irrOK (p D : ℕ) (I : List (List ℕ)) : Bool :=
  I.all (fun P => (P.length ≤ D + 1) && (List.range (D + 1)).any (fun i => P.getD i 0 % p != 0))

/-- decision tree certificate: test bit `b` of the pattern; leaves name a grid of the catalogue -/
inductive DT where
  | l : ℕ → DT
  | n : ℕ → DT → DT → DT

def xbA (asg : List (ℕ × Bool)) : List ℕ → Option Bool
  | [] => some false
  | j :: js => match asg.lookup j, xbA asg js with
    | some a, some b => some (xor a b)
    | _, _ => none

def gridSatA (asg : List (ℕ × Bool)) (g : PG) : Bool :=
  g.2.all (fun f => match f with
    | none => true
    | some (_, b, js) => xbA asg js == some b)

def dtOK (cat : List PG) : DT → List (ℕ × Bool) → Bool
  | .l i, asg => match cat[i]? with
    | some g => gridSatA asg g
    | none => false
  | .n b t0 t1, asg => dtOK cat t0 ((b, false) :: asg) && dtOK cat t1 ((b, true) :: asg)

def Agree (n : ℕ) (asg : List (ℕ × Bool)) : Prop := ∀ j v, asg.lookup j = some v → n.testBit j = v

theorem xbA_sound {n : ℕ} {asg : List (ℕ × Bool)} (h : Agree n asg) :
    ∀ (js : List ℕ) (b : Bool), xbA asg js = some b → xb (fun j => n.testBit j) js = b := by
  intro js
  induction js with
  | nil => intro b hb; simp [xbA] at hb; simp [xb, hb]
  | cons j js ih =>
    intro b hb
    simp only [xbA] at hb
    split at hb
    · rename_i a c h1 h2
      simp only [Option.some.injEq] at hb
      simp only [xb, h j a h1, ih c h2, hb]
    · simp at hb

theorem gridSatA_sound {n : ℕ} {asg : List (ℕ × Bool)} (h : Agree n asg) (g : PG)
    (hg : gridSatA asg g = true) : gridSat n g = true := by
  simp only [gridSatA, gridSat, List.all_eq_true] at hg ⊢
  intro f hf
  have := hg f hf
  rcases f with _ | ⟨κ, b, js⟩
  · rfl
  · simp only [beq_iff_eq] at this ⊢
    exact xbA_sound h js b this

theorem agree_cons {n : ℕ} {asg : List (ℕ × Bool)} (h : Agree n asg) (b : ℕ) :
    Agree n ((b, n.testBit b) :: asg) := by
  intro j v hj
  simp only [List.lookup_cons] at hj
  split at hj
  · rename_i hjb
    simp only [Option.some.injEq] at hj
    rw [← hj, (beq_iff_eq.mp hjb)]
  · exact h j v hj

theorem dtOK_sound (cat : List PG) (t : DT) :
    ∀ (asg : List (ℕ × Bool)) (n : ℕ), dtOK cat t asg = true → Agree n asg →
      ∃ g ∈ cat, gridSat n g = true := by
  induction t with
  | l i =>
    intro asg n h ha
    simp only [dtOK] at h
    split at h
    · rename_i g hg
      exact ⟨g, List.mem_of_getElem? hg, gridSatA_sound ha g h⟩
    · simp at h
  | n b t0 t1 ih0 ih1 =>
    intro asg n h ha
    simp only [dtOK, Bool.and_eq_true] at h
    cases hb : n.testBit b
    · exact ih0 _ n h.1 (by have := agree_cons ha b; rwa [hb] at this)
    · exact ih1 _ n h.2 (by have := agree_cons ha b; rwa [hb] at this)

def coverOK (p D : ℕ) [NeZero p] (I : List (List ℕ)) (cat : List PG) (t : DT) : Bool :=
  irrOK p D I && cat.all (gridOK p D I) && dtOK cat t []

/-! Compact encodings of catalogues (decoded by the kernel; soundness does not depend on them). -/

def ndigits (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, c => c % p :: ndigits p k (c / p)

def linI (p : ℕ) (T : List ℕ) : List (List ℕ) := T.map (fun t => [(p - t) % p, 1])

def linFact (p : ℕ) [NeZero p] (T : List ℕ) (e : List ℕ) : Option (ℕ × Bool × List ℕ) :=
  let A := e.getD 0 0
  let B := e.getD 1 0
  if B = 0 then (if A = 0 then none else some (A, !decide (IsSquare (A : ZMod p)), []))
  else some (B, !decide (IsSquare (B : ZMod p)),
    (List.range T.length).filter (fun j => (A + T.getD j 0 * B) % p == 0))

def linPG (p : ℕ) [NeZero p] (T : List ℕ) (g : List ℕ) : PG :=
  let c := [g.getD 0 0, g.getD 1 0]
  let x := [g.getD 2 0, g.getD 3 0]
  let y := [g.getD 4 0, g.getD 5 0]
  ((c, x, y), offs.map (fun q => linFact p T (pent p c x y q)))

def decE (p : ℕ) [NeZero p] : List ℕ → Option (ℕ × Bool × List ℕ)
  | [] => none
  | κ :: js => some (κ, !decide (IsSquare (κ : ZMod p)), js)

def polyPG (p D : ℕ) [NeZero p] (g : ℕ × ℕ × ℕ × List (List ℕ)) : PG :=
  ((ndigits p (D + 1) g.1, ndigits p (D + 1) g.2.1, ndigits p (D + 1) g.2.2.1), g.2.2.2.map (decE p))

end PK

-- ===== PGridSem =====
namespace PK
open OMA.S_oeis_a308838

theorem length_pent (p : ℕ) (c x y : List ℕ) (q : ℤ × ℤ) :
    (pent p c x y q).length = max (max c.length x.length) y.length := by
  simp [pent, length_padd, length_psmul]

theorem exists_zip_of_mem {α β : Type*} {l : List α} {m : List β} (h : l.length = m.length)
    {a : α} (ha : a ∈ l) : ∃ b, (a, b) ∈ List.zip l m := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  refine ⟨m[i]'(h ▸ hi), ?_⟩
  rw [List.mem_iff_getElem]
  refine ⟨i, by rw [List.length_zip, ← h, min_self]; exact hi, ?_⟩
  simp

section
variable {p : ℕ} [hpf : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]

theorem good_of_grid (hp2 : p ≠ 2) {D : ℕ} {I : List (List ℕ)} {k : ℕ}
    (hcard : Fintype.card F = p ^ k) (hk : Odd k) (α : F) (hα : Generic p D α)
    (hI : irrOK p D I = true) (g : PG) (hg : gridOK p D I g = true) (n : ℕ)
    (hn : ∀ j < I.length, n.testBit j = !decide (IsSquare (peval α (I.getD j []))))
    (hs : gridSat n g = true) :
    Good (peval α g.1.1) (peval α g.1.2.1) (peval α g.1.2.2) := by
  have hp1 : 1 ≤ p := hpf.out.one_lt.le
  obtain ⟨⟨c, x, y⟩, fs⟩ := g
  simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hc, hx⟩, hy⟩, hlen⟩, hdist⟩, hfac⟩ := hg
  simp only at hc hx hy hlen hdist hfac ⊢
  have hlenD : ∀ q, (pent p c x y q).length ≤ D + 1 := by
    intro q; rw [length_pent]; omega
  -- irreducibles evaluate to nonzero values
  have hIne : ∀ j < I.length, peval α (I.getD j []) ≠ 0 := by
    intro j hj
    simp only [irrOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_range, bne_iff_ne, ne_eq] at hI
    have hmem : I.getD j [] ∈ I := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨hl, i, _, hi⟩ := hI _ hmem
    apply hα _ hl
    refine ⟨i, ?_⟩
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact hi (Nat.mod_eq_zero_of_dvd hd)
  constructor
  · intro q hq
    rw [← peval_pent p hp1 α c x y hq]
    have hq' : q ∈ offs := (mem_T9_iff q).mp hq
    obtain ⟨f, hqf⟩ := exists_zip_of_mem (m := fs) (by simp [offs, hlen]) hq'
    have hfOK := hfac _ hqf
    have hsat : f ∈ fs := List.of_mem_zip hqf |>.2
    simp only [gridSat, List.all_eq_true] at hs
    have hsf := hs f hsat
    rcases f with _ | ⟨κ, b, js⟩
    · simp only [factOK, beq_iff_eq] at hfOK
      rw [← peval_pnorm α, hfOK]; exact ⟨0, by simp [peval]⟩
    · simp only [factOK, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at hfOK
      obtain ⟨⟨⟨hκ, hb⟩, hjs⟩, heq⟩ := hfOK
      simp only [beq_iff_eq] at hsf
      rw [← peval_pnorm α, ← heq, peval_pnorm α, peval_pmul p α, peval_pprod p α]
      have hval : peval α [κ] = (κ : F) := by simp [peval]
      rw [hval, List.map_map]
      have hκF : (κ : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p]
        intro hd; exact hκ (Nat.mod_eq_zero_of_dvd hd)
      have hκZ : (κ : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; exact hκ (Nat.mod_eq_zero_of_dvd hd)
      have hv : ∀ j ∈ js, ((fun j => peval α (I.getD j [])) j) ≠ 0 := fun j hj => hIne j (hjs j hj)
      have hprod : (js.map (fun j => peval α (I.getD j []))).prod ≠ 0 := by
        rw [Ne, List.prod_eq_zero_iff]
        intro h; obtain ⟨j', hj', hz⟩ := List.mem_map.mp h; exact hv j' hj' hz
      have e1 : ((peval α ∘ fun j => I.getD j []) ) = (fun j => peval α (I.getD j [])) := rfl
      rw [e1, isSquare_mul_iff hκF hprod, isSquare_prod_iff _ js hv]
      have hκι : (κ : F) = ι p F (κ : ZMod p) := by simp
      rw [hκι, isSquare_ι_iff hp2 hcard hκZ]
      have hxb : xb (fun j => !decide (IsSquare (peval α (I.getD j [])))) js =
          xb (fun j => n.testBit j) js := by
        have : ∀ js' : List ℕ, (∀ j ∈ js', j < I.length) →
            xb (fun j => !decide (IsSquare (peval α (I.getD j [])))) js' = xb (fun j => n.testBit j) js' := by
          intro js' h
          induction js' with
          | nil => rfl
          | cons j js' ih =>
            simp only [xb]
            rw [hn j (h j (by simp)), ih (fun j' hj' => h j' (by simp [hj']))]
        exact this js hjs
      rw [hxb, hsf, hb]
      by_cases hsq : IsSquare (κ : ZMod p) <;> simp [hsq, hk]
  · intro q hq q' hq' heq
    by_contra hne
    rw [← peval_pent p hp1 α c x y hq, ← peval_pent p hp1 α c x y hq'] at heq
    have hd := hdist q ((mem_T9_iff q).mp hq) q' ((mem_T9_iff q').mp hq')
    rcases hd with hd | hd
    · exact hne hd
    · exact peval_ne_of_pdistinct p D α hα _ _ (hlenD q) (hlenD q') hd heq

theorem not_parker_of_cover (hp2 : p ≠ 2) {D : ℕ} {I : List (List ℕ)} {cat : List PG} {t : DT}
    (hcov : coverOK p D I cat t = true) {k : ℕ} (hq : Fintype.card F = p ^ k) (hk : Odd k) (α : F)
    (hα : Generic p D α) : ¬ IsParker F := by
  simp only [coverOK, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨⟨hI, hgs⟩, hall⟩ := hcov
  set bl := I.map (fun P => !decide (IsSquare (peval α P))) with hbl
  set n := bitsOf bl
  have hn : ∀ j < I.length, n.testBit j = !decide (IsSquare (peval α (I.getD j []))) := by
    intro j hj
    simp only [n, testBit_bitsOf, bl]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
    simp
  obtain ⟨g, hgmem, hsat⟩ := dtOK_sound cat t [] n hall (by intro j v h; simp at h)
  exact not_parker_of_good (good_of_grid hp2 hq hk α hα hI g (hgs g hgmem) n hn hsat)

end

end PK

-- ===== IntCov =====
namespace PK
open OMA.S_oeis_a308838

/-! ## Covering certificate for large primes by integer Lucas squares of 13-smooth numbers -/

def basisZ : List ℤ := [-1, 2, 3, 5, 7, 11, 13]

def ient (c x y : ℤ) (q : ℤ × ℤ) : ℤ := c + q.1 * x + q.2 * y

/-- integer grid: `(c, x, y)` and for each offset either `none` (entry zero) or
`some (js, r)` with entry `= (∏ basisZ[js]) * r ^ 2`. -/
abbrev IG := (ℤ × ℤ × ℤ) × List (Option (List ℕ × ℕ))

def ifactOK (e : ℤ) : Option (List ℕ × ℕ) → Bool
  | none => e == 0
  | some (js, r) => js.all (fun j => j < 7) && (1 ≤ r) && (r ≤ 176) &&
      (e == (js.map (fun j => basisZ.getD j 1)).prod * ((r : ℤ) * r))

def igridOK (g : IG) : Bool :=
  let c := g.1.1
  let x := g.1.2.1
  let y := g.1.2.2
  (g.2.length == 9) && (List.zip offs g.2).all (fun qf => ifactOK (ient c x y qf.1) qf.2) &&
    offs.all (fun q => offs.all (fun q' => q == q' ||
      (ient c x y q != ient c x y q' && (ient c x y q - ient c x y q').natAbs ≤ 176)))

def igridSat (n : ℕ) (g : IG) : Bool :=
  g.2.all (fun f => match f with
    | none => true
    | some (js, _) => xb (fun j => n.testBit j) js == false)

def icoverOK (cat : List IG) : Bool :=
  cat.all igridOK && allBelow 128 (fun n => cat.any (igridSat n))

section
variable {p : ℕ} [hpf : Fact p.Prime]

theorem basisZ_ne_zero (hp : 176 < p) (j : ℕ) (hj : j < 7) : ((basisZ.getD j 1 : ℤ) : ZMod p) ≠ 0 := by
  have h : ∀ j < 7, (basisZ.getD j 1).natAbs < 14 ∧ basisZ.getD j 1 ≠ 0 := by decide
  obtain ⟨h1, h2⟩ := h j hj
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_natCast] at this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h2) this
  omega

theorem good_of_igrid (hp : 176 < p) (g : IG) (hg : igridOK g = true) (n : ℕ)
    (hn : ∀ j < 7, n.testBit j = !decide (IsSquare ((basisZ.getD j 1 : ℤ) : ZMod p)))
    (hs : igridSat n g = true) :
    Good ((g.1.1 : ℤ) : ZMod p) ((g.1.2.1 : ℤ) : ZMod p) ((g.1.2.2 : ℤ) : ZMod p) := by
  obtain ⟨⟨c, x, y⟩, fs⟩ := g
  simp only [igridOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨hlen, hfac⟩, hdist⟩ := hg
  simp only at hlen hfac hdist ⊢
  have hent : ∀ q, ent ((c : ℤ) : ZMod p) (x : ZMod p) (y : ZMod p) q = ((ient c x y q : ℤ) : ZMod p) := by
    intro q; simp [ent, ient]
  constructor
  · intro q hq
    rw [hent]
    have hq' : q ∈ offs := (mem_T9_iff q).mp hq
    obtain ⟨f, hqf⟩ := exists_zip_of_mem (m := fs) (by simp [offs, hlen]) hq'
    have hfOK := hfac _ hqf
    have hsf : f ∈ fs := (List.of_mem_zip hqf).2
    simp only [igridSat, List.all_eq_true] at hs
    have hsat := hs f hsf
    rcases f with _ | ⟨js, r⟩
    · simp only [ifactOK, beq_iff_eq] at hfOK
      rw [hfOK]; exact ⟨0, by simp⟩
    · simp only [ifactOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hfOK
      obtain ⟨⟨⟨hjs, _⟩, _⟩, he⟩ := hfOK
      simp only [beq_iff_eq] at hsat
      rw [he]
      push_cast
      rw [List.map_map]
      have hv : ∀ j ∈ js, ((fun j => ((basisZ.getD j 1 : ℤ) : ZMod p)) j) ≠ 0 :=
        fun j hj => basisZ_ne_zero hp j (hjs j hj)
      have hsq : IsSquare ((js.map (fun j => ((basisZ.getD j 1 : ℤ) : ZMod p))).prod) := by
        rw [isSquare_prod_iff _ js hv]
        have : ∀ js' : List ℕ, (∀ j ∈ js', j < 7) →
            xb (fun j => !decide (IsSquare (((basisZ.getD j 1 : ℤ) : ZMod p)))) js' =
              xb (fun j => n.testBit j) js' := by
          intro js' h
          induction js' with
          | nil => rfl
          | cons j js' ih =>
            simp only [xb]
            rw [hn j (h j (by simp)), ih (fun j' hj' => h j' (by simp [hj']))]
        rw [this js hjs, hsat]
      obtain ⟨s, hs'⟩ := hsq
      refine ⟨s * r, ?_⟩
      have e1 : (List.map (Int.cast ∘ fun j => basisZ.getD j 1) js).prod =
          (js.map (fun j => ((basisZ.getD j 1 : ℤ) : ZMod p))).prod := rfl
      rw [e1, hs']; ring
  · intro q hq q' hq' heq
    by_contra hne
    rw [hent, hent] at heq
    have hd := hdist q ((mem_T9_iff q).mp hq) q' ((mem_T9_iff q').mp hq')
    rcases hd with hd | ⟨hd1, hd2⟩
    · exact hne hd
    · have h0 : (((ient c x y q - ient c x y q') : ℤ) : ZMod p) = 0 := by push_cast; rw [heq]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have := Int.natAbs_dvd_natAbs.mpr h0
      simp only [Int.natAbs_natCast] at this
      have hpos : 0 < (ient c x y q - ient c x y q').natAbs := by
        rw [Int.natAbs_pos]; exact sub_ne_zero.mpr hd1
      have := Nat.le_of_dvd hpos this
      omega

theorem exists_good_of_icover (hp : 176 < p) {cat : List IG} (hcov : icoverOK cat = true) :
    ∃ c x y : ZMod p, Good c x y := by
  classical
  simp only [icoverOK, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨hgs, hall⟩ := hcov
  set bl := basisZ.map (fun b => !decide (IsSquare ((b : ℤ) : ZMod p)))
  set n := bitsOf bl
  have hnlt : n < 128 := by
    have h := bitsOf_lt bl
    have hl : bl.length = 7 := by simp [bl, basisZ]
    rw [hl] at h; exact h
  have hn : ∀ j < 7, n.testBit j = !decide (IsSquare ((basisZ.getD j 1 : ℤ) : ZMod p)) := by
    intro j hj
    simp only [n, testBit_bitsOf, bl]
    rw [List.getD_eq_getElem _ _ (by simpa [basisZ] using hj),
      List.getD_eq_getElem _ _ (by simpa [basisZ] using hj)]
    simp
  have h := of_allBelow hall hnlt
  simp only [List.any_eq_true] at h
  obtain ⟨g, hgmem, hsat⟩ := h
  exact ⟨_, _, _, good_of_igrid hp g (hgs g hgmem) n hn hsat⟩

end

end PK

-- ===== DataInt =====
namespace PK

def intCat : List IG := [
  ((0, 4, 5), [some ([0], 3), some ([0], 2), some ([], 1), some ([0, 3], 1), none, some ([3], 1), some ([0], 1), some ([], 2), some ([], 3)]),
  ((9, 7, 16), [some ([0, 1, 4], 1), some ([1], 1), some ([1], 3), some ([0, 4], 1), some ([], 3), some ([], 5), none, some ([], 4), some ([1], 4)]),
  ((0, 24, 25), [some ([0], 7), some ([0, 1, 2], 2), some ([], 1), some ([0], 5), none, some ([], 5), some ([0], 1), some ([1, 2], 2), some ([], 7)]),
  ((8, 1, 7), [none, some ([4], 1), some ([1, 4], 1), some ([], 1), some ([1], 2), some ([2, 3], 1), some ([1], 1), some ([], 3), some ([], 4)]),
  ((1, 6, 9), [some ([0, 1, 4], 1), some ([0, 3], 1), some ([], 2), some ([0, 1], 2), some ([], 1), some ([1, 3], 1), some ([0, 1], 1), some ([4], 1), some ([], 4)]),
  ((5, 4, 11), [some ([0, 1, 3], 1), some ([], 1), some ([2], 2), some ([0, 1, 2], 1), some ([3], 1), some ([], 4), some ([0, 1], 1), some ([], 3), some ([3], 2)]),
  ((-7, 11, 32), [some ([0, 1], 5), some ([0, 1], 3), some ([1, 4], 1), some ([0, 2, 6], 1), some ([0, 4], 1), some ([], 5), some ([0, 4], 2), some ([], 2), some ([], 6)]),
  ((0, 16, 65), [some ([0], 9), some ([0], 4), some ([], 7), some ([0, 3, 6], 1), none, some ([3, 6], 1), some ([0], 7), some ([], 4), some ([], 9)]),
  ((9, 2, 7), [none, some ([4], 1), some ([1, 4], 1), some ([1], 1), some ([], 3), some ([], 4), some ([], 2), some ([5], 1), some ([1], 3)]),
  ((0, 3, 13), [some ([0], 4), some ([0, 2], 1), some ([1, 3], 1), some ([0, 6], 1), none, some ([6], 1), some ([0, 1, 3], 1), some ([2], 1), some ([], 4)]),
  ((5, 4, 19), [some ([0, 1], 3), some ([], 1), some ([3], 2), some ([0, 1, 4], 1), some ([3], 1), some ([1, 2], 2), some ([0, 1, 3], 1), some ([], 3), some ([4], 2)]),
  ((9, 5, 16), [some ([0, 2], 2), some ([], 2), some ([3], 2), some ([0, 4], 1), some ([], 3), some ([], 5), some ([0, 1], 1), some ([1, 4], 1), some ([1, 2, 3], 1)]),
  ((-13, 5, 17), [some ([0, 3, 4], 1), some ([0, 1], 3), some ([0], 1), some ([0, 1, 2, 3], 1), some ([0, 6], 1), some ([], 2), some ([0], 5), some ([0, 1], 2), some ([], 3)]),
  ((25, 24, 31), [some ([0, 1, 2, 3], 1), some ([], 1), some ([1], 4), some ([0, 1, 2], 1), some ([], 5), some ([1, 4], 2), some ([1], 3), some ([], 7), some ([3], 4)]),
  ((8, 1, 5), [some ([1], 1), some ([4], 1), some ([2], 2), some ([2], 1), some ([1], 2), some ([6], 1), some ([], 2), some ([], 3), some ([1, 4], 1)]),
  ((1, 9, 12), [some ([0, 3], 2), some ([0, 1], 2), some ([], 2), some ([0, 5], 1), some ([], 1), some ([6], 1), some ([0, 1], 1), some ([1, 3], 1), some ([1, 5], 1)]),
  ((-8, 5, 19), [some ([0, 1], 4), some ([0, 6], 1), some ([1, 2], 1), some ([0, 2], 3), some ([0, 1], 2), some ([5], 1), some ([0, 1, 5], 1), some ([0, 2], 1), some ([], 4)]),
  ((11, 2, 31), [some ([0, 1, 5], 1), some ([], 3), some ([1, 3], 2), some ([0, 3], 2), some ([5], 1), some ([1, 2, 4], 1), some ([0, 1], 3), some ([6], 1), some ([5], 2)]),
  ((-13, 14, 53), [some ([0, 3], 4), some ([0, 2], 3), some ([1, 6], 1), some ([0, 1, 2, 5], 1), some ([0, 6], 1), some ([1, 3], 2), some ([0, 6], 2), some ([], 1), some ([1, 2], 3)]),
  ((8, 41, 47), [some ([0, 3], 4), some ([0, 2, 5], 1), some ([1, 4], 1), some ([0, 2, 6], 1), some ([1], 2), some ([3, 5], 1), some ([1], 1), some ([], 7), some ([1, 2], 4)])]

def smallPrimes : List ℕ := [29, 37, 41, 53, 59, 61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

instance fact29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩
theorem sg29 : Good (0 : ZMod 29) 1 5 := by unfold Good; decide +kernel
instance fact37 : Fact (Nat.Prime 37) := ⟨by norm_num⟩
theorem sg37 : Good (0 : ZMod 37) 1 10 := by unfold Good; decide +kernel
instance fact41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
theorem sg41 : Good (0 : ZMod 41) 1 9 := by unfold Good; decide +kernel
instance fact53 : Fact (Nat.Prime 53) := ⟨by norm_num⟩
theorem sg53 : Good (0 : ZMod 53) 1 10 := by unfold Good; decide +kernel
instance fact59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩
theorem sg59 : Good (21 : ZMod 59) 1 5 := by unfold Good; decide +kernel
instance fact61 : Fact (Nat.Prime 61) := ⟨by norm_num⟩
theorem sg61 : Good (0 : ZMod 61) 1 4 := by unfold Good; decide +kernel
instance fact71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
theorem sg71 : Good (5 : ZMod 71) 1 4 := by unfold Good; decide +kernel
instance fact73 : Fact (Nat.Prime 73) := ⟨by norm_num⟩
theorem sg73 : Good (0 : ZMod 73) 1 3 := by unfold Good; decide +kernel
instance fact79 : Fact (Nat.Prime 79) := ⟨by norm_num⟩
theorem sg79 : Good (10 : ZMod 79) 1 9 := by unfold Good; decide +kernel
instance fact83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩
theorem sg83 : Good (37 : ZMod 83) 1 27 := by unfold Good; decide +kernel
instance fact89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩
theorem sg89 : Good (9 : ZMod 89) 1 8 := by unfold Good; decide +kernel
instance fact97 : Fact (Nat.Prime 97) := ⟨by norm_num⟩
theorem sg97 : Good (0 : ZMod 97) 1 3 := by unfold Good; decide +kernel
instance fact101 : Fact (Nat.Prime 101) := ⟨by norm_num⟩
theorem sg101 : Good (0 : ZMod 101) 1 5 := by unfold Good; decide +kernel
instance fact103 : Fact (Nat.Prime 103) := ⟨by norm_num⟩
theorem sg103 : Good (8 : ZMod 103) 1 7 := by unfold Good; decide +kernel
instance fact107 : Fact (Nat.Prime 107) := ⟨by norm_num⟩
theorem sg107 : Good (41 : ZMod 107) 1 7 := by unfold Good; decide +kernel
instance fact109 : Fact (Nat.Prime 109) := ⟨by norm_num⟩
theorem sg109 : Good (0 : ZMod 109) 1 4 := by unfold Good; decide +kernel
instance fact113 : Fact (Nat.Prime 113) := ⟨by norm_num⟩
theorem sg113 : Good (8 : ZMod 113) 1 7 := by unfold Good; decide +kernel
instance fact127 : Fact (Nat.Prime 127) := ⟨by norm_num⟩
theorem sg127 : Good (16 : ZMod 127) 1 15 := by unfold Good; decide +kernel
instance fact131 : Fact (Nat.Prime 131) := ⟨by norm_num⟩
theorem sg131 : Good (34 : ZMod 131) 1 30 := by unfold Good; decide +kernel
instance fact137 : Fact (Nat.Prime 137) := ⟨by norm_num⟩
theorem sg137 : Good (8 : ZMod 137) 1 7 := by unfold Good; decide +kernel
instance fact139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩
theorem sg139 : Good (37 : ZMod 139) 1 8 := by unfold Good; decide +kernel
instance fact149 : Fact (Nat.Prime 149) := ⟨by norm_num⟩
theorem sg149 : Good (0 : ZMod 149) 1 5 := by unfold Good; decide +kernel
instance fact151 : Fact (Nat.Prime 151) := ⟨by norm_num⟩
theorem sg151 : Good (9 : ZMod 151) 1 8 := by unfold Good; decide +kernel
instance fact157 : Fact (Nat.Prime 157) := ⟨by norm_num⟩
theorem sg157 : Good (0 : ZMod 157) 1 10 := by unfold Good; decide +kernel
instance fact163 : Fact (Nat.Prime 163) := ⟨by norm_num⟩
theorem sg163 : Good (25 : ZMod 163) 1 10 := by unfold Good; decide +kernel
instance fact167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩
theorem sg167 : Good (57 : ZMod 167) 1 8 := by unfold Good; decide +kernel
instance fact173 : Fact (Nat.Prime 173) := ⟨by norm_num⟩
theorem sg173 : Good (24 : ZMod 173) 1 10 := by unfold Good; decide +kernel

end PK

namespace PK
theorem intOK : icoverOK intCat = true := by decide +kernel
end PK

-- ===== Primes =====
namespace PK

def Lp : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 31, 43, 47, 67]

theorem small_mem (n : ℕ) (hn : n < 177) (h13 : 13 < n) (hL : n ∉ Lp) (hs : n ∉ smallPrimes) :
    2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n ∨ 13 ∣ n := by
  have key : (List.range 177).all (fun n => decide (n ≤ 13) || Lp.contains n || smallPrimes.contains n ||
      n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 || n % 13 == 0) = true := by
    decide +kernel
  rw [List.all_eq_true] at key
  have := key n (List.mem_range.mpr hn)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at this
  rcases this with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · omega
  · exact absurd h hL
  · exact absurd h hs
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h))
  · exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h)))))

theorem prime_good (p : ℕ) [hp : Fact p.Prime] (h13 : 13 < p) (hL : p ∉ Lp) :
    ∃ c x y : ZMod p, Good c x y := by
  by_cases hbig : 176 < p
  · exact exists_good_of_icover hbig intOK
  have hmem : p ∈ smallPrimes := by
    by_contra hs
    have hd := small_mem p (by omega) h13 hL hs
    have hpr := hp.out
    rcases hd with hd | hd | hd | hd | hd | hd <;>
      · rcases hpr.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, _, _, sg29⟩,
      ⟨_, _, _, sg37⟩,
      ⟨_, _, _, sg41⟩,
      ⟨_, _, _, sg53⟩,
      ⟨_, _, _, sg59⟩,
      ⟨_, _, _, sg61⟩,
      ⟨_, _, _, sg71⟩,
      ⟨_, _, _, sg73⟩,
      ⟨_, _, _, sg79⟩,
      ⟨_, _, _, sg83⟩,
      ⟨_, _, _, sg89⟩,
      ⟨_, _, _, sg97⟩,
      ⟨_, _, _, sg101⟩,
      ⟨_, _, _, sg103⟩,
      ⟨_, _, _, sg107⟩,
      ⟨_, _, _, sg109⟩,
      ⟨_, _, _, sg113⟩,
      ⟨_, _, _, sg127⟩,
      ⟨_, _, _, sg131⟩,
      ⟨_, _, _, sg137⟩,
      ⟨_, _, _, sg139⟩,
      ⟨_, _, _, sg149⟩,
      ⟨_, _, _, sg151⟩,
      ⟨_, _, _, sg157⟩,
      ⟨_, _, _, sg163⟩,
      ⟨_, _, _, sg167⟩,
      ⟨_, _, _, sg173⟩]

end PK

-- ===== Even =====
namespace PK
open OMA.S_oeis_a308838

section
variable {F : Type*} [Field F] [Fintype F]

theorem exists_gen : ∃ g : F, ∀ x : F, x ≠ 0 → ∃ n : ℕ, g ^ n = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨g, fun x hx => ?_⟩
  have hmem := hg (Units.mk0 x hx)
  rw [← mem_powers_iff_mem_zpowers] at hmem
  obtain ⟨n, hn⟩ := hmem
  refine ⟨n, ?_⟩
  have := congrArg Units.val hn
  simpa using this

/-- a generator has order at least `|F| - 1` -/
theorem gen_pow_eq_one {g : F} (hg : ∀ x : F, x ≠ 0 → ∃ n : ℕ, g ^ n = x) {d : ℕ} (hd : 0 < d)
    (h1 : g ^ d = 1) : Fintype.card F - 1 ≤ d := by
  classical
  have hsub : (Finset.univ.filter (fun x : F => x ≠ 0)) ⊆
      (Finset.univ : Finset (Fin d)).image (fun i : Fin d => g ^ i.val) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨n, rfl⟩ := hg x hx
    refine Finset.mem_image.mpr ⟨⟨n % d, Nat.mod_lt _ hd⟩, Finset.mem_univ _, ?_⟩
    simp only
    rw [← pow_eq_pow_mod n h1]
  have h2 := Finset.card_le_card hsub
  have h3 : (Finset.univ.filter (fun x : F => x ≠ 0)).card = Fintype.card F - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [h3] at h2
  exact h2.trans (Finset.card_image_le.trans (by simp))

end

section
variable {p : ℕ} [hpf : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]

/-- the points `a + b θ` for `θ` outside the prime field are distinct -/
theorem pt_inj {θ : F} (hθ : ∀ a : ZMod p, ι p F a ≠ θ) {a b a' b' : ZMod p}
    (h : ι p F a + ι p F b * θ = ι p F a' + ι p F b' * θ) : a = a' ∧ b = b' := by
  by_cases hb : b = b'
  · subst hb
    refine ⟨(ι p F).injective (by linear_combination h), rfl⟩
  · exfalso
    apply hθ ((a' - a) / (b - b'))
    have hne : ι p F (b - b') ≠ 0 := by
      rw [map_ne_zero]; exact sub_ne_zero.mpr hb
    rw [map_div₀]
    field_simp
    rw [map_sub, map_sub]
    linear_combination -h

theorem ent_pt (c0 c1 x0 x1 y0 y1 : ZMod p) (θ : F) (q : ℤ × ℤ) :
    ent (ι p F c0 + ι p F c1 * θ) (ι p F x0 + ι p F x1 * θ) (ι p F y0 + ι p F y1 * θ) q =
      ι p F (c0 + q.1 * x0 + q.2 * y0) + ι p F (c1 + q.1 * x1 + q.2 * y1) * θ := by
  simp only [ent, map_add, map_mul, map_intCast]; ring

/-- Even degree, `p ≥ 11`: the prime field consists of squares. -/
theorem even_good_big (hp2 : p ≠ 2) (hp11 : 11 ≤ p) {k : ℕ} (hq : Fintype.card F = p ^ k)
    (hk : Even k) : ∃ c x y : F, Good c x y := by
  refine ⟨0, 1, 3, ?_, ?_⟩
  · intro q _
    have he : ent (0 : F) 1 3 q = ι p F ((q.1 + 3 * q.2 : ℤ) : ZMod p) := by
      rw [map_intCast]; simp [ent]; ring
    rw [he]
    by_cases h0 : ((q.1 + 3 * q.2 : ℤ) : ZMod p) = 0
    · rw [h0, map_zero]; exact ⟨0, by simp⟩
    · rw [isSquare_ι_iff hp2 hq h0]
      intro hodd; exact absurd hk (Nat.not_even_iff_odd.mpr hodd)
  · intro q hq q' hq' heq
    have he : ∀ q : ℤ × ℤ, ent (0 : F) 1 3 q = ι p F ((q.1 + 3 * q.2 : ℤ) : ZMod p) := by
      intro q; rw [map_intCast]; simp [ent]; ring
    rw [he, he] at heq
    have h := (ι p F).injective heq
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hb : ∀ q ∈ T9, ∀ q' ∈ T9, q = q' ∨
        ((q.1 + 3 * q.2 - (q'.1 + 3 * q'.2) : ℤ) ≠ 0 ∧ (q.1 + 3 * q.2 - (q'.1 + 3 * q'.2)).natAbs ≤ 8) := by
      decide
    rcases hb q hq q' hq' with h' | ⟨hne, hle⟩
    · exact h'
    · exfalso
      have := Int.natAbs_dvd_natAbs.mpr h
      simp only [Int.natAbs_natCast] at this
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
      omega

theorem frob_fix {m : ℕ} {z w : F} (hz : z ^ p ^ m = z) (hw : w ^ p ^ m = w) (a b : ℤ)
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (hb : b ∈ ({-1, 0, 1} : Finset ℤ)) (hp2 : p ≠ 2) :
    ((a : F) * z + (b : F) * w) ^ p ^ m = (a : F) * z + (b : F) * w := by
  have hodd : Odd (p ^ m) := (hpf.out.odd_of_ne_two hp2).pow
  have hc : ∀ c : ℤ, c ∈ ({-1, 0, 1} : Finset ℤ) → (c : F) ^ p ^ m = (c : F) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · simp [hodd.neg_one_pow]
    · simp [zero_pow (pow_ne_zero m hpf.out.ne_zero)]
    · simp
  rw [add_pow_char_pow, mul_pow, mul_pow, hc a ha, hc b hb, hz, hw]

/-- Even degree `2m`, `m ≥ 2`: the subfield of index two consists of squares. -/
theorem even_good_small (hp2 : p ≠ 2) {m : ℕ} (hm : 2 ≤ m) (hq : Fintype.card F = p ^ (2 * m)) :
    ∃ c x y : F, Good c x y := by
  obtain ⟨g, hg⟩ := exists_gen (F := F)
  have hp1 : 2 ≤ p := hpf.out.two_le
  have hg0 : g ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hg 1 one_ne_zero
    rw [h0] at hn
    rcases n with _ | n
    · -- g^0 = 1 fine; use another element
      have hcard : 2 < Fintype.card F := by
        rw [hq]; calc 2 < p ^ 2 := by nlinarith
          _ ≤ p ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      obtain ⟨x, hx0, hx1⟩ : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
        by_contra hcon
        push Not at hcon
        have : (Finset.univ : Finset F) ⊆ {0, 1} := by
          intro x _
          by_cases h : x = 0
          · simp [h]
          · simp [hcon x h]
        have := Finset.card_le_card this
        rw [Finset.card_univ] at this
        have := this.trans (Finset.card_le_two)
        omega
      obtain ⟨n', hn'⟩ := hg x hx0
      rcases n' with _ | n'
      · exact hx1 (by rw [← hn', pow_zero])
      · rw [h0, zero_pow (Nat.succ_ne_zero _)] at hn'; exact hx0 hn'.symm
    · rw [zero_pow (Nat.succ_ne_zero _)] at hn; exact zero_ne_one hn
  set N := p ^ m with hN
  have hN2 : 4 ≤ N := by
    calc 4 ≤ p ^ 2 := by nlinarith
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
  have hqN : Fintype.card F = N * N := by rw [hq, hN, ← pow_add, two_mul]
  set θ := g ^ (N + 1)
  have hθ1 : θ ^ (N - 1) = 1 := by
    rw [← pow_mul]
    have : (N + 1) * (N - 1) = Fintype.card F - 1 := by
      rw [hqN]
      have h1 : 1 ≤ N := by omega
      have h2 : 1 ≤ N * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
      zify [h1, h2]; ring
    rw [this, FiniteField.pow_card_sub_one_eq_one g hg0]
  have hθN : θ ^ N = θ := by
    have : N = (N - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, hθ1, one_mul]
  have hθ0 : θ ≠ 0 := pow_ne_zero _ hg0
  have hθF : ∀ a : ZMod p, ι p F a ≠ θ := by
    intro a ha
    have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact hθ0 ha.symm
    have h1 : θ ^ (p - 1) = 1 := by
      rw [← ha, ← map_pow, ZMod.pow_card_sub_one_eq_one ha0, map_one]
    rw [← pow_mul] at h1
    have hpos : 0 < (N + 1) * (p - 1) := by apply Nat.mul_pos <;> omega
    have := gen_pow_eq_one hg hpos h1
    rw [hqN] at this
    have hNp : p ≤ N / 2 + 1 := by
      have : p * 2 ≤ N := by
        calc p * 2 ≤ p * p := Nat.mul_le_mul_left _ (by omega)
          _ = p ^ 2 := by ring
          _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have h4 : N * N - 1 ≤ (N + 1) * (p - 1) := this
    have h5 : (N + 1) * (p - 1) ≤ (N + 1) * (N / 2) := Nat.mul_le_mul_left _ (by omega)
    have h6 : (N + 1) * (N / 2) * 2 ≤ (N + 1) * N := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self N 2)
    have h7 : 4 * N ≤ N * N := Nat.mul_le_mul_right N hN2
    have e1 : (N + 1) * N = N * N + N := by ring
    rw [e1] at h6
    generalize N * N = A at *
    generalize (N + 1) * (N / 2) = B at *
    generalize (N + 1) * (p - 1) = C at *
    omega
  -- every element fixed by `z ↦ z ^ N` is a square
  have hsq : ∀ z : F, z ^ N = z → IsSquare z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]; exact ⟨0, by simp⟩
    rw [FiniteField.isSquare_iff (ringChar_ne_two (F := F) hp2) hz0]
    have hNodd : Odd N := (hpf.out.odd_of_ne_two hp2).pow
    obtain ⟨t, ht⟩ := hNodd
    have hzN1 : z ^ (N - 1) = 1 := by
      have : N = (N - 1) + 1 := by omega
      have h := hz
      conv_lhs at h => rw [this, pow_succ]
      exact mul_right_cancel₀ hz0 (by rw [one_mul]; exact h)
    have : Fintype.card F / 2 = (N - 1) * (t + 1) := by
      rw [hqN, ht]
      have : (2 * t + 1) * (2 * t + 1) = 2 * ((2 * t) * (t + 1)) + 1 := by ring
      rw [this, Nat.mul_add_div (by norm_num)]
      simp
    rw [this, pow_mul, hzN1, one_pow]
  refine ⟨0, 1, θ, ?_, ?_⟩
  · intro q hq
    have hq' := hq
    simp only [T9, Finset.mem_product] at hq'
    apply hsq
    have : ent (0 : F) 1 θ q = (q.1 : F) * 1 + (q.2 : F) * θ := by simp [ent]
    rw [this]
    exact frob_fix (one_pow _) hθN q.1 q.2 hq'.1 hq'.2 hp2
  · intro q hq q' hq' heq
    have e : ∀ q : ℤ × ℤ, ent (0 : F) 1 θ q = ι p F (q.1 : ZMod p) + ι p F (q.2 : ZMod p) * θ := by
      intro q; simp [ent]
    rw [e, e] at heq
    obtain ⟨h1, h2⟩ := pt_inj hθF heq
    have hb : ∀ q ∈ T9, ∀ q' ∈ T9, q = q' ∨ (q.1 - q'.1 ≠ 0 ∧ (q.1 - q'.1).natAbs ≤ 2) ∨
        (q.2 - q'.2 ≠ 0 ∧ (q.2 - q'.2).natAbs ≤ 2) := by decide
    have hp3 : 3 ≤ p := by have := hpf.out.two_le; omega
    rcases hb q hq q' hq' with h | ⟨hne, hle⟩ | ⟨hne, hle⟩
    · exact h
    all_goals exfalso
    · rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      have := Int.natAbs_dvd_natAbs.mpr h1
      simp only [Int.natAbs_natCast] at this
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
      omega
    · rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      have := Int.natAbs_dvd_natAbs.mpr h2
      simp only [Int.natAbs_natCast] at this
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
      omega

end

end PK

-- ===== Model =====
namespace PK
open OMA.S_oeis_a308838

/-! ## Explicit models of small finite fields -/

def fromDigits (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + p * fromDigits p l

theorem ndigits_length (p k n : ℕ) : (ndigits p k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [ndigits, ih]

theorem ndigits_lt (p k n : ℕ) (hp : 0 < p) : ∀ a ∈ ndigits p k n, a < p := by
  induction k generalizing n with
  | zero => simp [ndigits]
  | succ k ih =>
    intro a ha
    simp only [ndigits, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Nat.mod_lt _ hp
    · exact ih _ a ha

theorem fromDigits_ndigits (p k n : ℕ) (hn : n < p ^ k) : fromDigits p (ndigits p k n) = n := by
  induction k generalizing n with
  | zero => simp at hn; simp [hn, ndigits, fromDigits]
  | succ k ih =>
    simp only [ndigits, fromDigits]
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; simp at hn
      · exact h
    have : n / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      rw [pow_succ] at hn; linarith
    rw [ih _ this]
    exact Nat.mod_add_div n p

theorem ndigits_fromDigits (p : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < p) :
    ndigits p l.length (fromDigits p l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, ndigits, fromDigits]
    have ha : a < p := hl a (by simp)
    have h1 : (a + p * fromDigits p l) % p = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have h2 : (a + p * fromDigits p l) / p = fromDigits p l := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    rw [h1, h2, ih (fun b hb => hl b (by simp [hb]))]

theorem fromDigits_lt (p : ℕ) (hp : 0 < p) (l : List ℕ) (hl : ∀ a ∈ l, a < p) :
    fromDigits p l < p ^ l.length := by
  induction l with
  | nil => simp [fromDigits]
  | cons a l ih =>
    simp only [fromDigits, List.length_cons, pow_succ]
    have ha : a < p := hl a (by simp)
    have := ih (fun b hb => hl b (by simp [hb]))
    nlinarith

/-- pad with zeros / truncate to length `k` -/
def fitK (k : ℕ) (l : List ℕ) : List ℕ := (l ++ List.replicate k 0).take k

theorem fitK_length (k : ℕ) (l : List ℕ) (hl : l.length ≤ k) : (fitK k l).length = k := by
  simp [fitK]

theorem fitK_eq (k : ℕ) (l : List ℕ) (hl : l.length ≤ k) :
    fitK k l = l ++ List.replicate (k - l.length) 0 := by
  simp only [fitK]
  rw [List.take_append, List.take_of_length_le hl, List.take_replicate]
  congr 2; omega

theorem fitK_lt (k p : ℕ) (hp : 0 < p) (l : List ℕ) (hl : l.length ≤ k) (h : ∀ a ∈ l, a < p) :
    ∀ a ∈ fitK k l, a < p := by
  rw [fitK_eq k l hl]
  intro a ha
  simp only [List.mem_append, List.mem_replicate] at ha
  rcases ha with ha | ⟨_, rfl⟩
  · exact h a ha
  · exact hp

theorem peval_fitK {F : Type*} [CommRing F] (α : F) (k : ℕ) (l : List ℕ) (hl : l.length ≤ k) :
    peval α (fitK k l) = peval α l := by
  rw [fitK_eq k l hl, peval_append_zeros]

theorem peval_append {F : Type*} [CommRing F] (α : F) (l m : List ℕ) :
    peval α (l ++ m) = peval α l + α ^ l.length * peval α m := by
  induction l with
  | nil => simp [peval]
  | cons a l ih => simp [peval, ih, pow_succ]; ring

theorem peval_replicate_zero {F : Type*} [CommRing F] (α : F) (n : ℕ) :
    peval α (List.replicate n 0) = 0 := by
  have := peval_append_zeros α [] n
  simpa [peval] using this

theorem peval_replicate_append {F : Type*} [CommRing F] (α : F) (n : ℕ) (m : List ℕ) :
    peval α (List.replicate n 0 ++ m) = α ^ n * peval α m := by
  rw [peval_append, peval_replicate_zero]
  simp

/-- one reduction step using `X ^ k = c(X)` -/
def topRed (p k : ℕ) (c l : List ℕ) : List ℕ :=
  if l.length ≤ k then l
  else padd p l.dropLast (List.replicate (l.length - 1 - k) 0 ++ psmul p (l.getLastD 0) c)

def redN (p k : ℕ) (c : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | n + 1, l => redN p k c n (topRed p k c l)

section red
variable {F : Type*} [CommRing F] (p : ℕ) [CharP F p] (k : ℕ) (c : List ℕ) (hc : c.length = k)
  (g : F) (hg : g ^ k = peval g c)
include hc hg

theorem peval_topRed (l : List ℕ) : peval g (topRed p k c l) = peval g l := by
  unfold topRed
  split_ifs with h
  · rfl
  · have hl : l ≠ [] := by rintro rfl; simp at h
    have hsplit : l = l.dropLast ++ [l.getLastD 0] := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hl]
      simp [List.dropLast_append_getLast hl]
    conv_rhs => rw [hsplit]
    rw [peval_padd, peval_replicate_append, peval_psmul, peval_append]
    simp only [peval, mul_zero, add_zero, List.length_dropLast]
    obtain ⟨m, hm⟩ : ∃ m, l.length - 1 = m + k := ⟨l.length - 1 - k, by omega⟩
    have hm' : l.length - 1 - k = m := by omega
    rw [hm', hm, pow_add, hg]; ring

theorem length_topRed (l : List ℕ) :
    (topRed p k c l).length = if l.length ≤ k then l.length else l.length - 1 := by
  unfold topRed
  split_ifs with h
  · rfl
  · simp [length_padd, length_psmul, hc]; omega

theorem peval_redN (n : ℕ) (l : List ℕ) : peval g (redN p k c n l) = peval g l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [redN]; rw [ih, peval_topRed p k c hc g hg]

theorem length_redN (n : ℕ) (l : List ℕ) : (redN p k c n l).length ≤ max k (l.length - n) := by
  induction n generalizing l with
  | zero => simp [redN]
  | succ n ih =>
    simp only [redN]
    have := ih (topRed p k c l)
    rw [length_topRed p k c hc g hg] at this
    split_ifs at this with h <;> omega

end red

theorem padd_lt (p : ℕ) (hp : 0 < p) (l m : List ℕ) : ∀ a ∈ padd p l m, a < p := by
  intro a ha
  induction l generalizing m with
  | nil =>
    simp only [padd, List.mem_map] at ha
    obtain ⟨b, _, rfl⟩ := ha; exact Nat.mod_lt _ hp
  | cons x l ih =>
    cases m with
    | nil =>
      simp only [padd, List.mem_cons, List.mem_map] at ha
      rcases ha with rfl | ⟨b, _, rfl⟩ <;> exact Nat.mod_lt _ hp
    | cons y m =>
      simp only [padd, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Nat.mod_lt _ hp
      · exact ih m ha

theorem pmul_lt (p : ℕ) (hp : 0 < p) (l m : List ℕ) : ∀ a ∈ pmul p l m, a < p := by
  cases l with
  | nil => simp [pmul]
  | cons x l => exact padd_lt p hp _ _

theorem topRed_lt (p k : ℕ) (hp : 0 < p) (c l : List ℕ) (hl : ∀ a ∈ l, a < p) :
    ∀ a ∈ topRed p k c l, a < p := by
  unfold topRed
  split_ifs
  · exact hl
  · exact padd_lt p hp _ _

theorem redN_lt (p k : ℕ) (hp : 0 < p) (c : List ℕ) (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < p) :
    ∀ a ∈ redN p k c n l, a < p := by
  induction n generalizing l with
  | zero => exact hl
  | succ n ih => exact ih _ (topRed_lt p k hp c l hl)

theorem length_pmul (p : ℕ) (l m : List ℕ) : (pmul p l m).length ≤ l.length + m.length := by
  induction l with
  | nil => simp [pmul]
  | cons a l ih =>
    simp only [pmul, length_padd, length_psmul, List.length_cons]
    omega

/-- multiplication of codes in the model `𝔽_p[X] / (X ^ k - c(X))` -/
def mulM (p k : ℕ) (c : List ℕ) (a b : ℕ) : ℕ :=
  fromDigits p (fitK k (redN p k c (2 * k) (pmul p (ndigits p k a) (ndigits p k b))))

/-- addition of codes along an offset -/
def entC (p k : ℕ) (A B D : ℕ) (q : ℤ × ℤ) : ℕ :=
  fromDigits p (fitK k (pent p (ndigits p k A) (ndigits p k B) (ndigits p k D) q))

section model
variable {p : ℕ} [hpf : Fact p.Prime] {F : Type*} [Field F] [CharP F p]

/-- the value of a code -/
def φ (k : ℕ) (g : F) (n : ℕ) : F := peval g (ndigits p k n)

theorem φ_fromDigits (k : ℕ) (g : F) (l : List ℕ) (hl : l.length = k) (hlt : ∀ a ∈ l, a < p) :
    φ (p := p) k g (fromDigits p l) = peval g l := by
  unfold φ
  rw [← hl, ndigits_fromDigits p l hlt]

theorem φ_mulM (k : ℕ) (hk : 1 ≤ k) (c : List ℕ) (hc : c.length = k) (g : F)
    (hg : g ^ k = peval g c) (a b : ℕ) :
    φ (p := p) k g (mulM p k c a b) = φ (p := p) k g a * φ (p := p) k g b := by
  have hp : 0 < p := hpf.out.pos
  set l := redN p k c (2 * k) (pmul p (ndigits p k a) (ndigits p k b))
  have hlen : l.length ≤ k := by
    have h1 := length_redN p k c hc g hg (2 * k) (pmul p (ndigits p k a) (ndigits p k b))
    have h2 := length_pmul p (ndigits p k a) (ndigits p k b)
    simp only [ndigits_length] at h2
    have h3 : (pmul p (ndigits p k a) (ndigits p k b)).length - 2 * k = 0 := by omega
    rw [h3, Nat.max_eq_left (Nat.zero_le k)] at h1
    exact h1
  have hlt : ∀ x ∈ l, x < p := redN_lt p k hp c _ _ (pmul_lt p hp _ _)
  unfold mulM
  rw [φ_fromDigits k g _ (fitK_length k l hlen) (fitK_lt k p hp l hlen hlt), peval_fitK g k l hlen,
    peval_redN p k c hc g hg, peval_pmul]
  rfl

theorem φ_entC (k : ℕ) (g : F) (A B D : ℕ) {q : ℤ × ℤ} (hq : q ∈ T9) :
    φ (p := p) k g (entC p k A B D q) = ent (φ (p := p) k g A) (φ (p := p) k g B) (φ (p := p) k g D) q := by
  have hp : 0 < p := hpf.out.pos
  unfold entC
  have hlen : (pent p (ndigits p k A) (ndigits p k B) (ndigits p k D) q).length ≤ k := by
    simp [length_pent, ndigits_length]
  have hlt : ∀ x ∈ pent p (ndigits p k A) (ndigits p k B) (ndigits p k D) q, x < p :=
    padd_lt p hp _ _
  rw [φ_fromDigits k g _ (fitK_length k _ hlen) (fitK_lt k p hp _ hlen hlt), peval_fitK g k _ hlen,
    peval_pent p hpf.out.one_lt.le g _ _ _ hq]
  rfl

end model

end PK

-- ===== ParkerModel =====
namespace PK
open OMA.S_oeis_a308838

/-! ## Exhaustive check that a small field is Parker, in every candidate model -/

def sqMask (p k : ℕ) (c : List ℕ) : ℕ :=
  (List.range (p ^ k)).foldl (fun m w => m ||| 2 ^ mulM p k c w w) 0

theorem testBit_fold (f : ℕ → ℕ) (l : List ℕ) (m : ℕ) (j : ℕ)
    (h : m.testBit j = true ∨ ∃ w ∈ l, f w = j) :
    (l.foldl (fun m w => m ||| 2 ^ f w) m).testBit j = true := by
  induction l generalizing m with
  | nil =>
    rcases h with h | ⟨w, hw, _⟩
    · exact h
    · simp at hw
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨w, hw, hwj⟩
    · left; simp [Nat.testBit_or, h]
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · left; simp [Nat.testBit_or, Nat.testBit_two_pow, hwj]
      · right; exact ⟨w, hw, hwj⟩

theorem sqMask_spec (p k : ℕ) (c : List ℕ) (w : ℕ) (hw : w < p ^ k) :
    (sqMask p k c).testBit (mulM p k c w w) = true :=
  testBit_fold _ _ _ _ (Or.inr ⟨w, List.mem_range.mpr hw, rfl⟩)

def firstNS (p k : ℕ) (mask : ℕ) : ℕ :=
  ((List.range (p ^ k)).find? (fun n => n != 0 && !mask.testBit n)).getD 0

def lucasOK (p k mask A B D : ℕ) : Bool :=
  offs.all (fun q => mask.testBit (entC p k A B D q)) &&
    offs.all (fun q => offs.all (fun q' => q == q' || entC p k A B D q != entC p k A B D q'))

def parkerA (p k mask N A : ℕ) : Bool :=
  !mask.testBit (entC p k A 1 0 (0, 0)) || [1, N].all (fun B =>
     !(mask.testBit (entC p k A B 0 (1, 0)) && mask.testBit (entC p k A B 0 (-1, 0))) ||
     allBelow (p ^ k) (fun D => !lucasOK p k mask A B D))

def parkerM (p k : ℕ) (c : List ℕ) : Bool :=
  let mask := sqMask p k c
  let N := firstNS p k mask
  (N != 0) && (N < p ^ k) && !mask.testBit N && allBelow (p ^ k) (parkerA p k mask N)

def allRange (a : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f (a + n) && allRange a n f

theorem of_allRange {a n : ℕ} {f : ℕ → Bool} (h : allRange a n f = true) {m : ℕ} (h1 : a ≤ m)
    (h2 : m < a + n) : f m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (a + n) with h' | h'
    · exact ih h.2 h'
    · have : m = a + n := by omega
      rw [this]; exact h.1

/-- binary powering of codes -/
def powB (p k : ℕ) (c : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, n, b => if n = 0 then 1 else
      if n % 2 = 1 then mulM p k c b (powB p k c f (n / 2) (mulM p k c b b))
      else powB p k c f (n / 2) (mulM p k c b b)

/-- code of the generator `g` -/
def gcode (p k : ℕ) (c : List ℕ) : ℕ := if k = 1 then c.getD 0 0 else p

def discard (p k : ℕ) (ls : List ℕ) (cc : ℕ) : Bool :=
  let c := ndigits p k cc
  (powB p k c 20 (p ^ k) (gcode p k c) != gcode p k c) ||
    ls.any (fun l => powB p k c 20 ((p ^ k - 1) / l) (gcode p k c) == 1)

def modelOK (p k : ℕ) (ls : List ℕ) (cc : ℕ) : Bool :=
  discard p k ls cc || parkerM p k (ndigits p k cc)

def modelsOK (p k : ℕ) (ls : List ℕ) : Bool :=
  (p ^ k < 2 ^ 20) && ls.all (fun l => 2 ≤ l && l ≤ p ^ k - 1) && allBelow (p ^ k) (modelOK p k ls)

section
variable {p : ℕ} [hpf : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]

theorem φ_one (k : ℕ) (hk : 1 ≤ k) (g : F) : φ (p := p) k g 1 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hp : 1 < p := hpf.out.one_lt
  have h0 : ∀ k, peval g (ndigits p k 0) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [ndigits, peval, ih]
  simp only [φ, ndigits, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp, peval, h0]
  simp

theorem mulM_lt (k : ℕ) (hk : 1 ≤ k) (c : List ℕ) (hc : c.length = k) (g : F)
    (hg : g ^ k = peval g c) (a b : ℕ) : mulM p k c a b < p ^ k := by
  have hp : 0 < p := hpf.out.pos
  unfold mulM
  set l := redN p k c (2 * k) (pmul p (ndigits p k a) (ndigits p k b))
  have hlen : l.length ≤ k := by
    have h1 := length_redN p k c hc g hg (2 * k) (pmul p (ndigits p k a) (ndigits p k b))
    have h2 := length_pmul p (ndigits p k a) (ndigits p k b)
    simp only [ndigits_length] at h2
    have h3 : (pmul p (ndigits p k a) (ndigits p k b)).length - 2 * k = 0 := by omega
    rw [h3, Nat.max_eq_left (Nat.zero_le k)] at h1
    exact h1
  have hlt : ∀ x ∈ l, x < p := redN_lt p k hp c _ _ (pmul_lt p hp _ _)
  have := fromDigits_lt p hp (fitK k l) (fitK_lt k p hp l hlen hlt)
  rwa [fitK_length k l hlen] at this

theorem φ_powB (k : ℕ) (hk : 1 ≤ k) (c : List ℕ) (hc : c.length = k) (g : F)
    (hg : g ^ k = peval g c) : ∀ (f n b : ℕ), n < 2 ^ f →
      φ (p := p) k g (powB p k c f n b) = φ (p := p) k g b ^ n := by
  intro f
  induction f with
  | zero => intro n b hn; simp at hn; subst hn; simp [powB, φ_one k hk]
  | succ f ih =>
    intro n b hn
    simp only [powB]
    split_ifs with h0 h1
    · subst h0; simp [φ_one k hk]
    · rw [φ_mulM k hk c hc g hg, ih _ _ (by rw [pow_succ] at hn; omega), φ_mulM k hk c hc g hg]
      rw [← pow_two, ← pow_mul]
      conv_rhs => rw [← Nat.div_add_mod n 2, h1, pow_succ, pow_mul]
      ring
    · rw [ih _ _ (by rw [pow_succ] at hn; omega), φ_mulM k hk c hc g hg]
      rw [← pow_two, ← pow_mul]
      have : n % 2 = 0 := by omega
      conv_rhs => rw [← Nat.div_add_mod n 2, this, add_zero]

theorem φ_inj (k : ℕ) (g : F) (hα : Generic p (k - 1) g) (hk : 1 ≤ k) {n m : ℕ} (hn : n < p ^ k)
    (hm : m < p ^ k) (h : φ (p := p) k g n = φ (p := p) k g m) : n = m := by
  by_contra hne
  have hp : 0 < p := hpf.out.pos
  have hd : pdistinct p (k - 1) (ndigits p k n) (ndigits p k m) = true := by
    by_contra hnd
    apply hne
    rw [← fromDigits_ndigits p k n hn, ← fromDigits_ndigits p k m hm]
    congr 1
    apply List.ext_getElem (by simp [ndigits_length])
    intro i hi1 hi2
    simp only [pdistinct, List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq, not_exists,
      not_and, not_not, Bool.not_eq_true] at hnd
    rw [ndigits_length] at hi1
    have := hnd i (by omega)
    rw [List.getD_eq_getElem _ _ (by rw [ndigits_length]; exact hi1),
      List.getD_eq_getElem _ _ (by rw [ndigits_length]; exact hi1),
      Nat.mod_eq_of_lt (ndigits_lt p k n hp _ (List.getElem_mem _)),
      Nat.mod_eq_of_lt (ndigits_lt p k m hp _ (List.getElem_mem _))] at this
    exact this
  exact peval_ne_of_pdistinct p (k - 1) g hα _ _ (by rw [ndigits_length]; omega)
    (by rw [ndigits_length]; omega) hd h

theorem φ_surj (k : ℕ) (g : F) (hα : Generic p (k - 1) g) (hk : 1 ≤ k)
    (hq : Fintype.card F = p ^ k) (z : F) : ∃ n < p ^ k, φ (p := p) k g n = z := by
  classical
  have himg : ((Finset.range (p ^ k)).image (φ (p := p) k g)).card = p ^ k := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro n hn m hm h
      exact φ_inj k g hα hk (Finset.mem_range.mp hn) (Finset.mem_range.mp hm) h
  have huniv : (Finset.range (p ^ k)).image (φ (p := p) k g) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himg, hq]
  have : z ∈ (Finset.range (p ^ k)).image (φ (p := p) k g) := by rw [huniv]; exact Finset.mem_univ z
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp this
  exact ⟨n, Finset.mem_range.mp hn, rfl⟩

def parkerHead (p k : ℕ) (c : List ℕ) : Bool :=
  (firstNS p k (sqMask p k c) != 0) && (firstNS p k (sqMask p k c) < p ^ k) &&
    !(sqMask p k c).testBit (firstNS p k (sqMask p k c))

theorem parkerM_iff (p k : ℕ) (c : List ℕ) (h : parkerM p k c = true) :
    parkerHead p k c = true ∧
      ∀ A < p ^ k, parkerA p k (sqMask p k c) (firstNS p k (sqMask p k c)) A = true := by
  simp only [parkerM, parkerHead, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, fun A hA => of_allBelow h.2 hA⟩

theorem parkerM_sound (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) (hq : Fintype.card F = p ^ k) (g : F)
    (hα : Generic p (k - 1) g) (c : List ℕ) (hc : c.length = k) (hg : g ^ k = peval g c)
    (hhead : parkerHead p k c = true)
    (hall : ∀ A < p ^ k, parkerA p k (sqMask p k c) (firstNS p k (sqMask p k c)) A = true) :
    IsParker F := by
  simp only [parkerHead, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at hhead
  obtain ⟨⟨hN0, hNlt⟩, hNsq⟩ := hhead
  set mask := sqMask p k c
  set N := firstNS p k mask
  have hp : 0 < p := hpf.out.pos
  -- squares have their code in the mask
  have hsqcode : ∀ e < p ^ k, IsSquare (φ (p := p) k g e) → mask.testBit e = true := by
    intro e he ⟨r, hr⟩
    obtain ⟨w, hw, rfl⟩ := φ_surj k g hα hk hq r
    rw [← φ_mulM k hk c hc g hg] at hr
    have := φ_inj k g hα hk he (mulM_lt k hk c hc g hg w w) hr
    rw [this]
    exact sqMask_spec p k c w hw
  have hν : ¬ IsSquare (φ (p := p) k g N) := by
    intro h; have := hsqcode N hNlt h; rw [this] at hNsq; exact absurd hNsq (by decide)
  have hentlt : ∀ A B D q, entC p k A B D q < p ^ k := by
    intro A B D q
    unfold entC
    have hlen : (pent p (ndigits p k A) (ndigits p k B) (ndigits p k D) q).length ≤ k := by
      simp [length_pent, ndigits_length]
    have := fromDigits_lt p hp _ (fitK_lt k p hp _ hlen (padd_lt p hp _ _))
    rwa [fitK_length k _ hlen] at this
  apply parker_of
  intro a b d hgood
  have hb0 := good_x_ne_zero hgood
  -- normalise `b` to `1` or `ν`
  obtain ⟨s, hs0, hbs⟩ : ∃ s : F, s ≠ 0 ∧ (b = s * s ∨ b = φ (p := p) k g N * (s * s)) := by
    by_cases hbsq : IsSquare b
    · obtain ⟨s, rfl⟩ := hbsq
      exact ⟨s, by rintro rfl; simp at hb0, Or.inl rfl⟩
    · have hν0 : φ (p := p) k g N ≠ 0 := by rintro h; rw [h] at hν; exact hν ⟨0, by simp⟩
      have : IsSquare (b * (φ (p := p) k g N)⁻¹) := by
        have hi : ¬ IsSquare (φ (p := p) k g N)⁻¹ := by
          rintro ⟨r, hr⟩; apply hν; exact ⟨r⁻¹, by rw [← inv_inj, hr]; simp⟩
        exact isSquare_mul_of_not hbsq hi
      obtain ⟨s, hs⟩ := this
      refine ⟨s, ?_, Or.inr ?_⟩
      · rintro rfl; simp at hs; rcases hs with h | h; exact hb0 h; exact hν0 h
      · rw [← hs]; field_simp
  have ht0 : (s * s)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hs0 hs0)
  have hts : IsSquare (s * s)⁻¹ := ⟨s⁻¹, by rw [mul_inv]⟩
  have hgood' := good_scale hgood ht0 hts
  obtain ⟨A, hA, hAe⟩ := φ_surj k g hα hk hq ((s * s)⁻¹ * a)
  obtain ⟨D, hD, hDe⟩ := φ_surj k g hα hk hq ((s * s)⁻¹ * d)
  -- the normalised `x`
  obtain ⟨B, hBmem, hBe⟩ : ∃ B ∈ [1, N], φ (p := p) k g B = (s * s)⁻¹ * b := by
    rcases hbs with h | h
    · exact ⟨1, by simp, by rw [φ_one k hk, h, inv_mul_cancel₀ (mul_ne_zero hs0 hs0)]⟩
    · exact ⟨N, by simp, by rw [h]; field_simp⟩
  rw [← hAe, ← hBe, ← hDe] at hgood'
  -- all entry codes are squares and distinct
  have hsqE : ∀ q ∈ T9, mask.testBit (entC p k A B D q) = true := by
    intro q hq
    apply hsqcode _ (hentlt _ _ _ _)
    rw [φ_entC k g _ _ _ hq]
    exact hgood'.1 q hq
  have hlucas : lucasOK p k mask A B D = true := by
    simp only [lucasOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq]
    refine ⟨fun q hq => hsqE q ((mem_T9_iff q).mpr hq), fun q hq q' hq' => ?_⟩
    by_cases hqq : q = q'
    · exact Or.inl hqq
    · right
      intro he
      apply hqq
      apply hgood'.2 q ((mem_T9_iff q).mpr hq) q' ((mem_T9_iff q').mpr hq')
      rw [← φ_entC k g _ _ _ ((mem_T9_iff q).mpr hq), ← φ_entC k g _ _ _ ((mem_T9_iff q').mpr hq'), he]
  -- the code of an entry not depending on `D`
  have hindep : ∀ q : ℤ × ℤ, q.2 = 0 → q ∈ T9 → entC p k A B 0 q = entC p k A B D q := by
    intro q hq2 hq
    apply φ_inj k g hα hk (hentlt _ _ _ _) (hentlt _ _ _ _)
    rw [φ_entC k g _ _ _ hq, φ_entC k g _ _ _ hq]
    simp [ent, hq2]
  have hcenter : entC p k A 1 0 (0, 0) = entC p k A B D (0, 0) := by
    apply φ_inj k g hα hk (hentlt _ _ _ _) (hentlt _ _ _ _)
    rw [φ_entC k g _ _ _ (by decide), φ_entC k g _ _ _ (by decide)]
    simp [ent]
  have := hall A hA
  simp only [parkerA, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at this
  rcases this with h1 | h1
  · rw [hcenter, hsqE (0, 0) (by decide)] at h1; exact absurd h1 (by decide)
  · have h2 := h1 B hBmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h2
    rcases h2 with (h2 | h2) | h2
    · rw [hindep (1, 0) rfl (by decide), hsqE (1, 0) (by decide)] at h2; exact absurd h2 (by decide)
    · rw [hindep (-1, 0) rfl (by decide), hsqE (-1, 0) (by decide)] at h2; exact absurd h2 (by decide)
    · have h3 := of_allBelow h2 hD
      rw [hlucas] at h3; exact absurd h3 (by decide)

theorem powB_lt (k : ℕ) (hk : 1 ≤ k) (c : List ℕ) (hc : c.length = k) (g : F)
    (hg : g ^ k = peval g c) : ∀ f n b, powB p k c f n b < p ^ k := by
  intro f
  have h1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hpf.out.one_lt
  induction f with
  | zero => intro n b; simpa [powB] using h1
  | succ f ih =>
    intro n b
    simp only [powB]
    split_ifs
    · exact h1
    · exact mulM_lt k hk c hc g hg _ _
    · exact ih _ _

theorem parker_of_models' (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) (ls : List ℕ)
    (hls : p ^ k < 2 ^ 20 ∧ ∀ l ∈ ls, 2 ≤ l ∧ l ≤ p ^ k - 1)
    (hall : ∀ cc < p ^ k, discard p k ls cc = true ∨ (parkerHead p k (ndigits p k cc) = true ∧
      ∀ A < p ^ k, parkerA p k (sqMask p k (ndigits p k cc))
        (firstNS p k (sqMask p k (ndigits p k cc))) A = true))
    (hq : Fintype.card F = p ^ k) : IsParker F := by
  obtain ⟨g, hgen⟩ := exists_gen (F := F)
  have hα : Generic p (k - 1) g := by
    intro l hl hnz
    exact generic_of_generator hq g hgen l (by omega) hnz
  obtain ⟨cc, hcc, hgk⟩ := φ_surj k g hα hk hq (g ^ k)
  set c := ndigits p k cc
  have hc : c.length = k := ndigits_length p k cc
  have hg : g ^ k = peval g c := hgk.symm
  have hgcode : φ (p := p) k g (gcode p k c) = g := by
    unfold gcode
    split_ifs with hk1
    · subst hk1
      rw [pow_one] at hg
      rw [hg]
      simp [φ, c, ndigits, peval, Nat.mod_mod]
    · unfold φ
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hp1 : 1 < p := hpf.out.one_lt
      have h0 : ∀ m, peval g (ndigits p m 0) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [ndigits, peval, ih]
      simp [ndigits, peval, Nat.div_self (by omega : 0 < p), Nat.mod_self, Nat.mod_eq_of_lt hp1,
        Nat.div_eq_of_lt hp1, h0]
  have hmod := hall cc hcc
  simp only [discard, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq] at hmod
  have hglt : gcode p k c < p ^ k := by
    unfold gcode; split_ifs with hk1
    · subst hk1; simp only [pow_one]
      rw [List.getD_eq_getElem _ _ (by omega)]; exact ndigits_lt p 1 cc hpf.out.pos _ (List.getElem_mem _)
    · calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ k := Nat.pow_lt_pow_right hpf.out.one_lt (by omega)
  have hq20 : p ^ k < 2 ^ 20 := hls.1
  rcases hmod with (h1 | ⟨l, hl, h2⟩) | h3
  · exfalso; apply h1
    apply φ_inj k g hα hk (powB_lt k hk c hc g hg _ _ _) hglt
    rw [φ_powB k hk c hc g hg _ _ _ hq20, hgcode, ← hq, FiniteField.pow_card]
  · exfalso
    obtain ⟨hl2, hlq⟩ := hls.2 l hl
    have hpos : 0 < (p ^ k - 1) / l := Nat.div_pos hlq (by omega)
    have hφ := congrArg (φ (p := p) k g) h2
    rw [φ_powB k hk c hc g hg _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), hgcode,
      φ_one k hk] at hφ
    have := gen_pow_eq_one hgen hpos hφ
    rw [hq] at this
    have : (p ^ k - 1) / l * 2 ≤ (p ^ k - 1) := by
      calc (p ^ k - 1) / l * 2 ≤ (p ^ k - 1) / l * l := Nat.mul_le_mul_left _ hl2
        _ ≤ p ^ k - 1 := Nat.div_mul_le_self _ _
    omega
  · exact parkerM_sound hp2 k hk hq g hα c hc hg h3.1 h3.2

theorem parker_of_models (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) (ls : List ℕ)
    (h : modelsOK p k ls = true) (hq : Fintype.card F = p ^ k) : IsParker F := by
  simp only [modelsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  apply parker_of_models' hp2 k hk ls ⟨h1, h2⟩ _ hq
  intro cc hcc
  have := of_allBelow h3 hcc
  simp only [modelOK, Bool.or_eq_true] at this
  rcases this with h | h
  · exact Or.inl h
  · exact Or.inr (parkerM_iff p k _ h)


/-- addition of codes -/
def addM (p k a b : ℕ) : ℕ := fromDigits p (fitK k (padd p (ndigits p k a) (ndigits p k b)))

/-- evaluation of a coefficient list at a code, in the model -/
def evalM (p k : ℕ) (c : List ℕ) (Z : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => addM p k (a % p) (mulM p k c Z (evalM p k c Z l))

theorem φ_addM (k : ℕ) (hk : 1 ≤ k) (g : F) (a b : ℕ) :
    φ (p := p) k g (addM p k a b) = φ (p := p) k g a + φ (p := p) k g b := by
  have hp : 0 < p := hpf.out.pos
  unfold addM
  have hlen : (padd p (ndigits p k a) (ndigits p k b)).length ≤ k := by
    simp [length_padd, ndigits_length]
  rw [φ_fromDigits k g _ (fitK_length k _ hlen) (fitK_lt k p hp _ hlen (padd_lt p hp _ _)),
    peval_fitK g k _ hlen, peval_padd]
  rfl

theorem φ_const (k : ℕ) (hk : 1 ≤ k) (g : F) (a : ℕ) (ha : a < p) : φ (p := p) k g a = (a : F) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h0 : ∀ k, peval g (ndigits p k 0) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [ndigits, peval, ih]
  simp only [φ, ndigits, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, peval, h0]
  simp

theorem φ_evalM (k : ℕ) (hk : 1 ≤ k) (c : List ℕ) (hc : c.length = k) (g : F)
    (hg : g ^ k = peval g c) (Z : ℕ) (l : List ℕ) :
    φ (p := p) k g (evalM p k c Z l) = peval (φ (p := p) k g Z) l := by
  induction l with
  | nil => simp [evalM, peval, φ_const k hk g 0 hpf.out.pos]
  | cons a l ih =>
    simp only [evalM, peval]
    rw [φ_addM k hk g, φ_mulM k hk c hc g hg, ih, φ_const k hk g _ (Nat.mod_lt _ hpf.out.pos),
      cast_mod p]

def rootFind (p k : ℕ) (ls cf : List ℕ) (js : List (ℕ × ℕ)) (cc : ℕ) : Bool :=
  discard p k ls cc || js.any (fun jj => (jj.1 * jj.2) % (p ^ k - 1) == 1 &&
    (powB p k (ndigits p k cc) 20 k (powB p k (ndigits p k cc) 20 jj.1 (gcode p k (ndigits p k cc))) ==
      evalM p k (ndigits p k cc) (powB p k (ndigits p k cc) 20 jj.1 (gcode p k (ndigits p k cc))) cf))


theorem parker_of_root (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) (ls : List ℕ)
    (hls : p ^ k < 2 ^ 20 ∧ ∀ l ∈ ls, 2 ≤ l ∧ l ≤ p ^ k - 1)
    (cf : List ℕ) (hcf : cf.length = k) (js : List (ℕ × ℕ))
    (hjs : ∀ jj ∈ js, jj.1 < 2 ^ 20)
    (hroot : ∀ cc < p ^ k, rootFind p k ls cf js cc = true)
    (hP : ∀ θ : F, Generic p (k - 1) θ → θ ^ k = peval θ cf → IsParker F)
    (hq : Fintype.card F = p ^ k) : IsParker F := by
  obtain ⟨g, hgen⟩ := exists_gen (F := F)
  have hα : Generic p (k - 1) g := by
    intro l hl hnz
    exact generic_of_generator hq g hgen l (by omega) hnz
  obtain ⟨cc, hcc, hgk⟩ := φ_surj k g hα hk hq (g ^ k)
  set c := ndigits p k cc
  have hc : c.length = k := ndigits_length p k cc
  have hg : g ^ k = peval g c := hgk.symm
  have hgcode : φ (p := p) k g (gcode p k c) = g := by
    unfold gcode
    split_ifs with hk1
    · subst hk1
      rw [pow_one] at hg
      rw [hg]
      simp [φ, c, ndigits, peval, Nat.mod_mod]
    · unfold φ
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hp1 : 1 < p := hpf.out.one_lt
      have h0 : ∀ m, peval g (ndigits p m 0) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [ndigits, peval, ih]
      simp [ndigits, peval, Nat.div_self (by omega : 0 < p), Nat.mod_self, Nat.mod_eq_of_lt hp1,
        Nat.div_eq_of_lt hp1, h0]
  have hmod := hroot cc hcc
  simp only [rootFind, discard, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq,
    Bool.and_eq_true] at hmod
  have hglt : gcode p k c < p ^ k := by
    unfold gcode; split_ifs with hk1
    · subst hk1; simp only [pow_one]
      rw [List.getD_eq_getElem _ _ (by omega)]; exact ndigits_lt p 1 cc hpf.out.pos _ (List.getElem_mem _)
    · calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ k := Nat.pow_lt_pow_right hpf.out.one_lt (by omega)
  have hq20 : p ^ k < 2 ^ 20 := hls.1
  rcases hmod with (h1 | ⟨l, hl, h2⟩) | h3
  · exfalso; apply h1
    apply φ_inj k g hα hk (powB_lt k hk c hc g hg _ _ _) hglt
    rw [φ_powB k hk c hc g hg _ _ _ hq20, hgcode, ← hq, FiniteField.pow_card]
  · exfalso
    obtain ⟨hl2, hlq⟩ := hls.2 l hl
    have hpos : 0 < (p ^ k - 1) / l := Nat.div_pos hlq (by omega)
    have hφ := congrArg (φ (p := p) k g) h2
    rw [φ_powB k hk c hc g hg _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), hgcode,
      φ_one k hk] at hφ
    have := gen_pow_eq_one hgen hpos hφ
    rw [hq] at this
    have : (p ^ k - 1) / l * 2 ≤ (p ^ k - 1) := by
      calc (p ^ k - 1) / l * 2 ≤ (p ^ k - 1) / l * l := Nat.mul_le_mul_left _ hl2
        _ ≤ p ^ k - 1 := Nat.div_mul_le_self _ _
    omega
  · obtain ⟨⟨j, j'⟩, hjmem, hjj, hcode⟩ := h3
    simp only at hjj hcode
    have hj20 : j < 2 ^ 20 := hjs _ hjmem
    have hk20 : k < 2 ^ 20 := lt_of_lt_of_le (Nat.lt_pow_self hpf.out.one_lt) (le_of_lt hq20)
    set θ := g ^ j
    have hZ : φ (p := p) k g (powB p k c 20 j (gcode p k c)) = θ := by
      rw [φ_powB k hk c hc g hg _ _ _ hj20, hgcode]
    have hθk : θ ^ k = peval θ cf := by
      have h := congrArg (φ (p := p) k g) hcode
      rw [φ_powB k hk c hc g hg _ _ _ hk20, φ_evalM k hk c hc g hg, hZ] at h
      exact h
    have hg0 : g ≠ 0 := by
      intro h0
      have : (0 : F) ^ k = peval 0 c := by rw [← h0]; exact hg
      obtain ⟨n, hn⟩ := hgen 1 one_ne_zero
      rw [h0] at hn
      rcases n with _ | n
      · -- g ^ 0 = 1 gives nothing; use that `F` has a nonzero element different from `1` is not needed:
        -- every nonzero element is a power of `0`, so `F = {0, 1}`, contradicting `p ≥ 3`.
        have hcard : 2 < Fintype.card F := by
          rw [hq]; calc 2 < p := by have := hpf.out.two_le; omega
            _ ≤ p ^ k := Nat.le_self_pow (by omega) p
        obtain ⟨x, hx0, hx1⟩ : ∃ x : F, x ≠ 0 ∧ x ≠ 1 := by
          by_contra hcon
          push Not at hcon
          have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := by
            intro x _
            by_cases h : x = 0
            · simp [h]
            · simp [hcon x h]
          have := (Finset.card_le_card hsub).trans Finset.card_le_two
          rw [Finset.card_univ] at this; omega
        obtain ⟨n', hn'⟩ := hgen x hx0
        rcases n' with _ | n'
        · exact hx1 (by rw [← hn', pow_zero])
        · rw [h0, zero_pow (Nat.succ_ne_zero _)] at hn'; exact hx0 hn'.symm
      · rw [zero_pow (Nat.succ_ne_zero _)] at hn; exact zero_ne_one hn
    have hθgen : ∀ x : F, x ≠ 0 → ∃ n : ℕ, θ ^ n = x := by
      intro x hx
      obtain ⟨m, rfl⟩ := hgen x hx
      refine ⟨j' * m, ?_⟩
      have hord : g ^ (p ^ k - 1) = 1 := by
        rw [← hq]; exact FiniteField.pow_card_sub_one_eq_one g hg0
      have hgj : g ^ (j * j') = g := by
        rw [pow_eq_pow_mod _ hord, hjj, pow_one]
      rw [← pow_mul, ← mul_assoc, pow_mul, hgj]
    have hαθ : Generic p (k - 1) θ := by
      intro l hl hnz
      exact generic_of_generator hq θ hθgen l (by omega) hnz
    exact hP θ hαθ hθk



theorem generic_k1 (g : F) : Generic p 0 g := by
  intro l hl hnz
  obtain ⟨i, hi⟩ := hnz
  match l, hl with
  | [], _ => simp at hi
  | [a], _ =>
    have ha : (a : ZMod p) ≠ 0 := by
      cases i with
      | zero => simpa using hi
      | succ i => simp at hi
    simp only [peval, mul_zero, add_zero]
    intro h0
    apply ha
    apply (ι p F).injective
    rw [map_natCast, h0, map_zero]

/-- prime fields: one check, no generator needed -/
theorem parker_of_prime (hp2 : p ≠ 2) (hq : Fintype.card F = p) (h : parkerM p 1 [0] = true) :
    IsParker F := by
  have hh := parkerM_iff p 1 [0] h
  exact parkerM_sound hp2 1 le_rfl (by rw [hq, pow_one]) 0 (generic_k1 0) [0] rfl
    (by simp [peval]) hh.1 hh.2

end

end PK

-- ===== Char3 =====
namespace PK
open OMA.S_oeis_a308838

/-! ## Faster exhaustive check in characteristic 3

In characteristic 3 the nine entries of a Lucas square form an affine plane `c + 𝔽₃ x + 𝔽₃ y`, so the
centre can be moved along `x` and `y` can be replaced by `± y + a x`. The check then only visits one
centre per coset of `𝔽₃ x` and one `y` per plane through `x`. -/

section perm
variable {F : Type*} [Field F]

theorem good_of_perm (σ : ℤ × ℤ → ℤ × ℤ) (hσT : ∀ q ∈ T9, σ q ∈ T9)
    (hσi : ∀ q ∈ T9, ∀ q' ∈ T9, σ q = σ q' → q = q') {c x y c' x' y' : F}
    (he : ∀ q ∈ T9, ent c' x' y' q = ent c x y (σ q)) (h : Good c x y) : Good c' x' y' := by
  constructor
  · intro q hq; rw [he q hq]; exact h.1 _ (hσT q hq)
  · intro q hq q' hq' heq
    rw [he q hq, he q' hq'] at heq
    exact hσi q hq q' hq' (h.2 _ (hσT q hq) _ (hσT q' hq') heq)

/-- reduction of `-2..2` to `-1..1` modulo 3 -/
def red3 (n : ℤ) : ℤ := if n = 2 then -1 else if n = -2 then 1 else n

theorem cast_red3 (h3 : (3 : F) = 0) {n : ℤ} (hn : -2 ≤ n ∧ n ≤ 2) : ((red3 n : ℤ) : F) = (n : F) := by
  unfold red3
  split_ifs with h1 h2
  · subst h1; push_cast; linear_combination -h3
  · subst h2; push_cast; linear_combination h3
  · rfl

def shiftC (a : ℤ) (q : ℤ × ℤ) : ℤ × ℤ := (red3 (q.1 + a), q.2)

def shiftY (s a : ℤ) (q : ℤ × ℤ) : ℤ × ℤ := (red3 (q.1 + q.2 * a), q.2 * s)

theorem shiftC_ok : ∀ a ∈ ({-1, 0, 1} : Finset ℤ), (∀ q ∈ T9, shiftC a q ∈ T9) ∧
    (∀ q ∈ T9, ∀ q' ∈ T9, shiftC a q = shiftC a q' → q = q') := by decide

theorem shiftY_ok : ∀ s ∈ ({-1, 1} : Finset ℤ), ∀ a ∈ ({-1, 0, 1} : Finset ℤ),
    (∀ q ∈ T9, shiftY s a q ∈ T9) ∧ (∀ q ∈ T9, ∀ q' ∈ T9, shiftY s a q = shiftY s a q' → q = q') := by
  decide

theorem good_shiftC (h3 : (3 : F) = 0) {c x y : F} (h : Good c x y) {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) : Good (c + (a : F) * x) x y := by
  obtain ⟨hT, hi⟩ := shiftC_ok a ha
  apply good_of_perm (shiftC a) hT hi _ h
  intro q hq
  have hq' := hq
  simp only [T9, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hq' ha
  have hb : -2 ≤ q.1 + a ∧ q.1 + a ≤ 2 := by omega
  simp only [ent, shiftC]
  rw [cast_red3 h3 hb]; push_cast; ring

theorem good_shiftY (h3 : (3 : F) = 0) {c x y : F} (h : Good c x y) {s a : ℤ}
    (hs : s ∈ ({-1, 1} : Finset ℤ)) (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    Good c x ((s : F) * y + (a : F) * x) := by
  obtain ⟨hT, hi⟩ := shiftY_ok s hs a ha
  apply good_of_perm (shiftY s a) hT hi _ h
  intro q hq
  have hq' := hq
  simp only [T9, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hq' ha hs
  have hb : -2 ≤ q.1 + q.2 * a ∧ q.1 + q.2 * a ≤ 2 := by
    rcases hq'.2 with h | h | h <;> rcases ha with h' | h' | h' <;> rw [h, h'] <;> omega
  simp only [ent, shiftY]
  rw [cast_red3 h3 hb]; push_cast; ring

theorem not_good_deg {c x y : F} (h : Good c x y) {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ))
    (hy : y = (a : F) * x) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · have := h.2 (0, 1) (by decide) (-1, 0) (by decide) (by simp [ent, hy])
    simp at this
  · have := h.2 (0, 1) (by decide) (0, 0) (by decide) (by simp [ent, hy])
    simp at this
  · have := h.2 (0, 1) (by decide) (1, 0) (by decide) (by simp [ent, hy])
    simp at this

end perm

/-! The set of codes produced by a list, as a bit mask. -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun m e => m ||| 2 ^ e) 0

theorem mem_of_testBit_fold (l : List ℕ) (m j : ℕ) (h : (l.foldl (fun m e => m ||| 2 ^ e) m).testBit j = true) :
    m.testBit j = true ∨ j ∈ l := by
  induction l generalizing m with
  | nil => exact Or.inl h
  | cons a l ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | h1
    · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · right; simp only [decide_eq_true_eq] at h1; subst h1; simp
    · right; simp [h1]

theorem mem_of_maskOf {l : List ℕ} {q : ℕ} (h : maskOf l == 2 ^ q - 1) {j : ℕ} (hj : j < q) : j ∈ l := by
  have h' : maskOf l = 2 ^ q - 1 := by simpa using h
  have hb : (maskOf l).testBit j = true := by
    rw [h', Nat.testBit_two_pow_sub_one]; simpa using hj
  rcases mem_of_testBit_fold l 0 j hb with h0 | h0
  · simp at h0
  · exact h0

/-- codes `a B + s R` -/
def yAssoc (p k B R : ℕ) : List ℕ :=
  [(-1, 1), (0, 1), (1, 1), (-1, -1), (0, -1), (1, -1)].map (fun q => entC p k 0 B R q)

/-- codes `0, B, -B` -/
def yDeg (p k B : ℕ) : List ℕ := [(0, 0), (1, 0), (-1, 0)].map (fun q => entC p k 0 B 0 q)

/-- codes `A + a B` -/
def cAssoc (p k A B : ℕ) : List ℕ := [(0, 0), (1, 0), (-1, 0)].map (fun q => entC p k A B 0 q)

/-- the check for one normalised `x = B`, with representatives of `y` and of the centre -/
def parker3B (p k mask B : ℕ) (ys cs : List ℕ) : Bool :=
  (maskOf (yDeg p k B ++ ys.flatMap (yAssoc p k B)) == 2 ^ (p ^ k) - 1) &&
  (maskOf (cs.flatMap (fun A => cAssoc p k A B)) == 2 ^ (p ^ k) - 1) &&
  cs.all (fun A => !mask.testBit (entC p k A B 0 (0, 0)) ||
    !(mask.testBit (entC p k A B 0 (1, 0)) && mask.testBit (entC p k A B 0 (-1, 0))) ||
    ys.all (fun D => !lucasOK p k mask A B D))

def parker3 (k : ℕ) (c : List ℕ) (ys1 cs1 ysN csN : List ℕ) : Bool :=
  let mask := sqMask 3 k c
  let N := firstNS 3 k mask
  (N != 0) && (N < 3 ^ k) && !mask.testBit N &&
    parker3B 3 k mask 1 ys1 cs1 && parker3B 3 k mask N ysN csN

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem parker3_sound (k : ℕ) (hk : 1 ≤ k) (hq : Fintype.card F = 3 ^ k) (g : F)
    (hα : Generic 3 (k - 1) g) (c : List ℕ) (hc : c.length = k) (hg : g ^ k = peval g c)
    (ys1 cs1 ysN csN : List ℕ) (h : parker3 k c ys1 cs1 ysN csN = true) : IsParker F := by
  have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  simp only [parker3, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hN0, hNlt⟩, hNsq⟩, hB1⟩, hBN⟩ := h
  set mask := sqMask 3 k c
  set N := firstNS 3 k mask
  have hp : 0 < 3 := by norm_num
  have hsqcode : ∀ e < 3 ^ k, IsSquare (φ (p := 3) k g e) → mask.testBit e = true := by
    intro e he ⟨r, hr⟩
    obtain ⟨w, hw, rfl⟩ := φ_surj k g hα hk hq r
    rw [← φ_mulM k hk c hc g hg] at hr
    have := φ_inj k g hα hk he (mulM_lt k hk c hc g hg w w) hr
    rw [this]
    exact sqMask_spec 3 k c w hw
  have hν : ¬ IsSquare (φ (p := 3) k g N) := by
    intro h; have := hsqcode N hNlt h; rw [this] at hNsq; exact absurd hNsq (by decide)
  have hentlt : ∀ A B D q, entC 3 k A B D q < 3 ^ k := by
    intro A B D q
    unfold entC
    have hlen : (pent 3 (ndigits 3 k A) (ndigits 3 k B) (ndigits 3 k D) q).length ≤ k := by
      simp [length_pent, ndigits_length]
    have := fromDigits_lt 3 hp _ (fitK_lt k 3 hp _ hlen (padd_lt 3 hp _ _))
    rwa [fitK_length k _ hlen] at this
  have hφe : ∀ A B D q, q ∈ T9 → φ (p := 3) k g (entC 3 k A B D q) =
      ent (φ (p := 3) k g A) (φ (p := 3) k g B) (φ (p := 3) k g D) q :=
    fun A B D q hq => φ_entC k g A B D hq
  apply parker_of
  intro a b d hgood
  have hb0 := good_x_ne_zero hgood
  obtain ⟨s, hs0, hbs⟩ : ∃ s : F, s ≠ 0 ∧ (b = s * s ∨ b = φ (p := 3) k g N * (s * s)) := by
    by_cases hbsq : IsSquare b
    · obtain ⟨s, rfl⟩ := hbsq
      exact ⟨s, by rintro rfl; simp at hb0, Or.inl rfl⟩
    · have hν0 : φ (p := 3) k g N ≠ 0 := by rintro h; rw [h] at hν; exact hν ⟨0, by simp⟩
      have : IsSquare (b * (φ (p := 3) k g N)⁻¹) := by
        have hi : ¬ IsSquare (φ (p := 3) k g N)⁻¹ := by
          rintro ⟨r, hr⟩; apply hν; exact ⟨r⁻¹, by rw [← inv_inj, hr]; simp⟩
        exact isSquare_mul_of_not hbsq hi
      obtain ⟨s, hs⟩ := this
      refine ⟨s, ?_, Or.inr ?_⟩
      · rintro rfl; simp at hs; rcases hs with h | h; exact hb0 h; exact hν0 h
      · rw [← hs]; field_simp
  have ht0 : (s * s)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hs0 hs0)
  have hts : IsSquare (s * s)⁻¹ := ⟨s⁻¹, by rw [mul_inv]⟩
  have hgood' := good_scale hgood ht0 hts
  obtain ⟨A, hA, hAe⟩ := φ_surj k g hα hk hq ((s * s)⁻¹ * a)
  obtain ⟨D, hD, hDe⟩ := φ_surj k g hα hk hq ((s * s)⁻¹ * d)
  -- the normalised `x` and the data for it
  obtain ⟨B, ys, cs, hBe, hcheck⟩ : ∃ B ys cs, φ (p := 3) k g B = (s * s)⁻¹ * b ∧
      parker3B 3 k mask B ys cs = true := by
    rcases hbs with h | h
    · exact ⟨1, ys1, cs1, by rw [φ_one k hk, h, inv_mul_cancel₀ (mul_ne_zero hs0 hs0)], hB1⟩
    · exact ⟨N, ysN, csN, by rw [h]; field_simp, hBN⟩
  rw [← hAe, ← hBe, ← hDe] at hgood'
  simp only [parker3B, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hcheck
  obtain ⟨⟨hycov, hccov⟩, hmain⟩ := hcheck
  -- replace `y` by a representative
  have hDmem := mem_of_maskOf hycov hD
  rw [List.mem_append] at hDmem
  obtain ⟨R, hRmem, hgoodR⟩ : ∃ R ∈ ys, Good (φ (p := 3) k g A) (φ (p := 3) k g B) (φ (p := 3) k g R) := by
    rcases hDmem with hdeg | hass
    · exfalso
      simp only [yDeg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hdeg
      have key : ∀ q ∈ T9, q.2 = 0 → D = entC 3 k 0 B 0 q →
          φ (p := 3) k g D = (q.1 : F) * φ (p := 3) k g B := by
        intro q hq hq2 hDq
        rw [hDq, hφe _ _ _ _ hq]; simp [ent, hq2, φ_const k hk g 0 (by norm_num)]
      rcases hdeg with h | h | h
      · exact not_good_deg hgood' (a := 0) (by decide) (by rw [key _ (by decide) rfl h]; try simp)
      · exact not_good_deg hgood' (a := 1) (by decide) (by rw [key _ (by decide) rfl h]; try simp)
      · exact not_good_deg hgood' (a := -1) (by decide) (by rw [key _ (by decide) rfl h]; try simp)
    · obtain ⟨R, hR, hDR⟩ := List.mem_flatMap.mp hass
      refine ⟨R, hR, ?_⟩
      simp only [yAssoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hDR
      -- `D = a B + s R`, so `R = s D - s a B`
      have key : ∀ (a sg : ℤ), (a, sg) ∈ T9 → sg ∈ ({-1, 1} : Finset ℤ) →
          -(sg * a) ∈ ({-1, 0, 1} : Finset ℤ) → D = entC 3 k 0 B R (a, sg) →
          Good (φ (p := 3) k g A) (φ (p := 3) k g B) (φ (p := 3) k g R) := by
        intro a sg hq hsgm ham hDq
        have hval : φ (p := 3) k g D = (a : F) * φ (p := 3) k g B + (sg : F) * φ (p := 3) k g R := by
          rw [hDq, hφe _ _ _ _ hq]; simp [ent, φ_const k hk g 0 (by norm_num)]
        have hsgF : (sg : F) * sg = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsgm
          rcases hsgm with rfl | rfl <;> simp
        have hR' : φ (p := 3) k g R = (sg : F) * φ (p := 3) k g D + ((-(sg * a) : ℤ) : F) * φ (p := 3) k g B := by
          rw [hval]; push_cast; linear_combination (-(φ (p := 3) k g R)) * hsgF
        rw [hR']
        exact good_shiftY h3 hgood' hsgm ham
      rcases hDR with h | h | h | h | h | h
      · exact key (-1) 1 (by decide) (by decide) (by decide) h
      · exact key 0 1 (by decide) (by decide) (by decide) h
      · exact key 1 1 (by decide) (by decide) (by decide) h
      · exact key (-1) (-1) (by decide) (by decide) (by decide) h
      · exact key 0 (-1) (by decide) (by decide) (by decide) h
      · exact key 1 (-1) (by decide) (by decide) (by decide) h
  -- replace the centre by a representative
  have hAmem := mem_of_maskOf hccov hA
  obtain ⟨A0, hA0, hAA0⟩ := List.mem_flatMap.mp hAmem
  have hgood0 : Good (φ (p := 3) k g A0) (φ (p := 3) k g B) (φ (p := 3) k g R) := by
    simp only [cAssoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hAA0
    have key : ∀ a : ℤ, (a, 0) ∈ T9 → A = entC 3 k A0 B 0 (a, 0) →
        Good (φ (p := 3) k g A0) (φ (p := 3) k g B) (φ (p := 3) k g R) := by
      intro a hq hAq
      have hval : φ (p := 3) k g A = φ (p := 3) k g A0 + (a : F) * φ (p := 3) k g B := by
        rw [hAq, hφe _ _ _ _ hq]; simp [ent]
      have hq' := hq
      simp only [T9, Finset.mem_product] at hq'
      have hma : -a ∈ ({-1, 0, 1} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq' ⊢; omega
      have := good_shiftC h3 hgoodR hma
      rw [hval] at this
      convert this using 1
      push_cast; ring
    rcases hAA0 with h | h | h
    · exact key 0 (by decide) h
    · exact key 1 (by decide) h
    · exact key (-1) (by decide) h
  -- all entry codes are squares and distinct
  have hsqE : ∀ q ∈ T9, mask.testBit (entC 3 k A0 B R q) = true := by
    intro q hq
    apply hsqcode _ (hentlt _ _ _ _)
    rw [hφe _ _ _ _ hq]
    exact hgood0.1 q hq
  have hlucas : lucasOK 3 k mask A0 B R = true := by
    simp only [lucasOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq]
    refine ⟨fun q hq => hsqE q ((mem_T9_iff q).mpr hq), fun q hq q' hq' => ?_⟩
    by_cases hqq : q = q'
    · exact Or.inl hqq
    · right
      intro he
      apply hqq
      apply hgood0.2 q ((mem_T9_iff q).mpr hq) q' ((mem_T9_iff q').mpr hq')
      rw [← hφe _ _ _ _ ((mem_T9_iff q).mpr hq), ← hφe _ _ _ _ ((mem_T9_iff q').mpr hq'), he]
  have hindep : ∀ q : ℤ × ℤ, q.2 = 0 → q ∈ T9 → entC 3 k A0 B 0 q = entC 3 k A0 B R q := by
    intro q hq2 hq
    apply φ_inj k g hα hk (hentlt _ _ _ _) (hentlt _ _ _ _)
    rw [hφe _ _ _ _ hq, hφe _ _ _ _ hq]
    simp [ent, hq2]
  rcases hmain A0 hA0 with (h1 | h1 | h1) | h1
  · rw [hindep (0, 0) rfl (by decide), hsqE (0, 0) (by decide)] at h1; exact absurd h1 (by decide)
  · rw [hindep (1, 0) rfl (by decide), hsqE (1, 0) (by decide)] at h1; exact absurd h1 (by decide)
  · rw [hindep (-1, 0) rfl (by decide), hsqE (-1, 0) (by decide)] at h1; exact absurd h1 (by decide)
  · have h2 := h1 R hRmem
    rw [hlucas] at h2; exact absurd h2 (by decide)

end

def ys1_243 : List ℕ := [3, 9, 12, 15, 27, 30, 33, 36, 39, 42, 45, 48, 51, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147, 150, 153, 156, 159]
def cs1_243 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147, 150, 153, 156, 159, 162, 165, 168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198, 201, 204, 207, 210, 213, 216, 219, 222, 225, 228, 231, 234, 237, 240]
def ysN_243 : List ℕ := [3, 9, 12, 15, 27, 30, 33, 36, 39, 42, 45, 48, 51, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147, 150, 153, 156, 159]
def csN_243 : List ℕ := [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147, 150, 153, 156, 159, 162, 165, 168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198, 201, 204, 207, 210, 213, 216, 219, 222, 225, 228, 231, 234, 237, 240]

end PK

-- ===== Root243 =====
namespace PK
open OMA.S_oeis_a308838 Polynomial

theorem toPoly_eq_peval (p : ℕ) (l : List ℕ) : toPoly p l = peval (X : (ZMod p)[X]) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [toPoly, peval, ih]

/-- the cofactor of `X ^ 5 + 2 X + 1` in `X ^ 243 - X` over `𝔽₃` -/
def h243 : List ℕ := [0, 2, 2, 2, 2, 2, 0, 1, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 1, 0, 0, 1, 2, 1, 1, 1, 0, 1, 0, 2, 1, 1, 0, 0, 1, 0, 2, 2, 2, 1, 1, 2, 0, 1, 0, 2, 0, 0, 2, 2, 0, 0, 0, 1, 2, 2, 2, 2, 1, 2, 0, 1, 2, 1, 2, 2, 1, 2, 1, 2, 0, 2, 0, 2, 0, 0, 1, 1, 2, 2, 2, 1, 0, 1, 2, 0, 2, 2, 1, 2, 2, 0, 1, 0, 1, 2, 2, 1, 1, 0, 1, 2, 1, 0, 0, 2, 0, 2, 2, 2, 0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 2, 0, 0, 2, 1, 2, 2, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 1, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 2, 1, 2, 1, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 1, 2, 0, 2, 1, 0, 1, 1, 2, 1, 1, 0, 2, 0, 2, 1, 1, 2, 2, 0, 2, 1, 2, 0, 0, 1, 0, 1, 1, 1, 0, 0, 2, 1, 0, 0, 0, 1]

def f243 : List ℕ := [1, 2, 0, 0, 0, 1]

def xq243 : List ℕ := 0 :: 2 :: (List.replicate 241 0 ++ [1])

theorem f243_dvd_check : pnorm (pmul 3 f243 h243) = pnorm xq243 := by decide +kernel

theorem f243_dvd : toPoly 3 f243 ∣ (X ^ 243 - X : (ZMod 3)[X]) := by
  refine ⟨toPoly 3 h243, ?_⟩
  have e1 : (X ^ 243 - X : (ZMod 3)[X]) = toPoly 3 xq243 := by
    rw [toPoly_eq_peval]
    simp only [xq243, peval, peval_append, peval_replicate_zero, List.length_replicate]
    have h3 : ((3 : ℕ) : (ZMod 3)[X]) = 0 := by
      rw [← map_natCast C, ZMod.natCast_self, map_zero]
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero, add_zero, mul_one]
    linear_combination (-X) * h3
  rw [e1, toPoly_eq_peval, toPoly_eq_peval, toPoly_eq_peval, ← peval_pmul 3,
    ← peval_pnorm (X : (ZMod 3)[X]) xq243, ← f243_dvd_check, peval_pnorm]

theorem f243_no_root : ∀ a : ZMod 3, a ^ 5 + 2 * a + 1 ≠ 0 := by decide

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

theorem exists_root243 (hq : Fintype.card F = 3 ^ 5) :
    ∃ θ : F, θ ^ 5 = peval θ [2, 1, 0, 0, 0] ∧ Generic 3 4 θ := by
  let _ : Algebra (ZMod 3) F := ZMod.algebra F 3
  have hspl := FiniteField.splits_X_pow_card_sub_X (p := 3) (K := F)
  rw [hq, show (3 : ℕ) ^ 5 = 243 by norm_num] at hspl
  have hne : (map (algebraMap (ZMod 3) F) (X ^ 243 - X : (ZMod 3)[X])) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X]
    intro h
    have := congrArg (fun P => P.natDegree) h
    simp only [natDegree_zero] at this
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp)] at this
    simp at this
  have hdvd : map (algebraMap (ZMod 3) F) (toPoly 3 f243) ∣ map (algebraMap (ZMod 3) F) (X ^ 243 - X) :=
    Polynomial.map_dvd _ f243_dvd
  have hfs := hspl.of_dvd hne hdvd
  have hc5 : (toPoly 3 f243).coeff 5 = 1 := by
    rw [toPoly_coeff]; show ((1 : ℕ) : ZMod 3) = 1; exact Nat.cast_one
  have hdeg : (map (algebraMap (ZMod 3) F) (toPoly 3 f243)).degree ≠ 0 := by
    intro h0
    have h1 := congrArg (fun P => P.coeff 5) (eq_C_of_degree_eq_zero h0)
    simp only [coeff_map, hc5, map_one, coeff_C] at h1
    norm_num at h1
  obtain ⟨θ, hθ⟩ := hfs.exists_eval_eq_zero hdeg
  rw [eval_map_algebraMap, aeval_toPoly] at hθ
  have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  refine ⟨θ, ?_, ?_⟩
  · simp only [f243, peval] at hθ
    simp only [peval]
    push_cast at hθ ⊢
    linear_combination hθ - (θ + 1) * h3
  · -- theta lies outside F_3, and 5 is prime
    have hθF : θ ∉ (algebraMap (ZMod 3) F).range := by
      rintro ⟨a, rfl⟩
      apply f243_no_root a
      apply (algebraMap (ZMod 3) F).injective
      simp only [f243, peval] at hθ
      simp only [map_add, map_mul, map_pow, map_ofNat, map_one, map_zero]
      push_cast at hθ
      linear_combination hθ
    have hint : IsIntegral (ZMod 3) θ := Algebra.IsIntegral.isIntegral θ
    have hfr : Module.finrank (ZMod 3) F = 5 := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod 3) (V := F)
      rw [hq, ZMod.card] at h1
      exact (Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1).symm
    have hdvd5 : (minpoly (ZMod 3) θ).natDegree ∣ 5 := by
      rw [← IntermediateField.adjoin.finrank hint, ← hfr]
      exact Module.finrank_dvd_finrank_right (F := ZMod 3) (K := IntermediateField.adjoin (ZMod 3) {θ}) (A := F)
    have hne1 : (minpoly (ZMod 3) θ).natDegree ≠ 1 := by
      rw [Ne, minpoly.natDegree_eq_one_iff]; exact hθF
    have h5 : (minpoly (ZMod 3) θ).natDegree = 5 := by
      have := (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd5
      omega
    intro l hl hnz h0
    have hP0 : toPoly 3 l ≠ 0 := by
      obtain ⟨i, hi⟩ := hnz
      intro h; apply hi; rw [← toPoly_coeff, h, coeff_zero]
    have hPg : Polynomial.aeval θ (toPoly 3 l) = 0 := by rw [aeval_toPoly]; exact h0
    have hdeg := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero (ZMod 3) θ hP0 hPg)
    have hlt := toPoly_natDegree 3 l
    omega

theorem parker243 (hq : Fintype.card F = 3 ^ 5)
    (h : parker3 5 [2, 1, 0, 0, 0] ys1_243 cs1_243 ysN_243 csN_243 = true) : IsParker F := by
  obtain ⟨θ, hθ, hα⟩ := exists_root243 hq
  exact parker3_sound 5 (by norm_num) hq θ hα _ rfl hθ _ _ _ _ h

end

end PK

-- ===== F49 =====
namespace PK
open OMA.S_oeis_a308838

section
variable {p : ℕ} [hpf : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]

theorem good_of_quad (θ : F) (r : ZMod p) (hθ : θ * θ = ι p F r) (hθF : ∀ a : ZMod p, ι p F a ≠ θ)
    (c0 c1 x0 x1 y0 y1 : ZMod p)
    (hsq : ∀ q ∈ T9, ∃ u v : ZMod p, c0 + q.1 * x0 + q.2 * y0 = u * u + r * v * v ∧
      c1 + q.1 * x1 + q.2 * y1 = 2 * u * v)
    (hd : ∀ q ∈ T9, ∀ q' ∈ T9, q = q' ∨ c0 + q.1 * x0 + q.2 * y0 ≠ c0 + q'.1 * x0 + q'.2 * y0 ∨
      c1 + q.1 * x1 + q.2 * y1 ≠ c1 + q'.1 * x1 + q'.2 * y1) :
    Good (ι p F c0 + ι p F c1 * θ) (ι p F x0 + ι p F x1 * θ) (ι p F y0 + ι p F y1 * θ) := by
  constructor
  · intro q hq
    rw [ent_pt]
    obtain ⟨u, v, h1, h2⟩ := hsq q hq
    refine ⟨ι p F u + ι p F v * θ, ?_⟩
    rw [h1, h2]
    simp only [map_add, map_mul, map_ofNat]
    linear_combination (-(ι p F v * ι p F v)) * hθ
  · intro q hq q' hq' heq
    rw [ent_pt, ent_pt] at heq
    obtain ⟨h1, h2⟩ := pt_inj hθF heq
    rcases hd q hq q' hq' with h | h | h
    · exact h
    · exact absurd h1 h
    · exact absurd h2 h

end

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem f49_sq : ∀ q ∈ T9, ∃ u v : ZMod 7, (0 : ZMod 7) + q.1 * 5 + q.2 * 0 = u * u + (-1) * v * v ∧
    (0 : ZMod 7) + q.1 * 0 + q.2 * 2 = 2 * u * v := by decide

theorem f49_d : ∀ q ∈ T9, ∀ q' ∈ T9, q = q' ∨
    (0 : ZMod 7) + q.1 * 5 + q.2 * 0 ≠ 0 + q'.1 * 5 + q'.2 * 0 ∨
    (0 : ZMod 7) + q.1 * 0 + q.2 * 2 ≠ 0 + q'.1 * 0 + q'.2 * 2 := by decide

theorem f49_nr : ∀ a : ZMod 7, a * a ≠ -1 := by decide

theorem f49_good {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 7]
    (hq : Fintype.card F = 49) : ∃ c x y : F, Good c x y := by
  have hsq : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff, hq]; decide
  obtain ⟨θ, hθ⟩ := hsq
  have hθ' : θ * θ = ι 7 F (-1) := by rw [map_neg, map_one]; exact hθ.symm
  have hθF : ∀ a : ZMod 7, ι 7 F a ≠ θ := by
    intro a ha
    have : ι 7 F (a * a) = ι 7 F (-1) := by rw [map_mul, ha, hθ']
    exact f49_nr a ((ι 7 F).injective this)
  exact ⟨_, _, _, good_of_quad θ (-1) hθ' hθF 0 0 5 0 0 2 f49_sq f49_d⟩

end PK

-- ===== DataLin =====
namespace PK

def linR5 : ℕ := 5
def linRaw5 : List (List ℕ) := [[0, 0, 0, 1, 1, 0], [0, 0, 0, 2, 1, 0], [0, 0, 1, 1, 2, 1], [0, 0, 1, 2, 2, 2], [0, 0, 1, 3, 2, 3], [0, 0, 1, 4, 2, 4], [0, 0, 2, 1, 2, 4], [0, 0, 2, 2, 2, 3], [0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 3], [0, 0, 0, 2, 1, 1], [0, 0, 0, 2, 1, 2]]
def linTree5 : DT := .n 0 (.n 1 (.n 4 (.l 0) (.n 2 (.l 5) (.n 3 (.l 3) (.l 9)))) (.n 4 (.n 3 (.l 2) (.n 2 (.l 4) (.l 8))) (.l 7))) (.n 2 (.n 3 (.l 6) (.n 1 (.n 4 (.l 10) (.l 5)) (.l 4))) (.n 3 (.n 4 (.n 1 (.l 11) (.l 2)) (.l 3)) (.l 1)))

def linR7 : ℕ := 7
def linRaw7 : List (List ℕ) := [[0, 1, 1, 6, 6, 0], [0, 1, 1, 6, 6, 2], [0, 1, 3, 1, 3, 2], [0, 3, 1, 4, 6, 6], [0, 3, 1, 4, 6, 0], [0, 3, 3, 6, 4, 4], [1, 0, 0, 2, 6, 5], [1, 0, 0, 3, 6, 4], [0, 1, 2, 6, 5, 0], [0, 1, 2, 6, 5, 2], [0, 3, 2, 4, 5, 6], [0, 3, 2, 4, 5, 0], [1, 0, 0, 1, 6, 1], [1, 0, 0, 1, 6, 6], [1, 0, 2, 3, 3, 3], [1, 0, 0, 2, 6, 2], [1, 0, 0, 3, 6, 3], [1, 4, 3, 3, 4, 0], [1, 5, 3, 2, 4, 0], [0, 3, 2, 5, 5, 5], [1, 0, 2, 1, 3, 1], [1, 0, 2, 4, 3, 4], [1, 0, 3, 1, 3, 6], [1, 1, 3, 2, 3, 4], [1, 3, 3, 5, 3, 6], [1, 4, 2, 5, 3, 2], [0, 1, 1, 2, 1, 3], [0, 1, 1, 3, 1, 4], [0, 1, 1, 4, 1, 5], [0, 1, 2, 2, 2, 3], [0, 1, 3, 3, 3, 4], [0, 3, 1, 5, 6, 5], [0, 3, 1, 5, 6, 6], [0, 3, 2, 6, 5, 5], [3, 1, 0, 2, 4, 4], [3, 1, 0, 3, 4, 3]]
def linTree7 : DT := .n 0 (.n 1 (.n 4 (.n 6 (.l 0) (.n 2 (.n 5 (.l 8) (.n 3 (.l 20) (.l 35))) (.n 3 (.n 5 (.l 24) (.l 20)) (.l 9)))) (.n 2 (.n 6 (.n 5 (.l 8) (.n 3 (.l 22) (.l 21))) (.l 2)) (.n 5 (.l 7) (.n 3 (.n 6 (.l 30) (.l 29)) (.l 9))))) (.n 4 (.n 5 (.n 2 (.n 6 (.l 17) (.l 14)) (.n 6 (.l 12) (.n 3 (.l 24) (.l 26)))) (.l 1)) (.n 3 (.l 15) (.n 2 (.n 6 (.n 5 (.l 27) (.l 28)) (.l 2)) (.n 5 (.l 7) (.n 6 (.l 12) (.l 18))))))) (.n 4 (.n 5 (.n 6 (.n 1 (.n 2 (.l 17) (.n 3 (.l 16) (.l 32))) (.l 13)) (.l 3)) (.n 2 (.n 3 (.n 1 (.l 10) (.n 6 (.l 33) (.l 14))) (.n 6 (.l 5) (.l 34))) (.n 6 (.n 1 (.n 3 (.l 10) (.l 21)) (.l 23)) (.l 4)))) (.n 3 (.n 6 (.l 6) (.n 2 (.n 5 (.n 1 (.l 25) (.l 19)) (.l 22)) (.n 5 (.l 16) (.l 4)))) (.n 5 (.n 2 (.n 6 (.l 5) (.n 1 (.l 25) (.l 19))) (.n 6 (.n 1 (.l 31) (.l 13)) (.l 18))) (.l 11))))

def linR11 : ℕ := 10
def linRaw11 : List (List ℕ) := [[0, 1, 1, 10, 10, 4], [0, 1, 4, 10, 7, 9], [0, 2, 1, 9, 10, 7], [0, 2, 3, 9, 8, 7], [1, 0, 0, 3, 3, 3], [1, 0, 2, 10, 5, 10], [1, 0, 0, 2, 3, 9], [1, 0, 2, 8, 5, 8], [1, 0, 3, 10, 5, 1], [0, 1, 4, 10, 7, 4], [0, 1, 5, 10, 6, 9], [0, 2, 4, 9, 7, 8], [0, 2, 1, 0, 1, 6], [1, 0, 0, 3, 3, 8], [0, 2, 3, 9, 8, 8], [0, 1, 3, 0, 3, 3], [0, 1, 5, 10, 6, 4], [1, 0, 0, 5, 3, 6], [0, 1, 5, 0, 5, 3], [0, 2, 2, 2, 2, 8], [0, 2, 3, 0, 3, 6], [1, 0, 4, 2, 4, 9], [0, 2, 5, 9, 6, 7], [0, 1, 2, 0, 2, 8], [0, 2, 5, 0, 5, 6], [1, 3, 3, 2, 5, 0], [0, 1, 1, 6, 1, 9], [0, 1, 2, 6, 2, 9], [0, 2, 2, 3, 2, 8], [1, 0, 0, 5, 3, 5], [1, 0, 4, 1, 4, 10], [1, 0, 3, 9, 5, 2], [2, 1, 0, 3, 5, 0], [1, 3, 3, 0, 5, 2], [0, 1, 3, 10, 8, 4], [0, 2, 2, 2, 2, 7], [1, 0, 2, 7, 5, 7], [1, 0, 3, 1, 5, 10], [1, 0, 3, 8, 5, 3], [1, 6, 3, 0, 5, 4], [0, 1, 2, 4, 2, 7], [0, 1, 3, 7, 4, 6]]
def linTree11 : DT := .n 0 (.n 4 (.n 2 (.n 6 (.n 1 (.n 9 (.l 23) (.n 8 (.n 3 (.l 15) (.n 7 (.l 17) (.l 21))) (.l 16))) (.n 5 (.n 7 (.n 3 (.l 18) (.n 9 (.n 8 (.l 25) (.l 31)) (.l 17))) (.l 34)) (.l 6))) (.n 8 (.n 3 (.l 15) (.n 1 (.l 5) (.n 7 (.n 9 (.n 5 (.l 25) (.l 38)) (.l 17)) (.l 21)))) (.l 10))) (.n 6 (.n 7 (.n 1 (.n 8 (.l 33) (.n 9 (.n 3 (.n 5 (.l 18) (.l 9)) (.l 40)) (.l 16))) (.n 5 (.l 7) (.n 3 (.l 9) (.l 26)))) (.l 1)) (.n 1 (.n 3 (.n 5 (.n 9 (.l 32) (.n 8 (.n 7 (.l 37) (.l 36)) (.l 16))) (.l 9)) (.l 5)) (.n 5 (.l 7) (.n 3 (.l 9) (.l 26)))))) (.n 6 (.n 2 (.n 3 (.n 1 (.n 9 (.l 23) (.n 8 (.l 29) (.l 16))) (.n 5 (.n 7 (.l 18) (.l 8)) (.l 6))) (.n 7 (.l 4) (.n 5 (.l 8) (.n 1 (.n 9 (.l 23) (.n 8 (.l 29) (.l 16))) (.l 6))))) (.n 7 (.n 3 (.n 5 (.l 18) (.l 9)) (.l 4)) (.l 1))) (.n 9 (.l 0) (.n 2 (.n 8 (.l 29) (.l 10)) (.n 8 (.l 27) (.n 1 (.l 16) (.n 3 (.n 5 (.l 41) (.l 9)) (.l 39)))))))) (.n 3 (.n 5 (.n 9 (.n 6 (.n 8 (.n 1 (.n 7 (.n 2 (.l 25) (.l 19)) (.l 11)) (.n 4 (.l 22) (.n 2 (.n 7 (.l 25) (.l 8)) (.n 7 (.l 19) (.l 20))))) (.l 14)) (.n 2 (.n 4 (.n 1 (.l 32) (.l 22)) (.n 7 (.n 8 (.l 25) (.n 1 (.l 35) (.l 31))) (.l 8))) (.n 7 (.l 19) (.n 1 (.n 8 (.l 11) (.n 4 (.l 32) (.l 35))) (.n 4 (.l 7) (.l 20)))))) (.l 2)) (.n 4 (.n 9 (.l 3) (.n 1 (.n 7 (.n 2 (.n 6 (.n 8 (.l 33) (.l 30)) (.l 37)) (.l 28)) (.l 36)) (.l 22))) (.n 6 (.n 8 (.n 7 (.l 13) (.n 1 (.l 11) (.n 2 (.l 6) (.l 20)))) (.l 30)) (.n 8 (.n 7 (.l 13) (.n 1 (.l 11) (.n 2 (.n 9 (.l 38) (.l 29)) (.l 20)))) (.l 12))))) (.n 4 (.n 5 (.n 1 (.n 6 (.n 7 (.n 2 (.n 9 (.n 8 (.l 25) (.l 14)) (.l 17)) (.l 19)) (.n 8 (.l 11) (.n 9 (.l 14) (.l 24)))) (.l 5)) (.n 2 (.n 7 (.n 9 (.n 8 (.l 25) (.l 31)) (.l 17)) (.n 8 (.l 21) (.n 9 (.l 31) (.l 24)))) (.l 7))) (.n 9 (.l 3) (.n 1 (.n 6 (.n 7 (.n 2 (.l 17) (.l 28)) (.n 8 (.l 11) (.l 24))) (.l 5)) (.n 2 (.n 6 (.l 6) (.n 7 (.l 17) (.n 8 (.l 21) (.l 24)))) (.n 7 (.l 28) (.n 8 (.l 21) (.l 24))))))) (.n 6 (.n 7 (.l 4) (.n 2 (.n 5 (.l 8) (.n 1 (.n 8 (.l 11) (.n 9 (.l 14) (.l 24))) (.l 6))) (.n 1 (.n 8 (.l 11) (.n 9 (.l 14) (.l 24))) (.l 20)))) (.n 5 (.n 1 (.l 35) (.n 2 (.n 7 (.n 9 (.n 8 (.l 25) (.l 31)) (.l 17)) (.l 8)) (.n 7 (.l 19) (.l 20)))) (.n 8 (.n 7 (.l 13) (.n 1 (.l 11) (.n 2 (.n 9 (.l 38) (.l 29)) (.l 20)))) (.l 12))))))

def linR13 : ℕ := 6
def linRaw13 : List (List ℕ) := [[0, 0, 0, 1, 4, 12], [0, 0, 0, 2, 4, 11], [0, 0, 1, 0, 1, 12], [0, 0, 2, 8, 5, 8], [0, 0, 1, 0, 3, 12], [0, 0, 1, 6, 2, 6], [1, 0, 2, 0, 3, 11], [2, 12, 2, 1, 4, 11], [0, 0, 1, 12, 5, 12], [1, 0, 2, 0, 5, 11], [1, 4, 2, 8, 4, 4], [0, 0, 0, 1, 2, 11], [0, 0, 1, 0, 4, 12], [0, 0, 1, 3, 1, 5], [0, 1, 0, 2, 4, 10], [0, 2, 0, 4, 4, 5], [2, 12, 4, 11, 6, 12]]
def linTree13 : DT := .n 0 (.n 2 (.n 1 (.l 2) (.n 3 (.n 4 (.l 4) (.n 5 (.l 11) (.l 10))) (.l 3))) (.n 4 (.l 0) (.n 3 (.l 5) (.n 1 (.n 5 (.l 8) (.l 14)) (.l 9))))) (.n 1 (.n 2 (.n 4 (.n 3 (.l 4) (.n 5 (.l 8) (.l 13))) (.l 7)) (.l 1)) (.n 2 (.n 3 (.n 4 (.l 4) (.l 16)) (.l 3)) (.n 3 (.n 4 (.n 5 (.l 12) (.l 15)) (.l 5)) (.l 6))))

def linR17 : ℕ := 10
def linRaw17 : List (List ℕ) := [[0, 0, 0, 1, 1, 16], [0, 0, 0, 3, 1, 14], [0, 0, 1, 0, 2, 8], [0, 0, 1, 0, 7, 11], [0, 0, 1, 0, 6, 9], [0, 0, 1, 0, 4, 6], [0, 0, 0, 1, 8, 16], [0, 0, 1, 0, 7, 16], [0, 0, 1, 0, 2, 16], [0, 0, 1, 0, 2, 11], [3, 13, 3, 1, 6, 4], [0, 3, 4, 3, 4, 11], [0, 0, 1, 0, 4, 16], [3, 6, 3, 5, 5, 11], [1, 0, 1, 3, 2, 14], [3, 11, 2, 12, 6, 6], [1, 0, 6, 3, 8, 14], [3, 6, 2, 6, 7, 12], [0, 0, 1, 0, 8, 16], [0, 0, 1, 0, 3, 13], [0, 0, 0, 1, 8, 12], [0, 0, 0, 1, 3, 7], [0, 0, 0, 1, 7, 10], [0, 0, 1, 2, 4, 14], [0, 0, 1, 10, 5, 2], [0, 0, 0, 3, 7, 13], [0, 0, 0, 3, 8, 12]]
def linTree17 : DT := .n 0 (.n 1 (.n 9 (.l 0) (.n 4 (.n 8 (.l 6) (.n 2 (.n 6 (.l 2) (.n 3 (.l 8) (.l 9))) (.n 5 (.n 3 (.l 12) (.n 6 (.l 21) (.l 9))) (.l 5)))) (.n 2 (.n 3 (.l 8) (.n 6 (.n 8 (.n 7 (.l 7) (.n 5 (.l 23) (.l 20))) (.l 16)) (.l 9))) (.l 15)))) (.n 4 (.n 8 (.l 6) (.n 3 (.n 5 (.l 12) (.n 2 (.n 6 (.l 2) (.n 7 (.l 17) (.l 20))) (.l 5))) (.l 13))) (.n 7 (.n 3 (.l 22) (.n 8 (.n 6 (.l 7) (.n 9 (.l 18) (.l 9))) (.l 13))) (.l 3)))) (.n 3 (.n 5 (.n 7 (.l 4) (.n 4 (.l 12) (.n 1 (.n 2 (.l 8) (.n 6 (.l 10) (.n 9 (.l 19) (.l 15)))) (.l 3)))) (.n 2 (.n 1 (.l 8) (.n 6 (.n 4 (.l 2) (.n 7 (.l 25) (.l 3))) (.l 14))) (.n 8 (.n 7 (.n 6 (.l 7) (.n 1 (.n 9 (.l 18) (.n 4 (.l 26) (.l 15))) (.l 14))) (.l 11)) (.l 5)))) (.n 6 (.n 2 (.n 4 (.l 2) (.n 1 (.n 7 (.n 8 (.l 7) (.n 9 (.n 5 (.l 19) (.l 24)) (.l 16))) (.n 5 (.n 9 (.l 19) (.n 8 (.l 23) (.l 16))) (.n 8 (.l 11) (.n 9 (.l 24) (.l 16))))) (.n 7 (.l 25) (.l 3)))) (.n 5 (.l 10) (.n 8 (.n 7 (.l 7) (.l 11)) (.l 5)))) (.l 1)))

def linR19 : ℕ := 10
def linRaw19 : List (List ℕ) := [[0, 1, 3, 1, 3, 17], [0, 2, 1, 17, 18, 15], [1, 0, 1, 18, 4, 18], [1, 0, 2, 18, 5, 18], [1, 0, 6, 11, 9, 11], [1, 0, 5, 12, 8, 12], [2, 14, 6, 10, 7, 5], [1, 3, 0, 16, 3, 12], [2, 9, 2, 18, 4, 9], [1, 8, 1, 3, 4, 8], [2, 4, 2, 8, 4, 4], [1, 9, 4, 9, 7, 17], [1, 9, 0, 10, 3, 18], [1, 2, 6, 1, 9, 7], [1, 8, 5, 6, 8, 11], [2, 14, 2, 5, 8, 9], [1, 2, 5, 17, 8, 4], [1, 14, 1, 17, 4, 2], [1, 0, 4, 18, 7, 18], [1, 0, 1, 11, 2, 8], [1, 15, 1, 8, 4, 15], [1, 15, 1, 16, 4, 4], [2, 11, 1, 12, 7, 7], [1, 0, 4, 16, 7, 16], [2, 12, 1, 9, 7, 7], [2, 11, 0, 14, 6, 0], [1, 6, 3, 6, 6, 5], [1, 14, 1, 0, 2, 4], [2, 9, 5, 9, 8, 2], [1, 6, 1, 11, 4, 10], [2, 11, 2, 6, 4, 8], [0, 2, 4, 17, 15, 8], [2, 12, 2, 10, 4, 7], [1, 18, 1, 10, 2, 6], [2, 14, 5, 4, 7, 2], [2, 18, 4, 13, 9, 9], [0, 1, 6, 18, 13, 4], [1, 0, 1, 16, 4, 16], [1, 15, 0, 6, 3, 13], [1, 2, 3, 11, 6, 17], [1, 7, 7, 4, 9, 13], [1, 18, 4, 1, 7, 17], [2, 9, 4, 7, 9, 4], [2, 17, 2, 11, 4, 2], [2, 17, 3, 12, 16, 18], [0, 1, 5, 14, 5, 17], [0, 2, 6, 6, 6, 12], [0, 2, 9, 4, 9, 10], [1, 3, 7, 15, 9, 14], [2, 4, 5, 8, 8, 18], [2, 6, 2, 2, 8, 1], [2, 14, 2, 10, 4, 13], [2, 16, 1, 7, 5, 3], [0, 1, 2, 10, 2, 13], [0, 1, 5, 12, 5, 15], [1, 0, 1, 17, 2, 2], [1, 0, 5, 18, 8, 18], [1, 7, 1, 5, 4, 7], [1, 15, 1, 13, 4, 1]]
def linTree19 : DT := .n 0 (.n 1 (.n 8 (.n 9 (.n 5 (.n 7 (.n 6 (.l 25) (.n 3 (.l 26) (.n 4 (.l 3) (.l 54)))) (.l 9)) (.n 3 (.l 20) (.n 4 (.n 6 (.n 7 (.n 2 (.l 11) (.l 40)) (.l 28)) (.l 3)) (.l 17)))) (.l 43)) (.n 6 (.n 9 (.l 6) (.n 4 (.n 5 (.l 50) (.l 44)) (.l 5))) (.n 3 (.n 2 (.n 4 (.n 5 (.n 7 (.l 15) (.l 30)) (.l 45)) (.l 51)) (.n 5 (.n 7 (.l 15) (.l 34)) (.l 2))) (.l 24)))) (.n 3 (.n 2 (.n 4 (.n 5 (.n 7 (.n 8 (.n 6 (.n 9 (.l 41) (.l 22)) (.l 26)) (.l 15)) (.l 30)) (.n 7 (.l 11) (.n 9 (.l 20) (.n 8 (.l 38) (.n 6 (.l 18) (.l 45)))))) (.n 6 (.n 9 (.n 5 (.n 7 (.n 8 (.l 41) (.l 15)) (.l 30)) (.l 20)) (.l 12)) (.l 7))) (.n 5 (.n 4 (.n 7 (.n 8 (.n 9 (.l 23) (.l 35)) (.l 15)) (.n 8 (.l 9) (.n 6 (.n 9 (.l 28) (.l 22)) (.l 34)))) (.n 6 (.n 8 (.n 7 (.n 9 (.l 23) (.l 35)) (.l 9)) (.l 53)) (.l 7))) (.l 2))) (.n 8 (.n 6 (.l 4) (.n 5 (.n 7 (.n 2 (.l 36) (.n 9 (.l 23) (.l 35))) (.l 9)) (.n 4 (.n 2 (.n 7 (.l 11) (.n 9 (.l 42) (.l 38))) (.n 7 (.n 9 (.l 23) (.l 56)) (.l 14))) (.l 17)))) (.l 0)))) (.n 3 (.n 5 (.n 9 (.l 1) (.n 4 (.n 6 (.n 1 (.n 8 (.l 16) (.n 7 (.n 2 (.l 52) (.l 19)) (.l 31))) (.l 22)) (.l 8)) (.n 1 (.n 6 (.l 5) (.l 13)) (.n 6 (.n 2 (.l 12) (.n 7 (.l 19) (.l 39))) (.l 7))))) (.n 6 (.n 8 (.n 1 (.n 9 (.n 4 (.n 7 (.n 2 (.l 11) (.l 40)) (.l 28)) (.l 29)) (.l 16)) (.n 7 (.l 37) (.n 9 (.l 41) (.n 2 (.l 38) (.n 4 (.l 14) (.l 39)))))) (.l 18)) (.n 1 (.n 4 (.n 9 (.n 8 (.n 2 (.n 7 (.l 11) (.l 58)) (.l 40)) (.l 55)) (.l 8)) (.n 9 (.l 10) (.n 8 (.l 29) (.n 7 (.l 46) (.l 31))))) (.n 4 (.n 9 (.n 2 (.l 42) (.n 7 (.n 8 (.l 23) (.l 33)) (.l 14))) (.l 8)) (.l 7))))) (.n 2 (.n 5 (.n 1 (.n 4 (.n 6 (.n 8 (.n 9 (.n 7 (.l 25) (.l 28)) (.l 16)) (.n 9 (.l 6) (.n 7 (.l 52) (.l 31)))) (.l 3)) (.n 6 (.n 9 (.n 8 (.l 47) (.l 6)) (.l 5)) (.n 9 (.l 10) (.l 13)))) (.n 8 (.l 57) (.n 4 (.n 7 (.l 33) (.n 6 (.n 9 (.l 28) (.l 22)) (.n 9 (.l 48) (.l 8)))) (.n 9 (.l 49) (.l 12))))) (.l 21)) (.n 5 (.n 7 (.l 19) (.n 4 (.n 1 (.n 6 (.n 9 (.l 28) (.n 8 (.l 16) (.l 31))) (.l 3)) (.n 8 (.l 57) (.n 6 (.n 9 (.l 28) (.l 22)) (.n 9 (.l 48) (.l 8))))) (.n 8 (.n 6 (.l 47) (.n 9 (.l 10) (.n 1 (.l 13) (.l 35)))) (.l 27)))) (.n 8 (.l 32) (.n 4 (.n 7 (.n 1 (.n 6 (.n 9 (.l 6) (.l 44)) (.l 3)) (.l 33)) (.l 14)) (.l 27))))))

def linR23 : ℕ := 11
def linRaw23 : List (List ℕ) := [[0, 1, 4, 22, 19, 2], [1, 0, 1, 15, 2, 15], [1, 0, 1, 22, 2, 22], [1, 5, 1, 13, 2, 18], [1, 15, 7, 0, 8, 15], [1, 9, 5, 0, 6, 9], [1, 0, 2, 11, 3, 11], [1, 0, 9, 12, 10, 12], [1, 0, 2, 22, 3, 22], [5, 11, 3, 11, 8, 22], [5, 3, 1, 20, 6, 0], [1, 17, 0, 6, 22, 0], [1, 13, 2, 10, 3, 0], [1, 0, 3, 22, 4, 22], [1, 0, 4, 22, 5, 22], [5, 16, 4, 7, 9, 0], [1, 0, 5, 22, 6, 22], [5, 22, 19, 0, 22, 1], [1, 11, 0, 12, 22, 1], [5, 8, 7, 0, 11, 15], [1, 15, 8, 15, 9, 7], [1, 19, 7, 0, 8, 19], [1, 0, 6, 22, 7, 22], [1, 20, 9, 12, 10, 9], [1, 9, 0, 19, 22, 10], [5, 22, 7, 20, 11, 4], [0, 5, 3, 20, 20, 8], [1, 0, 8, 22, 9, 22], [5, 8, 6, 7, 11, 15], [1, 11, 0, 12, 22, 0], [1, 0, 7, 22, 8, 22], [1, 17, 1, 5, 2, 22], [1, 19, 1, 13, 2, 9], [5, 11, 9, 2, 9, 10], [1, 19, 1, 22, 2, 18], [5, 3, 4, 11, 9, 14], [1, 16, 0, 20, 22, 21], [5, 22, 7, 9, 10, 10], [1, 0, 8, 12, 9, 12], [1, 19, 4, 6, 5, 2], [1, 9, 1, 6, 2, 14], [5, 18, 2, 18, 7, 13], [1, 0, 1, 11, 2, 11], [5, 3, 7, 20, 11, 0], [0, 5, 5, 11, 8, 8], [1, 0, 9, 15, 10, 15], [1, 9, 22, 11, 22, 21], [0, 5, 8, 18, 11, 10], [1, 5, 3, 16, 4, 21], [1, 5, 5, 3, 6, 8], [1, 17, 4, 8, 5, 14], [1, 20, 8, 5, 9, 2], [0, 1, 11, 5, 11, 6], [0, 5, 9, 20, 14, 8], [1, 0, 1, 21, 5, 20], [1, 0, 2, 15, 6, 8], [1, 13, 1, 20, 2, 10], [1, 19, 11, 14, 11, 18], [5, 11, 19, 9, 22, 3], [1, 0, 1, 3, 6, 2], [1, 0, 2, 20, 4, 2], [1, 11, 1, 21, 2, 5], [1, 11, 5, 22, 6, 11]]
def linTree23 : DT := .n 0 (.n 2 (.n 4 (.n 6 (.n 5 (.l 15) (.n 7 (.n 8 (.l 10) (.n 1 (.l 23) (.n 10 (.n 9 (.l 37) (.l 30)) (.l 9)))) (.n 1 (.n 3 (.l 7) (.n 8 (.n 10 (.l 25) (.l 45)) (.l 23))) (.n 8 (.n 10 (.l 43) (.n 3 (.l 33) (.l 35))) (.n 10 (.n 9 (.l 37) (.n 3 (.l 55) (.l 17))) (.l 9)))))) (.n 8 (.n 3 (.n 9 (.n 5 (.n 7 (.l 12) (.l 16)) (.l 14)) (.l 1)) (.n 5 (.n 7 (.n 9 (.l 12) (.l 56)) (.l 16)) (.n 7 (.l 52) (.n 9 (.l 39) (.n 1 (.n 10 (.l 25) (.l 45)) (.l 17)))))) (.l 6))) (.n 9 (.l 0) (.n 6 (.n 1 (.n 3 (.n 5 (.n 7 (.l 5) (.l 38)) (.l 13)) (.l 8)) (.n 8 (.n 10 (.l 43) (.n 7 (.l 27) (.n 3 (.n 5 (.l 38) (.l 13)) (.l 35)))) (.n 10 (.n 7 (.l 30) (.n 5 (.l 22) (.n 3 (.l 13) (.l 17)))) (.l 9)))) (.l 42)))) (.n 1 (.n 3 (.n 6 (.n 5 (.n 7 (.l 5) (.n 8 (.n 9 (.n 10 (.l 19) (.l 28)) (.l 38)) (.l 22))) (.n 7 (.n 10 (.l 41) (.n 8 (.n 4 (.l 10) (.n 9 (.l 28) (.l 27))) (.l 51))) (.l 7))) (.n 9 (.n 5 (.n 7 (.n 8 (.l 12) (.n 4 (.l 40) (.l 31))) (.n 4 (.l 16) (.n 10 (.l 32) (.l 21)))) (.n 7 (.n 4 (.l 14) (.l 31)) (.l 7))) (.l 1))) (.l 2)) (.n 9 (.n 3 (.n 4 (.n 5 (.n 6 (.n 7 (.l 5) (.n 8 (.n 10 (.l 19) (.l 33)) (.l 22))) (.n 7 (.n 8 (.l 12) (.l 40)) (.l 16))) (.n 6 (.l 54) (.l 14))) (.n 7 (.l 31) (.n 6 (.n 5 (.n 8 (.n 10 (.l 19) (.l 60)) (.l 22)) (.l 54)) (.n 10 (.l 32) (.l 21))))) (.n 5 (.n 7 (.n 8 (.l 12) (.n 4 (.n 6 (.n 10 (.l 61) (.l 9)) (.l 40)) (.l 31))) (.n 4 (.n 6 (.n 8 (.n 10 (.l 19) (.l 35)) (.l 22)) (.l 16)) (.n 6 (.n 8 (.n 10 (.l 19) (.l 35)) (.l 22)) (.n 10 (.l 32) (.l 21))))) (.l 4))) (.l 18)))) (.n 5 (.n 7 (.n 3 (.n 6 (.l 5) (.n 8 (.n 9 (.l 12) (.n 2 (.l 49) (.l 24))) (.n 1 (.l 34) (.n 10 (.l 36) (.n 2 (.n 4 (.l 6) (.n 9 (.l 46) (.l 49))) (.l 51)))))) (.n 8 (.n 9 (.l 12) (.n 2 (.n 10 (.n 6 (.l 43) (.n 1 (.n 4 (.l 59) (.l 8)) (.l 36))) (.l 27)) (.l 24))) (.n 10 (.n 2 (.n 4 (.n 6 (.l 15) (.l 6)) (.n 1 (.l 8) (.n 9 (.l 26) (.n 6 (.l 30) (.l 36))))) (.n 4 (.n 9 (.n 6 (.l 53) (.n 1 (.l 34) (.l 36))) (.l 24)) (.l 11))) (.l 58)))) (.n 9 (.n 4 (.n 6 (.n 2 (.l 15) (.n 8 (.n 10 (.l 19) (.n 1 (.l 28) (.n 3 (.l 33) (.l 35)))) (.l 22))) (.l 16)) (.n 2 (.n 1 (.n 3 (.n 8 (.l 50) (.n 6 (.l 22) (.l 34))) (.l 8)) (.n 10 (.l 26) (.n 6 (.n 8 (.l 60) (.l 9)) (.l 46)))) (.n 8 (.n 1 (.n 10 (.n 6 (.l 19) (.l 62)) (.l 28)) (.l 29)) (.l 11)))) (.l 3))) (.n 1 (.n 3 (.n 7 (.n 10 (.l 41) (.n 2 (.n 4 (.n 6 (.n 8 (.l 10) (.l 23)) (.l 14)) (.l 13)) (.n 8 (.n 9 (.l 28) (.l 27)) (.l 51)))) (.l 7)) (.n 2 (.n 4 (.n 8 (.n 10 (.l 25) (.n 9 (.l 28) (.n 7 (.l 27) (.l 45)))) (.l 23)) (.l 8)) (.n 10 (.n 8 (.l 25) (.n 4 (.n 9 (.l 44) (.n 6 (.n 7 (.l 30) (.l 48)) (.l 57))) (.l 11))) (.l 20)))) (.n 2 (.n 3 (.n 4 (.n 6 (.n 8 (.n 7 (.l 10) (.n 10 (.l 43) (.l 33))) (.n 10 (.n 9 (.l 26) (.n 7 (.l 30) (.l 55))) (.l 9))) (.l 14)) (.l 13)) (.n 9 (.n 10 (.l 26) (.n 7 (.l 47) (.n 6 (.n 8 (.l 35) (.l 9)) (.l 39)))) (.l 17))) (.n 3 (.n 4 (.n 6 (.n 8 (.n 7 (.l 10) (.n 10 (.n 9 (.l 19) (.l 48)) (.l 33))) (.n 10 (.n 9 (.l 37) (.n 7 (.l 30) (.l 48))) (.l 9))) (.l 14)) (.l 29)) (.l 4)))))

def linR31 : ℕ := 11
def linRaw31 : List (List ℕ) := [[0, 3, 13, 3, 13, 6], [1, 0, 1, 15, 2, 15], [1, 0, 1, 30, 2, 30], [1, 0, 2, 15, 3, 15], [1, 5, 0, 26, 30, 21], [3, 30, 29, 0, 30, 1], [1, 10, 11, 0, 12, 10], [1, 0, 4, 30, 5, 30], [3, 15, 29, 0, 30, 16], [3, 7, 3, 0, 6, 7], [1, 0, 3, 15, 4, 15], [1, 0, 8, 21, 9, 21], [1, 0, 2, 30, 3, 30], [1, 0, 5, 30, 6, 30], [1, 0, 3, 30, 4, 30], [1, 10, 0, 26, 30, 26], [3, 4, 5, 27, 8, 0], [1, 23, 0, 8, 30, 0], [1, 0, 8, 30, 9, 30], [1, 0, 6, 30, 7, 30], [1, 15, 4, 15, 5, 30], [1, 0, 7, 30, 8, 30], [1, 0, 12, 16, 13, 16], [1, 6, 12, 0, 13, 6], [1, 0, 13, 16, 14, 16], [3, 19, 4, 24, 7, 12], [3, 30, 0, 15, 28, 16], [3, 10, 1, 10, 4, 20], [0, 3, 8, 24, 8, 27], [1, 23, 11, 18, 12, 10], [1, 5, 11, 0, 12, 5], [1, 15, 1, 5, 2, 20], [1, 0, 4, 0, 5, 29], [3, 18, 10, 22, 13, 9], [0, 3, 8, 21, 8, 24], [1, 5, 7, 12, 8, 17], [1, 6, 6, 28, 7, 3], [1, 22, 13, 0, 14, 22], [1, 22, 13, 20, 14, 11], [1, 5, 9, 26, 10, 0], [1, 30, 1, 11, 3, 16], [3, 15, 7, 8, 10, 23], [1, 23, 15, 8, 16, 0], [3, 7, 9, 12, 12, 19], [3, 30, 5, 22, 8, 21], [1, 0, 4, 0, 11, 29], [1, 23, 12, 16, 13, 8], [3, 7, 11, 24, 14, 0], [3, 10, 6, 17, 13, 5], [0, 3, 2, 20, 15, 23], [1, 0, 4, 0, 15, 29], [1, 10, 1, 13, 8, 21], [1, 15, 5, 10, 9, 8], [1, 22, 3, 21, 4, 9], [1, 22, 6, 21, 7, 30], [3, 4, 1, 5, 4, 9], [3, 4, 6, 22, 13, 25], [3, 9, 9, 7, 14, 29], [3, 15, 29, 16, 30, 0], [3, 19, 4, 12, 7, 0], [3, 30, 4, 14, 10, 10], [1, 0, 4, 0, 9, 29], [1, 6, 2, 9, 3, 23], [1, 10, 7, 8, 8, 13], [1, 15, 0, 16, 30, 0], [3, 4, 8, 29, 11, 2], [3, 18, 3, 27, 14, 7]]
def linTree31 : DT := .n 0 (.n 2 (.n 4 (.n 6 (.n 8 (.l 9) (.n 10 (.n 5 (.l 47) (.n 1 (.n 7 (.n 9 (.n 3 (.l 56) (.l 43)) (.l 21)) (.n 3 (.l 24) (.l 61))) (.l 35))) (.l 10))) (.n 8 (.n 3 (.n 5 (.n 1 (.l 6) (.n 7 (.n 9 (.l 16) (.n 10 (.l 57) (.l 18))) (.l 13))) (.l 7)) (.n 5 (.n 7 (.n 9 (.l 16) (.l 41)) (.l 13)) (.n 1 (.n 7 (.l 43) (.l 44)) (.l 32)))) (.l 3))) (.n 6 (.n 1 (.n 3 (.n 5 (.n 7 (.n 8 (.n 9 (.l 16) (.n 10 (.l 30) (.l 18))) (.n 9 (.l 29) (.l 21))) (.n 8 (.n 9 (.n 10 (.l 30) (.l 38)) (.l 22)) (.l 19))) (.l 14)) (.l 12)) (.n 7 (.n 10 (.l 11) (.n 3 (.n 5 (.n 8 (.n 9 (.l 16) (.l 18)) (.n 9 (.l 29) (.l 21))) (.l 14)) (.n 8 (.n 9 (.n 5 (.l 16) (.l 48)) (.l 18)) (.n 9 (.n 5 (.l 29) (.l 35)) (.l 21))))) (.n 10 (.l 46) (.n 8 (.l 38) (.n 5 (.l 19) (.l 35)))))) (.l 1))) (.n 1 (.n 3 (.n 4 (.n 5 (.l 6) (.n 6 (.n 8 (.l 9) (.l 36)) (.l 7))) (.n 6 (.l 15) (.n 10 (.n 7 (.l 31) (.n 5 (.n 9 (.n 8 (.l 25) (.l 51)) (.l 22)) (.l 24))) (.l 8)))) (.l 2)) (.n 3 (.n 4 (.n 5 (.n 6 (.n 8 (.l 9) (.n 10 (.n 7 (.n 9 (.l 40) (.l 21)) (.l 19)) (.l 10))) (.n 7 (.l 31) (.l 13))) (.n 6 (.n 8 (.l 9) (.l 36)) (.l 7))) (.n 6 (.l 15) (.n 10 (.n 7 (.l 11) (.n 5 (.n 9 (.n 8 (.l 25) (.l 51)) (.l 22)) (.n 9 (.n 8 (.l 63) (.l 58)) (.l 37)))) (.l 8)))) (.n 5 (.n 6 (.n 4 (.n 8 (.l 9) (.n 10 (.n 7 (.n 9 (.l 40) (.l 21)) (.l 19)) (.l 10))) (.n 7 (.n 10 (.l 11) (.n 8 (.n 9 (.l 16) (.l 18)) (.n 9 (.l 40) (.l 21)))) (.n 8 (.n 9 (.l 27) (.n 10 (.l 46) (.l 38))) (.l 19)))) (.n 8 (.l 25) (.n 4 (.n 7 (.n 9 (.n 10 (.l 65) (.l 50)) (.l 41)) (.l 13)) (.l 42)))) (.l 5))))) (.n 2 (.n 3 (.n 4 (.n 6 (.n 5 (.l 47) (.n 8 (.n 10 (.l 30) (.n 7 (.l 39) (.l 53))) (.n 10 (.n 1 (.n 7 (.n 9 (.l 56) (.l 21)) (.l 24)) (.l 35)) (.l 10)))) (.n 8 (.n 5 (.n 1 (.l 6) (.n 7 (.n 9 (.l 16) (.n 10 (.l 57) (.l 18))) (.l 13))) (.l 7)) (.l 3))) (.n 6 (.l 4) (.n 5 (.n 8 (.l 33) (.n 9 (.l 29) (.n 7 (.l 45) (.l 22)))) (.l 14)))) (.n 6 (.l 0) (.n 4 (.l 26) (.n 1 (.l 12) (.n 7 (.n 10 (.l 11) (.n 8 (.n 9 (.n 5 (.l 16) (.l 48)) (.l 18)) (.n 5 (.n 9 (.l 29) (.l 41)) (.l 58)))) (.n 5 (.n 8 (.l 33) (.n 9 (.l 29) (.l 60))) (.l 23))))))) (.n 4 (.n 5 (.n 1 (.n 3 (.l 6) (.n 6 (.n 8 (.n 7 (.l 39) (.l 44)) (.n 10 (.n 7 (.l 28) (.l 19)) (.l 10))) (.n 7 (.n 8 (.l 25) (.n 10 (.l 28) (.l 34))) (.l 13)))) (.n 6 (.n 8 (.n 7 (.l 39) (.n 10 (.n 9 (.l 59) (.n 3 (.l 22) (.l 66))) (.l 54))) (.n 10 (.n 7 (.l 28) (.l 19)) (.l 10))) (.n 7 (.n 8 (.l 25) (.n 10 (.l 28) (.n 3 (.n 9 (.l 50) (.l 55)) (.l 34)))) (.l 13)))) (.n 8 (.l 20) (.n 6 (.l 36) (.n 3 (.l 7) (.n 1 (.n 7 (.l 43) (.n 9 (.l 49) (.l 37))) (.l 5)))))) (.n 8 (.n 1 (.n 3 (.n 6 (.l 4) (.n 10 (.n 5 (.l 25) (.n 7 (.n 9 (.l 62) (.l 55)) (.l 24))) (.l 8))) (.n 6 (.n 5 (.n 7 (.n 9 (.l 16) (.n 10 (.l 52) (.l 18))) (.n 9 (.l 27) (.n 10 (.l 46) (.l 38)))) (.n 7 (.n 10 (.n 9 (.l 59) (.l 52)) (.l 34)) (.l 23))) (.l 42))) (.l 64)) (.l 17))))

def linR43 : ℕ := 15
def linRaw43 : List (List ℕ) := [[0, 2, 19, 2, 19, 8], [1, 0, 1, 21, 4, 21], [1, 0, 1, 42, 4, 42], [2, 28, 2, 15, 8, 13], [1, 0, 16, 22, 19, 22], [1, 0, 6, 42, 9, 42], [1, 0, 7, 42, 10, 42], [2, 34, 9, 9, 15, 25], [2, 17, 14, 26, 20, 34], [1, 7, 0, 36, 3, 14], [2, 34, 2, 36, 8, 9], [1, 0, 17, 22, 20, 22], [2, 38, 2, 5, 4, 23], [1, 0, 2, 42, 5, 42], [1, 6, 8, 18, 11, 36], [2, 35, 1, 16, 7, 35], [2, 38, 11, 5, 17, 33], [2, 14, 2, 28, 4, 14], [1, 6, 5, 31, 8, 6], [0, 1, 20, 37, 20, 40], [1, 0, 10, 42, 13, 42], [2, 12, 1, 36, 5, 0], [1, 6, 16, 25, 19, 0], [1, 0, 3, 42, 6, 42], [2, 12, 12, 31, 18, 24], [1, 0, 9, 42, 12, 42], [1, 16, 9, 27, 12, 32], [1, 0, 6, 9, 9, 0], [1, 21, 17, 4, 20, 24], [1, 42, 14, 28, 17, 25], [1, 32, 1, 0, 4, 10], [2, 17, 12, 35, 18, 0], [1, 0, 2, 21, 5, 21], [1, 25, 10, 9, 13, 41], [1, 0, 4, 42, 7, 42], [1, 3, 20, 9, 20, 25], [2, 34, 1, 27, 7, 0], [1, 0, 8, 42, 11, 42], [1, 32, 4, 7, 7, 17], [1, 16, 4, 5, 7, 10], [2, 32, 16, 22, 21, 11], [2, 28, 2, 18, 4, 23], [2, 42, 2, 22, 8, 19], [1, 0, 3, 21, 6, 21], [1, 3, 12, 2, 15, 11], [1, 30, 9, 0, 12, 4], [2, 34, 10, 4, 16, 20], [2, 21, 2, 25, 4, 38], [0, 1, 6, 17, 6, 20], [0, 1, 16, 8, 16, 11], [1, 0, 9, 0, 13, 9], [1, 0, 13, 0, 18, 28], [2, 7, 17, 21, 20, 1], [0, 2, 11, 21, 11, 27], [1, 25, 0, 18, 3, 14], [1, 32, 1, 34, 2, 19], [2, 12, 2, 13, 8, 6], [1, 30, 1, 4, 4, 8], [2, 6, 0, 15, 6, 33], [1, 32, 11, 27, 14, 37], [1, 16, 19, 38, 21, 0], [1, 7, 1, 42, 4, 20], [2, 32, 7, 41, 13, 8], [1, 16, 1, 7, 2, 41], [0, 1, 1, 15, 1, 18], [2, 38, 10, 34, 16, 19], [1, 21, 8, 42, 11, 19], [2, 34, 11, 1, 17, 17], [1, 17, 2, 36, 5, 1], [1, 39, 7, 32, 10, 20], [1, 21, 13, 20, 16, 40], [1, 30, 3, 25, 6, 29], [0, 1, 8, 24, 21, 12], [2, 7, 4, 35, 10, 13], [0, 2, 3, 7, 16, 5], [1, 19, 4, 23, 7, 37], [2, 6, 2, 7, 8, 25], [1, 39, 0, 7, 3, 38], [1, 14, 5, 26, 15, 12], [1, 25, 4, 39, 12, 24], [2, 32, 2, 23, 4, 30], [2, 41, 3, 37, 9, 31], [1, 7, 15, 0, 18, 21], [1, 17, 5, 2, 8, 10], [0, 1, 1, 31, 19, 9], [1, 14, 11, 6, 14, 5], [1, 14, 17, 27, 20, 26], [1, 39, 1, 11, 3, 28], [0, 2, 2, 19, 5, 25], [0, 2, 1, 23, 12, 11], [0, 2, 11, 21, 12, 40], [1, 0, 3, 34, 9, 0], [1, 14, 1, 3, 2, 39]]
def linTree43 : DT := .n 0 (.n 2 (.n 3 (.n 5 (.n 4 (.n 9 (.n 7 (.n 12 (.n 6 (.n 11 (.l 22) (.l 70)) (.n 8 (.l 9) (.n 11 (.n 14 (.n 10 (.l 40) (.l 33)) (.l 44)) (.n 14 (.n 10 (.l 40) (.l 33)) (.l 20))))) (.l 86)) (.n 13 (.l 24) (.n 10 (.l 49) (.n 8 (.l 5) (.n 6 (.n 11 (.n 1 (.l 81) (.l 11)) (.l 6)) (.n 12 (.n 14 (.l 33) (.n 11 (.l 44) (.l 20))) (.l 73))))))) (.n 10 (.l 19) (.n 8 (.n 7 (.n 6 (.n 11 (.l 22) (.l 91)) (.n 12 (.l 9) (.n 14 (.l 14) (.n 11 (.n 13 (.l 71) (.l 25)) (.l 45))))) (.l 5)) (.l 27)))) (.n 7 (.n 12 (.n 6 (.n 11 (.l 22) (.l 70)) (.n 8 (.l 9) (.n 10 (.n 13 (.n 14 (.l 40) (.n 9 (.n 11 (.l 44) (.l 20)) (.l 62))) (.l 8)) (.n 14 (.l 33) (.n 9 (.n 11 (.l 44) (.l 20)) (.l 35)))))) (.n 14 (.l 14) (.n 9 (.l 86) (.n 10 (.l 37) (.l 35))))) (.l 23))) (.n 7 (.n 11 (.l 7) (.n 14 (.l 10) (.n 1 (.n 9 (.n 12 (.l 20) (.l 86)) (.n 6 (.n 8 (.l 28) (.l 34)) (.n 4 (.l 66) (.n 10 (.n 12 (.n 8 (.l 9) (.n 13 (.l 55) (.l 8))) (.l 37)) (.l 77))))) (.n 10 (.n 8 (.n 6 (.n 12 (.l 70) (.n 9 (.l 86) (.l 37))) (.n 12 (.l 9) (.n 9 (.l 86) (.l 37)))) (.l 80)) (.l 18))))) (.n 11 (.n 9 (.n 4 (.n 13 (.l 24) (.n 10 (.l 49) (.n 8 (.l 25) (.n 6 (.l 34) (.n 14 (.n 1 (.l 46) (.n 12 (.l 78) (.l 73))) (.l 66)))))) (.n 6 (.n 8 (.n 10 (.n 14 (.l 31) (.n 12 (.l 48) (.n 13 (.l 55) (.l 49)))) (.n 13 (.n 14 (.l 43) (.n 12 (.l 48) (.l 63))) (.l 25))) (.l 34)) (.n 8 (.n 12 (.l 9) (.n 13 (.l 63) (.n 10 (.l 49) (.l 25)))) (.n 12 (.n 14 (.n 1 (.l 46) (.l 78)) (.l 48)) (.l 85))))) (.n 14 (.n 6 (.n 8 (.n 4 (.l 51) (.n 10 (.n 13 (.l 55) (.l 49)) (.l 43))) (.l 34)) (.n 1 (.l 46) (.l 36))) (.l 15))) (.n 14 (.l 10) (.n 12 (.n 9 (.l 20) (.n 6 (.n 8 (.n 1 (.l 28) (.n 4 (.l 51) (.n 10 (.n 13 (.l 55) (.l 49)) (.l 77)))) (.l 34)) (.n 8 (.l 9) (.n 1 (.n 4 (.l 66) (.n 10 (.n 13 (.l 55) (.l 8)) (.l 77))) (.l 36))))) (.l 69)))))) (.n 5 (.n 9 (.l 3) (.n 7 (.n 13 (.l 4) (.n 10 (.n 4 (.l 19) (.n 8 (.n 12 (.n 1 (.l 39) (.n 6 (.n 11 (.l 79) (.l 70)) (.l 54))) (.l 37)) (.l 8))) (.l 41))) (.n 4 (.n 10 (.l 19) (.n 8 (.l 5) (.n 11 (.n 1 (.n 6 (.l 81) (.l 13)) (.l 11)) (.l 21)))) (.l 23)))) (.n 7 (.n 11 (.l 7) (.n 14 (.l 10) (.n 9 (.n 12 (.l 20) (.n 6 (.n 8 (.n 1 (.l 28) (.n 10 (.n 13 (.l 63) (.l 50)) (.l 18))) (.l 6)) (.n 10 (.n 4 (.l 66) (.n 13 (.l 38) (.n 8 (.l 50) (.l 8)))) (.l 45)))) (.n 13 (.l 4) (.n 10 (.n 12 (.n 8 (.l 64) (.n 4 (.n 6 (.l 70) (.l 66)) (.l 8))) (.l 37)) (.l 41)))))) (.n 11 (.n 9 (.l 65) (.n 14 (.n 8 (.l 64) (.n 1 (.n 6 (.n 4 (.l 51) (.n 10 (.n 13 (.l 55) (.l 8)) (.l 75))) (.l 46)) (.n 6 (.n 4 (.l 51) (.n 10 (.n 13 (.l 55) (.l 8)) (.l 75))) (.l 36)))) (.l 15))) (.n 14 (.l 10) (.n 12 (.n 9 (.l 20) (.n 8 (.l 64) (.l 21))) (.l 69))))))) (.n 3 (.n 5 (.n 7 (.n 12 (.n 6 (.n 11 (.l 22) (.n 8 (.n 4 (.l 60) (.n 10 (.l 59) (.n 14 (.l 43) (.n 9 (.l 20) (.l 35))))) (.l 32))) (.n 8 (.l 9) (.n 10 (.n 14 (.l 40) (.n 4 (.n 9 (.n 11 (.l 44) (.l 20)) (.l 19)) (.n 13 (.n 9 (.n 11 (.l 44) (.l 20)) (.l 62)) (.l 8)))) (.n 14 (.l 33) (.n 9 (.n 11 (.l 44) (.l 20)) (.n 4 (.l 27) (.l 35))))))) (.n 14 (.l 14) (.n 6 (.n 11 (.l 22) (.n 1 (.n 8 (.n 9 (.n 13 (.l 63) (.l 50)) (.n 10 (.l 37) (.n 4 (.l 91) (.l 35)))) (.n 9 (.l 6) (.n 10 (.l 37) (.n 4 (.l 27) (.l 35))))) (.l 83))) (.n 8 (.n 11 (.n 9 (.l 44) (.n 10 (.l 37) (.n 13 (.l 71) (.l 25)))) (.l 26)) (.n 13 (.n 11 (.l 85) (.n 10 (.n 9 (.n 4 (.l 92) (.l 38)) (.l 37)) (.l 45))) (.l 73)))))) (.n 8 (.n 10 (.n 13 (.n 6 (.n 1 (.n 4 (.n 9 (.l 24) (.l 19)) (.n 11 (.n 12 (.l 84) (.n 9 (.l 63) (.l 72))) (.l 59))) (.n 11 (.l 11) (.n 4 (.n 9 (.l 24) (.l 19)) (.l 59)))) (.n 12 (.l 9) (.n 11 (.n 1 (.n 9 (.l 63) (.l 72)) (.l 11)) (.l 26)))) (.l 49)) (.l 5)) (.n 12 (.n 6 (.l 32) (.n 10 (.n 14 (.l 40) (.n 13 (.n 1 (.n 4 (.n 9 (.l 24) (.l 19)) (.n 9 (.n 11 (.l 44) (.l 20)) (.l 62))) (.n 11 (.l 11) (.l 80))) (.l 49))) (.l 82))) (.l 52)))) (.l 2)) (.n 5 (.n 9 (.l 3) (.n 7 (.n 13 (.l 4) (.n 10 (.n 4 (.l 19) (.n 8 (.n 12 (.n 1 (.l 39) (.n 6 (.n 11 (.l 79) (.l 59)) (.l 54))) (.l 37)) (.l 8))) (.l 41))) (.n 8 (.n 10 (.n 4 (.l 19) (.n 1 (.n 12 (.l 39) (.l 72)) (.n 11 (.l 11) (.n 6 (.l 59) (.l 26))))) (.l 5)) (.n 11 (.n 1 (.n 4 (.n 6 (.n 10 (.l 19) (.l 81)) (.l 13)) (.n 13 (.l 62) (.n 10 (.l 8) (.l 41)))) (.l 11)) (.l 21))))) (.n 11 (.n 9 (.n 7 (.n 12 (.n 14 (.n 4 (.l 58) (.n 1 (.n 6 (.n 8 (.n 10 (.l 31) (.l 43)) (.l 32)) (.l 46)) (.n 10 (.n 13 (.l 55) (.n 8 (.n 6 (.l 31) (.l 54)) (.l 8))) (.l 18)))) (.l 48)) (.l 67)) (.n 12 (.n 14 (.n 4 (.l 58) (.n 6 (.n 8 (.n 10 (.l 31) (.l 43)) (.l 32)) (.n 1 (.l 46) (.n 8 (.l 54) (.n 10 (.n 13 (.l 55) (.l 8)) (.l 82)))))) (.l 48)) (.l 16))) (.n 14 (.n 4 (.l 58) (.n 8 (.l 64) (.n 7 (.n 13 (.l 4) (.n 10 (.l 8) (.l 41))) (.n 10 (.n 13 (.l 55) (.l 8)) (.n 13 (.n 6 (.l 75) (.l 82)) (.l 41)))))) (.l 15))) (.n 14 (.l 10) (.n 9 (.n 12 (.l 20) (.n 7 (.n 6 (.n 8 (.n 13 (.l 63) (.l 50)) (.l 6)) (.n 8 (.l 26) (.n 10 (.n 1 (.n 4 (.l 13) (.n 13 (.l 38) (.l 8))) (.l 80)) (.l 45)))) (.l 16))) (.n 8 (.l 64) (.n 7 (.n 13 (.l 4) (.n 10 (.n 4 (.n 12 (.n 6 (.l 32) (.n 1 (.l 13) (.l 80))) (.l 37)) (.l 8)) (.l 41))) (.l 21))))))))) (.n 4 (.n 6 (.n 8 (.n 2 (.n 1 (.n 11 (.n 5 (.n 10 (.n 3 (.n 7 (.l 22) (.n 9 (.n 14 (.l 31) (.l 12)) (.l 56))) (.n 12 (.l 39) (.n 7 (.n 9 (.n 14 (.l 31) (.l 68)) (.l 37)) (.n 9 (.l 16) (.l 56))))) (.l 81)) (.n 7 (.l 7) (.n 9 (.n 13 (.l 24) (.n 10 (.n 14 (.l 31) (.n 3 (.l 12) (.l 65))) (.l 25))) (.l 51)))) (.l 28)) (.n 9 (.n 3 (.n 14 (.n 10 (.l 31) (.n 11 (.l 76) (.l 74))) (.l 12)) (.n 7 (.n 12 (.l 60) (.n 5 (.n 10 (.n 14 (.l 31) (.n 13 (.n 11 (.l 68) (.l 83)) (.l 50))) (.n 13 (.l 53) (.l 47))) (.n 11 (.l 7) (.n 10 (.n 14 (.l 31) (.n 13 (.l 90) (.l 50))) (.l 18))))) (.n 12 (.n 13 (.l 24) (.n 11 (.l 65) (.n 14 (.n 10 (.l 31) (.l 74)) (.l 20)))) (.l 16)))) (.n 10 (.l 29) (.n 5 (.n 7 (.n 13 (.n 3 (.n 11 (.l 22) (.l 91)) (.l 4)) (.l 47)) (.l 5)) (.n 7 (.l 18) (.l 51)))))) (.n 9 (.n 3 (.n 14 (.n 10 (.l 31) (.n 11 (.l 76) (.l 74))) (.l 12)) (.n 7 (.n 12 (.l 60) (.n 10 (.n 14 (.l 31) (.n 13 (.n 11 (.n 5 (.l 68) (.l 67)) (.l 87)) (.l 50))) (.n 13 (.l 53) (.n 11 (.l 25) (.n 5 (.l 47) (.l 88)))))) (.n 12 (.n 13 (.l 24) (.n 5 (.n 10 (.n 14 (.l 31) (.l 89)) (.l 5)) (.n 11 (.n 10 (.n 14 (.l 31) (.l 89)) (.l 25)) (.n 14 (.n 10 (.l 31) (.l 74)) (.l 20))))) (.l 16)))) (.l 42))) (.n 9 (.n 11 (.n 3 (.n 14 (.n 5 (.n 7 (.l 22) (.n 1 (.n 13 (.l 24) (.n 10 (.l 40) (.l 47))) (.l 11))) (.l 34)) (.l 12)) (.n 7 (.n 2 (.n 5 (.n 14 (.n 10 (.l 40) (.n 13 (.l 53) (.l 47))) (.l 68)) (.l 7)) (.n 12 (.l 32) (.n 5 (.n 14 (.n 10 (.l 40) (.n 13 (.l 53) (.l 47))) (.l 68)) (.l 67)))) (.n 12 (.n 13 (.l 24) (.n 2 (.l 65) (.l 32))) (.l 16)))) (.l 6)) (.n 1 (.n 2 (.n 3 (.n 5 (.n 10 (.n 14 (.l 40) (.n 7 (.n 11 (.l 22) (.n 12 (.l 70) (.l 37))) (.l 56))) (.l 27)) (.l 34)) (.n 7 (.n 13 (.l 4) (.n 5 (.n 10 (.n 12 (.n 14 (.l 40) (.n 11 (.l 79) (.l 70))) (.l 37)) (.l 47)) (.n 11 (.l 7) (.n 12 (.l 70) (.n 10 (.l 37) (.l 88)))))) (.n 11 (.n 5 (.l 56) (.l 51)) (.l 21)))) (.n 12 (.l 32) (.n 3 (.n 5 (.n 10 (.n 7 (.l 37) (.l 52)) (.l 27)) (.l 34)) (.n 7 (.n 13 (.l 4) (.n 10 (.l 37) (.n 5 (.l 47) (.n 11 (.l 67) (.l 88))))) (.n 11 (.n 5 (.l 56) (.n 14 (.l 58) (.l 15))) (.l 21)))))) (.n 10 (.l 29) (.n 5 (.n 3 (.l 27) (.n 13 (.n 7 (.l 4) (.n 11 (.l 11) (.l 21))) (.l 47))) (.n 7 (.l 18) (.n 3 (.l 34) (.n 11 (.n 14 (.l 75) (.l 15)) (.l 21))))))))) (.n 10 (.l 1) (.n 1 (.n 3 (.n 5 (.n 13 (.n 7 (.n 8 (.n 12 (.l 9) (.n 14 (.l 14) (.n 9 (.l 12) (.l 71)))) (.n 9 (.n 14 (.n 12 (.l 33) (.l 14)) (.l 12)) (.l 27))) (.n 8 (.l 5) (.n 9 (.l 24) (.l 27)))) (.l 47)) (.l 57)) (.l 13)) (.n 5 (.n 13 (.n 7 (.n 3 (.n 8 (.n 12 (.l 9) (.n 14 (.l 14) (.n 9 (.l 12) (.l 71)))) (.n 9 (.n 14 (.n 12 (.l 33) (.l 14)) (.l 12)) (.l 27))) (.l 53)) (.n 8 (.l 5) (.n 11 (.l 11) (.n 9 (.l 24) (.n 3 (.l 27) (.l 21)))))) (.l 47)) (.n 7 (.l 18) (.n 9 (.n 13 (.l 24) (.n 3 (.n 14 (.n 8 (.n 12 (.l 9) (.n 11 (.l 25) (.l 74))) (.n 12 (.n 2 (.l 78) (.l 82)) (.l 73))) (.l 12)) (.n 12 (.n 8 (.l 54) (.n 14 (.l 61) (.n 11 (.n 2 (.l 65) (.l 82)) (.l 20)))) (.l 16)))) (.l 36))))))) (.n 6 (.n 11 (.l 0) (.n 9 (.n 8 (.n 3 (.n 14 (.n 10 (.l 31) (.l 43)) (.l 12)) (.n 7 (.n 12 (.n 14 (.n 10 (.l 31) (.l 43)) (.l 20)) (.n 13 (.l 38) (.n 14 (.n 10 (.l 31) (.l 43)) (.l 50)))) (.n 12 (.n 14 (.n 10 (.l 31) (.l 43)) (.l 20)) (.l 16)))) (.l 6)) (.l 17))) (.n 5 (.n 2 (.n 7 (.n 3 (.n 8 (.n 12 (.l 9) (.n 14 (.l 14) (.n 9 (.l 12) (.n 10 (.l 37) (.l 35))))) (.n 10 (.n 13 (.n 14 (.l 40) (.n 9 (.l 12) (.l 62))) (.l 8)) (.n 9 (.n 14 (.n 12 (.l 33) (.l 14)) (.l 12)) (.n 14 (.n 12 (.l 33) (.l 14)) (.l 35))))) (.n 9 (.n 12 (.n 11 (.n 14 (.n 10 (.n 8 (.n 1 (.l 39) (.l 54)) (.l 40)) (.l 33)) (.l 44)) (.n 14 (.n 10 (.n 8 (.n 1 (.l 39) (.l 54)) (.l 40)) (.l 33)) (.l 20))) (.n 13 (.l 38) (.n 14 (.l 61) (.n 11 (.l 44) (.n 10 (.n 8 (.l 50) (.l 8)) (.l 45)))))) (.n 13 (.l 4) (.n 14 (.l 61) (.n 10 (.n 8 (.n 12 (.n 1 (.l 39) (.l 54)) (.l 37)) (.l 8)) (.l 35)))))) (.l 23)) (.n 8 (.n 11 (.n 7 (.n 3 (.n 12 (.l 9) (.n 14 (.l 14) (.n 9 (.l 12) (.n 10 (.l 37) (.l 35))))) (.n 9 (.n 14 (.n 10 (.n 13 (.n 12 (.n 1 (.l 39) (.l 54)) (.l 38)) (.l 61)) (.l 43)) (.l 44)) (.n 13 (.l 4) (.n 10 (.n 12 (.l 79) (.l 37)) (.l 25))))) (.n 10 (.n 1 (.n 9 (.n 14 (.n 3 (.l 76) (.n 12 (.l 39) (.l 16))) (.l 44)) (.l 56)) (.l 11)) (.l 5))) (.l 26)) (.n 10 (.n 13 (.n 14 (.l 40) (.n 9 (.n 3 (.l 12) (.n 11 (.l 44) (.n 12 (.l 20) (.n 7 (.l 38) (.l 16))))) (.l 62))) (.l 8)) (.n 7 (.n 12 (.n 14 (.l 33) (.n 9 (.n 3 (.l 12) (.n 11 (.l 44) (.l 20))) (.l 35))) (.n 3 (.n 14 (.l 14) (.n 9 (.l 12) (.l 35))) (.n 13 (.l 53) (.n 14 (.l 61) (.n 9 (.n 11 (.l 44) (.l 45)) (.l 35)))))) (.l 82))))) (.n 8 (.n 3 (.n 12 (.l 9) (.n 9 (.n 14 (.n 10 (.n 11 (.l 76) (.n 2 (.n 7 (.l 86) (.l 69)) (.l 26))) (.l 43)) (.l 12)) (.n 11 (.n 14 (.l 76) (.l 15)) (.n 2 (.n 7 (.n 10 (.l 37) (.n 1 (.l 57) (.l 18))) (.l 69)) (.l 26))))) (.n 2 (.n 7 (.n 11 (.l 7) (.n 9 (.n 1 (.n 10 (.n 12 (.l 39) (.n 13 (.l 38) (.n 14 (.l 61) (.l 50)))) (.l 57)) (.n 10 (.n 12 (.l 54) (.n 13 (.l 38) (.n 14 (.l 61) (.l 50)))) (.l 18))) (.n 13 (.l 4) (.n 14 (.l 61) (.n 10 (.n 12 (.n 1 (.l 39) (.l 54)) (.l 37)) (.l 77)))))) (.n 9 (.n 12 (.n 1 (.n 10 (.l 39) (.l 57)) (.l 54)) (.l 16)) (.n 1 (.n 10 (.n 12 (.l 39) (.n 11 (.n 14 (.l 46) (.l 15)) (.l 69))) (.l 57)) (.l 36)))) (.n 11 (.n 9 (.n 7 (.n 12 (.n 1 (.n 10 (.l 39) (.l 57)) (.l 54)) (.l 67)) (.n 12 (.n 1 (.n 10 (.l 39) (.l 57)) (.l 54)) (.l 16))) (.n 14 (.n 10 (.n 1 (.l 46) (.n 7 (.n 13 (.l 4) (.l 61)) (.l 36))) (.l 43)) (.l 15))) (.l 26)))) (.l 30)))))

def linR47 : ℕ := 14
def linRaw47 : List (List ℕ) := [[0, 1, 6, 46, 41, 2], [0, 1, 12, 46, 35, 2], [1, 0, 2, 46, 3, 46], [1, 23, 0, 24, 46, 0], [5, 7, 5, 0, 10, 7], [1, 0, 5, 46, 6, 46], [5, 14, 15, 14, 20, 28], [5, 46, 43, 0, 46, 1], [1, 0, 4, 46, 5, 46], [1, 39, 15, 0, 16, 39], [1, 0, 3, 46, 4, 46], [5, 6, 7, 41, 12, 0], [1, 0, 1, 46, 2, 46], [1, 0, 3, 23, 4, 23], [1, 0, 19, 24, 20, 24], [1, 0, 10, 46, 11, 46], [1, 0, 11, 46, 12, 46], [1, 14, 19, 0, 20, 14], [1, 0, 4, 23, 5, 23], [1, 0, 2, 23, 3, 23], [1, 35, 0, 12, 46, 0], [1, 20, 20, 27, 21, 0], [5, 36, 44, 0, 45, 11], [1, 20, 13, 27, 14, 0], [1, 0, 8, 46, 9, 46], [5, 6, 11, 0, 16, 6], [1, 0, 21, 24, 22, 24], [1, 0, 18, 24, 19, 24], [1, 0, 6, 46, 7, 46], [1, 0, 7, 46, 8, 46], [1, 39, 0, 8, 46, 0], [1, 39, 0, 8, 46, 16], [1, 26, 16, 26, 17, 5], [1, 23, 17, 19, 18, 42], [5, 7, 19, 0, 23, 40], [5, 6, 19, 41, 23, 0], [5, 7, 4, 31, 9, 38], [1, 0, 17, 31, 18, 31], [1, 31, 15, 0, 16, 31], [0, 5, 13, 32, 13, 37], [1, 0, 1, 31, 2, 31], [1, 17, 1, 35, 2, 5], [5, 34, 10, 29, 15, 16], [1, 0, 13, 16, 14, 16], [1, 0, 9, 46, 10, 46], [1, 41, 16, 36, 17, 30], [1, 0, 2, 31, 3, 31], [1, 46, 22, 9, 23, 8], [5, 27, 5, 7, 10, 34], [5, 17, 16, 30, 21, 0], [5, 36, 20, 11, 22, 0], [1, 28, 46, 5, 46, 41], [5, 27, 2, 28, 7, 8], [1, 18, 16, 40, 17, 11], [5, 27, 2, 45, 7, 25], [1, 18, 14, 3, 15, 21], [1, 20, 0, 41, 46, 21], [1, 20, 15, 11, 22, 30], [1, 0, 18, 31, 19, 31], [5, 6, 5, 23, 10, 29], [1, 18, 5, 4, 17, 11], [1, 28, 12, 46, 13, 27], [1, 39, 1, 23, 2, 15], [1, 41, 7, 9, 20, 8], [5, 7, 15, 35, 20, 42], [0, 5, 14, 45, 33, 7], [1, 0, 6, 0, 17, 45], [5, 6, 44, 40, 45, 1], [0, 1, 16, 38, 16, 39], [1, 0, 6, 0, 13, 45], [1, 28, 6, 23, 17, 41], [1, 0, 6, 0, 11, 45], [1, 0, 6, 0, 15, 45], [1, 14, 1, 26, 2, 40], [1, 17, 0, 18, 46, 12], [1, 26, 3, 19, 16, 26], [1, 39, 17, 30, 18, 22]]
def linTree47 : DT := .n 0 (.n 2 (.n 3 (.n 6 (.n 4 (.n 12 (.n 9 (.l 4) (.n 5 (.l 6) (.n 8 (.n 10 (.l 34) (.n 7 (.l 24) (.n 1 (.l 26) (.l 57)))) (.n 10 (.n 7 (.l 29) (.n 1 (.l 26) (.l 47))) (.l 13))))) (.l 1)) (.n 5 (.n 9 (.n 12 (.l 4) (.n 7 (.n 8 (.l 11) (.n 11 (.l 35) (.l 43))) (.n 8 (.n 10 (.l 34) (.l 18)) (.l 28)))) (.l 6)) (.l 10))) (.l 0)) (.n 1 (.n 4 (.n 6 (.n 12 (.n 9 (.l 4) (.n 8 (.n 10 (.l 34) (.n 7 (.l 24) (.l 37))) (.n 10 (.n 7 (.l 29) (.n 5 (.l 28) (.n 11 (.l 54) (.l 23)))) (.l 13)))) (.l 1)) (.n 8 (.n 13 (.l 62) (.n 5 (.n 7 (.n 9 (.l 11) (.l 71)) (.l 5)) (.n 7 (.n 10 (.n 12 (.l 49) (.l 76)) (.l 58)) (.n 11 (.n 10 (.n 12 (.l 17) (.l 16)) (.l 37)) (.l 23))))) (.l 19))) (.l 2)) (.n 5 (.n 4 (.n 6 (.n 12 (.n 9 (.l 4) (.n 10 (.n 8 (.l 34) (.n 7 (.l 29) (.l 28))) (.l 52))) (.l 1)) (.n 7 (.n 8 (.n 9 (.l 11) (.l 71)) (.l 19)) (.l 5))) (.n 6 (.n 9 (.n 12 (.l 4) (.n 7 (.n 8 (.l 11) (.n 11 (.n 13 (.l 22) (.n 10 (.l 16) (.l 45))) (.l 43))) (.n 13 (.n 11 (.l 22) (.n 10 (.l 15) (.n 8 (.l 18) (.l 28)))) (.l 21)))) (.n 7 (.n 11 (.n 8 (.n 10 (.l 34) (.l 24)) (.l 29)) (.l 14)) (.n 13 (.n 8 (.n 10 (.l 34) (.n 12 (.l 52) (.l 18))) (.l 28)) (.l 21)))) (.l 31))) (.n 9 (.n 6 (.n 12 (.l 4) (.n 4 (.l 1) (.n 10 (.n 11 (.n 13 (.n 8 (.l 34) (.n 7 (.l 50) (.l 53))) (.l 16)) (.l 15)) (.n 8 (.l 18) (.n 11 (.l 45) (.n 7 (.n 13 (.l 60) (.l 27)) (.l 23))))))) (.n 4 (.n 8 (.n 11 (.l 42) (.n 7 (.n 13 (.l 62) (.l 27)) (.l 23))) (.l 19)) (.l 31))) (.l 7))))) (.n 1 (.n 3 (.n 5 (.n 6 (.n 9 (.n 12 (.l 4) (.n 4 (.l 1) (.n 7 (.n 8 (.l 11) (.n 11 (.l 35) (.n 10 (.l 15) (.n 13 (.l 55) (.l 27))))) (.n 8 (.n 10 (.n 11 (.n 13 (.l 22) (.l 16)) (.l 15)) (.l 18)) (.l 28))))) (.l 6)) (.n 9 (.n 4 (.n 7 (.n 8 (.l 11) (.n 11 (.l 35) (.n 13 (.l 63) (.l 27)))) (.l 5)) (.n 10 (.n 12 (.l 61) (.n 11 (.n 13 (.l 22) (.l 16)) (.l 15))) (.l 9))) (.l 40))) (.n 7 (.n 4 (.n 6 (.n 12 (.n 9 (.l 4) (.n 8 (.n 10 (.l 49) (.l 24)) (.l 29))) (.l 1)) (.l 8)) (.n 6 (.n 9 (.n 12 (.l 4) (.n 11 (.l 35) (.n 10 (.l 15) (.n 8 (.l 18) (.n 13 (.l 55) (.l 27)))))) (.n 8 (.n 10 (.n 13 (.l 25) (.n 12 (.n 11 (.l 17) (.l 68)) (.l 46))) (.l 24)) (.l 29))) (.n 10 (.n 13 (.l 25) (.n 9 (.n 11 (.l 35) (.l 27)) (.l 40))) (.l 9)))) (.l 26))) (.l 12)) (.n 3 (.n 6 (.n 4 (.n 12 (.n 9 (.l 4) (.n 5 (.l 6) (.n 7 (.n 8 (.n 10 (.l 49) (.l 24)) (.l 29)) (.l 36)))) (.l 1)) (.n 9 (.n 12 (.l 4) (.n 10 (.n 11 (.n 13 (.n 5 (.l 22) (.n 7 (.l 35) (.l 53))) (.l 16)) (.l 15)) (.n 8 (.l 18) (.n 7 (.n 11 (.l 35) (.n 13 (.l 55) (.l 27))) (.l 69))))) (.n 5 (.l 6) (.n 12 (.n 7 (.n 8 (.n 10 (.n 11 (.l 17) (.l 68)) (.l 24)) (.l 29)) (.l 36)) (.l 46))))) (.n 9 (.n 4 (.n 5 (.n 7 (.n 8 (.l 11) (.n 11 (.l 35) (.n 13 (.l 63) (.l 27)))) (.l 5)) (.l 8)) (.n 10 (.n 11 (.n 7 (.l 35) (.n 13 (.l 53) (.l 21))) (.n 12 (.n 8 (.n 5 (.l 61) (.n 7 (.n 13 (.l 60) (.l 27)) (.n 13 (.l 53) (.l 21)))) (.l 47)) (.l 15))) (.l 9))) (.l 40))) (.n 5 (.n 4 (.n 6 (.n 12 (.n 9 (.l 4) (.n 7 (.n 11 (.n 8 (.n 10 (.l 17) (.l 24)) (.l 29)) (.l 14)) (.l 36))) (.l 1)) (.n 7 (.n 8 (.n 9 (.l 11) (.n 11 (.n 10 (.n 12 (.l 17) (.l 66)) (.l 24)) (.l 14))) (.n 13 (.l 67) (.n 10 (.n 9 (.n 11 (.l 50) (.l 27)) (.l 75)) (.l 58)))) (.l 5))) (.n 6 (.n 9 (.n 12 (.l 4) (.n 10 (.l 70) (.n 8 (.l 18) (.n 7 (.n 11 (.l 45) (.n 13 (.l 55) (.l 27))) (.l 28))))) (.n 7 (.n 11 (.n 8 (.n 10 (.n 12 (.l 17) (.l 70)) (.l 24)) (.l 29)) (.l 14)) (.n 13 (.n 8 (.n 12 (.l 36) (.n 10 (.l 70) (.l 18))) (.l 28)) (.l 21)))) (.l 31))) (.l 38))))) (.n 1 (.n 2 (.n 3 (.n 4 (.n 5 (.n 6 (.n 9 (.n 7 (.n 8 (.l 11) (.n 10 (.n 13 (.l 25) (.n 11 (.l 35) (.l 27))) (.l 13))) (.n 8 (.n 10 (.l 34) (.l 37)) (.l 28))) (.l 6)) (.n 7 (.n 8 (.n 9 (.l 11) (.n 11 (.n 10 (.n 12 (.l 17) (.l 66)) (.l 24)) (.l 14))) (.l 19)) (.l 5))) (.n 6 (.n 7 (.n 8 (.n 10 (.l 34) (.n 12 (.n 9 (.n 11 (.l 35) (.l 44)) (.l 24)) (.l 18))) (.n 10 (.n 13 (.l 25) (.n 9 (.n 11 (.l 35) (.l 27)) (.l 29))) (.l 13))) (.l 26)) (.l 8))) (.n 5 (.n 6 (.n 9 (.n 7 (.n 8 (.l 11) (.n 11 (.l 35) (.l 43))) (.n 8 (.n 10 (.l 34) (.l 69)) (.l 28))) (.l 6)) (.n 7 (.n 12 (.n 8 (.n 9 (.l 11) (.n 11 (.n 10 (.l 17) (.l 24)) (.l 14))) (.n 11 (.l 51) (.l 43))) (.l 76)) (.n 9 (.n 11 (.l 65) (.n 8 (.n 10 (.n 12 (.l 48) (.l 15)) (.l 44)) (.l 43))) (.l 32)))) (.l 10))) (.n 4 (.n 6 (.n 8 (.n 10 (.l 34) (.n 12 (.n 7 (.n 9 (.n 5 (.l 11) (.n 11 (.n 13 (.l 64) (.l 58)) (.l 44))) (.l 24)) (.l 37)) (.l 18))) (.n 10 (.n 7 (.n 13 (.l 25) (.n 9 (.n 11 (.l 50) (.l 27)) (.l 29))) (.n 5 (.l 28) (.n 11 (.n 12 (.l 54) (.n 13 (.l 64) (.l 16))) (.l 23)))) (.l 13))) (.n 8 (.n 12 (.n 9 (.l 48) (.n 10 (.l 49) (.n 7 (.l 24) (.l 37)))) (.l 30)) (.l 19))) (.l 2))) (.n 4 (.n 7 (.n 10 (.n 13 (.l 25) (.n 11 (.n 12 (.n 8 (.l 17) (.n 9 (.l 50) (.l 41))) (.l 16)) (.l 59))) (.n 13 (.n 6 (.n 8 (.n 12 (.n 9 (.l 33) (.l 24)) (.l 18)) (.l 13)) (.n 3 (.n 5 (.n 8 (.n 9 (.l 11) (.l 24)) (.n 9 (.l 63) (.n 11 (.l 41) (.l 14)))) (.l 8)) (.n 12 (.n 9 (.l 33) (.n 8 (.l 24) (.l 67))) (.l 30)))) (.l 58))) (.n 10 (.n 9 (.n 13 (.l 73) (.n 5 (.n 6 (.n 8 (.n 12 (.l 49) (.n 11 (.l 16) (.l 15))) (.l 28)) (.l 5)) (.n 3 (.l 26) (.n 11 (.n 12 (.n 8 (.l 17) (.l 54)) (.l 16)) (.l 23))))) (.l 56)) (.l 37))) (.n 8 (.n 6 (.n 10 (.n 11 (.n 12 (.l 17) (.n 13 (.n 7 (.l 25) (.n 9 (.l 73) (.l 56))) (.l 16))) (.n 13 (.l 55) (.n 7 (.l 59) (.n 9 (.n 12 (.n 3 (.n 5 (.l 61) (.l 26)) (.l 39)) (.l 15)) (.l 56))))) (.n 12 (.n 3 (.n 5 (.n 9 (.n 7 (.l 11) (.l 69)) (.l 6)) (.n 7 (.n 9 (.n 11 (.l 35) (.l 44)) (.l 24)) (.l 26))) (.l 39)) (.l 18))) (.n 10 (.n 11 (.n 12 (.l 17) (.n 13 (.n 7 (.l 25) (.n 3 (.n 5 (.n 9 (.l 22) (.l 32)) (.l 26)) (.l 30))) (.l 16))) (.n 9 (.n 12 (.l 48) (.l 15)) (.n 7 (.n 5 (.l 14) (.n 13 (.l 25) (.l 59))) (.l 56)))) (.l 9))) (.l 20)))) (.n 2 (.n 3 (.n 4 (.n 5 (.n 6 (.n 9 (.n 11 (.l 42) (.n 8 (.n 7 (.l 11) (.n 10 (.l 34) (.l 44))) (.l 43))) (.l 6)) (.n 7 (.n 8 (.n 9 (.l 11) (.n 11 (.n 10 (.n 12 (.l 17) (.l 66)) (.l 24)) (.l 14))) (.l 19)) (.l 5))) (.n 6 (.n 8 (.n 10 (.l 34) (.n 12 (.n 7 (.n 9 (.n 11 (.l 35) (.l 44)) (.l 24)) (.l 57)) (.l 18))) (.n 10 (.n 12 (.l 47) (.n 9 (.n 11 (.l 42) (.l 15)) (.l 46))) (.l 13))) (.l 8))) (.n 5 (.n 6 (.n 9 (.n 7 (.n 8 (.l 11) (.n 11 (.l 35) (.l 43))) (.n 13 (.n 11 (.l 22) (.n 8 (.n 10 (.l 34) (.l 44)) (.l 28))) (.l 21))) (.l 6)) (.n 7 (.n 8 (.n 9 (.l 11) (.n 11 (.l 74) (.l 14))) (.n 11 (.l 51) (.l 43))) (.n 13 (.n 9 (.n 11 (.l 22) (.n 8 (.n 10 (.l 53) (.l 44)) (.l 43))) (.l 32)) (.l 21)))) (.l 10))) (.n 5 (.n 6 (.n 7 (.n 8 (.n 9 (.l 11) (.n 11 (.n 10 (.l 34) (.l 24)) (.l 14))) (.n 9 (.n 11 (.n 13 (.l 22) (.n 4 (.l 42) (.n 12 (.l 39) (.n 10 (.l 16) (.l 45))))) (.l 43)) (.l 29))) (.n 8 (.n 10 (.l 34) (.n 12 (.l 52) (.l 18))) (.l 28))) (.n 12 (.n 10 (.n 4 (.n 7 (.n 8 (.l 49) (.l 19)) (.l 5)) (.n 8 (.n 11 (.l 17) (.n 9 (.l 48) (.l 71))) (.n 11 (.n 7 (.l 51) (.n 13 (.n 9 (.l 22) (.l 74)) (.l 21))) (.l 43)))) (.l 52)) (.l 30))) (.n 9 (.n 7 (.n 11 (.n 4 (.l 42) (.n 10 (.l 50) (.n 8 (.n 13 (.l 60) (.n 6 (.n 12 (.l 39) (.l 18)) (.n 12 (.l 48) (.l 30)))) (.l 45)))) (.n 13 (.n 4 (.n 10 (.n 12 (.n 8 (.l 49) (.l 72)) (.l 15)) (.n 8 (.l 44) (.n 6 (.l 13) (.l 19)))) (.l 60)) (.l 27))) (.n 11 (.l 65) (.l 23))) (.l 7)))) (.n 4 (.n 3 (.n 5 (.n 6 (.n 9 (.n 7 (.n 8 (.l 11) (.n 10 (.n 11 (.l 35) (.n 12 (.l 47) (.l 15))) (.l 13))) (.n 8 (.n 12 (.l 36) (.n 10 (.l 70) (.l 18))) (.l 28))) (.l 6)) (.n 7 (.n 8 (.n 9 (.l 11) (.n 11 (.l 41) (.l 14))) (.n 9 (.n 11 (.l 35) (.n 13 (.l 63) (.l 27))) (.n 11 (.l 41) (.l 14)))) (.l 5))) (.n 6 (.n 8 (.n 10 (.n 12 (.l 49) (.n 9 (.n 11 (.n 13 (.n 7 (.l 35) (.l 53)) (.l 16)) (.l 15)) (.l 46))) (.n 12 (.n 7 (.n 9 (.n 13 (.l 33) (.l 58)) (.l 24)) (.l 36)) (.l 18))) (.n 10 (.n 12 (.l 47) (.n 9 (.n 11 (.n 13 (.n 7 (.l 35) (.l 53)) (.l 16)) (.l 15)) (.l 46))) (.l 13))) (.l 8))) (.n 5 (.n 6 (.n 8 (.n 7 (.n 9 (.l 11) (.n 11 (.l 41) (.l 14))) (.n 12 (.l 36) (.n 10 (.l 70) (.l 18)))) (.n 10 (.n 7 (.n 9 (.n 11 (.l 50) (.n 12 (.n 13 (.l 33) (.l 27)) (.l 15))) (.l 29)) (.l 28)) (.l 13))) (.n 7 (.n 12 (.n 10 (.n 8 (.l 49) (.n 13 (.l 67) (.n 11 (.n 9 (.l 50) (.l 41)) (.l 59)))) (.l 52)) (.l 30)) (.l 5))) (.l 38))) (.l 3))))

def linR67 : ℕ := 16
def linRaw67 : List (List ℕ) := [[0, 2, 7, 2, 7, 8], [1, 0, 1, 33, 4, 33], [1, 0, 1, 66, 4, 66], [2, 44, 2, 23, 8, 21], [1, 0, 28, 34, 31, 34], [2, 40, 24, 54, 30, 40], [1, 39, 32, 28, 32, 56], [1, 0, 3, 66, 6, 66], [2, 13, 7, 41, 13, 13], [1, 0, 27, 34, 30, 34], [1, 0, 11, 66, 14, 66], [1, 0, 9, 66, 12, 66], [1, 0, 2, 33, 5, 33], [1, 25, 15, 42, 18, 50], [2, 38, 23, 58, 29, 38], [1, 52, 22, 15, 25, 37], [2, 13, 13, 27, 19, 66], [1, 0, 5, 66, 8, 66], [2, 22, 21, 0, 27, 66], [2, 50, 1, 0, 7, 16], [1, 11, 0, 56, 3, 22], [1, 58, 7, 7, 10, 47], [1, 50, 30, 34, 33, 50], [2, 66, 27, 36, 33, 33], [1, 0, 9, 0, 26, 29], [1, 40, 24, 34, 27, 20], [2, 13, 15, 0, 21, 39], [1, 0, 6, 66, 9, 66], [2, 37, 19, 30, 25, 7], [2, 37, 14, 0, 20, 44], [1, 0, 4, 66, 7, 66], [1, 0, 21, 0, 28, 44], [2, 38, 12, 20, 18, 0], [1, 0, 8, 66, 11, 66], [1, 19, 18, 29, 21, 19], [2, 40, 2, 34, 8, 20], [1, 50, 0, 28, 3, 55], [1, 25, 31, 59, 33, 0], [1, 0, 5, 44, 21, 0], [1, 0, 3, 33, 6, 33], [1, 20, 1, 45, 4, 38], [1, 6, 24, 0, 27, 18], [2, 44, 4, 55, 10, 53], [2, 50, 28, 34, 33, 17], [1, 0, 13, 0, 16, 13], [1, 0, 12, 54, 13, 0], [1, 0, 7, 66, 10, 66], [2, 33, 22, 19, 28, 51], [2, 37, 2, 29, 8, 6], [2, 40, 2, 23, 8, 9], [2, 22, 2, 44, 4, 22], [1, 0, 2, 66, 5, 66], [1, 0, 29, 34, 32, 34], [1, 6, 27, 47, 30, 65], [1, 50, 1, 0, 4, 16], [1, 0, 10, 54, 13, 0], [1, 6, 29, 55, 32, 6], [1, 20, 18, 3, 21, 63], [2, 40, 26, 0, 32, 53], [1, 20, 10, 7, 13, 0], [1, 0, 13, 0, 18, 13], [2, 44, 24, 32, 30, 30], [1, 11, 23, 0, 26, 33], [1, 40, 26, 0, 29, 53], [1, 36, 32, 45, 32, 48], [1, 39, 3, 61, 25, 26], [1, 50, 11, 49, 17, 11], [1, 0, 18, 23, 21, 0], [1, 19, 9, 0, 12, 57], [1, 52, 4, 45, 7, 0], [1, 0, 10, 66, 13, 66], [1, 36, 19, 27, 22, 1], [1, 6, 1, 38, 4, 56], [1, 0, 12, 27, 13, 0], [2, 40, 25, 8, 31, 61], [2, 12, 7, 4, 13, 40], [2, 65, 13, 64, 19, 58], [1, 33, 1, 47, 2, 52], [1, 40, 8, 6, 11, 59], [2, 11, 20, 5, 26, 38], [1, 25, 30, 59, 33, 0], [1, 22, 11, 10, 14, 9], [2, 12, 9, 42, 15, 11], [2, 49, 2, 18, 4, 62], [1, 43, 0, 60, 3, 55], [1, 43, 6, 65, 15, 41], [2, 66, 6, 21, 12, 18], [1, 0, 13, 0, 15, 40], [1, 39, 4, 4, 7, 54], [2, 11, 3, 51, 9, 17], [1, 0, 25, 27, 28, 40], [1, 11, 24, 5, 27, 38], [2, 12, 2, 54, 4, 49], [2, 33, 2, 0, 4, 32], [1, 0, 13, 0, 31, 13], [1, 6, 13, 4, 15, 30], [2, 5, 28, 41, 33, 11], [2, 66, 2, 27, 4, 37], [1, 0, 3, 66, 12, 66], [1, 6, 12, 41, 15, 59], [1, 36, 21, 34, 24, 8], [0, 1, 5, 29, 5, 32], [1, 11, 9, 55, 19, 52], [1, 22, 5, 35, 8, 34], [1, 36, 0, 53, 3, 55], [2, 13, 23, 31, 33, 65], [2, 37, 27, 51, 29, 47], [2, 44, 26, 19, 30, 7], [1, 0, 2, 40, 12, 27], [1, 0, 8, 0, 9, 65], [1, 0, 8, 0, 21, 65], [1, 6, 28, 35, 29, 2], [1, 40, 1, 60, 2, 60], [1, 66, 1, 45, 2, 19], [2, 40, 24, 49, 32, 66]]
def linTree67 : DT := .n 0 (.n 2 (.n 3 (.n 4 (.n 8 (.l 93) (.n 5 (.n 6 (.n 10 (.l 18) (.n 9 (.n 11 (.n 1 (.l 63) (.n 7 (.l 68) (.l 52))) (.l 46)) (.l 44))) (.n 15 (.l 25) (.n 10 (.n 14 (.l 43) (.n 7 (.n 9 (.n 1 (.l 63) (.n 12 (.n 11 (.n 13 (.l 103) (.l 111)) (.l 70)) (.l 81))) (.l 17)) (.l 85))) (.n 12 (.l 6) (.n 9 (.n 7 (.l 31) (.n 13 (.l 14) (.n 1 (.l 63) (.l 81)))) (.l 44)))))) (.n 6 (.l 30) (.n 7 (.n 11 (.l 8) (.n 9 (.n 15 (.l 9) (.n 13 (.n 14 (.l 71) (.n 12 (.l 70) (.n 10 (.l 10) (.l 59)))) (.l 21))) (.l 17))) (.n 1 (.l 45) (.n 9 (.n 13 (.l 14) (.n 15 (.n 11 (.l 91) (.l 9)) (.l 21))) (.l 26))))))) (.n 5 (.n 7 (.n 12 (.n 13 (.l 64) (.n 8 (.n 6 (.n 11 (.l 68) (.n 10 (.l 101) (.n 14 (.l 39) (.n 1 (.l 57) (.n 9 (.l 70) (.l 75)))))) (.l 20)) (.n 10 (.l 5) (.n 1 (.l 57) (.n 6 (.n 11 (.l 68) (.n 9 (.l 46) (.l 75))) (.l 67)))))) (.n 9 (.n 14 (.l 79) (.n 8 (.n 13 (.l 29) (.l 94)) (.n 10 (.n 13 (.l 103) (.l 5)) (.l 31)))) (.n 10 (.l 33) (.n 8 (.n 14 (.l 39) (.n 11 (.n 13 (.l 104) (.l 11)) (.n 6 (.l 55) (.l 59)))) (.l 19))))) (.l 7)) (.n 7 (.n 11 (.l 8) (.n 10 (.l 101) (.n 1 (.n 9 (.n 15 (.l 9) (.n 6 (.n 8 (.l 16) (.l 30)) (.n 12 (.l 6) (.n 14 (.l 79) (.l 59))))) (.n 13 (.n 12 (.l 64) (.n 8 (.n 14 (.l 39) (.n 6 (.l 82) (.l 36))) (.l 19))) (.l 69))) (.l 34)))) (.n 6 (.n 8 (.n 15 (.n 9 (.n 11 (.n 13 (.n 12 (.l 64) (.n 14 (.l 71) (.l 104))) (.l 98)) (.l 9)) (.n 11 (.l 15) (.n 13 (.l 82) (.n 10 (.n 1 (.l 22) (.l 49)) (.l 69))))) (.l 16)) (.l 30)) (.n 1 (.l 45) (.n 9 (.n 11 (.n 8 (.n 12 (.l 20) (.n 10 (.l 74) (.n 13 (.n 14 (.l 39) (.l 36)) (.l 11)))) (.n 12 (.n 13 (.l 64) (.n 10 (.l 5) (.n 15 (.l 102) (.l 6)))) (.l 81))) (.n 15 (.l 9) (.n 10 (.n 8 (.l 49) (.n 13 (.n 12 (.l 64) (.l 10)) (.l 5))) (.n 12 (.l 6) (.n 14 (.n 8 (.l 39) (.l 81)) (.l 59)))))) (.l 26))))))) (.n 5 (.n 9 (.l 3) (.n 7 (.n 13 (.l 4) (.n 4 (.n 6 (.n 10 (.l 18) (.n 8 (.n 11 (.l 11) (.n 15 (.n 12 (.l 37) (.l 55)) (.l 24))) (.n 14 (.n 11 (.n 15 (.l 15) (.l 47)) (.n 12 (.n 1 (.l 57) (.l 75)) (.l 55))) (.l 78)))) (.l 17)) (.n 8 (.n 10 (.n 12 (.l 88) (.l 33)) (.n 11 (.l 11) (.n 14 (.l 39) (.n 12 (.l 42) (.n 6 (.l 55) (.l 59)))))) (.n 10 (.l 5) (.n 12 (.n 14 (.n 1 (.l 57) (.n 11 (.l 90) (.l 75))) (.l 42)) (.l 19)))))) (.n 4 (.n 6 (.n 10 (.l 18) (.n 8 (.l 27) (.n 11 (.n 15 (.l 15) (.n 14 (.l 47) (.l 78))) (.l 32)))) (.n 1 (.l 51) (.n 11 (.l 52) (.n 8 (.n 10 (.l 49) (.l 27)) (.l 32))))) (.l 7)))) (.n 7 (.n 11 (.l 8) (.n 10 (.l 101) (.n 1 (.n 9 (.n 15 (.l 9) (.n 6 (.n 8 (.n 4 (.n 13 (.l 82) (.l 24)) (.l 16)) (.l 46)) (.n 12 (.l 6) (.n 4 (.l 51) (.n 14 (.n 8 (.l 39) (.n 13 (.l 100) (.l 96))) (.l 59)))))) (.n 13 (.l 4) (.l 69))) (.l 34)))) (.n 9 (.n 12 (.n 13 (.n 4 (.l 14) (.n 11 (.n 1 (.l 72) (.n 15 (.l 87) (.n 14 (.n 6 (.n 8 (.l 16) (.n 10 (.l 66) (.l 100))) (.n 10 (.n 8 (.l 65) (.l 66)) (.l 6))) (.l 84)))) (.n 15 (.l 9) (.n 14 (.n 6 (.n 8 (.l 16) (.l 46)) (.n 10 (.n 1 (.l 45) (.l 113)) (.l 6))) (.l 70))))) (.l 61)) (.l 28)) (.n 1 (.n 6 (.n 11 (.n 15 (.l 15) (.n 10 (.l 35) (.n 14 (.n 4 (.l 47) (.n 8 (.l 16) (.n 12 (.l 72) (.l 19)))) (.l 56)))) (.n 8 (.n 4 (.l 38) (.n 15 (.n 10 (.l 22) (.n 14 (.l 39) (.n 13 (.l 82) (.l 69)))) (.l 16))) (.l 32))) (.l 45)) (.n 6 (.n 11 (.n 15 (.l 15) (.n 10 (.l 35) (.n 14 (.n 4 (.l 47) (.n 8 (.l 16) (.n 12 (.n 13 (.l 100) (.l 61)) (.l 19)))) (.l 56)))) (.n 8 (.n 4 (.l 38) (.l 92)) (.l 32))) (.l 26))))))) (.n 3 (.n 5 (.n 1 (.n 4 (.n 9 (.l 63) (.n 6 (.n 10 (.l 112) (.n 8 (.n 7 (.n 12 (.l 37) (.n 11 (.l 68) (.l 55))) (.l 27)) (.l 44))) (.n 7 (.l 17) (.n 8 (.n 11 (.n 12 (.l 20) (.l 76)) (.l 13)) (.n 15 (.l 25) (.n 10 (.n 11 (.l 35) (.n 14 (.l 43) (.l 85))) (.l 44))))))) (.n 6 (.n 10 (.l 22) (.n 8 (.n 7 (.n 14 (.l 39) (.n 12 (.l 57) (.n 11 (.l 68) (.l 55)))) (.l 27)) (.n 12 (.l 12) (.n 9 (.n 7 (.l 31) (.n 11 (.l 53) (.l 46))) (.l 19))))) (.n 8 (.n 11 (.n 12 (.l 20) (.l 76)) (.l 13)) (.n 10 (.n 13 (.n 14 (.l 43) (.l 36)) (.l 5)) (.n 7 (.l 67) (.l 62)))))) (.n 12 (.n 6 (.n 8 (.n 7 (.n 4 (.l 37) (.n 11 (.l 68) (.n 10 (.l 49) (.n 14 (.l 39) (.n 9 (.l 70) (.l 92)))))) (.n 10 (.n 11 (.l 52) (.l 49)) (.l 27))) (.l 12)) (.n 8 (.l 20) (.n 10 (.n 14 (.l 43) (.n 13 (.l 103) (.n 4 (.n 15 (.l 25) (.n 7 (.n 9 (.n 11 (.l 97) (.l 70)) (.l 17)) (.l 85))) (.l 5)))) (.n 15 (.n 4 (.l 25) (.n 7 (.l 67) (.l 62))) (.l 6))))) (.l 23))) (.l 2)) (.n 5 (.n 9 (.l 3) (.n 7 (.n 13 (.l 4) (.n 11 (.l 97) (.n 6 (.n 8 (.n 4 (.n 15 (.n 12 (.l 37) (.n 10 (.l 33) (.l 55))) (.l 24)) (.n 1 (.n 10 (.l 22) (.n 14 (.l 39) (.n 12 (.l 42) (.l 55)))) (.l 92))) (.n 12 (.l 12) (.n 10 (.l 33) (.l 55)))) (.n 8 (.l 13) (.n 4 (.l 17) (.n 10 (.l 5) (.n 12 (.n 15 (.n 14 (.n 1 (.l 57) (.l 92)) (.l 42)) (.l 6)) (.l 19)))))))) (.n 8 (.n 10 (.n 11 (.l 35) (.n 6 (.n 4 (.l 38) (.n 1 (.l 22) (.l 49))) (.l 13))) (.l 27)) (.n 11 (.n 10 (.l 35) (.n 1 (.n 6 (.n 12 (.l 12) (.n 15 (.l 15) (.n 4 (.n 14 (.l 47) (.l 78)) (.l 19)))) (.l 62)) (.l 52))) (.l 32))))) (.n 7 (.n 9 (.n 11 (.n 1 (.n 12 (.l 72) (.l 53)) (.n 10 (.n 15 (.l 41) (.n 12 (.n 6 (.n 8 (.n 4 (.l 37) (.l 16)) (.l 12)) (.l 95)) (.n 13 (.l 10) (.l 86)))) (.l 34))) (.n 15 (.l 9) (.n 6 (.n 8 (.n 4 (.n 13 (.n 12 (.l 37) (.n 10 (.l 10) (.n 1 (.l 89) (.l 34)))) (.l 24)) (.l 16)) (.l 46)) (.n 8 (.l 13) (.n 10 (.n 1 (.n 4 (.l 51) (.n 13 (.l 66) (.l 5))) (.l 113)) (.n 12 (.l 6) (.n 1 (.l 89) (.l 34)))))))) (.n 13 (.l 4) (.n 4 (.n 6 (.n 8 (.n 12 (.l 37) (.n 10 (.l 33) (.n 11 (.l 11) (.l 69)))) (.n 12 (.l 12) (.n 15 (.n 11 (.l 15) (.n 10 (.l 33) (.l 69))) (.l 21)))) (.l 17)) (.n 8 (.n 10 (.n 12 (.n 14 (.n 6 (.n 15 (.n 11 (.l 15) (.l 108)) (.l 16)) (.n 11 (.l 95) (.l 13))) (.l 42)) (.l 33)) (.n 11 (.l 11) (.l 69))) (.n 10 (.l 5) (.n 12 (.n 6 (.l 12) (.n 15 (.n 1 (.n 14 (.n 11 (.l 72) (.l 69)) (.l 42)) (.l 34)) (.l 6))) (.l 19))))))) (.n 9 (.n 12 (.n 11 (.n 1 (.l 72) (.n 6 (.n 8 (.n 4 (.n 13 (.l 14) (.n 10 (.l 80) (.l 11))) (.l 107)) (.l 12)) (.n 10 (.n 4 (.n 13 (.l 14) (.n 8 (.l 80) (.n 15 (.l 91) (.l 21)))) (.n 8 (.l 107) (.n 13 (.l 66) (.l 5)))) (.n 15 (.l 102) (.l 6))))) (.n 15 (.l 9) (.n 14 (.n 6 (.n 8 (.n 4 (.n 13 (.l 14) (.l 24)) (.l 16)) (.l 12)) (.n 10 (.n 8 (.l 13) (.n 1 (.n 4 (.l 51) (.n 13 (.l 66) (.l 5))) (.l 113))) (.l 6))) (.l 70)))) (.l 28)) (.n 1 (.n 8 (.n 6 (.n 11 (.n 15 (.l 15) (.n 4 (.l 99) (.l 16))) (.n 4 (.l 38) (.n 15 (.n 10 (.l 22) (.n 14 (.l 39) (.n 13 (.n 12 (.l 108) (.l 89)) (.l 69)))) (.l 16)))) (.n 11 (.n 10 (.l 35) (.n 13 (.n 4 (.l 51) (.n 14 (.l 39) (.l 56))) (.l 11))) (.l 13))) (.n 11 (.n 10 (.l 35) (.n 14 (.n 6 (.n 12 (.l 12) (.l 89)) (.l 62)) (.l 56))) (.l 32))) (.n 6 (.n 8 (.n 11 (.n 15 (.l 15) (.n 4 (.n 10 (.l 35) (.n 13 (.n 14 (.l 47) (.l 56)) (.l 11))) (.l 16))) (.n 4 (.l 38) (.l 92))) (.n 12 (.l 12) (.n 11 (.n 15 (.l 15) (.n 10 (.l 35) (.n 4 (.n 13 (.n 14 (.l 47) (.l 56)) (.l 21)) (.l 19)))) (.l 32)))) (.l 26)))))))) (.n 6 (.n 10 (.n 1 (.n 4 (.n 2 (.n 5 (.l 18) (.n 7 (.n 11 (.l 8) (.n 9 (.n 15 (.l 9) (.n 8 (.n 13 (.l 82) (.l 24)) (.l 46))) (.n 12 (.n 8 (.l 37) (.n 3 (.l 30) (.n 13 (.l 4) (.l 61)))) (.l 33)))) (.n 11 (.n 9 (.n 13 (.l 14) (.n 8 (.n 14 (.l 58) (.n 15 (.n 12 (.l 80) (.n 3 (.l 76) (.l 28))) (.l 60))) (.n 15 (.n 3 (.l 30) (.n 12 (.l 61) (.l 28))) (.l 21)))) (.n 15 (.l 15) (.n 14 (.l 47) (.l 56)))) (.l 77)))) (.n 8 (.n 7 (.n 12 (.l 37) (.n 9 (.n 11 (.l 53) (.n 14 (.l 58) (.n 13 (.n 15 (.n 5 (.l 29) (.l 9)) (.l 10)) (.l 94)))) (.l 33))) (.n 9 (.n 13 (.l 14) (.n 14 (.l 58) (.n 15 (.n 12 (.l 80) (.n 3 (.n 11 (.l 53) (.n 5 (.l 63) (.l 9))) (.l 28))) (.l 60)))) (.n 11 (.n 15 (.l 15) (.l 99)) (.l 38)))) (.n 12 (.l 12) (.n 13 (.n 15 (.n 7 (.n 9 (.n 11 (.l 41) (.l 46)) (.l 33)) (.n 9 (.l 14) (.n 11 (.l 15) (.n 3 (.n 5 (.l 83) (.l 30)) (.l 32))))) (.l 10)) (.n 5 (.n 14 (.l 43) (.n 7 (.n 9 (.n 11 (.l 53) (.l 46)) (.l 33)) (.n 3 (.n 9 (.l 63) (.n 15 (.l 83) (.l 85))) (.n 9 (.l 28) (.n 11 (.l 86) (.l 32)))))) (.n 15 (.n 3 (.l 30) (.n 11 (.l 86) (.n 9 (.l 9) (.n 7 (.l 33) (.l 32))))) (.l 21))))))) (.l 22)) (.n 4 (.n 2 (.n 5 (.l 18) (.n 7 (.n 11 (.l 8) (.n 9 (.n 15 (.l 9) (.n 8 (.n 13 (.l 82) (.l 24)) (.l 46))) (.n 12 (.l 75) (.l 33)))) (.n 12 (.n 11 (.n 9 (.n 13 (.l 14) (.n 3 (.n 8 (.l 80) (.l 30)) (.l 61))) (.n 15 (.l 15) (.n 14 (.l 47) (.l 56)))) (.l 77)) (.l 74)))) (.n 8 (.n 7 (.n 12 (.l 37) (.n 9 (.n 14 (.l 58) (.n 13 (.n 15 (.n 5 (.l 29) (.n 11 (.l 41) (.l 9))) (.l 10)) (.l 94))) (.l 33))) (.n 9 (.n 13 (.l 14) (.n 14 (.l 58) (.n 15 (.n 12 (.l 80) (.n 3 (.n 5 (.l 23) (.l 74)) (.l 28))) (.l 60)))) (.n 11 (.n 15 (.l 15) (.n 14 (.l 47) (.n 5 (.l 52) (.l 56)))) (.l 38)))) (.n 12 (.l 12) (.n 13 (.n 15 (.n 7 (.n 9 (.n 11 (.l 41) (.l 46)) (.l 33)) (.n 9 (.l 14) (.n 11 (.l 15) (.n 3 (.n 5 (.l 23) (.l 30)) (.l 32))))) (.l 10)) (.n 5 (.n 3 (.l 23) (.n 14 (.l 43) (.n 11 (.l 86) (.n 9 (.l 46) (.n 7 (.l 33) (.l 32)))))) (.n 15 (.n 3 (.l 30) (.n 7 (.n 9 (.n 11 (.l 41) (.l 9)) (.l 33)) (.l 74))) (.l 21))))))) (.n 9 (.n 8 (.n 14 (.l 58) (.n 5 (.n 3 (.n 13 (.l 103) (.n 15 (.n 2 (.n 7 (.n 11 (.l 41) (.n 12 (.l 70) (.l 94))) (.l 7)) (.n 12 (.n 11 (.n 7 (.l 41) (.l 52)) (.l 70)) (.l 23))) (.l 60))) (.l 106)) (.n 15 (.n 11 (.l 114) (.l 9)) (.l 16)))) (.n 13 (.n 11 (.n 5 (.n 14 (.l 43) (.n 7 (.n 15 (.l 41) (.l 84)) (.l 52))) (.l 114)) (.l 46)) (.l 5))) (.l 50)))) (.n 15 (.l 0) (.n 4 (.n 11 (.n 14 (.l 47) (.n 8 (.n 13 (.n 1 (.l 99) (.n 7 (.n 5 (.n 9 (.l 29) (.n 3 (.l 68) (.l 4))) (.l 34)) (.n 9 (.l 14) (.n 5 (.l 27) (.l 56))))) (.l 11)) (.n 1 (.l 40) (.n 2 (.n 5 (.n 7 (.n 3 (.l 68) (.l 78)) (.l 52)) (.n 7 (.l 8) (.n 13 (.n 9 (.l 14) (.l 56)) (.l 21)))) (.n 12 (.l 12) (.n 5 (.n 3 (.l 23) (.l 78)) (.n 13 (.n 3 (.l 30) (.n 7 (.l 34) (.n 9 (.l 14) (.l 56)))) (.l 21)))))))) (.n 8 (.n 13 (.n 2 (.l 82) (.n 7 (.n 12 (.l 37) (.n 5 (.l 55) (.n 1 (.l 89) (.l 34)))) (.n 9 (.l 14) (.l 38)))) (.l 24)) (.n 9 (.l 46) (.n 2 (.n 5 (.n 3 (.l 44) (.n 7 (.n 13 (.l 4) (.n 12 (.n 1 (.l 57) (.l 75)) (.l 55))) (.l 32))) (.n 13 (.n 3 (.l 30) (.n 7 (.l 4) (.l 32))) (.l 21))) (.n 12 (.l 12) (.n 5 (.n 3 (.l 44) (.n 7 (.l 55) (.l 32))) (.n 13 (.n 3 (.l 30) (.n 7 (.l 4) (.l 32))) (.l 21)))))))) (.n 9 (.n 5 (.n 2 (.n 7 (.n 8 (.n 13 (.l 29) (.n 11 (.l 11) (.n 14 (.l 39) (.n 12 (.l 70) (.l 55))))) (.n 12 (.n 11 (.n 1 (.l 40) (.n 3 (.l 68) (.n 14 (.l 90) (.l 78)))) (.l 46)) (.l 31))) (.l 7)) (.n 8 (.n 7 (.n 13 (.l 29) (.n 11 (.l 11) (.n 14 (.l 39) (.n 12 (.l 70) (.l 55))))) (.l 27)) (.n 12 (.l 12) (.n 7 (.l 31) (.n 3 (.n 1 (.l 109) (.l 23)) (.l 28)))))) (.n 8 (.l 16) (.n 3 (.l 30) (.n 11 (.n 1 (.l 40) (.n 7 (.l 34) (.n 12 (.n 2 (.n 13 (.l 100) (.l 61)) (.l 12)) (.l 28)))) (.l 46))))) (.l 50))))) (.n 4 (.n 10 (.l 1) (.n 12 (.n 15 (.n 7 (.n 9 (.n 11 (.l 91) (.n 5 (.n 8 (.n 2 (.n 3 (.l 20) (.n 13 (.l 29) (.l 96))) (.l 13)) (.l 25)) (.l 9))) (.l 17)) (.n 9 (.n 13 (.l 14) (.n 11 (.l 91) (.n 5 (.n 8 (.l 27) (.l 25)) (.l 9)))) (.n 5 (.l 83) (.n 1 (.n 3 (.n 8 (.l 20) (.n 11 (.l 40) (.n 2 (.l 77) (.l 62)))) (.l 51)) (.l 26))))) (.l 6)) (.n 7 (.n 9 (.n 5 (.n 8 (.n 13 (.l 29) (.n 11 (.l 11) (.n 2 (.n 14 (.n 3 (.l 79) (.l 96)) (.l 59)) (.l 13)))) (.l 31)) (.n 1 (.n 3 (.n 14 (.l 79) (.n 11 (.n 2 (.l 8) (.l 53)) (.l 59))) (.l 51)) (.l 34))) (.l 17)) (.n 9 (.n 13 (.l 14) (.n 3 (.n 8 (.n 11 (.l 11) (.n 2 (.n 5 (.l 27) (.l 77)) (.l 13))) (.n 2 (.n 1 (.n 11 (.l 40) (.n 14 (.n 5 (.l 63) (.l 77)) (.l 59))) (.l 81)) (.l 62))) (.l 28))) (.n 1 (.n 3 (.n 5 (.n 8 (.l 27) (.l 44)) (.n 2 (.n 11 (.n 8 (.l 76) (.l 40)) (.l 77)) (.l 89))) (.l 51)) (.n 5 (.n 8 (.l 27) (.n 15 (.l 25) (.n 3 (.l 44) (.n 11 (.l 52) (.l 32))))) (.l 26))))))) (.n 9 (.n 11 (.n 5 (.n 2 (.n 7 (.n 8 (.n 13 (.l 29) (.n 10 (.n 15 (.l 41) (.n 14 (.n 3 (.n 12 (.l 20) (.l 79)) (.l 106)) (.l 60))) (.l 11))) (.n 1 (.l 109) (.n 10 (.n 13 (.n 15 (.l 41) (.n 12 (.n 14 (.l 43) (.l 84)) (.l 10))) (.l 5)) (.n 12 (.n 15 (.n 3 (.l 67) (.n 14 (.l 90) (.l 78))) (.l 6)) (.l 31))))) (.l 7)) (.n 1 (.n 12 (.n 8 (.n 3 (.l 20) (.n 10 (.l 106) (.n 15 (.n 13 (.n 7 (.l 29) (.l 27)) (.l 11)) (.l 6)))) (.l 109)) (.l 53)) (.n 7 (.n 3 (.n 12 (.n 8 (.l 20) (.n 10 (.n 13 (.n 14 (.l 43) (.l 36)) (.l 5)) (.l 67))) (.l 23)) (.n 8 (.n 13 (.l 29) (.n 10 (.l 106) (.l 11))) (.n 10 (.n 13 (.n 15 (.l 41) (.n 12 (.n 14 (.l 43) (.l 84)) (.l 10))) (.l 5)) (.n 12 (.n 15 (.n 14 (.l 90) (.l 78)) (.l 6)) (.l 31))))) (.l 52)))) (.n 8 (.n 2 (.n 7 (.l 8) (.n 13 (.n 3 (.n 12 (.l 20) (.n 14 (.l 71) (.l 36))) (.n 12 (.l 65) (.l 28))) (.l 98))) (.n 10 (.n 3 (.n 12 (.l 20) (.n 1 (.l 53) (.n 7 (.n 15 (.l 41) (.n 13 (.l 10) (.n 14 (.l 79) (.l 60)))) (.l 74)))) (.n 7 (.n 15 (.l 41) (.n 12 (.l 95) (.n 13 (.l 10) (.l 86)))) (.n 12 (.l 107) (.l 28)))) (.n 13 (.n 14 (.l 39) (.n 3 (.l 36) (.n 15 (.n 1 (.n 12 (.n 7 (.l 110) (.l 65)) (.l 53)) (.l 87)) (.l 84)))) (.l 11)))) (.l 54))) (.l 48)) (.n 5 (.n 15 (.l 83) (.n 10 (.n 8 (.n 2 (.n 7 (.n 12 (.n 3 (.l 20) (.n 13 (.l 4) (.l 88))) (.l 33)) (.l 7)) (.n 11 (.n 12 (.n 3 (.l 20) (.n 14 (.l 73) (.n 13 (.l 84) (.l 42)))) (.n 13 (.l 10) (.n 7 (.l 33) (.n 1 (.n 3 (.l 76) (.l 86)) (.l 52))))) (.l 13))) (.n 13 (.n 12 (.n 14 (.l 43) (.n 3 (.l 36) (.n 7 (.l 4) (.n 2 (.l 7) (.n 11 (.l 84) (.l 32)))))) (.l 10)) (.l 5))) (.n 12 (.l 6) (.n 8 (.n 7 (.n 14 (.l 39) (.n 11 (.n 13 (.l 84) (.l 11)) (.l 59))) (.l 27)) (.l 19))))) (.n 8 (.n 2 (.n 7 (.n 11 (.l 8) (.n 3 (.n 12 (.l 20) (.n 10 (.l 33) (.n 1 (.n 14 (.l 39) (.l 59)) (.l 34)))) (.n 13 (.l 4) (.l 96)))) (.n 1 (.n 11 (.n 14 (.n 10 (.l 105) (.l 39)) (.l 56)) (.l 77)) (.l 26))) (.n 11 (.n 14 (.n 10 (.l 105) (.l 39)) (.l 56)) (.l 13))) (.l 54))))))

end PK

-- ===== DataTri =====
namespace PK

def triI : List (List ℕ) := [[0, 1], [1, 1], [2, 1], [1, 0, 1], [2, 1, 1], [2, 2, 1], [1, 0, 2, 1], [1, 1, 2, 1], [1, 2, 0, 1], [1, 2, 1, 1], [2, 0, 1, 1], [2, 1, 1, 1], [2, 2, 0, 1], [2, 2, 2, 1]]

def triRaw : List (ℕ × ℕ × ℕ × List (List ℕ)) := [
  (3, 33, 106, [[2, 1, 8], [2, 0, 3], [1, 4, 4], [2, 1, 6], [1, 0], [1, 3, 3], [2, 1, 1, 3], [1, 0, 0, 0], [1, 5, 5]]),
  (6, 33, 103, [[2, 2, 2, 3], [2, 0, 0, 0], [1, 4, 4], [2, 2, 10], [2, 0], [1, 3, 3], [2, 2, 12], [1, 0, 3], [1, 5, 5]]),
  (10, 33, 90, [[2, 1, 2, 2, 2], [2, 13], [1, 4, 4], [2, 1, 2, 3], [1, 3], [1, 3, 3], [2, 2, 1, 1, 1], [1, 9], [1, 5, 5]]),
  (83, 10, 33, [[1, 4, 4], [1, 3, 3], [1, 5, 5], [1, 2, 1, 1, 1], [1, 1, 2, 3], [1, 1, 2, 2, 2], [1, 0, 7], [1, 0, 0, 3], [1, 0, 11]]),
  (4, 33, 105, [[2, 2, 7], [2, 1, 5], [1, 4, 4], [2, 2, 2, 5], [1, 1], [1, 3, 3], [2, 2, 8], [1, 1, 1, 1], [1, 5, 5]]),
  (8, 33, 104, [[2, 0, 9], [2, 1, 1, 1], [1, 4, 4], [2, 0, 12], [2, 1], [1, 3, 3], [2, 0, 0, 5], [1, 1, 5], [1, 5, 5]]),
  (17, 33, 95, [[2, 0, 2, 5], [2, 6], [1, 4, 4], [2, 0, 2, 2, 2], [1, 5], [1, 3, 3], [2, 2, 0, 0, 0], [1, 11], [1, 5, 5]]),
  (87, 17, 33, [[1, 4, 4], [1, 3, 3], [1, 5, 5], [1, 2, 0, 0, 0], [1, 0, 2, 2, 2], [1, 0, 2, 5], [1, 1, 10], [1, 1, 13], [1, 1, 1, 5]]),
  (5, 33, 107, [[2, 0, 0, 4], [2, 2, 4], [1, 4, 4], [2, 0, 8], [1, 2], [1, 3, 3], [2, 0, 13], [1, 2, 2, 2], [1, 5, 5]]),
  (7, 33, 102, [[2, 1, 12], [2, 2, 2, 2], [1, 4, 4], [2, 1, 1, 4], [2, 2], [1, 3, 3], [2, 1, 11], [1, 2, 4], [1, 5, 5]]),
  (14, 33, 98, [[2, 1, 0, 0, 0], [2, 7], [1, 4, 4], [2, 0, 1, 1, 1], [1, 4], [1, 3, 3], [2, 0, 1, 4], [1, 10], [1, 5, 5]]),
  (84, 14, 33, [[1, 4, 4], [1, 3, 3], [1, 5, 5], [1, 0, 1, 4], [1, 0, 1, 1, 1], [1, 1, 0, 0, 0], [1, 2, 2, 4], [1, 2, 9], [1, 2, 6]]),
  (1, 11, 27, [[2, 2, 5], [2, 3], [1, 1, 4], [2, 2, 2, 2], [1], [1, 1, 1, 1], [2, 2, 0, 0], [1, 0, 0], [1, 1, 0, 0]]),
  (1, 12, 29, [[2, 1, 3], [2, 4], [1, 0, 5], [2, 1, 1, 1], [1], [1, 0, 0, 0], [2, 1, 2, 2], [1, 2, 2], [1, 0, 2, 2]]),
  (1, 15, 28, [[2, 0, 4], [2, 5], [1, 2, 3], [2, 0, 0, 0], [1], [1, 2, 2, 2], [2, 0, 1, 1], [1, 1, 1], [1, 2, 1, 1]]),
  (9, 3, 99, [[2, 0, 2, 4], [1, 0, 2], [1, 0, 2, 2, 2], [2, 0, 0, 3], [1, 0, 0], [1, 0, 0, 0, 0], [2, 0, 1, 5], [1, 0, 1], [1, 0, 1, 1, 1]]),
  (1, 3, 9, [[2, 4], [2, 2], [1, 1, 1], [2, 1, 2], [1], [1, 3], [2, 5], [1, 1], [1, 2, 2]]),
  (1, 4, 11, [[2, 4], [2, 0], [1, 5], [2, 3], [1], [1, 0, 0], [2, 0, 2], [1, 2], [1, 2, 2]]),
  (1, 5, 11, [[2, 0, 1], [2, 1], [1, 1, 1], [2, 3], [1], [1, 0, 0], [2, 5], [1, 0], [1, 4]]),
  (9, 1, 3, [[1, 5], [1, 1, 2], [1, 4], [1, 0, 2], [1, 0, 0], [1, 0, 1], [1, 1, 1], [1, 3], [1, 2, 2]]),
  (20, 33, 83, [[2, 0, 11], [2, 9], [1, 4, 4], [2, 0, 0, 3], [2, 3], [1, 3, 3], [2, 0, 7], [1, 13], [1, 5, 5]]),
  (100, 3, 27, [[1, 1, 1, 3], [1, 2, 10], [1, 5, 5], [1, 2, 12], [1, 3, 3], [1, 1, 8], [1, 4, 4], [1, 1, 6], [1, 2, 2, 3]]),
  (22, 33, 87, [[2, 1, 1, 5], [2, 11], [1, 4, 4], [2, 1, 13], [2, 5], [1, 3, 3], [2, 1, 10], [1, 6], [1, 5, 5]]),
  (100, 4, 28, [[1, 2, 8], [1, 0, 12], [1, 5, 5], [1, 0, 0, 5], [1, 3, 3], [1, 2, 7], [1, 4, 4], [1, 2, 2, 5], [1, 0, 9]]),
  (25, 33, 84, [[2, 2, 6], [2, 10], [1, 4, 4], [2, 2, 9], [2, 4], [1, 3, 3], [2, 2, 2, 4], [1, 7], [1, 5, 5]]),
  (100, 5, 29, [[1, 0, 13], [1, 1, 1, 4], [1, 5, 5], [1, 1, 11], [1, 3, 3], [1, 0, 0, 4], [1, 4, 4], [1, 0, 8], [1, 1, 12]]),
  (9, 93, 993, [[2, 0, 4, 8], [2, 0, 1, 1, 1], [1, 2, 0, 0, 7], [2, 0, 1, 4, 5], [1, 0, 0], [1, 0, 2, 2, 8], [2, 0, 0, 0, 0, 4], [1, 0, 8], [1, 0, 1, 2, 9]]),
  (9, 122, 275, [[2, 1, 1, 6], [2, 3, 4], [1, 2, 0, 0, 0, 0], [2, 4, 6], [1, 0, 0], [1, 1, 2, 8], [2, 0, 0, 6], [1, 1, 12], [1, 2, 2, 2, 4]]),
  (9, 152, 274, [[2, 1, 0, 0, 0, 0], [2, 3, 5], [1, 2, 2, 10], [2, 1, 2, 12], [1, 0, 0], [1, 5, 10], [2, 1, 1, 1, 5], [1, 2, 8], [1, 0, 0, 10]]),
  (10, 129, 311, [[2, 3, 9], [2, 2, 6], [1, 1, 1, 0, 0, 0], [2, 1, 1, 9], [1, 3], [1, 0, 2, 10], [2, 2, 2, 9], [1, 1, 1, 1, 1], [1, 0, 3, 4]]),
  (10, 159, 319, [[2, 2, 2, 0, 0, 0], [2, 1, 10], [1, 3, 13], [2, 0, 1, 6], [1, 3], [1, 2, 2, 13], [2, 0, 3, 5], [1, 2, 2, 2, 2], [1, 1, 1, 13]]),
  (13, 95, 312, [[2, 5, 13], [2, 4, 5], [1, 1, 1, 1, 5], [2, 2, 2, 13], [1, 2, 2], [1, 1, 2, 2, 2, 2], [2, 0, 0, 13], [1, 0, 12], [1, 0, 1, 8]]),
  (13, 148, 975, [[2, 0, 2, 3, 5], [2, 2, 0, 0, 0], [1, 0, 1, 2, 10], [2, 2, 2, 2, 2, 5], [1, 2, 2], [1, 1, 2, 2, 6], [2, 2, 5, 8], [1, 2, 8], [1, 2, 1, 1, 8]]),
  (16, 98, 321, [[2, 2, 2, 2, 4], [2, 4, 5], [1, 4, 9], [2, 2, 1, 1, 1, 1], [1, 1, 1], [1, 1, 1, 9], [2, 0, 2, 12], [1, 0, 8], [1, 0, 0, 9]]),
  (16, 120, 1016, [[2, 1, 1, 1, 1, 3], [2, 1, 2, 2, 2], [1, 1, 0, 0, 8], [2, 1, 3, 8], [1, 1, 1], [1, 0, 1, 2, 11], [2, 1, 2, 3, 4], [1, 1, 8], [1, 0, 1, 1, 13]]),
  (95, 260, 883, [[2, 1, 4, 13], [2, 0, 1, 9], [1, 2, 2, 1, 1, 1, 1], [2, 1, 1, 3, 4], [1, 1, 13], [1, 0, 1, 2, 2, 2, 2], [2, 1, 0, 0, 0, 4], [1, 1, 1, 7], [1, 1, 2, 2, 13]]),
  (98, 268, 856, [[2, 2, 0, 0, 0, 5], [2, 2, 2, 11], [1, 2, 1, 1, 9], [2, 2, 2, 3, 5], [1, 2, 9], [1, 0, 2, 1, 1, 1, 1], [2, 2, 5, 9], [1, 0, 2, 13], [1, 1, 1, 2, 2, 2, 2]]),
  (14, 106, 259, [[2, 0, 0, 10], [2, 1, 13], [1, 2, 4, 5], [2, 1, 1, 10], [1, 4], [1, 0, 0, 2, 2, 2], [2, 4, 10], [1, 0, 0, 0, 0], [1, 1, 2, 11]]),
  (103, 360, 863, [[2, 1, 1, 1, 1, 3], [2, 1, 1, 11], [1, 1, 1, 0, 0, 0, 0], [2, 1, 3, 6], [1, 1, 6], [1, 1, 0, 0, 6], [2, 1, 2, 3, 5], [1, 1, 2, 13], [1, 1, 0, 0, 2, 2, 2]]),
  (9, 96, 1239, [[2, 0, 5, 12], [2, 0, 2, 2, 2], [1, 1, 0, 0, 11], [2, 0, 2, 4, 5], [1, 0, 0], [1, 0, 1, 1, 12], [2, 0, 0, 0, 0, 5], [1, 0, 12], [1, 0, 1, 2, 13]]),
  (13, 123, 283, [[2, 0, 1, 12], [2, 3, 4], [1, 2, 2, 11], [2, 0, 0, 0, 3], [1, 2, 2], [1, 1, 1, 11], [2, 0, 2, 2, 2, 2], [1, 1, 8], [1, 3, 11]]),
  (13, 150, 1283, [[2, 2, 2, 2, 2, 3], [2, 2, 1, 1, 1], [1, 2, 0, 0, 12], [2, 2, 3, 12], [1, 2, 2], [1, 0, 1, 2, 7], [2, 1, 2, 3, 5], [1, 2, 12], [1, 0, 2, 2, 9]]),
  (14, 128, 321, [[2, 0, 2, 13], [2, 0, 11], [1, 0, 0, 7], [2, 2, 3, 4], [1, 4], [1, 4, 7], [2, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1], [1, 1, 1, 7]]),
  (16, 124, 1221, [[2, 0, 1, 3, 4], [2, 1, 0, 0, 0], [1, 0, 1, 2, 6], [2, 1, 1, 1, 1, 4], [1, 1, 1], [1, 2, 1, 1, 10], [2, 1, 4, 12], [1, 1, 12], [1, 1, 2, 2, 12]]),
  (16, 147, 293, [[2, 1, 1, 7], [2, 3, 5], [1, 0, 2, 8], [2, 2, 2, 7], [1, 1, 1], [1, 0, 0, 0, 3], [2, 3, 7], [1, 2, 12], [1, 0, 1, 1, 1, 1]]),
  (17, 103, 269, [[2, 1, 4, 5], [2, 2, 9], [1, 0, 0, 6], [2, 0, 0, 1, 1, 1], [1, 5], [1, 2, 2, 6], [2, 1, 2, 7], [1, 0, 0, 0, 0], [1, 5, 6]]),
  (17, 155, 312, [[2, 0, 0, 11], [2, 0, 7], [1, 0, 1, 9], [2, 5, 11], [1, 5], [1, 1, 3, 5], [2, 2, 2, 11], [1, 2, 2, 2, 2], [1, 2, 2, 1, 1, 1]]),
  (106, 450, 887, [[2, 1, 2, 3, 4], [2, 1, 2, 9], [1, 2, 0, 0, 1, 1, 1], [2, 2, 3, 10], [1, 2, 10], [1, 2, 0, 0, 10], [2, 2, 2, 2, 2, 3], [1, 2, 2, 7], [1, 2, 2, 0, 0, 0, 0]]),
  (123, 438, 861, [[2, 0, 1, 1, 1, 4], [2, 0, 0, 10], [1, 0, 2, 2, 11], [2, 0, 0, 4, 5], [1, 0, 11], [1, 0, 1, 2, 2, 2, 2], [2, 0, 4, 11], [1, 0, 1, 6], [1, 2, 2, 0, 0, 0, 0]]),
  (128, 268, 858, [[2, 2, 2, 2, 2, 5], [2, 2, 2, 10], [1, 2, 2, 1, 1, 1, 1], [2, 2, 5, 7], [1, 2, 7], [1, 2, 1, 1, 7], [2, 0, 2, 4, 5], [1, 0, 2, 6], [1, 2, 1, 1, 0, 0, 0]]),
  (35, 107, 1277, [[2, 5, 3, 3], [2, 0, 0, 5], [1, 4, 5, 5], [2, 0, 0, 0, 6], [1, 12], [1, 3, 4, 4], [2, 2, 2, 2, 13], [1, 2, 2, 3], [1, 0, 0, 2, 2, 4]]),
  (35, 130, 1277, [[2, 1, 1, 1, 7], [2, 1, 1, 4], [1, 0, 0, 1, 1, 3], [2, 0, 0, 0, 6], [1, 12], [1, 3, 4, 4], [2, 4, 5, 5], [1, 0, 0, 5], [1, 5, 3, 3]]),
  (35, 153, 1242, [[2, 1, 1, 1, 7], [2, 2, 2, 3], [1, 4, 5, 5], [2, 3, 4, 4], [1, 12], [1, 1, 1, 2, 2, 5], [2, 2, 2, 2, 13], [1, 1, 1, 4], [1, 5, 3, 3]]),
  (19, 41, 412, [[2, 5, 8], [2, 7], [1, 0, 4, 4], [2, 0, 2, 1, 1, 1], [2, 1, 2], [1, 1, 2, 7], [2, 3, 7], [1, 0, 3], [1, 3, 6]]),
  (21, 38, 333, [[2, 4, 8], [2, 13], [1, 1, 3, 3], [2, 0, 1, 2, 2, 2], [2, 0, 2], [1, 0, 2, 13], [2, 5, 13], [1, 1, 5], [1, 5, 7]]),
  (24, 43, 247, [[2, 4, 6], [2, 6], [1, 0, 1, 6], [2, 3, 8], [2, 0, 1], [1, 4, 13], [2, 1, 2, 0, 0, 0], [1, 2, 4], [1, 2, 5, 5]]),
  (84, 49, 423, [[2, 4, 12], [1, 2, 2, 4], [1, 4, 7], [2, 0, 1, 2, 2, 2], [1, 0, 1, 1, 1], [1, 0, 1, 7], [2, 3, 11], [1, 5, 5], [1, 2, 2, 7]]),
  (1, 106, 246, [[2, 0, 0, 10], [2, 0, 12], [1, 0, 2, 1, 1, 1], [2, 1, 1, 10], [1], [1, 2, 2, 6], [2, 4, 10], [1, 1, 1, 4], [1, 2, 4, 4]]),
  (1, 129, 302, [[2, 3, 9], [2, 1, 12], [1, 0, 0, 7], [2, 1, 1, 9], [1], [1, 0, 3, 3], [2, 2, 2, 9], [1, 2, 2, 3], [1, 0, 1, 2, 2, 2]]),
  (1, 155, 299, [[2, 0, 0, 11], [2, 2, 12], [1, 1, 5, 5], [2, 5, 11], [1], [1, 1, 2, 0, 0, 0], [2, 2, 2, 11], [1, 0, 0, 5], [1, 1, 1, 13]]),
  (33, 105, 786, [[2, 0, 2, 2, 7], [2, 0, 0, 5], [1, 0, 1, 1, 9], [2, 0, 5, 9], [1, 0, 1, 2], [1, 0, 0, 0, 0, 0, 0], [2, 1, 0, 0, 6], [1, 0, 9], [1, 0, 2, 5, 5]]),
  (36, 357, 945, [[2, 0, 5, 6], [2, 0, 1, 2, 2, 2], [1, 0, 4, 11], [2, 0, 0, 2, 2, 5], [1, 1, 0, 0], [1, 0, 0, 3, 3], [2, 0, 5, 12], [1, 0, 1, 12], [1, 0, 2, 2, 12]]),
  (44, 260, 899, [[2, 1, 4, 7], [2, 1, 2, 0, 0, 0], [1, 1, 3, 10], [2, 0, 0, 1, 1, 4], [1, 2, 1, 1], [1, 1, 1, 5, 5], [2, 1, 4, 12], [1, 1, 2, 12], [1, 1, 0, 0, 12]]),
  (39, 450, 922, [[2, 2, 3, 13], [2, 0, 2, 1, 1, 1], [1, 2, 5, 9], [2, 1, 1, 2, 2, 3], [1, 0, 2, 2], [1, 2, 2, 4, 4], [2, 2, 3, 12], [1, 0, 2, 12], [1, 2, 1, 1, 12]]),
  (90, 53, 332, [[2, 5, 10], [1, 4, 4], [1, 0, 0, 13], [2, 3, 12], [1, 0, 0, 3], [1, 3, 13], [2, 1, 2, 0, 0, 0], [1, 1, 2, 2, 2], [1, 1, 2, 13]]),
  (33, 131, 760, [[2, 1, 0, 0, 13], [2, 1, 1, 4], [1, 1, 2, 2, 11], [2, 1, 4, 11], [1, 0, 1, 2], [1, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 7], [1, 1, 11], [1, 0, 1, 4, 4]]),
  (65, 152, 302, [[2, 1, 2, 2, 5], [2, 0, 2, 2, 2], [1, 2, 2, 10], [2, 0, 1, 7], [2, 6], [1, 5, 10], [2, 1, 1, 1, 1, 1], [1, 5, 5], [1, 0, 0, 10]]),
  (67, 123, 310, [[2, 0, 2, 6], [2, 2, 1, 1, 1], [1, 2, 2, 11], [2, 0, 0, 0, 0, 0], [2, 13], [1, 1, 1, 11], [2, 0, 1, 1, 3], [1, 3, 3], [1, 3, 11]]),
  (71, 98, 269, [[2, 2, 2, 2, 2, 2], [2, 1, 0, 0, 0], [1, 4, 9], [2, 2, 0, 0, 4], [2, 7], [1, 1, 1, 9], [2, 1, 2, 13], [1, 4, 4], [1, 0, 0, 9]]),
  (100, 46, 250, [[2, 5, 12], [1, 2, 0, 0, 0], [1, 1, 1, 6], [2, 0, 2, 1, 1, 1], [1, 3, 3], [1, 5, 6], [2, 4, 9], [1, 1, 1, 5], [1, 0, 2, 6]]),
  (33, 154, 733, [[2, 2, 1, 1, 6], [2, 2, 2, 3], [1, 2, 0, 0, 10], [2, 2, 3, 10], [1, 0, 1, 2], [1, 2, 2, 2, 2, 2, 2], [2, 0, 2, 2, 13], [1, 2, 10], [1, 1, 2, 3, 3]]),
  (102, 246, 906, [[2, 0, 4, 8], [2, 0, 0, 6], [1, 0, 1, 1, 12], [2, 0, 1, 4, 4], [1, 0, 8], [1, 0, 0, 0, 0, 0, 0], [2, 0, 0, 2, 2, 4], [1, 0, 1, 2, 2, 2], [1, 0, 2, 2, 8]]),
  (127, 443, 927, [[2, 1, 3, 8], [2, 1, 1, 7], [1, 1, 2, 2, 12], [2, 1, 2, 3, 3], [1, 1, 8], [1, 1, 1, 1, 1, 1, 1], [2, 0, 0, 1, 1, 3], [1, 1, 2, 0, 0, 0], [1, 1, 0, 0, 8]]),
  (161, 370, 959, [[2, 2, 5, 8], [2, 2, 2, 13], [1, 2, 0, 0, 12], [2, 0, 2, 5, 5], [1, 2, 8], [1, 2, 2, 2, 2, 2, 2], [2, 1, 1, 2, 2, 5], [1, 0, 2, 1, 1, 1], [1, 2, 1, 1, 8]]),
  (81, 31, 269, [[2, 2, 0, 0, 3], [1, 3, 5], [1, 1, 3, 3], [2, 1, 2, 7], [1, 0, 0, 0, 0], [1, 5, 6], [2, 2, 2, 2, 5], [1, 1, 1, 1, 1], [1, 0, 0, 11]]),
  (81, 32, 341, [[2, 1, 1, 1, 3], [1, 2, 2, 2, 2], [1, 0, 4, 4], [2, 1, 2, 2, 4], [1, 0, 0, 0, 0], [1, 3, 13], [2, 0, 1, 6], [1, 3, 4], [1, 2, 2, 9]]),
  (82, 30, 409, [[2, 0, 1, 1, 5], [1, 2, 2, 2, 2], [1, 4, 7], [2, 0, 2, 13], [1, 4, 5], [1, 1, 1, 10], [2, 0, 0, 0, 4], [1, 1, 1, 1, 1], [1, 2, 5, 5]]),
  (9, 111, 1269, [[2, 0, 5, 12], [2, 0, 9], [1, 0, 2, 3, 3], [2, 0, 0, 3, 5], [1, 0, 0], [1, 0, 0, 2, 2, 2, 2], [2, 0, 1, 1, 1, 5], [1, 0, 1, 3], [1, 0, 1, 2, 13]]),
  (11, 160, 1048, [[2, 1, 0, 0, 0, 3], [2, 1, 10], [1, 2, 1, 1, 1, 1, 1], [2, 1, 3, 12], [1, 1, 2], [1, 0, 1, 1, 7], [2, 1, 2, 3, 4], [1, 0, 1, 4], [1, 1, 1, 4, 4]]),
  (12, 126, 996, [[2, 0, 4, 12], [2, 0, 11], [1, 0, 0, 5, 5], [2, 0, 1, 4, 5], [1, 0, 1], [1, 1, 0, 0, 0, 0, 0], [2, 0, 2, 2, 2, 4], [1, 0, 2, 5], [1, 2, 0, 0, 6]]),
  (6, 160, 293, [[2, 0, 1, 1, 1, 1], [2, 2, 12], [1, 3, 7], [2, 1, 1, 11], [2, 0], [1, 2, 2, 2, 3], [2, 2, 1, 1, 4], [1, 4, 4], [1, 0, 3, 4]]),
  (7, 126, 295, [[2, 0, 0, 9], [2, 1, 12], [1, 2, 4, 5], [2, 1, 0, 0, 5], [2, 2], [1, 4, 6], [2, 2, 0, 0, 0, 0], [1, 5, 5], [1, 1, 1, 1, 4]]),
  (8, 104, 321, [[2, 0, 2, 2, 3], [2, 0, 12], [1, 0, 0, 0, 5], [2, 1, 2, 2, 2, 2], [2, 1], [1, 1, 3, 5], [2, 2, 2, 10], [1, 3, 3], [1, 5, 13]]),
  (47, 360, 914, [[2, 0, 1, 4, 5], [2, 1, 1, 7], [1, 1, 2, 2, 8], [2, 0, 1, 2, 2, 2, 2], [1, 1, 4], [1, 1, 1, 5, 5], [2, 0, 1, 1, 1, 1, 1], [1, 1, 2, 2, 5], [1, 1, 4, 13]]),
  (50, 268, 941, [[2, 1, 2, 3, 4], [2, 2, 2, 13], [1, 2, 0, 0, 8], [2, 1, 2, 0, 0, 0, 0], [1, 2, 3], [1, 2, 2, 4, 4], [2, 1, 2, 2, 2, 2, 2], [1, 2, 0, 0, 4], [1, 2, 3, 6]]),
  (51, 438, 966, [[2, 0, 2, 3, 5], [2, 0, 0, 6], [1, 0, 1, 1, 8], [2, 0, 2, 1, 1, 1, 1], [1, 0, 5], [1, 0, 0, 3, 3], [2, 2, 0, 0, 0, 0, 0], [1, 0, 1, 1, 3], [1, 0, 5, 7]]),
  (19, 297, 828, [[2, 12, 9], [2, 2, 1, 1, 1, 1], [1, 10, 10], [2, 11, 7], [2, 1, 2], [1, 3, 4, 5], [2, 8, 13], [1, 1, 2, 2, 2, 2], [1, 6, 6]]),
  (21, 420, 835, [[2, 12, 11], [2, 0, 2, 2, 2, 2], [1, 9, 9], [2, 10, 13], [2, 0, 2], [1, 3, 4, 5], [2, 8, 6], [1, 2, 0, 0, 0, 0], [1, 7, 7]]),
  (24, 348, 832, [[2, 12, 10], [2, 1, 0, 0, 0, 0], [1, 11, 11], [2, 9, 6], [2, 0, 1], [1, 3, 4, 5], [2, 8, 7], [1, 0, 1, 1, 1, 1], [1, 13, 13]]),
  (1, 3, 27, [[2, 1, 5], [2, 2], [1, 8], [2, 2, 2, 2], [1], [1, 1, 1, 1], [2, 12], [1, 1], [1, 2, 4]]),
  (1, 4, 28, [[2, 2, 4], [2, 0], [1, 8], [2, 0, 0, 0], [1], [1, 2, 2, 2], [2, 12], [1, 2], [1, 0, 3]]),
  (1, 5, 29, [[2, 0, 3], [2, 1], [1, 8], [2, 1, 1, 1], [1], [1, 0, 0, 0], [2, 12], [1, 0], [1, 1, 5]]),
  (3, 130, 283, [[2, 3, 11], [2, 1, 8], [1, 0, 2, 2, 2, 2], [2, 1, 1, 1, 3], [1, 0], [1, 2, 2, 7], [2, 0, 3, 5], [1, 5, 5], [1, 1, 2, 2, 5]]),
  (4, 153, 287, [[2, 1, 4, 5], [2, 2, 8], [1, 0, 0, 13], [2, 5, 10], [1, 1], [1, 2, 0, 0, 4], [2, 2, 2, 2, 5], [1, 4, 4], [1, 1, 0, 0, 0, 0]]),
  (5, 107, 312, [[2, 0, 0, 0, 4], [2, 0, 8], [1, 0, 1, 1, 3], [2, 2, 3, 4], [1, 2], [1, 2, 1, 1, 1, 1], [2, 4, 9], [1, 3, 3], [1, 1, 1, 6]]),
  (87, 41, 333, [[2, 1, 1, 11], [1, 4, 4], [1, 3, 7], [2, 0, 2, 11], [1, 0, 2, 2, 2], [1, 0, 2, 1, 1, 1], [2, 5, 11], [1, 1, 1, 5], [1, 5, 8]]),
  (90, 43, 412, [[2, 1, 2, 9], [1, 2, 1, 1, 1], [1, 1, 2, 0, 0, 0], [2, 3, 9], [1, 0, 0, 3], [1, 3, 8], [2, 0, 0, 9], [1, 5, 5], [1, 4, 6]]),
  (100, 38, 251, [[2, 0, 1, 10], [1, 2, 2, 4], [1, 5, 13], [2, 4, 10], [1, 3, 3], [1, 0, 1, 2, 2, 2], [2, 2, 2, 10], [1, 1, 0, 0, 0], [1, 4, 8]]),
  (47, 476, 780, [[2, 0, 1, 3, 3], [2, 0, 1, 10], [1, 1, 1, 0, 0, 0, 0], [2, 1, 4, 11], [1, 1, 4], [1, 1, 1, 3, 4], [2, 1, 2, 2, 12], [1, 1, 2, 2, 3], [1, 1, 1, 2, 2, 2, 2]]),
  (50, 403, 747, [[2, 1, 2, 5, 5], [2, 1, 2, 9], [1, 2, 2, 1, 1, 1, 1], [2, 2, 3, 10], [1, 2, 3], [1, 2, 2, 3, 5], [2, 2, 0, 0, 12], [1, 2, 0, 0, 5], [1, 2, 2, 0, 0, 0, 0]]),
  (51, 270, 804, [[2, 0, 2, 4, 4], [2, 0, 2, 11], [1, 0, 0, 2, 2, 2, 2], [2, 0, 5, 9], [1, 0, 5], [1, 0, 0, 4, 5], [2, 0, 1, 1, 12], [1, 0, 1, 1, 4], [1, 0, 0, 1, 1, 1, 1]]),
  (81, 31, 430, [[2, 1, 1, 13], [1, 3, 5], [1, 0, 2, 10], [2, 3, 9], [1, 0, 0, 0, 0], [1, 2, 1, 1, 5], [2, 0, 5, 5], [1, 1, 1, 1, 1], [1, 2, 2, 2, 3]]),
  (81, 32, 259, [[2, 0, 0, 7], [1, 2, 2, 2, 2], [1, 1, 1, 1, 4], [2, 4, 10], [1, 0, 0, 0, 0], [1, 1, 2, 11], [2, 2, 3, 3], [1, 3, 4], [1, 1, 0, 0, 3]]),
  (82, 30, 329, [[2, 1, 4, 4], [1, 2, 2, 2, 2], [1, 0, 0, 0, 5], [2, 2, 2, 6], [1, 4, 5], [1, 0, 1, 9], [2, 5, 11], [1, 1, 1, 1, 1], [1, 0, 2, 2, 4]]),
  (1, 38, 103, [[2, 3, 4], [2, 2, 5], [1, 0, 7], [2, 0, 8], [1], [1, 2, 2, 5], [2, 1, 2, 5], [1, 1, 0, 0], [1, 1, 1, 1, 1]]),
  (1, 41, 83, [[2, 0, 1, 3], [2, 1, 3], [1, 1, 1, 3], [2, 4, 5], [1], [1, 0, 0, 0, 0], [2, 2, 8], [1, 0, 2, 2], [1, 2, 6]]),
  (1, 43, 94, [[2, 1, 8], [2, 0, 4], [1, 2, 2, 2, 2], [2, 0, 2, 4], [1], [1, 1, 13], [2, 3, 5], [1, 2, 1, 1], [1, 0, 0, 4]]),
  (105, 246, 903, [[2, 0, 0, 1, 1, 5], [2, 0, 2, 1, 1, 1], [1, 0, 1, 1, 12], [2, 0, 2, 5, 5], [1, 0, 12], [1, 0, 0, 0, 0, 0, 0], [2, 0, 5, 12], [1, 0, 0, 10], [1, 0, 2, 2, 8]]),
  (131, 443, 935, [[2, 1, 1, 2, 2, 4], [2, 0, 1, 2, 2, 2], [1, 1, 2, 2, 12], [2, 0, 1, 4, 4], [1, 1, 12], [1, 1, 1, 1, 1, 1, 1], [2, 1, 4, 12], [1, 1, 1, 9], [1, 1, 0, 0, 8]]),
  (154, 370, 954, [[2, 0, 0, 2, 2, 3], [2, 1, 2, 0, 0, 0], [1, 2, 0, 0, 12], [2, 1, 2, 3, 3], [1, 2, 12], [1, 2, 2, 2, 2, 2, 2], [2, 2, 3, 12], [1, 2, 2, 11], [1, 2, 1, 1, 8]]),
  (1, 46, 106, [[2, 1, 2, 4], [2, 2, 0, 0], [1, 2, 2, 2, 2], [2, 0, 12], [1], [1, 1, 1, 4], [2, 3, 5], [1, 1, 4], [1, 0, 11]]),
  (1, 49, 83, [[2, 1, 12], [2, 0, 1, 1], [1, 1, 10], [2, 4, 5], [1], [1, 0, 0, 0, 0], [2, 0, 2, 3], [1, 2, 3], [1, 2, 2, 3]]),
  (1, 53, 97, [[2, 3, 4], [2, 1, 2, 2], [1, 0, 0, 5], [2, 0, 1, 5], [1], [1, 2, 9], [2, 2, 12], [1, 0, 5], [1, 1, 1, 1, 1]]),
  (11, 30, 101, [[2, 0, 1, 3], [2, 7], [1, 2, 2, 2, 2], [2, 0, 0, 3], [1, 1, 2], [1, 4, 5], [2, 0, 2, 3], [1, 11], [1, 1, 1, 1, 1]]),
  (12, 31, 105, [[2, 1, 2, 4], [2, 6], [1, 3, 5], [2, 0, 2, 4], [1, 0, 1], [1, 0, 0, 0, 0], [2, 2, 2, 4], [1, 9], [1, 1, 1, 1, 1]]),
  (15, 32, 102, [[2, 1, 1, 5], [2, 13], [1, 2, 2, 2, 2], [2, 0, 1, 5], [1, 0, 2], [1, 0, 0, 0, 0], [2, 1, 2, 5], [1, 10], [1, 3, 4]]),
  (9, 141, 999, [[2, 0, 4, 8], [2, 0, 13], [1, 0, 1, 3, 3], [2, 0, 0, 3, 4], [1, 0, 0], [1, 0, 0, 1, 1, 1, 1], [2, 0, 2, 2, 2, 4], [1, 0, 2, 3], [1, 0, 1, 2, 9]]),
  (11, 130, 1267, [[2, 2, 0, 0, 0, 3], [2, 2, 6], [1, 1, 2, 2, 2, 2, 2], [2, 2, 3, 8], [1, 1, 2], [1, 0, 2, 2, 11], [2, 1, 2, 3, 5], [1, 0, 2, 5], [1, 2, 2, 5, 5]]),
  (13, 111, 1049, [[2, 2, 2, 4, 5], [2, 2, 7], [1, 0, 1, 2, 10], [2, 2, 1, 1, 1, 5], [1, 2, 2], [1, 0, 2, 4, 4], [2, 2, 5, 8], [1, 1, 2, 4], [1, 2, 2, 0, 0, 0, 0]]),
  (19, 49, 332, [[2, 3, 10], [2, 0, 3], [1, 3, 11], [2, 1, 2, 11], [2, 1, 2], [1, 0, 1, 2, 2, 2], [2, 0, 5, 5], [1, 11], [1, 4, 12]]),
  (21, 53, 248, [[2, 1, 4, 4], [2, 1, 5], [1, 1, 2, 0, 0, 0], [2, 5, 9], [2, 0, 2], [1, 3, 12], [2, 0, 2, 10], [1, 10], [1, 5, 10]]),
  (24, 46, 423, [[2, 4, 11], [2, 2, 4], [1, 4, 9], [2, 0, 1, 9], [2, 0, 1], [1, 0, 2, 1, 1, 1], [2, 2, 3, 3], [1, 9], [1, 5, 12]]),
  (33, 260, 895, [[2, 0, 1, 3, 3], [2, 2, 1, 1, 1, 1], [1, 1, 4, 8], [2, 1, 1, 1, 8], [1, 0, 1, 2], [1, 1, 4, 10], [2, 1, 5, 7], [1, 1, 2, 8], [1, 0, 1, 1, 1, 4]]),
  (33, 357, 951, [[2, 0, 2, 4, 4], [2, 1, 0, 0, 0, 0], [1, 0, 5, 8], [2, 0, 0, 0, 8], [1, 0, 1, 2], [1, 0, 5, 11], [2, 0, 3, 6], [1, 0, 1, 8], [1, 2, 0, 0, 0, 5]]),
  (33, 450, 920, [[2, 1, 2, 5, 5], [2, 0, 2, 2, 2, 2], [1, 2, 3, 8], [2, 2, 2, 2, 8], [1, 0, 1, 2], [1, 2, 3, 9], [2, 2, 4, 13], [1, 0, 2, 8], [1, 1, 2, 2, 2, 3]]),
  (3, 11, 31, [[2, 1, 0, 0], [2, 5], [1, 13], [2, 1, 1, 1], [1, 0], [1, 8], [2, 1, 4], [1, 4], [1, 0, 4]]),
  (4, 15, 30, [[2, 2, 1, 1], [2, 4], [1, 6], [2, 2, 2, 2], [1, 1], [1, 8], [2, 2, 3], [1, 3], [1, 1, 3]]),
  (5, 12, 32, [[2, 0, 2, 2], [2, 3], [1, 7], [2, 0, 0, 0], [1, 2], [1, 8], [2, 0, 5], [1, 5], [1, 2, 5]]),
  (57, 102, 762, [[2, 0, 1, 1, 11], [2, 0, 0, 4], [1, 0, 2, 2, 13], [2, 0, 4, 13], [2, 0, 1, 2], [1, 0, 0, 0, 0, 0, 0], [2, 2, 0, 0, 10], [1, 0, 13], [1, 0, 1, 4, 4]]),
  (57, 127, 736, [[2, 1, 2, 2, 10], [2, 1, 1, 3], [1, 1, 0, 0, 6], [2, 1, 3, 6], [2, 0, 1, 2], [1, 1, 1, 1, 1, 1, 1], [2, 0, 1, 1, 9], [1, 1, 6], [1, 1, 2, 3, 3]]),
  (57, 161, 790, [[2, 2, 0, 0, 9], [2, 2, 2, 5], [1, 2, 1, 1, 7], [2, 2, 5, 7], [2, 0, 1, 2], [1, 2, 2, 2, 2, 2, 2], [2, 1, 2, 2, 11], [1, 2, 7], [1, 0, 2, 5, 5]]),
  (3, 13, 33, [[2, 9], [2, 3], [1, 13], [2, 0, 3], [1, 0], [1, 0, 0, 0], [2, 1, 4], [1, 1, 1], [1, 1, 3]]),
  (4, 9, 33, [[2, 11], [2, 5], [1, 6], [2, 1, 5], [1, 1], [1, 1, 1, 1], [2, 2, 3], [1, 2, 2], [1, 2, 5]]),
  (5, 16, 33, [[2, 10], [2, 4], [1, 7], [2, 2, 4], [1, 2], [1, 2, 2, 2], [2, 0, 5], [1, 0, 0], [1, 0, 4]]),
  (1, 11, 31, [[2, 11], [2, 3], [1, 0, 1, 1], [2, 0, 3], [1], [1, 1, 5], [2, 7], [1, 0, 0], [1, 1, 3]]),
  (1, 11, 32, [[2, 0, 2, 2], [2, 3], [1, 7], [2, 2, 4], [1], [1, 0, 3], [2, 2, 3], [1, 0, 0], [1, 11]]),
  (1, 12, 30, [[2, 2, 1, 1], [2, 4], [1, 6], [2, 1, 5], [1], [1, 2, 4], [2, 1, 4], [1, 2, 2], [1, 9]]),
  (1, 12, 32, [[2, 9], [2, 4], [1, 2, 0, 0], [2, 2, 4], [1], [1, 0, 3], [2, 6], [1, 2, 2], [1, 0, 4]]),
  (1, 15, 30, [[2, 10], [2, 5], [1, 1, 2, 2], [2, 1, 5], [1], [1, 2, 4], [2, 13], [1, 1, 1], [1, 2, 5]]),
  (1, 15, 31, [[2, 1, 0, 0], [2, 5], [1, 13], [2, 0, 3], [1], [1, 1, 5], [2, 0, 5], [1, 1, 1], [1, 10]]),
  (59, 104, 1004, [[2, 4, 3, 3], [2, 0, 0, 4], [1, 5, 4, 4], [2, 0, 0, 0, 10], [2, 8], [1, 3, 5, 5], [2, 1, 1, 1, 9], [1, 1, 1, 3], [1, 0, 0, 1, 1, 5]]),
  (59, 126, 1026, [[2, 2, 2, 2, 11], [2, 1, 1, 3], [1, 5, 4, 4], [2, 3, 5, 5], [2, 8], [1, 1, 1, 2, 2, 4], [2, 1, 1, 1, 9], [1, 2, 2, 5], [1, 4, 3, 3]]),
  (59, 160, 1004, [[2, 2, 2, 2, 11], [2, 2, 2, 5], [1, 0, 0, 2, 2, 3], [2, 0, 0, 0, 10], [2, 8], [1, 3, 5, 5], [2, 5, 4, 4], [1, 0, 0, 4], [1, 4, 3, 3]]),
  (81, 12, 30, [[1, 0, 1, 2, 2], [1, 0, 12], [1, 0, 0, 4], [1, 0, 1, 4], [1, 0, 0, 0, 0], [1, 0, 2, 5], [1, 0, 0, 1, 1], [1, 0, 2, 4], [1, 0, 11]]),
  (83, 11, 32, [[1, 1, 1, 3], [1, 1, 2, 0, 0], [1, 1, 12], [1, 0, 1, 4], [1, 1, 2, 3], [1, 1, 1, 1, 1], [1, 1, 10], [1, 1, 1, 2, 2], [1, 0, 1, 3]]),
  (83, 15, 31, [[1, 2, 12], [1, 2, 2, 5], [1, 0, 2, 1, 1], [1, 2, 2, 2, 2], [1, 1, 2, 3], [1, 0, 2, 5], [1, 1, 2, 5], [1, 2, 9], [1, 0, 0, 2, 2]]),
  (1, 106, 247, [[2, 1, 1, 7], [2, 0, 12], [1, 4, 10], [2, 0, 4, 5], [1], [1, 1, 1, 10], [2, 3, 13], [1, 1, 1, 4], [1, 0, 0, 10]]),
  (1, 129, 300, [[2, 5, 6], [2, 1, 12], [1, 2, 2, 9], [2, 2, 2, 13], [1], [1, 1, 1, 9], [2, 1, 3, 4], [1, 2, 2, 3], [1, 3, 9]]),
  (1, 155, 297, [[2, 2, 3, 5], [2, 2, 12], [1, 2, 2, 11], [2, 4, 7], [1], [1, 5, 11], [2, 0, 0, 6], [1, 0, 0, 5], [1, 0, 0, 11]]),
  (3, 17, 35, [[2, 2, 5], [2, 4], [1, 0, 1, 1], [2, 1, 5], [1, 0], [1, 2, 2, 2], [2, 0, 5], [1, 1, 2], [1, 9]]),
  (4, 14, 35, [[2, 0, 4], [2, 3], [1, 1, 2, 2], [2, 2, 4], [1, 1], [1, 0, 0, 0], [2, 1, 4], [1, 0, 2], [1, 11]]),
  (5, 10, 35, [[2, 1, 3], [2, 5], [1, 2, 0, 0], [2, 0, 3], [1, 2], [1, 1, 1, 1], [2, 2, 3], [1, 0, 1], [1, 10]]),
  (6, 11, 32, [[2, 9], [2, 4], [1, 2, 0, 0], [2, 12], [2, 0], [1, 2, 2, 2], [2, 0, 5], [1, 5], [1, 2, 5]]),
  (6, 14, 34, [[2, 0, 2, 2], [2, 5], [1, 1, 4], [2, 1, 1, 1], [2, 0], [1, 2, 4], [2, 13], [1, 1, 2], [1, 0, 4]]),
  (7, 12, 30, [[2, 10], [2, 5], [1, 1, 2, 2], [2, 12], [2, 2], [1, 1, 1, 1], [2, 2, 3], [1, 3], [1, 1, 3]]),
  (7, 17, 34, [[2, 2, 1, 1], [2, 3], [1, 0, 5], [2, 0, 0, 0], [2, 2], [1, 1, 5], [2, 7], [1, 0, 1], [1, 2, 5]]),
  (8, 10, 34, [[2, 1, 0, 0], [2, 4], [1, 2, 3], [2, 2, 2, 2], [2, 1], [1, 0, 3], [2, 6], [1, 0, 2], [1, 1, 3]]),
  (8, 15, 31, [[2, 11], [2, 3], [1, 0, 1, 1], [2, 12], [2, 1], [1, 0, 0, 0], [2, 1, 4], [1, 4], [1, 0, 4]]),
  (81, 15, 30, [[1, 0, 0, 5], [1, 0, 8], [1, 0, 2, 1, 1], [1, 0, 1, 4], [1, 0, 0, 0, 0], [1, 0, 2, 5], [1, 0, 7], [1, 0, 1, 5], [1, 0, 0, 2, 2]]),
  (83, 11, 31, [[1, 2, 8], [1, 1, 2, 0, 0], [1, 2, 2, 3], [1, 2, 2, 2, 2], [1, 1, 2, 3], [1, 0, 2, 5], [1, 0, 2, 3], [1, 1, 1, 2, 2], [1, 2, 6]]),
  (83, 12, 32, [[1, 0, 1, 2, 2], [1, 1, 1, 4], [1, 1, 8], [1, 0, 1, 4], [1, 1, 2, 3], [1, 1, 1, 1, 1], [1, 0, 0, 1, 1], [1, 1, 13], [1, 1, 2, 4]]),
  (1, 103, 246, [[2, 0, 1, 2, 2, 2], [2, 0, 8], [1, 0, 0, 6], [2, 1, 1, 10], [1], [1, 2, 2, 6], [2, 1, 5, 5], [1, 2, 2, 5], [1, 5, 6]]),
  (1, 128, 298, [[2, 2, 4, 4], [2, 1, 8], [1, 0, 0, 7], [2, 1, 2, 0, 0, 0], [1], [1, 4, 7], [2, 2, 2, 9], [1, 0, 0, 4], [1, 1, 1, 7]]),
  (1, 159, 301, [[2, 0, 0, 11], [2, 2, 8], [1, 3, 13], [2, 0, 3, 3], [1], [1, 2, 2, 13], [2, 0, 2, 1, 1, 1], [1, 1, 1, 3], [1, 1, 1, 13]]),
  (30, 13, 113, [[2, 0, 2, 4], [1, 1, 4], [1, 4, 4], [2, 1, 2, 3], [1, 0, 3], [1, 3, 5], [2, 2, 10], [1, 9], [1, 0, 0, 1, 1]]),
  (31, 16, 82, [[2, 1, 2, 5], [1, 0, 5], [1, 5, 5], [2, 0, 1, 4], [1, 2, 4], [1, 3, 4], [2, 1, 11], [1, 10], [1, 0, 0, 2, 2]]),
  (32, 9, 143, [[2, 0, 1, 3], [1, 2, 3], [1, 3, 3], [2, 0, 2, 5], [1, 1, 5], [1, 4, 5], [2, 0, 9], [1, 11], [1, 1, 1, 2, 2]]),
  (85, 44, 325, [[2, 1, 2, 8], [1, 2, 8], [1, 0, 2, 8], [2, 0, 1, 2, 3], [1, 2, 11], [1, 2, 4, 5], [2, 1, 2, 2, 2, 2], [1, 0, 0, 2, 2], [1, 2, 2, 9]]),
  (88, 52, 407, [[2, 1, 1, 13], [1, 0, 0, 1, 1], [1, 2, 1, 1, 1, 1], [2, 1, 4, 5], [1, 1, 7], [1, 0, 1, 2, 3], [2, 0, 1, 12], [1, 1, 12], [1, 1, 2, 12]]),
  (102, 39, 264, [[2, 0, 1, 2, 5], [1, 0, 0, 1, 1], [1, 0, 1, 8], [2, 2, 0, 0, 0, 0], [1, 0, 8], [1, 0, 3, 4], [2, 0, 2, 8], [1, 0, 10], [1, 0, 0, 11]]),
  (1709, 35, 107, [[2, 5, 3, 3], [2, 0, 0, 0, 6], [2, 2, 2, 2, 13], [2, 0, 0, 2, 2, 4], [2, 3, 4, 4], [2, 4, 5, 5], [2, 1, 1, 1, 7], [2, 1, 1, 2, 2, 5], [2, 0, 0, 1, 1, 3]]),
  (9, 99, 303, [[2, 0, 1, 12], [2, 0, 0, 3], [1, 0, 2, 8], [2, 0, 1, 1, 4], [1, 0, 0], [1, 0, 2, 2, 5], [2, 0, 1, 11], [1, 0, 0, 0, 0], [1, 0, 2, 7]]),
  (13, 156, 271, [[2, 2, 0, 0, 5], [2, 2, 2, 4], [1, 1, 2, 6], [2, 0, 2, 9], [1, 2, 2], [1, 1, 2, 8], [2, 0, 2, 12], [1, 2, 2, 2, 2], [1, 2, 1, 1, 3]]),
  (16, 132, 272, [[2, 1, 2, 10], [2, 1, 1, 5], [1, 1, 0, 0, 4], [2, 1, 2, 12], [1, 1, 1], [1, 0, 1, 13], [2, 1, 2, 2, 3], [1, 1, 1, 1, 1], [1, 0, 1, 8]]),
  (82, 372, 950, [[2, 1, 2, 3, 4], [2, 4, 6], [1, 0, 0, 4, 4], [2, 2, 1, 1, 1, 4], [1, 4, 5], [1, 0, 4, 13], [2, 1, 2, 2, 2, 4], [1, 4, 11], [1, 0, 4, 8]]),
  (82, 444, 926, [[2, 2, 1, 1, 1, 5], [2, 5, 7], [1, 0, 5, 12], [2, 1, 2, 2, 2, 5], [1, 4, 5], [1, 0, 5, 9], [2, 1, 2, 3, 5], [1, 5, 10], [1, 0, 0, 5, 5]]),
  (100, 249, 940, [[2, 1, 0, 0, 0, 3], [2, 3, 13], [1, 2, 3, 8], [2, 0, 1, 1, 1, 3], [1, 3, 3], [1, 2, 2, 3, 5], [2, 0, 1, 3, 4], [1, 3, 9], [1, 2, 3, 7]]),
  (100, 249, 970, [[2, 0, 2, 3, 5], [2, 3, 13], [1, 1, 3, 11], [2, 0, 2, 2, 2, 3], [1, 3, 3], [1, 1, 1, 3, 4], [2, 2, 0, 0, 0, 3], [1, 3, 9], [1, 1, 3, 12]]),
  (113, 249, 893, [[2, 0, 2, 3, 5], [2, 3, 7], [1, 1, 1, 3, 3], [2, 0, 2, 2, 2, 3], [1, 3, 4], [1, 1, 3, 6], [2, 2, 0, 0, 0, 3], [1, 3, 10], [1, 1, 3, 8]]),
  (133, 444, 916, [[2, 0, 1, 4, 5], [2, 5, 6], [1, 2, 5, 10], [2, 1, 0, 0, 0, 5], [1, 5, 5], [1, 2, 2, 3, 5], [2, 0, 1, 1, 1, 5], [1, 5, 11], [1, 2, 5, 12]]),
  (112, 400, 739, [[2, 1, 3, 8], [2, 1, 0, 0, 5], [1, 1, 1, 1, 6], [2, 0, 1, 3, 5], [1, 1, 1, 1, 1], [1, 1, 4, 9], [2, 2, 1, 1, 1, 3], [1, 1, 2, 7], [1, 0, 1, 2, 2, 5]]),
  (81, 33, 342, [[2, 0, 2, 9], [1, 0, 6], [1, 0, 1, 1, 3], [2, 0, 0, 2, 2, 2], [1, 0, 0, 0, 0], [1, 1, 0, 0, 4], [2, 0, 2, 10], [1, 0, 10], [1, 0, 1, 10]]),
  (85, 33, 416, [[2, 2, 2, 1, 1, 1], [1, 2, 2, 2, 2], [1, 0, 2, 2, 5], [2, 1, 2, 11], [1, 2, 11], [1, 0, 2, 11], [2, 1, 2, 10], [1, 2, 13], [1, 2, 0, 0, 4]]),
  (1, 34, 102, [[2, 0, 0, 4], [2, 0, 1, 2], [1, 0, 13], [2, 2, 2, 5], [1], [1, 1, 6], [2, 1, 1, 3], [1, 12], [1, 2, 7]]),
  (1, 35, 105, [[2, 2, 2, 3], [2, 8], [1, 1, 11], [2, 1, 1, 4], [1], [1, 2, 10], [2, 0, 0, 5], [1, 0, 1, 2], [1, 0, 9]]),
  (252, 96, 1014, [[2, 0, 5, 10], [1, 0, 1, 9], [1, 0, 0, 4, 4], [2, 0, 5, 9], [1, 0, 0, 1, 1, 1], [1, 0, 3, 13], [2, 0, 0, 2, 2, 5], [1, 0, 1, 2, 2, 2], [1, 0, 2, 2, 9]]),
  (255, 93, 795, [[2, 0, 4, 11], [1, 2, 0, 0, 0, 0], [1, 0, 1, 3, 3], [2, 1, 0, 0, 0, 4], [1, 0, 2, 11], [1, 0, 5, 6], [2, 0, 4, 9], [1, 0, 1, 2, 2, 2], [1, 0, 0, 0, 11]]),
  (297, 120, 767, [[2, 2, 1, 1, 1, 3], [1, 0, 1, 10], [1, 1, 4, 7], [2, 1, 3, 11], [1, 1, 2, 0, 0, 0], [1, 1, 1, 1, 10], [2, 1, 3, 10], [1, 0, 1, 1, 1, 1], [1, 1, 2, 5, 5]]),
  (495, 93, 1281, [[2, 0, 4, 6], [2, 0, 2, 13], [1, 0, 0, 5, 5], [2, 0, 4, 13], [2, 0, 0, 2, 2, 2], [1, 0, 3, 9], [2, 0, 0, 1, 1, 4], [2, 0, 2, 1, 1, 1], [1, 0, 1, 1, 13]]),
  (501, 96, 771, [[2, 0, 5, 7], [2, 1, 0, 0, 0, 0], [1, 0, 2, 3, 3], [2, 2, 0, 0, 0, 5], [2, 0, 1, 7], [1, 0, 4, 10], [2, 0, 5, 13], [2, 0, 2, 1, 1, 1], [1, 0, 0, 0, 7]]),
  (513, 150, 794, [[2, 1, 2, 2, 2, 3], [2, 0, 2, 6], [1, 2, 5, 11], [2, 2, 3, 7], [2, 1, 2, 0, 0, 0], [1, 2, 2, 2, 6], [2, 2, 3, 6], [2, 0, 2, 2, 2, 2], [1, 1, 2, 4, 4]])]

def triTree : DT := .n 1 (.n 2 (.n 0 (.n 3 (.n 4 (.n 5 (.l 19) (.n 7 (.n 11 (.l 3) (.n 6 (.n 9 (.l 11) (.n 10 (.n 12 (.l 144) (.l 58)) (.l 49))) (.n 9 (.n 13 (.l 36) (.n 12 (.l 50) (.n 10 (.l 115) (.n 8 (.l 97) (.l 142))))) (.n 10 (.l 29) (.n 12 (.n 13 (.l 77) (.l 50)) (.l 58)))))) (.n 8 (.n 12 (.l 44) (.n 10 (.l 118) (.n 6 (.l 57) (.n 9 (.l 60) (.n 13 (.l 160) (.l 97)))))) (.l 4)))) (.n 5 (.n 7 (.n 11 (.l 3) (.n 8 (.l 95) (.n 13 (.n 10 (.l 7) (.n 9 (.n 12 (.l 145) (.l 59)) (.l 35))) (.l 8)))) (.n 10 (.n 13 (.l 7) (.n 8 (.n 12 (.l 31) (.n 11 (.l 65) (.n 9 (.l 46) (.n 6 (.l 159) (.l 96))))) (.l 8))) (.n 8 (.n 6 (.l 159) (.n 12 (.l 51) (.n 9 (.l 114) (.l 96)))) (.n 13 (.n 9 (.n 11 (.n 6 (.l 48) (.l 114)) (.l 46)) (.l 140)) (.l 8))))) (.n 9 (.l 149) (.n 7 (.n 11 (.l 3) (.n 13 (.l 35) (.n 8 (.n 12 (.n 6 (.n 10 (.l 21) (.l 22)) (.l 96)) (.l 58)) (.l 8)))) (.n 8 (.n 12 (.l 44) (.n 6 (.l 172) (.l 96))) (.l 4)))))) (.n 4 (.n 5 (.n 6 (.n 9 (.l 11) (.n 10 (.n 13 (.l 7) (.n 7 (.l 47) (.n 12 (.l 52) (.n 11 (.l 113) (.n 8 (.l 95) (.l 141)))))) (.n 12 (.n 7 (.l 78) (.n 13 (.n 11 (.l 113) (.l 20)) (.l 52))) (.l 57)))) (.n 8 (.n 12 (.l 27) (.n 11 (.l 117) (.n 13 (.l 59) (.n 10 (.l 70) (.n 7 (.l 158) (.l 95)))))) (.l 0))) (.n 10 (.l 151) (.n 6 (.n 9 (.l 11) (.n 7 (.l 49) (.n 8 (.n 12 (.n 13 (.n 11 (.l 25) (.l 20)) (.l 97)) (.l 57)) (.l 4)))) (.n 8 (.n 12 (.l 27) (.n 13 (.l 173) (.l 97))) (.l 0))))) (.n 5 (.n 11 (.l 150) (.n 6 (.n 13 (.l 38) (.n 8 (.n 12 (.l 31) (.n 7 (.l 171) (.l 95))) (.l 8))) (.n 8 (.n 7 (.n 12 (.n 9 (.l 23) (.n 10 (.n 13 (.l 7) (.l 31)) (.l 24))) (.l 171)) (.l 95)) (.l 0)))) (.l 15)))) (.n 3 (.n 4 (.n 5 (.n 7 (.n 6 (.n 10 (.n 13 (.l 76) (.n 8 (.n 12 (.l 21) (.n 9 (.l 176) (.l 23))) (.l 54))) (.n 13 (.l 30) (.n 11 (.l 37) (.n 9 (.n 8 (.l 176) (.l 54)) (.l 46))))) (.n 11 (.l 6) (.n 9 (.n 8 (.n 13 (.n 10 (.l 76) (.n 12 (.l 87) (.l 64))) (.l 176)) (.n 13 (.l 55) (.l 54))) (.l 46)))) (.n 11 (.n 6 (.n 10 (.l 10) (.n 13 (.l 30) (.l 37))) (.l 6)) (.l 3))) (.l 14)) (.n 5 (.n 7 (.n 10 (.n 12 (.l 62) (.l 111)) (.l 133)) (.n 11 (.n 6 (.n 12 (.l 51) (.n 10 (.l 111) (.l 78))) (.l 6)) (.l 3))) (.n 7 (.n 8 (.n 13 (.l 8) (.n 11 (.n 12 (.l 40) (.l 39)) (.n 12 (.n 10 (.l 62) (.n 6 (.l 22) (.n 9 (.l 108) (.l 24)))) (.l 80)))) (.n 9 (.n 10 (.n 12 (.l 62) (.l 107)) (.n 12 (.l 175) (.n 11 (.n 13 (.n 6 (.l 87) (.l 61)) (.l 39)) (.l 80)))) (.l 26))) (.n 11 (.n 8 (.n 13 (.l 8) (.n 12 (.l 40) (.l 39))) (.l 4)) (.l 3))))) (.n 4 (.n 5 (.n 10 (.n 7 (.n 9 (.n 13 (.l 76) (.n 8 (.l 127) (.l 54))) (.l 47)) (.l 10)) (.n 12 (.n 6 (.n 9 (.l 129) (.n 8 (.l 94) (.n 13 (.l 106) (.n 11 (.l 25) (.l 141))))) (.n 11 (.l 6) (.n 8 (.l 27) (.n 13 (.l 106) (.n 7 (.l 54) (.l 52)))))) (.l 1))) (.n 10 (.n 7 (.n 9 (.n 6 (.n 8 (.l 180) (.n 13 (.l 93) (.n 12 (.l 168) (.l 107)))) (.n 8 (.n 12 (.l 27) (.n 13 (.l 55) (.n 11 (.l 87) (.l 61)))) (.l 85))) (.l 47)) (.l 10)) (.n 12 (.n 9 (.l 164) (.n 7 (.n 13 (.n 11 (.l 20) (.n 6 (.l 190) (.n 8 (.l 27) (.l 85)))) (.l 168)) (.n 8 (.n 6 (.l 32) (.l 27)) (.l 4)))) (.l 1)))) (.n 5 (.l 17) (.n 10 (.n 7 (.n 11 (.l 135) (.n 6 (.l 190) (.n 12 (.l 43) (.n 8 (.l 90) (.l 85))))) (.n 8 (.n 13 (.l 8) (.n 12 (.n 6 (.l 170) (.l 43)) (.l 90))) (.l 4))) (.n 12 (.n 7 (.l 62) (.n 8 (.n 13 (.l 8) (.n 6 (.l 32) (.n 11 (.l 74) (.n 9 (.l 108) (.l 137))))) (.l 4))) (.l 1))))))) (.n 3 (.n 4 (.n 0 (.n 5 (.n 9 (.n 13 (.n 10 (.l 164) (.n 6 (.n 8 (.n 12 (.n 11 (.l 25) (.n 7 (.l 42) (.l 46))) (.l 21)) (.n 7 (.n 11 (.l 74) (.l 42)) (.l 53))) (.n 11 (.l 6) (.n 7 (.l 42) (.l 46))))) (.l 2)) (.n 6 (.n 10 (.n 7 (.n 11 (.l 74) (.n 13 (.l 42) (.n 8 (.n 12 (.l 86) (.l 56)) (.l 54)))) (.n 8 (.l 178) (.l 53))) (.l 29)) (.l 11))) (.n 9 (.n 13 (.n 7 (.n 8 (.l 4) (.n 11 (.n 12 (.n 6 (.l 61) (.l 50)) (.l 110)) (.l 42))) (.n 8 (.n 12 (.l 33) (.n 6 (.l 53) (.n 11 (.l 110) (.l 79)))) (.n 12 (.n 6 (.n 11 (.l 61) (.l 132)) (.l 50)) (.l 44)))) (.l 2)) (.n 6 (.n 10 (.n 12 (.n 11 (.l 61) (.l 132)) (.l 81)) (.l 29)) (.l 11)))) (.n 5 (.n 9 (.n 13 (.n 10 (.l 7) (.n 6 (.l 30) (.n 7 (.n 11 (.n 12 (.l 119) (.l 179)) (.n 12 (.l 59) (.n 8 (.l 95) (.l 86)))) (.l 68)))) (.l 2)) (.n 10 (.n 13 (.l 7) (.n 7 (.n 11 (.l 42) (.l 46)) (.l 10))) (.n 6 (.n 13 (.l 30) (.n 8 (.n 12 (.n 11 (.l 119) (.n 7 (.l 46) (.l 102))) (.l 21)) (.n 7 (.n 11 (.l 42) (.l 46)) (.n 12 (.n 11 (.l 25) (.l 102)) (.l 23))))) (.n 7 (.n 11 (.n 13 (.n 12 (.l 119) (.l 179)) (.l 42)) (.l 46)) (.n 11 (.n 13 (.n 8 (.l 83) (.n 12 (.l 86) (.l 23))) (.l 67)) (.l 102)))))) (.n 9 (.n 13 (.n 7 (.n 8 (.l 4) (.n 12 (.n 6 (.l 50) (.n 11 (.n 10 (.l 142) (.l 119)) (.l 110))) (.l 33))) (.l 68)) (.l 2)) (.n 7 (.n 8 (.l 4) (.n 6 (.n 12 (.n 13 (.l 50) (.n 11 (.l 25) (.l 110))) (.l 81)) (.l 60))) (.n 10 (.l 10) (.n 6 (.l 49) (.n 11 (.n 13 (.n 12 (.l 119) (.l 154)) (.l 67)) (.l 102)))))))) (.n 5 (.n 0 (.n 9 (.n 13 (.n 6 (.l 188) (.n 11 (.l 6) (.n 12 (.n 7 (.n 8 (.l 85) (.l 104)) (.l 46)) (.l 9)))) (.l 2)) (.n 6 (.n 8 (.l 126) (.n 7 (.l 104) (.l 53))) (.n 11 (.l 6) (.n 12 (.n 7 (.n 13 (.l 35) (.n 8 (.l 31) (.l 104))) (.l 51)) (.l 9))))) (.n 9 (.n 13 (.n 10 (.l 7) (.n 6 (.l 30) (.n 8 (.l 93) (.n 12 (.n 11 (.n 7 (.l 148) (.l 122)) (.l 59)) (.l 71))))) (.l 2)) (.n 10 (.n 13 (.l 7) (.n 8 (.n 7 (.l 118) (.l 104)) (.l 140))) (.n 11 (.n 12 (.n 8 (.l 40) (.n 7 (.n 6 (.l 74) (.l 148)) (.l 122))) (.l 119)) (.n 12 (.n 7 (.l 46) (.n 6 (.l 51) (.n 13 (.l 59) (.n 8 (.l 104) (.l 122))))) (.l 9)))))) (.l 16))) (.n 0 (.n 4 (.n 5 (.l 12) (.n 6 (.n 7 (.n 8 (.l 4) (.n 10 (.n 9 (.n 11 (.n 12 (.l 61) (.l 56)) (.n 12 (.l 179) (.n 13 (.l 86) (.l 63)))) (.l 162)) (.l 32))) (.n 8 (.n 9 (.n 12 (.l 33) (.l 41)) (.n 12 (.n 11 (.l 61) (.n 13 (.l 20) (.n 10 (.l 107) (.l 22)))) (.l 81))) (.n 10 (.n 9 (.n 12 (.n 11 (.l 61) (.l 179)) (.l 41)) (.n 12 (.n 11 (.l 61) (.l 179)) (.l 81))) (.l 32)))) (.n 8 (.n 7 (.l 4) (.n 9 (.n 12 (.l 33) (.l 41)) (.l 11))) (.l 0)))) (.n 5 (.n 6 (.n 11 (.n 10 (.n 8 (.l 169) (.n 13 (.n 7 (.l 92) (.n 12 (.n 9 (.l 23) (.l 86)) (.l 109))) (.l 84))) (.l 48)) (.n 12 (.n 10 (.l 165) (.n 7 (.n 9 (.l 24) (.n 13 (.l 188) (.n 8 (.l 31) (.l 84)))) (.n 9 (.n 8 (.n 13 (.l 34) (.l 31)) (.l 23)) (.n 13 (.l 20) (.n 8 (.l 31) (.l 84)))))) (.l 9))) (.n 8 (.n 11 (.l 6) (.n 12 (.n 13 (.l 34) (.l 31)) (.l 9))) (.l 0))) (.n 6 (.n 9 (.l 136) (.n 13 (.l 188) (.n 8 (.n 7 (.l 4) (.n 12 (.n 11 (.l 39) (.l 61)) (.l 89))) (.l 84)))) (.n 8 (.n 7 (.l 4) (.n 12 (.n 10 (.l 107) (.n 9 (.l 99) (.n 13 (.l 170) (.l 138)))) (.l 89))) (.l 0))))) (.n 4 (.n 5 (.l 12) (.n 10 (.n 12 (.l 1) (.n 7 (.n 8 (.l 4) (.n 9 (.l 33) (.l 41))) (.l 10))) (.n 7 (.n 8 (.l 4) (.n 11 (.l 169) (.n 6 (.n 13 (.n 9 (.n 12 (.l 99) (.l 33)) (.l 185)) (.l 22)) (.n 9 (.n 12 (.l 99) (.l 33)) (.l 60))))) (.n 6 (.l 49) (.n 9 (.n 13 (.l 68) (.n 12 (.l 99) (.n 8 (.n 11 (.l 86) (.l 121)) (.l 33)))) (.l 181)))))) (.n 5 (.n 10 (.n 12 (.l 1) (.n 13 (.l 7) (.n 11 (.n 8 (.l 34) (.l 31)) (.l 9)))) (.n 11 (.n 8 (.n 13 (.l 93) (.l 34)) (.n 7 (.n 6 (.n 9 (.l 24) (.n 13 (.l 20) (.l 84))) (.l 178)) (.l 122))) (.n 12 (.n 6 (.l 43) (.n 13 (.l 59) (.n 7 (.n 8 (.n 9 (.l 124) (.l 86)) (.l 178)) (.n 8 (.l 72) (.l 122))))) (.l 9)))) (.n 10 (.n 12 (.l 1) (.n 11 (.n 8 (.l 89) (.n 6 (.n 13 (.n 9 (.l 136) (.n 7 (.l 20) (.l 170))) (.l 84)) (.l 71))) (.l 9))) (.n 13 (.n 9 (.n 12 (.l 99) (.n 11 (.n 8 (.l 89) (.n 7 (.l 122) (.l 26))) (.l 9))) (.l 185)) (.l 138)))))))) (.n 0 (.n 3 (.n 2 (.n 4 (.n 5 (.n 9 (.n 13 (.n 6 (.l 75) (.n 8 (.n 11 (.l 167) (.n 12 (.n 7 (.l 23) (.n 10 (.l 10) (.l 37))) (.l 25))) (.l 55))) (.l 2)) (.n 10 (.n 7 (.n 6 (.l 45) (.l 29)) (.l 10)) (.n 13 (.n 11 (.n 6 (.n 7 (.l 45) (.n 8 (.n 12 (.l 88) (.l 69)) (.l 53))) (.n 8 (.l 174) (.l 55))) (.l 37)) (.l 7)))) (.n 9 (.n 13 (.n 11 (.n 6 (.l 75) (.n 8 (.l 125) (.l 55))) (.l 36)) (.l 2)) (.n 12 (.n 7 (.n 11 (.l 130) (.n 8 (.l 92) (.n 6 (.l 105) (.n 10 (.l 21) (.l 142))))) (.n 10 (.l 10) (.n 8 (.l 44) (.n 6 (.l 105) (.n 13 (.l 55) (.l 50)))))) (.l 5)))) (.n 5 (.l 13) (.n 9 (.n 13 (.n 11 (.n 8 (.l 167) (.n 7 (.n 6 (.l 94) (.n 12 (.n 10 (.l 21) (.l 88)) (.l 108))) (.l 83))) (.l 36)) (.l 2)) (.n 12 (.n 11 (.l 166) (.n 8 (.n 7 (.l 26) (.l 44)) (.n 13 (.n 7 (.n 10 (.n 6 (.l 22) (.l 21)) (.l 189)) (.l 83)) (.l 8)))) (.l 5))))) (.n 4 (.n 5 (.n 7 (.n 11 (.l 3) (.n 13 (.l 42) (.n 9 (.n 12 (.l 121) (.l 177)) (.n 12 (.l 58) (.n 6 (.n 10 (.n 8 (.l 96) (.l 88)) (.l 29)) (.l 103)))))) (.n 10 (.l 10) (.n 6 (.n 9 (.l 45) (.l 29)) (.n 11 (.l 6) (.n 9 (.n 13 (.n 12 (.l 121) (.n 8 (.l 25) (.l 21))) (.l 68)) (.l 103)))))) (.n 7 (.n 11 (.l 3) (.n 13 (.l 42) (.n 8 (.l 92) (.n 12 (.n 9 (.n 6 (.l 147) (.l 123)) (.l 58)) (.l 73))))) (.n 10 (.l 10) (.n 9 (.n 13 (.n 6 (.l 75) (.n 12 (.l 50) (.n 8 (.l 105) (.l 21)))) (.l 68)) (.n 12 (.n 6 (.l 29) (.n 13 (.l 50) (.n 8 (.l 105) (.n 11 (.l 142) (.l 123))))) (.l 5)))))) (.n 5 (.l 13) (.n 7 (.n 11 (.l 3) (.n 8 (.l 92) (.n 6 (.n 13 (.n 10 (.l 22) (.n 9 (.l 24) (.n 12 (.l 39) (.l 5)))) (.l 174)) (.l 123)))) (.n 9 (.n 8 (.l 26) (.n 12 (.n 11 (.l 9) (.n 13 (.l 39) (.n 6 (.l 174) (.l 123)))) (.l 44))) (.n 12 (.n 11 (.l 9) (.n 13 (.l 39) (.n 6 (.n 8 (.n 10 (.l 122) (.l 88)) (.l 174)) (.n 8 (.l 71) (.l 123))))) (.l 5))))))) (.n 4 (.n 5 (.n 6 (.n 8 (.l 0) (.n 2 (.n 10 (.n 7 (.n 9 (.n 12 (.n 13 (.l 63) (.l 52)) (.l 112)) (.l 45)) (.l 10)) (.l 161)) (.n 7 (.n 10 (.n 12 (.n 13 (.l 52) (.n 9 (.n 11 (.l 141) (.l 121)) (.l 112))) (.l 28)) (.n 9 (.n 13 (.n 12 (.l 52) (.l 82)) (.l 70)) (.l 47))) (.n 10 (.l 10) (.n 9 (.l 45) (.n 13 (.l 131) (.l 70))))))) (.n 2 (.n 10 (.n 7 (.n 8 (.n 12 (.l 28) (.n 13 (.l 55) (.n 9 (.l 112) (.l 77)))) (.n 12 (.n 13 (.n 9 (.l 63) (.l 131)) (.l 52)) (.l 27))) (.l 10)) (.n 13 (.n 11 (.n 8 (.l 55) (.n 12 (.n 9 (.l 63) (.l 131)) (.l 27))) (.l 37)) (.l 7))) (.n 11 (.l 6) (.n 13 (.l 38) (.n 9 (.n 7 (.n 10 (.l 66) (.n 12 (.l 121) (.l 157))) (.l 68)) (.l 103)))))) (.l 18)) (.n 5 (.n 6 (.n 8 (.l 0) (.n 2 (.n 13 (.n 11 (.n 10 (.n 7 (.n 9 (.n 12 (.l 63) (.l 69)) (.n 12 (.l 177) (.l 88))) (.n 12 (.n 9 (.l 63) (.l 177)) (.l 62))) (.l 161)) (.l 34)) (.l 8)) (.n 11 (.n 12 (.l 9) (.n 10 (.l 28) (.l 43))) (.n 9 (.l 167) (.n 7 (.n 10 (.n 12 (.l 98) (.l 28)) (.l 187)) (.n 13 (.l 20) (.n 10 (.n 12 (.l 98) (.l 28)) (.l 70)))))))) (.n 2 (.n 10 (.n 12 (.n 8 (.l 28) (.n 13 (.n 11 (.n 9 (.l 63) (.l 177)) (.l 34)) (.l 8))) (.l 43)) (.n 13 (.n 12 (.n 9 (.l 63) (.n 7 (.l 24) (.n 11 (.l 177) (.l 20)))) (.l 82)) (.l 7))) (.n 11 (.l 6) (.n 13 (.l 38) (.n 10 (.n 7 (.l 66) (.n 12 (.l 98) (.n 8 (.n 9 (.l 88) (.l 120)) (.l 28)))) (.l 182)))))) (.n 6 (.n 8 (.l 0) (.n 2 (.n 13 (.n 11 (.n 7 (.n 9 (.n 12 (.n 10 (.l 139) (.l 189)) (.l 108)) (.l 130)) (.l 83)) (.l 34)) (.l 8)) (.n 11 (.n 12 (.l 9) (.n 9 (.n 10 (.n 13 (.l 139) (.l 73)) (.l 43)) (.l 5))) (.l 123)))) (.n 9 (.n 8 (.n 12 (.n 2 (.n 7 (.n 11 (.l 109) (.n 10 (.l 98) (.n 13 (.l 183) (.l 170)))) (.l 41)) (.l 71)) (.l 91)) (.n 2 (.n 13 (.n 11 (.n 7 (.n 12 (.l 183) (.l 108)) (.l 83)) (.l 34)) (.l 8)) (.n 10 (.l 32) (.n 11 (.n 12 (.l 9) (.n 13 (.n 7 (.l 170) (.l 83)) (.l 73))) (.l 184))))) (.n 12 (.n 2 (.n 13 (.l 63) (.n 8 (.n 7 (.l 26) (.n 10 (.l 76) (.n 11 (.l 109) (.l 134)))) (.l 8))) (.n 11 (.l 9) (.n 13 (.l 39) (.n 8 (.l 71) (.n 10 (.l 32) (.n 7 (.l 187) (.l 134))))))) (.l 5))))))) (.n 2 (.n 3 (.n 4 (.n 5 (.n 9 (.n 13 (.n 6 (.l 11) (.n 11 (.l 6) (.n 10 (.l 30) (.l 37)))) (.l 2)) (.n 6 (.n 7 (.l 45) (.n 10 (.n 12 (.l 120) (.l 175)) (.n 12 (.l 57) (.n 13 (.n 11 (.n 8 (.l 97) (.l 87)) (.l 37)) (.l 101))))) (.n 11 (.l 6) (.n 10 (.n 13 (.l 30) (.n 7 (.n 12 (.l 120) (.n 8 (.l 23) (.l 25))) (.l 66))) (.n 13 (.l 37) (.l 101)))))) (.l 14)) (.n 5 (.n 9 (.n 13 (.n 8 (.l 8) (.n 10 (.l 140) (.n 12 (.l 111) (.l 99)))) (.l 2)) (.n 12 (.n 10 (.l 120) (.l 111)) (.l 152))) (.n 9 (.n 13 (.n 12 (.l 5) (.n 8 (.l 8) (.n 11 (.l 40) (.l 39)))) (.l 2)) (.n 8 (.n 13 (.l 8) (.n 7 (.l 35) (.n 12 (.l 73) (.l 168)))) (.n 7 (.n 13 (.n 6 (.n 11 (.n 12 (.l 100) (.l 40)) (.l 186)) (.n 10 (.n 12 (.l 21) (.n 11 (.l 40) (.l 39))) (.l 24))) (.l 35)) (.n 11 (.n 12 (.l 100) (.l 40)) (.n 13 (.l 65) (.n 12 (.n 10 (.n 6 (.l 87) (.l 21)) (.l 82)) (.l 168))))))))) (.n 4 (.n 5 (.n 10 (.n 6 (.n 9 (.l 11) (.n 7 (.l 45) (.n 8 (.l 94) (.n 12 (.n 13 (.l 146) (.l 124)) (.l 72))))) (.n 11 (.l 6) (.n 7 (.n 13 (.l 76) (.n 12 (.l 52) (.n 8 (.l 106) (.l 25)))) (.l 66)))) (.n 12 (.n 6 (.l 57) (.n 11 (.l 6) (.n 13 (.l 37) (.n 7 (.l 52) (.n 8 (.l 106) (.n 9 (.l 141) (.l 124))))))) (.l 1))) (.n 10 (.n 9 (.n 12 (.l 5) (.n 6 (.l 11) (.n 8 (.l 32) (.l 27)))) (.n 6 (.n 8 (.l 94) (.n 13 (.n 11 (.n 7 (.l 20) (.l 176)) (.l 22)) (.l 124))) (.n 8 (.l 32) (.n 12 (.n 7 (.l 41) (.n 13 (.l 176) (.l 124))) (.l 27))))) (.n 12 (.n 9 (.l 5) (.n 7 (.l 41) (.n 6 (.l 57) (.n 8 (.n 13 (.n 11 (.l 123) (.l 87)) (.l 73)) (.n 13 (.l 176) (.l 124)))))) (.l 1)))) (.n 5 (.l 17) (.n 10 (.n 9 (.n 12 (.l 5) (.n 8 (.l 90) (.n 7 (.n 6 (.n 11 (.l 135) (.n 13 (.l 22) (.l 170))) (.l 85)) (.l 72)))) (.n 6 (.n 11 (.n 12 (.l 100) (.n 8 (.l 90) (.n 13 (.l 124) (.l 34)))) (.l 186)) (.l 137))) (.n 12 (.n 9 (.l 5) (.n 7 (.l 41) (.n 11 (.l 100) (.n 13 (.l 65) (.n 8 (.l 73) (.n 6 (.l 186) (.l 137))))))) (.l 1)))))) (.n 3 (.n 4 (.n 5 (.l 19) (.n 7 (.n 9 (.n 12 (.l 5) (.n 8 (.n 11 (.n 13 (.n 10 (.l 64) (.l 144)) (.l 42)) (.l 56)) (.l 33))) (.n 6 (.n 8 (.l 162) (.n 10 (.n 13 (.n 11 (.l 142) (.l 22)) (.l 115)) (.l 118))) (.l 11))) (.n 11 (.n 9 (.l 130) (.n 6 (.n 10 (.n 13 (.n 12 (.l 50) (.l 64)) (.l 115)) (.l 49)) (.l 11))) (.l 3)))) (.n 5 (.n 7 (.n 10 (.n 11 (.n 12 (.l 9) (.n 8 (.n 6 (.n 9 (.l 69) (.l 145)) (.l 79)) (.l 40))) (.n 6 (.n 12 (.l 51) (.n 9 (.l 69) (.l 145))) (.n 13 (.l 30) (.n 9 (.l 114) (.l 35))))) (.n 13 (.n 12 (.n 11 (.l 9) (.n 6 (.l 48) (.n 9 (.l 114) (.l 81)))) (.l 64)) (.l 7))) (.n 11 (.n 12 (.l 9) (.n 8 (.n 6 (.n 9 (.l 69) (.l 145)) (.l 79)) (.l 40))) (.l 3))) (.n 13 (.n 7 (.n 9 (.n 12 (.l 5) (.n 10 (.l 64) (.n 6 (.l 24) (.n 8 (.l 173) (.l 21))))) (.n 11 (.n 12 (.l 9) (.n 8 (.n 10 (.l 64) (.l 173)) (.l 40))) (.l 36))) (.n 11 (.n 12 (.l 9) (.n 8 (.n 10 (.l 64) (.l 173)) (.l 40))) (.l 3))) (.l 153)))) (.n 4 (.n 5 (.n 10 (.n 12 (.l 1) (.n 8 (.n 7 (.n 11 (.l 56) (.l 143)) (.l 78)) (.l 28))) (.n 13 (.n 6 (.n 8 (.l 161) (.n 11 (.n 7 (.n 9 (.l 141) (.l 20)) (.l 113)) (.l 117))) (.n 9 (.n 11 (.n 7 (.n 12 (.l 52) (.l 56)) (.l 113)) (.l 38)) (.l 11))) (.l 7))) (.n 7 (.n 10 (.n 12 (.l 1) (.n 11 (.l 56) (.n 8 (.l 171) (.n 13 (.n 6 (.l 22) (.n 9 (.l 33) (.l 11))) (.l 25))))) (.n 9 (.n 12 (.l 5) (.n 8 (.n 11 (.l 56) (.l 171)) (.l 33))) (.l 47))) (.l 155))) (.n 5 (.n 6 (.n 10 (.n 12 (.l 1) (.n 8 (.n 9 (.l 69) (.l 172)) (.l 28))) (.n 13 (.n 11 (.n 12 (.l 9) (.n 9 (.l 69) (.n 7 (.l 20) (.n 8 (.l 161) (.l 23))))) (.l 48)) (.l 7))) (.l 156)) (.l 15))))))

end PK

-- ===== CheckCov =====
namespace PK
theorem triOK : coverOK 3 6 triI (triRaw.map (polyPG 3 6)) triTree = true := by decide +kernel
theorem linOK5 : coverOK 5 1 (linI 5 (List.range linR5)) (linRaw5.map (linPG 5 (List.range linR5))) linTree5 = true := by decide +kernel
theorem linOK7 : coverOK 7 1 (linI 7 (List.range linR7)) (linRaw7.map (linPG 7 (List.range linR7))) linTree7 = true := by decide +kernel
theorem linOK11 : coverOK 11 1 (linI 11 (List.range linR11)) (linRaw11.map (linPG 11 (List.range linR11))) linTree11 = true := by decide +kernel
theorem linOK13 : coverOK 13 1 (linI 13 (List.range linR13)) (linRaw13.map (linPG 13 (List.range linR13))) linTree13 = true := by decide +kernel
theorem linOK17 : coverOK 17 1 (linI 17 (List.range linR17)) (linRaw17.map (linPG 17 (List.range linR17))) linTree17 = true := by decide +kernel
theorem linOK19 : coverOK 19 1 (linI 19 (List.range linR19)) (linRaw19.map (linPG 19 (List.range linR19))) linTree19 = true := by decide +kernel
theorem linOK23 : coverOK 23 1 (linI 23 (List.range linR23)) (linRaw23.map (linPG 23 (List.range linR23))) linTree23 = true := by decide +kernel
theorem linOK31 : coverOK 31 1 (linI 31 (List.range linR31)) (linRaw31.map (linPG 31 (List.range linR31))) linTree31 = true := by decide +kernel
theorem linOK43 : coverOK 43 1 (linI 43 (List.range linR43)) (linRaw43.map (linPG 43 (List.range linR43))) linTree43 = true := by decide +kernel
theorem linOK47 : coverOK 47 1 (linI 47 (List.range linR47)) (linRaw47.map (linPG 47 (List.range linR47))) linTree47 = true := by decide +kernel
theorem linOK67 : coverOK 67 1 (linI 67 (List.range linR67)) (linRaw67.map (linPG 67 (List.range linR67))) linTree67 = true := by decide +kernel
end PK

-- ===== CheckParker =====
namespace PK
theorem pkm3 : parkerM 3 1 [0] = true := by decide +kernel
theorem pkm5 : parkerM 5 1 [0] = true := by decide +kernel
theorem pkm7 : parkerM 7 1 [0] = true := by decide +kernel
theorem pkm11 : parkerM 11 1 [0] = true := by decide +kernel
theorem pkm13 : parkerM 13 1 [0] = true := by decide +kernel
theorem pkm17 : parkerM 17 1 [0] = true := by decide +kernel
theorem pkm19 : parkerM 19 1 [0] = true := by decide +kernel
theorem pkm23 : parkerM 23 1 [0] = true := by decide +kernel
theorem pkm31 : parkerM 31 1 [0] = true := by decide +kernel
theorem pkm43 : parkerM 43 1 [0] = true := by decide +kernel
theorem pkm47 : parkerM 47 1 [0] = true := by decide +kernel
theorem pkm67 : parkerM 67 1 [0] = true := by decide +kernel
theorem pkm9 : modelsOK 3 2 [2] = true := by decide +kernel
theorem pkm25 : modelsOK 5 2 [2, 3] = true := by decide +kernel
theorem pkm27 : modelsOK 3 3 [2, 13] = true := by decide +kernel
theorem p3_243 : parker3 5 [2, 1, 0, 0, 0] ys1_243 cs1_243 ysN_243 csN_243 = true := by decide +kernel
end PK

-- ===== Main =====
namespace PK
open OMA.S_oeis_a308838

section
variable {p : ℕ} [hpf : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]

/-- a covering certificate gives a witness, using a generator as generic element -/
theorem not_parker_cov (hp2 : p ≠ 2) {D : ℕ} {I : List (List ℕ)} {cat : List PG} {t : DT}
    (hcov : coverOK p D I cat t = true) {k : ℕ} (hq : Fintype.card F = p ^ k) (hk : Odd k)
    (hDk : D + 1 ≤ k) : ¬ IsParker F := by
  obtain ⟨g, hg⟩ := exists_gen (F := F)
  apply not_parker_of_cover hp2 hcov hq hk g
  intro l hl hnz
  exact generic_of_generator hq g hg l (by omega) hnz

theorem lin_cases (hp : p ∈ Lp) (hp3 : p ≠ 3) (hp2 : p ≠ 2) {k : ℕ} (hq : Fintype.card F = p ^ k)
    (hk : Odd k) (hk3 : 2 ≤ k) : ¬ IsParker F := by
  simp only [Lp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hp3
  · exact not_parker_cov hp2 linOK5 hq hk hk3
  · exact not_parker_cov hp2 linOK7 hq hk hk3
  · exact not_parker_cov hp2 linOK11 hq hk hk3
  · exact not_parker_cov hp2 linOK13 hq hk hk3
  · exact not_parker_cov hp2 linOK17 hq hk hk3
  · exact not_parker_cov hp2 linOK19 hq hk hk3
  · exact not_parker_cov hp2 linOK23 hq hk hk3
  · exact not_parker_cov hp2 linOK31 hq hk hk3
  · exact not_parker_cov hp2 linOK43 hq hk hk3
  · exact not_parker_cov hp2 linOK47 hq hk hk3
  · exact not_parker_cov hp2 linOK67 hq hk hk3

theorem Lp_known : ∀ q ∈ Lp, q ∈ known := by decide

theorem small_prime_in_Lp (hp2 : p ≠ 2) (h : p ≤ 13) : p ∈ Lp := by
  have hpr := hpf.out
  interval_cases p <;> first | exact absurd rfl hp2 | decide | (exfalso; norm_num at hpr; done)

/-- the direction `card ∉ known → ¬ Parker` -/
theorem not_parker_char (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) (hq : Fintype.card F = p ^ k)
    (hnot : p ^ k ∉ known) : ¬ IsParker F := by
  by_cases hpL : p ∈ Lp
  · rcases Nat.even_or_odd k with hke | hko
    · by_cases hp11 : 11 ≤ p
      · obtain ⟨c, x, y, h⟩ := even_good_big hp2 hp11 hq hke
        exact not_parker_of_good h
      · obtain ⟨m, rfl⟩ := hke
        by_cases hm : 2 ≤ m
        · rw [← two_mul] at hq
          obtain ⟨c, x, y, h⟩ := even_good_small hp2 hm hq
          exact not_parker_of_good h
        · have hm1 : m = 1 := by omega
          subst hm1
          simp only [Lp, List.mem_cons, List.not_mem_nil, or_false] at hpL
          rcases hpL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (exfalso; apply hnot; decide) | omega |
              (obtain ⟨c, x, y, h⟩ := f49_good (F := F) (by rw [hq]; norm_num); exact not_parker_of_good h)
    · by_cases hp3 : p = 3
      · subst hp3
        have hk7 : 7 ≤ k := by
          obtain ⟨j, rfl⟩ := hko
          by_contra hlt
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl <;> exact hnot (by decide)
        exact not_parker_cov hp2 triOK hq hko hk7
      · have hk3 : 2 ≤ k := by
          by_contra hlt
          have : k = 1 := by omega
          subst this; exact hnot (by rw [pow_one]; exact Lp_known p hpL)
        exact lin_cases hpL hp3 hp2 hq hko hk3
  · have h13 : 13 < p := by
      by_contra h; exact hpL (small_prime_in_Lp hp2 (by omega))
    obtain ⟨c, x, y, h⟩ := prime_good p h13 hpL
    exact not_parker_of_good (good_map (ι p F) (ι p F).injective h)

theorem known_cases (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (h : p ^ k ∈ known) :
    (p, k) ∈ [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (43, 1),
      (47, 1), (67, 1), (3, 2), (5, 2), (3, 3), (3, 5)] ∨ p ∈ [9, 25, 27, 243] := by
  have hq : p ^ k ≤ 243 := by
    have : ∀ q ∈ known, q ≤ 243 := by decide
    exact this _ h
  have hpq : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  have hkq : k < 2 ^ k := Nat.lt_two_pow_self
  have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
  have hk8 : k < 9 := by
    by_contra hk9
    have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key : (List.range 244).all (fun p => (List.range 9).all (fun k =>
      !(1 ≤ k && 2 ≤ p) || !decide (p ^ k ∈ known) ||
      (List.elem (p, k) [(3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1),
        (43, 1), (47, 1), (67, 1), (3, 2), (5, 2), (3, 3), (3, 5)]) ||
      (List.elem p [9, 25, 27, 243]))) = true := by decide +kernel
  rw [List.all_eq_true] at key
  have := key p (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at this
  have := this k (List.mem_range.mpr hk8)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.elem_eq_mem, decide_eq_true_eq] at this
  rcases this with ((⟨h1 | h1⟩ | h1) | h1) | h1
  · simp at h1; omega
  · simp at h1; omega
  · exact absurd h h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- the direction `card ∈ known → Parker` -/
theorem parker_char (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) (hq : Fintype.card F = p ^ k)
    (hin : p ^ k ∈ known) : IsParker F := by
  have hpr := hpf.out
  rcases known_cases p k hpr.two_le hk hin with h | h
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm3
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm5
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm7
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm11
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm13
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm17
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm19
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm23
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm31
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm43
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm47
    · exact parker_of_prime hp2 (by rw [hq, pow_one]) pkm67
    · exact parker_of_models hp2 2 (by norm_num) _ pkm9 hq
    · exact parker_of_models hp2 2 (by norm_num) _ pkm25 hq
    · exact parker_of_models hp2 3 (by norm_num) _ pkm27 hq
    · exact parker243 hq p3_243
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num at hpr

end

theorem main_PK : ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
    (IsParker F ↔ Fintype.card F ∈ known) := by
  intro F _ _ hch
  classical
  obtain ⟨p, hpch⟩ : ∃ p, ringChar F = p := ⟨_, rfl⟩
  haveI : CharP F p := ringChar.of_eq hpch
  have hp : p.Prime := CharP.char_is_prime F p
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rw [← hpch]; exact hch
  obtain ⟨n, -, hcard⟩ := FiniteField.card F p
  have hk : 1 ≤ (n : ℕ) := n.pos
  constructor
  · intro hP
    by_contra hnot
    rw [hcard] at hnot
    exact not_parker_char hp2 hk hcard hnot hP
  · intro hin
    rw [hcard] at hin
    exact parker_char hp2 hk hcard hin

end PK

theorem OMA.solution : type_of% @OMA.S_oeis_a308838.main := PK.main_PK
