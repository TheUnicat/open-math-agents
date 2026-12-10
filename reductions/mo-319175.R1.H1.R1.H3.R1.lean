import OMAReductions.R_mo_319175_R1_H1_R1

-- Reduction mo-319175.R1.H1.R1.H3.R1 of step H3 (middle primes) of mo-319175.R1.H1.R1
-- Credit: @TheUnicat
-- Each H becomes its own step once this file is accepted.
--
-- The middle-prime bound is derived from two standard statements.
--
-- H1 (Balog-Szemeredi-Gowers, dense form, for a slanted sum mu x + nu y in Z[i]): a dense graph
--   G in P x Q whose slanted sums lie in a small set contains a dense subgraph on P' x Q' with
--   mu P' + nu Q' small; all losses are powers kappa^c of the density parameter.
-- H2 (Chebyshev for Gaussian primes): the number of Gaussian primes of norm at most 2^(j+1) is
--   at most C 2^j / j.
--
-- Sketch of main. A prime p with many hits (multiples of p^2) in a window of the path gives, by
-- a pigeonhole on difference vectors, either three collinear hits or a non-rectangular
-- parallelogram of hits: a copy of a small lattice pattern scaled by p^2. In cells of side
-- about sqrt N(p), copies for different primes give a graph on which the difference is
-- injective and two slanted sums are small. H1, the Pluennecke-Ruzsa inequality and Ruzsa's
-- triangle inequality then bound the number of such primes per window (core_dilates,
-- pattern_bound, pattern_few, window_count). Primes with few hits per window are counted with
-- H2, and the scales are summed (scale_bound, series_bound, middle_primes).

namespace OMA.R_mo_319175_R1_H1_R1_H3_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ (μ ν : GaussianInt), μ ≠ 0 → ν ≠ 0 → ∀ (n : ℕ) (κ : ℚ≥0), 2 ≤ κ →
    ∀ (P Q : Finset GaussianInt), #P ≤ n → #Q ≤ n →
    ∀ G : Finset (GaussianInt × GaussianInt), G ⊆ P ×ˢ Q → (n : ℚ≥0) ^ 2 ≤ κ * #G →
    ∀ S : Finset GaussianInt, (#S : ℚ≥0) ≤ κ * n → (∀ p ∈ G, μ * p.1 + ν * p.2 ∈ S) →
    ∃ P' ⊆ P, ∃ Q' ⊆ Q,
      (n : ℚ≥0) ^ 2 ≤ κ ^ c * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) ∧
      (#(P'.image (AddMonoidHom.mulLeft μ) + Q'.image (AddMonoidHom.mulLeft ν)) : ℚ≥0) ≤
        κ ^ c * n

def H2 : Prop :=
  ∃ C : ℕ, ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
    Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞)

section Part0

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Plünnecke–Ruzsa in the form used below. -/
lemma pr_bound {X Y : Finset G} (hX : X.Nonempty) (α : ℚ≥0)
    (h : (#(X + Y) : ℚ≥0) ≤ α * #X) (m n : ℕ) :
    (#(m • Y - n • Y) : ℚ≥0) ≤ α ^ (m + n) * #X := by
  have hX0 : (0 : ℚ≥0) < #X := by exact_mod_cast hX.card_pos
  refine (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX Y m n).trans ?_
  gcongr
  exact (div_le_iff₀ hX0).2 h

/-- Mixed sums of iterated sumsets of two sets with small sumset. -/
lemma mixed_bound {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) (α : ℚ≥0)
    (h1 : (#(X + Y) : ℚ≥0) ≤ α * #X) (h2 : (#(X + Y) : ℚ≥0) ≤ α * #Y) (k k' l l' : ℕ) :
    (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) ≤ α ^ (k + k' + l + l' + 3) * #Y := by
  have hX0 : (0 : ℚ≥0) < #X := by exact_mod_cast hX.card_pos
  have hY0 : (0 : ℚ≥0) < #Y := by exact_mod_cast hY.card_pos
  have h2' : (#(Y + X) : ℚ≥0) ≤ α * #Y := by rwa [add_comm]
  -- step 2: X + (l'Y - lY)
  have s2 : (#(X + (l' • Y - l • Y)) : ℚ≥0) ≤ α ^ (l + l' + 2) * #X := by
    have t := ruzsa_triangle_inequality_add_add_add X Y (l' • Y - l • Y)
    have e : Y + (l' • Y - l • Y) = (l' + 1) • Y - l • Y := by
      rw [succ_nsmul, add_comm (l' • Y) Y, add_sub_assoc]
    rw [e] at t
    have t' : (#(X + (l' • Y - l • Y)) : ℚ≥0) * #Y ≤ #(X + Y) * #((l' + 1) • Y - l • Y) := by
      exact_mod_cast t
    have p := pr_bound hX α h1 (l' + 1) l
    have : (#(X + (l' • Y - l • Y)) : ℚ≥0) * #Y ≤ (α ^ (l + l' + 2) * #X) * #Y :=
      calc (#(X + (l' • Y - l • Y)) : ℚ≥0) * #Y
          ≤ #(X + Y) * #((l' + 1) • Y - l • Y) := t'
        _ ≤ (α * #Y) * (α ^ (l' + 1 + l) * #X) := mul_le_mul' h2 p
        _ = (α ^ (l + l' + 2) * #X) * #Y := by ring
    exact le_of_mul_le_mul_right this hY0
  -- step 1
  have t := ruzsa_triangle_inequality_sub_add_add (k • X - k' • X) X (l' • Y - l • Y)
  have e : k • X - k' • X + X = (k + 1) • X - k' • X := by
    rw [succ_nsmul, sub_add_eq_add_sub]
  rw [e, add_comm (l' • Y - l • Y) X] at t
  have t' : (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) * #X ≤
      #((k + 1) • X - k' • X) * #(X + (l' • Y - l • Y)) := by exact_mod_cast t
  have p := pr_bound hY α h2' (k + 1) k'
  have : (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) * #X ≤
      (α ^ (k + k' + l + l' + 3) * #Y) * #X :=
    calc (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) * #X
        ≤ #((k + 1) • X - k' • X) * #(X + (l' • Y - l • Y)) := t'
      _ ≤ (α ^ (k + 1 + k') * #Y) * (α ^ (l + l' + 2) * #X) := mul_le_mul' p s2
      _ = (α ^ (k + k' + l + l' + 3) * #Y) * #X := by ring
  exact le_of_mul_le_mul_right this hX0

lemma zsmul_split (p : ℤ) (a : G) : p • a = p.toNat • a - (-p).toNat • a := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg p]
  rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]

/-- Integer combinations of two elements of `X` and one of `Y` lie in a mixed sumset. -/
lemma signed_mem {X Y : Finset G} {a a' b : G} (ha : a ∈ X) (ha' : a' ∈ X) (hb : b ∈ Y)
    (p p' q : ℤ) :
    p • a + p' • a' + q • b ∈
      ((p.toNat + p'.toNat) • X - ((-p).toNat + (-p').toNat) • X) -
        ((-q).toNat • Y - q.toNat • Y) := by
  have e : p • a + p' • a' + q • b =
      ((p.toNat • a + p'.toNat • a') - ((-p).toNat • a + (-p').toNat • a')) -
        ((-q).toNat • b - q.toNat • b) := by
    rw [zsmul_split p a, zsmul_split p' a', zsmul_split q b]
    abel
  rw [e, add_nsmul, add_nsmul]
  exact sub_mem_sub
    (sub_mem_sub (add_mem_add (nsmul_mem_nsmul ha) (nsmul_mem_nsmul ha'))
      (add_mem_add (nsmul_mem_nsmul ha) (nsmul_mem_nsmul ha')))
    (sub_mem_sub (nsmul_mem_nsmul hb) (nsmul_mem_nsmul hb))

/-- Cardinality bound for the set of integer combinations `p a + p' a' + q b`. -/
lemma signed_bound {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) (α : ℚ≥0)
    (h1 : (#(X + Y) : ℚ≥0) ≤ α * #X) (h2 : (#(X + Y) : ℚ≥0) ≤ α * #Y) (p p' q : ℤ)
    (T : Finset G)
    (hT : ∀ t ∈ T, ∃ a ∈ X, ∃ a' ∈ X, ∃ b ∈ Y, t = p • a + p' • a' + q • b) :
    (#T : ℚ≥0) ≤ α ^ (p.natAbs + p'.natAbs + q.natAbs + 3) * #Y := by
  have hsub : T ⊆ ((p.toNat + p'.toNat) • X - ((-p).toNat + (-p').toNat) • X) -
      ((-q).toNat • Y - q.toNat • Y) := by
    intro t ht
    obtain ⟨a, ha, a', ha', b, hb, rfl⟩ := hT t ht
    exact signed_mem ha ha' hb p p' q
  have hc : (#T : ℚ≥0) ≤ #(((p.toNat + p'.toNat) • X - ((-p).toNat + (-p').toNat) • X) -
      ((-q).toNat • Y - q.toNat • Y)) := by exact_mod_cast card_le_card hsub
  have hexp : p.toNat + p'.toNat + ((-p).toNat + (-p').toNat) + q.toNat + (-q).toNat + 3 =
      p.natAbs + p'.natAbs + q.natAbs + 3 := by omega
  rw [← hexp]
  exact hc.trans (mixed_bound hX hY α h1 h2 _ _ _ _)

section Ring

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]

lemma mem_dil {t x : R} {X : Finset R} : x ∈ (Finset.image (AddMonoidHom.mulLeft t) X) ↔ ∃ z ∈ X, t * z = x := by
  simp

lemma card_dil {t : R} (ht : t ≠ 0) (X : Finset R) : #((Finset.image (AddMonoidHom.mulLeft t) X)) = #X :=
  card_image_of_injective _ (mul_right_injective₀ ht)

lemma dil_add (t : R) (X Y : Finset R) : (Finset.image (AddMonoidHom.mulLeft t) (X + Y)) = (Finset.image (AddMonoidHom.mulLeft t) X) + (Finset.image (AddMonoidHom.mulLeft t) Y) :=
  image_add _

lemma dil_sub (t : R) (X Y : Finset R) : (Finset.image (AddMonoidHom.mulLeft t) (X - Y)) = (Finset.image (AddMonoidHom.mulLeft t) X) - (Finset.image (AddMonoidHom.mulLeft t) Y) :=
  image_image₂_distrib (fun a b => map_sub (AddMonoidHom.mulLeft t) a b)

lemma dil_dil (s t : R) (X : Finset R) : (Finset.image (AddMonoidHom.mulLeft s) ((Finset.image (AddMonoidHom.mulLeft t) X))) = (Finset.image (AddMonoidHom.mulLeft (s * t)) X) := by
  rw [image_image]
  congr 1
  ext z
  simp [mul_assoc]

/-- **Core step.** If `μ₁ P + ν₁ Q` and `μ₂ P + ν₂ Q` are small and the three products
`μ₁ μ₂`, `μ₂ ν₁`, `μ₁ ν₂` satisfy an integer relation `D μ₁ μ₂ = x μ₂ ν₁ + y μ₁ ν₂`, then the
difference set `Q - P` is small. -/
theorem core_dilates {P Q : Finset R} (hP : P.Nonempty) (hQ : Q.Nonempty)
    {μ₁ ν₁ μ₂ ν₂ : R} (hμ₁ : μ₁ ≠ 0) (hν₁ : ν₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hν₂ : ν₂ ≠ 0) (α : ℚ≥0)
    (h1P : (#((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) : ℚ≥0) ≤ α * #P)
    (h2Q : (#((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) : ℚ≥0) ≤ α * #Q)
    {D x y : ℤ} (hD : D ≠ 0)
    (hrel : (D : R) * (μ₁ * μ₂) = x * (μ₂ * ν₁) + y * (μ₁ * ν₂)) :
    (#(Q - P) : ℚ≥0) ≤ α ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P := by
  have hγ0 : μ₁ * μ₂ ≠ 0 := mul_ne_zero hμ₁ hμ₂
  have hβ₁0 : μ₂ * ν₁ ≠ 0 := mul_ne_zero hμ₂ hν₁
  have hβ₂0 : μ₁ * ν₂ ≠ 0 := mul_ne_zero hμ₁ hν₂
  have hP0 : (0 : ℚ≥0) < #P := by exact_mod_cast hP.card_pos
  have hQ0 : (0 : ℚ≥0) < #Q := by exact_mod_cast hQ.card_pos
  have A1 : #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) = #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) := by
    rw [← card_dil hμ₂ ((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)), dil_add, dil_dil, dil_dil, mul_comm μ₂ μ₁]
  have A2 : #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P) + (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) = #((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) := by
    rw [← card_dil hμ₁ ((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)), dil_add, dil_dil, dil_dil]
  have B : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) ≤ α ^ 2 * #Q := by
    have t := ruzsa_triangle_inequality_sub_add_add ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P))
      ((Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q))
    rw [add_comm ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)), add_comm ((Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)), A1, A2, card_dil hγ0] at t
    have t' : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) * #P ≤
        #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) := by exact_mod_cast t
    have : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) * #P ≤ (α ^ 2 * #Q) * #P :=
      calc (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) * #P
          ≤ #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) := t'
        _ ≤ (α * #P) * (α * #Q) := mul_le_mul' h1P h2Q
        _ = (α ^ 2 * #Q) * #P := by ring
    exact le_of_mul_le_mul_right this hP0
  have hX : ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)).Nonempty := hQ.image _
  have hY : (-(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)).Nonempty := (hQ.image _).neg
  have cX : #((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) = #Q := card_dil hβ₁0 Q
  have cY : #(-(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) = #Q := by rw [card_neg, card_dil hβ₂0]
  have hs : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) + -(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) ≤ α ^ 2 * #((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) := by
    rw [← sub_eq_add_neg, cX]; exact B
  have hs' : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) + -(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) ≤
      α ^ 2 * #(-(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) := by
    rw [← sub_eq_add_neg, cY]; exact B
  have hDR : (D : R) ≠ 0 := by exact_mod_cast hD
  have C := signed_bound hX hY (α ^ 2) hs hs' x D (-y)
    ((Finset.image (AddMonoidHom.mulLeft (D : R)) ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)))) (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_dil.1 ht
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hs
      obtain ⟨z, hz, rfl⟩ := mem_dil.1 hu
      obtain ⟨z', hz', rfl⟩ := mem_dil.1 hv
      refine ⟨(μ₂ * ν₁) * z, mem_dil.2 ⟨z, hz, rfl⟩, (μ₂ * ν₁) * z', mem_dil.2 ⟨z', hz', rfl⟩,
        -((μ₁ * ν₂) * z), neg_mem_neg (mem_dil.2 ⟨z, hz, rfl⟩), ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination z * hrel)
  rw [card_dil hDR, cY, Int.natAbs_neg] at C
  have t := ruzsa_triangle_inequality_sub_add_add ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q)) ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q))
    ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P))
  rw [← dil_sub, card_dil hγ0, cX, A1] at t
  have t' : (#(Q - P) : ℚ≥0) * #Q ≤
      #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) := by exact_mod_cast t
  have : (#(Q - P) : ℚ≥0) * #Q ≤
      (α ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P) * #Q :=
    calc (#(Q - P) : ℚ≥0) * #Q
        ≤ #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) := t'
      _ ≤ ((α ^ 2) ^ (x.natAbs + D.natAbs + y.natAbs + 3) * #Q) * (α * #P) := mul_le_mul' C h1P
      _ = (α ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P) * #Q := by ring
  exact le_of_mul_le_mul_right this hQ0

end Ring

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]

lemma dil_subset {t : R} {X Y : Finset R} (h : X ⊆ Y) : (Finset.image (AddMonoidHom.mulLeft t) X) ⊆ (Finset.image (AddMonoidHom.mulLeft t) Y) :=
  image_subset_image h

/-- **Abstract pattern lemma.** -/
theorem pattern_bound {c : ℕ} (hc : 1 ≤ c) (hB : (∀ (μ_ ν_ : R), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset R), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (R × R), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset R, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c * n_))
    {μ₁ ν₁ μ₂ ν₂ : R} (hμ₁ : μ₁ ≠ 0) (hν₁ : ν₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hν₂ : ν₂ ≠ 0)
    {D x y : ℤ} (hD : D ≠ 0)
    (hrel : (D : R) * (μ₁ * μ₂) = x * (μ₂ * ν₁) + y * (μ₁ * ν₂))
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    {P : Finset R} (hP : #P ≤ n) {G : Finset (R × R)} (hG : G ⊆ P ×ˢ P)
    (hinj : Set.InjOn (fun p : R × R => p.2 - p.1) (G : Set (R × R)))
    {S₁ S₂ : Finset R} (hS₁ : (#S₁ : ℚ≥0) ≤ κ * n) (hS₂ : (#S₂ : ℚ≥0) ≤ κ * n)
    (h₁ : ∀ p ∈ G, μ₁ * p.1 + ν₁ * p.2 ∈ S₁) (h₂ : ∀ p ∈ G, μ₂ * p.1 + ν₂ * p.2 ∈ S₂)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #G) :
    (n : ℚ≥0) ≤ κ ^ (c ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) := by
  have hκ1 : (1 : ℚ≥0) ≤ κ := le_trans (by norm_num) hκ
  have hn0 : (0 : ℚ≥0) < n := by exact_mod_cast hn
  -- first application
  obtain ⟨P', hP', Q', hQ', hd1, hs1⟩ := hB μ₁ ν₁ hμ₁ hν₁ n κ hκ P P hP hP G hG hdense S₁ hS₁ h₁
  -- second application, with κ ^ c
  have hκc : (2 : ℚ≥0) ≤ κ ^ c := le_trans hκ (le_self_pow₀ hκ1 (by omega))
  have hκκ : κ ≤ κ ^ c := le_self_pow₀ hκ1 (by omega)
  have hG'sub : G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q') ⊆ P' ×ˢ Q' := by
    intro p hp
    rw [mem_filter] at hp
    exact mem_product.2 hp.2
  obtain ⟨P'', hP'', Q'', hQ'', hd2, hs2⟩ := hB μ₂ ν₂ hμ₂ hν₂ n (κ ^ c) hκc P' Q'
    ((card_le_card hP').trans hP) ((card_le_card hQ').trans hP)
    (G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) hG'sub hd1 S₂
    (hS₂.trans (by gcongr))
    (fun p hp => h₂ p (mem_of_mem_filter p hp))
  -- the final graph
  set G'' := (G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')).filter (fun p => p.1 ∈ P'' ∧ p.2 ∈ Q'')
    with hG''
  have hG''G : G'' ⊆ G := fun p hp => mem_of_mem_filter p (mem_of_mem_filter p hp)
  have hG''sub : G'' ⊆ P'' ×ˢ Q'' := by
    intro p hp
    rw [hG'', mem_filter] at hp
    exact mem_product.2 hp.2
  have hpow : (κ ^ c) ^ c = κ ^ (c ^ 2) := by rw [← pow_mul, pow_two]
  rw [hpow] at hd2 hs2
  have hκc2 : (0 : ℚ≥0) < κ ^ (c ^ 2) := pow_pos (lt_of_lt_of_le (by norm_num) hκ1) _
  have hG''pos : (0 : ℚ≥0) < #G'' := by
    by_contra h
    have h0 : (#G'' : ℚ≥0) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [h0, mul_zero] at hd2
    exact absurd hd2 (not_le.2 (pow_pos hn0 2))
  have hcardG : (#G'' : ℚ≥0) ≤ #P'' * #Q'' := by
    have := card_le_card hG''sub
    rw [card_product] at this
    exact_mod_cast this
  have hP''n : (#P'' : ℚ≥0) ≤ n := by exact_mod_cast ((card_le_card hP'').trans ((card_le_card hP').trans hP))
  have hQ''n : (#Q'' : ℚ≥0) ≤ n := by exact_mod_cast ((card_le_card hQ'').trans ((card_le_card hQ').trans hP))
  have hP''ne : P''.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hcardG
    simp [hcardG] at hG''pos
  have hQ''ne : Q''.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hcardG
    simp [hcardG] at hG''pos
  -- lower bounds for the sizes of P'' and Q''
  have hPlow : (n : ℚ≥0) ≤ κ ^ (c ^ 2) * #P'' := by
    have : (n : ℚ≥0) * n ≤ (κ ^ (c ^ 2) * #P'') * n :=
      calc (n : ℚ≥0) * n = (n : ℚ≥0) ^ 2 := (pow_two _).symm
        _ ≤ κ ^ (c ^ 2) * #G'' := hd2
        _ ≤ κ ^ (c ^ 2) * (#P'' * #Q'') := by gcongr
        _ ≤ κ ^ (c ^ 2) * (#P'' * n) := by gcongr
        _ = (κ ^ (c ^ 2) * #P'') * n := by ring
    exact le_of_mul_le_mul_right this hn0
  have hQlow : (n : ℚ≥0) ≤ κ ^ (c ^ 2) * #Q'' := by
    have : (n : ℚ≥0) * n ≤ (κ ^ (c ^ 2) * #Q'') * n :=
      calc (n : ℚ≥0) * n = (n : ℚ≥0) ^ 2 := (pow_two _).symm
        _ ≤ κ ^ (c ^ 2) * #G'' := hd2
        _ ≤ κ ^ (c ^ 2) * (#P'' * #Q'') := by gcongr
        _ ≤ κ ^ (c ^ 2) * (n * #Q'') := by gcongr
        _ = (κ ^ (c ^ 2) * #Q'') * n := by ring
    exact le_of_mul_le_mul_right this hn0
  -- the two sumsets are small relative to P'' and Q''
  have hcc : κ ^ c ≤ κ ^ (c ^ 2) := pow_le_pow_right₀ hκ1 (by nlinarith)
  have hs1'' : (#((Finset.image (AddMonoidHom.mulLeft μ₁) P'') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q'')) : ℚ≥0) ≤ κ ^ (2 * c ^ 2) * #P'' := by
    have hsub : (Finset.image (AddMonoidHom.mulLeft μ₁) P'') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q'') ⊆ (Finset.image (AddMonoidHom.mulLeft μ₁) P') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q') :=
      add_subset_add (dil_subset hP'') (dil_subset hQ'')
    calc (#((Finset.image (AddMonoidHom.mulLeft μ₁) P'') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q'')) : ℚ≥0) ≤ #((Finset.image (AddMonoidHom.mulLeft μ₁) P') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q')) := by
          exact_mod_cast card_le_card hsub
      _ ≤ κ ^ c * n := hs1
      _ ≤ κ ^ (c ^ 2) * (κ ^ (c ^ 2) * #P'') := by gcongr
      _ = κ ^ (2 * c ^ 2) * #P'' := by ring
  have hs2'' : (#((Finset.image (AddMonoidHom.mulLeft μ₂) P'') + (Finset.image (AddMonoidHom.mulLeft ν₂) Q'')) : ℚ≥0) ≤ κ ^ (2 * c ^ 2) * #Q'' :=
    calc (#((Finset.image (AddMonoidHom.mulLeft μ₂) P'') + (Finset.image (AddMonoidHom.mulLeft ν₂) Q'')) : ℚ≥0) ≤ κ ^ (c ^ 2) * n := hs2
      _ ≤ κ ^ (c ^ 2) * (κ ^ (c ^ 2) * #Q'') := by gcongr
      _ = κ ^ (2 * c ^ 2) * #Q'' := by ring
  -- core step
  have hcore := core_dilates hP''ne hQ''ne hμ₁ hν₁ hμ₂ hν₂ (κ ^ (2 * c ^ 2)) hs1'' hs2'' hD hrel
  -- injectivity of the difference on G''
  have hGle : (#G'' : ℚ≥0) ≤ #(Q'' - P'') := by
    have himg : G''.image (fun p : R × R => p.2 - p.1) ⊆ Q'' - P'' := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      have := mem_product.1 (hG''sub hp)
      exact sub_mem_sub this.2 this.1
    have hcard : #(G''.image (fun p : R × R => p.2 - p.1)) = #G'' :=
      card_image_of_injOn (hinj.mono (by exact_mod_cast hG''G))
    rw [← hcard]
    exact_mod_cast card_le_card himg
  -- conclusion
  have hfin : (n : ℚ≥0) * n ≤
      κ ^ (c ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) * n :=
    calc (n : ℚ≥0) * n = (n : ℚ≥0) ^ 2 := (pow_two _).symm
      _ ≤ κ ^ (c ^ 2) * #G'' := hd2
      _ ≤ κ ^ (c ^ 2) * #(Q'' - P'') := by gcongr
      _ ≤ κ ^ (c ^ 2) *
          ((κ ^ (2 * c ^ 2)) ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P'') := by
        gcongr
      _ ≤ κ ^ (c ^ 2) *
          ((κ ^ (2 * c ^ 2)) ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * n) := by
        gcongr
      _ = κ ^ (c ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) * n := by
        rw [← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        ring
  exact le_of_mul_le_mul_right hfin hn0

/-- Cramer's rule in `ℤ[i]`. -/
lemma cramer (β₁ β₂ γ : GaussianInt) :
    (((β₁.re * β₂.im - β₁.im * β₂.re) : ℤ) : GaussianInt) * γ =
      (((γ.re * β₂.im - γ.im * β₂.re) : ℤ) : GaussianInt) * β₁ + (((β₁.re * γ.im - β₁.im * γ.re) : ℤ) : GaussianInt) * β₂ := by
  apply Zsqrtd.ext
  · simp; ring
  · simp; ring

/-- **Pattern lemma in `ℤ[i]`.** Pattern `0, a, b, c` with `(((a - c) b).re * ((a - b) c).im - ((a - c) b).im * ((a - b) c).re) ≠ 0`
(not concyclic, not collinear). Conditional on Balog–Szemerédi–Gowers. -/
theorem pattern_bound_gaussian {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {a b c : GaussianInt} (hab : a - b ≠ 0) (hb : b ≠ 0) (hac : a - c ≠ 0) (hc0 : c ≠ 0)
    (hD : (((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    {P : Finset GaussianInt} (hP : #P ≤ n) {G : Finset (GaussianInt × GaussianInt)}
    (hG : G ⊆ P ×ˢ P)
    (hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      (G : Set (GaussianInt × GaussianInt)))
    {S₁ S₂ : Finset GaussianInt} (hS₁ : (#S₁ : ℚ≥0) ≤ κ * n) (hS₂ : (#S₂ : ℚ≥0) ≤ κ * n)
    (h₁ : ∀ p ∈ G, (a - b) * p.1 + b * p.2 ∈ S₁) (h₂ : ∀ p ∈ G, (a - c) * p.1 + c * p.2 ∈ S₂)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #G) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * (((((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)).natAbs + 3) + 1) + 1)) :=
  pattern_bound hc hB hab hb hac hc0 hD (cramer ((a - c) * b) ((a - b) * c) ((a - b) * (a - c)))
    hn hκ hP hG hinj hS₁ hS₂ h₁ h₂ hdense

/-- The collinear case: pattern `0, v e, u e` with integers `u ≠ 0`, `v ≠ u`. One slanted sum
suffices. Conditional on Balog–Szemerédi–Gowers. -/
theorem pattern_bound_collinear {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {e : GaussianInt} (he : e ≠ 0) {u v : ℤ} (hu : u ≠ 0) (huv : v - u ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    {P : Finset GaussianInt} (hP : #P ≤ n) {G : Finset (GaussianInt × GaussianInt)}
    (hG : G ⊆ P ×ˢ P)
    (hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      (G : Set (GaussianInt × GaussianInt)))
    {S : Finset GaussianInt} (hS : (#S : ℚ≥0) ≤ κ * n)
    (h : ∀ p ∈ G, (((v - u : ℤ) : GaussianInt) * e) * p.1 + ((u : GaussianInt) * e) * p.2 ∈ S)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #G) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * ((v - u).natAbs + u.natAbs + 0 + 3) + 1) + 1)) := by
  have hμ : ((v - u : ℤ) : GaussianInt) * e ≠ 0 := mul_ne_zero (by exact_mod_cast huv) he
  have hν : (u : GaussianInt) * e ≠ 0 := mul_ne_zero (by exact_mod_cast hu) he
  have hrel : ((u : ℤ) : GaussianInt) * ((((v - u : ℤ) : GaussianInt) * e) *
      (((v - u : ℤ) : GaussianInt) * e)) =
      ((v - u : ℤ) : GaussianInt) * ((((v - u : ℤ) : GaussianInt) * e) * ((u : GaussianInt) * e)) +
      ((0 : ℤ) : GaussianInt) * ((((v - u : ℤ) : GaussianInt) * e) * ((u : GaussianInt) * e)) := by
    push_cast; ring
  have := pattern_bound hc hB hμ hν hμ hν hu hrel hn hκ hP hG hinj hS hS h h hdense
  simpa using this

lemma cell_add_rem (δ : ℤ) (z : GaussianInt) : z = (δ : GaussianInt) * ((⟨z.re / δ, z.im / δ⟩ : GaussianInt)) + ((⟨z.re % δ, z.im % δ⟩ : GaussianInt)) := by
  apply Zsqrtd.ext
  · simp [Int.mul_ediv_add_emod]
  · simp [Int.mul_ediv_add_emod]

lemma rem_bounds {δ : ℤ} (hδ : 0 < δ) (z : GaussianInt) :
    0 ≤ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).re ∧ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).re < δ ∧ 0 ≤ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).im ∧ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).im < δ :=
  ⟨Int.emod_nonneg _ hδ.ne', Int.emod_lt_of_pos _ hδ, Int.emod_nonneg _ hδ.ne',
    Int.emod_lt_of_pos _ hδ⟩

lemma comb_bound (u v s t δ : ℤ) (hs : 0 ≤ s) (hs' : s < δ) (ht : 0 ≤ t) (ht' : t < δ) :
    |u * s - v * t| ≤ (|u| + |v|) * δ :=
  calc |u * s - v * t| ≤ |u * s| + |v * t| := abs_sub _ _
    _ = |u| * s + |v| * t := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ |u| * δ + |v| * δ := by gcongr
    _ = (|u| + |v|) * δ := by ring

lemma mul_rem_bound {δ : ℤ} (hδ : 0 < δ) (α z : GaussianInt) :
    |(α * ((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).re| ≤ (|α.re| + |α.im|) * δ ∧ |(α * ((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).im| ≤ (|α.re| + |α.im|) * δ := by
  obtain ⟨h1, h2, h3, h4⟩ := rem_bounds hδ z
  constructor
  · have := comb_bound α.re α.im _ _ δ h1 h2 h3 h4
    simpa [sub_eq_add_neg] using this
  · have := comb_bound α.re (-α.im) _ _ δ h3 h4 h1 h2
    simpa [sub_eq_add_neg, add_comm] using this

lemma eps_bound {δ : ℤ} (hδ : 0 < δ) (α β γ ε z₁ z₂ z₃ : GaussianInt)
    (h : (δ : GaussianInt) * ε = α * ((⟨z₁.re % δ, z₁.im % δ⟩ : GaussianInt)) - β * ((⟨z₂.re % δ, z₂.im % δ⟩ : GaussianInt)) - γ * ((⟨z₃.re % δ, z₃.im % δ⟩ : GaussianInt))) :
    |ε.re| ≤ (|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|) ∧ |ε.im| ≤ (|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|) := by
  obtain ⟨a1, a2⟩ := mul_rem_bound hδ α z₁
  obtain ⟨b1, b2⟩ := mul_rem_bound hδ β z₂
  obtain ⟨c1, c2⟩ := mul_rem_bound hδ γ z₃
  have e1 : ((δ : GaussianInt) * ε).re = δ * ε.re := by simp
  have e2 : ((δ : GaussianInt) * ε).im = δ * ε.im := by simp
  have hre : δ * ε.re = (α * ((⟨z₁.re % δ, z₁.im % δ⟩ : GaussianInt))).re - (β * ((⟨z₂.re % δ, z₂.im % δ⟩ : GaussianInt))).re - (γ * ((⟨z₃.re % δ, z₃.im % δ⟩ : GaussianInt))).re := by
    rw [← e1, h, Zsqrtd.re_sub, Zsqrtd.re_sub]
  have him : δ * ε.im = (α * ((⟨z₁.re % δ, z₁.im % δ⟩ : GaussianInt))).im - (β * ((⟨z₂.re % δ, z₂.im % δ⟩ : GaussianInt))).im - (γ * ((⟨z₃.re % δ, z₃.im % δ⟩ : GaussianInt))).im := by
    rw [← e2, h, Zsqrtd.im_sub, Zsqrtd.im_sub]
  constructor
  · have : δ * |ε.re| ≤ δ * ((|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|)) := by
      rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, hre]
      rw [abs_le] at a1 b1 c1 ⊢
      constructor <;> nlinarith [a1.1, a1.2, b1.1, b1.2, c1.1, c1.2]
    exact le_of_mul_le_mul_left this hδ
  · have : δ * |ε.im| ≤ δ * ((|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|)) := by
      rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, him]
      rw [abs_le] at a2 b2 c2 ⊢
      constructor <;> nlinarith [a2.1, a2.2, b2.1, b2.2, c2.1, c2.2]
    exact le_of_mul_le_mul_left this hδ

/-- A copy `p, p + a t, p + b t` of the pattern `0, a, b` gives a relation between cells. -/
lemma cell_relation {δ : ℤ} (hδ : 0 < δ) (a b p t : GaussianInt) :
    ∃ ε : GaussianInt, (a - b) * ((⟨p.re / δ, p.im / δ⟩ : GaussianInt)) + b * ((⟨(p + a * t).re / δ, (p + a * t).im / δ⟩ : GaussianInt)) =
        a * ((⟨(p + b * t).re / δ, (p + b * t).im / δ⟩ : GaussianInt)) + ε ∧
      |ε.re| ≤ (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ∧ |ε.im| ≤ (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) := by
  refine ⟨(a - b) * ((⟨p.re / δ, p.im / δ⟩ : GaussianInt)) + b * ((⟨(p + a * t).re / δ, (p + a * t).im / δ⟩ : GaussianInt)) - a * ((⟨(p + b * t).re / δ, (p + b * t).im / δ⟩ : GaussianInt)), by ring, ?_⟩
  have hp := cell_add_rem δ p
  have hq := cell_add_rem δ (p + a * t)
  have hr := cell_add_rem δ (p + b * t)
  apply eps_bound hδ a (a - b) b _ (p + b * t) p (p + a * t)
  linear_combination (-(a - b)) * hp - b * hq + a * hr

/-- Equal ((⟨force.re / differences, force.im / differences⟩ : GaussianInt)) nearby point differences. -/
lemma cell_diff_lt {δ : ℤ} (hδ : 0 < δ) (p q p' q' : GaussianInt)
    (h : ((⟨q.re / δ, q.im / δ⟩ : GaussianInt)) - ((⟨p.re / δ, p.im / δ⟩ : GaussianInt)) = ((⟨q'.re / δ, q'.im / δ⟩ : GaussianInt)) - ((⟨p'.re / δ, p'.im / δ⟩ : GaussianInt))) :
    |((q - p) - (q' - p')).re| < 2 * δ ∧ |((q - p) - (q' - p')).im| < 2 * δ := by
  have hre : q.re / δ - p.re / δ = q'.re / δ - p'.re / δ := by
    have := congrArg Zsqrtd.re h
    simpa using this
  have him : q.im / δ - p.im / δ = q'.im / δ - p'.im / δ := by
    have := congrArg Zsqrtd.im h
    simpa using this
  have hre' : δ * (q.re / δ - p.re / δ) = δ * (q'.re / δ - p'.re / δ) := by rw [hre]
  have him' : δ * (q.im / δ - p.im / δ) = δ * (q'.im / δ - p'.im / δ) := by rw [him]
  have d1 := Int.mul_ediv_add_emod q.re δ
  have d2 := Int.mul_ediv_add_emod p.re δ
  have d3 := Int.mul_ediv_add_emod q'.re δ
  have d4 := Int.mul_ediv_add_emod p'.re δ
  have d5 := Int.mul_ediv_add_emod q.im δ
  have d6 := Int.mul_ediv_add_emod p.im δ
  have d7 := Int.mul_ediv_add_emod q'.im δ
  have d8 := Int.mul_ediv_add_emod p'.im δ
  have n1 := Int.emod_nonneg q.re hδ.ne'
  have n2 := Int.emod_nonneg p.re hδ.ne'
  have n3 := Int.emod_nonneg q'.re hδ.ne'
  have n4 := Int.emod_nonneg p'.re hδ.ne'
  have n5 := Int.emod_nonneg q.im hδ.ne'
  have n6 := Int.emod_nonneg p.im hδ.ne'
  have n7 := Int.emod_nonneg q'.im hδ.ne'
  have n8 := Int.emod_nonneg p'.im hδ.ne'
  have l1 := Int.emod_lt_of_pos q.re hδ
  have l2 := Int.emod_lt_of_pos p.re hδ
  have l3 := Int.emod_lt_of_pos q'.re hδ
  have l4 := Int.emod_lt_of_pos p'.re hδ
  have l5 := Int.emod_lt_of_pos q.im hδ
  have l6 := Int.emod_lt_of_pos p.im hδ
  have l7 := Int.emod_lt_of_pos q'.im hδ
  have l8 := Int.emod_lt_of_pos p'.im hδ
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub]
  constructor
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

lemma mem_ebox {e : ℤ} {ε : GaussianInt} (h1 : |ε.re| ≤ e) (h2 : |ε.im| ≤ e) : ε ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-e) e) ×ˢ (Finset.Icc (-e) e))) :=
  mem_image.2 ⟨(ε.re, ε.im),
    mem_product.2 ⟨mem_Icc.2 (abs_le.1 h1), mem_Icc.2 (abs_le.1 h2)⟩, Zsqrtd.ext rfl rfl⟩

lemma card_ebox_le (e₀ : ℕ) : #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) ≤ (2 * e₀ + 1) ^ 2 := by
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc]
  have : ((e₀ : ℤ) + 1 - -(e₀ : ℤ)).toNat = 2 * e₀ + 1 := by omega
  rw [this, pow_two]

lemma sum_card_le (a : GaussianInt) (P : Finset GaussianInt) (e₀ n : ℕ) (hP : #P ≤ n)
    (κ : ℚ≥0) (hκ : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ) :
    (#((Finset.image (AddMonoidHom.mulLeft a) P) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) : ℚ≥0) ≤ κ * n := by
  have h1 : #((Finset.image (AddMonoidHom.mulLeft a) P) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) ≤ n * (2 * e₀ + 1) ^ 2 :=
    card_add_le.trans (Nat.mul_le_mul (card_image_le.trans hP) (card_ebox_le e₀))
  calc (#((Finset.image (AddMonoidHom.mulLeft a) P) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) : ℚ≥0) ≤ ((n * (2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) := by
        exact_mod_cast h1
    _ = (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) * n := by push_cast; ring
    _ ≤ κ * n := by gcongr

/-- **Pattern lemma, discretised.** `W` is a set of points meeting at most `n` cells of side
`δ`; `T` is a set of dilation factors (squares of primes in the application) whose multiples by
`a` are pairwise `2δ`-separated; every `t ∈ T` has a copy `p, p + a t, p + b t, p + c t` of the
non-concyclic pattern `0, a, b, c` inside `W`. Then `T` is small. Conditional on
Balog–Szemerédi–Gowers. -/
theorem pattern_cells {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {δ : ℤ} (hδ : 0 < δ) {a b c : GaussianInt} (hab : a - b ≠ 0) (hb : b ≠ 0)
    (hac : a - c ≠ 0) (hc0 : c ≠ 0) (hD : (((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re) ≠ 0)
    {e₀ : ℕ} (he1 : (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ≤ e₀) (he2 : (|a.re| + |a.im|) + (|(a - c).re| + |(a - c).im|) + (|c.re| + |c.im|) ≤ e₀)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ) (hκe : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |(a * (t - t')).re| ∨ 2 * δ ≤ |(a * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #T) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * (((((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)).natAbs + 3) + 1) + 1)) := by
  have hch : ∀ t, ∃ p, t ∈ T → (p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := hcopy t ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose pt hpt using hch
  -- injectivity of the ((⟨on.re / difference, on.im / difference⟩ : GaussianInt)) T
  have hφ : Set.InjOn (fun t => ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)) - ((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt))) (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    by_contra hne
    obtain ⟨d1, d2⟩ := cell_diff_lt hδ (pt t) (pt t + a * t) (pt t') (pt t' + a * t') heq
    have e : (pt t + a * t - pt t) - (pt t' + a * t' - pt t') = a * (t - t') := by ring
    rw [e] at d1 d2
    rcases hsep t ht t' ht' hne with h | h
    · exact absurd d1 (not_lt.2 h)
    · exact absurd d2 (not_lt.2 h)
  have hpair : Set.InjOn (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    apply hφ ht ht'
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    simp only [h1, h2]
  have hGcard : #(T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))) = #T :=
    card_image_of_injOn hpair
  have hGsub : T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) ⊆
      (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ×ˢ (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    exact mem_product.2 ⟨mem_image_of_mem _ (hpt t ht).1, mem_image_of_mem _ (hpt t ht).2.1⟩
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      ((T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) :
        Finset (GaussianInt × GaussianInt)) : Set (GaussianInt × GaussianInt)) := by
    intro g hg g' hg' heq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (by exact_mod_cast hg)
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (by exact_mod_cast hg')
    have := hφ (by exact_mod_cast ht) (by exact_mod_cast ht') heq
    rw [this]
  have h₁ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - b) * g.1 + b * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a b (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.1, rfl⟩)
      (mem_ebox (r1.trans he1) (r2.trans he1))
  have h₂ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - c) * g.1 + c * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a c (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.2, rfl⟩)
      (mem_ebox (r1.trans he2) (r2.trans he2))
  have hS := sum_card_le a (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) e₀ n hW κ hκe
  rw [← hGcard] at hdense
  exact pattern_bound_gaussian hc hB hab hb hac hc0 hD hn hκ hW hGsub hinj hS hS h₁ h₂ hdense

/-- **Pattern lemma, discretised, collinear case.** Pattern `0, v e, u e` with integers
`u ≠ 0`, `v ≠ u`. Conditional on Balog–Szemerédi–Gowers. -/
theorem pattern_cells_collinear {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {δ : ℤ} (hδ : 0 < δ) {e : GaussianInt} (he : e ≠ 0) {u v : ℤ} (hu : u ≠ 0)
    (huv : v - u ≠ 0) {e₀ : ℕ}
    (he1 : (|((v : GaussianInt) * e).re| + |((v : GaussianInt) * e).im|) + (|((v : GaussianInt) * e - (u : GaussianInt) * e).re| + |((v : GaussianInt) * e - (u : GaussianInt) * e).im|) +
      (|((u : GaussianInt) * e).re| + |((u : GaussianInt) * e).im|) ≤ e₀)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ) (hκe : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |((v : GaussianInt) * e * (t - t')).re| ∨
        2 * δ ≤ |((v : GaussianInt) * e * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + (v : GaussianInt) * e * t ∈ W ∧
      p + (u : GaussianInt) * e * t ∈ W)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #T) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * ((v - u).natAbs + u.natAbs + 0 + 3) + 1) + 1)) := by
  have hch : ∀ t, ∃ p, t ∈ T → (p ∈ W ∧ p + (v : GaussianInt) * e * t ∈ W ∧
      p + (u : GaussianInt) * e * t ∈ W) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := hcopy t ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose pt hpt using hch
  have hφ : Set.InjOn (fun t => ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)) - ((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    by_contra hne
    obtain ⟨d1, d2⟩ := cell_diff_lt hδ (pt t) (pt t + (v : GaussianInt) * e * t) (pt t')
      (pt t' + (v : GaussianInt) * e * t') heq
    have e' : (pt t + (v : GaussianInt) * e * t - pt t) -
        (pt t' + (v : GaussianInt) * e * t' - pt t') = (v : GaussianInt) * e * (t - t') := by
      ring
    rw [e'] at d1 d2
    rcases hsep t ht t' ht' hne with h | h
    · exact absurd d1 (not_lt.2 h)
    · exact absurd d2 (not_lt.2 h)
  have hpair : Set.InjOn (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt))))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    apply hφ ht ht'
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    simp only [h1, h2]
  have hGcard : #(T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))))
      = #T := card_image_of_injOn hpair
  have hGsub : T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))) ⊆
      (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ×ˢ (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    exact mem_product.2 ⟨mem_image_of_mem _ (hpt t ht).1, mem_image_of_mem _ (hpt t ht).2.1⟩
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      ((T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))) :
        Finset (GaussianInt × GaussianInt)) : Set (GaussianInt × GaussianInt)) := by
    intro g hg g' hg' heq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (by exact_mod_cast hg)
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (by exact_mod_cast hg')
    have := hφ (by exact_mod_cast ht) (by exact_mod_cast ht') heq
    rw [this]
  have hcast : ((v - u : ℤ) : GaussianInt) * e = (v : GaussianInt) * e - (u : GaussianInt) * e := by
    push_cast; ring
  have h₁ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))),
      (((v - u : ℤ) : GaussianInt) * e) * g.1 + ((u : GaussianInt) * e) * g.2 ∈
        (Finset.image (AddMonoidHom.mulLeft ((v : GaussianInt) * e)) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ ((v : GaussianInt) * e) ((u : GaussianInt) * e)
      (pt t) t
    rw [hcast, hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2, rfl⟩)
      (mem_ebox (r1.trans he1) (r2.trans he1))
  have hS := sum_card_le ((v : GaussianInt) * e) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) e₀ n hW κ hκe
  rw [← hGcard] at hdense
  exact pattern_bound_collinear hc hB he hu huv hn hκ hW hGsub hinj hS h₁ hdense

end Part0

section Part1

open Finset
open Classical

lemma norm_eq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma norm_nonneg' (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [norm_eq]; positivity

lemma one_le_norm {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ Zsqrtd.norm z := by
  have := GaussianInt.norm_pos.2 hz
  omega

lemma path_dist {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) :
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
lemma pts_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1))) (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1))) :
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

lemma norm_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1))) (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1))) :
    Zsqrtd.norm (z' - z) < 2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K) ^ 2 := by
  obtain ⟨h1, h2⟩ := pts_close hb h12 h2 hz hz'
  rw [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub]
  have s1 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  have s2 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  linarith

/-- Distinct multiples of `p²` are at distance at least `N(p)`. -/
lemma hit_norm {p z z' : GaussianInt} (hz : p ^ 2 ∣ z) (hz' : p ^ 2 ∣ z') (hne : z ≠ z') :
    Zsqrtd.norm p ^ 2 ≤ Zsqrtd.norm (z' - z) := by
  obtain ⟨β, hβ⟩ := dvd_sub hz' hz
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hβ
    exact hne (sub_eq_zero.1 hβ).symm
  rw [hβ, Zsqrtd.norm_mul, show p ^ 2 = p * p from pow_two p, Zsqrtd.norm_mul]
  have := one_le_norm hβ0
  have hn : 0 ≤ Zsqrtd.norm p * Zsqrtd.norm p := mul_self_nonneg _
  nlinarith

/-- Two distinct multiples of `p²` in boxes `j₁ ≤ j₂` of a path force a gap. -/
lemma hit_gap {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {p z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1))) (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1)))
    (hd : p ^ 2 ∣ z) (hd' : p ^ 2 ∣ z') (hne : z ≠ z') :
    Zsqrtd.norm p < 2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K) := by
  have h1 := hit_norm hd hd' hne
  have h3 := norm_close hb h12 h2 hz hz'
  have hn := norm_nonneg' p
  have hx : (0 : ℤ) ≤ ((j₂ - j₁ + 1 : ℕ) : ℤ) * K := by positivity
  by_contra hcon
  push Not at hcon
  have : (2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K)) ^ 2 ≤ Zsqrtd.norm p ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcon 2
  nlinarith

lemma inBox_inj {K : ℕ} (hK : 0 < K) {q q' : ℤ × ℤ} {z : GaussianInt} (h : (((K : ℕ) : ℤ) * q.1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * (q.1 + 1) ∧ ((K : ℕ) : ℤ) * q.2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * (q.2 + 1)))
    (h' : (((K : ℕ) : ℤ) * q'.1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * (q'.1 + 1) ∧ ((K : ℕ) : ℤ) * q'.2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * (q'.2 + 1))) : q = q' := by
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  have e1 : q.1 < q'.1 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt a1 b2) hKz.le
  have e2 : q'.1 < q.1 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt b1 a2) hKz.le
  have e3 : q.2 < q'.2 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt a3 b4) hKz.le
  have e4 : q'.2 < q.2 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt b3 a4) hKz.le
  exact Prod.ext (by omega) (by omega)

lemma div_eq_lt {g a c : ℕ} (hg : 0 < g) (h : a / g = c / g) : c < a + g := by
  have h1 := Nat.div_mul_le_self a g
  have h2 := Nat.lt_div_mul_add (a := c) hg
  rw [← h] at h2
  omega

/-- Two different boxes of a short stretch cannot both contain a multiple of `p²`. -/
lemma no_two_hits {K g : ℕ} (hK : 0 < K) {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1))
    (hinj : Set.InjOn b (Set.Iio l)) {p : GaussianInt}
    (hp : ((2 * g * K : ℕ) : ℤ) ≤ Zsqrtd.norm p) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2 : j₂ < l)
    (hclose : j₂ < j₁ + g) {z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1)))
    (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1))) (hd : p ^ 2 ∣ z) (hd' : p ^ 2 ∣ z') : False := by
  have hne : z ≠ z' := by
    rintro rfl
    have := hinj (show j₁ ∈ Set.Iio l from by simp; omega) (show j₂ ∈ Set.Iio l from h2)
      (inBox_inj hK hz hz')
    omega
  have hgap := hit_gap hb h12.le h2 hz hz' hd hd' hne
  have hle : ((j₂ - j₁ + 1 : ℕ) : ℤ) ≤ (g : ℤ) := by exact_mod_cast (by omega : j₂ - j₁ + 1 ≤ g)
  have hK0 : (0 : ℤ) ≤ (K : ℤ) := by positivity
  have := mul_le_mul_of_nonneg_right hle hK0
  push_cast at hp
  nlinarith

/-- A window of `N` blocks of length `g` contains at most `N` hits of `p`. -/
lemma hits_le {K g N : ℕ} (hK : 0 < K) (hg : 0 < g) {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1))
    (hinj : Set.InjOn b (Set.Iio l)) {p : GaussianInt} {hit : ℕ → Prop}
    (hhit : ∀ j, hit j ↔ ∃ z, (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hp : ((2 * g * K : ℕ) : ℤ) ≤ Zsqrtd.norm p) {lo hi : ℕ} (hhi : hi ≤ l)
    (hlen : hi ≤ lo + N * g) : #((Ico lo hi).filter hit) ≤ N := by
  have hmaps : ∀ j ∈ (Ico lo hi).filter hit, (j - lo) / g ∈ range N := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj
    rw [mem_range, Nat.div_lt_iff_lt_mul hg]
    omega
  have hinjOn : Set.InjOn (fun j => (j - lo) / g)
      ((Ico lo hi).filter hit : Finset ℕ) := by
    intro j₁ h₁ j₂ h₂ heq
    have h₁' := mem_filter.1 (by exact_mod_cast h₁)
    have h₂' := mem_filter.1 (by exact_mod_cast h₂)
    rw [mem_Ico] at h₁' h₂'
    obtain ⟨z, hz, hd⟩ := (hhit _).1 h₁'.2
    obtain ⟨z', hz', hd'⟩ := (hhit _).1 h₂'.2
    have c1 := div_eq_lt hg heq
    have c2 := div_eq_lt hg heq.symm
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact absurd (no_two_hits hK hb hinj hp h (by omega) (by omega) hz hz' hd hd') id
    · exact h
    · exact absurd (no_two_hits hK hb hinj hp h (by omega) (by omega) hz' hz hd' hd) id
  have := card_le_card_of_injOn _ hmaps hinjOn
  simpa using this

lemma cross_par (c v : GaussianInt) :
    (((-c) * c).re * ((v - c) * (c + v)).im - ((-c) * c).im * ((v - c) * (c + v)).re) = -2 * (c.re * v.re + c.im * v.im) * (c.re * v.im - c.im * v.re) := by
  simp; ring

lemma cross_perp (c₁ c₂ v : GaussianInt) :
    (c₁.re * c₂.im - c₁.im * c₂.re) * Zsqrtd.norm v = (c₁.re * v.re + c₁.im * v.im) * (v.re * c₂.im - v.im * c₂.re) - (c₂.re * v.re + c₂.im * v.im) * (v.re * c₁.im - v.im * c₁.re) := by
  rw [norm_eq]; ring

lemma cross_sub_self (a b : GaussianInt) : ((a - b).re * b.im - (a - b).im * b.re) = (a.re * b.im - a.im * b.re) := by
  simp; ring

lemma cross_neg_two (v : GaussianInt) : ((v - 2 * v).re * (2 * v).im - (v - 2 * v).im * (2 * v).re) = 0 := by
  simp; ring

lemma cross_swap (a b : GaussianInt) : (a.re * b.im - a.im * b.re) = -(b.re * a.im - b.im * a.re) := by
  simp; ring

/-- Three distinct points of `S` whose translates by the same `v ≠ 0` are in `S` give a good
pattern inside `S`. -/
lemma three_bases (S : GaussianInt → Prop) {β₁ β₂ β₃ v : GaussianInt} (h12 : β₁ ≠ β₂)
    (h13 : β₁ ≠ β₃) (h23 : β₂ ≠ β₃) (hv : v ≠ 0) (s1 : S β₁) (s2 : S β₂) (s3 : S β₃)
    (t1 : S (β₁ + v)) (t2 : S (β₂ + v)) (t3 : S (β₃ + v)) :
    ∃ P a b c, S P ∧ S (P + a) ∧ S (P + b) ∧ S (P + c) ∧ (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0)) := by
  have h2v : (2 : GaussianInt) * v ≠ 0 := mul_ne_zero two_ne_zero hv
  -- a point `β` with `β - β₁` parallel to `v` gives a collinear pattern
  have par : ∀ β, S β → S (β + v) → β ≠ β₁ → ((β - β₁).re * v.im - (β - β₁).im * v.re) = 0 →
      ∃ P a b c, S P ∧ S (P + a) ∧ S (P + b) ∧ S (P + c) ∧ (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0)) := by
    intro β sβ tβ hne hcr
    by_cases hβ : β = β₁ + v
    · refine ⟨β₁, v, 2 * v, 2 * v, s1, t1, ?_, ?_, hv, ?_, h2v, ?_, h2v, Or.inl ⟨rfl, cross_neg_two v⟩⟩
      · have : β₁ + 2 * v = β + v := by rw [hβ]; ring
        rw [this]; exact tβ
      · have : β₁ + 2 * v = β + v := by rw [hβ]; ring
        rw [this]; exact tβ
      · intro h; apply hv; linear_combination -h
      · intro h; apply hv; linear_combination -h
    · have hb : β - β₁ ≠ 0 := sub_ne_zero.2 hne
      have hab : v - (β - β₁) ≠ 0 := by
        intro h; apply hβ; linear_combination -h
      have e : β₁ + (β - β₁) = β := by ring
      refine ⟨β₁, v, β - β₁, β - β₁, s1, t1, ?_, ?_, hv, hab, hb, hab, hb, Or.inl ⟨rfl, ?_⟩⟩
      · rw [e]; exact sβ
      · rw [e]; exact sβ
      · rw [cross_sub_self, cross_swap, hcr, neg_zero]
  by_cases p2 : ((β₂ - β₁).re * v.im - (β₂ - β₁).im * v.re) = 0
  · exact par β₂ s2 t2 (Ne.symm h12) p2
  by_cases p3 : ((β₃ - β₁).re * v.im - (β₃ - β₁).im * v.re) = 0
  · exact par β₃ s3 t3 (Ne.symm h13) p3
  -- a point with nonzero (and.re * (gives.re * a.im - gives.im * a.re).re + and.im * (gives.re * a.im - gives.im * a.re).im) parallelogram pattern
  have pgram : ∀ β, S β → S (β + v) → ((β - β₁).re * v.im - (β - β₁).im * v.re) ≠ 0 → ((β - β₁).re * v.re + (β - β₁).im * v.im) ≠ 0 →
      ∃ P a b c, S P ∧ S (P + a) ∧ S (P + b) ∧ S (P + c) ∧ (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0)) := by
    intro β sβ tβ hcr hdt
    have hb : β - β₁ ≠ 0 := by
      rintro h; rw [h] at hcr; simp at hcr
    have hab : v - (β - β₁) ≠ 0 := by
      intro h
      have : β - β₁ = v := by linear_combination -h
      rw [this] at hcr; simp at hcr; exact hcr (by ring)
    have hc : β - β₁ + v ≠ 0 := by
      intro h
      have : β - β₁ = -v := by linear_combination h
      rw [this] at hcr; simp at hcr; exact hcr (by ring)
    have hac : v - (β - β₁ + v) ≠ 0 := by
      intro h; apply hb; linear_combination -h
    refine ⟨β₁, v, β - β₁, β - β₁ + v, s1, t1, ?_, ?_, hv, hab, hb, hac, hc, Or.inr ?_⟩
    · have : β₁ + (β - β₁) = β := by ring
      rw [this]; exact sβ
    · have : β₁ + (β - β₁ + v) = β + v := by ring
      rw [this]; exact tβ
    · have e : (v - (β - β₁ + v)) * (β - β₁) = (-(β - β₁)) * (β - β₁) := by ring
      rw [e, cross_par]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hdt) hcr
  by_cases d2 : ((β₂ - β₁).re * v.re + (β₂ - β₁).im * v.im) = 0
  · by_cases d3 : ((β₃ - β₁).re * v.re + (β₃ - β₁).im * v.im) = 0
    · -- both perpendicular to `v`: the three base points are collinear
      have hN : Zsqrtd.norm v ≠ 0 := by
        have := one_le_norm hv
        omega
      have hcr : ((β₂ - β₁).re * (β₃ - β₁).im - (β₂ - β₁).im * (β₃ - β₁).re) = 0 := by
        have := cross_perp (β₂ - β₁) (β₃ - β₁) v
        rw [d2, d3, zero_mul, zero_mul, sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hN
      have hb : β₃ - β₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h13)
      have hab : (β₂ - β₁) - (β₃ - β₁) ≠ 0 := by
        intro h; apply h23; linear_combination h
      refine ⟨β₁, β₂ - β₁, β₃ - β₁, β₃ - β₁, s1, ?_, ?_, ?_, sub_ne_zero.2 (Ne.symm h12),
        hab, hb, hab, hb, Or.inl ⟨rfl, ?_⟩⟩
      · have : β₁ + (β₂ - β₁) = β₂ := by ring
        rw [this]; exact s2
      · have : β₁ + (β₃ - β₁) = β₃ := by ring
        rw [this]; exact s3
      · have : β₁ + (β₃ - β₁) = β₃ := by ring
        rw [this]; exact s3
      · rw [cross_sub_self]; exact hcr
    · exact pgram β₃ s3 t3 p3 d3
  · exact pgram β₂ s2 t2 p2 d2

set_option maxHeartbeats 1000000 in
/-- A prime with many hits in a window carries a good pattern there. -/
lemma heavy_pattern {K g r : ℕ} (hK : 0 < K) (hg : 0 < g) (hr : 0 < r) {b : ℕ → ℤ × ℤ} {l : ℕ}
    (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) (hinj : Set.InjOn b (Set.Iio l)) {p : GaussianInt} {hit : ℕ → Prop}
    (hhit : ∀ j, hit j ↔ ∃ z, (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hp : ((2 * g * K : ℕ) : ℤ) ≤ Zsqrtd.norm p) {lo hi : ℕ} (hhi : hi ≤ l)
    (hlen : hi ≤ lo + 16 * r ^ 3 * g)
    (hheavy : 32 * r ^ 2 ≤ #((Ico lo hi).filter hit)) :
    ∃ P a₁ a₂ a₃ : GaussianInt, (a₁ ≠ 0 ∧ a₁ - a₂ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ - a₃ ≠ 0 ∧ a₃ ≠ 0 ∧ ((a₂ = a₃ ∧ (a₁ - a₂).re * a₂.im - (a₁ - a₂).im * a₂.re = 0) ∨ ((a₁ - a₃) * a₂).re * ((a₁ - a₂) * a₃).im - ((a₁ - a₃) * a₂).im * ((a₁ - a₂) * a₃).re ≠ 0)) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * P).re ∧ (p ^ 2 * P).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * P).im ∧ (p ^ 2 * P).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₁)).re ∧ (p ^ 2 * (P + a₁)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₁)).im ∧ (p ^ 2 * (P + a₁)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₂)).re ∧ (p ^ 2 * (P + a₂)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₂)).im ∧ (p ^ 2 * (P + a₂)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₃)).re ∧ (p ^ 2 * (P + a₃)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₃)).im ∧ (p ^ 2 * (P + a₃)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) := by
  have hrg : 0 < r * g := Nat.mul_pos hr hg
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hgz : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  choose! zf hzf using (fun j (h : hit j) => (hhit j).1 h)
  have memJ : ∀ j ∈ (Ico lo hi).filter hit, lo ≤ j ∧ j < hi ∧ hit j := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj
    exact ⟨hj.1.1, hj.1.2, hj.2⟩
  -- distinct indices give distinct hits
  have zf_inj : ∀ j₁ ∈ (Ico lo hi).filter hit,
      ∀ j₂ ∈ (Ico lo hi).filter hit, zf j₁ = zf j₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ heq
    obtain ⟨_, a2, a3⟩ := memJ j₁ h₁
    obtain ⟨_, b2, b3⟩ := memJ j₂ h₂
    have e1 := (hzf j₁ a3).1
    have e2 := (hzf j₂ b3).1
    rw [heq] at e1
    exact hinj (show j₁ ∈ Set.Iio l from by simp; omega) (show j₂ ∈ Set.Iio l from by simp; omega)
      (inBox_inj hK e1 e2)
  -- the hits that are not first in their coarse block
  have hminc : #(((Ico lo hi).filter hit).filter (fun j =>
      ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j)) ≤ 16 * r ^ 2 := by
    have hmaps : ∀ j ∈ ((Ico lo hi).filter hit).filter (fun j =>
        ∀ j' ∈ (Ico lo hi).filter hit,
          (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j),
        (j - lo) / (r * g) ∈ range (16 * r ^ 2) := by
      intro j hj
      obtain ⟨a1, a2, _⟩ := memJ j (mem_of_mem_filter j hj)
      rw [mem_range, Nat.div_lt_iff_lt_mul hrg]
      have : 16 * r ^ 3 * g = 16 * r ^ 2 * (r * g) := by ring
      omega
    have hio : Set.InjOn (fun j => (j - lo) / (r * g))
        ((((Ico lo hi).filter hit).filter (fun j =>
          ∀ j' ∈ (Ico lo hi).filter hit,
            (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) : Finset ℕ) : Set ℕ) := by
      intro j₁ h₁ j₂ h₂ heq
      have h₁' := mem_filter.1 (by exact_mod_cast h₁)
      have h₂' := mem_filter.1 (by exact_mod_cast h₂)
      have n1 := h₁'.2 j₂ h₂'.1 heq.symm
      have n2 := h₂'.2 j₁ h₁'.1 heq
      omega
    have := card_le_card_of_injOn _ hmaps hio
    simpa using this
  have hsplit := card_filter_add_card_filter_not (s := (Ico lo hi).filter hit)
    (fun j => ∀ j' ∈ (Ico lo hi).filter hit,
      (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j)
  have hJ' : 16 * r ^ 2 ≤ #(((Ico lo hi).filter hit).filter (fun j =>
      ¬ ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j)) := by omega
  -- predecessors
  have hpred : ∀ j, j ∈ ((Ico lo hi).filter hit).filter (fun j =>
      ¬ ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) →
      ∃ j', j' ∈ (Ico lo hi).filter hit ∧
        (j' - lo) / (r * g) = (j - lo) / (r * g) ∧ j' < j := by
    intro j hj
    have := (mem_filter.1 hj).2
    push Not at this
    obtain ⟨j', h1, h2, h3⟩ := this
    exact ⟨j', h1, h2, h3⟩
  choose! pr hpr using hpred
  have hvex : ∀ j, j ∈ ((Ico lo hi).filter hit).filter (fun j =>
      ¬ ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) →
      ∃ β, zf j - zf (pr j) = p ^ 2 * β := by
    intro j hj
    obtain ⟨h1, _, _⟩ := hpr j hj
    exact dvd_sub (hzf j (memJ j (mem_of_mem_filter j hj)).2.2).2 (hzf (pr j) (memJ _ h1).2.2).2
  choose! vv hvv using hvex
  set J := (Ico lo hi).filter hit with hJdef
  set J' := J.filter (fun j =>
    ¬ ∀ j' ∈ J, (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) with hJ'def
  -- the difference vectors are short
  have hvnorm : ∀ j ∈ J', 2 * Zsqrtd.norm (vv j) < (r : ℤ) ^ 2 := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hpr j hj
    obtain ⟨a1, a2, a3⟩ := memJ j (mem_of_mem_filter j hj)
    obtain ⟨b1, b2, b3⟩ := memJ (pr j) h1
    have hc := norm_close hb h3.le (by omega : j < l) (hzf (pr j) b3).1 (hzf j a3).1
    rw [hvv j hj, Zsqrtd.norm_mul, show p ^ 2 = p * p from pow_two p, Zsqrtd.norm_mul] at hc
    have hd' := div_eq_lt hrg h2
    have hd : j < pr j + r * g := by omega
    have hle : ((j - pr j + 1 : ℕ) : ℤ) ≤ (r : ℤ) * g := by
      exact_mod_cast (by omega : j - pr j + 1 ≤ r * g)
    have hn0 := norm_nonneg' (vv j)
    have hpn := norm_nonneg' p
    push_cast at hp
    have h4 : (2 * (g : ℤ) * K) ^ 2 ≤ Zsqrtd.norm p * Zsqrtd.norm p := by
      nlinarith [mul_nonneg hgz.le hKz.le]
    have h5 : (((j - pr j + 1 : ℕ) : ℤ) * K) ^ 2 ≤ ((r : ℤ) * g * K) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hle hKz.le) 2
    have h6 := mul_le_mul_of_nonneg_right h4 hn0
    by_contra hcon
    push Not at hcon
    have h7 := mul_le_mul_of_nonneg_left hcon (sq_nonneg ((g : ℤ) * K))
    nlinarith
  have hvmem : ∀ j ∈ J', vv j ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ))) ×ˢ (Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ))))) := by
    intro j hj
    have h := hvnorm j hj
    rw [norm_eq] at h
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [Nat.cast_sub hr]; simp
    have hrz : (0 : ℤ) ≤ r := by positivity
    have e1 : |(vv j).re| < r := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (vv j).im]) hrz
    have e2 : |(vv j).im| < r := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (vv j).re]) hrz
    exact mem_ebox (by rw [hr1]; omega) (by rw [hr1]; omega)
  have hcardV : #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ))) ×ˢ (Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ)))))) * 2 < #J' := by
    have h1 := card_ebox_le (r - 1)
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1 ⊢
    nlinarith
  obtain ⟨v, _, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hvmem hcardV
  obtain ⟨j₁, m1, j₂, m2, j₃, m3, n12, n13, n23⟩ := two_lt_card.1 hfib
  rw [mem_filter] at m1 m2 m3
  have k1 := hpr j₁ m1.1
  have k2 := hpr j₂ m2.1
  have k3 := hpr j₃ m3.1
  have i1 := memJ j₁ (mem_of_mem_filter j₁ m1.1)
  have i2 := memJ j₂ (mem_of_mem_filter j₂ m2.1)
  have i3 := memJ j₃ (mem_of_mem_filter j₃ m3.1)
  have o1 := memJ _ k1.1
  have o2 := memJ _ k2.1
  have o3 := memJ _ k3.1
  obtain ⟨q1, hq1⟩ := (hzf _ o1.2.2).2
  obtain ⟨q2, hq2⟩ := (hzf _ o2.2.2).2
  obtain ⟨q3, hq3⟩ := (hzf _ o3.2.2).2
  have e1 : zf j₁ = p ^ 2 * (q1 + v) := by
    have := hvv j₁ m1.1
    rw [m1.2] at this
    linear_combination this + hq1
  have e2 : zf j₂ = p ^ 2 * (q2 + v) := by
    have := hvv j₂ m2.1
    rw [m2.2] at this
    linear_combination this + hq2
  have e3 : zf j₃ = p ^ 2 * (q3 + v) := by
    have := hvv j₃ m3.1
    rw [m3.2] at this
    linear_combination this + hq3
  have d12 : q1 ≠ q2 := by
    intro h
    have hz : zf j₁ = zf j₂ := by rw [e1, e2, h]
    exact n12 (zf_inj j₁ (mem_of_mem_filter j₁ m1.1) j₂ (mem_of_mem_filter j₂ m2.1) hz)
  have d13 : q1 ≠ q3 := by
    intro h
    have hz : zf j₁ = zf j₃ := by rw [e1, e3, h]
    exact n13 (zf_inj j₁ (mem_of_mem_filter j₁ m1.1) j₃ (mem_of_mem_filter j₃ m3.1) hz)
  have d23 : q2 ≠ q3 := by
    intro h
    have hz : zf j₂ = zf j₃ := by rw [e2, e3, h]
    exact n23 (zf_inj j₂ (mem_of_mem_filter j₂ m2.1) j₃ (mem_of_mem_filter j₃ m3.1) hz)
  have hv0 : v ≠ 0 := by
    intro h0
    have : zf j₁ = zf (pr j₁) := by rw [e1, hq1, h0, add_zero]
    have := zf_inj j₁ (mem_of_mem_filter j₁ m1.1) (pr j₁) k1.1 this
    have := k1.2.2
    omega
  obtain ⟨P, x₁, x₂, x₃, sP, s1, s2, s3, hgood⟩ := three_bases
    (fun β => ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β).re ∧ (p ^ 2 * β).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β).im ∧ (p ^ 2 * β).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) d12 d13 d23 hv0
    ⟨_, o1.1, o1.2.1, by rw [← hq1]; exact (hzf _ o1.2.2).1⟩
    ⟨_, o2.1, o2.2.1, by rw [← hq2]; exact (hzf _ o2.2.2).1⟩
    ⟨_, o3.1, o3.2.1, by rw [← hq3]; exact (hzf _ o3.2.2).1⟩
    ⟨_, i1.1, i1.2.1, by rw [← e1]; exact (hzf _ i1.2.2).1⟩
    ⟨_, i2.1, i2.2.1, by rw [← e2]; exact (hzf _ i2.2.2).1⟩
    ⟨_, i3.1, i3.2.1, by rw [← e3]; exact (hzf _ i3.2.2).1⟩
  exact ⟨P, x₁, x₂, x₃, hgood, sP, s1, s2, s3⟩

end Part1

section Part2

open Finset
open Classical
open scoped Pointwise

/-- Pattern lemma, discretised, with the integer relation between the slopes as a hypothesis. -/
theorem pattern_cells_rel {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {δ : ℤ} (hδ : 0 < δ) {a b c : GaussianInt} (hab : a - b ≠ 0) (hb : b ≠ 0)
    (hac : a - c ≠ 0) (hc0 : c ≠ 0) {D x y : ℤ} (hD : D ≠ 0)
    (hrel : (D : GaussianInt) * ((a - b) * (a - c)) = x * ((a - c) * b) + y * ((a - b) * c))
    {e₀ : ℕ} (he1 : (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ≤ e₀) (he2 : (|a.re| + |a.im|) + (|(a - c).re| + |(a - c).im|) + (|c.re| + |c.im|) ≤ e₀)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ) (hκe : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |(a * (t - t')).re| ∨ 2 * δ ≤ |(a * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #T) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) := by
  have hch : ∀ t, ∃ p, t ∈ T → (p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := hcopy t ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose pt hpt using hch
  -- injectivity of the ((⟨on.re / difference, on.im / difference⟩ : GaussianInt)) T
  have hφ : Set.InjOn (fun t => ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)) - ((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt))) (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    by_contra hne
    obtain ⟨d1, d2⟩ := cell_diff_lt hδ (pt t) (pt t + a * t) (pt t') (pt t' + a * t') heq
    have e : (pt t + a * t - pt t) - (pt t' + a * t' - pt t') = a * (t - t') := by ring
    rw [e] at d1 d2
    rcases hsep t ht t' ht' hne with h | h
    · exact absurd d1 (not_lt.2 h)
    · exact absurd d2 (not_lt.2 h)
  have hpair : Set.InjOn (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    apply hφ ht ht'
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    simp only [h1, h2]
  have hGcard : #(T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))) = #T :=
    card_image_of_injOn hpair
  have hGsub : T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) ⊆
      (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ×ˢ (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    exact mem_product.2 ⟨mem_image_of_mem _ (hpt t ht).1, mem_image_of_mem _ (hpt t ht).2.1⟩
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      ((T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) :
        Finset (GaussianInt × GaussianInt)) : Set (GaussianInt × GaussianInt)) := by
    intro g hg g' hg' heq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (by exact_mod_cast hg)
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (by exact_mod_cast hg')
    have := hφ (by exact_mod_cast ht) (by exact_mod_cast ht') heq
    rw [this]
  have h₁ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - b) * g.1 + b * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a b (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.1, rfl⟩)
      (mem_ebox (r1.trans he1) (r2.trans he1))
  have h₂ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - c) * g.1 + c * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a c (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.2, rfl⟩)
      (mem_ebox (r1.trans he2) (r2.trans he2))
  have hS := sum_card_le a (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) e₀ n hW κ hκe
  rw [← hGcard] at hdense
  exact pattern_bound hc hB hab hb hac hc0 hD hrel hn hκ hW hGsub hinj hS hS h₁ h₂ hdense


lemma abs_cross_le (u v : GaussianInt) : |(u.re * v.im - u.im * v.re)| ≤ Zsqrtd.norm u + Zsqrtd.norm v := by
  rw [norm_eq, norm_eq, abs_le]
  constructor <;> nlinarith [sq_nonneg (u.re - v.im), sq_nonneg (u.re + v.im),
    sq_nonneg (u.im - v.re), sq_nonneg (u.im + v.re)]

lemma abs_dot_le (u v : GaussianInt) : |(u.re * v.re + u.im * v.im)| ≤ Zsqrtd.norm u + Zsqrtd.norm v := by
  rw [norm_eq, norm_eq, abs_le]
  constructor <;> nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.re + v.re),
    sq_nonneg (u.im - v.im), sq_nonneg (u.im + v.im)]

lemma l1_le_norm (u : GaussianInt) : (|u.re| + |u.im|) ≤ Zsqrtd.norm u := by
  rw [norm_eq]
  have h1 : |u.re| ≤ u.re ^ 2 :=
    abs_le.2 ⟨by nlinarith [Int.le_self_sq (-u.re)], Int.le_self_sq u.re⟩
  have h2 : |u.im| ≤ u.im ^ 2 :=
    abs_le.2 ⟨by nlinarith [Int.le_self_sq (-u.im)], Int.le_self_sq u.im⟩
  linarith

/-- The relation for a collinear pattern. -/
lemma collinear_rel {u b : GaussianInt} (h : (u.re * b.im - u.im * b.re) = 0) :
    ((Zsqrtd.norm b : ℤ) : GaussianInt) * (u * u) =
      (((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * (u * b) + ((0 : ℤ) : GaussianInt) * (u * b) := by
  have key : ((Zsqrtd.norm b : ℤ) : GaussianInt) * u = (((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * b := by
    apply Zsqrtd.ext
    · rw [show (((Zsqrtd.norm b : ℤ) : GaussianInt) * u).re = Zsqrtd.norm b * u.re by simp,
        show ((((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * b).re = (u.re * b.re + u.im * b.im) * b.re by simp, norm_eq]
      linear_combination b.im * h
    · rw [show (((Zsqrtd.norm b : ℤ) : GaussianInt) * u).im = Zsqrtd.norm b * u.im by simp,
        show ((((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * b).im = (u.re * b.re + u.im * b.im) * b.im by simp, norm_eq]
      linear_combination (-b.re) * h
  rw [Int.cast_zero, zero_mul, add_zero]
  linear_combination u * key

lemma norm_mul_le {u v : GaussianInt} {R : ℕ} (hu : Zsqrtd.norm u ≤ R) (hv : Zsqrtd.norm v ≤ R) :
    Zsqrtd.norm (u * v) ≤ (R : ℤ) ^ 2 := by
  rw [Zsqrtd.norm_mul, pow_two]
  exact mul_le_mul hu hv (norm_nonneg' v) (by positivity)

/-- **Few primes per pattern.** If `n` exceeds a fixed power of `κ`, the dilation factors
carrying a copy of a good pattern number less than `n² / κ`. -/
theorem pattern_few {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_)) {δ : ℤ}
    (hδ : 0 < δ) {a b c : GaussianInt} (hgood : (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0))) {R : ℕ} (hR : 1 ≤ R)
    (ha : Zsqrtd.norm a ≤ R) (hb : Zsqrtd.norm b ≤ R) (hc' : Zsqrtd.norm c ≤ R)
    (hab : Zsqrtd.norm (a - b) ≤ R) (hac : Zsqrtd.norm (a - c) ≤ R)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    (hκe : (((2 * (3 * R) + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |(a * (t - t')).re| ∨ 2 * δ ≤ |(a * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W)
    (hbig : κ ^ (c₁ ^ 2 * (24 * R ^ 2 + 15)) < (n : ℚ≥0)) :
    κ * #T < (n : ℚ≥0) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := hgood
  have hκ1 : (1 : ℚ≥0) ≤ κ := le_trans (by norm_num) hκ
  have la := l1_le_norm a
  have lb := l1_le_norm b
  have lc := l1_le_norm c
  have lab := l1_le_norm (a - b)
  have lac := l1_le_norm (a - c)
  have e1 : (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ≤ ((3 * R : ℕ) : ℤ) := by push_cast; linarith
  have e2 : (|a.re| + |a.im|) + (|(a - c).re| + |(a - c).im|) + (|c.re| + |c.im|) ≤ ((3 * R : ℕ) : ℤ) := by push_cast; linarith
  have hRR : R ≤ R ^ 2 := by nlinarith
  rcases h5 with ⟨hbc, hcr⟩ | hD
  · subst hbc
    have hN : Zsqrtd.norm b ≠ 0 := by
      have := one_le_norm h2
      omega
    have hle := pattern_cells_rel hc hB hδ h1 h2 h1 h2 hN (collinear_rel hcr) e1 e1 hn hκ hκe hW
      hsep hcopy hcon
    have hx := abs_le.1 (abs_dot_le (a - b) b)
    have hexp : c₁ ^ 2 * (2 * (2 * ((((a - b).re * b.re + (a - b).im * b.im)).natAbs + (Zsqrtd.norm b).natAbs +
        (0 : ℤ).natAbs + 3) + 1) + 1) ≤ c₁ ^ 2 * (24 * R ^ 2 + 15) := by
      apply Nat.mul_le_mul_left
      have hb0 := norm_nonneg' b
      have : (((a - b).re * b.re + (a - b).im * b.im)).natAbs ≤ 2 * R := by omega
      have : (Zsqrtd.norm b).natAbs ≤ R := by omega
      simp only [Int.natAbs_zero]
      nlinarith
    exact absurd (hle.trans (pow_le_pow_right₀ hκ1 hexp)) (not_le.2 hbig)
  · have hle := pattern_cells_rel hc hB hδ h1 h2 h3 h4 hD
      (cramer ((a - c) * b) ((a - b) * c) ((a - b) * (a - c))) e1 e2 hn hκ hκe hW hsep hcopy hcon
    have n1 := norm_mul_le hac hb
    have n2 := norm_mul_le hab hc'
    have n3 := norm_mul_le hab hac
    have x1 := abs_le.1 (abs_cross_le ((a - b) * (a - c)) ((a - b) * c))
    have x2 := abs_le.1 (abs_cross_le ((a - c) * b) ((a - b) * c))
    have x3 := abs_le.1 (abs_cross_le ((a - c) * b) ((a - b) * (a - c)))
    have hexp : c₁ ^ 2 * (2 * (2 * (((((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)).natAbs +
        ((((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)).natAbs +
        ((((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)).natAbs + 3) + 1) + 1) ≤
        c₁ ^ 2 * (24 * R ^ 2 + 15) := by
      apply Nat.mul_le_mul_left
      have q1 : |(((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)| ≤ 2 * (R : ℤ) ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have q2 : |(((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)| ≤ 2 * (R : ℤ) ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have q3 : |(((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)| ≤ 2 * (R : ℤ) ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      zify
      linarith
    exact absurd (hle.trans (pow_le_pow_right₀ hκ1 hexp)) (not_le.2 hbig)

end Part2

section Part3

open Finset
open Classical

lemma ediv_close {δ x y : ℤ} (hδ : 0 < δ) (h : |x - y| < δ) : |x / δ - y / δ| ≤ 1 := by
  have d1 := Int.mul_ediv_add_emod x δ
  have d2 := Int.mul_ediv_add_emod y δ
  have n1 := Int.emod_nonneg x hδ.ne'
  have n2 := Int.emod_nonneg y hδ.ne'
  have l1 := Int.emod_lt_of_pos x hδ
  have l2 := Int.emod_lt_of_pos y hδ
  rw [abs_lt] at h
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    have : δ * (x / δ - y / δ) ≤ δ * (-2) := mul_le_mul_of_nonneg_left (by omega) hδ.le
    nlinarith
  · by_contra hc
    push Not at hc
    have : δ * 2 ≤ δ * (x / δ - y / δ) := mul_le_mul_of_nonneg_left (by omega) hδ.le
    nlinarith

/-- A stretch of `m` runs of `q` boxes, with `q K ≤ δ`, meets at most `9 m` cells of side `δ`. -/
lemma window_cells {K q m : ℕ} (hK : 0 < K) (hq : 0 < q) {δ : ℤ} (hδ : 0 < δ)
    (hqK : ((q * K : ℕ) : ℤ) ≤ δ) {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {lo hi : ℕ}
    (hhi : hi ≤ l) (hlen : hi ≤ lo + m * q) {W : Finset GaussianInt}
    (hWin : ∀ z ∈ W, ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) :
    #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ 9 * m := by
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hsub : W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))) ⊆ (range m ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ))))).image
      (fun t : ℕ × GaussianInt =>
        ((⟨(⟨(K : ℤ) * (b (lo + t.1 * q)).1, (K : ℤ) * (b (lo + t.1 * q)).2⟩ : GaussianInt).re / δ, (⟨(K : ℤ) * (b (lo + t.1 * q)).1, (K : ℤ) * (b (lo + t.1 * q)).2⟩ : GaussianInt).im / δ⟩ : GaussianInt)) + t.2) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    obtain ⟨j, h1, h2, hbox⟩ := hWin z hz
    have hu : (j - lo) / q < m := by
      rw [Nat.div_lt_iff_lt_mul hq]; omega
    have hj0 : lo + (j - lo) / q * q ≤ j := by
      have := Nat.div_mul_le_self (j - lo) q; omega
    have hj1 : j < lo + (j - lo) / q * q + q := by
      have := Nat.lt_div_mul_add (a := j - lo) hq; omega
    have hcorner : (((K : ℕ) : ℤ) * (b (lo + (j - lo) / q * q)).1 ≤ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).re ∧ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).re < ((K : ℕ) : ℤ) * ((b (lo + (j - lo) / q * q)).1 + 1) ∧ ((K : ℕ) : ℤ) * (b (lo + (j - lo) / q * q)).2 ≤ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).im ∧ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).im < ((K : ℕ) : ℤ) * ((b (lo + (j - lo) / q * q)).2 + 1)) :=
      ⟨le_refl _, by show (K : ℤ) * _ < (K : ℤ) * (_ + 1); nlinarith, le_refl _,
        by show (K : ℤ) * _ < (K : ℤ) * (_ + 1); nlinarith⟩
    obtain ⟨c1, c2⟩ := pts_close hb hj0 (by omega) hcorner hbox
    have hle : ((j - (lo + (j - lo) / q * q) + 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
      exact_mod_cast (by omega : j - (lo + (j - lo) / q * q) + 1 ≤ q)
    have hqK' : (q : ℤ) * K ≤ δ := by exact_mod_cast hqK
    have hb1 := mul_le_mul_of_nonneg_right hle hKz.le
    have r1 := ediv_close hδ (lt_of_lt_of_le c1 (hb1.trans hqK'))
    have r2 := ediv_close hδ (lt_of_lt_of_le c2 (hb1.trans hqK'))
    refine mem_image.2 ⟨((j - lo) / q, ((⟨z.re / δ, z.im / δ⟩ : GaussianInt)) - ((⟨(⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).re / δ, (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).im / δ⟩ : GaussianInt))),
      mem_product.2 ⟨mem_range.2 hu, mem_ebox ?_ ?_⟩, by simp⟩
    · simpa using r1
    · simpa using r2
  calc #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ #(range m ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ))))) :=
        (card_le_card hsub).trans card_image_le
    _ = m * #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ))))) := by rw [card_product, card_range]
    _ ≤ m * 9 := Nat.mul_le_mul_left _ (by simpa using card_ebox_le 1)
    _ = 9 * m := by ring

/-- Two multiples `p² β`, `p² β'` in a window of at most `16 r³ g` boxes: `β' - β` is small. -/
lemma win_diff {K g r M : ℕ} (hK : 0 < K) (hg : 0 < g) (hgM : 2 * g * K ≤ M)
    {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {lo hi : ℕ} (hhi : hi ≤ l)
    (hlen : hi ≤ lo + 16 * r ^ 3 * g) {p β β' : GaussianInt} (hp : (M : ℤ) < Zsqrtd.norm p)
    (hz : ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β).re ∧ (p ^ 2 * β).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β).im ∧ (p ^ 2 * β).im < ((K : ℕ) : ℤ) * ((b j).2 + 1)))
    (hz' : ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β').re ∧ (p ^ 2 * β').re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β').im ∧ (p ^ 2 * β').im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) :
    Zsqrtd.norm (β' - β) ≤ ((128 * r ^ 6 : ℕ) : ℤ) := by
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hgz : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  have key : ∀ (β β' : GaussianInt) (j j' : ℕ), j ≤ j' → lo ≤ j → j' < hi →
      (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β).re ∧ (p ^ 2 * β).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β).im ∧ (p ^ 2 * β).im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) → (((K : ℕ) : ℤ) * (b j').1 ≤ (p ^ 2 * β').re ∧ (p ^ 2 * β').re < ((K : ℕ) : ℤ) * ((b j').1 + 1) ∧ ((K : ℕ) : ℤ) * (b j').2 ≤ (p ^ 2 * β').im ∧ (p ^ 2 * β').im < ((K : ℕ) : ℤ) * ((b j').2 + 1)) →
      Zsqrtd.norm (β' - β) ≤ ((128 * r ^ 6 : ℕ) : ℤ) := by
    intro β β' j j' hjj h1 h2 hbx hbx'
    have hc := norm_close hb hjj (by omega) hbx hbx'
    have e : p ^ 2 * β' - p ^ 2 * β = p * p * (β' - β) := by ring
    rw [e, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hc
    have hle : ((j' - j + 1 : ℕ) : ℤ) ≤ ((16 * r ^ 3 * g : ℕ) : ℤ) := by
      exact_mod_cast (by omega : j' - j + 1 ≤ 16 * r ^ 3 * g)
    have hn0 := norm_nonneg' (β' - β)
    have hM : ((2 * g * K : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hgM
    push_cast at hle hM ⊢
    have h4 : (2 * (g : ℤ) * K) ^ 2 ≤ Zsqrtd.norm p * Zsqrtd.norm p := by
      nlinarith [mul_nonneg hgz.le hKz.le]
    have h5 : (((j' - j + 1 : ℕ) : ℤ) * K) ^ 2 ≤ (16 * (r : ℤ) ^ 3 * g * K) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      exact mul_le_mul_of_nonneg_right hle hKz.le
    have h6 := mul_le_mul_of_nonneg_right h4 hn0
    by_contra hcon
    push Not at hcon
    have h7 := mul_le_mul_of_nonneg_left hcon.le (sq_nonneg (2 * (g : ℤ) * K))
    have hX : (0 : ℤ) < (2 * (g : ℤ) * K) ^ 2 := by positivity
    nlinarith
  obtain ⟨j, h1, h2, hbx⟩ := hz
  obtain ⟨j', h1', h2', hbx'⟩ := hz'
  rcases le_total j j' with h | h
  · exact key β β' j j' h h1 h2' hbx hbx'
  · have := key β' β j' j h h1' h2 hbx' hbx
    have e : β' - β = -(β - β') := by ring
    rw [e, Zsqrtd.norm_neg]
    exact this

/-- Squares of two primes of norm above `M` are far apart. -/
lemma sep_sq {M δ : ℕ} (hδM : 2 * δ ^ 2 ≤ M) {a p p' : GaussianInt} (ha : a ≠ 0)
    (hp : (M : ℤ) < Zsqrtd.norm p) (hp' : (M : ℤ) < Zsqrtd.norm p') (hne : p ^ 2 ≠ p' ^ 2) :
    2 * (δ : ℤ) ≤ |(a * (p ^ 2 - p' ^ 2)).re| ∨ 2 * (δ : ℤ) ≤ |(a * (p ^ 2 - p' ^ 2)).im| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hδ0 : (0 : ℤ) ≤ 2 * (δ : ℤ) := by positivity
  have s1 := sq_lt_sq' (abs_lt.1 c1).1 (abs_lt.1 c1).2
  have s2 := sq_lt_sq' (abs_lt.1 c2).1 (abs_lt.1 c2).2
  have hN : Zsqrtd.norm (a * (p ^ 2 - p' ^ 2)) < 8 * (δ : ℤ) ^ 2 := by
    rw [norm_eq]; nlinarith
  have e : a * (p ^ 2 - p' ^ 2) = a * ((p - p') * (p + p')) := by ring
  rw [e, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hN
  have h1 : p - p' ≠ 0 := by
    intro h; apply hne; rw [sub_eq_zero.1 h]
  have h2 : p + p' ≠ 0 := by
    intro h; apply hne
    have : p = -p' := by linear_combination h
    rw [this]; ring
  have x1 := one_le_norm h1
  have x2 := one_le_norm h2
  have xa := one_le_norm ha
  have par : Zsqrtd.norm (p - p') + Zsqrtd.norm (p + p') = 2 * Zsqrtd.norm p + 2 * Zsqrtd.norm p' := by
    simp only [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]; ring
  have hM : (2 * (δ : ℤ) ^ 2) ≤ (M : ℤ) := by exact_mod_cast hδM
  have hprod : 4 * (M : ℤ) ≤ Zsqrtd.norm (p - p') * Zsqrtd.norm (p + p') := by nlinarith
  have hpos : 0 ≤ Zsqrtd.norm (p - p') * Zsqrtd.norm (p + p') := by positivity
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Heavy primes in one window are few.** -/
theorem window_count {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {K g r q m M δ : ℕ} (hK : 0 < K) (hg : 0 < g) (hr : 0 < r) (hq : 0 < q) (hδ : 0 < δ)
    (hm : 0 < m) (hqK : q * K ≤ δ) (hδM : 2 * δ ^ 2 ≤ M) (hgM : 2 * g * K ≤ M)
    {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) (hinj : Set.InjOn b (Set.Iio l))
    {hit : GaussianInt → ℕ → Prop}
    (hhit : ∀ p j, hit p j ↔ ∃ z, (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z) {lo hi : ℕ}
    (hhi : hi ≤ l) (hlen : hi ≤ lo + 16 * r ^ 3 * g) (hlen' : hi ≤ lo + m * q)
    {Ps : Finset GaussianInt} (hPs : ∀ p ∈ Ps, (M : ℤ) < Zsqrtd.norm p)
    {κ : ℕ} (hκ : 2 ≤ κ) (hκe : (2 * (3 * (128 * r ^ 6)) + 1) ^ 2 ≤ κ)
    (hbig : (κ : ℚ≥0) ^ (c₁ ^ 2 * (24 * (128 * r ^ 6) ^ 2 + 15)) < ((9 * m : ℕ) : ℚ≥0)) :
    κ * #(Ps.filter (fun p => 32 * r ^ 2 ≤ #((Ico lo hi).filter (hit p)))) ≤
      (2 * (128 * r ^ 6) + 1) ^ 6 * (2 * (9 * m) ^ 2) := by
  have hr6 : 0 < r ^ 6 := pow_pos hr 6
  have hR1 : 1 ≤ 128 * r ^ 6 := by omega
  have hδz : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hδ
  have hex : ∀ p, p ∈ Ps.filter (fun p => 32 * r ^ 2 ≤ #((Ico lo hi).filter (hit p))) →
      ∃ P a₁ a₂ a₃ : GaussianInt, (a₁ ≠ 0 ∧ a₁ - a₂ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ - a₃ ≠ 0 ∧ a₃ ≠ 0 ∧ ((a₂ = a₃ ∧ (a₁ - a₂).re * a₂.im - (a₁ - a₂).im * a₂.re = 0) ∨ ((a₁ - a₃) * a₂).re * ((a₁ - a₂) * a₃).im - ((a₁ - a₃) * a₂).im * ((a₁ - a₂) * a₃).re ≠ 0)) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * P).re ∧ (p ^ 2 * P).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * P).im ∧ (p ^ 2 * P).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₁)).re ∧ (p ^ 2 * (P + a₁)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₁)).im ∧ (p ^ 2 * (P + a₁)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₂)).re ∧ (p ^ 2 * (P + a₂)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₂)).im ∧ (p ^ 2 * (P + a₂)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₃)).re ∧ (p ^ 2 * (P + a₃)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₃)).im ∧ (p ^ 2 * (P + a₃)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) := by
    intro p hp
    rw [mem_filter] at hp
    have h1 := hPs p hp.1
    have h2 : ((2 * g * K : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hgM
    exact heavy_pattern hK hg hr hb hinj (hhit p) (by linarith) hhi hlen hp.2
  choose! Pf A1 A2 A3 hdata using hex
  set Hv := Ps.filter (fun p => 32 * r ^ 2 ≤ #((Ico lo hi).filter (hit p))) with hHv
  have hnorm : ∀ p ∈ Hv, Zsqrtd.norm (A1 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A2 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A3 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A1 p - A2 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A1 p - A3 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) := by
    intro p hp
    obtain ⟨_, s0, s1, s2, s3⟩ := hdata p hp
    have hpM := hPs p (mem_of_mem_filter p hp)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s0 s1
      rwa [add_sub_cancel_left] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s0 s2
      rwa [add_sub_cancel_left] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s0 s3
      rwa [add_sub_cancel_left] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s2 s1
      rwa [add_sub_add_left_eq_sub] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s3 s1
      rwa [add_sub_add_left_eq_sub] at this
  have me : ∀ u : GaussianInt, Zsqrtd.norm u ≤ ((128 * r ^ 6 : ℕ) : ℤ) →
      u ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) := by
    intro u hu
    have h := l1_le_norm u
    have a1 := abs_nonneg u.re
    have a2 := abs_nonneg u.im
    exact mem_ebox (by linarith) (by linarith)
  have hpat : ∀ p ∈ Hv, (A1 p, A2 p, A3 p) ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
      ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))) := by
    intro p hp
    obtain ⟨n1, n2, n3, _, _⟩ := hnorm p hp
    exact mem_product.2 ⟨me _ n1, mem_product.2 ⟨me _ n2, me _ n3⟩⟩
  have hfib : ∀ A ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
      ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))),
      κ * #(Hv.filter (fun p => (A1 p, A2 p, A3 p) = A)) ≤ 2 * (9 * m) ^ 2 := by
    rintro ⟨a, b', c⟩ _
    rcases (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).eq_empty_or_nonempty with
      he | ⟨p₀, hp₀⟩
    · rw [he]; simp
    have memF : ∀ p ∈ Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c)),
        p ∈ Hv ∧ A1 p = a ∧ A2 p = b' ∧ A3 p = c := by
      intro p hp
      rw [mem_filter] at hp
      have h := hp.2
      simp only [Prod.mk.injEq] at h
      exact ⟨hp.1, h.1, h.2.1, h.2.2⟩
    obtain ⟨hv0, ea, eb, ec⟩ := memF p₀ hp₀
    have hgood : (a ≠ 0 ∧ a - b' ≠ 0 ∧ b' ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b' = c ∧ (a - b').re * b'.im - (a - b').im * b'.re = 0) ∨ ((a - c) * b').re * ((a - b') * c).im - ((a - c) * b').im * ((a - b') * c).re ≠ 0)) := by
      have h := (hdata p₀ hv0).1
      rwa [ea, eb, ec] at h
    obtain ⟨n1, n2, n3, n4, n5⟩ := hnorm p₀ hv0
    rw [ea] at n1 n4 n5
    rw [eb] at n2 n4
    rw [ec] at n3 n5
    have hWin : ∀ z ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
        (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
          p ^ 2 * (Pf p + c)} : Finset GaussianInt)),
        ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) := by
      intro z hz
      rw [mem_biUnion] at hz
      obtain ⟨p, hp, hz⟩ := hz
      obtain ⟨hv, e1, e2, e3⟩ := memF p hp
      obtain ⟨_, s0, s1, s2, s3⟩ := hdata p hv
      rw [e1] at s1
      rw [e2] at s2
      rw [e3] at s3
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact s0
      · exact s1
      · exact s2
      · exact s3
    have hcells := window_cells hK hq hδz (by exact_mod_cast hqK) hb hhi hlen' hWin
    have hsep : ∀ t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image
        (fun p => p ^ 2),
        ∀ t' ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image (fun p => p ^ 2),
        t ≠ t' → 2 * (δ : ℤ) ≤ |(a * (t - t')).re| ∨ 2 * (δ : ℤ) ≤ |(a * (t - t')).im| := by
      intro t ht t' ht' hne
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      obtain ⟨p', hp', rfl⟩ := mem_image.1 ht'
      exact sep_sq hδM hgood.1 (hPs p (mem_of_mem_filter p (memF p hp).1))
        (hPs p' (mem_of_mem_filter p' (memF p' hp').1)) hne
    have hcopy : ∀ t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image
        (fun p => p ^ 2), ∃ pt,
        pt ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) ∧
        pt + a * t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) ∧
        pt + b' * t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) ∧
        pt + c * t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      have e1 : p ^ 2 * Pf p + a * p ^ 2 = p ^ 2 * (Pf p + a) := by ring
      have e2 : p ^ 2 * Pf p + b' * p ^ 2 = p ^ 2 * (Pf p + b') := by ring
      have e3 : p ^ 2 * Pf p + c * p ^ 2 = p ^ 2 * (Pf p + c) := by ring
      refine ⟨p ^ 2 * Pf p, mem_biUnion.2 ⟨p, hp, by simp⟩, ?_, ?_, ?_⟩
      · rw [e1]; exact mem_biUnion.2 ⟨p, hp, by simp⟩
      · rw [e2]; exact mem_biUnion.2 ⟨p, hp, by simp⟩
      · rw [e3]; exact mem_biUnion.2 ⟨p, hp, by simp⟩
    have hfew := pattern_few hc hB hδz hgood hR1 n1 n2 n3 n4 n5 (n := 9 * m) (by omega)
      (κ := (κ : ℚ≥0)) (by exact_mod_cast hκ) (by exact_mod_cast hκe) hcells hsep hcopy hbig
    have hfewN : κ * #((Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image
        (fun p => p ^ 2)) < (9 * m) ^ 2 := by exact_mod_cast hfew
    have hcard : #(Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))) ≤
        2 * #((Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image (fun p => p ^ 2)) := by
      apply card_le_mul_card_image
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      have hsub : (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).filter
          (fun x => x ^ 2 = p ^ 2) ⊆ {p, -p} := by
        intro x hx
        rw [mem_filter] at hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx.2 with h | h
        · simp [h]
        · simp [h]
      exact (card_le_card hsub).trans card_le_two
    nlinarith
  have hsum := card_eq_sum_card_fiberwise hpat
  have hcardA : #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
      ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))))) ≤
      (2 * (128 * r ^ 6) + 1) ^ 6 := by
    rw [card_product, card_product]
    have h := card_ebox_le (128 * r ^ 6)
    calc #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))) * (#((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))) *
          #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))))
        ≤ (2 * (128 * r ^ 6) + 1) ^ 2 * ((2 * (128 * r ^ 6) + 1) ^ 2 *
          (2 * (128 * r ^ 6) + 1) ^ 2) := Nat.mul_le_mul h (Nat.mul_le_mul h h)
      _ = (2 * (128 * r ^ 6) + 1) ^ 6 := by ring
  calc κ * #Hv = ∑ A ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
        ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))),
        κ * #(Hv.filter (fun p => (A1 p, A2 p, A3 p) = A)) := by rw [hsum, mul_sum]
    _ ≤ ∑ _A ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
        ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))), 2 * (9 * m) ^ 2 :=
      sum_le_sum hfib
    _ = #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
        ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))))) * (2 * (9 * m) ^ 2) := by
      rw [sum_const, smul_eq_mul]
    _ ≤ (2 * (128 * r ^ 6) + 1) ^ 6 * (2 * (9 * m) ^ 2) := Nat.mul_le_mul_right _ hcardA

lemma sum_split {α : Type*} (Ps : Finset α) (h : α → ℕ) (A Bd : ℕ)
    (hB : ∀ p ∈ Ps, h p ≤ Bd) :
    ∑ p ∈ Ps, h p ≤ A * #Ps + Bd * #(Ps.filter (fun p => A ≤ h p)) := by
  calc ∑ p ∈ Ps, h p ≤ ∑ p ∈ Ps, (A + if A ≤ h p then Bd else 0) := by
        apply sum_le_sum
        intro p hp
        have := hB p hp
        split_ifs <;> omega
    _ = A * #Ps + Bd * #(Ps.filter (fun p => A ≤ h p)) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const, sum_const_zero,
          smul_eq_mul, add_zero]
        ring

/-- One dyadic block of the series. -/
lemma block_sum (X I : ℕ) :
    ∑ j ∈ Ico (2 ^ I) (2 ^ (I + 1)), X / (2 ^ (Nat.log 2 j / 16) * j) ≤ X / 2 ^ (I / 16) := by
  have hterm : ∀ j ∈ Ico (2 ^ I) (2 ^ (I + 1)),
      X / (2 ^ (Nat.log 2 j / 16) * j) ≤ X / 2 ^ (I / 16) / 2 ^ I := by
    intro j hj
    rw [mem_Ico] at hj
    have hlog : Nat.log 2 j = I :=
      Nat.log_eq_of_pow_le_of_lt_pow hj.1 hj.2
    rw [hlog, Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left (Nat.mul_le_mul_left _ hj.1) (by positivity)
  calc ∑ j ∈ Ico (2 ^ I) (2 ^ (I + 1)), X / (2 ^ (Nat.log 2 j / 16) * j)
      ≤ ∑ _j ∈ Ico (2 ^ I) (2 ^ (I + 1)), X / 2 ^ (I / 16) / 2 ^ I := sum_le_sum hterm
    _ = 2 ^ I * (X / 2 ^ (I / 16) / 2 ^ I) := by
        rw [sum_const, smul_eq_mul, Nat.card_Ico]
        congr 1
        rw [pow_succ]; omega
    _ ≤ X / 2 ^ (I / 16) := Nat.mul_div_le _ _

lemma sixteen_sum (X A : ℕ) :
    ∑ i ∈ range (16 * A), X / 2 ^ (i / 16) = 16 * ∑ a ∈ range A, X / 2 ^ a := by
  induction A with
  | zero => simp
  | succ A ih =>
    have h1 : 16 * A ≤ 16 * (A + 1) := by omega
    have hblk : ∀ i ∈ Ico (16 * A) (16 * (A + 1)), X / 2 ^ (i / 16) = X / 2 ^ A := by
      intro i hi
      rw [mem_Ico] at hi
      have : i / 16 = A := by omega
      rw [this]
    have hcard : 16 * (A + 1) - 16 * A = 16 := by omega
    rw [← sum_range_add_sum_Ico _ h1, ih, sum_range_succ, sum_congr rfl hblk, sum_const,
      smul_eq_mul, Nat.card_Ico, hcard]
    ring

/-- The series `∑ X / (2^(log j / 16) j)` is at most `32 X`. -/
lemma series_bound (X L : ℕ) :
    ∑ j ∈ range L, X / (2 ^ (Nat.log 2 j / 16) * j) ≤ 32 * X := by
  have hpow : ∀ I : ℕ, ∑ j ∈ range (2 ^ I), X / (2 ^ (Nat.log 2 j / 16) * j) ≤
      ∑ i ∈ range I, X / 2 ^ (i / 16) := by
    intro I
    induction I with
    | zero => simp
    | succ I ih =>
      have h1 : 2 ^ I ≤ 2 ^ (I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← sum_range_add_sum_Ico _ h1, sum_range_succ]
      exact add_le_add ih (block_sum X I)
  have hsub : range L ⊆ range (2 ^ L) := by
    intro x hx
    rw [mem_range] at hx ⊢
    exact lt_trans hx Nat.lt_two_pow_self
  calc ∑ j ∈ range L, X / (2 ^ (Nat.log 2 j / 16) * j)
      ≤ ∑ j ∈ range (2 ^ L), X / (2 ^ (Nat.log 2 j / 16) * j) :=
        sum_le_sum_of_subset hsub
    _ ≤ ∑ i ∈ range L, X / 2 ^ (i / 16) := hpow L
    _ ≤ ∑ i ∈ range (16 * L), X / 2 ^ (i / 16) :=
        sum_le_sum_of_subset (by intro x hx; rw [mem_range] at hx ⊢; omega)
    _ = 16 * ∑ a ∈ range L, X / 2 ^ a := sixteen_sum X L
    _ ≤ 16 * (X * 2 / (2 - 1)) := Nat.mul_le_mul_left _ (Nat.geom_sum_le (by norm_num) X L)
    _ = 32 * X := by norm_num; ring

lemma two_mul_pow (x y : ℕ) : 2 ^ x * 2 ^ y = 2 ^ (x + y) := (pow_add 2 x y).symm

/-- The technical inequality `κ ^ E < 9 m` at a good scale. -/
lemma big_scale {c₁ i j : ℕ} (hi₀ : 8 * (32 + 2 * c₁) ≤ i) (hi1 : 2 ^ i ≤ j) :
    (2 ^ (73 + 43 * (i / 16) + i)) ^ (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15)) <
      9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by
  have hE : c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15) ≤
      2 ^ (2 * c₁ + (19 + 12 * (i / 16))) := by
    have h1 : c₁ ^ 2 ≤ 2 ^ (2 * c₁) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
    have h2 : 24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15 ≤ 2 ^ (19 + 12 * (i / 16)) := by
      have e : (128 * (2 ^ (i / 16)) ^ 6) ^ 2 = 2 ^ (14 + 12 * (i / 16)) := by
        rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, two_mul_pow, ← pow_mul]
        congr 1; omega
      have e2 : 2 ^ (19 + 12 * (i / 16)) = 32 * 2 ^ (14 + 12 * (i / 16)) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, two_mul_pow]; congr 1; omega
      have hpos : 2 ^ 1 ≤ 2 ^ (14 + 12 * (i / 16)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [e, e2]; omega
    calc c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15)
        ≤ 2 ^ (2 * c₁) * 2 ^ (19 + 12 * (i / 16)) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * c₁ + (19 + 12 * (i / 16))) := two_mul_pow _ _
  have hκ : 73 + 43 * (i / 16) + i ≤ 2 ^ (12 + i / 8) := by
    have h1 : i / 8 < 2 ^ (i / 8) := Nat.lt_two_pow_self
    have e : 2 ^ (12 + i / 8) = 4096 * 2 ^ (i / 8) := by
      rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, two_mul_pow]
    rw [e]; omega
  have hprod : (73 + 43 * (i / 16) + i) * (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15)) ≤
      2 ^ (i - 1) := by
    calc (73 + 43 * (i / 16) + i) * (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15))
        ≤ 2 ^ (12 + i / 8) * 2 ^ (2 * c₁ + (19 + 12 * (i / 16))) := Nat.mul_le_mul hκ hE
      _ = 2 ^ (12 + i / 8 + (2 * c₁ + (19 + 12 * (i / 16)))) := two_mul_pow _ _
      _ ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hhalf : 2 ^ (i - 1) ≤ j + 3 + 3 * (i / 16) - (j - 1) / 2 := by
    have e : 2 ^ i = 2 * 2 ^ (i - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  calc (2 ^ (73 + 43 * (i / 16) + i)) ^ (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15))
      = 2 ^ ((73 + 43 * (i / 16) + i) *
          (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15))) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) :=
        Nat.pow_le_pow_right (by norm_num) (hprod.trans hhalf)
    _ < 9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by
        have : 0 < 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by positivity
        omega

set_option maxHeartbeats 1600000 in
/-- **One scale.** The primes of norm above `2^j` in `Ps` have few hits along the path. -/
theorem scale_bound {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_)) {k l j C : ℕ}
    (hjk : 2 * k + 6 ≤ j) (hi₀ : 8 * (32 + 2 * c₁) ≤ Nat.log 2 j)
    {b : ℕ → ℤ × ℤ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) (hinj : Set.InjOn b (Set.Iio l))
    {hit : GaussianInt → ℕ → Prop}
    (hhit : ∀ p j, hit p j ↔ ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hwl : 2 ^ (3 + 3 * (Nat.log 2 j / 16) + j - k) ≤ l)
    {Ps : Finset GaussianInt} (hPs : ∀ p ∈ Ps, ((2 ^ j : ℕ) : ℤ) < Zsqrtd.norm p)
    (hcheb : j * #Ps ≤ C * 2 ^ j) :
    (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (Nat.log 2 j / 16) * j) ≤
      (8 * C + 1) * l * 2 ^ k := by
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.log 2 j := ⟨_, rfl⟩
  rw [← hi] at hi₀ hwl ⊢
  have hj0 : j ≠ 0 := by omega
  have hi1 : 2 ^ i ≤ j := by rw [hi]; exact Nat.pow_log_le_self 2 hj0
  have hi2 : j < 2 ^ (i + 1) := by rw [hi]; exact Nat.lt_pow_succ_log_self (by norm_num) j
  have F1 : 16 * (2 ^ (i / 16)) ^ 3 * 2 ^ (j - 1 - k) = 2 ^ (3 + 3 * (i / 16) + j - k) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, two_mul_pow, two_mul_pow]
    congr 1; omega
  have F2 : 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) * 2 ^ ((j - 1) / 2 - k) =
      2 ^ (3 + 3 * (i / 16) + j - k) := by
    rw [two_mul_pow]; congr 1; omega
  have F3 : 2 * 2 ^ (j - 1 - k) * 2 ^ k = 2 ^ j := by
    rw [show (2 : ℕ) * 2 ^ (j - 1 - k) = 2 ^ (j - 1 - k + 1) from (pow_succ' 2 _).symm,
      two_mul_pow]
    congr 1; omega
  have F4 : 2 ^ ((j - 1) / 2 - k) * 2 ^ k = 2 ^ ((j - 1) / 2) := by
    rw [two_mul_pow]; congr 1; omega
  have F5 : 2 * (2 ^ ((j - 1) / 2)) ^ 2 ≤ 2 ^ j := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have F6 : (2 * (3 * (128 * (2 ^ (i / 16)) ^ 6)) + 1) ^ 2 ≤ 2 ^ (73 + 43 * (i / 16) + i) := by
    have e : 128 * (2 ^ (i / 16)) ^ 6 = 2 ^ (7 + 6 * (i / 16)) := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, two_mul_pow]; congr 1; omega
    have e2 : 2 ^ (10 + 6 * (i / 16)) = 8 * 2 ^ (7 + 6 * (i / 16)) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, two_mul_pow]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (7 + 6 * (i / 16)) := Nat.one_le_two_pow
    have h1 : 2 * (3 * (128 * (2 ^ (i / 16)) ^ 6)) + 1 ≤ 2 ^ (10 + 6 * (i / 16)) := by
      rw [e, e2]; omega
    calc (2 * (3 * (128 * (2 ^ (i / 16)) ^ 6)) + 1) ^ 2 ≤ (2 ^ (10 + 6 * (i / 16))) ^ 2 :=
          Nat.pow_le_pow_left h1 2
      _ = 2 ^ ((10 + 6 * (i / 16)) * 2) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (73 + 43 * (i / 16) + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have F7 := big_scale hi₀ hi1
  have F8 : 2 ^ k * 2 ^ (3 + 3 * (i / 16) + j - k) = 2 ^ (3 + 3 * (i / 16) + j) := by
    rw [two_mul_pow]; congr 1; omega
  have hK : 0 < 2 ^ k := by positivity
  have hg : 0 < 2 ^ (j - 1 - k) := by positivity
  have hr : 0 < 2 ^ (i / 16) := by positivity
  have hq : 0 < 2 ^ ((j - 1) / 2 - k) := by positivity
  have hδ : 0 < 2 ^ ((j - 1) / 2) := by positivity
  have hm : 0 < 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by positivity
  have hκ2 : 2 ≤ 2 ^ (73 + 43 * (i / 16) + i) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (73 + 43 * (i / 16) + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpn : ∀ p ∈ Ps, ((2 * 2 ^ (j - 1 - k) * 2 ^ k : ℕ) : ℤ) ≤ Zsqrtd.norm p := by
    intro p hp
    rw [F3]
    exact (hPs p hp).le
  -- one window
  have hwin : ∀ t : ℕ,
      (∑ p ∈ Ps, #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
        (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p))) *
        (2 ^ (i / 16) * j) * 2 ≤ (8 * C + 1) * 2 ^ (3 + 3 * (i / 16) + j) := by
    intro t
    have hhi : min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l ≤ l := min_le_right _ _
    have hlen : min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l ≤
        t * 2 ^ (3 + 3 * (i / 16) + j - k) + 16 * (2 ^ (i / 16)) ^ 3 * 2 ^ (j - 1 - k) := by
      rw [F1]
      exact (min_le_left _ _).trans (by rw [add_mul, one_mul])
    have hlen' : min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l ≤
        t * 2 ^ (3 + 3 * (i / 16) + j - k) + 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) *
          2 ^ ((j - 1) / 2 - k) := by
      rw [F2]
      exact (min_le_left _ _).trans (by rw [add_mul, one_mul])
    have hheavy := window_count hc hB hK hg hr hq hδ hm (le_of_eq F4) F5 (le_of_eq F3) hb hinj hhit hhi
      hlen hlen' hPs hκ2 F6 (by exact_mod_cast F7)
    have hsplit := sum_split Ps (fun p => #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
      (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))
      (32 * (2 ^ (i / 16)) ^ 2) (16 * (2 ^ (i / 16)) ^ 3)
      (fun p hp => hits_le hK hg hb hinj (hhit p) (hpn p hp) hhi hlen)
    -- light part
    have hL : 32 * (2 ^ (i / 16)) ^ 2 * #Ps * (2 ^ (i / 16) * j) * 2 ≤
        8 * C * 2 ^ (3 + 3 * (i / 16) + j) := by
      have e1 : 32 * (2 ^ (i / 16)) ^ 2 * #Ps * (2 ^ (i / 16) * j) * 2 =
          64 * 2 ^ (3 * (i / 16)) * (j * #Ps) := by
        rw [show 3 * (i / 16) = (i / 16) * 3 by ring, pow_mul]; ring
      have e2 : 8 * C * 2 ^ (3 + 3 * (i / 16) + j) = 64 * 2 ^ (3 * (i / 16)) * (C * 2 ^ j) := by
        rw [show 3 + 3 * (i / 16) + j = 3 + (3 * (i / 16) + j) by ring, pow_add, pow_add]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hcheb
    -- heavy part
    have hH : 16 * (2 ^ (i / 16)) ^ 3 *
        #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤ #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
          (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
        (2 ^ (i / 16) * j) * 2 ≤ 2 ^ (3 + 3 * (i / 16) + j) := by
      have hb1 : (2 * (128 * (2 ^ (i / 16)) ^ 6) + 1) ^ 6 ≤ 2 ^ (54 + 36 * (i / 16)) := by
        have e : 128 * (2 ^ (i / 16)) ^ 6 = 2 ^ (7 + 6 * (i / 16)) := by
          rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, two_mul_pow]; congr 1; omega
        have e2 : 2 ^ (9 + 6 * (i / 16)) = 4 * 2 ^ (7 + 6 * (i / 16)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, two_mul_pow]; congr 1; omega
        have hpos : 1 ≤ 2 ^ (7 + 6 * (i / 16)) := Nat.one_le_two_pow
        have h1 : 2 * (128 * (2 ^ (i / 16)) ^ 6) + 1 ≤ 2 ^ (9 + 6 * (i / 16)) := by
          rw [e, e2]; omega
        calc (2 * (128 * (2 ^ (i / 16)) ^ 6) + 1) ^ 6 ≤ (2 ^ (9 + 6 * (i / 16))) ^ 6 :=
              Nat.pow_le_pow_left h1 6
          _ = 2 ^ ((9 + 6 * (i / 16)) * 6) := (pow_mul _ _ _).symm
          _ = 2 ^ (54 + 36 * (i / 16)) := by congr 1; ring
      have hb2 : 2 * (9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2)) ^ 2 ≤
          2 ^ (8 + 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)) := by
        rw [mul_pow, ← pow_mul, pow_add,
          show (j + 3 + 3 * (i / 16) - (j - 1) / 2) * 2 = 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)
            by ring]
        have : 0 < 2 ^ (2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)) := by positivity
        nlinarith
      have hj' : j ≤ 2 ^ (i + 1) := hi2.le
      -- everything times κ
      have key : 16 * (2 ^ (i / 16)) ^ 3 *
          #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
            #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
            (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
          (2 ^ (i / 16) * j) * 2 * 2 ^ (73 + 43 * (i / 16) + i) ≤
          2 ^ (3 + 3 * (i / 16) + j) * 2 ^ (73 + 43 * (i / 16) + i) := by
        calc 16 * (2 ^ (i / 16)) ^ 3 *
            #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
              #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
              (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
            (2 ^ (i / 16) * j) * 2 * 2 ^ (73 + 43 * (i / 16) + i)
            = 32 * (2 ^ (i / 16)) ^ 4 * j * (2 ^ (73 + 43 * (i / 16) + i) *
              #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
                #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
                (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter
                  (hit p))))) := by ring
          _ ≤ 32 * (2 ^ (i / 16)) ^ 4 * j * ((2 * (128 * (2 ^ (i / 16)) ^ 6) + 1) ^ 6 *
              (2 * (9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2)) ^ 2)) :=
            Nat.mul_le_mul_left _ hheavy
          _ ≤ 2 ^ 5 * 2 ^ (4 * (i / 16)) * 2 ^ (i + 1) * (2 ^ (54 + 36 * (i / 16)) *
              2 ^ (8 + 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2))) := by
            rw [show (2 ^ (i / 16)) ^ 4 = 2 ^ (4 * (i / 16)) by rw [← pow_mul]; congr 1; ring]
            exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) hj') (Nat.mul_le_mul hb1 hb2)
          _ = 2 ^ (5 + 4 * (i / 16) + (i + 1) + (54 + 36 * (i / 16) +
              (8 + 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)))) := by
            rw [two_mul_pow, two_mul_pow, two_mul_pow, two_mul_pow]
          _ ≤ 2 ^ (3 + 3 * (i / 16) + j + (73 + 43 * (i / 16) + i)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ (3 + 3 * (i / 16) + j) * 2 ^ (73 + 43 * (i / 16) + i) := (two_mul_pow _ _).symm
      exact Nat.le_of_mul_le_mul_right key (by positivity)
    calc (∑ p ∈ Ps, #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
          (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p))) *
          (2 ^ (i / 16) * j) * 2
        ≤ (32 * (2 ^ (i / 16)) ^ 2 * #Ps + 16 * (2 ^ (i / 16)) ^ 3 *
          #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
            #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
            (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p))))) *
          (2 ^ (i / 16) * j) * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsplit)
      _ = 32 * (2 ^ (i / 16)) ^ 2 * #Ps * (2 ^ (i / 16) * j) * 2 +
          16 * (2 ^ (i / 16)) ^ 3 *
          #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
            #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
            (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
          (2 ^ (i / 16) * j) * 2 := by ring
      _ ≤ 8 * C * 2 ^ (3 + 3 * (i / 16) + j) + 2 ^ (3 + 3 * (i / 16) + j) := add_le_add hL hH
      _ = (8 * C + 1) * 2 ^ (3 + 3 * (i / 16) + j) := by ring
  -- cover the path by windows
  set w := 2 ^ (3 + 3 * (i / 16) + j - k) with hw
  have hw0 : 0 < w := by positivity
  have hcover : ∀ p ∈ Ps, #((range l).filter (hit p)) ≤
      ∑ t ∈ range (l / w + 1),
        #((Ico (t * w) (min ((t + 1) * w) l)).filter (hit p)) := by
    intro p _
    have hsub : (range l).filter (hit p) ⊆ (range (l / w + 1)).biUnion
        (fun t => (Ico (t * w) (min ((t + 1) * w) l)).filter (hit p)) := by
      intro x hx
      rw [mem_filter, mem_range] at hx
      rw [mem_biUnion]
      refine ⟨x / w, mem_range.2 ?_,
        mem_filter.2 ⟨mem_Ico.2 ⟨Nat.div_mul_le_self x w, ?_⟩, hx.2⟩⟩
      · have := Nat.div_le_div_right (c := w) hx.1.le
        omega
      · rw [lt_min_iff]
        exact ⟨by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hw0, hx.1⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have hNw : (l / w + 1) * w ≤ 2 * l := by
    have := Nat.div_mul_le_self l w
    rw [add_mul, one_mul]
    omega
  have htotal : (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (i / 16) * j) * 2 ≤
      (8 * C + 1) * 2 ^ k * (2 * l) := by
    calc (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (i / 16) * j) * 2
        ≤ (∑ p ∈ Ps, ∑ t ∈ range (l / w + 1),
            #((Ico (t * w) (min ((t + 1) * w) l)).filter (hit p))) *
            (2 ^ (i / 16) * j) * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_le_sum hcover))
      _ = ∑ t ∈ range (l / w + 1), (∑ p ∈ Ps,
            #((Ico (t * w) (min ((t + 1) * w) l)).filter (hit p))) *
            (2 ^ (i / 16) * j) * 2 := by
          rw [sum_comm, sum_mul, sum_mul]
      _ ≤ ∑ _t ∈ range (l / w + 1), (8 * C + 1) * 2 ^ (3 + 3 * (i / 16) + j) :=
          sum_le_sum (fun t _ => hwin t)
      _ = (l / w + 1) * ((8 * C + 1) * (2 ^ k * w)) := by
          rw [sum_const, smul_eq_mul, card_range, F8]
      _ = (8 * C + 1) * 2 ^ k * ((l / w + 1) * w) := by ring
      _ ≤ (8 * C + 1) * 2 ^ k * (2 * l) := Nat.mul_le_mul_left _ hNw
  have hfin : (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (i / 16) * j) * 2 ≤
      (8 * C + 1) * l * 2 ^ k * 2 := by
    calc _ ≤ (8 * C + 1) * 2 ^ k * (2 * l) := htotal
      _ = (8 * C + 1) * l * 2 ^ k * 2 := by ring
  exact Nat.le_of_mul_le_mul_right hfin (by norm_num)

lemma log_scale {N : ℕ} (hN : 2 ≤ N) :
    2 ^ (Nat.log 2 (N - 1)) < N ∧ N ≤ 2 ^ (Nat.log 2 (N - 1) + 1) := by
  have h0 : N - 1 ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N - 1)
  omega

lemma window_fits {l j : ℕ} (hl : 2 ^ 19 ≤ l) (hj : (2 ^ j) ^ 10 < l ^ 7) :
    8 * 2 ^ (j + j / 5) ≤ l := by
  have h1 : (8 * 2 ^ (j + j / 5)) ^ 25 < l ^ 25 := by
    calc (8 * 2 ^ (j + j / 5)) ^ 25 = 2 ^ 75 * 2 ^ ((j + j / 5) * 25) := by
          rw [mul_pow, ← pow_mul]; norm_num
      _ ≤ 2 ^ 75 * 2 ^ (30 * j) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 75 * ((2 ^ j) ^ 10) ^ 3 := by
          rw [← pow_mul, ← pow_mul]; congr 2; ring
      _ < 2 ^ 75 * (l ^ 7) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hj (by norm_num)) (by positivity)
      _ ≤ l ^ 4 * (l ^ 7) ^ 3 := by
          apply Nat.mul_le_mul_right
          calc 2 ^ 75 ≤ (2 ^ 19) ^ 4 := by norm_num
            _ ≤ l ^ 4 := Nat.pow_le_pow_left hl 4
      _ = l ^ 25 := by ring
  exact (lt_of_pow_lt_pow_left₀ 25 (by positivity) h1).le

/-- Per-scale bound in division form, for the primes of `Pm` at scale `j`. -/
lemma scale_div {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_)) {k l C : ℕ}
    (hk : 2 ^ (8 * (32 + 2 * c₁)) ≤ k) (hl : 2 ^ 19 ≤ l) {b : ℕ → ℤ × ℤ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1))
    (hinj : Set.InjOn b (Set.Iio l)) {hit : GaussianInt → ℕ → Prop}
    (hhit : ∀ p j, hit p j ↔ ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hC : ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
      Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞))
    {Ps : Finset GaussianInt} {j : ℕ}
    (hPs : ∀ p ∈ Ps, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
      Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ ((2 ^ j : ℕ) : ℤ) < Zsqrtd.norm p ∧
      Zsqrtd.norm p ≤ ((2 ^ (j + 1) : ℕ) : ℤ)) :
    ∑ p ∈ Ps, #((range l).filter (hit p)) ≤
      (8 * C + 1) * l * 2 ^ k / (2 ^ (Nat.log 2 j / 16) * j) := by
  rcases Ps.eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · rw [he]; simp
  obtain ⟨_, h64, h10, hlo, hup⟩ := hPs p₀ hp₀
  -- the scale is large
  have hjk : 2 * k + 6 ≤ j := by
    by_contra hcon
    push Not at hcon
    have h1 : (2 : ℤ) ^ (j + 1) ≤ 2 ^ (2 * k + 6) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℤ) ^ (2 * k + 6) = 64 * ((2 : ℤ) ^ k) ^ 2 := by
      rw [pow_add, pow_mul']; norm_num; ring
    push_cast at hup
    linarith
  have hj0 : j ≠ 0 := by omega
  have hlog : 8 * (32 + 2 * c₁) ≤ Nat.log 2 j :=
    (Nat.le_log_iff_pow_le (by norm_num) hj0).2 (by omega)
  have hlj : Nat.log 2 j ≤ j := Nat.log_le_self 2 j
  -- the window fits in the path
  have hj10 : (2 ^ j) ^ 10 < l ^ 7 := by
    have h1 : (((2 ^ j : ℕ) : ℤ)) ^ 10 < Zsqrtd.norm p₀ ^ 10 :=
      pow_lt_pow_left₀ hlo (by positivity) (by norm_num)
    have : (((2 ^ j) ^ 10 : ℕ) : ℤ) < ((l ^ 7 : ℕ) : ℤ) := by
      push_cast
      push_cast at h1
      linarith
    exact_mod_cast this
  have hwl : 2 ^ (3 + 3 * (Nat.log 2 j / 16) + j - k) ≤ l := by
    refine le_trans ?_ (window_fits hl hj10)
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, two_mul_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Chebyshev
  have hcheb : j * #Ps ≤ C * 2 ^ j := by
    have hsub : (Ps : Set GaussianInt) ⊆ {p : GaussianInt | Prime p ∧
        Zsqrtd.norm p ≤ 2 ^ (j + 1)} := by
      intro p hp
      obtain ⟨h1, _, _, _, h5⟩ := hPs p (by exact_mod_cast hp)
      exact ⟨h1, by exact_mod_cast h5⟩
    have h1 := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((j * #Ps : ℕ) : ℕ∞) ≤ ((C * 2 ^ j : ℕ) : ℕ∞) := by
      push_cast
      exact (mul_le_mul' le_rfl h1).trans (by simpa using hC j)
    exact_mod_cast h2
  have hmain := scale_bound hc hB hjk hlog hb hinj hhit hwl (fun p hp => (hPs p hp).2.2.2.1) hcheb
  exact (Nat.le_div_iff_mul_le (by positivity)).2 hmain

set_option maxHeartbeats 1600000 in
/-- **Middle primes.** From Balog–Szemerédi–Gowers and a Chebyshev bound for Gaussian primes:
along a long path of `2^k × 2^k` boxes, few points are divisible by the square of a prime of
norm between `64 · 4^k` and `l^(7/10)`. -/
theorem middle_primes
    (hBSG : ∃ c₁ : ℕ, 1 ≤ c₁ ∧ (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    (hCheb : ∃ C : ℕ, ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
      Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
      Set.InjOn b (Set.Iio l) → (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1) →
      4 * Set.encard {z : GaussianInt | z ≠ 0 ∧ (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
          Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z} ≤ ((l * (2 ^ k) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨c₁, hc, hB⟩ := hBSG
  obtain ⟨C, hC⟩ := hCheb
  refine ⟨2 ^ (8 * (32 + 2 * c₁)) + 8 * C + 8, fun k hk => ⟨2 ^ 19, fun l hl b hinj hb => ?_⟩⟩
  have hk1 : 2 ^ (8 * (32 + 2 * c₁)) ≤ k := by omega
  have hKbig : 128 * (8 * C + 1) ≤ 2 ^ k := by
    have h1 : 8 * C + 1 < 2 ^ (8 * C + 1) := Nat.lt_two_pow_self
    calc 128 * (8 * C + 1) ≤ 2 ^ 7 * 2 ^ (8 * C + 1) :=
          Nat.mul_le_mul (by norm_num) h1.le
      _ = 2 ^ (7 + (8 * C + 1)) := two_mul_pow _ _
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by
          have h0 : 0 < 2 ^ (8 * (32 + 2 * c₁)) := by positivity
          omega)
  have hl1 : 1 ≤ l := by
    have : 0 < 2 ^ 19 := by positivity
    omega
  have hXz : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
  have hnl : ∀ p : GaussianInt, Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 → Zsqrtd.norm p ≤ l := by
    intro p h
    by_contra hcon
    push Not at hcon
    have h1 : (l : ℤ) ^ 10 < Zsqrtd.norm p ^ 10 :=
      pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    have h2 : (l : ℤ) ^ 7 ≤ (l : ℤ) ^ 10 :=
      pow_le_pow_right₀ (by exact_mod_cast hl1) (by norm_num)
    linarith
  have hmemPm : ∀ p : GaussianInt, Prime p → 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p →
      Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 →
      p ∈ ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(l : ℤ)) (l : ℤ)) ×ˢ (Finset.Icc (-(l : ℤ)) (l : ℤ))))).filter (fun p : GaussianInt => Prime p ∧
        64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧ Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7) := by
    intro p h1 h2 h3
    rw [mem_filter]
    have hn := hnl p h3
    have hl' := l1_le_norm p
    have a1 := abs_nonneg p.re
    have a2 := abs_nonneg p.im
    exact ⟨mem_ebox (by linarith) (by linarith), h1, h2, h3⟩
  obtain ⟨hit, hhit⟩ : ∃ hit : GaussianInt → ℕ → Prop,
      ∀ p j, hit p j ↔ ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z :=
    ⟨fun p j => ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z, fun _ _ => Iff.rfl⟩
  choose! zf hzf using (fun (x : GaussianInt × ℕ) (h : hit x.1 x.2) => (hhit x.1 x.2).1 h)
  have hcover : {z : GaussianInt | z ≠ 0 ∧ (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
        Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z} ⊆
      (((((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(l : ℤ)) (l : ℤ)) ×ˢ (Finset.Icc (-(l : ℤ)) (l : ℤ))))).filter (fun p : GaussianInt => Prime p ∧
        64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧ Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7)).biUnion
        (fun p => ((range l).filter (hit p)).image (fun j => zf (p, j))) :
          Finset GaussianInt) : Set GaussianInt) := by
    rintro z ⟨_, ⟨j, hj, hbox⟩, p, hp, h64, h10, hdvd⟩
    have hjp : hit p j := (hhit p j).2 ⟨z, hbox, hdvd⟩
    obtain ⟨hbox', hdvd'⟩ := hzf (p, j) hjp
    have hzeq : zf (p, j) = z := by
      by_contra hne
      have hgap := hit_gap hb (le_refl j) hj hbox' hbox hdvd' hdvd hne
      simp at hgap
      nlinarith
    exact mem_coe.2 (mem_biUnion.2 ⟨p, hmemPm p hp h64 h10,
      mem_image.2 ⟨j, mem_filter.2 ⟨mem_range.2 hj, hjp⟩, hzeq⟩⟩)
  set Pm := ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(l : ℤ)) (l : ℤ)) ×ˢ (Finset.Icc (-(l : ℤ)) (l : ℤ))))).filter (fun p : GaussianInt => Prime p ∧
    64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧ Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7) with hPm
  have hcard : Set.encard {z : GaussianInt | z ≠ 0 ∧
      (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
        Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z} ≤
      ((∑ p ∈ Pm, #((range l).filter (hit p)) : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hcover).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_biUnion_le.trans (sum_le_sum (fun p _ => card_image_le))
  have hN2 : ∀ p ∈ Pm, 2 ≤ (Zsqrtd.norm p).toNat := by
    intro p hp
    rw [hPm, mem_filter] at hp
    have h64 := hp.2.2.1
    have : (2 : ℤ) ≤ Zsqrtd.norm p := by nlinarith
    omega
  have hsc : ∀ p ∈ Pm, Nat.log 2 ((Zsqrtd.norm p).toNat - 1) ∈ range l := by
    intro p hp
    have hN := hN2 p hp
    rw [hPm, mem_filter] at hp
    have hn := hnl p hp.2.2.2
    obtain ⟨s1, _⟩ := log_scale hN
    rw [mem_range]
    have h3 : Nat.log 2 ((Zsqrtd.norm p).toNat - 1) <
        2 ^ Nat.log 2 ((Zsqrtd.norm p).toNat - 1) := Nat.lt_two_pow_self
    omega
  have hfiber := sum_fiberwise_of_maps_to hsc (fun p => #((range l).filter (hit p)))
  have hper : ∀ j ∈ range l,
      ∑ p ∈ Pm.filter (fun p => Nat.log 2 ((Zsqrtd.norm p).toNat - 1) = j),
        #((range l).filter (hit p)) ≤
      (8 * C + 1) * l * 2 ^ k / (2 ^ (Nat.log 2 j / 16) * j) := by
    intro j _
    apply scale_div hc hB hk1 hl hb hinj hhit hC
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpm, hscp⟩ := hp
    have hN := hN2 p hpm
    rw [hPm, mem_filter] at hpm
    obtain ⟨_, hp1, h64, h10⟩ := hpm
    obtain ⟨s1, s2⟩ := log_scale hN
    rw [hscp] at s1 s2
    have hnn := norm_nonneg' p
    refine ⟨hp1, h64, h10, ?_, ?_⟩
    · have h : ((2 ^ j : ℕ) : ℤ) < (((Zsqrtd.norm p).toNat : ℕ) : ℤ) := by exact_mod_cast s1
      rwa [Int.toNat_of_nonneg hnn] at h
    · have h : (((Zsqrtd.norm p).toNat : ℕ) : ℤ) ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by
        exact_mod_cast s2
      rwa [Int.toNat_of_nonneg hnn] at h
  have htot : ∑ p ∈ Pm, #((range l).filter (hit p)) ≤
      32 * ((8 * C + 1) * l * 2 ^ k) := by
    rw [← hfiber]
    exact (sum_le_sum hper).trans (series_bound _ l)
  have hfinal : 4 * (∑ p ∈ Pm, #((range l).filter (hit p))) ≤ l * (2 ^ k) ^ 2 := by
    calc 4 * (∑ p ∈ Pm, #((range l).filter (hit p)))
        ≤ 4 * (32 * ((8 * C + 1) * l * 2 ^ k)) := Nat.mul_le_mul_left _ htot
      _ = l * 2 ^ k * (128 * (8 * C + 1)) := by ring
      _ ≤ l * 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hKbig
      _ = l * (2 ^ k) ^ 2 := by ring
  calc 4 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
          Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z}
      ≤ 4 * ((∑ p ∈ Pm, #((range l).filter (hit p)) : ℕ) : ℕ∞) :=
        mul_le_mul' le_rfl hcard
    _ = ((4 * (∑ p ∈ Pm, #((range l).filter (hit p))) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((l * (2 ^ k) ^ 2 : ℕ) : ℕ∞) := by exact_mod_cast hfinal

end Part3

theorem main : H1 → H2 → OMA.R_mo_319175_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨k₀, hk⟩ := middle_primes h1 h2
  refine ⟨k₀, fun k hkk => ?_⟩
  obtain ⟨l₀, hl⟩ := hk k hkk
  exact ⟨l₀, fun l hll b hinj hadj => hl l hll b hinj hadj⟩

end OMA.R_mo_319175_R1_H1_R1_H3_R1
