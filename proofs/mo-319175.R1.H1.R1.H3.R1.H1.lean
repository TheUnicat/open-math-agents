import OMAReductions.R_mo_319175_R1_H1_R1_H3_R1

-- Problem: step H1 of mo-319175.R1.H1.R1.H3.R1 (Balog-Szemeredi-Gowers, dense slanted form)
-- Credit: @TheUnicat
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Balog–Szemerédi–Gowers, graph form with a dense subgraph
-/

open Finset
open Classical
open scoped Pointwise

namespace MoatLeaf

set_option maxHeartbeats 1600000 in
/-- **Balog–Szemerédi–Gowers.** A dense bipartite graph `G ⊆ A × B` whose sums `f a + g b` along
edges lie in a small set contains a dense subgraph on `A' × B'` with `f A' + g B'` small. -/
theorem bsg_graph {X M : Type*} [DecidableEq X] [AddCommGroup M] [DecidableEq M] (f g : X → M)
    (hf : Function.Injective f) (hg : Function.Injective g) (n K : ℕ) (hK : 1 ≤ K)
    (A B : Finset X) (hA : #A ≤ n) (hB : #B ≤ n) (G : Finset (X × X)) (hG : G ⊆ A ×ˢ B)
    (hdense : n ^ 2 ≤ K * #G) (S : Finset M) (hS : #S ≤ K * n)
    (hsum : ∀ p ∈ G, f p.1 + g p.2 ∈ S) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, n ^ 2 ≤ 24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) ∧
      #(A'.image f + B'.image g) ≤ 24576 * K ^ 8 * n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    exact ⟨∅, empty_subset _, ∅, empty_subset _, by simp, by simp⟩
  -- Step 1: prune the vertices of `A` of low degree
  have hGle : #G ≤ ∑ a ∈ A, #(B.filter (fun b => (a, b) ∈ G)) := by
    have hsub : G ⊆ A.biUnion (fun a => (B.filter (fun b => (a, b) ∈ G)).image
        (fun b => (a, b))) := by
      intro p hp
      have h := mem_product.1 (hG hp)
      exact mem_biUnion.2 ⟨p.1, h.1, mem_image.2 ⟨p.2, mem_filter.2 ⟨h.2, hp⟩, rfl⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun a _ => card_image_le)))
  have hsplit := sum_filter_add_sum_filter_not A
    (fun a => n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G)))
    (fun a => #(B.filter (fun b => (a, b) ∈ G)))
  have hlow : 2 * K * ∑ a ∈ A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))),
      #(B.filter (fun b => (a, b) ∈ G)) ≤ n * n := by
    rw [mul_sum]
    calc ∑ a ∈ A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))),
          2 * K * #(B.filter (fun b => (a, b) ∈ G))
        ≤ ∑ _a ∈ A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))), n :=
          sum_le_sum (fun a ha => by
            have := (mem_filter.1 ha).2
            omega)
      _ = #(A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G)))) * n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ n * n := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hA)
  set A₁ := A.filter (fun a => n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))) with hA₁
  have hA₁A : A₁ ⊆ A := filter_subset _ _
  have hA₁deg : ∀ a ∈ A₁, n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G)) :=
    fun a ha => (mem_filter.1 ha).2
  have he₁ : n ^ 2 ≤ 2 * K * ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G)) := by
    have h1 := Nat.mul_le_mul_left (2 * K) hGle
    rw [← hsplit, mul_add] at h1
    have h2 : 2 * (n ^ 2) ≤ 2 * K * #G := by nlinarith
    rw [pow_two] at h2 ⊢
    omega
  -- Step 2: choose `b₀` whose neighbourhood has few pairs with small codegree
  have hdc : ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G)) =
      ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => (a, b) ∈ G)
  have hCS : (∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G))) ^ 2 ≤
      n * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2 :=
    (sq_sum_le_card_mul_sum_sq).trans (Nat.mul_le_mul_right _ hB)
  have hd2 : n * n * n ≤ 4 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2 := by
    rw [← hdc] at hCS
    have h1 : (n ^ 2) ^ 2 ≤ (2 * K * ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G))) ^ 2 :=
      Nat.pow_le_pow_left he₁ 2
    have h2 : n * (n * n * n) ≤ n * (4 * K ^ 2 *
        ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := by
      have h3 := Nat.mul_le_mul_left (4 * K ^ 2) hCS
      calc n * (n * n * n) = (n ^ 2) ^ 2 := by ring
        _ ≤ (2 * K * ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G))) ^ 2 := h1
        _ = 4 * K ^ 2 * (∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G))) ^ 2 := by ring
        _ ≤ 4 * K ^ 2 * (n * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := h3
        _ = n * (4 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h2 hn
  -- bad pairs: codegree below `n / T`, with `T = 512 K ^ 3`
  set BP := (A₁ ×ˢ A₁).filter (fun p : X × X =>
    512 * K ^ 3 * #(B.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) < n) with hBP
  have hbadsum : ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) =
      ∑ p ∈ BP, #(B.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (p : X × X) b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)).symm
  have hbadle : 512 * K ^ 3 * ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) ≤
      n * n * n := by
    rw [hbadsum, mul_sum]
    calc ∑ p ∈ BP, 512 * K ^ 3 * #(B.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G))
        ≤ ∑ _p ∈ BP, n := sum_le_sum (fun p hp => ((mem_filter.1 hp).2).le)
      _ = #BP * n := by rw [sum_const, smul_eq_mul]
      _ ≤ n * n * n := by
          apply Nat.mul_le_mul_right
          calc #BP ≤ #(A₁ ×ˢ A₁) := card_filter_le _ _
            _ = #A₁ * #A₁ := card_product _ _
            _ ≤ n * n := Nat.mul_le_mul ((card_le_card hA₁A).trans hA) ((card_le_card hA₁A).trans hA)
  obtain ⟨b₀, hb₀, hb₁⟩ : ∃ b₀ ∈ B, 8 * K ^ 2 * (32 * K) *
      #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) + n ^ 2 ≤
      8 * K ^ 2 * #(A₁.filter (fun a => (a, b₀) ∈ G)) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hs := sum_le_sum (fun b hb => (hcon b hb).le)
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at hs
    have h1 : #B * n ^ 2 ≤ n * n * n := by
      calc #B * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hB
        _ = n * n * n := by ring
    have h2 : 2 * (8 * K ^ 2 * (32 * K) *
        ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G))) ≤ n * n * n := by
      calc 2 * (8 * K ^ 2 * (32 * K) *
            ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)))
          = 512 * K ^ 3 * ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) := by ring
        _ ≤ n * n * n := hbadle
    have h3 : 0 < n * n * n := by positivity
    have h4 : 8 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2 =
        2 * (4 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := by ring
    omega
  -- Step 3: `A₂` = neighbourhood of `b₀`; remove the vertices in many bad pairs
  set A₂ := A₁.filter (fun a => (a, b₀) ∈ G) with hA₂
  have hA₂A₁ : A₂ ⊆ A₁ := filter_subset _ _
  have hKpos : 0 < 8 * K ^ 2 := by positivity
  have hm₂n : n ^ 2 ≤ 8 * K ^ 2 * #A₂ ^ 2 := le_trans (Nat.le_add_left _ _) hb₁
  have hbad₀ : 32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) ≤ #A₂ ^ 2 := by
    have h : 8 * K ^ 2 * (32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G))) ≤
        8 * K ^ 2 * #A₂ ^ 2 := by
      calc 8 * K ^ 2 * (32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)))
          = 8 * K ^ 2 * (32 * K) * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) := by
            ring
        _ ≤ 8 * K ^ 2 * #A₂ ^ 2 := le_trans (Nat.le_add_right _ _) hb₁
    exact Nat.le_of_mul_le_mul_left h hKpos
  have hm₂pos : 0 < #A₂ := by
    by_contra h
    have h0 : #A₂ = 0 := by omega
    rw [h0] at hm₂n
    have : 0 < n ^ 2 := by positivity
    omega
  have hn3 : n ≤ 3 * K * #A₂ := by
    by_contra hcon
    push Not at hcon
    have h1 : (3 * K * #A₂) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hcon (by norm_num)
    have h2 : 8 * K ^ 2 * #A₂ ^ 2 ≤ (3 * K * #A₂) ^ 2 := by
      have : 0 ≤ K ^ 2 * #A₂ ^ 2 := Nat.zero_le _
      nlinarith
    omega
  have hsplit2 := card_filter_add_card_filter_not (s := A₂)
    (fun a => 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂)
  have hCsum : ∑ a ∈ A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂),
      #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤
      #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) := by
    have hdisj : ((A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂) :
        Finset X) : Set X).PairwiseDisjoint
        (fun a => (A₂.filter (fun a' => (a, a') ∈ BP)).image (fun a' => (a, a'))) := by
      intro a _ a' _ hne
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      obtain ⟨x, _, rfl⟩ := mem_image.1 hp
      obtain ⟨y, _, hy⟩ := mem_image.1 hp'
      exact hne (Prod.mk.inj hy).1.symm
    have hcard := card_biUnion hdisj
    have himg : ∀ a ∈ A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂),
        #((A₂.filter (fun a' => (a, a') ∈ BP)).image (fun a' => (a, a'))) =
        #(A₂.filter (fun a' => (a, a') ∈ BP)) :=
      fun a _ => card_image_of_injective _ (Prod.mk_right_injective a)
    rw [sum_congr rfl himg] at hcard
    rw [← hcard]
    apply card_le_card
    intro p hp
    obtain ⟨a, ha, hp⟩ := mem_biUnion.1 hp
    obtain ⟨a', ha', rfl⟩ := mem_image.1 hp
    have h1 := (mem_filter.1 (mem_of_mem_filter a ha)).2
    have h2 := mem_filter.1 ha'
    exact mem_filter.2 ⟨h2.2, h1, (mem_filter.1 h2.1).2⟩
  set A' := A₂.filter (fun a => 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂) with hA'
  have hA'A₂ : A' ⊆ A₂ := filter_subset _ _
  have hA'big : #A₂ ≤ 2 * #A' := by
    have h1 : #(A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂)) *
        #A₂ ≤ 16 * K * ∑ a ∈ A₂.filter
          (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂),
          #(A₂.filter (fun a' => (a, a') ∈ BP)) := by
      rw [mul_sum, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun a ha => by
        have := (mem_filter.1 ha).2
        omega)
    have h2 := Nat.mul_le_mul_left (16 * K) hCsum
    have h3 : 2 * (16 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G))) ≤ #A₂ ^ 2 := by
      calc 2 * (16 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)))
          = 32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) := by ring
        _ ≤ #A₂ ^ 2 := hbad₀
    have h4 : 2 * #(A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂)) *
        #A₂ ≤ #A₂ * #A₂ := by
      rw [pow_two] at h3
      linarith
    have h5 := Nat.le_of_mul_le_mul_right h4 hm₂pos
    omega
  -- Step 4: `B'` = vertices with many neighbours in `A'`
  have hA'A₁ : A' ⊆ A₁ := hA'A₂.trans hA₂A₁
  have hdc2 : ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) =
      ∑ b ∈ B, #(A'.filter (fun a => (a, b) ∈ G)) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => (a, b) ∈ G)
  have hlowA' : n * #A' ≤ 2 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) := by
    rw [mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun a ha => hA₁deg a (hA'A₁ ha))
  have hsplit3 := sum_filter_add_sum_filter_not B
    (fun b => #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G)))
    (fun b => #(A'.filter (fun a => (a, b) ∈ G)))
  have hlowB : 4 * K * ∑ b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))),
      #(A'.filter (fun a => (a, b) ∈ G)) ≤ #A' * n := by
    rw [mul_sum]
    calc ∑ b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))),
          4 * K * #(A'.filter (fun a => (a, b) ∈ G))
        ≤ ∑ _b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))), #A' :=
          sum_le_sum (fun b hb => by
            have := (mem_filter.1 hb).2
            omega)
      _ = #(B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G)))) * #A' := by
          rw [sum_const, smul_eq_mul]
      _ ≤ #A' * n := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans hB)
  set B' := B.filter (fun b => #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))) with hB'
  have heB' : n * #A' ≤ 4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) := by
    have h1 : 4 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) =
        4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) +
        4 * K * ∑ b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))),
          #(A'.filter (fun a => (a, b) ∈ G)) := by
      rw [hdc2, ← hsplit3, mul_add]
    have h2 : 4 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) =
        2 * (2 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G))) := by ring
    have h3 : #A' * n = n * #A' := mul_comm _ _
    omega
  have hedges : ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) ≤
      #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := by
    have hdisj : ((B' : Finset X) : Set X).PairwiseDisjoint
        (fun b => (A'.filter (fun a => (a, b) ∈ G)).image (fun a => (a, b))) := by
      intro b _ b' _ hne
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      obtain ⟨x, _, rfl⟩ := mem_image.1 hp
      obtain ⟨y, _, hy⟩ := mem_image.1 hp'
      exact hne (Prod.mk.inj hy).2.symm
    have hcard := card_biUnion hdisj
    have himg : ∀ b ∈ B', #((A'.filter (fun a => (a, b) ∈ G)).image (fun a => (a, b))) =
        #(A'.filter (fun a => (a, b) ∈ G)) :=
      fun b _ => card_image_of_injective _ (Prod.mk_left_injective b)
    rw [sum_congr rfl himg] at hcard
    rw [← hcard]
    apply card_le_card
    intro p hp
    obtain ⟨b, hb, hp⟩ := mem_biUnion.1 hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    have h2 := mem_filter.1 ha
    exact mem_filter.2 ⟨h2.2, h2.1, hb⟩
  have hdenseAB : n ^ 2 ≤ 24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := by
    have h1 : n * n ≤ n * (3 * K * #A₂) := Nat.mul_le_mul_left _ hn3
    have h2 : n * (3 * K * #A₂) ≤ n * (3 * K * (2 * #A')) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA'big)
    have h3 : 6 * K * (n * #A') ≤ 6 * K * (4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G))) :=
      Nat.mul_le_mul_left _ heB'
    have h4 : 24 * K ^ 2 * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) ≤
        24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := Nat.mul_le_mul_left _ hedges
    calc n ^ 2 = n * n := pow_two n
      _ ≤ n * (3 * K * (2 * #A')) := h1.trans h2
      _ = 6 * K * (n * #A') := by ring
      _ ≤ 6 * K * (4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G))) := h3
      _ = 24 * K ^ 2 * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) := by ring
      _ ≤ 24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := h4
  refine ⟨A', hA'A₁.trans hA₁A, B', filter_subset _ _, hdenseAB, ?_⟩
  -- Step 5: every sum `f a + g b` has many representations `s₁ - s₂ + s₃`
  have hfiber : ∀ v ∈ A'.image f + B'.image g, n * #A₂ ≤ 16 * K * (512 * K ^ 3) *
      #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    have hbB' := mem_filter.1 hb
    have haA' := mem_filter.1 ha
    have hsplit4 := card_filter_add_card_filter_not (s := A'.filter (fun a' => (a', b) ∈ G))
      (fun a' => (a, a') ∉ BP)
    have hbadle' : #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => ¬ (a, a') ∉ BP)) ≤
        #(A₂.filter (fun a' => (a, a') ∈ BP)) := by
      apply card_le_card
      intro a' ha'
      rw [mem_filter, mem_filter] at ha'
      exact mem_filter.2 ⟨hA'A₂ ha'.1.1, not_not.1 ha'.2⟩
    have hgood : #A₂ ≤ 16 * K *
        #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP)) := by
      have h1 := hbB'.2
      have h2 := haA'.2
      have h3 := Nat.mul_le_mul_left (16 * K) hbadle'
      have h4 : 16 * K * #(A'.filter (fun a' => (a', b) ∈ G)) =
          16 * K * #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP)) +
          16 * K * #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => ¬ (a, a') ∉ BP)) := by
        rw [← hsplit4, mul_add]
      have h5 : 16 * K * #(A'.filter (fun a' => (a', b) ∈ G)) =
          4 * (4 * K * #(A'.filter (fun a' => (a', b) ∈ G))) := by ring
      omega
    have hcodeg : ∀ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
        n ≤ 512 * K ^ 3 * #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) := by
      intro a' ha'
      rw [mem_filter, mem_filter] at ha'
      by_contra hcon
      push Not at hcon
      exact ha'.2 (mem_filter.2 ⟨mem_product.2 ⟨hA₂A₁ haA'.1, hA'A₁ ha'.1.1⟩, hcon⟩)
    have hpaths : ∑ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
        #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) ≤
        #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = f a + g b)) := by
      have hdisj : (((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP) :
          Finset X) : Set X).PairwiseDisjoint
          (fun a' => (B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)).image
            (fun b'' => (f a + g b'', f a' + g b'', f a' + g b))) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro p hp hp'
        obtain ⟨x, _, rfl⟩ := mem_image.1 hp
        obtain ⟨y, _, hy⟩ := mem_image.1 hp'
        have h3 := (Prod.mk.inj (Prod.mk.inj hy).2).2
        exact hne (hf (add_right_cancel h3)).symm
      have hcard := card_biUnion hdisj
      have himg : ∀ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
          #((B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)).image
            (fun b'' => (f a + g b'', f a' + g b'', f a' + g b))) =
          #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) := by
        intro a' _
        apply card_image_of_injective
        intro b₁ b₂ h
        exact hg (add_left_cancel (Prod.mk.inj h).1)
      rw [sum_congr rfl himg] at hcard
      rw [← hcard]
      apply card_le_card
      intro p hp
      obtain ⟨a', ha', hp⟩ := mem_biUnion.1 hp
      obtain ⟨b'', hb'', rfl⟩ := mem_image.1 hp
      rw [mem_filter, mem_filter] at ha'
      have h2 := (mem_filter.1 hb'').2
      refine mem_filter.2 ⟨mem_product.2 ⟨hsum _ h2.1, mem_product.2 ⟨hsum _ h2.2,
        hsum _ ha'.1.2⟩⟩, ?_⟩
      simp only
      abel
    have h1 : n * #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP)) ≤
        512 * K ^ 3 * ∑ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
          #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) := by
      rw [mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hcodeg
    calc n * #A₂ ≤ n * (16 * K *
          #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP))) :=
          Nat.mul_le_mul_left _ hgood
      _ = 16 * K * (n * #((A'.filter (fun a' => (a', b) ∈ G)).filter
          (fun a' => (a, a') ∉ BP))) := by ring
      _ ≤ 16 * K * (512 * K ^ 3 * ∑ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter
          (fun a' => (a, a') ∉ BP), #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G))) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ 16 * K * (512 * K ^ 3 *
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = f a + g b))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpaths)
      _ = 16 * K * (512 * K ^ 3) *
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = f a + g b)) := by
          ring
  have hsumfib : ∑ v ∈ A'.image f + B'.image g,
      #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) ≤
      #(S ×ˢ S ×ˢ S) := by
    have h := sum_card_fiberwise_eq_card_filter (S ×ˢ S ×ˢ S) (A'.image f + B'.image g)
      (fun t : M × M × M => t.1 - t.2.1 + t.2.2)
    exact le_of_eq_of_le h (card_filter_le _ _)
  have hS3 : #(S ×ˢ S ×ˢ S) ≤ (K * n) ^ 3 := by
    rw [card_product, card_product]
    calc #S * (#S * #S) ≤ (K * n) * ((K * n) * (K * n)) :=
          Nat.mul_le_mul hS (Nat.mul_le_mul hS hS)
      _ = (K * n) ^ 3 := by ring
  have hmain : #(A'.image f + B'.image g) * (n * #A₂) ≤ 16 * K * (512 * K ^ 3) * (K * n) ^ 3 := by
    calc #(A'.image f + B'.image g) * (n * #A₂)
        = ∑ _v ∈ A'.image f + B'.image g, n * #A₂ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ A'.image f + B'.image g, 16 * K * (512 * K ^ 3) *
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) :=
          sum_le_sum hfiber
      _ = 16 * K * (512 * K ^ 3) * ∑ v ∈ A'.image f + B'.image g,
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) := by
          rw [mul_sum]
      _ ≤ 16 * K * (512 * K ^ 3) * (K * n) ^ 3 :=
          Nat.mul_le_mul_left _ (hsumfib.trans hS3)
  have hfin : #(A'.image f + B'.image g) * (n * n) ≤ 24576 * K ^ 8 * n * (n * n) := by
    calc #(A'.image f + B'.image g) * (n * n)
        ≤ #(A'.image f + B'.image g) * (n * (3 * K * #A₂)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn3)
      _ = 3 * K * (#(A'.image f + B'.image g) * (n * #A₂)) := by ring
      _ ≤ 3 * K * (16 * K * (512 * K ^ 3) * (K * n) ^ 3) := Nat.mul_le_mul_left _ hmain
      _ = 24576 * K ^ 8 * n * (n * n) := by ring
  exact Nat.le_of_mul_le_mul_right hfin (Nat.mul_pos hn hn)

/-- The statement of the reduction step: dense, slanted Balog–Szemerédi–Gowers in `ℤ[i]` with
polynomial losses. -/
theorem bsg_slanted :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (μ ν : GaussianInt), μ ≠ 0 → ν ≠ 0 → ∀ (n : ℕ) (κ : ℚ≥0), 2 ≤ κ →
    ∀ (P Q : Finset GaussianInt), #P ≤ n → #Q ≤ n →
    ∀ G : Finset (GaussianInt × GaussianInt), G ⊆ P ×ˢ Q → (n : ℚ≥0) ^ 2 ≤ κ * #G →
    ∀ S : Finset GaussianInt, (#S : ℚ≥0) ≤ κ * n → (∀ p ∈ G, μ * p.1 + ν * p.2 ∈ S) →
    ∃ P' ⊆ P, ∃ Q' ⊆ Q,
      (n : ℚ≥0) ^ 2 ≤ κ ^ c * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) ∧
      (#(P'.image (AddMonoidHom.mulLeft μ) + Q'.image (AddMonoidHom.mulLeft ν)) : ℚ≥0) ≤
        κ ^ c * n := by
  refine ⟨31, by norm_num, ?_⟩
  intro μ ν hμ hν n κ hκ P Q hP hQ G hG hdense S hS hsum
  have hκ1 : (1 : ℚ≥0) ≤ κ := le_trans (by norm_num) hκ
  have hKκ : κ ≤ (⌈κ⌉₊ : ℚ≥0) := Nat.le_ceil κ
  have hK1 : 1 ≤ ⌈κ⌉₊ := Nat.one_le_ceil_iff.2 (lt_of_lt_of_le (by norm_num) hκ)
  have hK2 : (⌈κ⌉₊ : ℚ≥0) ≤ κ ^ 2 := by
    have h1 : (⌈κ⌉₊ : ℚ≥0) < κ + 1 := Nat.ceil_lt_add_one (by positivity)
    calc (⌈κ⌉₊ : ℚ≥0) ≤ κ + 1 := h1.le
      _ ≤ κ + κ := by gcongr
      _ = 2 * κ := by ring
      _ ≤ κ * κ := by gcongr
      _ = κ ^ 2 := by ring
  have hd : n ^ 2 ≤ ⌈κ⌉₊ * #G := by
    have : ((n ^ 2 : ℕ) : ℚ≥0) ≤ ((⌈κ⌉₊ * #G : ℕ) : ℚ≥0) := by
      push_cast
      exact hdense.trans (by gcongr)
    exact_mod_cast this
  have hS' : #S ≤ ⌈κ⌉₊ * n := by
    have : ((#S : ℕ) : ℚ≥0) ≤ ((⌈κ⌉₊ * n : ℕ) : ℚ≥0) := by
      push_cast
      exact hS.trans (by gcongr)
    exact_mod_cast this
  obtain ⟨P', hP', Q', hQ', h1, h2⟩ := bsg_graph (AddMonoidHom.mulLeft μ) (AddMonoidHom.mulLeft ν)
    (mul_right_injective₀ hμ) (mul_right_injective₀ hν) n ⌈κ⌉₊ hK1 P Q hP hQ G hG hd S hS' hsum
  have h2pow : ∀ m : ℕ, (2 : ℚ≥0) ^ m ≤ κ ^ m := fun m => pow_le_pow_left₀ (by norm_num) hκ m
  have c1 : (24 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 2 ≤ κ ^ 31 := by
    calc (24 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 2 ≤ 2 ^ 5 * (κ ^ 2) ^ 2 := by
          gcongr
          norm_num
      _ ≤ κ ^ 5 * (κ ^ 2) ^ 2 := by gcongr
      _ = κ ^ 9 := by ring
      _ ≤ κ ^ 31 := pow_le_pow_right₀ hκ1 (by norm_num)
  have c2 : (24576 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 8 ≤ κ ^ 31 := by
    calc (24576 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 8 ≤ 2 ^ 15 * (κ ^ 2) ^ 8 := by
          gcongr
          norm_num
      _ ≤ κ ^ 15 * (κ ^ 2) ^ 8 := by gcongr
      _ = κ ^ 31 := by ring
  refine ⟨P', hP', Q', hQ', ?_, ?_⟩
  · calc (n : ℚ≥0) ^ 2 ≤ ((24 * ⌈κ⌉₊ ^ 2 * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) : ℕ) : ℚ≥0) := by
          exact_mod_cast h1
      _ = (24 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 2 * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) := by
          push_cast; ring
      _ ≤ κ ^ 31 * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) := by gcongr
  · calc (#(P'.image (AddMonoidHom.mulLeft μ) + Q'.image (AddMonoidHom.mulLeft ν)) : ℚ≥0)
        ≤ ((24576 * ⌈κ⌉₊ ^ 8 * n : ℕ) : ℚ≥0) := by exact_mod_cast h2
      _ = (24576 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 8 * n := by push_cast; ring
      _ ≤ κ ^ 31 * n := by gcongr

end MoatLeaf

theorem OMA.solution : OMA.R_mo_319175_R1_H1_R1_H3_R1.H1 := MoatLeaf.bsg_slanted
