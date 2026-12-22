import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

open Real Filter Topology

namespace Cloitre

/-- `y κ n = (n + sin n / (2 sin (1/2))) log n / κ`; `κ = 1` is OEIS A218851, `κ = 2` is Cloitre's paper. -/
noncomputable def y (κ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + Real.sin n / (2 * Real.sin (1 / 2))) * Real.log n / κ

/-- The sequence of odd integers. -/
noncomputable def a (κ : ℝ) (n : ℕ) : ℤ := 2 * ⌊y κ n⌋ + 1

/-- Number of consecutive pairs with gap `2m` whose smaller term is at most `N`. -/
noncomputable def cnt (κ : ℝ) (m N : ℕ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ a κ n ≤ N ∧ a κ (n + 1) - a κ n = 2 * m}

lemma c_bound : 0 < 1 / (2 * Real.sin (1 / 2)) ∧ 1 / (2 * Real.sin (1 / 2)) ≤ 2 := by
  have h := Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num)
  have h2 : (1 / 4 : ℝ) ≤ Real.sin (1 / 2) := by norm_num at h ⊢; linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]; linarith

lemma sinc_bound (x : ℝ) : |Real.sin x / (2 * Real.sin (1 / 2))| ≤ 2 := by
  obtain ⟨h1, h2⟩ := c_bound
  have : Real.sin x / (2 * Real.sin (1 / 2)) = Real.sin x * (1 / (2 * Real.sin (1 / 2))) := by ring
  rw [this, abs_mul, abs_of_pos h1]
  calc _ ≤ 1 * 2 := mul_le_mul (Real.abs_sin_le_one x) h2 h1.le (by norm_num)
    _ = 2 := by norm_num

lemma g_step (x : ℝ) :
    (x + 1 + Real.sin (x + 1) / (2 * Real.sin (1 / 2))) - (x + Real.sin x / (2 * Real.sin (1 / 2)))
      = 1 + Real.cos (x + 1 / 2) := by
  have h1 := c_bound.1
  have hs : Real.sin (1 / 2) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  have e : Real.sin (x + 1) - Real.sin x = 2 * Real.sin (1 / 2) * Real.cos (x + 1 / 2) := by
    rw [Real.sin_sub_sin]; congr 2 <;> ring_nf
  have : Real.sin (x + 1) = Real.sin x + 2 * Real.sin (1 / 2) * Real.cos (x + 1 / 2) := by linarith
  rw [this]; field_simp; ring

set_option maxHeartbeats 1000000 in
/-- In the window, the gap is 2 or 4. -/
lemma gap {κ A B : ℝ} (hκ : 1 ≤ κ) (hA : A = 1.2 * κ - 1) (hB : B = 1.3 * κ - 1)
    {q n : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (hn : n ≤ 2 * q)
    (hL : 10 * (B + B ^ 2 + 3) ≤ Real.log q) {δ : ℝ} {k : ℤ}
    (hδ : (n : ℝ) + 1 / 2 = π + k * (2 * π) + δ) (h0 : 0 ≤ δ)
    (h1 : 2 * A / Real.log q ≤ δ ^ 2) (h2 : δ ^ 2 ≤ 2 * B / Real.log q) :
    a κ (n + 1) - a κ n = 2 ∨ a κ (n + 1) - a κ n = 4 := by
  set L := Real.log q with hLdef
  have hB0 : 0 < B := by rw [hB]; linarith
  have hA0 : 0 < A := by rw [hA]; linarith
  have hL0 : 0 < L := by nlinarith [sq_nonneg B]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqnR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hnR : (n : ℝ) ≤ 2 * q := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hLq : L ≤ q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog1 : L ≤ Real.log n := Real.log_le_log (by linarith) hqnR
  have hlog2 : Real.log n ≤ L + 1 := by
    have := Real.log_le_log hn0 hnR
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have h3 := Real.log_two_lt_d9
    linarith
  -- the cosine
  have hc : Real.cos ((n : ℝ) + 1 / 2) = - Real.cos δ := by
    rw [hδ, show π + k * (2 * π) + δ = (δ + π) + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
      Real.cos_add_pi]
  have h2' : δ ^ 2 * L ≤ 2 * B := by rwa [le_div_iff₀ hL0] at h2
  have h1' : 2 * A ≤ δ ^ 2 * L := by rwa [div_le_iff₀ hL0] at h1
  have hδ1 : δ ^ 2 ≤ 1 := by
    refine h2.trans ?_
    rw [div_le_one hL0]; nlinarith [sq_nonneg B]
  have hδ1' : |δ| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hδ1
  have hcb := abs_le.1 (Real.cos_bound hδ1')
  have h4 : |δ| ^ 4 = δ ^ 2 * δ ^ 2 := by
    rw [show |δ| ^ 4 = |δ| ^ 2 * |δ| ^ 2 by ring, sq_abs]
  rw [h4] at hcb
  have hcu := Real.one_sub_sq_div_two_le_cos (x := δ)
  -- the log step
  have hE : ∃ E : ℝ, |E - 1| ≤ 3 / n ∧
      κ * (y κ (n + 1) - y κ n) = (1 - Real.cos δ) * Real.log n + E := by
    set s := Real.sin ((n : ℝ) + 1) / (2 * Real.sin (1 / 2)) with hs
    have hsb := abs_le.1 (sinc_bound ((n : ℝ) + 1))
    rw [← hs] at hsb
    refine ⟨((n : ℝ) + 1 + s) * (Real.log (n + 1) - Real.log n), ?_, ?_⟩
    · have u1 : Real.log (n + 1) - Real.log n ≤ 1 / n := by
        rw [← Real.log_div (by linarith) hn0.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp; ring
      have u2 : 1 / ((n : ℝ) + 1) ≤ Real.log (n + 1) - Real.log n := by
        have := Real.log_le_sub_one_of_pos (x := (n : ℝ) / (n + 1)) (by positivity)
        rw [Real.log_div hn0.ne' (by linarith)] at this
        have e : (n : ℝ) / (n + 1) - 1 = - (1 / ((n : ℝ) + 1)) := by field_simp; ring
        linarith
      set l := Real.log ((n : ℝ) + 1) - Real.log n
      have hn1 : (1 : ℝ) ≤ n := by linarith
      have hp : 0 ≤ (n : ℝ) + 1 + s := by linarith [hsb.1]
      have v1 := mul_le_mul_of_nonneg_left u1 hp
      have v2 := mul_le_mul_of_nonneg_left u2 hp
      have w1 : ((n : ℝ) + 1 + s) * (1 / n) ≤ 1 + 3 / n := by
        rw [mul_one_div, div_le_iff₀ hn0]; field_simp; linarith [hsb.2]
      have w2 : 1 - 3 / n ≤ ((n : ℝ) + 1 + s) * (1 / ((n : ℝ) + 1)) := by
        have : ((n : ℝ) + 1 + s) * (1 / ((n : ℝ) + 1)) = 1 + s / (n + 1) := by field_simp
        rw [this]
        have : -(3 / (n : ℝ)) ≤ s / (n + 1) := by
          rw [← neg_div, div_le_div_iff₀ hn0 (by linarith)]
          nlinarith [hsb.1]
        linarith
      rw [abs_le]; constructor <;> linarith
    · have g := g_step (n : ℝ)
      rw [hc, ← hs] at g
      have g' : (n : ℝ) + 1 + s = (n : ℝ) + Real.sin n / (2 * Real.sin (1 / 2)) + (1 - Real.cos δ) := by
        linarith
      have hκ0 : κ ≠ 0 := by linarith
      unfold y
      push_cast
      rw [← hs, mul_sub, mul_div_cancel₀ _ hκ0, mul_div_cancel₀ _ hκ0, g']
      ring
  obtain ⟨E, hE1, hE2⟩ := hE
  have hE3 : 3 / (n : ℝ) ≤ 3 / L := by
    apply div_le_div_of_nonneg_left (by norm_num) hL0; linarith
  have hE4 := abs_le.1 (hE1.trans hE3)
  -- bounds for the main term
  have m1 : (1 - Real.cos δ) * Real.log n ≤ B + B / L := by
    have : (1 - Real.cos δ) ≤ B / L := by
      rw [le_div_iff₀ hL0]
      have z := mul_le_mul_of_nonneg_right (by linarith : 1 - Real.cos δ ≤ δ ^ 2 / 2) hL0.le
      linarith
    calc _ ≤ B / L * (L + 1) := by
            apply mul_le_mul this hlog2 (by linarith) (by positivity)
      _ = _ := by field_simp
  have m2 : A - B ^ 2 / L ≤ (1 - Real.cos δ) * Real.log n := by
    have k1 : δ ^ 2 / 2 - δ ^ 2 * δ ^ 2 * (5 / 96) ≤ 1 - Real.cos δ := by linarith [hcb.2]
    have k2 : 0 ≤ 1 - Real.cos δ := by linarith [Real.cos_le_one δ]
    have k3 : (δ ^ 2 / 2 - δ ^ 2 * δ ^ 2 * (5 / 96)) * L ≤ (1 - Real.cos δ) * Real.log n :=
      (mul_le_mul_of_nonneg_right k1 hL0.le).trans (mul_le_mul_of_nonneg_left hlog1 k2)
    refine le_trans ?_ k3
    have k4 : (δ ^ 2 * L) ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (by positivity) h2' 2
    have k5 : δ ^ 2 * δ ^ 2 * (5 / 96) * L ≤ B ^ 2 / L := by
      rw [le_div_iff₀ hL0]
      have z : δ ^ 2 * δ ^ 2 * (5 / 96) * L * L = (δ ^ 2 * L) ^ 2 * (5 / 96) := by ring
      rw [z]
      have z2 : (2 * B) ^ 2 = 4 * B ^ 2 := by ring
      rw [z2] at k4
      linarith [sq_nonneg B]
    linarith
  have t : (B + B ^ 2 + 3) / L ≤ 1 / 10 := by
    rw [div_le_iff₀ hL0]; linarith
  have t' : B / L + B ^ 2 / L + 3 / L ≤ 1 / 10 := by rw [← add_div, ← add_div]; exact t
  have p1 : 0 < B / L := by positivity
  have p2 : 0 < B ^ 2 / L := by positivity
  have p3 : 0 < 3 / L := by positivity
  have hd1 : 1.1 ≤ y κ (n + 1) - y κ n := by
    have : 1.1 * κ ≤ κ * (y κ (n + 1) - y κ n) := by rw [hE2]; linarith [hE4.1]
    nlinarith
  have hd2 : y κ (n + 1) - y κ n ≤ 1.4 := by
    have : κ * (y κ (n + 1) - y κ n) ≤ 1.4 * κ := by rw [hE2]; linarith [hE4.2]
    nlinarith
  have f1 := Int.floor_le (y κ n)
  have f2 := Int.lt_floor_add_one (y κ n)
  have f3 := Int.floor_le (y κ (n + 1))
  have f4 := Int.lt_floor_add_one (y κ (n + 1))
  unfold a
  set u := ⌊y κ n⌋
  set v := ⌊y κ (n + 1)⌋
  have r1 : (0 : ℝ) < ((v - u : ℤ) : ℝ) := by push_cast; norm_num at hd1; linarith
  have r2 : ((v - u : ℤ) : ℝ) < 3 := by push_cast; norm_num at hd2; linarith
  have r1' : 0 < v - u := by exact_mod_cast r1
  have r2' : v - u < 3 := by exact_mod_cast r2
  omega


lemma exists_large_den {ξ : ℝ} (hξ : Irrational ξ) (M : ℕ) :
    ∃ r : ℚ, M ≤ r.den ∧ |ξ - r| < 1 / (r.den : ℝ) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
  apply hinf
  obtain ⟨K, hK⟩ := exists_nat_ge ((|ξ| + 1) * M)
  refine Set.Finite.subset (((Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range M).image
    (fun z : ℤ × ℕ => (z.1 : ℚ) / z.2)).finite_toSet) ?_
  intro r hr
  have hr' : |ξ - r| < 1 / (r.den : ℝ) ^ 2 := hr
  have hden : r.den < M := by
    by_contra h
    exact absurd hr' (not_lt.2 (hcon r (not_lt.1 h)))
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hle : |ξ - r| ≤ 1 := hr'.le.trans (by
    rw [div_le_one (by positivity)]; nlinarith)
  have habs : |(r : ℝ)| ≤ |ξ| + 1 := by
    have := abs_sub_abs_le_abs_sub (r : ℝ) ξ
    rw [abs_sub_comm] at this; linarith
  have hnum : (r.num : ℝ) = r * r.den := by
    have := Rat.mul_den_eq_num r
    exact_mod_cast this.symm
  have hnb : |(r.num : ℝ)| ≤ K := by
    rw [hnum, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < r.den)]
    refine le_trans ?_ hK
    have : (r.den : ℝ) ≤ M := by exact_mod_cast hden.le
    exact mul_le_mul habs this (by linarith) (by positivity)
  have hnb' : |r.num| ≤ (K : ℤ) := by exact_mod_cast hnb
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range]
  exact ⟨(r.num, r.den), ⟨abs_le.1 hnb', hden⟩, Rat.num_div_den r⟩

/-- Many `n` in `[q, 2q)` have fractional part of `n ξ` in `[α, β]`. -/
lemma count_window {ξ α β : ℝ} (r : ℚ) (hr : |ξ - r| < 1 / (r.den : ℝ) ^ 2)
    (hα : 0 ≤ α) (hβ : β ≤ 1) :
    ∃ S : Finset ℕ, (β - α) * r.den - 5 ≤ S.card ∧
      ∀ n ∈ S, r.den ≤ n ∧ n < 2 * r.den ∧ ∃ k : ℤ, α ≤ n * ξ - k ∧ n * ξ - k ≤ β := by
  classical
  set q := r.den with hq
  have hq0 : 0 < q := r.den_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq0
  have hcop : IsCoprime r.num (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]; simpa using r.reduced
  obtain ⟨u, v, huv⟩ := hcop
  let f : ℤ → ℕ := fun s => q + ((s * u) % q).toNat
  have hf : ∀ s : ℤ, ((f s : ℕ) : ℤ) = q + (s * u) % q := by
    intro s; simp only [f]; push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')]
  have hkey : ∀ s : ℤ, ∃ k : ℤ, ((f s : ℕ) : ℤ) * r.num = k * q + s := by
    intro s
    refine ⟨r.num - (s * u / q) * r.num - s * v, ?_⟩
    rw [hf, Int.emod_def]
    linear_combination s * huv
  let T : Finset ℤ := Finset.Icc ⌈α * q + 2⌉ ⌊β * q - 2⌋
  have hT : ∀ s ∈ T, α * q + 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ β * q - 2 := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    exact ⟨Int.ceil_le.1 hs.1, Int.le_floor.1 hs.2⟩
  have hinj : Set.InjOn f T := by
    intro s hs t ht hst
    obtain ⟨k1, hk1⟩ := hkey s
    obtain ⟨k2, hk2⟩ := hkey t
    rw [hst] at hk1
    have e : s - t = (k2 - k1) * q := by linear_combination hk1.symm.trans hk2 
    have b1 := hT s hs
    have b2 := hT t ht
    have l1 : ((s - t : ℤ) : ℝ) < q := by push_cast; nlinarith
    have l2 : (-(q : ℝ)) < ((s - t : ℤ) : ℝ) := by push_cast; nlinarith
    have l1' : s - t < q := by exact_mod_cast l1
    have l2' : -(q : ℤ) < s - t := by exact_mod_cast l2
    have : k2 - k1 = 0 := by
      rw [e] at l1' l2'
      have h1 : k2 - k1 < 1 := by nlinarith
      have h2 : -1 < k2 - k1 := by nlinarith
      omega
    rw [this] at e; linarith
  refine ⟨T.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
    have h1 := Int.ceil_lt_add_one (α * q + 2)
    have h2 := Int.lt_floor_add_one (β * q - 2)
    have h3 : ((⌊β * q - 2⌋ + 1 - ⌈α * q + 2⌉ : ℤ) : ℝ) ≤
        (((⌊β * q - 2⌋ + 1 - ⌈α * q + 2⌉).toNat : ℕ) : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    push_cast at h3
    linarith
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hn
    have e0 := hf s
    have m0 := Int.emod_nonneg (s * u) hqZ.ne'
    have m1 := Int.emod_lt_of_pos (s * u) hqZ
    have n1 : q ≤ f s := by omega
    have n2 : f s < 2 * q := by omega
    refine ⟨n1, n2, ?_⟩
    obtain ⟨k, hk⟩ := hkey s
    refine ⟨k, ?_⟩
    have hkR : ((f s : ℕ) : ℝ) * r.num = k * q + s := by exact_mod_cast hk
    have hrR : (r : ℝ) = r.num / q := by
      rw [hq]; exact_mod_cast (Rat.num_div_den r).symm
    have err : |((f s : ℕ) : ℝ) * (ξ - r)| ≤ 2 / q := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have n2R : ((f s : ℕ) : ℝ) ≤ 2 * q := by exact_mod_cast n2.le
      calc _ ≤ 2 * (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
            mul_le_mul n2R hr.le (abs_nonneg _) (by positivity)
        _ = 2 / q := by field_simp
    have main : ((f s : ℕ) : ℝ) * ξ - k = s / q + ((f s : ℕ) : ℝ) * (ξ - r) := by
      rw [hrR]; field_simp; linear_combination hkR
    have err' := abs_le.1 err
    obtain ⟨b1, b2⟩ := hT s hs
    have c1 : α + 2 / q ≤ s / q := by
      rw [le_div_iff₀ hqR, add_mul, div_mul_cancel₀ _ hqR.ne']; exact b1
    have c2 : s / q ≤ β - 2 / q := by
      rw [div_le_iff₀ hqR, sub_mul, div_mul_cancel₀ _ hqR.ne']; exact b2
    rw [main]; constructor <;> linarith

lemma a_le {κ : ℝ} (hκ : 1 ≤ κ) {q n : ℕ} (hq : 3 ≤ q) (h1 : 1 ≤ n) (hn : n ≤ 2 * q) :
    (a κ n : ℝ) ≤ 16 * q * Real.log q - 1 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hnR : (n : ℝ) ≤ 2 * q := by exact_mod_cast hn
  have h1R : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hL : 1 ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg h1R
  have hlog : Real.log n ≤ 2 * Real.log q := by
    have : Real.log n ≤ Real.log ((q : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlog' : Real.log n ≤ Real.log q + 1 := by
    have := Real.log_le_log (by linarith) hnR
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have h3 := Real.log_two_lt_d9
    linarith
  have hs := (abs_le.1 (sinc_bound (n : ℝ))).2
  have hy : y κ n ≤ (2 * q + 2) * (2 * Real.log q) := by
    unfold y
    rw [div_le_iff₀ (by linarith)]
    have t1 : ((n : ℝ) + Real.sin n / (2 * Real.sin (1 / 2))) * Real.log n ≤
        (2 * q + 2) * (2 * Real.log q) :=
      mul_le_mul (by linarith) hlog hlog0 (by linarith)
    have t2 : 0 ≤ (2 * (q : ℝ) + 2) * (2 * Real.log q) := by positivity
    nlinarith
  have hf := Int.floor_le (y κ n)
  unfold a; push_cast
  nlinarith

lemma finite_le {κ : ℝ} (hκ : 1 ≤ κ) (N : ℕ) : {n : ℕ | a κ n ≤ N}.Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge (κ * (N + 1) + 3)
  refine (Set.finite_Iic K).subset ?_
  intro n hn
  have hn' : a κ n ≤ N := hn
  rw [Set.mem_Iic]
  by_contra hlt
  push Not at hlt
  have hltR : (K : ℝ) < n := by exact_mod_cast hlt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hn3 : (3 : ℝ) ≤ n := by nlinarith
  have hL : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hs := (abs_le.1 (sinc_bound (n : ℝ))).1
  have hy : (N : ℝ) + 1 ≤ y κ n := by
    unfold y
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hf : (N : ℤ) + 1 ≤ ⌊y κ n⌋ := by rw [Int.le_floor]; push_cast; exact hy
  unfold a at hn'
  omega

set_option maxHeartbeats 1000000 in
/-- **Cloitre's Conjecture 3 is false** (for `κ = 1`, the OEIS form of the sequence, and `κ = 2`, the form in the
paper): the number of consecutive pairs with gap `2m` and smaller term at most `N` is not asymptotic to
`C_m N / (log N)^2` for all `m ≥ 1`. Even finite limits `C_m` (zero allowed) are impossible. -/
theorem conjecture3_false (κ : ℝ) (hκ : 1 ≤ κ) :
    ¬ ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ,
      Tendsto (fun N : ℕ => (cnt κ m N : ℝ) * (Real.log N) ^ 2 / N) atTop (𝓝 C) := by
  intro h
  obtain ⟨C1, hC1⟩ := h 1 le_rfl
  obtain ⟨C2, hC2⟩ := h 2 (by norm_num)
  have ev : ∀ᶠ N : ℕ in atTop, (cnt κ 1 N : ℝ) * (Real.log N) ^ 2 / N
      + (cnt κ 2 N : ℝ) * (Real.log N) ^ 2 / N < |C1 + C2| + 1 :=
    (hC1.add hC2).eventually_lt_const (lt_of_le_of_lt (le_abs_self _) (by linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ev
  set K := |C1 + C2| + 1 with hK
  have hK0 : 0 < K := by positivity
  set A := 1.2 * κ - 1 with hA
  set B := 1.3 * κ - 1 with hB
  have hA0 : 0 < A := by rw [hA]; linarith
  have hAB : A < B := by rw [hA, hB]; linarith
  set w := (√(2 * B) - √(2 * A)) / (2 * π) with hw
  have hw0 : 0 < w := by
    have := Real.sqrt_lt_sqrt (by linarith : 0 ≤ 2 * A) (by linarith : 2 * A < 2 * B)
    have hp := Real.pi_pos
    exact div_pos (by linarith) (by linarith)
  -- a large good denominator
  have hirr : Irrational (1 / (2 * π)) := by
    have := (irrational_pi.natCast_mul (m := 2) (by norm_num)).inv
    simpa [one_div] using this
  obtain ⟨M1, hM1⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (max (10 * (B + B ^ 2 + 3)) (((16 * K + 6) / w) ^ 2 + 1)))
  obtain ⟨r, hrM, hr⟩ := exists_large_den hirr (max (max M1 N0) 3)
  set q := r.den with hq
  have hq3 : 3 ≤ q := (le_max_right _ _).trans hrM
  have hqN0 : N0 ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hrM)
  have hL := hM1 q ((le_max_left _ _).trans ((le_max_left _ _).trans hrM))
  simp only [Function.comp_apply] at hL
  set L := Real.log q with hLdef
  have hL1 : 10 * (B + B ^ 2 + 3) ≤ L := (le_max_left _ _).trans hL
  have hL2 : ((16 * K + 6) / w) ^ 2 + 1 ≤ L := (le_max_right _ _).trans hL
  have hB0 : 0 < B := by linarith
  have hL0 : 1 < L := by linarith [sq_nonneg B]
  have hLpos : 0 < L := by linarith
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hqpos : (0 : ℝ) < q := by linarith
  have hpi := Real.pi_gt_three
  set d1 := √(2 * A / L) with hd1
  set d2 := √(2 * B / L) with hd2
  have hd2le : d2 ≤ 1 := by
    rw [hd2]
    refine Real.sqrt_le_one.2 ?_
    rw [div_le_one hLpos]; linarith [sq_nonneg B]
  have hd1' : 0 ≤ d1 := Real.sqrt_nonneg _
  have hwL : (d2 - d1) / (2 * π) = w / √L := by
    rw [hd1, hd2, Real.sqrt_div (by linarith), Real.sqrt_div (by linarith), hw]
    ring
  -- the count
  obtain ⟨S, hScard, hS⟩ := count_window (α := (π - 1 / 2 + d1) / (2 * π))
    (β := (π - 1 / 2 + d2) / (2 * π)) r hr
    (div_nonneg (by linarith) (by linarith))
    (by rw [div_le_one (by linarith)]; linarith)
  rw [← hq] at hScard hS
  have hβα : (π - 1 / 2 + d2) / (2 * π) - (π - 1 / 2 + d1) / (2 * π) = w / √L := by
    rw [← hwL]; ring
  rw [hβα] at hScard
  set N := ⌊16 * q * L⌋₊ with hN
  have hNle : (N : ℝ) ≤ 16 * q * L := Nat.floor_le (by positivity)
  have hNlt : 16 * q * L < N + 1 := Nat.lt_floor_add_one _
  have hqN : (q : ℝ) ≤ N := by
    have := mul_le_mul_of_nonneg_left hL0.le hqpos.le
    linarith
  have hqN' : q ≤ N := by exact_mod_cast hqN
  have hNpos : (0 : ℝ) < N := by linarith
  -- S lies in the union of the two counting sets
  let P : ℕ → Set ℕ := fun m => {n : ℕ | 1 ≤ n ∧ a κ n ≤ N ∧ a κ (n + 1) - a κ n = 2 * m}
  have hPfin : ∀ m, (P m).Finite := fun m => (finite_le hκ N).subset (fun n hn => hn.2.1)
  have hsub : (S : Set ℕ) ⊆ P 1 ∪ P 2 := by
    intro n hn
    obtain ⟨n1, n2, k, k1, k2⟩ := hS n hn
    have hn1 : 1 ≤ n := by omega
    have haN : a κ n ≤ N := by
      have h1 := a_le hκ hq3 hn1 n2.le
      have h2 : (a κ n : ℝ) < N := by linarith
      exact_mod_cast h2.le
    set δ := (n : ℝ) + 1 / 2 - π - k * (2 * π) with hδ
    have e : (n : ℝ) * (1 / (2 * π)) - k = (π - 1 / 2 + δ) / (2 * π) := by
      rw [hδ]; field_simp; ring
    rw [e] at k1 k2
    have k1' : d1 ≤ δ := by
      have := (div_le_div_iff_of_pos_right (by linarith : 0 < 2 * π)).1 k1; linarith
    have k2' : δ ≤ d2 := by
      have := (div_le_div_iff_of_pos_right (by linarith : 0 < 2 * π)).1 k2; linarith
    have hδ0 : 0 ≤ δ := hd1'.trans k1'
    have s1 : 2 * A / L ≤ δ ^ 2 := by
      have := pow_le_pow_left₀ hd1' k1' 2
      rwa [hd1, Real.sq_sqrt (by positivity)] at this
    have s2 : δ ^ 2 ≤ 2 * B / L := by
      have := pow_le_pow_left₀ hδ0 k2' 2
      rwa [hd2, Real.sq_sqrt (by positivity)] at this
    rcases gap hκ hA hB (by omega) n1 n2.le hL1 (k := k) (δ := δ) (by rw [hδ]; ring) hδ0 s1 s2 with g | g
    · left; exact ⟨hn1, haN, by rw [g]; norm_num⟩
    · right; exact ⟨hn1, haN, by rw [g]; norm_num⟩
  have hcard : (S.card : ℝ) ≤ cnt κ 1 N + cnt κ 2 N := by
    have h1 := Set.ncard_le_ncard hsub ((hPfin 1).union (hPfin 2))
    rw [Set.ncard_coe_finset] at h1
    have h2 := h1.trans (Set.ncard_union_le (P 1) (P 2))
    exact_mod_cast h2
  have hfin := hN0 N (hqN0.trans hqN')
  rw [← add_div, ← add_mul, div_lt_iff₀ hNpos] at hfin
  have hlogN : L ≤ Real.log N := Real.log_le_log hqpos hqN
  set X := (cnt κ 1 N : ℝ) + cnt κ 2 N with hX
  have hX0 : 0 ≤ X := by positivity
  have f1 : X * L ^ 2 < K * (16 * q * L) :=
    calc X * L ^ 2 ≤ X * (Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLpos.le hlogN 2) hX0
      _ < K * N := hfin
      _ ≤ _ := mul_le_mul_of_nonneg_left hNle hK0.le
  have f2 : X * L < 16 * K * q := by
    have : (X * L) * L < (16 * K * q) * L := by
      calc (X * L) * L = X * L ^ 2 := by ring
        _ < _ := f1
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right this hLpos.le
  set t := √L with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hLpos
  have htt : t * t = L := Real.mul_self_sqrt hLpos.le
  have hLq : L ≤ q := (Real.log_le_sub_one_of_pos hqpos).trans (by linarith)
  have f3 : (w / t * q - 5) * L < 16 * K * q :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hScard.trans hcard) hLpos.le) f2
  have f4 : w / t * q * L = w * t * q := by rw [← htt]; field_simp
  have f5 : w * t * q < (16 * K + 5) * q := by
    have e1 : (w / t * q - 5) * L = w / t * q * L - 5 * L := by ring
    have e2 : (16 * K + 5) * q = 16 * K * q + 5 * q := by ring
    rw [e1, f4] at f3; rw [e2]; linarith
  have f6 : w * t < 16 * K + 5 := lt_of_mul_lt_mul_right f5 hqpos.le
  have f7 : (16 * K + 6) / w ≤ t := by
    apply Real.le_sqrt_of_sq_le; linarith
  rw [div_le_iff₀ hw0] at f7
  linarith


end Cloitre

#print axioms Cloitre.conjecture3_false
