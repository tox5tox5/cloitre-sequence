import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Real Filter Topology

namespace Cloitre1

/-- `y l κ n = (n + l sin n) log n / κ`. -/
noncomputable def y (l κ : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + l * Real.sin n) * Real.log n / κ

/-- Cloitre's sequence of odd integers with parameter `l`. -/
noncomputable def a (l κ : ℝ) (n : ℕ) : ℤ := 2 * ⌊y l κ n⌋ + 1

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

lemma phase {ξ : ℝ} (r : ℚ) (hr : |ξ - r| < 1 / (r.den : ℝ) ^ 2) (τ : ℝ) :
    ∃ i : ℕ, i < r.den ∧ ∃ k : ℤ, |i * ξ - τ - k| ≤ 2 / r.den := by
  set q := r.den with hq
  have hq0 : 0 < q := r.den_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq0
  have hcop : IsCoprime r.num (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]; simpa using r.reduced
  obtain ⟨u, v, huv⟩ := hcop
  set s := ⌊τ * q⌋ with hs
  have m0 := Int.emod_nonneg (s * u) hqZ.ne'
  have m1 := Int.emod_lt_of_pos (s * u) hqZ
  refine ⟨((s * u) % q).toNat, by omega, r.num - (s * u / q) * r.num - s * v - r.num, ?_⟩
  set i := ((s * u) % q).toNat with hi
  have hiZ : (i : ℤ) = (s * u) % q := by rw [hi, Int.toNat_of_nonneg m0]
  have hk : (i : ℤ) * r.num = (r.num - (s * u / q) * r.num - s * v - r.num) * q + s := by
    rw [hiZ, Int.emod_def]; linear_combination s * huv
  set k := r.num - (s * u / q) * r.num - s * v - r.num
  have hkR : (i : ℝ) * r.num = k * q + s := by exact_mod_cast hk
  have hrR : (r : ℝ) = r.num / q := by
    rw [hq]; exact_mod_cast (Rat.num_div_den r).symm
  have hiq : (i : ℝ) ≤ q := by
    have : (i : ℤ) ≤ q := by omega
    exact_mod_cast this
  have err : |(i : ℝ) * (ξ - r)| ≤ 1 / q := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc _ ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
          mul_le_mul hiq hr.le (abs_nonneg _) (by positivity)
      _ = 1 / q := by field_simp
  have main : (i : ℝ) * ξ - τ - k = (s - τ * q) / q + (i : ℝ) * (ξ - r) := by
    rw [hrR]; field_simp; linear_combination hkR
  have f1 := Int.floor_le (τ * q)
  have f2 := Int.lt_floor_add_one (τ * q)
  rw [← hs] at f1 f2
  have e2 : |(s - τ * q) / q| ≤ 1 / q := by
    rw [abs_div, abs_of_pos hqR]
    apply div_le_div_of_nonneg_right _ hqR.le
    rw [abs_le]; constructor <;> linarith
  rw [main]
  have e3 : (2 : ℝ) / q = 1 / q + 1 / q := by ring
  rw [e3]
  exact (abs_add_le _ _).trans (add_le_add e2 err)

lemma conv {x t : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (htx : 2 * t ≤ x) :
    t ^ 2 / (3 * x) ≤ (x + t) * Real.log (x + t) + (x - t) * Real.log (x - t) - 2 * (x * Real.log x)
    ∧ (x + t) * Real.log (x + t) + (x - t) * Real.log (x - t) - 2 * (x * Real.log x)
      ≤ 2 * t ^ 2 / x := by
  set u := t / x with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu, div_le_iff₀ hx]; linarith
  have htu : t = x * u := by rw [hu]; field_simp
  have e1 : x + t = x * (1 + u) := by rw [htu]; ring
  have e2 : x - t = x * (1 - u) := by rw [htu]; ring
  have p1 : 0 < 1 + u := by linarith
  have p2 : 0 < 1 - u := by linarith
  have key : (x + t) * Real.log (x + t) + (x - t) * Real.log (x - t) - 2 * (x * Real.log x)
      = x * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) := by
    rw [e1, e2, Real.log_mul hx.ne' p1.ne', Real.log_mul hx.ne' p2.ne']; ring
  rw [key]
  have l1 := Real.log_le_sub_one_of_pos p1
  have l2 := Real.log_le_sub_one_of_pos p2
  have l3 := Real.le_log_one_add_of_nonneg hu0
  have l4 := Real.one_sub_inv_le_log_of_pos p2
  have k1 : u + u ^ 2 / 3 ≤ (1 + u) * Real.log (1 + u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l3 p1.le)
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg u) p2.le]
  have k2 : -u ≤ (1 - u) * Real.log (1 - u) := by
    have := mul_le_mul_of_nonneg_left l4 p2.le
    rw [mul_sub, mul_inv_cancel₀ p2.ne'] at this; linarith
  have k3 : (1 + u) * Real.log (1 + u) ≤ u + u ^ 2 := by
    have := mul_le_mul_of_nonneg_left l1 p1.le; nlinarith
  have k4 : (1 - u) * Real.log (1 - u) ≤ -u + u ^ 2 := by
    have := mul_le_mul_of_nonneg_left l2 p2.le; nlinarith
  constructor
  · have : t ^ 2 / (3 * x) = x * (u ^ 2 / 3) := by rw [htu]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  · have : 2 * t ^ 2 / x = x * (2 * u ^ 2) := by rw [htu]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hx.le

/-- A sequence that stays near integers and has small second differences follows a line. -/
lemma near_line {h : ℕ → ℝ} {I : ℕ → ℤ} {K : ℕ} (H : ∀ j ≤ 2 * K, |h j - I j| ≤ 0.15)
    (H2 : ∀ j, j + 2 ≤ 2 * K → |h (j + 2) - 2 * h (j + 1) + h j| ≤ 0.1) :
    h (2 * K) - 2 * h K + h 0 ≤ 0.6 := by
  have step : ∀ j, j + 2 ≤ 2 * K → I (j + 2) - 2 * I (j + 1) + I j = 0 := by
    intro j hj
    have a0 := abs_le.1 (H j (by omega))
    have a1 := abs_le.1 (H (j + 1) (by omega))
    have a2 := abs_le.1 (H (j + 2) (by omega))
    have b := abs_le.1 (H2 j hj)
    norm_num at a0 a1 a2 b
    have u1 : ((I (j + 2) - 2 * I (j + 1) + I j : ℤ) : ℝ) < 1 := by push_cast; linarith
    have u2 : (-1 : ℝ) < ((I (j + 2) - 2 * I (j + 1) + I j : ℤ) : ℝ) := by push_cast; linarith
    have u1' : I (j + 2) - 2 * I (j + 1) + I j < 1 := by exact_mod_cast u1
    have u2' : -1 < I (j + 2) - 2 * I (j + 1) + I j := by exact_mod_cast u2
    omega
  have lin : ∀ j, j + 1 ≤ 2 * K → I (j + 1) = I j + (I 1 - I 0) ∧ I j = I 0 + j * (I 1 - I 0) := by
    intro j
    induction j with
    | zero => intro _; constructor <;> simp
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have := step j (by omega)
      constructor
      · linarith
      · push_cast; linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp; ring_nf; norm_num
  · have i1 := (lin K (by omega)).2
    have i2 := lin (2 * K - 1) (by omega)
    have e : 2 * K - 1 + 1 = 2 * K := by omega
    rw [e] at i2
    have i3 : I (2 * K) = I 0 + (2 * K : ℕ) * (I 1 - I 0) := by
      rw [i2.1, i2.2, ← e]; push_cast; ring
    have i4 : I (2 * K) - 2 * I K + I 0 = 0 := by rw [i3, i1]; push_cast; ring
    have i5 : (I (2 * K) : ℝ) - 2 * I K + I 0 = 0 := by exact_mod_cast i4
    have a0 := abs_le.1 (H 0 (by omega))
    have a1 := abs_le.1 (H K (by omega))
    have a2 := abs_le.1 (H (2 * K) le_rfl)
    norm_num at a0 a1 a2 ⊢
    linarith

lemma floor_or {u v : ℝ} {m : ℕ} (h : |v - u - m| ≤ 0.1) :
    ⌊v⌋ = ⌊u⌋ + m ∨ ∃ I : ℤ, |u - I| ≤ 0.1 := by
  have h' := abs_le.1 h
  have f1 := Int.floor_le u
  have f2 := Int.lt_floor_add_one u
  norm_num at h' ⊢
  by_cases c1 : u - ⌊u⌋ ≤ 1 / 10
  · right; exact ⟨⌊u⌋, by rw [abs_le]; constructor <;> linarith⟩
  · by_cases c2 : 9 / 10 ≤ u - ⌊u⌋
    · right; exact ⟨⌊u⌋ + 1, by rw [abs_le]; push_cast; constructor <;> linarith⟩
    · left
      push Not at c1 c2
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

set_option maxHeartbeats 2000000 in
lemma close {l κ θ Λ ε c0 : ℝ} {m n : ℕ} (hl : 0 < l) (hκ : 1 ≤ κ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hθ : θ = κ * m - 1) (hΛ : 1 ≤ Λ) (h1 : Real.log n ≤ Λ) (h2 : Λ - 1 ≤ Real.log n)
    (hc0 : 1 + 2 * l * Real.sin (1 / 2) * c0 = θ / Λ)
    (hcos : |Real.cos ((n : ℝ) + 1 / 2) - c0| ≤ ε) (hε : 2 * l * ε * Λ ≤ 0.04)
    (hθΛ : θ ≤ 0.01 * Λ) (hln : (l + 1) / n ≤ 0.01) :
    |y l κ (n + 1) - y l κ n - m| ≤ 0.1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hκ0 : κ ≠ 0 := by linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; nlinarith
  set s := Real.sin ((n : ℝ) + 1) with hs
  have s1 := Real.sin_le_one ((n : ℝ) + 1)
  have s2 := Real.neg_one_le_sin ((n : ℝ) + 1)
  rw [← hs] at s1 s2
  have ls1 : l * s ≤ l := by nlinarith
  have ls2 : -l ≤ l * s := by nlinarith
  set D := Real.log ((n : ℝ) + 1) - Real.log n with hD
  have u1 : D ≤ 1 / n := by
    rw [hD, ← Real.log_div (by linarith) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have u2 : 1 / ((n : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (n : ℝ) / (n + 1)) (by positivity)
    rw [Real.log_div hn0.ne' (by linarith)] at this
    have e : (n : ℝ) / (n + 1) - 1 = - (1 / ((n : ℝ) + 1)) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ D := le_trans (by positivity) u2
  -- E := (n+1+ls) D is close to 1
  have E1 : ((n : ℝ) + 1 + l * s) * D ≤ 1 + (l + 1) / n := by
    calc _ ≤ ((n : ℝ) + 1 + l) * D := mul_le_mul_of_nonneg_right (by linarith) hD0
      _ ≤ ((n : ℝ) + 1 + l) * (1 / n) := mul_le_mul_of_nonneg_left u1 (by linarith)
      _ = _ := by field_simp; ring
  have E2 : 1 - (l + 1) / n ≤ ((n : ℝ) + 1 + l * s) * D := by
    have t1 : 1 ≤ ((n : ℝ) + 1) * D := by
      rw [div_le_iff₀ (by linarith)] at u2; linarith
    have t2 : -(l / n) ≤ l * s * D := by
      have : -(l * D) ≤ l * s * D := by nlinarith
      have t3 : l * D ≤ l / n := by
        calc l * D ≤ l * (1 / n) := mul_le_mul_of_nonneg_left u1 hl.le
          _ = _ := by ring
      linarith
    have t4 : l / n ≤ (l + 1) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
    linarith [add_mul ((n : ℝ) + 1) (l * s) D]
  -- main identity
  have g : s = Real.sin n + 2 * Real.sin (1 / 2) * Real.cos ((n : ℝ) + 1 / 2) := by
    have : s - Real.sin n = 2 * Real.sin (1 / 2) * Real.cos ((n : ℝ) + 1 / 2) := by
      rw [hs, Real.sin_sub_sin]; congr 2 <;> ring_nf
    linarith
  set X := 2 * l * Real.sin (1 / 2) * (Real.cos ((n : ℝ) + 1 / 2) - c0) with hX
  have id : κ * (y l κ (n + 1) - y l κ n) =
      θ / Λ * Real.log n + X * Real.log n + ((n : ℝ) + 1 + l * s) * D := by
    unfold y; push_cast
    rw [← hs, mul_sub, mul_div_cancel₀ _ hκ0, mul_div_cancel₀ _ hκ0, ← hc0, hX, hD]
    have : (n : ℝ) + l * Real.sin n = (n : ℝ) + l * s - l * (2 * Real.sin (1 / 2) * Real.cos ((n : ℝ) + 1 / 2)) := by
      rw [g]; ring
    rw [this]; ring
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have v1 : θ / Λ * Real.log n ≤ θ := by
    calc _ ≤ θ / Λ * Λ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = θ := by field_simp
  have v2 : θ - 0.01 ≤ θ / Λ * Real.log n := by
    have w1 : θ / Λ ≤ 0.01 := by rw [div_le_iff₀ (by linarith)]; exact hθΛ
    have w2 : θ / Λ * (Λ - 1) ≤ θ / Λ * Real.log n := mul_le_mul_of_nonneg_left h2 (by positivity)
    have w3 : θ / Λ * (Λ - 1) = θ - θ / Λ := by field_simp
    linarith
  have hsin0 : 0 ≤ Real.sin (1 / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin1 := Real.sin_le_one (1 / 2)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hcos
  have v3 : |X * Real.log n| ≤ 0.04 := by
    refine le_trans ?_ hε
    rw [hX, abs_mul, abs_mul, abs_of_nonneg hlog0, abs_of_nonneg (by positivity)]
    have : 2 * l * Real.sin (1 / 2) ≤ 2 * l := by nlinarith
    exact mul_le_mul (mul_le_mul this hcos (abs_nonneg _) (by positivity)) h1 hlog0 (by positivity)
  have v3' := abs_le.1 v3
  have fin1 : κ * (y l κ (n + 1) - y l κ n - m) ≤ 0.1 := by
    have : κ * (y l κ (n + 1) - y l κ n - m) = κ * (y l κ (n + 1) - y l κ n) - (θ + 1) := by
      rw [hθ]; ring
    rw [this, id]; norm_num at *; linarith
  have fin2 : -0.1 ≤ κ * (y l κ (n + 1) - y l κ n - m) := by
    have : κ * (y l κ (n + 1) - y l κ n - m) = κ * (y l κ (n + 1) - y l κ n) - (θ + 1) := by
      rw [hθ]; ring
    rw [this, id]; norm_num at *; linarith
  have : |κ * (y l κ (n + 1) - y l κ n - m)| ≤ 0.1 := abs_le.2 ⟨fin2, fin1⟩
  rw [abs_mul, abs_of_pos (by linarith)] at this
  nlinarith [abs_nonneg (y l κ (n + 1) - y l κ n - m)]

set_option maxHeartbeats 1000000 in
/-- One good denominator `q` gives an example beyond `q ^ 3`. -/
lemma single {l κ : ℝ} {m : ℕ} (hl0 : 0 < l) (hl : 1 ≤ 2 * l * Real.sin (1 / 2)) (hκ : 1 ≤ κ)
    (hm : 1 ≤ m) (r : ℚ) (hr : |1 / (2 * π) - r| < 1 / (r.den : ℝ) ^ 2) {Λ c : ℝ}
    (hc : c * (1000 * (l + 1)) = 1)
    (hΛ : Λ = Real.log (2 * (r.den : ℝ) ^ 3)) (hΛ1 : 1 ≤ Λ) (hθ : κ * m - 1 ≤ 0.01 * Λ)
    (hq1 : 10000 * (l + 1) * Λ ≤ r.den) (hq2 : 16 * κ * Λ ^ 2 ≤ c ^ 2 * r.den) :
    ∃ n : ℕ, r.den ^ 3 ≤ n ∧ a l κ (n + 1) - a l κ n = 2 * m := by
  set q := r.den with hqdef
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq4 : (10000 : ℝ) ≤ q := by
    have := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ l + 1) hΛ1
    linarith
  have hqpos : (0 : ℝ) < q := by linarith
  have hqN : 10000 ≤ q := by exact_mod_cast hq4
  have hΛpos : 0 < Λ := by linarith
  have hc0 : 0 < c := by
    have : c = 1 / (1000 * (l + 1)) := eq_one_div_of_mul_eq_one_left hc
    rw [this]; positivity
  have hlcpos := mul_pos hl0 hc0
  have hc1 : c ≤ 1 / 1000 := by linarith
  have hlc : l * c ≤ 1 / 1000 := by linarith
  have hπ3 := Real.pi_gt_three
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  have h2π : 0 < 2 * π := by linarith
  -- number of steps
  set K := ⌊c * q / Λ⌋₊ with hKdef
  have hKle : (K : ℝ) ≤ c * q / Λ := Nat.floor_le (by positivity)
  have hKlt : c * q / Λ < K + 1 := Nat.lt_floor_add_one _
  have hKΛ : (K : ℝ) * Λ ≤ c * q := by rwa [le_div_iff₀ hΛpos] at hKle
  have hKge : c * q / (2 * Λ) ≤ K := by
    have h10 : 2 ≤ c * q / Λ := by
      rw [le_div_iff₀ hΛpos]
      have h1 := mul_le_mul_of_nonneg_left hq1 hc0.le
      have h2 : c * (10000 * (l + 1) * Λ) = 10 * Λ * (c * (1000 * (l + 1))) := by ring
      rw [h2, hc] at h1
      linarith
    have e : c * q / (2 * Λ) = (c * q / Λ) / 2 := by field_simp
    rw [e]; linarith
  have hK2 : 4 * κ * q ≤ (K : ℝ) ^ 2 := by
    have h1 : (c * q / (2 * Λ)) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hKge 2
    refine le_trans ?_ h1
    rw [div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hq2 hqpos.le
    linarith
  have hKq : 2 * (K : ℝ) ≤ q := by
    have h1 := mul_le_mul_of_nonneg_left hΛ1 (Nat.cast_nonneg (α := ℝ) K)
    have h2 := mul_le_mul_of_nonneg_right hc1 hqpos.le
    linarith
  have hKqN : 2 * K ≤ q := by exact_mod_cast hKq
  -- target phase
  set A := 2 * l * Real.sin (1 / 2) with hA
  set θ := κ * m - 1 with hθdef
  have hθ0 : 0 ≤ θ := by
    have := one_le_mul_of_one_le_of_one_le hκ hmR
    rw [hθdef]; linarith
  have hθΛ : θ / Λ ≤ 0.01 := by rw [div_le_iff₀ hΛpos]; exact hθ
  have hθΛ0 : 0 ≤ θ / Λ := by positivity
  have hApos : 0 < A := by linarith
  set c0 := (θ / Λ - 1) / A with hc0def
  have hc0A : 1 + A * c0 = θ / Λ := by rw [hc0def]; field_simp; ring
  have b1 : -1 ≤ c0 := by rw [hc0def, le_div_iff₀ hApos]; linarith
  have b2 : c0 ≤ 1 := by rw [hc0def, div_le_iff₀ hApos]; norm_num at hθΛ; linarith
  set x := Real.arccos c0 with hx
  have hcx : Real.cos x = c0 := Real.cos_arccos b1 b2
  -- starting point
  obtain ⟨i, hiq, k, hik⟩ := phase r hr ((x - 1 / 2 - (q : ℝ) ^ 3) / (2 * π))
  rw [← hqdef] at hiq hik
  set ρ := (i : ℝ) * (1 / (2 * π)) - (x - 1 / 2 - (q : ℝ) ^ 3) / (2 * π) - k with hρ
  set η := (q : ℝ) - r.num * (2 * π) with hη
  have hηb : |η| ≤ 7 / q := by
    have hrR : (r : ℝ) = r.num / q := by rw [hqdef]; exact_mod_cast (Rat.num_div_den r).symm
    have e : η = 2 * π * q * (1 / (2 * π) - r) := by rw [hη, hrR]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2 * π * q * (1 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hr.le (by positivity)
      _ = 2 * π / q := by field_simp
      _ ≤ 7 / q := by apply div_le_div_of_nonneg_right _ hqpos.le; norm_num at hπ4; linarith
  let n : ℕ → ℕ := fun j => q ^ 3 + i + j * q
  have hnR : ∀ j, (n j : ℝ) = (q : ℝ) ^ 3 + i + j * q := by intro j; simp only [n]; push_cast; ring
  have hiR : (i : ℝ) ≤ q := by exact_mod_cast hiq.le
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hq3pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
  have hnlow : ∀ j, (q : ℝ) ^ 3 ≤ n j := by
    intro j; rw [hnR]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hqpos.le
    linarith
  have hq32 : (q : ℝ) ^ 2 * 10000 ≤ (q : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hq4 (sq_nonneg (q : ℝ)); linarith
  have hqq : (q : ℝ) * 10000 ≤ (q : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hq4 hqpos.le; linarith
  have hjK : ∀ j ≤ 2 * K, (j : ℝ) ≤ 2 * K := by intro j hj; exact_mod_cast hj
  have hnup : ∀ j ≤ 2 * K, (n j : ℝ) ≤ 2 * (q : ℝ) ^ 3 := by
    intro j hj; rw [hnR]
    have h1 := (hjK j hj).trans hKq
    have h2 : (j : ℝ) * q ≤ q * q := mul_le_mul_of_nonneg_right h1 hqpos.le
    linarith
  have hlogup : ∀ j ≤ 2 * K, Real.log (n j) ≤ Λ := by
    intro j hj; rw [hΛ]; exact Real.log_le_log (hq3pos.trans_le (hnlow j)) (hnup j hj)
  have hlogq : Λ - 1 ≤ Real.log ((q : ℝ) ^ 3) := by
    rw [hΛ, Real.log_mul (by norm_num) hq3pos.ne']
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hloglow : ∀ j, Λ - 1 ≤ Real.log (n j) := fun j =>
    hlogq.trans (Real.log_le_log hq3pos (hnlow j))
  -- phases
  have hphase : ∀ j : ℕ, (n j : ℝ) = x - 1 / 2 + (2 * π * ρ + j * η) + ((k + j * r.num : ℤ) : ℝ) * (2 * π) := by
    intro j; rw [hnR, hρ, hη]; push_cast; field_simp; ring
  have hjη : ∀ j ≤ 2 * K, |(j : ℝ) * η| ≤ 14 * c / Λ := by
    intro j hj
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc _ ≤ 2 * (K : ℝ) * (7 / q) := mul_le_mul (hjK j hj) hηb (abs_nonneg _) (by positivity)
      _ ≤ 2 * (c * q / Λ) * (7 / q) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = _ := by field_simp; ring
  have hρb : |2 * π * ρ| ≤ 14 / q := by
    rw [abs_mul, abs_of_pos h2π]
    calc _ ≤ 7 * (2 / (q : ℝ)) := mul_le_mul (by norm_num at hπ4; linarith) hik (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  set ε := 14 / q + 14 * c / Λ with hε
  have hcos : ∀ j ≤ 2 * K, |Real.cos ((n j : ℝ) + 1 / 2) - c0| ≤ ε := by
    intro j hj
    have e : (n j : ℝ) + 1 / 2 = (x + (2 * π * ρ + j * η)) + ((k + j * r.num : ℤ) : ℝ) * (2 * π) := by
      rw [hphase j]; ring
    rw [e, Real.cos_add_int_mul_two_pi, ← hcx]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact (abs_add_le _ _).trans (add_le_add hρb (hjη j hj))
  have hΛq : (l + 1) * Λ / q ≤ 1 / 10000 := by rw [div_le_iff₀ hqpos]; linarith
  have hlq : l * Λ / q ≤ 1 / 10000 := by
    refine le_trans ?_ hΛq
    apply div_le_div_of_nonneg_right _ hqpos.le; linarith
  have hεΛ : 2 * l * ε * Λ ≤ 0.04 := by
    have : 2 * l * ε * Λ = 28 * (l * Λ / q) + 28 * (l * c) := by rw [hε]; field_simp; ring
    rw [this]; norm_num; linarith
  -- gaps are close to m
  have hclose : ∀ j ≤ 2 * K, |y l κ (n j + 1) - y l κ (n j) - m| ≤ 0.1 := by
    intro j hj
    have hnj1 : (1 : ℝ) ≤ n j := by linarith [hnlow j]
    refine close hl0 hκ hm (by exact_mod_cast hnj1) hθdef hΛ1 (hlogup j hj) (hloglow j) ?_
      (hcos j hj) hεΛ hθ ?_
    · rw [← hA]; exact hc0A
    · rw [div_le_iff₀ (by linarith)]
      have w1 : (q : ℝ) ≤ n j := by linarith [hnlow j]
      have w2 : 10000 * (l + 1) ≤ 10000 * (l + 1) * Λ := le_mul_of_one_le_right (by linarith) hΛ1
      norm_num; linarith
  by_contra hcon
  push Not at hcon
  have hex : ∀ j ≤ 2 * K, ∃ I : ℤ, |y l κ (n j) - I| ≤ 0.1 := by
    intro j hj
    rcases floor_or (hclose j hj) with h | h
    · exfalso
      refine hcon (n j) ?_ ?_
      · simp only [n]; omega
      · unfold a; rw [h]; ring
    · exact h
  let I : ℕ → ℤ := fun j => if hj : j ≤ 2 * K then (hex j hj).choose else 0
  have hI : ∀ j ≤ 2 * K, |y l κ (n j) - I j| ≤ 0.1 := by
    intro j hj; simp only [I, dif_pos hj]; exact (hex j hj).choose_spec
  have hn0pos : (0 : ℝ) < n 0 := hq3pos.trans_le (hnlow 0)
  -- the smooth part
  let h : ℕ → ℝ := fun j => (n j : ℝ) * Real.log (n j) / κ + l * Real.sin (n 0) * Real.log (n 0) / κ
  have hpert : ∀ j ≤ 2 * K, |h j - y l κ (n j)| ≤ 0.05 := by
    intro j hj
    have hnjpos : (0 : ℝ) < n j := hq3pos.trans_le (hnlow j)
    have e : h j - y l κ (n j) = (l * ((Real.sin (n 0) - Real.sin (n j)) * Real.log (n j))
        - l * (Real.sin (n 0) * (Real.log (n j) - Real.log (n 0)))) / κ := by
      simp only [h]; unfold y; ring
    have s1 : |Real.sin (n 0) - Real.sin (n j)| ≤ 14 * c / Λ := by
      have e0 : (n 0 : ℝ) = (x - 1 / 2 + 2 * π * ρ) + (k : ℝ) * (2 * π) := by
        rw [hphase 0]; push_cast; ring
      have ej : (n j : ℝ) = (x - 1 / 2 + 2 * π * ρ + j * η) + ((k + j * r.num : ℤ) : ℝ) * (2 * π) := by
        rw [hphase j]; ring
      rw [e0, ej, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      refine (Real.abs_sin_sub_sin_le _ _).trans ?_
      rw [abs_sub_comm, add_sub_cancel_left]; exact hjη j hj
    have d0 : 0 ≤ Real.log (n j) := by linarith [hloglow j]
    have d1 : Real.log (n 0) ≤ Real.log (n j) := by
      apply Real.log_le_log hn0pos
      rw [hnR, hnR]; push_cast
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hqpos.le
      linarith
    have d2 : Real.log (n j) - Real.log (n 0) ≤ 1 / q := by
      rw [← Real.log_div hnjpos.ne' hn0pos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      have e1 : (n j : ℝ) / n 0 - 1 = j * q / n 0 := by
        rw [div_sub_one hn0pos.ne']; congr 1; rw [hnR, hnR]; push_cast; ring
      rw [e1, div_le_div_iff₀ hn0pos hqpos]
      have g1 := (hjK j hj).trans hKq
      have g2 : (j : ℝ) * q * q ≤ q * q * q := by
        apply mul_le_mul_of_nonneg_right _ hqpos.le
        exact mul_le_mul_of_nonneg_right g1 hqpos.le
      linarith [hnlow 0]
    have t1 : |l * ((Real.sin (n 0) - Real.sin (n j)) * Real.log (n j))| ≤ 14 * (l * c) := by
      rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg d0]
      calc _ ≤ l * (14 * c / Λ * Λ) := by
            apply mul_le_mul_of_nonneg_left _ hl0.le
            exact mul_le_mul s1 (hlogup j hj) d0 (by positivity)
        _ = _ := by field_simp
    have t2 : |l * (Real.sin (n 0) * (Real.log (n j) - Real.log (n 0)))| ≤ l * Λ / q := by
      rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_nonneg (sub_nonneg.2 d1)]
      calc _ ≤ l * (1 * (1 / q)) := by
            apply mul_le_mul_of_nonneg_left _ hl0.le
            exact mul_le_mul (Real.abs_sin_le_one _) d2 (sub_nonneg.2 d1) (by norm_num)
        _ = l * 1 / q := by ring
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hqpos.le
            exact mul_le_mul_of_nonneg_left hΛ1 hl0.le
    rw [e, abs_div, abs_of_pos (by linarith : 0 < κ)]
    rw [div_le_iff₀ (by linarith)]
    have t1' := abs_le.1 t1
    have t2' := abs_le.1 t2
    rw [abs_le]; norm_num
    constructor <;> linarith [t1'.1, t1'.2, t2'.1, t2'.2]
  have hH : ∀ j ≤ 2 * K, |h j - I j| ≤ 0.15 := by
    intro j hj
    have e : h j - I j = (h j - y l κ (n j)) + (y l κ (n j) - I j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add (hpert j hj) (hI j hj)
    norm_num at this ⊢; linarith
  have hκpos : 0 < κ := by linarith
  have hH2 : ∀ j, j + 2 ≤ 2 * K → |h (j + 2) - 2 * h (j + 1) + h j| ≤ 0.1 := by
    intro j hj
    have hxpos : (0 : ℝ) < n (j + 1) := hq3pos.trans_le (hnlow _)
    have hqx : 2 * (q : ℝ) ≤ n (j + 1) := by linarith [hnlow (j + 1)]
    obtain ⟨c1, c2⟩ := conv hqpos.le hxpos hqx
    have e1 : (n (j + 1) : ℝ) + q = n (j + 2) := by rw [hnR, hnR]; push_cast; ring
    have e2 : (n (j + 1) : ℝ) - q = n j := by rw [hnR, hnR]; push_cast; ring
    rw [e1, e2] at c1 c2
    have e3 : h (j + 2) - 2 * h (j + 1) + h j = ((n (j + 2) : ℝ) * Real.log (n (j + 2))
        + n j * Real.log (n j) - 2 * (n (j + 1) * Real.log (n (j + 1)))) / κ := by
      simp only [h]; ring
    have p0 : 0 ≤ (q : ℝ) ^ 2 / (3 * (n (j + 1) : ℝ)) := by positivity
    rw [e3, abs_of_nonneg (div_nonneg (p0.trans c1) hκpos.le), div_le_iff₀ hκpos]
    refine c2.trans ?_
    have : 2 * (q : ℝ) ^ 2 / n (j + 1) ≤ 0.1 := by
      rw [div_le_iff₀ hxpos]; norm_num; linarith [hnlow (j + 1)]
    norm_num at this ⊢; linarith
  have hfin := near_line hH hH2
  have hxpos : (0 : ℝ) < n K := hq3pos.trans_le (hnlow _)
  have hKqx : 2 * ((K : ℝ) * q) ≤ n K := by
    have : 2 * (K : ℝ) * q ≤ q * q := mul_le_mul_of_nonneg_right hKq hqpos.le
    linarith [hnlow K]
  obtain ⟨c1, -⟩ := conv (by positivity) hxpos hKqx
  have e1 : (n K : ℝ) + K * q = n (2 * K) := by rw [hnR, hnR]; push_cast; ring
  have e2 : (n K : ℝ) - K * q = n 0 := by rw [hnR, hnR]; push_cast; ring
  rw [e1, e2] at c1
  have e3 : h (2 * K) - 2 * h K + h 0 = ((n (2 * K) : ℝ) * Real.log (n (2 * K))
      + n 0 * Real.log (n 0) - 2 * (n K * Real.log (n K))) / κ := by
    simp only [h]; ring
  rw [e3, div_le_iff₀ hκpos] at hfin
  have c3 := c1.trans hfin
  rw [div_le_iff₀ (by positivity)] at c3
  have c4 := hnup K (by omega)
  have c5 : 0.6 * κ * (3 * (n K : ℝ)) ≤ 0.6 * κ * (3 * (2 * (q : ℝ) ^ 3)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have c6 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (q : ℝ))
  have c7 : ((K : ℝ) * q) ^ 2 = (K : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
  have c8 : 4 * κ * q * (q : ℝ) ^ 2 = 4 * κ * (q : ℝ) ^ 3 := by ring
  rw [c7] at c3; rw [c8] at c6
  have c9 : 0 < κ * (q : ℝ) ^ 3 := by positivity
  norm_num at c3 c5
  linarith

/-- **Cloitre's Conjecture 1, part 2, is true**: for every `l ≥ c₀ = 1 / (2 sin (1/2))` and every `m ≥ 1`, the
difference of consecutive terms equals `2m` infinitely often. `κ = 1` is the OEIS form of the sequence (A218851 for
`l = c₀`), `κ = 2` the form in Cloitre's paper; any real `κ ≥ 1` works. -/
theorem conjecture1 {l κ : ℝ} (hl : 1 / (2 * Real.sin (1 / 2)) ≤ l) (hκ : 1 ≤ κ) {m : ℕ} (hm : 1 ≤ m) :
    {n : ℕ | a l κ (n + 1) - a l κ n = 2 * m}.Infinite := by
  have hs : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hl1 : 1 ≤ 2 * l * Real.sin (1 / 2) := by
    rw [div_le_iff₀ (by positivity)] at hl; linarith
  set c := 1 / (1000 * (l + 1)) with hcdef
  have hcpos : 0 < c := by positivity
  have hc : c * (1000 * (l + 1)) = 1 := by rw [hcdef]; field_simp
  have hirr : Irrational (1 / (2 * π)) := by
    have := (irrational_pi.natCast_mul (m := 2) (by norm_num)).inv
    simpa [one_div] using this
  -- the logarithm of 2 q ^ 3
  have hatt : Tendsto (fun q : ℕ => Real.log (2 * (q : ℝ) ^ 3)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    apply Tendsto.const_mul_atTop (by norm_num)
    exact (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlittle : ∀ e : ℝ, 0 < e → ∀ᶠ q : ℕ in atTop, Real.log (2 * (q : ℝ) ^ 3) ^ 2 ≤ e * q := by
    intro e he
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < e / 16 by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 2] with q hq hq2
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    simp only [id, Real.norm_eq_abs] at hq
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith)] at hq
    have h2 : Real.log (2 * (q : ℝ) ^ 3) ≤ 4 * Real.log q := by
      have : Real.log (2 * (q : ℝ) ^ 3) ≤ Real.log ((q : ℝ) ^ 4) := by
        apply Real.log_le_log (by positivity)
        have : (q : ℝ) ^ 4 = q * (q : ℝ) ^ 3 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hqR (by positivity)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have h3 : 0 ≤ Real.log (2 * (q : ℝ) ^ 3) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have h4 := pow_le_pow_left₀ h3 h2 2
    nlinarith
  have ev := ((hatt.eventually_ge_atTop (max 1 (100 * (κ * m - 1)))).and
    ((hlittle (1 / (10000 * (l + 1))) (by positivity)).and
      (hlittle (c ^ 2 / (16 * κ)) (by positivity))))
  obtain ⟨M, hM⟩ := eventually_atTop.1 ev
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨r, hrM, hr⟩ := exists_large_den hirr (max M (b + 2))
  obtain ⟨e1, e2, e3⟩ := hM r.den ((le_max_left _ _).trans hrM)
  set Λ := Real.log (2 * (r.den : ℝ) ^ 3) with hΛ
  have hΛ1 : 1 ≤ Λ := (le_max_left _ _).trans e1
  have hΛ2 : 100 * (κ * m - 1) ≤ Λ := (le_max_right _ _).trans e1
  obtain ⟨n, hn1, hn2⟩ := single hl0 hl1 hκ hm r hr hc hΛ hΛ1 (by norm_num; linarith)
    (by
      have h1 : Λ ≤ Λ ^ 2 := by nlinarith
      have h2 := h1.trans e2
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
      linarith)
    (by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at e3
      linarith)
  refine ⟨n, hn2, ?_⟩
  have h1 : b + 2 ≤ r.den := (le_max_right _ _).trans hrM
  have h2 : r.den ≤ r.den ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

set_option maxHeartbeats 1000000 in
/-- The exact size of one step. -/
lemma step_eq {l κ : ℝ} (hl : 0 < l) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ E : ℝ, |E - 1| ≤ (l + 1) / n ∧
      κ * (y l κ (n + 1) - y l κ n) =
        (1 + 2 * l * Real.sin (1 / 2) * Real.cos ((n : ℝ) + 1 / 2)) * Real.log n + E := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hκ0 : κ ≠ 0 := hκ.ne'
  set s := Real.sin ((n : ℝ) + 1) with hs
  have s1 := Real.sin_le_one ((n : ℝ) + 1)
  have s2 := Real.neg_one_le_sin ((n : ℝ) + 1)
  rw [← hs] at s1 s2
  have ls1 : l * s ≤ l := by nlinarith
  have ls2 : -l ≤ l * s := by nlinarith
  set D := Real.log ((n : ℝ) + 1) - Real.log n with hD
  have u1 : D ≤ 1 / n := by
    rw [hD, ← Real.log_div (by linarith) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have u2 : 1 / ((n : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (n : ℝ) / (n + 1)) (by positivity)
    rw [Real.log_div hn0.ne' (by linarith)] at this
    have e : (n : ℝ) / (n + 1) - 1 = - (1 / ((n : ℝ) + 1)) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ D := le_trans (by positivity) u2
  refine ⟨((n : ℝ) + 1 + l * s) * D, ?_, ?_⟩
  · have E1 : ((n : ℝ) + 1 + l * s) * D ≤ 1 + (l + 1) / n := by
      calc _ ≤ ((n : ℝ) + 1 + l) * D := mul_le_mul_of_nonneg_right (by linarith) hD0
        _ ≤ ((n : ℝ) + 1 + l) * (1 / n) := mul_le_mul_of_nonneg_left u1 (by linarith)
        _ = _ := by field_simp; ring
    have E2 : 1 - (l + 1) / n ≤ ((n : ℝ) + 1 + l * s) * D := by
      have t1 : 1 ≤ ((n : ℝ) + 1) * D := by
        rw [div_le_iff₀ (by linarith)] at u2; linarith
      have t2 : -(l * D) ≤ l * s * D := by
        have := mul_le_mul_of_nonneg_right ls2 hD0; linarith
      have t3 : l * D ≤ l / n := by
        calc l * D ≤ l * (1 / n) := mul_le_mul_of_nonneg_left u1 hl.le
          _ = _ := by ring
      have t4 : l / n ≤ (l + 1) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
      linarith [add_mul ((n : ℝ) + 1) (l * s) D]
    rw [abs_le]; constructor <;> linarith
  · have g : Real.sin n = s - 2 * Real.sin (1 / 2) * Real.cos ((n : ℝ) + 1 / 2) := by
      have : s - Real.sin n = 2 * Real.sin (1 / 2) * Real.cos ((n : ℝ) + 1 / 2) := by
        rw [hs, Real.sin_sub_sin]; congr 2 <;> ring_nf
      linarith
    unfold y; push_cast
    rw [← hs, mul_sub, mul_div_cancel₀ _ hκ0, mul_div_cancel₀ _ hκ0, g, hD]
    ring

lemma y_of_a {l κ : ℝ} {n k : ℕ} {m : ℕ} (h : a l κ k - a l κ n = 2 * m) :
    (m : ℝ) - 1 < y l κ k - y l κ n ∧ y l κ k - y l κ n < m + 1 := by
  unfold a at h
  have h' : ⌊y l κ k⌋ = ⌊y l κ n⌋ + m := by omega
  have f1 := Int.floor_le (y l κ n)
  have f2 := Int.lt_floor_add_one (y l κ n)
  have f3 := Int.floor_le (y l κ k)
  have f4 := Int.lt_floor_add_one (y l κ k)
  have h'' : (⌊y l κ k⌋ : ℝ) = ⌊y l κ n⌋ + m := by exact_mod_cast h'
  constructor <;> linarith

lemma finite_of_eventually_not {P : ℕ → Prop} (h : ∀ᶠ n in atTop, ¬ P n) : {n | P n}.Finite := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine (Set.finite_Iio M).subset fun n hn => ?_
  by_contra hc
  exact hM n (not_lt.1 hc) hn

lemma log_large (T : ℝ) : ∀ᶠ n : ℕ in atTop, T ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T

lemma sin_half_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

/-- **Cloitre's Conjecture 1, part 1**: for `0 < l < c₀` every difference occurs finitely often. -/
theorem conjecture1_part1 {l κ : ℝ} (hl0 : 0 < l) (hl : l < 1 / (2 * Real.sin (1 / 2)))
    (hκ : 0 < κ) (m : ℕ) : {n : ℕ | a l κ (n + 1) - a l κ n = 2 * m}.Finite := by
  apply finite_of_eventually_not
  have hs := sin_half_pos
  set A := 2 * l * Real.sin (1 / 2) with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A < 1 := by rw [lt_div_iff₀ (by positivity)] at hl; rw [hA]; linarith
  filter_upwards [log_large (κ * (m + 1) / (1 - A)), eventually_ge_atTop (max 1 ⌈l + 1⌉₊)] with n hn hn1 hP
  have hn2 : 1 ≤ n := (le_max_left _ _).trans hn1
  have hn3 : l + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨E, hE, hid⟩ := step_eq hl0 hκ hn2
  rw [← hA] at hid
  have hE0 : 0 ≤ E := by
    have h1 : (l + 1) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact hn3
    linarith [(abs_le.1 hE).1]
  have hc := Real.neg_one_le_cos ((n : ℝ) + 1 / 2)
  have hF : 1 - A ≤ 1 + A * Real.cos ((n : ℝ) + 1 / 2) := by nlinarith
  have hb := (y_of_a hP).2
  rw [div_le_iff₀ (by linarith)] at hn
  have h1 : Real.log n * (1 - A) ≤ (1 + A * Real.cos ((n : ℝ) + 1 / 2)) * Real.log n := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hF (Real.log_nonneg hnR)
  have h2 := mul_lt_mul_of_pos_left hb hκ
  linarith

/-- **Cloitre's Conjecture 2, part 1**: for `0 < l < c₀` every pattern occurs finitely often. -/
theorem conjecture2_part1 {l κ : ℝ} (hl0 : 0 < l) (hl : l < 1 / (2 * Real.sin (1 / 2)))
    (hκ : 0 < κ) {k : ℕ} (hk : 0 < k) (b : Fin k → ℕ) :
    {n : ℕ | ∀ i : Fin k, a l κ (n + (i.val + 1)) = a l κ n + 2 * (b i : ℤ)}.Finite := by
  refine (conjecture1_part1 hl0 hl hκ (b ⟨0, hk⟩)).subset fun n hn => ?_
  have := hn ⟨0, hk⟩
  simp only [zero_add] at this
  simp only [Set.mem_ofPred_eq]; linarith

set_option maxHeartbeats 1000000 in
/-- For every `l > 0` the pattern `a (n+1) = a n + 2`, `a (n+2) = a n + 8` occurs only finitely often. -/
theorem pattern_finite {l κ : ℝ} (hl : 0 < l) (hκ : 1 ≤ κ) :
    {n : ℕ | a l κ (n + 1) - a l κ n = 2 * (1 : ℕ) ∧ a l κ (n + 2) - a l κ n = 2 * (4 : ℕ)}.Finite := by
  apply finite_of_eventually_not
  have hs := sin_half_pos
  have hs1 := Real.sin_le_one (1 / 2)
  have hκ0 : 0 < κ := by linarith
  set s := Real.sin (1 / 2) with hsdef
  set p := Real.cos (1 / 2) with hpdef
  have hps : p ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  set A := 2 * l * s with hA
  have hA0 : 0 < A := by positivity
  set q0 := 2 * A * p with hq0
  set Q := 7 * κ + 4 with hQ
  set R := (20 * κ + 25 * κ ^ 2) * s ^ 2 + Q ^ 2 with hR
  have hR0 : 0 < R := by positivity
  -- how large `log n` has to be
  set T := if q0 ^ 2 = 4 then 2 * R / s ^ 2 else 2 * R / (s ^ 2 * |4 - q0 ^ 2|) with hT
  filter_upwards [log_large (max 1 T), eventually_ge_atTop (max 1 ⌈100 * (l + 1) + 100 * (1 + A)⌉₊)]
    with n hn hn1 hP
  obtain ⟨hP1, hP2⟩ := hP
  have hn2 : 1 ≤ n := (le_max_left _ _).trans hn1
  have hn3 : 100 * (l + 1) + 100 * (1 + A) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn1)
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ Real.log n := (le_max_left _ _).trans hn
  have hLT : T ≤ Real.log n := (le_max_right _ _).trans hn
  obtain ⟨E1, hE1, id1⟩ := step_eq hl hκ0 hn2
  obtain ⟨E2, hE2, id2⟩ := step_eq hl hκ0 (n := n + 1) (by omega)
  rw [← hsdef, ← hA] at id1 id2
  push_cast at hE2 id2
  set L := Real.log n with hLdef
  set L' := Real.log ((n : ℝ) + 1) with hL'def
  have hLL : L ≤ L' := Real.log_le_log hn0 (by linarith)
  have hLL2 : L' - L ≤ 1 / n := by
    rw [hL'def, hLdef, ← Real.log_div (by linarith) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have hE1' := abs_le.1 (hE1.trans (show (l + 1) / (n : ℝ) ≤ 1 / 100 by
    rw [div_le_iff₀ hn0]; linarith))
  have hE2' := abs_le.1 (hE2.trans (show (l + 1) / ((n : ℝ) + 1) ≤ 1 / 100 by
    rw [div_le_iff₀ (by linarith)]; linarith))
  set S := Real.sin ((n : ℝ) + 1) with hS
  set C := Real.cos ((n : ℝ) + 1) with hC
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have c1 : Real.cos ((n : ℝ) + 1 / 2) = C * p + S * s := by
    rw [show (n : ℝ) + 1 / 2 = ((n : ℝ) + 1) - 1 / 2 by ring, Real.cos_sub]
  have c2 : Real.cos ((n : ℝ) + 1 + 1 / 2) = C * p - S * s := Real.cos_add _ _
  rw [c1] at id1; rw [c2] at id2
  set u := 1 + A * (C * p + S * s) with hu
  set v := 1 + A * (C * p - S * s) with hv
  have hvb : |v| ≤ 1 + A := by
    have h1 : |C * p - S * s| ≤ 1 := by rw [← c2]; exact Real.abs_cos_le_one _
    rw [hv]
    calc _ ≤ |(1 : ℝ)| + |A * (C * p - S * s)| := abs_add_le _ _
      _ ≤ 1 + A := by
        rw [abs_one, abs_mul, abs_of_pos hA0]
        have := mul_le_mul_of_nonneg_left h1 hA0.le; linarith
  have b1 := y_of_a hP1
  have b2 := y_of_a hP2
  push_cast at b1 b2
  -- bounds
  have w1 : κ * (y l κ (n + 2) - y l κ n) = u * L + v * L' + E1 + E2 := by
    have : y l κ (n + 2) - y l κ n = (y l κ (n + 1 + 1) - y l κ (n + 1)) + (y l κ (n + 1) - y l κ n) := by ring
    rw [this, mul_add, id1, id2]; ring
  have k1 := mul_lt_mul_of_pos_left b1.1 hκ0
  have k2 := mul_lt_mul_of_pos_left b1.2 hκ0
  have k3 := mul_lt_mul_of_pos_left b2.1 hκ0
  have k4 := mul_lt_mul_of_pos_left b2.2 hκ0
  rw [id1] at k1 k2
  rw [w1] at k3 k4
  have verr : |v * (L' - L)| ≤ 1 / 100 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hLL)]
    calc _ ≤ (1 + A) * (1 / n) := mul_le_mul hvb hLL2 (sub_nonneg.2 hLL) (by linarith)
      _ ≤ 1 / 100 := by rw [mul_one_div, div_le_iff₀ hn0]; linarith
  have verr' := abs_le.1 verr
  have vexp : v * (L' - L) = v * L' - v * L := by ring
  rw [vexp] at verr'
  set W := (u + v) * L with hW
  have hWe : W = u * L + v * L := by rw [hW]; ring
  have W1 : 0.9 < W := by rw [hWe]; norm_num; linarith [verr'.1, verr'.2, hE1'.1, hE1'.2, hE2'.1, hE2'.2]
  have W2 : W < 5 * κ := by rw [hWe]; linarith [verr'.1, verr'.2, hE1'.1, hE1'.2, hE2'.1, hE2'.2]
  have Y : |(u - v) * L| ≤ Q := by
    have : (u - v) * L = 2 * (u * L) - W := by rw [hWe]; ring
    rw [this, abs_le, hQ]
    norm_num at W1
    constructor <;> linarith [hE1'.1, hE1'.2]
  -- the identity on the circle
  have circ : s ^ 2 * (2 - (u + v)) ^ 2 = s ^ 2 * q0 ^ 2 - p ^ 2 * (u - v) ^ 2 := by
    have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith
    have e1 : 2 - (u + v) = -(2 * A * p * C) := by rw [hu, hv]; ring
    have e2 : u - v = 2 * A * S * s := by rw [hu, hv]; ring
    rw [e1, e2, hq0]
    have : p ^ 2 * (2 * A * S * s) ^ 2 = 4 * A ^ 2 * p ^ 2 * s ^ 2 * S ^ 2 := by ring
    rw [this, hS2]; ring
  have circL : s ^ 2 * (4 - q0 ^ 2) * L ^ 2 = 4 * s ^ 2 * W * L - s ^ 2 * W ^ 2 - p ^ 2 * ((u - v) * L) ^ 2 := by
    rw [hW]; linear_combination L ^ 2 * circ
  have hLpos : 0 < L := by linarith
  have Y2 : ((u - v) * L) ^ 2 ≤ Q ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) Y 2
  have hp2 : p ^ 2 ≤ 1 := by linarith [sq_nonneg s]
  have Z1 : p ^ 2 * ((u - v) * L) ^ 2 ≤ Q ^ 2 := by
    calc _ ≤ 1 * ((u - v) * L) ^ 2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
      _ ≤ Q ^ 2 := by rw [one_mul]; exact Y2
  have Z0 : 0 ≤ p ^ 2 * ((u - v) * L) ^ 2 := by positivity
  have hs2 : 0 < s ^ 2 := by positivity
  have hWpos : 0 < W := by norm_num at W1; linarith
  have WW : W ^ 2 ≤ 25 * κ ^ 2 := by
    have := pow_le_pow_left₀ hWpos.le W2.le 2
    linarith
  have sWW : s ^ 2 * W ^ 2 ≤ s ^ 2 * (25 * κ ^ 2) := mul_le_mul_of_nonneg_left WW hs2.le
  have sWW0 : 0 ≤ s ^ 2 * W ^ 2 := by positivity
  have hκs : 0 ≤ κ * s ^ 2 := by positivity
  by_cases hc : q0 ^ 2 = 4
  · rw [hT, if_pos hc, div_le_iff₀ hs2] at hLT
    rw [hc, sub_self, mul_zero, zero_mul] at circL
    have m1 : 0.9 * (4 * (s ^ 2 * L)) ≤ W * (4 * (s ^ 2 * L)) :=
      mul_le_mul_of_nonneg_right W1.le (by positivity)
    norm_num at m1
    linarith
  · have hd : 0 < |4 - q0 ^ 2| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hc))
    rw [hT, if_neg hc, div_le_iff₀ (by positivity)] at hLT
    have m0 : s ^ 2 * |4 - q0 ^ 2| * L ^ 2 ≤ R * L := by
      have : s ^ 2 * |4 - q0 ^ 2| * L ^ 2 = |s ^ 2 * (4 - q0 ^ 2) * L ^ 2| := by
        rw [abs_mul, abs_mul, abs_of_pos hs2, abs_of_nonneg (sq_nonneg L)]
      rw [this, circL, abs_le]
      have n1 : s ^ 2 * W * L ≤ s ^ 2 * (5 * κ) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W2.le hs2.le) hLpos.le
      have n2 : 0 ≤ s ^ 2 * W * L := by positivity
      have n3 : (25 * κ ^ 2 * s ^ 2 + Q ^ 2) * 1 ≤ (25 * κ ^ 2 * s ^ 2 + Q ^ 2) * L :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      have n4 : 0 ≤ s ^ 2 * (5 * κ) * L := by positivity
      constructor <;> linarith
    have m2 : L * (s ^ 2 * |4 - q0 ^ 2|) * L ≤ R * L := by linarith
    have m3 := le_of_mul_le_mul_right m2 hLpos
    linarith

/-- **Cloitre's Conjecture 2, part 2, is false for every `l ≥ c₀`** (indeed for every `l > 0`). -/
theorem conjecture2_part2_false {l κ : ℝ} (hl : 1 / (2 * Real.sin (1 / 2)) ≤ l) (hκ : 1 ≤ κ) :
    ¬ ∀ (k : ℕ) (b : Fin k → ℕ), 0 < k → (∀ i, 1 ≤ b i) → StrictMono b →
      {n : ℕ | ∀ i : Fin k, a l κ (n + (i.val + 1)) = a l κ n + 2 * (b i : ℤ)}.Infinite := by
  intro h
  have hl0 : 0 < l := lt_of_lt_of_le (by have := sin_half_pos; positivity) hl
  refine h 2 ![1, 4] (by norm_num) ?_ ?_ ((pattern_finite hl0 hκ).subset fun n hn => ?_)
  · intro i; fin_cases i <;> simp
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · have h0 := hn 0
    have h1 := hn 1
    simp at h0 h1
    constructor
    · push_cast; linarith
    · push_cast; linarith

end Cloitre1

#print axioms Cloitre1.conjecture1_part1
#print axioms Cloitre1.conjecture1
#print axioms Cloitre1.conjecture2_part1
#print axioms Cloitre1.pattern_finite
#print axioms Cloitre1.conjecture2_part2_false
