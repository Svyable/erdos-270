/-
  Erdős Problem 270 — Solution. Crmarić–Kovač: every α > 0 is
  ∑ 1/((n+1)⋯(n+f(n))) for some f → ∞, so the answer is no;
  and the linear case f(n)=n is irrational.
  Lean formalization of the every-value theorem by Codex / GPT-5.6 Sol,
  ported in Solution/Port.lean (plby/lean-proofs src/latest, v4.33.0).
  Bridges + linear case below: product over Icc = ascFactorial;
  linear via D(m)=(m+1)⋯(2m), D(m+1)/D(m)=2(2m+1), scaling by D(q.den)
  makes head integral and tail lie in (0,1).
  Classical formalization/port plus corollaries — not new mathematics.
  Open monotone variant NOT claimed.
-/
import Solution.Port

open Filter Finset

namespace Erdos270

noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

lemma prod_Icc_eq_ascFactorial (n k : ℕ) :
    (∏ i ∈ Finset.Icc (n + 2) (n + 1 + k), (i : ℝ))
      = (((n + 2).ascFactorial k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by ring,
      Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    push_cast
    ring

theorem erdos_270.variants.every_value (α : ℝ) (hα : 0 < α) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      HasSum (fun n : ℕ => (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹) α := by
  obtain ⟨f, -, hf, hsum⟩ := Erdos270Port.erdos_270_resolution α hα
  refine ⟨f, hf, ?_⟩
  convert hsum using 1
  funext n
  rw [prod_Icc_eq_ascFactorial]

theorem erdos_270 :
    ¬ ∀ f : ℕ → ℕ, Tendsto f atTop atTop → Irrational (series f) := by
  intro h
  obtain ⟨f, hf, hsum⟩ := erdos_270.variants.every_value 1 one_pos
  have hirr := h f hf
  have hser : series f = 1 := hsum.tsum_eq
  rw [hser] at hirr
  exact (by norm_num : ¬ Irrational (1 : ℝ)) hirr

/-- `D m = (m+1)(m+2)⋯(2m)`. -/
def D (m : ℕ) : ℕ := (m + 1).ascFactorial m

lemma D_pos (m : ℕ) : 0 < D m := by
  unfold D
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.ascFactorial_succ]
    positivity

lemma D_succ (m : ℕ) : D (m + 1) = D m * (2 * (2 * m + 1)) := by
  have h1 := Nat.succ_ascFactorial (m + 1) (m + 1)
  -- (m+1) * (m+2).ascFactorial (m+1) = (m+1+(m+1)) * (m+1).ascFactorial (m+1)
  have h2 : (m + 1).ascFactorial (m + 1) = (2 * m + 1) * D m := by
    unfold D
    rw [Nat.ascFactorial_succ]
    ring_nf
  unfold D at *
  apply Nat.mul_left_cancel (n := m + 1) (by omega)
  rw [h1, h2]
  ring

lemma D_dvd_of_le {m N : ℕ} (h : m ≤ N) : D m ∣ D N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    refine dvd_trans (ih (Nat.le_add_right m k)) ?_
    rw [show m + (k + 1) = (m + k) + 1 by ring, D_succ]
    exact Dvd.intro _ rfl

lemma series_id_eq : series id = ∑' n : ℕ, ((D (n + 1) : ℕ) : ℝ)⁻¹ := by
  unfold series D
  apply tsum_congr
  intro n
  simp only [id]
  rw [prod_Icc_eq_ascFactorial]

lemma summable_a : Summable (fun n : ℕ => ((D (n + 1) : ℕ) : ℝ)⁻¹) := by
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => (1 / 2 : ℝ) * (1 / 6) ^ n) ?_ ?_ ?_
  · intro n; positivity
  · intro n
    have hD : (6 : ℝ) ^ n * 2 ≤ (D (n + 1) : ℝ) := by
      induction n with
      | zero => norm_num [D]
      | succ n ih =>
        have h := D_succ (n + 1)
        have hcast : (D (n + 1 + 1) : ℝ) = (D (n + 1) : ℝ) * (2 * (2 * (n + 1) + 1)) := by
          rw [h]; push_cast; ring
        rw [show n + 1 + 1 = n + 2 by ring] at *
        rw [hcast]
        have hr : (6 : ℝ) ≤ 2 * (2 * (n + 1) + 1) := by
          have : (0 : ℝ) ≤ n := by positivity
          linarith
        calc (6 : ℝ) ^ (n + 1) * 2 = ((6 : ℝ) ^ n * 2) * 6 := by ring
          _ ≤ (D (n + 1) : ℝ) * (2 * (2 * (n + 1) + 1)) := by
              apply mul_le_mul ih hr (by norm_num) (by positivity)
    rw [inv_le_iff_one_le_mul₀ (by exact_mod_cast D_pos (n + 1))]
    have h6 : (0 : ℝ) < (6 : ℝ) ^ n := by positivity
    have hge : (2 : ℝ) ≤ (1 / 6) ^ n * (D (n + 1) : ℝ) := by
      have h16 : (1 / 6 : ℝ) ^ n = ((6 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
      rw [h16, le_inv_mul_iff₀ h6]
      linarith [hD]
    linarith [hge]
  · exact Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem erdos_270.variants.linear : Irrational (series id) := by
  rw [series_id_eq]
  intro hmem
  obtain ⟨q, hq⟩ := hmem
  set N := q.den with hN
  have hNpos : 0 < N := q.pos
  have hDN : (0 : ℝ) < D N := by exact_mod_cast D_pos N
  -- q.den ∣ D N: D N = (N+1)⋯(2N) contains the factor 2N
  have hden_dvd : N ∣ D N := by
    obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [hm]
    unfold D
    rw [Nat.ascFactorial_succ]
    use 2 * (m + 2).ascFactorial m
    ring
  -- scaled total is an integer
  have hscaled_int : ∃ z : ℤ, (D N : ℝ) * (q : ℝ) = z := by
    obtain ⟨c, hc⟩ := hden_dvd
    refine ⟨(c : ℤ) * q.num, ?_⟩
    have hq' : (q : ℝ) = q.num / q.den := by
      have h := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den q)
      push_cast at h
      exact h.symm
    rw [hq', ← hN, hc]
    push_cast
    field_simp
  -- split series at N
  have hsplit := summable_a.sum_add_tsum_nat_add N
  -- head scaled is an integer
  have hhead_int : ∃ z : ℤ,
      (D N : ℝ) * (∑ n ∈ Finset.range N, ((D (n + 1) : ℕ) : ℝ)⁻¹) = z := by
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.range N,
        (D N : ℝ) * ((D (n + 1) : ℕ) : ℝ)⁻¹ = ((D N / D (n + 1) : ℕ) : ℝ) := by
      intro n hn
      have hnN : n + 1 ≤ N := Finset.mem_range.mp hn
      obtain ⟨c, hc⟩ := D_dvd_of_le hnN
      rw [hc, Nat.mul_div_cancel_left _ (D_pos (n + 1))]
      push_cast
      rw [mul_comm ((D (n + 1) : ℕ) : ℝ) (c : ℝ), mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast (D_pos (n + 1)).ne'), mul_one]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
    exact ⟨((∑ n ∈ Finset.range N, D N / D (n + 1) : ℕ) : ℤ), by norm_cast⟩
  -- tail scaled lies in (0, 1)
  set r : ℝ := 2 * (2 * N + 1) with hr
  have hr6 : (6 : ℝ) ≤ r := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    simp only [hr]; linarith
  have htail_summable : Summable (fun k => (D N : ℝ) * ((D (N + k + 1) : ℕ) : ℝ)⁻¹) := by
    have h : Summable (fun k => ((D (N + k + 1) : ℕ) : ℝ)⁻¹) := by
      exact ((summable_nat_add_iff N).mpr summable_a).congr
        (fun k => by rw [add_comm N k])
    exact h.mul_left _
  have hDge : ∀ k, (D N : ℝ) * r ^ (k + 1) ≤ (D (N + k + 1) : ℝ) := by
    intro k
    induction k with
    | zero =>
      have h := D_succ N
      rw [show N + 0 + 1 = N + 1 by ring, h]
      push_cast [hr]
      ring_nf
      exact le_refl _
    | succ k ih =>
      have h := D_succ (N + k + 1)
      rw [show N + (k + 1) + 1 = (N + k + 1) + 1 by ring, h]
      push_cast
      have hratio : r ≤ 2 * (2 * ((N : ℝ) + k + 1) + 1) := by
        simp only [hr]
        have hk : (0 : ℝ) ≤ k := by positivity
        linarith
      calc (D N : ℝ) * r ^ (k + 1 + 1)
          = ((D N : ℝ) * r ^ (k + 1)) * r := by ring
        _ ≤ (D (N + k + 1) : ℝ) * (2 * (2 * ((N : ℝ) + k + 1) + 1)) :=
            mul_le_mul ih hratio (by rw [hr]; positivity) (by exact_mod_cast (D_pos (N + k + 1)).le)
  have hrpos : (0 : ℝ) < r := by linarith
  have hterm_bound : ∀ k, (D N : ℝ) * ((D (N + k + 1) : ℕ) : ℝ)⁻¹ ≤ (1 / r) ^ (k + 1) := by
    intro k
    have hpos : (0 : ℝ) < D (N + k + 1) := by exact_mod_cast D_pos _
    rw [mul_inv_le_iff₀ hpos]
    calc (D N : ℝ) ≤ (D (N + k + 1) : ℝ) / r ^ (k + 1) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < r ^ (k + 1))]
          exact hDge k
      _ = (1 / r) ^ (k + 1) * (D (N + k + 1) : ℝ) := by
          rw [one_div, inv_pow]; ring
  have htail_lt : (D N : ℝ) * (∑' k, ((D (N + k + 1) : ℕ) : ℝ)⁻¹) < 1 := by
    rw [← tsum_mul_left]
    have hgeo : Summable (fun k => (1 / r) ^ (k + 1)) := by
      have h1 : (0 : ℝ) ≤ 1 / r := by positivity
      have h2 : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
      exact ((summable_geometric_of_lt_one h1 h2).mul_left _).congr (fun k => (pow_succ' _ _).symm)
    calc (∑' k, (D N : ℝ) * ((D (N + k + 1) : ℕ) : ℝ)⁻¹)
        ≤ ∑' k, (1 / r) ^ (k + 1) :=
          Summable.tsum_le_tsum hterm_bound htail_summable hgeo
      _ = (1 / r) / (1 - 1 / r) := by
          have hfun : (fun k => (1 / r) ^ (k + 1)) = (fun k => (1 / r) * (1 / r) ^ k) :=
            funext (fun k => pow_succ' _ _)
          rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
              (by rw [div_lt_one (by linarith)]; linarith)]
          simp [div_eq_mul_inv, one_div]
      _ < 1 := by
          rw [div_lt_one (by
            have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
            linarith)]
          have : 1 / r ≤ 1 / 6 := by
            apply one_div_le_one_div_of_le (by norm_num) hr6
          linarith
  have htail_pos : 0 < (D N : ℝ) * (∑' k, ((D (N + k + 1) : ℕ) : ℝ)⁻¹) := by
    rw [← tsum_mul_left]
    have hterm_pos : ∀ k, 0 < (D N : ℝ) * ((D (N + k + 1) : ℕ) : ℝ)⁻¹ :=
      fun k => mul_pos hDN (inv_pos.mpr (by exact_mod_cast D_pos _))
    exact lt_of_lt_of_le (hterm_pos 0)
      (Summable.le_tsum htail_summable 0 (fun k _ => (hterm_pos k).le))
  -- combine: integer = integer + tail, 0 < tail < 1, impossible
  obtain ⟨z1, hz1⟩ := hscaled_int
  obtain ⟨z2, hz2⟩ := hhead_int
  have htotal : (D N : ℝ) * (∑' n : ℕ, ((D (n + 1) : ℕ) : ℝ)⁻¹)
      = (z2 : ℝ) + (D N : ℝ) * (∑' k, ((D (N + k + 1) : ℕ) : ℝ)⁻¹) := by
    rw [← hsplit, mul_add, hz2]
    congr 1
    congr 1
    apply tsum_congr
    intro k
    rw [add_comm k N]
  rw [hq] at hz1
  rw [htotal] at hz1
  have h1 : z2 < z1 := by
    have : (z2 : ℝ) < z1 := by rw [← hz1]; linarith [htail_pos]
    exact_mod_cast this
  have h2 : z1 < z2 + 1 := by
    have : (z1 : ℝ) < z2 + 1 := by rw [← hz1]; push_cast; linarith [htail_lt]
    exact_mod_cast this
  omega

end Erdos270

#print axioms Erdos270.erdos_270
#print axioms Erdos270.erdos_270.variants.every_value
#print axioms Erdos270.erdos_270.variants.linear
