import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

open scoped BigOperators

/-- The finite-p pointwise certificate, including the facility at either report. -/
theorem dual_certificate_finite_p (C s t : ℝ)
    (hC : 1 < C) (hφ : C ≤ (1 + Real.sqrt 5) / 2)
    (hs : 1 ≤ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let b := (C - 1) / 2
    let g := if s = 1 ∧ t = 1 then 1 else s * (s ^ 2 + t ^ 2 - 2) / (s ^ 2 - t ^ 2)
    1 + b + b * g ≤ max s (C * (s + t) / 2) := by
  intro b g
  dsimp only [g]
  by_cases hs_eq : s = 1
  · subst s
    by_cases ht_eq : t = 1
    · subst t
      rw [if_pos ⟨rfl, rfl⟩]
      refine le_trans ?_ (le_max_right _ _)
      dsimp [b]
      ring_nf
      exact le_rfl
    · rw [if_neg (fun h => ht_eq h.2)]
      have hden : 0 < 1 ^ 2 - t ^ 2 := by
        calc
          0 < (1 - t) * (1 + t) :=
            mul_pos (sub_pos.mpr (lt_of_le_of_ne ht₁ ht_eq)) (by positivity)
          _ = 1 ^ 2 - t ^ 2 := by ring
      have hfrac : 1 * (1 ^ 2 + t ^ 2 - 2) / (1 ^ 2 - t ^ 2) = -1 := by
        apply (div_eq_iff (ne_of_gt hden)).mpr
        ring
      rw [hfrac]
      refine le_trans ?_ (le_max_left _ _)
      ring_nf
      exact le_rfl
  · rw [if_neg (fun h => hs_eq h.1)]
    have hs_lt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs_eq)
    have hs₀ : 0 < s := by linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hCb : C = 1 + 2 * b := by dsimp [b]; ring
    have hC₀ : 0 < C := by linarith
    have hC₂ : C < 2 := by
      have hroot : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      linarith
    have hquad : 0 ≤ 1 + C - C ^ 2 := by
      have hproduct := mul_nonneg (sub_nonneg.mpr hφ)
        (show 0 ≤ (1 + Real.sqrt 5) / 2 + C - 1 by
          linarith [Real.sqrt_nonneg 5])
      nlinarith only [hproduct, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    -- The switch occurs at q = ((1 - 2b) / (1 + 2b)) * s.
    let r := (2 - C) / C
    let q := r * s
    have hq₀ : 0 ≤ q := mul_nonneg (div_nonneg (by linarith) hC₀.le) hs₀.le
    have hr : b * (3 + r ^ 2) ≤ 1 - r ^ 2 := by
      have hid : 1 - r ^ 2 - b * (3 + r ^ 2) =
          2 * (C - 1) * (1 + C - C ^ 2) / C ^ 2 := by
        dsimp [r, b]
        field_simp [ne_of_gt hC₀]
        ring
      have hnonneg : 0 ≤ 2 * (C - 1) * (1 + C - C ^ 2) / C ^ 2 :=
        div_nonneg (mul_nonneg (by positivity) hquad) (sq_nonneg C)
      rw [← hid] at hnonneg
      exact sub_nonneg.mp hnonneg
    have hswitch : C * (s + q) / 2 = s := by
      dsimp [q, r]
      field_simp [ne_of_gt hC₀]
      ring
    let f (x : ℝ) := s * (s ^ 2 + x ^ 2 - 2) / (s ^ 2 - x ^ 2)
    change 1 + b + b * f t ≤ _
    have hden (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : 0 < s ^ 2 - x ^ 2 := by
      calc
        0 < (s - x) * (s + x) := mul_pos (by linarith) (by linarith)
        _ = s ^ 2 - x ^ 2 := by ring
    have low (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hxq : x ≤ q) :
        1 + b + b * f x ≤ s := by
      have hxsq : x ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hx₀ hxq 2
      have hssq : s ≤ s ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hs₀.le]
      have hratio : b * (s ^ 2 + 2 * s + x ^ 2) ≤ s ^ 2 - x ^ 2 := by
        calc
          b * (s ^ 2 + 2 * s + x ^ 2) ≤ b * ((3 + r ^ 2) * s ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hb
            dsimp only [q] at hxsq
            nlinarith only [hxsq, hssq]
          _ = (b * (3 + r ^ 2)) * s ^ 2 := by ring
          _ ≤ (1 - r ^ 2) * s ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg s)
          _ ≤ s ^ 2 - x ^ 2 := by
            dsimp only [q] at hxsq
            nlinarith only [hxsq]
      have hidentity : 1 + b + b * f x =
          1 + (s - 1) * (b * (s ^ 2 + 2 * s + x ^ 2) / (s ^ 2 - x ^ 2)) := by
        dsimp [f]
        field_simp [ne_of_gt (hden x hx₀ hx₁)]
        ring
      rw [hidentity]
      have hdiv := (div_le_iff₀ (hden x hx₀ hx₁)).mpr
        (show b * (s ^ 2 + 2 * s + x ^ 2) ≤ 1 * (s ^ 2 - x ^ 2) by rwa [one_mul])
      linarith only [mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr hs)]
    rcases le_total t q with htq | hqt
    · exact (low t ht₀ ht₁ htq).trans (le_max_left _ _)
    · have hq₁ : q ≤ 1 := hqt.trans ht₁
      let K (x : ℝ) := b * (2 * s * (1 + x)) / (s ^ 2 - x ^ 2)
      -- Compare the slack with an affine function that agrees at q and at 1.
      have hslack (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
          C * (s + x) / 2 - (1 + b + b * f x) =
            (s - 1) / 2 + (1 - x) * (K x - C / 2) := by
        dsimp [f, K]
        rw [hCb]
        field_simp [ne_of_gt (hden x hx₀ hx₁)]
        ring
      have hK : K q ≤ K t := by
        calc
          K q ≤ b * (2 * s * (1 + t)) / (s ^ 2 - q ^ 2) := by
            apply div_le_div_of_nonneg_right _ (hden q hq₀ hq₁).le
            gcongr
          _ ≤ K t := by
            apply div_le_div_of_nonneg_left (by positivity) (hden t ht₀ ht₁)
            exact sub_le_sub_left (pow_le_pow_left₀ hq₀ hqt 2) _
      have hbase : 0 ≤ (s - 1) / 2 + (1 - q) * (K q - C / 2) := by
        rw [← hslack q hq₀ hq₁, hswitch]
        exact sub_nonneg.mpr (low q hq₀ hq₁ le_rfl)
      have haffine : 0 ≤ (s - 1) / 2 + (1 - t) * (K q - C / 2) := by
        by_cases hk : 0 ≤ K q - C / 2
        · exact add_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr ht₁) hk)
        · exact hbase.trans (add_le_add le_rfl
            (mul_le_mul_of_nonpos_right (sub_le_sub_left hqt 1) (le_of_not_ge hk)))
      refine (sub_nonneg.mp ?_).trans (le_max_right _ _)
      rw [hslack t ht₀ ht₁]
      exact haffine.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hK _) (sub_nonneg.mpr ht₁)))

/-- The maximum-cost pointwise certificate with the prescribed value at `u = 2, v = 0`. -/
theorem dual_certificate_infty (u v : ℝ)
    (hu : 1 ≤ u) (hv : |u - 2| ≤ v) (hvu : v ≤ u) :
    let g := if v = 0 then 1 else (u + v) * (u ^ 2 + v ^ 2 - 4) / (4 * u * v)
    Real.sqrt 2 ≤ u - g / 2 := by
  intro g
  dsimp only [g]
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  by_cases hv_eq : v = 0
  · subst v
    have hu_eq : u = 2 :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hv (abs_nonneg _)))
    subst u
    have hroot : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr (by norm_num)
    rw [if_pos rfl]
    linarith only [hroot]
  · rw [if_neg hv_eq]
    have hu₀ : 0 < u := by linarith
    have hv₀ : 0 < v := lt_of_le_of_ne ((abs_nonneg _).trans hv) (Ne.symm hv_eq)
    have hfactor : 0 ≤ v ^ 2 + 2 * u * v - u ^ 2 + 4 := by
      calc
        0 ≤ (v - (u - 2)) * (v + 3 * u - 2) + 2 * (u - 2) ^ 2 := by
          exact add_nonneg (mul_nonneg
            (sub_nonneg.mpr ((le_abs_self _).trans hv)) (by linarith)) (by positivity)
        _ = v ^ 2 + 2 * u * v - u ^ 2 + 4 := by ring
    have hg : (u + v) * (u ^ 2 + v ^ 2 - 4) / (4 * u * v) ≤ u - 2 / u := by
      apply (div_le_iff₀ (show 0 < 4 * u * v by positivity)).mpr
      have hid : (u - 2 / u) * (4 * u * v) = 4 * v * (u ^ 2 - 2) := by
        field_simp [ne_of_gt hu₀]
      rw [hid]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hvu) hfactor]
    have hroot : Real.sqrt 2 - u / 2 ≤ 1 / u := by
      apply (le_div_iff₀ hu₀).mpr
      nlinarith only [hsq, sq_nonneg (u - Real.sqrt 2)]
    calc
      Real.sqrt 2 ≤ u / 2 + 1 / u := by linarith only [hroot]
      _ = u - (u - 2 / u) / 2 := by ring
      _ ≤ u - ((u + v) * (u ^ 2 + v ^ 2 - 4) / (4 * u * v)) / 2 :=
        sub_le_sub_left (div_le_div_of_nonneg_right hg (by norm_num)) u

/-- Jensen's upper bound in the CRD ratio, using the tangent to square root at 2. -/
theorem crd_l2_upper_bound (n : ℕ) (hn : 1 ≤ n) (V : ℝ) (hV : 0 < V)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i ^ 2 = (n : ℝ) * V) :
    1 / 2 + (1 / (2 * (n : ℝ))) * (∑ i, Real.sqrt (1 + d i ^ 2 / V)) ≤
      (1 + Real.sqrt 2) / 2 := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpoint (i : Fin n) :
      2 * Real.sqrt 2 * Real.sqrt (1 + d i ^ 2 / V) ≤ 3 + d i ^ 2 / V := by
    have hx : 0 ≤ 1 + d i ^ 2 / V :=
      add_nonneg zero_le_one (div_nonneg (pow_nonneg (hd i) _) hV.le)
    nlinarith only [hsq, Real.sq_sqrt hx,
      sq_nonneg (Real.sqrt (1 + d i ^ 2 / V) - Real.sqrt 2)]
  have hscaled := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, hsum,
    mul_div_cancel_right₀ _ (ne_of_gt hV)] at hscaled
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hscaled
  have htotal : (∑ i, Real.sqrt (1 + d i ^ 2 / V)) ≤ (n : ℝ) * Real.sqrt 2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * Real.sqrt 2 by positivity)
    calc
      2 * Real.sqrt 2 * (∑ i, Real.sqrt (1 + d i ^ 2 / V)) ≤ 4 * (n : ℝ) := by
        linarith only [hscaled]
      _ = 2 * (Real.sqrt 2) ^ 2 * (n : ℝ) := by rw [hsq]; ring
      _ = 2 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt 2) := by ring
  calc
    _ ≤ 1 / 2 + (1 / (2 * (n : ℝ))) * ((n : ℝ) * Real.sqrt 2) := by gcongr
    _ = (1 + Real.sqrt 2) / 2 := by field_simp [ne_of_gt hn₀]

/-- The equalized three-agent hybrid envelopes improve strictly on the CRD constant. -/
theorem hybrid_three_agent_beats_A :
    let A := (1 + Real.sqrt 2) / 2
    let δ : ℝ := 1 / 49152
    let w : ℝ := 1 / 16385
    max ((1 - w) * A + w * (7 / 6)) ((1 - w) * (A - δ) + w * (3 / 2)) <
      A - 1 / 491550 := by
  intro A δ w
  have hroot : 7 / 5 < Real.sqrt 2 := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 7 / 5 + Real.sqrt 2 by positivity)
    nlinarith only [hprod, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hA : 6 / 5 < A := by dsimp [A]; linarith
  have heq : (1 - w) * (A - δ) + w * (3 / 2) = (1 - w) * A + w * (7 / 6) := by
    dsimp [δ, w]
    ring
  rw [heq, max_self]
  dsimp [w]
  linarith only [hA]

namespace Facility

/-- The outward derivative at fixed s lies below its chord in z = t². -/
theorem outward_chord (s z : ℝ) (hs : 1 < s) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    s * (s^2 + z - 2) / (s^2 - z) ≤ (1-z)*(s - 2/s) + z*s := by
  have hs0 : 0 < s := by linarith
  have hs2 : 1 < s^2 := by nlinarith [sq_nonneg (s-1)]
  have hd : 0 < s^2-z := by linarith
  have hid : (1-z)*(s - 2/s) + z*s - s*(s^2+z-2)/(s^2-z)
      = 2*z*(1-z)/(s*(s^2-z)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg (by positivity [sub_nonneg.mpr hz']) (by positivity)

/-- The rank-one certificate for all radii s using a tangent at u. -/
theorem perpendicular_slack (s u : ℝ) (hs : 0 < s) :
    s - (u^2/(u^2+2))*(s-2/s) - 4*u/(u^2+2)
      = 2*(s-u)^2 / (s*(u^2+2)) := by
  have h : 0 < u^2+2 := by positivity
  field_simp
  ring

theorem midpoint_slack (s b : ℝ) (hs : 1 ≤ s) (h : b ≤ 1/3) :
    1+b ≤ s-b*(s-2/s) := by
  have hs0 : 0 < s := by linarith
  have hprod : 0 ≤ (s-1)*((1-b)*s-2*b) := by
    have hmul := mul_nonneg (show 0 ≤ 1-b by linarith) (sub_nonneg.mpr hs)
    exact mul_nonneg (sub_nonneg.mpr hs) (by nlinarith)
  have hid : s - b*(s-2/s) - (1+b) = (s-1)*((1-b)*s-2*b)/s := by
    field_simp
    ring
  exact sub_nonneg.mp (hid ▸ div_nonneg hprod hs0.le)

theorem endpoint_slack (s D b : ℝ) (hs : 1 ≤ s) (hb : b ≤ D/2) :
    D-b ≤ D*(s+1)/2 - b*s := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hb)]

/-- Complementary slackness on the endpoint and the sphere. -/
theorem mixed_balance (u : ℝ) (hu : 1 ≤ u) (hu2 : u^2 ≤ 2) :
    let w := (2-u^2)/(u+2-u^2)
    0 ≤ w ∧ w ≤ 1 ∧ w + (1-w)*(u-2/u) = 0 := by
  dsimp
  have hp : 0 < u+2-u^2 := by linarith
  have hu0 : 0 < u := by linarith
  refine ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  field_simp
  ring

private theorem increasing {f df : ℝ → ℝ} {u : ℝ}
    (der : ∀ x ∈ Set.Icc 0 u, HasDerivAt f (df x) x)
    (pos : ∀ x ∈ Set.Icc 0 u, 0 ≤ df x) : MonotoneOn f (Set.Icc 0 u) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt)
  exact fun x hx => pos x (interior_subset hx)

/-- A decreasing second derivative yields the exact quadratic interpolation used
at each fixed value of the elliptic coordinate s. -/
theorem scaled_chord {f df ddf : ℝ → ℝ} {u t : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : ∀ x ∈ Set.Icc 0 u, HasDerivAt f (df x) x)
    (h₂ : ∀ x ∈ Set.Icc 0 u, HasDerivAt df (ddf x) x)
    (h₀ : df 0 = 0) (anti : AntitoneOn ddf (Set.Icc 0 u)) :
    (1-t^2)*f 0 + t^2*f u ≤ f (t*u) := by
  have tx {x : ℝ} (hx : x ∈ Set.Icc 0 u) : t*x ∈ Set.Icc 0 u :=
    ⟨mul_nonneg ht hx.1, (mul_le_of_le_one_left hx.1 ht').trans hx.2⟩
  have dx (x : ℝ) : HasDerivAt (fun y : ℝ => t*y) t x := by
    simpa using (hasDerivAt_id x).const_mul t
  let g := fun x => f (t*x) - t^2*f x
  let dg := fun x => t*df (t*x) - t^2*df x
  have gd (x : ℝ) (hx : x ∈ Set.Icc 0 u) : HasDerivAt g (dg x) x := by
    convert! (((h₁ (t*x) (tx hx)).comp x (dx x)).sub
      ((h₁ x hx).const_mul (t^2))) using 1
    dsimp [dg]
    ring
  have gdd (x : ℝ) (hx : x ∈ Set.Icc 0 u) :
      HasDerivAt dg (t^2*(ddf (t*x)-ddf x)) x := by
    convert! ((((h₂ (t*x) (tx hx)).comp x (dx x)).const_mul t).sub
      ((h₂ x hx).const_mul (t^2))) using 1
    ring
  have zd : dg 0 = 0 := by simp [dg, h₀]
  have zmem : (0 : ℝ) ∈ Set.Icc 0 u := ⟨le_rfl, hu⟩
  have dgmono := increasing gdd (fun x hx => mul_nonneg (sq_nonneg t)
    (sub_nonneg.mpr (anti (tx hx) hx (mul_le_of_le_one_left hx.1 ht'))))
  have gmono := increasing gd (fun x hx => zd ▸ dgmono zmem hx hx.1)
  have hh := gmono zmem (show u ∈ Set.Icc 0 u from ⟨hu, le_rfl⟩) hu
  simp only [g, mul_zero] at hh
  linarith

private noncomputable def S (p x : ℝ) := ((1+x)^p + (1-x)^p)/2
private noncomputable def Q (p x : ℝ) := ((1+x)^(p-1) - (1-x)^(p-1))/2
noncomputable def H (p x : ℝ) := (S p x)^(1/p)
private noncomputable def H₁ (p x : ℝ) := (S p x)^(1/p-1) * Q p x
private noncomputable def H₂ (p x : ℝ) := (p-1) * (S p x)^(1/p-2) * (1-x^2)^(p-2)

private theorem sder (p x : ℝ) (ha : 0 < 1+x) (hb : 0 < 1-x) :
    HasDerivAt (S p) (p * Q p x) x := by
  have a := ((hasDerivAt_id x).const_add 1).rpow_const (p := p) (Or.inl ha.ne')
  have b := ((hasDerivAt_id x).const_sub 1).rpow_const (p := p) (Or.inl hb.ne')
  convert! (a.add b).div_const 2 using 1
  dsimp [Q]
  ring

private theorem qder (p x : ℝ) (ha : 0 < 1+x) (hb : 0 < 1-x) :
    HasDerivAt (Q p) ((p-1) * (((1+x)^(p-2) + (1-x)^(p-2))/2)) x := by
  have a := ((hasDerivAt_id x).const_add 1).rpow_const (p := p-1) (Or.inl ha.ne')
  have b := ((hasDerivAt_id x).const_sub 1).rpow_const (p := p-1) (Or.inl hb.ne')
  convert! (a.sub b).div_const 2 using 1
  simp only [id_eq]
  ring_nf

private theorem spos (p x : ℝ) (ha : 0 < 1+x) (hb : 0 < 1-x) : 0 < S p x := by
  dsimp [S]
  positivity

private theorem hder (p x : ℝ) (hp : 2 ≤ p) (ha : 0 < 1+x) (hb : 0 < 1-x) :
    HasDerivAt (H p) (H₁ p x) x := by
  have d := (sder p x ha hb).rpow_const (p := 1/p) (Or.inl (spos p x ha hb).ne')
  convert! d using 1
  dsimp [H₁]
  field_simp

private theorem nextpow (a e : ℝ) (ha : 0 < a) : a^e = a^(e-1)*a := by
  simpa using Real.rpow_add ha (e-1) 1

private theorem hder₂ (p x : ℝ) (hp : 2 ≤ p) (ha : 0 < 1+x) (hb : 0 < 1-x) :
    HasDerivAt (H₁ p) (H₂ p x) x := by
  have hS := spos p x ha hb
  have d := ((sder p x ha hb).rpow_const (p := 1/p-1) (Or.inl hS.ne')).mul
    (qder p x ha hb)
  convert! d using 1
  rw [show 1/p-1-1 = 1/p-2 by ring, nextpow (S p x) (1/p-1) hS,
    show 1/p-1-1 = 1/p-2 by ring]
  have hbasic : S p x * (((1+x)^(p-2)+(1-x)^(p-2))/2) - (Q p x)^2 =
      (1-x^2)^(p-2) := by
    dsimp [S, Q]
    rw [show 1-x^2 = (1+x)*(1-x) by ring, Real.mul_rpow ha.le hb.le,
      nextpow (1+x) p ha, nextpow (1-x) p hb,
      nextpow (1+x) (p-1) ha, nextpow (1-x) (p-1) hb,
      show p-1-1 = p-2 by ring]
    ring
  dsimp [H₂]
  rw [← hbasic]
  field_simp
  ring

/-- The actual real-exponent power-mean inequality, without a calculus premise. -/
theorem power_mean_chord (p u t : ℝ) (hp : 2 ≤ p) (hu : 0 ≤ u) (hu' : u < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t^2)*H p 0 + t^2*H p u ≤ H p (t*u) := by
  have pos {x : ℝ} (hx : x ∈ Set.Icc 0 u) : 0 < 1+x ∧ 0 < 1-x := by
    obtain ⟨h1,h2⟩ := hx
    constructor <;> linarith
  have sd (x : ℝ) (hx : x ∈ Set.Icc 0 u) := sder p x (pos hx).1 (pos hx).2
  have smono := increasing sd (by
    intro x hx
    apply mul_nonneg (by linarith)
    apply div_nonneg _ (by norm_num)
    exact sub_nonneg.mpr (Real.rpow_le_rpow (pos hx).2.le (by linarith [hx.1]) (by linarith)))
  apply scaled_chord hu ht ht' (fun x hx => hder p x hp (pos hx).1 (pos hx).2)
    (fun x hx => hder₂ p x hp (pos hx).1 (pos hx).2)
  · simp [H₁, Q]
  · intro x hx y hy hxy
    have nn {z : ℝ} (hz : z ∈ Set.Icc 0 u) : 0 < 1-z^2 := by
      nlinarith [mul_pos (pos hz).1 (pos hz).2]
    have hexp : 1/p-2 ≤ 0 := by
      have := (div_le_iff₀ (show 0 < p by linarith)).mpr (show 1 ≤ 2*p by linarith)
      linarith
    dsimp [H₂]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (spos p x (pos hx).1 (pos hx).2) (smono hx hy hxy) hexp)
        (by linarith)
    · exact Real.rpow_le_rpow (nn hy).le (by nlinarith [sq_le_sq' (by linarith [hx.1,hy.1]) hxy]) (by linarith)
    · exact Real.rpow_nonneg (nn hy).le _
    · exact mul_nonneg (by linarith) (Real.rpow_nonneg (spos p x (pos hx).1 (pos hx).2).le _)

/-- Pointwise dual at all nonsingular radii, from only the two endpoint checks. -/
theorem dual_from_endpoints (p s t a b : ℝ) (hp : 2 ≤ p) (hs : 1 < s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b)
    (h₀ : a + b*(s-2/s) ≤ s) (h₁ : a + b*s ≤ s*H p (1/s)) :
    a + b*(s*(s^2+t^2-2)/(s^2-t^2)) ≤ s*H p (t/s) := by
  have hs0 : 0 < s := by linarith
  have ht2 : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0 ≤ 1+t)]
  have ch := power_mean_chord p (1/s) t hp (by positivity)
    ((div_lt_one hs0).mpr hs) ht ht'
  have one : H p 0 = 1 := by simp [H, S]
  rw [one, mul_one, ← div_eq_mul_one_div] at ch
  have cg := outward_chord s (t^2) hs (sq_nonneg t) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left ch hs0.le,
    mul_le_mul_of_nonneg_left cg hb, mul_le_mul_of_nonneg_left h₀ ht2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]

/-- Quadratic majorant for the CRD square roots, with square-root variables
v, c, m. It touches at v=c and v=m. -/
theorem sqrt_majorant (v c m : ℝ) (hv : 0 ≤ v) (hc : 0 < c) (hm : v ≤ m) :
    v ≤ c + (v^2-c^2)/(2*c) - (v^2-c^2)^2/(2*c*(m+c)^2) := by
  have hm0 : 0 < m+c := by linarith
  have identity : c + (v^2-c^2)/(2*c) - (v^2-c^2)^2/(2*c*(m+c)^2) - v
      = (v-c)^2*(m-v)*(m+v+2*c)/(2*c*(m+c)^2) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [identity]
  exact div_nonneg (by positivity [sub_nonneg.mpr hm, show 0 ≤ m+v+2*c by linarith]) (by positivity)

/-- The finite-report star LP dual minorant for every output distance. -/
theorem star_tangent (r : ℝ) (hr : 0 ≤ r) :
    5+r ≤ Real.sqrt 30 * Real.sqrt (1+r^2/5) := by
  have hrad : 0 ≤ 1+r^2/5 := by positivity
  have hprod : (Real.sqrt 30 * Real.sqrt (1+r^2/5))^2 = 30*(1+r^2/5) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 30), Real.sq_sqrt hrad]
  nlinarith [sq_nonneg (r-1), mul_nonneg (Real.sqrt_nonneg 30) (Real.sqrt_nonneg (1+r^2/5))]

theorem middle_closed_form (u : ℝ) (hu : 1 ≤ u) (hm : u ≤ Real.sqrt 2) :
    let D := (u^2+4*u)/(u^2+2)
    4*u/(u^2+2) = (8*D-4+Real.sqrt (8*(2-D)*(D+1)))/9 := by
  intro D
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hd : 0 < u^2+2 := by positivity
  have hf : 0 ≤ 4*(2-u)*(1+u)/(u^2+2) := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) hd.le
  have hid : 8*(2-D)*(D+1) = (4*(2-u)*(1+u)/(u^2+2))^2 := by
    dsimp [D]
    field_simp
    ring
  rw [hid, Real.sqrt_sq hf]
  dsimp [D]
  field_simp
  ring

/-- The signed outward dual on unequal replicas becomes the polynomial
certified in rational Bernstein coordinates in certificates.py. -/
theorem replica_clear (s t a b c : ℝ) (hs : 0 < s) (hp : 0 < s-t) (hm : 0 < s+t) :
    let x := 1/s
    let z := x*t
    x*(1-z^2)*(a + b*((s^2+t^2-2)/(s-t)) + c*((s^2+t^2-2)/(s+t))) =
      a*x*(1-z^2)+(1+z^2-2*x^2)*(b*(1+z)+c*(1-z)) := by
  dsimp
  field_simp
  ring

/-- Aggregating the sum-cost tilt and sharp-minimum bounds with the
single incentive inequality gives the two-profile lower bound. -/
theorem two_profile_bound (D d O P l k ε A A' : ℝ)
    (hl : 0 < l) (hk : 0 < k) (hO : 0 < O) (hP : 0 < P)
    (htrue : D - ε*O/l ≤ A) (hsp : A ≤ A') (hlie : A' ≤ d + ε*P/k) :
    (D-d)/(O/l+P/k) ≤ ε := by
  apply (div_le_iff₀ (by positivity : 0 < O/l+P/k)).mpr
  rw [mul_div_assoc] at htrue hlie
  linarith only [htrue.trans (hsp.trans hlie)]

end Facility

#print axioms dual_certificate_finite_p
#print axioms dual_certificate_infty
#print axioms crd_l2_upper_bound
#print axioms hybrid_three_agent_beats_A
#print axioms Facility.outward_chord
#print axioms Facility.perpendicular_slack
#print axioms Facility.midpoint_slack
#print axioms Facility.endpoint_slack
#print axioms Facility.mixed_balance
#print axioms Facility.scaled_chord
#print axioms Facility.power_mean_chord
#print axioms Facility.dual_from_endpoints
#print axioms Facility.sqrt_majorant
#print axioms Facility.star_tangent
#print axioms Facility.middle_closed_form
#print axioms Facility.replica_clear
#print axioms Facility.two_profile_bound
