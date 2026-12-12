import FourierPinching

/-! The real seven-point reconstruction and power estimates that rule out a
strict Lovász improvement in the stationary Fourier-moment problem. -/
namespace SevenCycle.SevenPointBarrier

open Real Finset

noncomputable def c : ℝ := Real.cos (Real.pi/7)
noncomputable def kappa : ℝ := 1 + 1/c
noncomputable def outer : ℝ := (7-5*kappa)/2

theorem cosine_control : 3/4 < c ∧ c ≤ 1 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi
    (x := Real.pi/7) (y := Real.pi/6) (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at h
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · unfold c
    nlinarith [Real.sqrt_nonneg 3]
  · exact Real.cos_le_one _

theorem multiplier_bounds : 0 < kappa ∧ |outer| < kappa := by
  obtain ⟨hc,hc'⟩ := cosine_control
  have hp : 0 < c := by linarith
  have h1 : 1 ≤ 1/c := (le_div_iff₀ hp).2 (by linarith)
  have h2 : 1/c < 4/3 := (div_lt_iff₀ hp).2 (by linarith)
  unfold outer kappa
  exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem far_cosine : Real.cos (6*Real.pi/7) = -c := by
  rw [show 6*Real.pi/7 = Real.pi - Real.pi/7 by ring, Real.cos_pi_sub]
  rfl

/-- For a first harmonic, the two remote samples add to 2(a-c b).
The other five samples have the same coefficient in the reconstruction. -/
theorem reproduce (a b total far : ℝ) (hav : total = 7*a) (hfar : far = 2*(a-c*b)) :
    kappa*(total-far)+outer*far = 7*(a+b) := by
  have hp : 0 < c := by linarith [cosine_control.1]
  rw [hav,hfar]
  unfold outer kappa
  field_simp
  ring

/-- The absolute sum has a positive extra charge for the two remote samples. -/
theorem evaluation (a b total far nearMass farMass : ℝ)
    (hav : total = 7*a) (hfar : far = 2*(a-c*b))
    (near_bound : |total-far| ≤ nearMass) (far_bound : |far| ≤ farMass) :
    7*|a+b| + (kappa-|outer|)*farMass ≤ kappa*(nearMass+farMass) := by
  have kp := multiplier_bounds.1
  have h : |7*(a+b)| ≤ kappa*nearMass + |outer| * farMass := by
    rw [← reproduce a b total far hav hfar]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos kp]
    exact add_le_add (mul_le_mul_of_nonneg_left near_bound kp.le)
      (mul_le_mul_of_nonneg_left far_bound (abs_nonneg _))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 7)] at h
  linarith

/-- Eigenvalue comparison for converting the fractional spectral average into
the average of the matrix absolute values. -/
theorem spectral_conversion (x h s : ℝ) (hx : 0 ≤ x) (hxh : x ≤ h)
    (hs : 0 < s) (hs' : s < 1) : x ≤ h^(1-s) * x^s := by
  have he : x^(1-s)*x^s = x := by
    rw [← Real.rpow_add' hx (by linarith : 1-s+s ≠ 0), sub_add_cancel, Real.rpow_one]
  calc
    x = x^(1-s)*x^s := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxh (by linarith))
      (Real.rpow_nonneg hx _)

/-- Eliminating the peak-to-mean norm ratio uses both the average and
the seven-point reconstruction. The peak is normalized by ||A||. -/
theorem peak_elimination (h r s : ℝ) (hh : 0 < h) (hr : 0 < r)
    (hs : 0 < s) (hs' : s < 1)
    (mean : 1 ≤ h^(1-s)*r) (peak : h ≤ kappa*(h^(1-s)*r)) :
    1 ≤ kappa^(1-s)*r := by
  have hk := multiplier_bounds.1
  rcases le_total h kappa with lo | hi
  · exact mean.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hh.le lo
      (by linarith)) hr.le)
  · have crit : h^s ≤ kappa*r := by
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hh (1-s))).mp
      rw [← Real.rpow_add hh, sub_add_cancel, Real.rpow_one]
      calc
        _ ≤ _ := peak
        _ = _ := by ring
    have comp := (Real.rpow_le_rpow hk.le hi hs.le).trans crit
    rw [Real.rpow_one_sub' hk.le (by linarith : 1-s ≠ 0), div_mul_eq_mul_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hk s)).2 (by linarith)

/-- The lower bound on the certificate is the exact seven-cycle threshold. -/
theorem rate_barrier (r s : ℝ) (hr : 0 < r) (hs' : s < 1)
    (h : 1 ≤ kappa^(1-s)*r) :
    7*c/(1+c) ≤ 7*r^(1/(1-s)) := by
  have hc : 0 < c := by linarith [cosine_control.1]
  have hk := multiplier_bounds.1
  have e : 7*c/(1+c) = 7/kappa := by
    unfold kappa
    field_simp
    ring
  rw [e, div_le_iff₀ hk]
  have hgap : 0 < 1-s := by linarith
  have hpow := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) h
    (by positivity : 0 ≤ 1/(1-s))
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hk.le _) hr.le,
      ← Real.rpow_mul hk.le, show (1-s)*(1/(1-s))=1 by field_simp, Real.rpow_one] at hpow
  linarith

theorem no_strict_gain (h r s : ℝ) (hh : 0 < h) (hr : 0 < r)
    (hs : 0 < s) (hs' : s < 1)
    (mean : 1 ≤ h^(1-s)*r) (peak : h ≤ kappa*(h^(1-s)*r)) :
    7*c/(1+c) ≤ 7*r^(1/(1-s)) :=
  rate_barrier r s hr hs' (peak_elimination h r s hh hr hs hs' mean peak)

/-- A rational bound suffices for the small-mean branch. -/
theorem peak_floor (q : ℝ) (h : 1 ≤ kappa*q) : 473/1000 ≤ q := by
  have hc : 0 < c := by linarith [cosine_control.1]
  have hpi : Real.pi / 7 ≤ 9/20 := by linarith [Real.pi_lt_d2]
  have he : 719/800 ≤ c := by
    unfold c
    apply le_trans _ (Real.one_sub_sq_div_two_le_cos (x := Real.pi/7))
    nlinarith [sq_le_sq₀ (by positivity : (0:ℝ) ≤ Real.pi/7)
      (by norm_num : (0:ℝ) ≤ 9/20) |>.mpr hpi]
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ kappa*q)
    multiplier_bounds.1
  unfold kappa at h
  have hh := mul_le_mul_of_nonneg_left h hc.le
  field_simp at hh
  by_contra! lo
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr lo.le)]

/-- Scalar inequality on the full signed spectrum of a Hermitian contraction. -/
theorem cubic_minorant (x t s : ℝ) (hx : |x| ≤ 1)
    (ht : 23/50 ≤ t) (ht' : t ≤ 1/2) (hs : 1/2 ≤ s) (hs' : s < 1) :
    x + (4/3)*(1-s)*x*(1-x)*(1+x-3*t) ≤ |x|^s := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp]
    have p := SevenCycle.FourierPinching.power_minorant x s hp (by linarith) hs'
    have h : 0 ≤ (1-s)*x*(1-x)*(1-4/3*(1+x-3*t)) := by
      have : 0 ≤ 1-x := by linarith
      have : 0 ≤ 1-4/3*(1+x-3*t) := by linarith
      have : 0 ≤ 1-s := by linarith
      positivity
    linarith only [p,h]
  · have h : -x ≤ |x|^s := by
      have e := spectral_conversion |x| 1 s (abs_nonneg _) hx (by linarith) hs'
      rw [Real.one_rpow, one_mul] at e
      simpa only [abs_of_nonpos hn] using e
    have k : 4/3*(1-s)*(-x)*(1-x)*(3*t-1-x) ≤ 2*(-x) := by
      calc
        _ ≤ 4/3*(1-s)*(-x)*(1-x)*(3/2) := by
          have : 0 ≤ -x := by linarith
          have : 0 ≤ 1-x := by linarith
          have : 0 ≤ 1-s := by linarith
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 4/3*(1/2)*(-x)*2*(3/2) := by
          have : 0 ≤ -x := by linarith
          have : 0 ≤ 1-x := by linarith
          have : 0 ≤ 1-s := by linarith
          gcongr <;> linarith
        _ = _ := by ring
    linarith only [h,k]

/-- After testing on a top eigenvector, the zero third centered moment
makes the second moment cancel. -/
theorem moment_cancellation (q t s m₂ m₃ : ℝ) (hs : s < 1)
    (cubic : m₃ ≤ 3*t*m₂-2*t^3)
    (lower : t+4/3*(1-s)*((1-3*t)*t + 3*t*m₂ - m₃) ≤ q) :
    t*(1+(1-s)*(4/3*(1-t)*(1-2*t))) ≤ q := by
  have h := mul_le_mul_of_nonneg_left cubic (by linarith : 0 ≤ 4/3*(1-s))
  linarith only [h,lower]

theorem middle_floor (t : ℝ) (ht : 23/50 ≤ t) (ht' : t ≤ 1/2) :
    17/5 ≤ 7*t*(1+4/3*(1-t)*(1-2*t)) := by
  have h : 23/50*(27/50) ≤ t*(1-t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 27/50-t by linarith)]
  linarith only [ht, mul_le_mul_of_nonneg_right h (show 0 ≤ 1-2*t by linarith)]

/-- Quantitative separation for all Li exponents. The input q is the norm
of the mean fractional absolute power, with peak norm one. -/
theorem li_floor (q t s : ℝ) (ht : 0 < t) (hs : 1/2 ≤ s) (hs' : s < 1)
    (mean : t ≤ q) (peak : 1 ≤ kappa*q)
    (middle : 23/50 ≤ t → t ≤ 1/2 →
      t*(1+(1-s)*(4/3*(1-t)*(1-2*t))) ≤ q) :
    17/5 ≤ 7*t*(q/t)^(1/(1-s)) := by
  have hq := peak_floor q peak
  have one : 1 ≤ q/t := (le_div_iff₀ ht).mpr (by linarith)
  have e : 0 < 1-s := by linarith
  have two : 2 ≤ 1/(1-s) := (le_div_iff₀ e).mpr (by linarith)
  have hp : 1 ≤ 1/(1-s) := by linarith
  rcases le_total t (23/50) with small | big
  · have pow := Real.rpow_le_rpow_of_exponent_le one two
    rw [Real.rpow_two] at pow
    apply le_trans _ (mul_le_mul_of_nonneg_left pow (show 0 ≤ 7*t by positivity))
    field_simp
    nlinarith [sq_nonneg (q-473/1000)]
  rcases le_total t (1/2) with mid | large
  · let b := 4/3*(1-t)*(1-2*t)
    have hb : 0 ≤ b := by
      have : 0 ≤ 1-t := by linarith
      have : 0 ≤ 1-2*t := by linarith
      unfold b
      positivity
    have lo : 1+(1-s)*b ≤ q/t := (le_div_iff₀ ht).mpr (by
      rw [mul_comm]; exact middle big mid)
    have hpos : 0 ≤ (1-s)*b := by positivity
    have bern := one_add_mul_self_le_rpow_one_add (s := (1-s)*b) (by linarith) hp
    rw [show 1/(1-s)*((1-s)*b)=b by field_simp] at bern
    exact (middle_floor t big mid).trans (mul_le_mul_of_nonneg_left
      (bern.trans (Real.rpow_le_rpow (by linarith) lo (by linarith))) (by positivity))
  · have pow := Real.rpow_le_rpow_of_exponent_le one hp
    rw [Real.rpow_one] at pow
    have hh := mul_le_mul_of_nonneg_left (one.trans pow) (show 0 ≤ 7*t by positivity)
    linarith only [large,hh]

#print axioms SevenCycle.SevenPointBarrier.peak_floor
#print axioms SevenCycle.SevenPointBarrier.cubic_minorant
#print axioms SevenCycle.SevenPointBarrier.moment_cancellation
#print axioms SevenCycle.SevenPointBarrier.middle_floor
#print axioms SevenCycle.SevenPointBarrier.li_floor

#print axioms SevenCycle.SevenPointBarrier.cosine_control
#print axioms SevenCycle.SevenPointBarrier.multiplier_bounds
#print axioms SevenCycle.SevenPointBarrier.far_cosine
#print axioms SevenCycle.SevenPointBarrier.reproduce
#print axioms SevenCycle.SevenPointBarrier.evaluation
#print axioms SevenCycle.SevenPointBarrier.spectral_conversion
#print axioms SevenCycle.SevenPointBarrier.peak_elimination
#print axioms SevenCycle.SevenPointBarrier.rate_barrier
#print axioms SevenCycle.SevenPointBarrier.no_strict_gain

end SevenCycle.SevenPointBarrier
