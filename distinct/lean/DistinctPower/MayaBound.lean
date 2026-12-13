import DistinctPower.Maya
import Mathlib

/-! Raw particle/hole extremal bounds for neutral diagrams. The comparison
only uses positivity, neutrality and the mass decomposition; there is no
shape representation or assumption about which cells have been attained. -/
noncomputable section
namespace DistinctPower.Maya
open Finset

private theorem empty_H_of_empty_P (D : Maya) (hp : D.val.P = ∅) : D.val.H = ∅ := by
  have h := D.property
  rw [MayaDiagram.charge_eq,hp,Finset.card_empty,Nat.cast_zero] at h
  exact Finset.card_eq_zero.mp (by omega)

private theorem nonneg_depth_sum (D : Maya) : 0 ≤ ∑ h ∈ D.val.H, -h :=
  Finset.sum_nonneg (fun h hh => neg_nonneg.mpr (D.val.nonpos h hh))

private theorem nonneg_square (D : Maya) : 0 ≤ powerMoment D.val.H 2 :=
  Finset.sum_nonneg (fun h _ => sq_nonneg h)

/-- A horizontal particle cap bounds the signed second moment. When the
particle set is empty, the cap itself need not be nonnegative. -/
theorem second_le_cap_mul_mass (D : Maya) (x : ℤ) (hcap : ∀ p ∈ D.val.P, p ≤ x) :
    D.val.moment 2 ≤ x*D.mass := by
  by_cases he : D.val.P = ∅
  · have hh := empty_H_of_empty_P D he
    simp [mass,MayaDiagram.moment,signedMoment,powerMoment,he,hh]
  obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hx : 0 ≤ x := (D.val.positive z hz).le.trans (hcap z hz)
  have hp : powerMoment D.val.P 2 ≤ ∑ p ∈ D.val.P, x*p :=
    Finset.sum_le_sum (fun p hp => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hcap p hp) (D.val.positive p hp).le)
  rw [← Finset.mul_sum] at hp
  have hU : (∑ p ∈ D.val.P, p) ≤ D.mass := by
    rw [D.mass_eq]
    exact le_add_of_nonneg_right (nonneg_depth_sum D)
  change powerMoment D.val.P 2-powerMoment D.val.H 2 ≤ _
  exact (sub_le_self _ (nonneg_square D)).trans
    (hp.trans (mul_le_mul_of_nonneg_left hU hx))

/-- For a nonempty diagram the largest positive particle supplies the cap. -/
theorem second_le_maxParticle_mul_mass (D : Maya) (hn : D.val.P.Nonempty) :
    D.val.moment 2 ≤ D.val.P.max' hn * D.mass :=
  D.second_le_cap_mul_mass _ (fun p hp => D.val.P.le_max' p hp)

/-- The sharp lower and upper envelopes for the square offset, for all masses. -/
theorem second_moment_bounds (D : Maya) :
    2*D.mass-D.mass^2 ≤ D.val.moment 2 ∧ D.val.moment 2 ≤ D.mass^2 := by
  constructor
  · by_cases he : D.val.P = ∅
    · have hh := empty_H_of_empty_P D he
      simp [mass,MayaDiagram.moment,signedMoment,powerMoment,he,hh]
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hU : z ≤ ∑ p ∈ D.val.P, p :=
      Finset.single_le_sum (fun p hp => (D.val.positive p hp).le) hz
    have hz0 := D.val.positive z hz
    have hm := D.mass_eq
    have hV : (∑ h ∈ D.val.H, -h) ≤ D.mass-1 := by omega
    have hp2 : (∑ p ∈ D.val.P, p) ≤ powerMoment D.val.P 2 :=
      Finset.sum_le_sum (fun p hp => by
        have h1 : 0 ≤ p-1 := by have := D.val.positive p hp; omega
        nlinarith only [mul_nonneg h1 (D.val.positive p hp).le])
    have hh2 : powerMoment D.val.H 2 ≤ ∑ h ∈ D.val.H, (D.mass-1)*(-h) :=
      Finset.sum_le_sum (fun h hh => by
        have ha : -h ≤ D.mass-1 := by have := D.hole_depth_lt hh; omega
        have H := mul_le_mul_of_nonneg_right ha (neg_nonneg.mpr (D.val.nonpos h hh))
        nlinarith only [H])
    rw [← Finset.mul_sum] at hh2
    have hmul := mul_le_mul_of_nonneg_left hV D.mass_nonneg
    change 2*D.mass-D.mass^2 ≤ powerMoment D.val.P 2-powerMoment D.val.H 2
    nlinarith only [hp2,hh2,hm,hmul]
  · simpa only [pow_two] using D.second_le_cap_mul_mass D.mass (fun _ hp => D.particle_le_mass hp)

private theorem cube_le_mass_sq_mul {r y : ℤ} (hy : 0 ≤ y) (h : y ≤ r) : y^3 ≤ r^2*y := by
  calc
    y^3 = y^2*y := by ring
    _ ≤ r^2*y := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hy (hy.trans h)).mpr h) hy

/-- Unlike the square offset, the cubic offset is always nonnegative. -/
theorem third_moment_bounds (D : Maya) : 0 ≤ D.val.moment 3 ∧ D.val.moment 3 ≤ D.mass^3 := by
  have form : D.val.moment 3 =
      (∑ p ∈ D.val.P, p^3) + ∑ h ∈ D.val.H, (-h)^3 := by
    change (∑ p ∈ D.val.P, p^3) - (∑ h ∈ D.val.H, h^3) = _
    have he (h : ℤ) : (-h)^3 = -(h^3) := by ring
    simp only [he,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [form]
  constructor
  · exact add_nonneg (Finset.sum_nonneg (fun p hp => pow_nonneg (D.val.positive p hp).le 3))
      (Finset.sum_nonneg (fun h hh => pow_nonneg (neg_nonneg.mpr (D.val.nonpos h hh)) 3))
  · have hp : (∑ p ∈ D.val.P, p^3) ≤ ∑ p ∈ D.val.P, D.mass^2*p :=
      Finset.sum_le_sum (fun p h => cube_le_mass_sq_mul (D.val.positive p h).le (D.particle_le_mass h))
    have hh : (∑ h ∈ D.val.H, (-h)^3) ≤ ∑ h ∈ D.val.H, D.mass^2*(-h) :=
      Finset.sum_le_sum (fun h hmem => cube_le_mass_sq_mul (neg_nonneg.mpr (D.val.nonpos h hmem))
        (D.hole_depth_lt hmem).le)
    rw [← Finset.mul_sum] at hp hh
    calc
      _ ≤ _ := add_le_add hp hh
      _ = D.mass^2*D.mass := by rw [← mul_add,← D.mass_eq]
      _ = D.mass^3 := by ring

theorem abs_third_moment_le (D : Maya) : |D.val.moment 3| ≤ D.mass^3 := by
  rw [abs_of_nonneg D.third_moment_bounds.1]
  exact D.third_moment_bounds.2

/-- Equality in the upper second-moment envelope fixes every particle and
every hole, including the otherwise invisible zero hole. -/
theorem second_eq_sq_iff_singleton (D : Maya) (hr : 0 < D.mass) :
    D.val.moment 2 = D.mass^2 ↔ D.val.P={D.mass} ∧ D.val.H={0} := by
  constructor
  · intro he
    have hmem : D.mass ∈ D.val.P := by
      by_contra hn
      have hcap (p : ℤ) (hp : p ∈ D.val.P) : p ≤ D.mass-1 := by
        have hp' := D.particle_le_mass hp
        have hne : p ≠ D.mass := by intro h; exact hn (h ▸ hp)
        omega
      have hb := D.second_le_cap_mul_mass (D.mass-1) hcap
      nlinarith only [hb,he,hr]
    have lo : D.mass ≤ ∑ p ∈ D.val.P, p :=
      Finset.single_le_sum (fun p hp => (D.val.positive p hp).le) hmem
    have hzero : (∑ h ∈ D.val.H, -h)=0 := by
      have hm := D.mass_eq
      have hh := nonneg_depth_sum D
      omega
    have only0 (h : ℤ) (hh : h∈D.val.H) : h=0 := by
      have hle : -h ≤ ∑ v ∈ D.val.H, -v :=
        Finset.single_le_sum (fun v hv => neg_nonneg.mpr (D.val.nonpos v hv)) hh
      have hnp := D.val.nonpos h hh
      omega
    have hc := D.property
    rw [MayaDiagram.charge_eq] at hc
    have hpc : 0 < D.val.P.card := Finset.card_pos.mpr ⟨D.mass,hmem⟩
    have hhc : 0 < D.val.H.card := by omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hhc
    have hz : (0:ℤ)∈D.val.H := only0 w hw ▸ hw
    have hH : D.val.H={(0:ℤ)} := by
      ext h
      rw [Finset.mem_singleton]
      exact ⟨fun hh => only0 h hh,fun hh => hh ▸ hz⟩
    have hcount : D.val.P.card=1 := by rw [hH,Finset.card_singleton] at hc; omega
    have hP : ({D.mass} : Finset ℤ) = D.val.P :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
        (by rw [hcount,Finset.card_singleton])
    exact ⟨hP.symm,hH⟩
  · rintro ⟨hP,hH⟩
    change powerMoment D.val.P 2 - powerMoment D.val.H 2 = _
    rw [hP,hH]
    simp [powerMoment]

/-- The actual one-row neutral diagram, not a bound asserting a formal extremum. -/
def oneRow (r : ℤ) (hr : 0<r) : Maya :=
  let d : MayaDiagram := ⟨{r},{0},
    fun x hx => (Finset.mem_singleton.mp hx) ▸ hr,
    fun x hx => (Finset.mem_singleton.mp hx) ▸ le_rfl⟩
  ⟨d,by rw [MayaDiagram.charge_eq]; simp [d]⟩

@[simp] theorem oneRow_mass (r : ℤ) (hr : 0<r) : (oneRow r hr).mass = r := by
  simp [oneRow,mass,MayaDiagram.moment,signedMoment,powerMoment]

@[simp] theorem oneRow_second (r : ℤ) (hr : 0<r) : (oneRow r hr).val.moment 2 = r^2 := by
  simp [oneRow,MayaDiagram.moment,signedMoment,powerMoment]

@[simp] theorem oneRow_third (r : ℤ) (hr : 0<r) : (oneRow r hr).val.moment 3 = r^3 := by
  simp [oneRow,MayaDiagram.moment,signedMoment,powerMoment]

theorem eq_oneRow_of_top {D : Maya} {r : ℤ} (hr : 0<r) (hm : D.mass=r)
    (hc : D.val.moment 2=r^2) : D=oneRow r hr := by
  have hh := (D.second_eq_sq_iff_singleton (hm ▸ hr)).mp (hc.trans (by rw [hm]))
  apply Subtype.ext
  apply MayaDiagram.ext
  · change D.val.P={r}
    simpa only [hm] using hh.1
  · exact hh.2

end DistinctPower.Maya
#print axioms DistinctPower.Maya.second_moment_bounds
#print axioms DistinctPower.Maya.abs_third_moment_le
#print axioms DistinctPower.Maya.eq_oneRow_of_top
