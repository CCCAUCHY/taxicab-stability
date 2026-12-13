import Taxicab.Boundary
import Taxicab.JointData

/- Exact joint saturation of every excess for levels through 500. -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Taxicab.Review

theorem crossing : r 148 1191 = 486 ∧ r 149 1192 = 487 := by
  rw [r_eq_quick (k:=8) (j:=148) (by decide), r_eq_quick (k:=8) (j:=149) (by decide)]
  exact JointData.crossing

theorem tail500 {j e : ℕ} (hj : 149 ≤ j) (he : 1053 ≤ e) : 500 < r j (j+e) := by
  have hs : 500 < r 149 (149+e) := by
    apply r_tail_19 cubeCover (a:=130) (S:=1202) (m:=500) (by decide) _ (by omega)
    intro t lo hi
    have h := JointData.seed ⟨1202-t, by omega⟩
    change 500 < quick 8 130 (1202-(1202-t)) at h
    rw [show 1202-(1202-t)=t by omega] at h
    rw [r_eq_quick (k:=8) (by norm_num; omega)]
    exact h
  have p := r_pad_ones 149 (149+e) (j-149)
  rw [show 149+(j-149)=j by omega, show 149+e+(j-149)=j+e by omega] at p
  exact lt_of_lt_of_le hs p

theorem clipped (j e : ℕ) (hj : 149 ≤ j) :
    min (r j (j+e)) 501 = min (r 149 (149+e)) 501 := by
  by_cases hi : 1053 ≤ e
  · have p := tail500 hj hi
    have q := tail500 (j:=149) le_rfl hi
    omega
  by_cases lo : e < 1050
  · rw [stable hj (by omega)]
  by_cases eq : j = 149
  · subst j
    rfl
  rw [stable (i:=150) (by omega) (by omega)]
  have h := JointData.lastThree ⟨e-1050, by omega⟩
  change min (quick 8 149 (1199+(e-1050))) 501 =
      min (quick 8 150 (1200+(e-1050))) 501 at h
  rw [show 1199+(e-1050)=149+e by omega, show 1200+(e-1050)=150+e by omega] at h
  rw [r_eq_quick (k:=8) (j:=150) (by norm_num; omega),
      r_eq_quick (k:=8) (j:=149) (by norm_num; omega)]
  exact h.symm

theorem cutoff149 (J : ℕ) :
    (∀ j e : ℕ, J ≤ j →
      min (r j (j+e)) 501 = min (r (j+1) (j+1+e)) 501) ↔ 149 ≤ J := by
  constructor
  · intro h
    by_contra! lo
    have he := h 148 1043 (by omega)
    change min (r 148 1191) 501 = min (r 149 1192) 501 at he
    rw [crossing.1, crossing.2] at he
    omega
  · intro h j e hj
    exact (clipped j e (by omega)).trans (clipped (j+1) e (by omega)).symm

end Taxicab.Review

#print axioms Taxicab.Review.crossing
#print axioms Taxicab.Review.tail500
#print axioms Taxicab.Review.clipped
#print axioms Taxicab.Review.cutoff149
