import Taxicab.Boundary
import Taxicab.IsolatedData

/- Additional isolated missing multiplicities. The short bridge at length 35
   uses fixed pairs of cubes to keep large arguments out of the head test. -/
namespace Taxicab.Isolated

private theorem bridge_pair (u v w e : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hw : u^3 + v^3 = 2+w) (lo : 804+w ≤ e) (hi : e < 880+w) :
    94 < r 35 (35+e) := by
  let pair : Rep 2 (2+w) :=
    ⟨{u,v}, by simp, by simpa using hw, by simp [hu.ne,hv.ne]⟩
  have hh : 94 < r 33 (33+(e-w)) := by
    rw [r_eq_quick (k:=7) (by norm_num; omega)]
    exact of_decide_eq_true (bridge (e-w) (by omega) (by omega))
  have add := r_add_fixed (a:=33) (x:=33+(e-w)) pair
  rw [show 33+(e-w)+(2+w)=35+e by omega] at add
  exact lt_of_lt_of_le hh add

private theorem bridge35 (e : ℕ) (lo : 804 ≤ e) (hi : e < 1450) :
    94 < r 35 (35+e) := by
  by_cases h0 : e < 880
  · exact bridge_pair 1 1 0 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : e < 950
  · exact bridge_pair 2 4 70 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : e < 1011
  · exact bridge_pair 2 5 131 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : e < 1067
  · exact bridge_pair 4 5 187 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : e < 1128
  · exact bridge_pair 5 5 248 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : e < 1158
  · exact bridge_pair 4 6 278 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : e < 1229
  · exact bridge_pair 2 7 349 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : e < 1285
  · exact bridge_pair 4 7 405 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : e < 1346
  · exact bridge_pair 5 7 466 e (by decide) (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : e < 1417
  · exact bridge_pair 3 8 537 e (by decide) (by decide) (by decide) (by omega) (by omega)
  exact bridge_pair 4 8 574 e (by decide) (by decide) (by decide) (by omega) (by omega)

theorem missing55 (n : ℕ) : r 55 n ≠ 90 := by
  by_cases hn : n < 55
  · rw [r_zero_of_lt hn]
    decide
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 55 ≤ n by omega)
  by_cases hl : e < 392
  · have eq := Review.stable (i:=55) (j:=92) (e:=e) (by decide) (by omega)
    have := Review.classify 92 (92+e) (by decide)
    omega
  by_cases hc : e < 767
  · rw [r_eq_quick (k:=7) (by norm_num; omega)]
    simpa only [bne_iff_ne] using no55 e (by omega) hc
  apply ne_of_gt
  apply r_tail_19 cubeCover (a:=36) (S:=822) (m:=90) (by decide) _ (by omega)
  intro t lo upper
  have h := block55 ⟨822-t, by omega⟩
  change 90 < quick 7 36 (822-(822-t)) at h
  rw [show 822-(822-t)=t by omega] at h
  rw [r_eq_quick (k:=7) (by norm_num; omega)]
  exact h

theorem missing66 (n : ℕ) : r 66 n ≠ 90 := by
  by_cases hn : n < 66
  · rw [r_zero_of_lt hn]
    decide
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 66 ≤ n by omega)
  by_cases hl : e < 469
  · have eq := Review.stable (i:=66) (j:=92) (e:=e) (by decide) (by omega)
    have := Review.classify 92 (92+e) (by decide)
    omega
  by_cases hc : e < 722
  · rw [r_eq_quick (k:=7) (by norm_num; omega)]
    simpa only [bne_iff_ne] using no66 e (by omega) hc
  apply ne_of_gt
  apply r_tail_19 cubeCover (a:=47) (S:=788) (m:=90) (by decide) _ (by omega)
  intro t lo upper
  have h := block66 ⟨788-t, by omega⟩
  change 90 < quick 7 47 (788-(788-t)) at h
  rw [show 788-(788-t)=t by omega] at h
  rw [r_eq_quick (k:=7) (by norm_num; omega)]
  exact h

theorem missing61 (n : ℕ) : r 61 n ≠ 94 := by
  by_cases hn : n < 61
  · rw [r_zero_of_lt hn]
    decide
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 61 ≤ n by omega)
  by_cases hl : e < 434
  · have eq := Review.stable (i:=61) (j:=92) (e:=e) (by decide) (by omega)
    have := Review.classify 92 (92+e) (by decide)
    omega
  by_cases hc : e < 748
  · rw [r_eq_quick (k:=7) (by norm_num; omega)]
    simpa only [bne_iff_ne] using no61 e (by omega) hc
  apply ne_of_gt
  apply r_tail_19 cubeCover (a:=42) (S:=809) (m:=94) (by decide) _ (by omega)
  intro t lo upper
  have h := block61 ⟨809-t, by omega⟩
  change 94 < quick 7 42 (809-(809-t)) at h
  rw [show 809-(809-t)=t by omega] at h
  rw [r_eq_quick (k:=7) (by norm_num; omega)]
  exact h

theorem missing35 (n : ℕ) : r 35 n ≠ 94 := by
  by_cases hn : n < 35
  · rw [r_zero_of_lt hn]
    decide
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 35 ≤ n by omega)
  by_cases hl : e < 252
  · have eq := Review.stable (i:=35) (j:=92) (e:=e) (by decide) (by omega)
    have := Review.classify 92 (92+e) (by decide)
    omega
  by_cases hc : e < 804
  · rw [r_eq_quick (k:=7) (by norm_num; omega)]
    simpa only [bne_iff_ne] using no35 e (by omega) hc
  by_cases hb : e < 1450
  · exact ne_of_gt (bridge35 e (by omega) hb)
  apply ne_of_gt
  apply r_tail_19 cubeCover (a:=16) (S:=1485) (m:=94) (by decide) _ (by omega)
  intro t lo upper
  have h := block35 ⟨1485-t, by omega⟩
  change 94 < quick 9 16 (1485-(1485-t)) at h
  rw [show 1485-(1485-t)=t by omega] at h
  rw [r_eq_quick (k:=9) (by norm_num; omega)]
  exact h

end Taxicab.Isolated

#print axioms Taxicab.Isolated.missing55
#print axioms Taxicab.Isolated.missing66
#print axioms Taxicab.Isolated.missing61
#print axioms Taxicab.Isolated.missing35
