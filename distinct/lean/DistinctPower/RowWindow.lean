import DistinctPower.FiniteProfiles
import DistinctPower.ProfileOrder
import DistinctPower.LowerOne

/-! Distinct positive roots of excessive mass cannot introduce a cheaper
representation, even when their individual moments are arbitrarily large.
We descend to the single boundary mass T+1 before comparing the finite
profiles. In particular the asymptotic order is used only on a finite set. -/
namespace DistinctPower

theorem translated_intrinsic_energy {k : ℕ} (D : Maya) (j : ℕ) :
    translatedVector (j:ℤ) (powerMoment (sea j)) D.val.moment k =
      powerMoment (sea j) k + profileEnergy (intrinsicProfile k D) j := by
  unfold translatedVector profileEnergy intrinsicProfile
  apply congrArg (powerMoment (sea j) k + ·)
  rw [Finset.sum_range_succ']
  have h0 : D.val.moment 0=0 := D.property
  simp only [h0,zero_mul,add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (k.choose (i+1):ℤ)*D.val.moment (i+1)*(j:ℤ)^(k-1-i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k-(i+1)=k-1-i by omega]
  ring

theorem row_powerMoment_profile {j k : ℕ} (_hk : 0 < k) (R : Finset ℤ)
    (hc : R.card=j) (hp : ∀ x ∈ R, 0 < x) :
    powerMoment R k = powerMoment (sea j) k +
      profileEnergy (intrinsicProfile k (Maya.ofRoots j R hc hp)) j := by
  let D := Maya.ofRoots j R hc hp
  have h := D.val.moment_shift j k
  change (D.val.shift j).moment k = _ at h
  dsimp only [D] at h
  rw [Maya.shift_ofRoots, MayaDiagram.moment_filled] at h
  exact h.trans (translated_intrinsic_energy D j)

private theorem uniform_profile_order {k : ℕ} (A : Finset (PowerProfile k)) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ v∈A, ∀ w∈A, profileLexLT v w →
      profileEnergy v j < profileEnergy w j := by
  classical
  have hpair (v w : PowerProfile k) : ∃ B : ℕ, ∀ j : ℕ, B ≤ j → profileLexLT v w →
      profileEnergy v j < profileEnergy w j := by
    by_cases h : profileLexLT v w
    · obtain ⟨B,hB⟩ := eventual_profileEnergy_lt (profileLexLT_iff.mp h)
      exact ⟨B,fun j hj _ => hB j hj⟩
    · exact ⟨0,fun _ _ hh => (h hh).elim⟩
  choose B hB using hpair
  let f : PowerProfile k × PowerProfile k → ℕ := fun q => B q.1 q.2
  refine ⟨(A.product A).sup f,?_⟩
  intro j hj v hv w hw hvw
  have hmem : (v,w)∈A.product A := Finset.mem_product.mpr ⟨hv,hw⟩
  have hb := Finset.le_sup (f:=f) hmem
  exact hB v w j (hb.trans hj) hvw

/-- Simultaneous order preservation on the whole bounded window, and the
converse cutoff for arbitrary actual roots competing with a window value. -/
theorem row_window_eventually {k : ℕ} (hk : 0 < k) (T : ℕ) :
    ∃ N : ℕ, T ≤ N ∧ ∀ j : ℕ, N ≤ j →
      ((∀ v ∈ profileWindow k T, ∀ w ∈ profileWindow k T, profileLexLT v w →
          profileEnergy v j < profileEnergy w j) ∧
       (∀ R : Finset ℤ, ∀ hc : R.card=j, ∀ hp : ∀ x∈R, 0 < x,
        ∀ v ∈ profileWindow k T,
          powerMoment R k ≤ powerMoment (sea j) k + profileEnergy v j →
          (Maya.ofRoots j R hc hp).mass ≤ (T:ℤ))) := by
  obtain ⟨N,hN⟩ := uniform_profile_order (profileWindow k (T+1))
  have hinc {v : PowerProfile k} (h : v ∈ profileWindow k T) :
      v ∈ profileWindow k (T+1) := by
    obtain ⟨s,hs,hm⟩ := mem_profileWindow.mp h
    exact mem_profileWindow.mpr ⟨s,by omega,hm⟩
  refine ⟨max N T,le_max_right _ _,?_⟩
  intro j hj
  have hn := (le_max_left N T).trans hj
  refine ⟨fun v hv w hw => hN j hn v (hinc hv) w (hinc hw),?_⟩
  intro R hc hp v hv hR
  by_contra! hlarge
  let D := Maya.ofRoots j R hc hp
  have hd : D.mass=powerMoment R 1-powerMoment (sea j) 1 := Maya.mass_ofRoots j R hc hp
  change (T:ℤ)<D.mass at hlarge
  let e := (D.mass-(T+1:ℕ)).toNat
  have he : (e:ℤ)=D.mass-(T+1:ℕ) := Int.toNat_of_nonneg (by push_cast; omega)
  obtain ⟨Q,hq,hqp,hq1,hqk⟩ := lower_to_mass (T:=T+1) hk e R hc hp (by
    change powerMoment R 1=powerMoment (sea j) 1+((T+1:ℕ):ℤ)+(e:ℤ)
    rw [he]; omega)
  let W := Maya.ofRoots j Q hq hqp
  let w := intrinsicProfile k W
  have hwMass : W.mass=((T+1:ℕ):ℤ) := by
    change powerMoment Q 1=powerMoment (sea j) 1+((T+1:ℕ):ℤ) at hq1
    rw [show W.mass=powerMoment Q 1-powerMoment (sea j) 1 from Maya.mass_ofRoots j Q hq hqp,hq1]
    ring
  have hwpos : 0 < intrinsicMultiplicity k (T+1) w :=
    intrinsicMultiplicity_pos_iff.mpr ⟨W,hwMass,rfl⟩
  have hw := mem_profileWindow.mpr ⟨T+1,le_rfl,hwpos⟩
  obtain ⟨s,hs,hsm⟩ := mem_profileWindow.mp hv
  have hlex : profileLexLT v w := by
    apply profileLexLT_iff.mpr
    refine ⟨⟨0,hk⟩,?_,?_⟩
    · intro i hii; have hh : i.val < 0 := hii; omega
    · rw [first_coordinate_of_pos hk hsm, first_coordinate_of_pos hk hwpos]
      exact_mod_cast (show s<T+1 by omega)
  have hob := hN j hn v (hinc hv) w hw hlex
  have heQ := row_powerMoment_profile hk Q hq hqp
  change powerMoment Q k = powerMoment (sea j) k + profileEnergy w j at heQ
  omega

end DistinctPower

#print axioms DistinctPower.row_window_eventually
