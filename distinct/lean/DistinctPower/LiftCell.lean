import DistinctPower.Cells
import DistinctPower.ClusterGeometry
import DistinctPower.RecoverAll

/-! Lift a *complete* finite integer-root cell by one degree to a complete
neutral Maya cell of exactly the same cardinality. The classification is made
on arbitrary neutral diagrams; neither the far-root set nor the particle set
is fixed or identified with the other until after exact moment recovery. -/
noncomputable section
namespace DistinctPower
open Classical

/-- A total map on *all* integer sets, as needed by finite image transport.
Off the admissible interval it first discards roots. No member of the input
cell will be clipped. -/
def neutralCluster (B : ℤ) (R : Finset ℤ) : Maya := by
  let S := R.filter (fun x => 0<x ∧ x≤B)
  let D : MayaDiagram := {
    P := S
    H := translate (-B) S
    positive := fun _ hx => (Finset.mem_filter.mp hx).2.1
    nonpos := by
      intro x hx
      have he := (Finset.mem_filter.mp (mem_translate.mp hx)).2.2
      omega }
  exact ⟨D,by rw [MayaDiagram.charge_eq]; change (S.card:ℤ)-((translate (-B) S).card:ℤ)=0; simp⟩

private theorem cluster_valid {B : ℤ} {R : Finset ℤ} (h : ∀ x∈R, 0<x ∧ x≤B) :
    (neutralCluster B R).val.P=R ∧ (neutralCluster B R).val.H=translate (-B) R := by
  have hf : R.filter (fun x => 0<x ∧ x≤B)=R := by
    ext x; exact Finset.mem_filter.trans ⟨And.left, fun hx => ⟨hx,h x hx⟩⟩
  exact ⟨hf, congrArg (translate (-B)) hf⟩

theorem neutralCluster_moment {B : ℤ} {R : Finset ℤ} (h : ∀ x∈R, 0<x ∧ x≤B) (n : ℕ) :
    (neutralCluster B R).val.moment n=liftMoment B R n := by
  obtain ⟨hP,hH⟩ := cluster_valid h
  change signedMoment (neutralCluster B R).val.P (neutralCluster B R).val.H n=_
  simp only [liftMoment,hP,hH]

/-- Uniform root-to-neutral lift. The old cell is among *all* finite sets of
integers and has next-moment separation. Signs are only required of actual
members. Scale b and budget K are chosen explicitly inside the proof. -/
def liftRootCell {d m : ℕ} (hd : 2≤d) (C : RootCell d m)
    (hp : ∀ R∈C.members, ∀ x∈R, 0<x)
    (hsmall : powerMoment C.rep 1 ≤ powerMoment (sea C.rep.card) 1+(C.rep.card:ℤ)) :
    SeparatedCell Maya (fun D i => D.val.moment i) (d+1) m := by
  let s := powerMoment C.rep 1
  let q := powerMoment C.rep 2
  let K : ℤ := 1+(C.rep.card:ℤ)+4*s+12*q
  let b : ℤ := 4*K^((d+1)+2)
  have hrep := hp C.rep C.rep_mem
  have hs : 0≤s := Finset.sum_nonneg (fun x hx => pow_nonneg (hrep x hx).le 1)
  have hq : 0≤q := Finset.sum_nonneg (fun x _ => sq_nonneg x)
  have hrc : (0:ℤ)≤C.rep.card := Nat.cast_nonneg _
  have hK : 1≤K := by dsimp only [K]; omega
  have hsize : 4*s+12*q≤K := by dsimp only [K]; omega
  have hcard : (C.rep.card:ℤ)≤K := by dsimp only [K]; omega
  have hsK : s≤K := by dsimp only [K]; omega
  have hqK : q≤K := by dsimp only [K]; omega
  have hKK : K≤K^2 := by simpa using pow_le_pow_right₀ hK (show 1≤2 by decide)
  have hfour : 4*K^4≤b := by
    have he : K^4 ≤ K^((d+1)+2) := pow_le_pow_right₀ hK (by omega)
    dsimp only [b]; omega
  have hK4 : K≤K^4 := by simpa using pow_le_pow_right₀ hK (show 1≤4 by decide)
  have hb1 : 1≤b := by omega
  have hbb : b≤b^2 := by simpa using pow_le_pow_right₀ hb1 (show 1≤2 by decide)
  have hB : 0 < b^2 := by omega
  have valid (R : Finset ℤ) (hR : R∈C.members) (x : ℤ) (hx : x∈R) :
      0<x ∧ x≤b^2 := by
    refine ⟨hp R hR x hx,?_⟩
    have hz : x≤powerMoment R 1 := by
      simpa only [powerMoment,pow_one] using
        (Finset.single_le_sum (f:=id) (fun y hy => (hp R hR y hy).le) hx)
    have he : powerMoment R 1=s := C.agrees hR (i:=1) (by omega)
    omega
  have oldAgreement (X : Finset ℤ) (hx : X∈C.members) : AgreeBelow (d+1) X C.rep :=
    fun i hi => C.agrees hx (i:=i) (by omega)
  have memOld {X : Finset ℤ} (hx : AgreeBelow (d+1) X C.rep) : X∈C.members :=
    (C.full X).mpr (fun i hi => hx i (by omega))
  apply C.transport (f:=neutralCluster (b^2))
  · intro X hx Z hz he
    exact (cluster_valid (valid X hx)).1.symm.trans
      ((congrArg (fun D : Maya => D.val.P) he).trans (cluster_valid (valid Z hz)).1)
  · intro D
    constructor
    · rintro ⟨X,hX,rfl⟩ i hi
      rw [neutralCluster_moment (valid X hX),neutralCluster_moment (valid C.rep C.rep_mem)]
      exact liftMoment_agree (oldAgreement X hX) _ i hi
    · intro target
      have ht (i : ℕ) (hi : i≤d+1) : D.val.moment i=liftMoment (b^2) C.rep i :=
        (target i hi).trans (neutralCluster_moment (valid C.rep C.rep_mem) i)
      obtain ⟨Y,hHole,hX,hY,h3⟩ :=
        cluster_geometry D C.rep hrep hK hfour hsize hsmall (fun i hi => ht i (by omega))
      have cap {Z : Finset ℤ} (hz : AgreeBelow 3 Z C.rep) : (Z.card:ℤ)≤K := by
        have hzero := hz 0 (by decide)
        simp only [powerMoment_zero] at hzero
        exact hzero.le.trans hcard
      have recovered : RecoveredThrough (d+1) D.val.P Y C.rep :=
        recover_mixed_bounded_square (by omega) hK (show 4*K^((d+1)+2)≤b from le_rfl)
          (cap hX) (cap hY) (hqK.trans hKK) ⟨hX,hY,h3⟩ (by
            intro n _ hn
            change signedMoment D.val.P (translate (-(b^2)) Y) n = _
            rw [←hHole]; exact ht n hn)
      have hx := memOld recovered.left_low
      have hy := memOld recovered.right_low
      have he : D.val.P=Y := C.separates hx hy recovered.top
      refine ⟨D.val.P,hx,Subtype.ext (MayaDiagram.ext (cluster_valid (valid _ hx)).1 ?_)⟩
      exact (cluster_valid (valid _ hx)).2.trans ((congrArg (translate (-(b^2))) he).trans hHole.symm)
  · intro X hx Z hz he
    rw [neutralCluster_moment (valid X hx),neutralCluster_moment (valid Z hz)] at he
    have hlo : AgreeBelow (d+1) X Z := fun i hi =>
      (oldAgreement X hx i hi).trans (oldAgreement Z hz i hi).symm
    exact C.separates hx hz ((liftMoment_succ_eq_iff hlo hB.ne').mp he)

/-- Existence interface to induction. The construction works even without
the positive cardinality assumption; it is accepted for compatibility with
the nonempty-row formulation. -/
theorem rootCell_lift_maya {d m : ℕ} (hd : 2≤d) (C : RootCell d m)
    (_hJ : 0<C.rep.card) (hp : ∀ R∈C.members, ∀ x∈R, 0<x)
    (hsmall : powerMoment C.rep 1 ≤ powerMoment (sea C.rep.card) 1+(C.rep.card:ℤ)) :
    Nonempty (SeparatedCell Maya (fun D i => D.val.moment i) (d+1) m) :=
  ⟨liftRootCell hd C hp hsmall⟩

end DistinctPower

#print axioms DistinctPower.liftRootCell
#print axioms DistinctPower.rootCell_lift_maya
