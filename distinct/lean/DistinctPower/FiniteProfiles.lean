import DistinctPower.Maya
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi

/-! Exact finite positive-multiplicity search for intrinsic power profiles.
The mass-zero case uses the same finite search: a possible hole at zero is
not dropped; charge and the empty positive interval force it not to occur.
No assertion here says that every multiplicity must occur. -/
namespace DistinctPower
 
-- Keep integer equality and interval comparisons executable in the catalogue.
local instance : LinearOrder ℤ := Int.instLinearOrder
local instance : DecidableEq ℤ := Int.decEq
local instance : DecidableEq ℕ := Nat.decEq

abbrev PowerProfile (k : ℕ) := Fin k → ℤ

def intrinsicProfile (k : ℕ) (D : Maya) : PowerProfile k :=
  fun i => D.val.moment (i.val+1)

@[simp] theorem intrinsicProfile_first {k : ℕ} (hk : 0 < k) (D : Maya) :
    intrinsicProfile k D ⟨0,hk⟩ = D.mass := rfl

theorem intrinsicProfile_eq_iff {k : ℕ} {D : Maya} {f : ℕ → ℤ} :
    intrinsicProfile k D = (fun i : Fin k => f (i.val+1)) ↔
      ∀ n : ℕ, 1 ≤ n → n ≤ k → D.val.moment n = f n := by
  constructor
  · intro h n hn hnk
    let i : Fin k := ⟨n-1,by omega⟩
    have hh := congrFun h i
    change D.val.moment ((n-1)+1) = f ((n-1)+1) at hh
    simpa only [show n-1+1=n by omega] using hh
  · intro h
    funext i
    exact h (i.val+1) (by omega) (by have := i.isLt; omega)

/-- Strict lexicographic order, with the lowest unequal moment first. -/
def profileLexLT {k : ℕ} (v w : PowerProfile k) : Prop := toLex v < toLex w

theorem profileLexLT_iff {k : ℕ} {v w : PowerProfile k} :
    profileLexLT v w ↔ ∃ i : Fin k, (∀ h : Fin k, h < i → v h=w h) ∧ v i < w i := Iff.rfl

private abbrev PairOfSets := Finset ℤ × Finset ℤ

private def partRange (t : ℕ) : Finset ℤ :=
  (Finset.range t).image (fun n : ℕ => (n:ℤ)+1)

private theorem partRange_eq (t : ℕ) : partRange t=Finset.Icc 1 (t:ℤ) := by
  ext x
  simp only [partRange,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨n,hn,rfl⟩; omega
  · rintro ⟨ha,hb⟩
    exact ⟨(x-1).toNat,by omega,by omega⟩

private def holeRange (t : ℕ) : Finset ℤ :=
  (Finset.range (t+1)).image (fun n : ℕ => -(n:ℤ))

private theorem holeRange_eq (t : ℕ) : holeRange t=Finset.Icc (-(t:ℤ)) 0 := by
  ext x
  simp only [holeRange,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨n,hn,rfl⟩
    omega
  · rintro ⟨ha,hb⟩
    exact ⟨(-x).toNat,by omega,by omega⟩

/-- Keep zero in the possible holes; neutrality uses cardinalities, not the
first moment, since the first moment cannot see a hole at zero. -/
private def boundedPairs (t : ℕ) : Finset PairOfSets :=
  (((partRange t).powerset).product (holeRange t).powerset).filter (fun q =>
      q.1.card=q.2.card ∧ signedMoment q.1 q.2 1=(t:ℤ))

private theorem mem_boundedPairs {t : ℕ} {q : PairOfSets} :
    q ∈ boundedPairs t ↔
      q.1 ⊆ Finset.Icc 1 (t:ℤ) ∧ q.2 ⊆ Finset.Icc (-(t:ℤ)) 0 ∧
      q.1.card=q.2.card ∧ signedMoment q.1 q.2 1=(t:ℤ) := by
  rcases q with ⟨P,H⟩
  simp only [boundedPairs,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_powerset,partRange_eq,holeRange_eq]
  tauto

private def pairDiagram {t : ℕ} (q : ↥(boundedPairs t)) : Maya :=
  let h := mem_boundedPairs.mp q.property
  let d : MayaDiagram :=
    ⟨q.val.1,q.val.2,fun _ hx => by have ht := (Finset.mem_Icc.mp (h.1 hx)).1; omega,
      fun _ hx => (Finset.mem_Icc.mp (h.2.1 hx)).2⟩
  ⟨d,by rw [MayaDiagram.charge_eq]; change (q.val.1.card:ℤ)-(q.val.2.card:ℤ)=0; rw [h.2.2.1]; omega⟩

private def pairEmbedding (t : ℕ) : ↥(boundedPairs t) ↪ Maya where
  toFun := pairDiagram
  inj' := by
    intro p q he
    apply Subtype.ext
    exact congrArg (fun D : Maya => (D.val.P,D.val.H)) he

/-- An enumerable finite set of *all* diagrams of one specified mass. -/
def massCatalogue (t : ℕ) : Finset Maya :=
  (boundedPairs t).attach.map (pairEmbedding t)

@[simp] theorem mem_massCatalogue {t : ℕ} {D : Maya} :
    D ∈ massCatalogue t ↔ D.mass=(t:ℤ) := by
  constructor
  · intro hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hv
    exact (mem_boundedPairs.mp q.property).2.2.2
  · intro hm
    have hch := D.property
    rw [MayaDiagram.charge_eq] at hch
    have hq : (D.val.P,D.val.H) ∈ boundedPairs t := by
      apply mem_boundedPairs.mpr
      refine ⟨?_,?_,by change D.val.P.card = D.val.H.card; omega,hm⟩
      · intro x hx
        exact Finset.mem_Icc.mpr ⟨by have := D.val.positive _ hx; omega,
          (D.particle_le_mass hx).trans hm.le⟩
      · intro x hx
        have hl := D.hole_depth_lt hx
        exact Finset.mem_Icc.mpr ⟨by omega,D.val.nonpos _ hx⟩
    let q : ↥(boundedPairs t) := ⟨(D.val.P,D.val.H),hq⟩
    refine Finset.mem_map.mpr ⟨q,Finset.mem_attach _ _,?_⟩
    apply Subtype.ext
    apply MayaDiagram.ext <;> rfl

def massCatalogueEquiv (t : ℕ) :
    {D : Maya // D.mass=(t:ℤ)} ≃ ↥(massCatalogue t) where
  toFun d := ⟨d.val,mem_massCatalogue.mpr d.property⟩
  invFun d := ⟨d.val,mem_massCatalogue.mp d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (t : ℕ) : Finite {D : Maya // D.mass=(t:ℤ)} :=
  Finite.of_equiv ↥(massCatalogue t) (massCatalogueEquiv t).symm

abbrev IntrinsicFiber (k t : ℕ) (v : PowerProfile k) :=
  {D : Maya // D.mass=(t:ℤ) ∧ intrinsicProfile k D=v}

def intrinsicCatalogue (k t : ℕ) (v : PowerProfile k) : Finset Maya :=
  (massCatalogue t).filter (fun D => intrinsicProfile k D=v)

def intrinsicMultiplicity (k t : ℕ) (v : PowerProfile k) : ℕ :=
  (intrinsicCatalogue k t v).card

@[simp] theorem mem_intrinsicCatalogue {k t : ℕ} {v : PowerProfile k} {D : Maya} :
    D ∈ intrinsicCatalogue k t v ↔ D.mass=(t:ℤ) ∧ intrinsicProfile k D=v := by
  simp only [intrinsicCatalogue,Finset.mem_filter,mem_massCatalogue]

def intrinsicCatalogueEquiv (k t : ℕ) (v : PowerProfile k) :
    IntrinsicFiber k t v ≃ ↥(intrinsicCatalogue k t v) where
  toFun d := ⟨d.val,mem_intrinsicCatalogue.mpr d.property⟩
  invFun d := ⟨d.val,mem_intrinsicCatalogue.mp d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k t : ℕ) (v : PowerProfile k) : Finite (IntrinsicFiber k t v) :=
  Finite.of_equiv ↥(intrinsicCatalogue k t v) (intrinsicCatalogueEquiv k t v).symm

theorem intrinsicFiber_card (k t : ℕ) (v : PowerProfile k) :
    Nat.card (IntrinsicFiber k t v) = intrinsicMultiplicity k t v :=
  (Nat.card_congr (intrinsicCatalogueEquiv k t v)).trans (Nat.card_eq_finsetCard _)

/-- Once a positive-degree profile includes its first coordinate, asking for
that mass adds no new constraint. -/
def fullIntrinsicFiberEquiv {k t : ℕ} (hk : 0 < k) (v : PowerProfile k)
    (hv : v ⟨0,hk⟩=(t:ℤ)) :
    {D : Maya // intrinsicProfile k D=v} ≃ IntrinsicFiber k t v where
  toFun d := ⟨d.val,(congrFun d.property ⟨0,hk⟩).trans hv,d.property⟩
  invFun d := ⟨d.val,d.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fullIntrinsicFiber_card {k t : ℕ} (hk : 0 < k) (v : PowerProfile k)
    (hv : v ⟨0,hk⟩=(t:ℤ)) :
    Nat.card {D : Maya // intrinsicProfile k D=v} = intrinsicMultiplicity k t v :=
  (Nat.card_congr (fullIntrinsicFiberEquiv hk v hv)).trans (intrinsicFiber_card k t v)

def profileCatalogue (k t : ℕ) : Finset (PowerProfile k) :=
  (massCatalogue t).image (intrinsicProfile k)

theorem mem_profileCatalogue {k t : ℕ} {v : PowerProfile k} :
    v ∈ profileCatalogue k t ↔ 0 < intrinsicMultiplicity k t v := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    exact Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,he⟩⟩
  · intro h
    obtain ⟨d,hd⟩ := Finset.card_pos.mp h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_image.mpr ⟨d,h1,h2⟩

theorem intrinsicMultiplicity_pos_iff {k t : ℕ} {v : PowerProfile k} :
    0 < intrinsicMultiplicity k t v ↔
      ∃ D : Maya, D.mass=(t:ℤ) ∧ intrinsicProfile k D=v := by
  change 0 < (intrinsicCatalogue k t v).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨D,h⟩
    exact ⟨D,mem_intrinsicCatalogue.mp h⟩
  · rintro ⟨D,h⟩
    exact ⟨D,mem_intrinsicCatalogue.mpr h⟩

theorem first_coordinate_of_pos {k t : ℕ} (hk : 0 < k) {v : PowerProfile k}
    (hv : 0 < intrinsicMultiplicity k t v) : v ⟨0,hk⟩=(t:ℤ) := by
  obtain ⟨D,hm,he⟩ := intrinsicMultiplicity_pos_iff.mp hv
  exact (congrFun he ⟨0,hk⟩).symm.trans hm

/-- Uniform finite truncation for comparing profiles from every mass ≤ T. -/
def profileWindow (k T : ℕ) : Finset (PowerProfile k) :=
  (Finset.range (T+1)).biUnion (profileCatalogue k)

theorem mem_profileWindow {k T : ℕ} {v : PowerProfile k} :
    v ∈ profileWindow k T ↔ ∃ t : ℕ, t ≤ T ∧ 0 < intrinsicMultiplicity k t v := by
  simp only [profileWindow,Finset.mem_biUnion,Finset.mem_range,Nat.lt_succ_iff,mem_profileCatalogue]

private theorem finite_lex_first {k m : ℕ} (N : ℕ → PowerProfile k → ℕ)
    (catalogue : ℕ → Finset (PowerProfile k))
    (full : ∀ t v, v ∈ catalogue t ↔ 0 < N t v) (hm : 0 < m)
    (hit : ∃ t : ℕ, ∃ v : PowerProfile k, N t v=m) :
    ∃ t : ℕ, ∃ v : PowerProfile k, N t v=m ∧
      (∀ s : ℕ, s < t → ∀ w : PowerProfile k, N s w≠m) ∧
      (∀ w : PowerProfile k, profileLexLT w v → N t w≠m) := by
  classical
  let t := Nat.find hit
  obtain ⟨u,hu⟩ := (Nat.find_spec hit : ∃ v : PowerProfile k, N t v=m)
  let A := (catalogue t).filter (fun v => N t v=m)
  have hA (w : PowerProfile k) : w ∈ A ↔ N t w=m := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,?_⟩
    intro h
    exact Finset.mem_filter.mpr ⟨(full t w).mpr (h.symm ▸ hm),h⟩
  obtain ⟨v,hv,hmin⟩ := A.exists_min_image (fun w : PowerProfile k => toLex w) ⟨u,(hA u).mpr hu⟩
  refine ⟨t,v,(hA v).mp hv,?_,?_⟩
  · intro s hs w hw
    exact (Nat.find_min hit hs) ⟨w,hw⟩
  · intro w hw he
    exact (not_lt_of_ge (hmin w ((hA w).mpr he))) hw

/-- Given *one* attained positive multiplicity, choose first its least mass
and then its least attained profile in true (not componentwise) lex order. -/
theorem exists_first_profile {k m : ℕ} (hm : 0 < m)
    (hit : ∃ t : ℕ, ∃ v : PowerProfile k, intrinsicMultiplicity k t v=m) :
    ∃ t : ℕ, ∃ v : PowerProfile k, intrinsicMultiplicity k t v=m ∧
      (∀ s : ℕ, s < t → ∀ w : PowerProfile k, intrinsicMultiplicity k s w≠m) ∧
      (∀ w : PowerProfile k, profileLexLT w v → intrinsicMultiplicity k t w≠m) :=
  finite_lex_first (intrinsicMultiplicity k) (profileCatalogue k)
    (fun _ _ => mem_profileCatalogue) hm hit

end DistinctPower

#print axioms DistinctPower.intrinsicFiber_card
#print axioms DistinctPower.fullIntrinsicFiber_card
#print axioms DistinctPower.exists_first_profile
