import PowerTaxicab.Lower

/-! Two finite exhaustions of the same family of multisets.
A box bounds roots and multiplicities. A ball bounds total weight. -/
noncomputable section
namespace PowerTaxicab.Analysis
open Real Filter Finset
open scoped Topology

def extend (m : ℕ) (p : Bag × ℕ) := p.1 + Multiset.replicate p.2 (m+2)
def box (B : ℕ) : ℕ → Finset Bag
  | 0 => {0}
  | m+1 => (box B m ×ˢ range B).image (extend m)
def ball (k N : ℕ) := (range N).biUnion (parts k)
def mass (k : ℕ) (t : ℝ) (s : Finset Bag) := ∑ x ∈ s, exp (-t*wt k x)
def Z (k : ℕ) (t : ℝ) (N : ℕ) := ∑ e ∈ range N, (Q k e:ℝ)*exp (-t*e)

theorem box_ok {B m : ℕ} {x : Bag} (h : x ∈ box B m) : Valid x ∧ ∀ y ∈ x, y<m+2 := by
  induction m generalizing x with
  | zero =>
    simp [box] at h
    simp [h,Valid]
  | succ m ih =>
    rw [box] at h
    obtain ⟨⟨x,i⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨v,b⟩ := ih (mem_product.mp hp).1
    refine ⟨valid_add v (valid_rep (by omega) _),?_⟩
    intro y hy
    rcases Multiset.mem_add.mp hy with hx|hi
    · have := b y hx; omega
    · have : y=m+2 := (Multiset.mem_replicate.mp hi).2
      omega

theorem in_box {B m : ℕ} {x : Bag} (v : Valid x) (hc : x.card < B)
    (h : ∀ y ∈ x, y<m+2) : x ∈ box B m := by
  induction m generalizing x with
  | zero =>
    have hx : x=0 := by
      by_contra ne
      obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero ne
      have := ge_two v hy
      have := h y hy
      omega
    simp [box,hx]
  | succ m ih =>
    have hv : Valid (strip (m+2) x) := by simp [Valid,strip,v.1,v.2]
    have len := strip_len (m+2) x
    have hx : strip (m+2) x ∈ box B m := by
      apply ih hv (by omega)
      intro y hy
      obtain ⟨hy,ne⟩ := Multiset.mem_filter.mp hy
      have := h y hy
      change y ≠ m+2 at ne
      omega
    exact mem_image.mpr ⟨(strip (m+2) x,x.count (m+2)),mem_product.mpr
      ⟨hx,mem_range.mpr (by dsimp; omega)⟩,strip_split _ _⟩

theorem extend_inj (B m : ℕ) : Set.InjOn (extend m) ↑(box B m ×ˢ range B) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
  have aux (z : Bag) (hz : z ∈ box B m) : z.count (m+2)=0 := by
    apply Multiset.count_eq_zero.mpr
    exact fun h => (lt_irrefl _) ((box_ok hz).2 _ h)
  have x0 := aux x (mem_product.mp hx).1
  have y0 := aux y (mem_product.mp hy).1
  have cnt := congrArg (Multiset.count (m+2)) eq
  simp [extend,x0,y0] at cnt
  subst j
  exact Prod.ext (add_right_cancel eq) rfl

theorem ball_mass {k : ℕ} (hk : 2 ≤ k) (t : ℝ) (N : ℕ) :
    mass k t (ball k N)=Z k t N := by
  have disj : (↑(range N) : Set ℕ).PairwiseDisjoint (parts k) := by
    intro a _ b _ ne
    exact disjoint_left.mpr (fun x hx hy => ne
      (((mem_parts hk).mp hx).2.symm.trans ((mem_parts hk).mp hy).2))
  rw [mass,ball,sum_biUnion disj,Z]
  apply sum_congr rfl
  intro e _
  calc
    _ = ∑ _x ∈ parts k e, exp (-t*e) := sum_congr rfl (fun x hx => by
      rw [((mem_parts hk).mp hx).2])
    _ = _ := by simp [Q]

theorem ball_sub {k : ℕ} (hk : 2 ≤ k) (N : ℕ) : ball k N ⊆ box N N := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  obtain ⟨v,w⟩ := (mem_parts hk).mp hx
  have lt := mem_range.mp he
  apply in_box v ((weight_length hk v).trans_lt (by omega))
  intro y hy
  have hyw : y^k-1 ≤ wt k x := by
    apply Multiset.single_le_sum (fun _ _ => Nat.zero_le _)
    exact Multiset.mem_map.mpr ⟨y,hy,rfl⟩
  have := Nat.le_self_pow (n:=k) (by omega) y
  omega

theorem box_sub {k : ℕ} (hk : 2 ≤ k) (B m : ℕ) : ∃ N, box B m ⊆ ball k N := by
  refine ⟨(box B m).sup (wt k)+1,fun x hx => ?_⟩
  exact mem_biUnion.mpr ⟨wt k x,mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=wt k) hx)),(mem_parts hk).mpr ⟨(box_ok hx).1,rfl⟩⟩

theorem mass_mono {x y : Finset Bag} (k : ℕ) (t : ℝ) (h : x ⊆ y) :
    mass k t x ≤ mass k t y :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (exp_pos _).le)

theorem box_mass (k B m : ℕ) (t : ℝ) : mass k t (box B m)=
    ∏ i ∈ range m, ∑ j ∈ range B, exp (-t*w k i)^j := by
  induction m with
  | zero => simp [mass,box]
  | succ m ih =>
    rw [box,prod_range_succ,←ih,mass,sum_image (extend_inj B m),sum_product,mass,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [extend,wt_add,wt_rep,Nat.cast_add,Nat.cast_mul,w]
    rw [←exp_nat_mul,←exp_add]
    congr 1
    ring

theorem limit_box {k : ℕ} {t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) (m : ℕ) :
    Tendsto (fun B => mass k t (box B m)) atTop (𝓝 (exp (fee k t m))) := by
  simp only [box_mass,fee,Real.exp_sum]
  apply tendsto_finset_prod
  intro i _
  have e := smallExp hk ht i
  rw [exp_neg,exp_log (sub_pos.mpr e)]
  exact (hasSum_geometric_of_lt_one (exp_pos _).le e).tendsto_sum_nat

theorem Z_upper {k : ℕ} {u r : ℝ} (hk : 2 ≤ k) (hu : 0 < u) (hr : 0 < r) (N : ℕ) :
    Z k (temperature k u r) N ≤ exp (A k/u*r) := by
  rw [←ball_mass hk]
  apply le_trans _ (exp_le_exp.mpr (fee_upper hk hu hr N))
  apply ge_of_tendsto (limit_box hk (tpos k hu hr) N)
  filter_upwards [eventually_ge_atTop N] with B hB
  apply mass_mono
  intro x hx
  obtain ⟨e,he,hx'⟩ := mem_biUnion.mp hx
  obtain ⟨v,w⟩ := (mem_parts hk).mp hx'
  apply in_box v _ (box_ok (ball_sub hk N hx)).2
  have := mem_range.mp he
  exact (weight_length hk v).trans_lt (by omega)

theorem Z_lower {k : ℕ} {u z : ℝ} (hk : 2 ≤ k) (hu : 0 < u) (hz : z < A k/u) :
    ∀ᶠ r : ℝ in atTop, ∃ N, exp (z*r) < Z k (temperature k u r) N := by
  filter_upwards [eventually_gt_atTop (0:ℝ),fee_lower hk hu hz] with r hr h
  obtain ⟨m,hm⟩ := h
  obtain ⟨B,hB⟩ := ((limit_box hk (tpos k hu hr) m).eventually
    (lt_mem_nhds (exp_lt_exp.mpr hm))).exists
  obtain ⟨N,hN⟩ := box_sub hk B m
  refine ⟨N,?_⟩
  rw [←ball_mass hk]
  exact lt_of_lt_of_le hB (mass_mono k _ hN)

end PowerTaxicab.Analysis
