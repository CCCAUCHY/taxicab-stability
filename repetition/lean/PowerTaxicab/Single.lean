import PowerTaxicab.Gap

/-! The individual least-solution threshold at a record coefficient. -/
namespace PowerTaxicab
open Multiset

def OneReady (k m I : ℕ) : Prop :=
  ∀ j ≥ I, ∀ e, First (q k j) m e ↔ First (Q k) m e
noncomputable def J (k m : ℕ) := sInf {I : ℕ | 0 < I ∧ OneReady k m I}
def longest (k e : ℕ) := (parts k e).sup Multiset.card

theorem J_spec {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    0 < J k m ∧ OneReady k m (J k m) := by
  obtain ⟨h,hc⟩ := waring (show 0 < k by omega)
  exact Nat.sInf_mem (s:={I : ℕ | 0 < I ∧ OneReady k m I})
    ⟨_,U_pos _ _ _,fun j hj => all_min (saturation hk hc m) j hj m hm le_rfl⟩

theorem H_spec {k M I : ℕ} (hk : 2 ≤ k) :
    H k M ≤ I ↔ 0 < I ∧ ∀ m, 1 ≤ m → m ≤ M → J k m ≤ I := by
  obtain ⟨h,hc⟩ := waring (show 0 < k by omega)
  obtain ⟨hp,hr⟩ := H_ready hk hc M
  constructor
  · intro low
    refine ⟨hp.trans_le low,fun m hm hM => ?_⟩
    exact Nat.sInf_le (s:={i : ℕ | 0 < i ∧ OneReady k m i})
      ⟨hp.trans_le low,fun j hj => hr j (low.trans hj) m hm hM⟩
  · rintro ⟨pos,hi⟩
    exact Nat.sInf_le (s:={i : ℕ | 0 < i ∧ MinReady k M i})
      ⟨pos,fun j hj m hm hM => (J_spec hk hm).2 j ((hi m hm hM).trans hj)⟩

theorem full_iff (k j e : ℕ) : q k j e=Q k e ↔ longest k e ≤ j := by
  have hsub : short k j e ⊆ parts k e := Finset.filter_subset _ _
  constructor
  · intro h
    have he : short k j e=parts k e := Finset.eq_of_subset_of_card_le hsub h.ge
    apply Finset.sup_le
    intro x hx
    rw [←he] at hx
    exact (Finset.mem_filter.mp hx).2
  · intro h
    have eq : short k j e=parts k e := by
      apply Finset.Subset.antisymm hsub
      exact fun x hx => Finset.mem_filter.mpr ⟨hx,(Finset.le_sup (f:=Multiset.card) hx).trans h⟩
    rw [q,Q,eq]

theorem record_J {k e : ℕ} (hk : 2 ≤ k) (hp : 0 < Q k e)
    (prior : ∀ d < e, Q k d < Q k e) :
    J k (Q k e)=max 1 (longest k e) := by
  obtain ⟨hpos,hj⟩ := J_spec hk hp
  have first : First (Q k) (Q k e) e := ⟨rfl,fun d hd => (prior d hd).ne⟩
  apply Nat.le_antisymm
  · apply Nat.sInf_le (s:={i : ℕ | 0 < i ∧ OneReady k (Q k e) i})
    refine ⟨by omega,?_⟩
    intro j hj' x
    have f : First (q k j) (Q k e) e := ⟨(full_iff k j e).mpr (by omega),
      fun d hd => ((q_le k j d).trans_lt (prior d hd)).ne⟩
    rcases lt_trichotomy x e with he|rfl|he
    · exact iff_of_false (fun h => f.2 _ he h.1) (fun h => first.2 _ he h.1)
    · exact iff_of_true f first
    · exact iff_of_false (fun h => h.2 e he f.1) (fun h => h.2 e he first.1)
  · exact max_le hpos ((full_iff _ _ _).mp ((hj _ le_rfl e).mpr first).1)

theorem length_bounds {k e : ℕ} (hk : 2 ≤ k) (he : c k ≤ e) :
    a k*longest k e ≤ e ∧ e ≤ a k*longest k e + (a k-1)*(b k-a k) := by
  have ha := a_ge hk
  have h0 : 0 < a k := by omega
  constructor
  · rw [Nat.mul_comm,←Nat.le_div_iff_mul_le h0]
    apply Finset.sup_le
    intro x hx
    obtain ⟨v,w⟩ := (mem_parts hk).mp hx
    rw [Nat.le_div_iff_mul_le h0,Nat.mul_comm,←w]
    exact weight_lower v
  · obtain ⟨u,v,w,hv⟩ := coins hk he
    let x := replicate u 2 + replicate v (a k)
    have hx : x ∈ parts k e := by
      apply (mem_parts hk).mpr
      refine ⟨valid_add (valid_rep (by decide) _) (valid_rep (by omega) _),?_⟩
      rw [wt_add,wt_rep,wt_rep]
      change u*a k+v*b k=e
      rwa [Nat.mul_comm u,Nat.mul_comm v]
    have size := Finset.le_sup (f:=Multiset.card) hx
    simp only [x,card_add,card_replicate] at size
    have upper : b k ≤ a k+(b k-a k) := by omega
    calc
      _ = a k*u+b k*v := w.symm
      _ ≤ a k*u+(a k+(b k-a k))*v := Nat.add_le_add_left (Nat.mul_le_mul_right _ upper) _
      _ = a k*(u+v)+v*(b k-a k) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ size)
        (Nat.mul_le_mul_right _ (show v ≤ a k-1 by omega))

theorem eventual_single {k : ℕ} (hk : 2 ≤ k) :
    ∃ N, ∀ e ≥ N, 0 < Q k e ∧ (∀ d, Q k d=Q k e ↔ d=e) ∧
      J k (Q k e)=longest k e ∧
      a k*J k (Q k e) ≤ e ∧ e ≤ a k*J k (Q k e)+(a k-1)*(b k-a k) := by
  obtain ⟨r,g⟩ := beats_prefix (growing_gap hk) 1
  refine ⟨r+c k+(a k-1)*(b k-a k)+1,fun e he => ?_⟩
  have p : 0 < Q k e := by have := g e (by omega) 0 (by omega); omega
  have prior (d) (hd : d < e) : Q k d < Q k e := g e (by omega) d hd
  have L := length_bounds hk (show c k ≤ e by omega)
  have pos : 1 ≤ longest k e := by
    by_contra! h
    rw [show longest k e=0 by omega,mul_zero] at L
    omega
  rw [record_J hk p prior,max_eq_right pos]
  refine ⟨p,?_,rfl,L⟩
  intro d
  constructor
  · intro eq
    rcases lt_trichotomy d e with lt|eq'|lt
    · exact False.elim ((prior d lt).ne eq)
    · exact eq'
    · have := g d (by omega) e lt; omega
  · rintro rfl; rfl

end PowerTaxicab
