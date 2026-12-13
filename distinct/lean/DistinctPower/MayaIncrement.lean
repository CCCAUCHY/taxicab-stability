import DistinctPower.Cells
import DistinctPower.MayaBound
import DistinctPower.MayaPeel
import DistinctPower.SeedIneq

/-! Exact two-moment increment directly for neutral finite Maya diagrams.
Classification here applies to an arbitrary competitor, not just the
displayed m+1 members. The old tails are never padded with zero particles. -/
noncomputable section
namespace DistinctPower
open Classical

private theorem prep_congr {x : ℤ} {D E : Maya} {h : 0<x}
    {hf : Maya.HeadFits x D} {hg : Maya.HeadFits x E} (eq : D=E) :
    Maya.prepend x D h hf=Maya.prepend x E h hg := by
  subst E
  rfl

private theorem small_moment_agree {D E : Maya} :
    (∀ i : ℕ, i≤2 → D.val.moment i=E.val.moment i) ↔
      D.mass=E.mass ∧ D.val.moment 2=E.val.moment 2 := by
  constructor
  · intro h
    exact ⟨h 1 (by decide),h 2 (by decide)⟩
  · rintro ⟨h1,h2⟩ i hi
    interval_cases i
    · exact D.property.trans E.property.symm
    · exact h1
    · exact h2

/-- A complete cell at degrees zero, one and two with m distinct cubic
signatures yields a complete cell with m+1 distinct cubic signatures. -/
theorem maya_increment_cell {m : ℕ}
    (C : SeparatedCell Maya (fun D i => D.val.moment i) 2 m)
    (hr : 3≤C.rep.mass) (hn : C.rep.val.moment 2≤C.rep.mass) :
    ∃ C' : SeparatedCell Maya (fun D i => D.val.moment i) 2 (m+1), 3≤C'.rep.mass := by
  classical
  let r := C.rep.mass
  let c := C.rep.val.moment 2
  change 3≤r at hr
  change c≤r at hn
  obtain ⟨a,ha,h2r,hgap,hbig⟩ := seed_parameters C.rep (r:=r) (c:=c) rfl rfl hr hn
  have ha0 : 0<a := by omega
  have ha1 : 0<a-1 := by omega
  have hr1 : 0<r+1 := by omega
  let d := a^2+c-2*r
  let A := ↥C.members
  let base : A := ⟨C.rep,C.rep_mem⟩
  have m1 (t : A) : t.val.mass=r := C.agrees t.property (i:=1) (by decide)
  have m2 (t : A) : t.val.val.moment 2=c := C.agrees t.property (i:=2) (by decide)
  have fits (t : A) : Maya.HeadFits a t.val :=
    t.val.fits_of_mass_le (by rw [m1]; omega)
  let f (t : A) := Maya.prepend a t.val ha0 (fits t)
  have fhead (t : A) : Maya.HeadAt a (f t) :=
    Maya.headAt_prepend _ _ _ _
  have f1 (t : A) : (f t).mass=a+r := by
    change (Maya.prepend _ _ _ _).mass=_
    rw [Maya.mass_prepend,m1]
  have f2 (t : A) : (f t).val.moment 2=d := by
    change (Maya.prepend _ _ _ _).val.moment 2=_
    rw [Maya.two_prepend,m2,m1]
  have f3 (t : A) : (f t).val.moment 3=a^3+t.val.val.moment 3-3*c+3*r := by
    change (Maya.prepend _ _ _ _).val.moment 3=_
    rw [Maya.three_prepend,m2,m1]
  let Q := Maya.oneRow (r+1) hr1
  have q1 : Q.mass=r+1 := Maya.oneRow_mass _ _
  have q2 : Q.val.moment 2=(r+1)^2 := Maya.oneRow_second _ _
  have q3 : Q.val.moment 3=(r+1)^3 := Maya.oneRow_third _ _
  have qfits : Maya.HeadFits (a-1) Q := Q.fits_of_mass_le (by rw [q1]; omega)
  let G := Maya.prepend (a-1) Q ha1 qfits
  have ghead : Maya.HeadAt (a-1) G := Maya.headAt_prepend _ _ _ _
  have g1 : G.mass=a+r := by
    change (Maya.prepend _ _ _ _).mass=_
    rw [Maya.mass_prepend,q1]
    ring
  have g2 : G.val.moment 2=d := by
    change (Maya.prepend _ _ _ _).val.moment 2=a^2+c-2*r
    rw [Maya.two_prepend,q2,q1]
    nlinarith only [ha]
  have g3 : G.val.moment 3=(a-1)^3+r^3+1 := by
    change (Maya.prepend _ _ _ _).val.moment 3=_
    rw [Maya.three_prepend,q3,q2,q1]
    ring
  have separat (t : A) : G.val.moment 3 < (f t).val.moment 3 := by
    rw [g3,f3]
    apply seed_cubic_gap hr hn hbig
    have hz := t.val.third_moment_bounds.1
    have hrp : 0≤r^3 := pow_nonneg (by omega) _
    omega
  have finj : Function.Injective f := by
    intro t u he
    apply Subtype.ext
    exact Maya.prepend_injective a ha0 (fits t) (fits u) he
  have oldSig (t u : A) (he : (f t).val.moment 3=(f u).val.moment 3) : f t=f u := by
    rw [f3,f3] at he
    have ht : t.val.val.moment 3=u.val.val.moment 3 := by omega
    have htu : t.val=u.val := C.separates t.property u.property ht
    exact congrArg f (Subtype.ext htu)
  have classify (D : Maya) (h1 : D.mass=a+r) (h2 : D.val.moment 2=d) :
      D=G ∨ ∃ t : A, f t=D := by
    obtain ⟨x,hx⟩ := D.exists_head_of_mass_pos (by omega)
    let E := Maya.peel x D hx
    have h1' : D.mass=x+E.mass := (Maya.moments_of_head _ _ hx).1
    have h2' : D.val.moment 2=x^2+E.val.moment 2-2*E.mass := (Maya.moments_of_head _ _ hx).2.1
    have hwidth : d≤x*(a+r) := by
      have H := D.second_le_cap_mul_mass x hx.2
      rwa [h1,h2] at H
    obtain h|h := seed_head_split hr hn hgap ha (show d=a^2+c-2*r from rfl)
      (Maya.headAt_pos hx) (h1'.symm.trans h1) (h2'.symm.trans h2)
      E.second_moment_bounds.1 E.second_moment_bounds.2 hwidth
    · obtain ⟨hx',hm',hs'⟩ := h
      subst x
      have hmem : E ∈ C.members := (C.full E).mpr (small_moment_agree.mpr ⟨hm',hs'⟩)
      exact Or.inr ⟨⟨E,hmem⟩,Maya.prepend_peel _ _ hx⟩
    · obtain ⟨hx',hm',hs'⟩ := h
      subst x
      have he : E=Q := Maya.eq_oneRow_of_top hr1 hm' hs'
      exact Or.inl ((Maya.prepend_peel _ _ hx).symm.trans (prep_congr he))
  let S := C.members.attach.image f
  have hS (D : Maya) : D∈S ↔ ∃ t : A, f t=D := by simp [S,A]
  have gnot : G∉S := by
    intro hh
    obtain ⟨t,he⟩ := (hS G).mp hh
    have hh' : Maya.HeadAt a G := he ▸ fhead t
    have ha' := Maya.headAt_unique hh' ghead
    omega
  have hSsize : S.card=m := by
    have hh : (C.members.attach.image f).card=C.members.attach.card :=
      Finset.card_image_iff.mpr finj.injOn
    simpa only [Finset.card_attach,C.card] using hh
  let V : SeparatedCell Maya (fun D i => D.val.moment i) 2 (m+1) := {
    rep := f base
    members := insert G S
    full := by
      intro D
      rw [Finset.mem_insert,hS,small_moment_agree]
      constructor
      · rintro (rfl|⟨t,rfl⟩)
        · exact ⟨g1.trans (f1 base).symm,g2.trans (f2 base).symm⟩
        · exact ⟨(f1 t).trans (f1 base).symm,(f2 t).trans (f2 base).symm⟩
      · rintro ⟨h1,h2⟩
        exact classify D (h1.trans (f1 base)) (h2.trans (f2 base))
    card := by rw [Finset.card_insert_of_notMem gnot,hSsize]
    separates := by
      intro D hD E hE he
      change D∈insert G S at hD
      change E∈insert G S at hE
      change D.val.moment 3=E.val.moment 3 at he
      rw [Finset.mem_insert,hS] at hD hE
      rcases hD with rfl | ⟨t,rfl⟩ <;> rcases hE with rfl | ⟨u,rfl⟩
      · rfl
      · exact False.elim ((separat u).ne he)
      · exact False.elim ((separat t).ne he.symm)
      · exact oldSig t u he }
  refine ⟨V,?_⟩
  change 3≤(f base).mass
  rw [f1]
  omega

end DistinctPower
#print axioms DistinctPower.maya_increment_cell
