import PowerTaxicab.Gap

/-! All upper bounds in this file are computable natural-number functions.
They are designed to be explicit, not efficient. -/
namespace PowerTaxicab
open MathlibExt.NumberTheory.HilbertWaringWanted

def coverOrder (k : ℕ) := hwOrder k
def uniform (k M : ℕ) := U k (coverOrder k) M

theorem fixed_cover {k : ℕ} (hk : 2 ≤ k) : Cover k (coverOrder k) :=
  cover_from_array (by omega) (hilbert_waring_effective k hk)

theorem effective {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    (H k M ≤ K k M ∧ B k M ≤ K k M ∧ K k M ≤ uniform k M) ∧
      AllReady k M (uniform k M) ∧
      ∀ m, 1 ≤ m → m ≤ M → ∀ j ≥ uniform k M, ∀ n,
      (R k j n=m ↔ ∃ e ∈ fiber k M m, n=j+e) := by
  have hc := fixed_cover hk
  exact ⟨⟨H_le_K hk hc M,B_le_K hk hc M,K_le_U hk hc M⟩,
    saturation hk hc M,fun _ hm hM _ hj n => full_fiber hk hc hm hM hj n⟩

def gapStart (k z : ℕ) := max (Mark.bound k) (Mark.cost k (z+1))
def recordStart (k z : ℕ) := gapStart k z + (Finset.range (gapStart k z)).sup (Q k) + z
def testIndex (k h : ℕ) :=
  recordStart k (lossCap k (width k h)) + D k h + recordStart k 2 + 2
def sharpFrom (k h : ℕ) := Q k (a k * testIndex k h)
def onset (k : ℕ) := sharpFrom k (coverOrder k)

theorem explicit_records {k : ℕ} (hk : 2 ≤ k) (z : ℕ) :
    ∀ y ≥ recordStart k z, ∀ x < y, Q k x+z ≤ Q k y := by
  let n := gapStart k z
  have h : ∀ e ≥ n, Q k e+(z+1) ≤ Q k (e+1) :=
    fun _ he => gap_bound hk (le_of_max_le_left he)
      ((le_of_max_le_right he).trans (Nat.le_succ _))
  have rise (x y : ℕ) (lo : n ≤ x) (xy : x ≤ y) :
      Q k x+(y-x) ≤ Q k y := by
    induction y,xy using Nat.le_induction with
    | base => omega
    | succ y hy ih =>
      have := h y (by omega)
      omega
  let Z := (Finset.range n).sup (Q k)
  intro y hy x xy
  change n+Z+z ≤ y at hy
  by_cases l : x < n
  · have hx : Q k x ≤ Z := Finset.le_sup (f:=Q k) (Finset.mem_range.mpr l)
    have := rise n y le_rfl (by omega)
    omega
  · have := h x (by omega)
    have := rise (x+1) y (by omega) (by omega)
    omega

theorem sharp_with_order {k h M : ℕ} (hk : 2 ≤ k) (hc : Cover k h)
    (hm : sharpFrom k h ≤ M) : H k M=B k M ∧ K k M=B k M := by
  have hB : testIndex k h ≤ B k M := le_B hk (Nat.le_succ_of_le hm)
  unfold testIndex at hB
  have up := upper_at (M:=M) hk hc (explicit_records hk (lossCap k (width k h))) (by omega)
  have low := lower_at (M:=M) hk hc (explicit_records hk 2) (by omega)
  have := H_le_K hk hc M
  omega

theorem effective_sharp {k M : ℕ} (hk : 2 ≤ k) (hm : onset k ≤ M) :
    H k M=B k M ∧ K k M=B k M := sharp_with_order hk (fixed_cover hk) hm

end PowerTaxicab

#print axioms MathlibExt.NumberTheory.HilbertWaringWanted.hilbert_waring_effective
#print axioms PowerTaxicab.fixed_cover
#print axioms PowerTaxicab.effective
#print axioms PowerTaxicab.effective_sharp
