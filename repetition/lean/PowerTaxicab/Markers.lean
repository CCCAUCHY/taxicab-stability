import PowerTaxicab.Exact
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Sum

/-! Four explicit generators for an elementary injection increasing the excess by one. -/
namespace PowerTaxicab.Mark
open Multiset

def r (k : ℕ) := a k + 1
def s (k : ℕ) := r k ^ k - 1
def d (k : ℕ) := s k ^ k - 1
def L (k : ℕ) := a k ^ (k-1)

theorem order {k : ℕ} (hk : 2 ≤ k) : 2 < a k ∧ a k < r k ∧ r k < s k ∧ 1 ≤ d k ∧ 3 ≤ L k := by
  have ha := a_ge hk
  have hr : a k < r k := Nat.lt_succ_self _
  have hs : r k < s k := by
    have := Nat.pow_le_pow_right (n:=r k) (by omega) hk
    unfold s
    rw [pow_two] at this
    have g := Nat.mul_le_mul_right (r k) (show 2 ≤ r k by omega)
    omega
  have := Nat.le_self_pow (n:=k) (by omega) (s k)
  have := Nat.le_self_pow (n:=k-1) (by omega) (a k)
  unfold d L
  omega

theorem radix {k : ℕ} (hk : 2 ≤ k) : L k*a k = b k+1 := by
  have := b_ge hk
  unfold L b at *
  rw [←pow_succ,Nat.sub_add_cancel (show 1 ≤ k by omega)]
  omega

structure Cell where
  j : ℕ
  g : ℕ
  u : ℕ
  v : ℕ
  z : Bag

def pack (k : ℕ) (o : Cell) : Bag :=
  o.z + replicate o.v (s k) + replicate o.u (r k) + replicate o.g (a k) + replicate o.j 2

def Clean (k : ℕ) (z : Bag) : Prop :=
  Valid z ∧ 2 ∉ z ∧ a k ∉ z ∧ r k ∉ z ∧ s k ∉ z

theorem clean_part {k : ℕ} {x y : Bag} (hz : Clean k (x+y)) : Clean k x := by
  simp only [Clean,Valid,mem_add,not_or] at *
  tauto

theorem unpack {k : ℕ} {x : Bag} (hx : Valid x) :
    ∃ j g u v z, Clean k z ∧ x=pack k ⟨j,g,u,v,z⟩ := by
  let x₁ := strip 2 x
  let x₂ := strip (a k) x₁
  let x₃ := strip (r k) x₂
  let z := strip (s k) x₃
  refine ⟨x.count 2,x₁.count (a k),x₂.count (r k),x₃.count (s k),z,?_,?_⟩
  · simp [Clean,Valid,z,x₃,x₂,x₁,strip,hx.1,hx.2]
  · change x=strip (s k) x₃ + replicate (x₃.count (s k)) (s k) + _ + _ + _
    rw [strip_split]
    change x=strip (r k) x₂ + replicate (x₂.count (r k)) (r k) + _ + _
    rw [strip_split]
    change x=strip (a k) x₁ + replicate (x₁.count (a k)) (a k) + _
    rw [strip_split]
    exact (strip_split 2 x).symm

theorem good {k : ℕ} (hk : 2 ≤ k) {o : Cell} (hz : Clean k o.z) : Valid (pack k o) := by
  obtain ⟨h₁,h₂,h₃,-⟩ := order hk
  exact valid_add (valid_add (valid_add (valid_add hz.1
    (valid_rep (by omega) _)) (valid_rep (by omega) _)) (valid_rep (by omega) _))
    (valid_rep (by decide) _)

theorem weight (k j g u v : ℕ) (z : Bag) :
    wt k (pack k ⟨j,g,u,v,z⟩) = wt k z + v*d k + u*s k + g*b k + j*a k := by
  simp only [pack,wt_add,wt_rep]
  rfl

theorem readBack {k : ℕ} (hk : 2 ≤ k) {o p : Cell} (ho : Clean k o.z) (hp : Clean k p.z)
    (eq : pack k o = pack k p) : o=p := by
  obtain ⟨ha,hr,hs,-⟩ := order hk
  have h₁ : a k ≠ 2 := by omega
  have h₂ : r k ≠ 2 := by omega
  have h₃ : s k ≠ 2 := by omega
  have h₄ : r k ≠ a k := by omega
  have h₅ : s k ≠ a k := by omega
  have h₆ : s k ≠ r k := by omega
  rcases o with ⟨j,g,u,v,z⟩
  rcases p with ⟨j',g',u',v',z'⟩
  rcases ho with ⟨-,zo₁,zo₂,zo₃,zo₄⟩
  rcases hp with ⟨-,zp₁,zp₂,zp₃,zp₄⟩
  simp only [pack] at *
  have j0 := congrArg (count 2) eq
  simp [count_replicate,h₁,h₂,h₃,count_eq_zero.mpr zo₁,count_eq_zero.mpr zp₁] at j0
  subst j'
  replace eq := add_right_cancel eq
  have g0 := congrArg (count (a k)) eq
  simp [count_replicate,h₄,h₅,count_eq_zero.mpr zo₂,count_eq_zero.mpr zp₂] at g0
  subst g'
  replace eq := add_right_cancel eq
  have u0 := congrArg (count (r k)) eq
  simp [count_replicate,h₆,count_eq_zero.mpr zo₃,count_eq_zero.mpr zp₃] at u0
  subst u'
  replace eq := add_right_cancel eq
  have v0 := congrArg (count (s k)) eq
  simp [count_eq_zero.mpr zo₄,count_eq_zero.mpr zp₄] at v0
  subst v'
  rw [add_right_cancel eq]

end PowerTaxicab.Mark
