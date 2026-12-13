import PowerTaxicab.Reserve

/-! The output identifies the input at each fixed weight n. The decoder is
relational so that no root-finding algorithm or arbitrary default is needed. -/
namespace PowerTaxicab.Mark
open Multiset

def T (k : ℕ) := cost k 0 + 3*a k
def J (k : ℕ) := T k*L k
def V (k : ℕ) := cost k (Nat.pair (J k) (T k)) + a k
def F (k : ℕ) := cost k (Nat.pair (Nat.pair (J k) (T k)) (Nat.pair (V k) 1)) + 2*a k
def bound (k : ℕ) := limit k (F k)+V k*d k+T k*s k+J k*a k+1

theorem F_pos {k : ℕ} (hk : 2 ≤ k) : 0 < F k := by
  have := a_ge hk
  unfold F
  omega

def takeR (k j : ℕ) := if J k ≤ j then 0 else T k
def due (k j : ℕ) := takeR k j*s k+(j+3)/L k+1-3*a k
def slot (k : ℕ) (o : Cell) := o.j+L k*o.g
def lowBag (k j u v bit y : ℕ) (z : Bag) :=
  pack k ⟨j,0,u,v,z+replicate (copies (F k) bit) y⟩

def Reads (k n : ℕ) (o : Cell) (x : Bag ⊕ ℕ) : Prop :=
  if L k ≤ o.j then x=.inl (pack k ⟨o.j-L k,o.g+1,o.u,o.v,o.z⟩)
  else if slot k o = 0 then x=.inr (o.u/d k)
  else if slot k o = 1 then
    ∃ j u v, o.u / d k=Nat.pair j u ∧ wt k (pack k ⟨j,0,u,v,o.z⟩)=n ∧
      x=.inl (pack k ⟨j,0,u,v,o.z⟩)
  else if slot k o = 2 then
    ∃ j u v bit y, o.u / d k=Nat.pair (Nat.pair j u) (Nat.pair v bit) ∧
      2 ≤ y ∧ wt k (lowBag k j u v bit y o.z)=n ∧ x=.inl (lowBag k j u v bit y o.z)
  else
    let j := slot k o-3
    x=.inl (pack k ⟨j,0,o.u-pay k 0 (due k j)+takeR k j,o.v-changeDue k 0 (due k j),o.z⟩)

theorem unique {k n : ℕ} (hk : 2 ≤ k) {o : Cell} {x x' : Bag ⊕ ℕ}
    (h : Reads k n o x) (h' : Reads k n o x') : x=x' := by
  unfold Reads at h h'
  split at h <;> rename_i hg
  · rw [if_pos hg] at h'; exact h.trans h'.symm
  rw [if_neg hg] at h'
  split at h <;> rename_i he
  · rw [if_pos he] at h'; exact h.trans h'.symm
  rw [if_neg he] at h'
  split at h <;> rename_i he1
  · rw [if_pos he1] at h'
    obtain ⟨j,u,v,e,w,rfl⟩ := h
    obtain ⟨j',u',v',e',w',rfl⟩ := h'
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (e.symm.trans e')
    rw [weight] at w w'
    have vv : v=v' := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < d k from (order hk).2.2.2.1)
      omega
    rw [vv]
  rw [if_neg he1] at h'
  split at h <;> rename_i he2
  · rw [if_pos he2] at h'
    obtain ⟨j,u,v,b₁,y,e,hy,w,rfl⟩ := h
    obtain ⟨j',u',v',b₂,y',e',hy',w',rfl⟩ := h'
    obtain ⟨p,q⟩ := Nat.pair_eq_pair.mp (e.symm.trans e')
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp p
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp q
    rw [lowBag,weight,wt_add,wt_rep] at w w'
    have pos : 0 < copies (F k) b₁ := by
      unfold copies; split
      · exact Nat.zero_lt_one
      · exact F_pos hk
    have yy : y=y' := by
      apply faithful hk hy hy'
      apply Nat.eq_of_mul_eq_mul_left pos
      omega
    rw [yy]
  rw [if_neg he2] at h'
  exact h.trans h'.symm

def Encodes (k n : ℕ) (x : Bag ⊕ ℕ) : Prop :=
  ∃ o : Cell, Clean k o.z ∧ wt k (pack k o)=n+1 ∧ Reads k n o x

end PowerTaxicab.Mark
