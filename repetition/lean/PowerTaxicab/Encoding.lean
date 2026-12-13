import PowerTaxicab.Decoder

/-! Construction of the five disjoint kinds of outputs. -/
namespace PowerTaxicab.Mark
open Multiset

theorem extra {k n t : ℕ} (hk : 2 ≤ k) (hn : cost k t ≤ n+1) :
    Encodes k n (.inr t) := by
  obtain ⟨htag,hw⟩ := paid hk hn
  have hL : ¬ L k ≤ 0 := by have := (order hk).2.2.2.2; omega
  refine ⟨⟨0,0,pay k t (n+1),changeDue k t (n+1),0⟩,by simp [Clean,Valid],?_,?_⟩
  · simpa only [weight,wt_zero,zero_add,zero_mul,add_zero] using hw
  · simp [Reads,hL,slot,htag]

theorem major {k n j g u v : ℕ} {z : Bag} (hk : 2 ≤ k) (hz : Clean k z)
    (w : wt k (pack k ⟨j,g+1,u,v,z⟩)=n) :
    Encodes k n (.inl (pack k ⟨j,g+1,u,v,z⟩)) := by
  refine ⟨⟨j+L k,g,u,v,z⟩,hz,?_,?_⟩
  · rw [weight,add_mul,radix hk]
    rw [weight,add_mul,one_mul] at w
    omega
  · simp [Reads]

theorem middle {k n j u v : ℕ} {z : Bag} (hk : 2 ≤ k) (hz : Clean k z)
    (w : wt k (pack k ⟨j,0,u,v,z⟩)=n) (hu : takeR k j ≤ u) :
    Encodes k n (.inl (pack k ⟨j,0,u,v,z⟩)) := by
  have hL : 0 < L k := by have := (order hk).2.2.2.2; omega
  let i := (j+3)%L k
  let m := (j+3)/L k
  have hmod : i+L k*m=j+3 := Nat.mod_add_div _ _
  have hi : ¬ L k ≤ i := not_le.mpr (Nat.mod_lt _ hL)
  have room : cost k 0+3*a k ≤ takeR k j*s k+m+1 := by
    by_cases h : J k ≤ j
    · have hm : T k ≤ m := (Nat.le_div_iff_mul_le hL).mpr (show J k ≤ j+3 by omega)
      unfold T at hm
      omega
    · obtain ⟨ha,hr,hs,-⟩ := order hk
      have big := Nat.mul_le_mul_left (T k) (show 1 ≤ s k by omega)
      rw [mul_one] at big
      rw [takeR,if_neg h]
      exact big.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have enough : cost k 0 ≤ due k j := by unfold due; unfold m at room; omega
  let p := pay k 0 (due k j)
  let q₀ := changeDue k 0 (due k j)
  have paid' : q₀*d k+p*s k=due k j := (paid hk enough).2
  refine ⟨⟨i,m,u-takeR k j+p,v+q₀,z⟩,hz,?_,?_⟩
  · have slotwt : i*a k + m*b k + m = j*a k + 3*a k := by
      calc
        _ = (i+L k*m)*a k := by
          rw [mul_comm (L k),add_mul,mul_assoc m,radix hk]; ring
        _ = _ := by rw [hmod,add_mul]
    have restore : (u-takeR k j)*s k+takeR k j*s k=u*s k := by
      rw [←add_mul,Nat.sub_add_cancel hu]
    rw [weight,zero_mul] at w
    rw [weight,add_mul,add_mul]
    unfold due at paid'
    unfold m at *
    omega
  · have saved : u-takeR k j+p-pay k 0 (due k j)+takeR k j=u := by unfold p; omega
    have saved' : v+q₀-changeDue k 0 (due k j)=v := by unfold q₀; omega
    simp [Reads,hi,slot,hmod,saved,saved']

theorem high {k n j u v : ℕ} {z : Bag} (hk : 2 ≤ k) (hz : Clean k z)
    (w : wt k (pack k ⟨j,0,u,v,z⟩)=n) (hj : j ≤ J k) (hu : u ≤ T k) (hv : V k ≤ v) :
    Encodes k n (.inl (pack k ⟨j,0,u,v,z⟩)) := by
  have hL : ¬ L k ≤ 1 := by have := (order hk).2.2.2.2; omega
  let t := Nat.pair j u
  let W := v*d k+u*s k+j*a k+1-a k
  have room : cost k t+a k ≤ v*d k := by
    apply le_trans (b:=V k) (Nat.add_le_add_right (cost_mono k (pair_mono hj hu)) _)
    have := Nat.mul_le_mul_left v (show 1 ≤ d k from (order hk).2.2.2.1)
    rw [mul_one] at this
    omega
  obtain ⟨tag,eq⟩ := paid hk (show cost k t ≤ W by unfold W; omega)
  refine ⟨⟨1,0,pay k t W,changeDue k t W,z⟩,hz,?_,?_⟩
  · rw [weight,zero_mul,one_mul]
    rw [weight,zero_mul] at w
    unfold W at eq ⊢
    omega
  · simp only [Reads,hL,slot,mul_zero,add_zero,if_false,if_true,one_ne_zero]
    exact ⟨j,u,v,tag,w,rfl⟩

theorem low {k n j u v : ℕ} {z : Bag} (hk : 2 ≤ k) (hz : Clean k z)
    (w : wt k (pack k ⟨j,0,u,v,z⟩)=n) (hj : j ≤ J k) (hu : u ≤ T k) (hv : v ≤ V k)
    (hn : bound k ≤ n) : Encodes k n (.inl (pack k ⟨j,0,u,v,z⟩)) := by
  have hL : ¬ L k ≤ 2 := by have := (order hk).2.2.2.2; omega
  have hw : limit k (F k) < wt k z := by
    have := Nat.mul_le_mul_right (a k) hj
    have := Nat.mul_le_mul_right (s k) hu
    have := Nat.mul_le_mul_right (d k) hv
    rw [weight,zero_mul] at w
    unfold bound at hn
    omega
  obtain ⟨bit,y,z',hb,hy,hz',rfl,large⟩ := extract hk hz hw
  let t := Nat.pair (Nat.pair j u) (Nat.pair v bit)
  let W := copies (F k) bit*(y^k-1)+v*d k+u*s k+j*a k+1-2*a k
  have room : cost k t+2*a k ≤ F k := Nat.add_le_add_right
    (cost_mono k (pair_mono (pair_mono hj hu) (pair_mono hv hb))) _
  obtain ⟨tag,eq⟩ := paid hk (show cost k t ≤ W by unfold W; omega)
  refine ⟨⟨2,0,pay k t W,changeDue k t W,z'⟩,hz',?_,?_⟩
  · rw [weight,zero_mul]
    rw [weight,zero_mul,wt_add,wt_rep] at w
    unfold W at eq ⊢
    omega
  · simp only [Reads,hL,slot,mul_zero,add_zero,if_false,if_true,OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    exact ⟨j,u,v,bit,y,tag,hy,w,rfl⟩

theorem encode {k n : ℕ} (hk : 2 ≤ k) (hn : bound k ≤ n) {x : Bag}
    (hx : x ∈ parts k n) : Encodes k n (.inl x) := by
  obtain ⟨vx,w⟩ := (mem_parts hk).mp hx
  obtain ⟨j,g,u,v,z,hz,rfl⟩ := unpack (k:=k) vx
  cases g with
  | succ g => exact major hk hz w
  | zero =>
    by_cases h : takeR k j ≤ u
    · exact middle hk hz w h
    unfold takeR at h
    split at h
    · omega
    by_cases h' : V k ≤ v
    · exact high hk hz w (by omega) (by omega) h'
    · exact low hk hz w (by omega) (by omega) (by omega) hn

end PowerTaxicab.Mark
