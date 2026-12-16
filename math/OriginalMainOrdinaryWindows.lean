module

public import OriginalMainScalarObservation
public import Mathlib.Data.Nat.Size
public import OriginalMainOrdinaryEulerPrices

@[expose] public section

/-! Astra 6.2. Exact positive intervals and reflection into the original
single-observation root progression. -/
noncomputable section
namespace OriginalMainOrdinaryWindows

open Filter Real Finset IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open scoped Classical BigOperators Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

def reflect (c : ℝ) : ℤ := if 0≤c then 1 else -1
def lower (c T : ℝ) := ⌈|c| +T/4⌉₊
def start (c T : ℝ) (l i : ℕ) := lower c T+i*l

theorem span {c T : ℝ} {k l : ℕ} (T4 : 4≤T) (strip : ((k*l:ℕ):ℝ)≤T/32)
    {n : ℕ} (hn : n∈Ioc (lower c T) (lower c T+k*l)) :
    T/4≤(n:ℝ) ∧ |((reflect c:ℤ):ℝ)*(n:ℝ)-c|≤T ∧ (n:ℝ)≤|c| +T := by
  obtain ⟨q,r⟩ := mem_Ioc.mp hn
  have a0 : 0≤|c| +T/4 := by linarith only [abs_nonneg c,T4]
  have z : |c| +T/4≤(lower c T:ℝ) := Nat.le_ceil _
  have zz : (lower c T:ℝ)< |c| +T/4+1 := Nat.ceil_lt_add_one a0
  have left := z.trans (Nat.cast_le.mpr q.le)
  have h : (n:ℝ)≤(lower c T:ℝ)+((k*l:ℕ):ℝ) := by
    simpa only [Nat.cast_add] using (Nat.cast_le.mpr r : (n:ℝ)≤((lower c T+k*l:ℕ):ℝ))
  have b : (n:ℝ)≤|c| +T := by linarith only [h,zz,strip,T4]
  refine ⟨by linarith only [abs_nonneg c,left],?_,b⟩
  by_cases cc : 0≤c
  · rw [reflect,if_pos cc,Int.cast_one,one_mul,abs_le]
    rw [abs_of_nonneg cc] at left b
    constructor <;> linarith only [left,b,T4]
  · rw [reflect,if_neg cc,Int.cast_neg,Int.cast_one,neg_one_mul,abs_le]
    rw [abs_of_neg (lt_of_not_ge cc)] at left b
    constructor <;> linarith only [left,b,T4]

theorem splitRows (a l k h R : ℕ) (F : ℕ→ℝ) :
    (∑n∈ProgressionSieve.progression (a+1) (k*l) h R,F n)=
      ∑i∈range k,∑n∈ProgressionSieve.progression (a+i*l+1) l h R,F n := by
  induction k with
  | zero => simp [ProgressionSieve.progression]
  | succ k ih =>
    have eq : ProgressionSieve.progression (a+1) ((k+1)*l) h R=
        ProgressionSieve.progression (a+1) (k*l) h R ∪
          ProgressionSieve.progression (a+k*l+1) l h R := by
      ext n
      simp only [ProgressionSieve.progression,mem_filter,mem_union,mem_Ico,Nat.add_mul,Nat.one_mul]
      constructor
      · rintro ⟨⟨lo,hi⟩,mod⟩
        by_cases below : n<a+k*l+1
        · exact Or.inl ⟨⟨lo,by omega⟩,mod⟩
        · exact Or.inr ⟨⟨by omega,by omega⟩,mod⟩
      · rintro (⟨⟨lo,hi⟩,mod⟩|⟨⟨lo,hi⟩,mod⟩)
        · refine ⟨⟨lo,?_⟩,mod⟩
          exact hi.trans_le (by omega)
        · have a1 : a+1≤a+k*l+1 := Nat.add_le_add_right (Nat.le_add_right a _) 1
          refine ⟨⟨a1.trans lo,?_⟩,mod⟩
          simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi
    have dis : Disjoint (ProgressionSieve.progression (a+1) (k*l) h R)
        (ProgressionSieve.progression (a+k*l+1) l h R) := by
      apply disjoint_left.mpr
      intro n p q
      simp only [ProgressionSieve.progression,mem_filter,mem_Ico] at p q
      omega
    rw [eq,sum_union dis,ih,sum_range_succ]

theorem liftLower (v : ℤ) (h a l : ℕ) (hp : 0<h) (c T : ℝ) (F : ℕ→ℝ)
    (positive : ∀n,0≤F n)
    (within : ∀n∈Ioc a (a+l),|((reflect c:ℤ):ℝ)*(n:ℝ)-c|≤4*T) :
    let R := PhysicalCentralRows.residue (reflect c*v) h
    (∑n∈ProgressionSieve.progression (a+1) l h R,F n)≤
      ∑i∈GaussianSlice.window T h v c 4,F (PhysicalCentralRows.physical v h i).natAbs := by
  intro R
  letI : NeZero h := ⟨hp.ne'⟩
  let s := reflect c
  let P := ProgressionSieve.progression (a+1) l h R
  let J := GaussianSlice.window T h v c 4
  let index (n : ℕ) : ℤ := (s*(n:ℤ)-v)/h
  have ss : s*s=1 := by dsimp only [s,reflect];split <;> norm_num
  have A (n : ℕ) (hn : n∈P) :
      PhysicalCentralRows.physical v h (index n)=s*(n:ℤ) := by
    have mod := (mem_filter.mp hn).2
    have hs := (ZMod.natCast_eq_natCast_iff n R h).2 mod
    have castR : (R:ZMod h)=((s*v:ℤ):ZMod h) := by
      simp only [R,s,PhysicalCentralRows.residue,ZMod.natCast_zmod_val]
    rw [castR] at hs
    have s1 : (s:ZMod h)*(s:ZMod h)=1 := by
      simpa only [Int.cast_mul,Int.cast_one] using congrArg (fun z : ℤ => (z:ZMod h)) ss
    have dv : (h:ℤ)∣s*(n:ℤ)-v := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,hs,Int.cast_mul,←mul_assoc,s1,one_mul,sub_self]
    unfold PhysicalCentralRows.physical
    change v+(h:ℤ)*((s*(n:ℤ)-v)/(h:ℤ))=_
    rw [Int.mul_ediv_cancel' dv]
    ring
  have range : P.image index⊆J := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    apply (GaussianSlice.windowIff (Nat.cast_pos.mpr hp : (0:ℝ)<h) _).mpr
    have inBox : n∈Ioc a (a+l) := by
      have q := (mem_Ico.mp (mem_filter.mp hn).1)
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    have g := within n inBox
    have eq := congrArg (fun a : ℤ => (a:ℝ)) (A n hn)
    dsimp only [PhysicalCentralRows.physical] at eq
    push_cast at eq
    change |(v:ℝ)+(h:ℝ)*(index n:ℝ)-c|≤4*T
    rwa [eq]
  have inj : Set.InjOn index P := by
    intro n hn m hm nm
    have e := (A n hn).symm.trans ((congrArg (PhysicalCentralRows.physical v h) nm).trans (A m hm))
    have s0 : s≠0 := fun k => by rw [k,zero_mul] at ss;omega
    exact Int.ofNat.inj ((mul_right_inj' s0).mp e)
  have eq : (∑i∈P.image index,F (PhysicalCentralRows.physical v h i).natAbs)=∑n∈P,F n := by
    rw [sum_image inj]
    apply sum_congr rfl
    intro n hn
    rw [A n hn,Int.natAbs_mul]
    have s1 : s.natAbs=1 := by dsimp only [s,reflect];split <;> norm_num
    rw [s1,one_mul,Int.natAbs_natCast]
  rw [←eq]
  exact sum_le_sum_of_subset_of_nonneg range (fun i _ _ => positive _)

/-- A single sign suffices for the lower bound. Its consecutive physical
windows have disjoint point sets and use one true native root residue. -/
theorem lowerFromRows (v : ℤ) (h k len : ℕ) (hp : 0<h) (c T d : ℝ) (F : ℕ→ℝ)
    (positive : ∀m,0≤F m) (T4 : 4≤T)
    (d0 : 0≤d) (strip : ((k*len:ℕ):ℝ)≤T/32) (cover : T/64≤((k*len:ℕ):ℝ))
    (rows : ∀i<k,let R := PhysicalCentralRows.residue (reflect c*v) h
      ((len:ℝ)/h)*d/8≤∑n∈ProgressionSieve.progression (start c T len i+1) len h R,F n) :
    (1/512:ℝ)*d*(T/h)≤∑i∈GaussianSlice.window T h v c 4,F (PhysicalCentralRows.physical v h i).natAbs := by
  let R := PhysicalCentralRows.residue (reflect c*v) h
  let a := lower c T
  have inside (n : ℕ) (hn : n∈Ioc a (a+k*len)) :
      |((reflect c:ℤ):ℝ)*(n:ℝ)-c|≤4*T := (span T4 strip hn).2.1.trans (by linarith only [T4])
  have z := liftLower v h a (k*len) hp c T F positive inside
  dsimp only at z
  rw [splitRows a len k h R F] at z
  have q := sum_le_sum (s:=range k) (fun i hi => rows i (mem_range.mp hi))
  simp only [sum_const,card_range,nsmul_eq_mul] at q
  have cp := mul_le_mul_of_nonneg_right cover (mul_nonneg
    (div_nonneg d0 (Nat.cast_nonneg h : (0:ℝ)≤h)) (by norm_num : (0:ℝ)≤1/8))
  push_cast at cp
  refine (show (1/512:ℝ)*d*(T/h)≤(k:ℝ)*((len:ℝ)/h*d/8) from ?_).trans (q.trans z)
  exact (by ring : (1/512:ℝ)*d*(T/h)=(T/64)*(d/h*(1/8))).le.trans
    (cp.trans_eq (by ring))

def smallWidth (j k : ℕ) : ℝ := 1/(128*(j:ℝ)*(k:ℝ))

theorem mesh (j k : ℕ) (j2 : 2≤j) (kp : 0<k) (c T : ℝ) (u : ℝ) (up : 0<u) (uk : u≤k) :
    let f := smallWidth j k
    let X := 8*(j:ℝ)^11*T
    let len := PhysicalCentralRows.length ((j:ℝ)*(f*T))
    let A := 512*(j:ℝ)^11*(k:ℝ)
    |c|≤X/2 → 1≤f*T →
    4≤T ∧ T/64≤((k*len:ℕ):ℝ) ∧ ((k*len:ℕ):ℝ)≤T/32 ∧ 0<len ∧
    ∀i<k,let x := start c T len i
      0<x ∧ T/4≤(x:ℝ) ∧ ((x+len:ℕ):ℝ)≤X ∧
      1/A≤(len:ℝ)/x ∧ (len:ℝ)/x≤1/u ∧ ((x+len:ℕ):ℝ)≤(len:ℝ)*A := by
  intro f X len A center enough
  have jp : 0<(j:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le j2)
  have j2r : (2:ℝ)≤j := Nat.cast_le.mpr j2
  have j1 := one_le_pow₀ (n := 11) ((by norm_num : (1:ℝ)≤2).trans j2r)
  have kr : (0:ℝ)<k := Nat.cast_pos.mpr kp
  have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
  have fk : f=1/(128*(j:ℝ)*k) := rfl
  have S : 256*(k:ℝ)≤T := by
    rw [fk,one_div,mul_comm,←div_eq_mul_inv,one_le_div (mul_pos (mul_pos (by norm_num) jp) kr)] at enough
    exact (mul_le_mul_of_nonneg_right (show (256:ℝ)≤128*(j:ℝ) by linarith only [j2r]) kr.le).trans enough
  have T4 : 4≤T := (by nlinarith only [k1] : 4≤256*(k:ℝ)).trans S
  have Tp : 0<T := (by norm_num : (0:ℝ)<4).trans_le T4
  have X8 : 8*T≤X := by
    change 8*T≤8*(j:ℝ)^11*T
    nlinarith only [mul_le_mul_of_nonneg_right j1 Tp.le]
  have Q : (j:ℝ)*(f*T)=T/(128*(k:ℝ)) := by rw [fk];field_simp [jp.ne',kr.ne'] <;> ring
  have ell : len=⌈T/(64*(k:ℝ))⌉₊+2 := by
    dsimp only [len,PhysicalCentralRows.length]
    rw [Q,show 2*(T/(128*(k:ℝ)))=T/(64*(k:ℝ)) by ring]
  have lp : 0<len := by rw [ell];omega
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have a := Nat.le_ceil (T/(64*(k:ℝ)))
  have b := Nat.ceil_lt_add_one (div_nonneg Tp.le (mul_nonneg (by norm_num : (0:ℝ)≤64) kr.le))
  have low : T/(64*(k:ℝ))≤len := by rw [ell,Nat.cast_add];linarith only [a]
  have high : (len:ℝ)≤T/(64*(k:ℝ))+3 := by rw [ell,Nat.cast_add,Nat.cast_ofNat];linarith only [b]
  have allL : T/64≤((k*len:ℕ):ℝ) := by
    have eq : (k:ℝ)*(T/(64*(k:ℝ)))=T/64 := by field_simp [kr.ne'] <;> ring
    rw [Nat.cast_mul,←eq]
    exact mul_le_mul_of_nonneg_left low kr.le
  have allU : ((k*len:ℕ):ℝ)≤T/32 := by
    have z := mul_le_mul_of_nonneg_left high kr.le
    have eq : (k:ℝ)*(T/(64*(k:ℝ))+3)=T/64+3*(k:ℝ) := by field_simp [kr.ne'] <;> ring
    rw [eq] at z
    rw [Nat.cast_mul]
    linarith only [z,S]
  have AL : 0<A := mul_pos (mul_pos (by norm_num) (pow_pos jp _)) kr
  have XA : X≤(len:ℝ)*A := by
    have q := mul_le_mul_of_nonneg_right low AL.le
    have eq : (T/(64*(k:ℝ)))*A=X := by dsimp only [A,X];field_simp [kr.ne'] <;> ring
    rwa [eq] at q
  refine ⟨T4,allL,allU,lp,?_⟩
  intro i ik x
  have a0 : 0≤|c| +T/4 := by linarith only [abs_nonneg c,T4]
  have la : |c| +T/4≤(lower c T:ℝ) := Nat.le_ceil _
  have al : (lower c T:ℝ)< |c| +T/4+1 := Nat.ceil_lt_add_one a0
  have p : (lower c T:ℝ)≤x := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have q : T/4≤(x:ℝ) := by linarith only [la,p,abs_nonneg c]
  have xs : 0<x := Nat.cast_pos.mp ((div_pos Tp (by norm_num)).trans_le q)
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xs
  have bound : x+len≤lower c T+k*len := by
    dsimp only [x,start]
    rw [Nat.add_assoc,←Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right len ik) _
  have bx : ((x+len:ℕ):ℝ)≤X := by
    have q : ((x+len:ℕ):ℝ)≤(lower c T:ℝ)+((k*len:ℕ):ℝ) := by
      simpa only [Nat.cast_add] using (Nat.cast_le.mpr bound : ((x+len:ℕ):ℝ)≤((lower c T+k*len:ℕ):ℝ))
    linarith only [q,al,allU,center,X8,T4]
  have c1 : (x:ℝ)≤X := (Nat.cast_le.mpr (Nat.le_add_right x len)).trans bx
  have A1 : 1/A≤(len:ℝ)/x := by
    rw [div_le_div_iff₀ AL xr,one_mul]
    exact c1.trans XA
  have rel : (len:ℝ)/x≤1/u := by
    rw [div_le_div_iff₀ xr up,one_mul]
    have z : (k:ℝ)*(len:ℝ)≤T/32 := by simpa only [Nat.cast_mul] using allU
    have p := mul_le_mul_of_nonneg_left uk lr.le
    nlinarith only [z,p,q,Tp.le]
  exact ⟨xs,q,bx,A1,rel,bx.trans XA⟩

theorem overhead : ∀ᶠ N : ℕ in atTop,∀u : ℝ,rootScale N/10≤u → u≤3*rootScale N →
    let k := ⌈u⌉₊
    let A := 512*(N.size:ℝ)^11*(k:ℝ)
    2≤N.size ∧ 0<k ∧ u≤k ∧ 0<smallWidth N.size k ∧ smallWidth N.size k≤1 ∧
    0<A ∧ log A≤H N/2 ∧ log A≤TiltedLimits.eta u ∧ 44≤(TiltedPrimeBand.L u)^5 := by
  obtain ⟨a,price⟩ := eventually_atTop.mp (TiltedLimits.polylog 8400 1 (by norm_num : (0:ℝ)<3/5))
  filter_upwards [geometry,scaleTop.eventually_ge_atTop (max 1200 (10*a)),
    InputDegreeScale.logTop.eventually_ge_atTop 1,InputDegreeScale.sizeTop.eventually_ge_atTop 2,
    eventually_gt_atTop (0:ℕ)] with N geom huge input j2 np
  intro u ulo uhi k A
  let x := rootScale N
  let ℓ := TiltedPrimeBand.L u
  have xBig : 1200≤x := (le_max_left _ _).trans huge
  have x1 : 1≤x := (by norm_num : (1:ℝ)≤1200).trans xBig
  have xp : 0<x := zero_lt_one.trans_le x1
  have x3 : x^3=D N := by
    dsimp only [x,rootScale]
    rw [←rpow_natCast,←rpow_mul (zero_le_one.trans geom.1)]
    norm_num
  have uBig : 120≤u := by change x/10≤u at ulo;linarith only [ulo,xBig]
  have up : 0<u := (by norm_num : (0:ℝ)<120).trans_le uBig
  have ua : a≤u := by
    have h : 10*a≤x := (le_max_right _ _).trans huge
    linarith only [h,ulo]
  have kp : 0<k := Nat.cast_pos.mp (up.trans_le (Nat.le_ceil _))
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have jr : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have inv : 0<128*(N.size:ℝ)*k := mul_pos (mul_pos (by norm_num) jr) kr
  have j1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
  have inv1 : 1≤128*(N.size:ℝ)*k := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) j1) k1
  have fp : 0<smallWidth N.size k := div_pos zero_lt_one inv
  have f1 : smallWidth N.size k≤1 := (div_le_iff₀ inv).mpr (by simpa only [one_mul] using inv1)
  have Ap : 0<A := mul_pos (mul_pos (by norm_num) (pow_pos jr _)) kr
  have jBound : log (N.size:ℝ)≤3*lam N := by
    have k : (N.size:ℝ)≤3*log (N:ℝ) := by linarith only [logSize np,input]
    have z := log_le_log jr k
    rw [log_mul (by norm_num) (zero_lt_one.trans_le input).ne'] at z
    change _≤log 3+lam N at z
    linarith only [z,geom.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have xN : x≤log (N:ℝ) := by
    have Hx : x≤H N := le_mul_of_one_le_right xp.le geom.2.1
    have p := le_mul_of_one_le_left (xp.le.trans Hx) x1
    have q := le_mul_of_one_le_left ((xp.le.trans Hx).trans p) x1
    have id := rootIdentity geom.1 geom.2.1
    change x*(x*H N)=log (N:ℝ) at id
    exact Hx.trans (p.trans (q.trans_eq id))
  have kBound : log (k:ℝ)≤4*lam N := by
    have ceil := Nat.ceil_lt_add_one up.le
    change (k:ℝ)<u+1 at ceil
    have kx : (k:ℝ)≤4*x := by change u≤3*x at uhi;linarith only [ceil,uhi,x1]
    have s := log_le_log kr kx
    rw [log_mul (by norm_num) xp.ne'] at s
    have l := log_le_log xp xN
    change log x≤lam N at l
    linarith only [s,l,geom.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have cap : log A≤600*lam N := by
    dsimp only [A]
    rw [log_mul (mul_pos (by norm_num) (pow_pos jr _)).ne' kr.ne',log_mul (by norm_num) (pow_ne_zero _ jr.ne'),
      log_pow,Nat.cast_ofNat]
    linarith only [jBound,kBound,geom.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<512)]
  have capH : log A≤H N/2 := cap.trans (by
    have h := mul_le_mul_of_nonneg_right xBig (zero_le_one.trans geom.2.1)
    change 1200*lam N≤H N at h
    linarith only [h])
  have ℓ3 : 3≤ℓ := by
    have e1 : exp 1≤3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have e3 : exp 3≤27 := by
      rw [show (3:ℝ)=1+1+1 by norm_num,exp_add,exp_add]
      nlinarith only [mul_le_mul e1 e1 (exp_pos _).le (by norm_num : (0:ℝ)≤3),
        mul_le_mul (show exp 1*exp 1≤9 by nlinarith only [mul_le_mul e1 e1 (exp_pos _).le (by norm_num : (0:ℝ)≤3)])
          e1 (exp_pos _).le (by norm_num : (0:ℝ)≤9)]
    exact (le_log_iff_exp_le (show 0<8*u by positivity)).mpr (e3.trans (by linarith only [uBig]))
  have lx : log x≤2*ℓ := by
    have z := log_le_log xp (show x≤10*u by change x/10≤u at ulo;linarith only [ulo])
    rw [show 10*u=(5/4:ℝ)*(8*u) by ring,log_mul (by norm_num) (by positivity : (8*u)≠0)] at z
    change log x≤log (5/4)+ℓ at z
    linarith only [z,ℓ3,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]
  have lN : L N≤7*ℓ := by
    change log (2*D N)≤7*ℓ
    rw [←x3,log_mul (by norm_num) (pow_ne_zero _ xp.ne'),log_pow,Nat.cast_ofNat]
    linarith only [lx,ℓ3,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have e : 8400*ℓ≤TiltedLimits.eta u := by simpa only [pow_one,TiltedLimits.eta] using price u ua
  have capη : log A≤TiltedLimits.eta u := cap.trans ((by
    linarith only [geom.2.2.1,lN] : 600*lam N≤8400*ℓ).trans e)
  have five : 44≤ℓ^5 := (by norm_num : (44:ℝ)≤3^5).trans (pow_le_pow_left₀ (by norm_num) ℓ3 _)
  exact ⟨j2,kp,Nat.le_ceil _,fp,f1,Ap,capH,capη,five⟩

end OriginalMainOrdinaryWindows

#print axioms OriginalMainOrdinaryWindows.lowerFromRows

#print axioms OriginalMainOrdinaryWindows.mesh

#print axioms OriginalMainOrdinaryWindows.overhead
