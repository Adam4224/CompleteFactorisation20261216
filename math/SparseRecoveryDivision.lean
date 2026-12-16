module

public import SparseRecoveryCodec
public import SparseForwardEuclid

@[expose] public section

/-! Astra 6.2. Executable long division over the binary scalar field.
The number of shifts is computed from true leading degree, so stored
trailing zeroes do not inflate the total quotient charge in Euclid. -/
namespace SparseRecoveryDivision
open Polynomial SparseSolverField SparseBitPolynomial SparseBitField SparseSequentialBits
open SparseRecoveryCodec
open scoped Polynomial

def eliminate {k : ℕ} (f : Word) (d j : ℕ) (b : PolyTape k) (inv : Code k)
    (a : PolyTape k) : Code k × PolyTape k :=
  let c := prod f (a.getD (d+j) 0) inv
  (c, plus a (shift j (scale f c b)))

def loop {k : ℕ} (f : Word) (d : ℕ) (b : PolyTape k) (inv : Code k) :
    ℕ→PolyTape k→PolyTape k × PolyTape k
  | 0,a => ([],a.take d)
  | i+1,a =>
    let (c,last) := eliminate f d i b inv a
    let (lower,rem) := loop f d b inv i last
    (lower++[c],rem)

def steps {k : ℕ} (a : PolyTape k) (d : ℕ) : ℕ :=
  match degree? a with
  | none => 0
  | some e => e+1-d

def divide {k : ℕ} (f : Word) (a b : PolyTape k) : PolyTape k × PolyTape k :=
  match degree? b with
  | none => ([],a)
  | some d =>
    let b := b.take (d+1)
    let inv := inverseCode f (b.getD d 0)
    loop f d b inv (steps a d) a

theorem quotient_length {k : ℕ} (f : Word) (d : ℕ) (b : PolyTape k) (inv : Code k)
    (i : ℕ) (a : PolyTape k) : (loop f d b inv i a).1.length=i := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => simp only [loop,ih,List.length_append,List.length_cons,List.length_nil]

variable {k : ℕ} (s : Seed k)

theorem interpret_append (a : PolyTape k) (c : Code k) :
    interpret s (a++[c])=interpret s a+X^a.length*C (s.codec c) := by
  induction a with
  | nil => simp [interpret]
  | cons x xs ih =>
    change interpret s (x::(xs++[c]))=_
    simp only [List.length_cons,interpret,ih,pow_succ',mul_add]
    ring

theorem eliminate_eq {d j : ℕ} {b a : PolyTape k} {inv : Code k} :
    interpret s (eliminate (seedWord s) d j b inv a).2 =
      interpret s a - (X^j*C (s.codec (eliminate (seedWord s) d j b inv a).1))*interpret s b := by
  simp only [eliminate,interpret_sub,interpret_shift,interpret_scale,mul_assoc]

theorem eliminate_small {d j : ℕ} {b a : PolyTape k} {inv : Code k}
    (deg : (interpret s b).degree=d) (leadInv : s.codec inv*((interpret s b).coeff d)=1)
    (small : (interpret s a).degree<((d+(j+1):ℕ):WithBot ℕ)) :
    (interpret s (eliminate (seedWord s) d j b inv a).2).degree<((d+j:ℕ):WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [eliminate_eq,mul_assoc,coeff_sub,coeff_X_pow_mul', if_pos (by omega : j≤ i),coeff_C_mul]
  rcases eq_or_lt_of_le hi with eq|strict
  · subst i
    rw [show d+j-j=d by omega]
    simp only [eliminate,codec_prod,←coeff_interpret,mul_assoc,leadInv,mul_one,sub_self]
  · have bZero : (interpret s b).coeff (i-j)=0 := by
      apply coeff_eq_zero_of_degree_lt
      rw [deg]
      exact WithBot.coe_lt_coe.mpr (show d < i - j by omega)
    rw [(degree_lt_iff_coeff_zero _ _).mp small i (by omega),bZero,mul_zero,sub_zero]

theorem step_fits (a : PolyTape k) (d : ℕ) :
    (interpret s a).degree<((d+steps a d:ℕ):WithBot ℕ) := by
  rw [←degree_value]
  cases r : degree? a with
  | none =>
    change (⊥:WithBot ℕ)<_
    exact WithBot.bot_lt_coe _
  | some e =>
    change (e:WithBot ℕ)<_
    simp only [steps,r]
    exact WithBot.coe_lt_coe.mpr (show e<d+(e+1-d) by omega)

theorem loop_spec {d : ℕ} {b : PolyTape k} {inv : Code k}
    (deg : (interpret s b).degree=d) (leadInv : s.codec inv*((interpret s b).coeff d)=1)
    (n : ℕ) (a : PolyTape k) (small : (interpret s a).degree<((d+n:ℕ):WithBot ℕ)) :
    let o := loop (seedWord s) d b inv n a
    interpret s a=interpret s o.1*interpret s b+interpret s o.2 ∧
      (interpret s o.2).degree<d := by
  induction n generalizing a with
  | zero =>
    have fit : (interpret s a).degree<d := by simpa only [add_zero] using small
    dsimp only [loop]
    rw [interpret_take s fit,interpret,zero_mul,zero_add]
    exact ⟨rfl,fit⟩
  | succ j ih =>
    let e := eliminate (seedWord s) d j b inv a
    let low := loop (seedWord s) d b inv j e.2
    have fit : (interpret s e.2).degree<((d+j:ℕ):WithBot ℕ) :=
      eliminate_small s deg leadInv small
    obtain ⟨old,short⟩ := ih e.2 fit
    change interpret s e.2=interpret s low.1*interpret s b+interpret s low.2 at old
    change interpret s a=interpret s (low.1++[e.1])*interpret s b+interpret s low.2 ∧
      (interpret s low.2).degree<d
    refine ⟨?_,short⟩
    have size : low.1.length=j := quotient_length _ _ _ _ _ _
    rw [interpret_append,size]
    have next : interpret s e.2 = _ := eliminate_eq s
    rw [next] at old
    linear_combination old

private theorem div_unique {a b q r : s.Scalar[X]}
    (nonzero : b≠0) (equation : a=q*b+r) (small : r.degree<b.degree) :
    q=a/b ∧ r=a%b := by
  have actual := EuclideanDomain.div_add_mod a b
  have diff : (q-a/b)*b=(a%b)-r := by linear_combination -actual-equation
  have remSmall : ((a%b)-r).degree<b.degree :=
    (degree_sub_le _ _).trans_lt (max_lt (EuclideanDomain.mod_lt _ nonzero) small)
  have same : q-a/b=0 := by
    by_contra nz
    have qnonneg : (0:WithBot ℕ)≤(q-a/b).degree := by rw [degree_eq_natDegree nz]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have room : b.degree≤((q-a/b)*b).degree := by
      rw [degree_mul]
      simpa only [zero_add] using add_le_add_left qnonneg b.degree
    rw [diff] at room
    exact (not_lt_of_ge room) remSmall
  have qeq := sub_eq_zero.mp same
  have req : r=a%b := by rw [qeq] at equation; linear_combination -actual-equation
  exact ⟨qeq,req⟩

theorem divide_correct (pos : 0<k) (a b : PolyTape k) :
    let o := divide (seedWord s) a b
    interpret s o.1=interpret s a / interpret s b ∧
      interpret s o.2=interpret s a % interpret s b := by
  cases h : degree? b with
  | none =>
    have hz : (interpret s b).degree=⊥ := (degree_value s b).symm.trans h
    simp [divide,h,degree_eq_bot.mp hz,interpret]
  | some d =>
    have hb : (interpret s b).degree=(d:WithBot ℕ) := (degree_value s b).symm.trans h
    have nz : interpret s b≠0 := by
      intro z
      rw [z,degree_zero] at hb
      cases hb
    let trimmed := b.take (d+1)
    let inv := inverseCode (seedWord s) (trimmed.getD d 0)
    have cut : interpret s trimmed=interpret s b := by
      apply interpret_take
      rw [hb]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    have deg : (interpret s trimmed).degree=d := by rw [cut,hb]
    have lead : s.codec inv*((interpret s trimmed).coeff d)=1 := by
      have exactd : (interpret s b).natDegree=d := natDegree_eq_of_degree_eq_some hb
      have coeffne : (interpret s b).coeff d≠0 := by
        rw [←exactd,←leadingCoeff]
        exact leadingCoeff_ne_zero.mpr nz
      change s.codec (inverseCode (seedWord s) (trimmed.getD d 0))*_=_
      rw [codec_inverse s pos,←coeff_interpret,cut,inv_mul_cancel₀ coeffne]
    have spec := loop_spec s deg lead (steps a d) a (step_fits s a d)
    dsimp only at spec
    rw [cut] at spec
    have remSmall := spec.2
    rw [←hb] at remSmall
    have res := div_unique s nz spec.1 remSmall
    simpa only [divide,h] using res

end SparseRecoveryDivision
#print axioms SparseRecoveryDivision.divide_correct
