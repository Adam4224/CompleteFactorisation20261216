module

public import SaddleVariation
public import MarkedSaddle
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-! Astra 6.2. The one-step smooth-number ratio theorem is used only at
factors at most y. The finite transfer to every divided endpoint uses
the verified curvature of the actual Euler-product saddle. -/
namespace SmoothRatios
open Finset Real DyadicSaddle
open scoped BigOperators Classical

noncomputable def Ψ (y : ℕ) (x : ℝ) : ℝ := (Nat.smoothNumbersUpTo ⌊x⌋₊ (y+1)).card
noncomputable def logΨ (y : ℕ) (t : ℝ) := Real.log (Ψ y (Real.exp t))

theorem positive {y : ℕ} {x : ℝ} (h : 1≤x) : 0<Ψ y x := by
  have sm : 1∈Nat.smoothNumbers (y+1) := Nat.mem_smoothNumbers'.mpr
    (fun p prime dvd => (prime.ne_one (Nat.eq_one_of_dvd_one dvd)).elim)
  have mem : 1∈Nat.smoothNumbersUpTo ⌊x⌋₊ (y+1) := Nat.mem_smoothNumbersUpTo.mpr
    ⟨(Nat.one_le_floor_iff _).mpr h,sm⟩
  unfold Ψ
  exact_mod_cast Finset.card_pos.mpr ⟨1,mem⟩

theorem actualInterval (y x len d : ℕ) :
    ((ScalarPopulations.segment y x len d).card:ℝ) =
      Ψ y (((x+len:ℕ):ℝ)/d)-Ψ y ((x:ℝ)/d) := by
  let A := Nat.smoothNumbersUpTo (x/d) (y+1)
  let B := Nat.smoothNumbersUpTo ((x+len)/d) (y+1)
  have sub : A⊆B := fun n hn => Nat.mem_smoothNumbersUpTo.mpr
    ⟨(Nat.mem_smoothNumbersUpTo.mp hn).1.trans (Nat.div_le_div_right (Nat.le_add_right _ _)),
      (Nat.mem_smoothNumbersUpTo.mp hn).2⟩
  have eq : ScalarPopulations.segment y x len d = B \ A := by
    ext n
    change n ∈ (Finset.Ioc (x/d) ((x+len)/d)).filter (SmoothIntervals.smooth y) ↔ n ∈ B \ A
    rw [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_sdiff]
    simp only [A,B,Nat.mem_smoothNumbersUpTo,SmoothIntervals.smooth]
    constructor
    · rintro ⟨⟨lo,hi⟩,sm⟩
      exact ⟨⟨hi,sm⟩,fun h => (Nat.not_le_of_lt lo) h.1⟩
    · rintro ⟨⟨hi,sm⟩,lo⟩
      exact ⟨⟨Nat.lt_of_not_ge (fun h => lo ⟨h,sm⟩),hi⟩,sm⟩
  rw [eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  simp only [Ψ,Nat.floor_div_eq_div,A,B]

noncomputable def saddle (e : ℕ) (t : ℝ) : ℝ := if h : ∃b∈Set.Icc (3/4:ℝ) 1, pressure (2^e) b=t
  then Classical.choose h else 1

theorem parameter (e : ℕ) (wide : 64≤e) (t : ℝ)
    (low : 2048*Real.log ((2^e:ℕ):ℝ)≤t)
    (hi : 8*(t/Real.log ((2^e:ℕ):ℝ))≤tilt (band e) (3/4)) :
    saddle e t∈Set.Icc (3/4:ℝ) 1 ∧ pressure (2^e) (saddle e t)=t := by
  let y : ℕ := 2^e
  have yp : 1<y := one_lt_pow₀ (by decide) (by omega : e≠0)
  have ly := Real.log_pos (show 1<(y:ℝ) by exact_mod_cast yp)
  have h := existsSaddle e wide (t/Real.log y) ((le_div_iff₀ ly).mpr low) hi
  change ∃ b∈Set.Icc (3/4:ℝ) 1,pressure y b=t/Real.log y*Real.log y at h
  rw [div_mul_cancel₀ _ ly.ne'] at h
  rw [saddle,dif_pos h]
  exact Classical.choose_spec h

/-- The local input is a log form of the single-factor HT ratio, at
actual smooth prefix values and at the saddle of the smaller endpoint. -/
theorem telescope (e : ℕ) (wide : 64≤e) (a J ε : ℝ) (jz : 0≤J) (ez : 0≤ε)
    (low : 2048*Real.log ((2^e:ℕ):ℝ)≤a)
    (hi : 8*((a+J)/Real.log ((2^e:ℕ):ℝ))≤tilt (band e) (3/4)) :
    let y : ℕ := 2^e
    let L := Real.log y
    (∀ t∈Set.Icc a (a+J), ∀v∈Set.Icc (0:ℝ) L, t+v≤a+J →
      |logΨ y (t+v)-logΨ y t-v*saddle e t|≤ε) →
    |logΨ y (a+J)-logΨ y a-J*saddle e (a+J)|≤(1+J/L)*ε+128*J^2/(a*L) := by
  intro y L ht
  have yp : 1<y := one_lt_pow₀ (by decide) (by omega : e≠0)
  have ly : 0<L := Real.log_pos (show 1<(y:ℝ) by exact_mod_cast yp)
  have ap : 0<a := (mul_pos (by norm_num : (0:ℝ)<2048) ly).trans_le low
  let n := ⌊J/L⌋₊+1
  let v := J/(n:ℝ)
  let t (i : ℕ) := a+(i:ℝ)*v
  have np : 0<(n:ℝ) := by dsimp [n]; positivity
  have vz : 0≤v := div_nonneg jz np.le
  have nv : (n:ℝ)*v=J := by dsimp only [v];field_simp
  have fl := Nat.lt_floor_add_one (J/L)
  have fl' := Nat.floor_le (div_nonneg jz ly.le)
  have nr : (n:ℝ)≤1+J/L := by dsimp only [n];push_cast;linarith
  have vl : v≤L := by
    apply (div_le_iff₀ np).mpr
    have small : J/L≤(n:ℝ) := by dsimp only [n];push_cast;exact fl.le
    linarith only [(div_le_iff₀ ly).mp small]
  have tn : t n=a+J := by dsimp only [t];rw [nv]
  have t0 : t 0=a := by simp [t]
  have tr (i : ℕ) (ine : i≤n) : t i∈Set.Icc a (a+J) := by
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) vz),add_le_add_right
      ((mul_le_mul_of_nonneg_right (show (i:ℝ)≤n by exact_mod_cast ine) vz).trans nv.le) a⟩
  have para (u) (hu : u∈Set.Icc a (a+J)) := parameter e wide u (low.trans hu.1)
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu.2 ly.le) (by norm_num : (0:ℝ)≤8)).trans hi)
  have last := para (a+J) ⟨by linarith,le_rfl⟩
  let R := 128*J/(a*L)
  have pt (i) (ii : i∈range n) : |logΨ y (t (i+1))-logΨ y (t i)-v*saddle e (a+J)|≤ε+v*R := by
    have hi' := mem_range.mp ii
    have inside := tr i hi'.le
    have next : t (i+1)=t i+v := by dsimp only [t];push_cast;ring
    have short := ht _ inside v ⟨vz,vl⟩ (next ▸ (tr (i+1) hi').2)
    have act := para _ inside
    have lower : min (t i) (a+J)=t i := min_eq_left inside.2
    have lip := SaddleVariation.lipschitz e wide
      ⟨(by norm_num : (1/2:ℝ)≤3/4).trans act.1.1,act.1.2⟩
      ⟨(by norm_num : (1/2:ℝ)≤3/4).trans last.1.1,last.1.2⟩
      (t i) (a+J) act.2 last.2 (by rw [lower];exact low.trans inside.1)
    rw [lower,abs_of_nonpos (sub_nonpos.mpr inside.2)] at lip
    change |saddle e (t i)-saddle e (a+J)| * t i*L≤128* -(t i-(a+J)) at lip
    have diff : |saddle e (t i)-saddle e (a+J)|≤R := by
      apply (le_div_iff₀ (mul_pos ap ly)).mpr
      have pay := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left inside.1 (abs_nonneg (saddle e (t i)-saddle e (a+J)))) ly.le
      nlinarith only [lip,pay,inside.1]
    have mul := mul_le_mul_of_nonneg_left diff vz
    have am : |v*(saddle e (t i)-saddle e (a+J))|≤v*R := by rwa [abs_mul,abs_of_nonneg vz]
    have adds := (abs_add_le (logΨ y (t i+v)-logΨ y (t i)-v*saddle e (t i))
      (v*(saddle e (t i)-saddle e (a+J)))).trans (add_le_add short am)
    rw [next]
    rw [show logΨ y (t i+v)-logΨ y (t i)-v*saddle e (a+J)=
      logΨ y (t i+v)-logΨ y (t i)-v*saddle e (t i)+v*(saddle e (t i)-saddle e (a+J)) by ring]
    exact adds
  have all := (abs_sum_le_sum_abs (fun i => logΨ y (t (i+1))-logΨ y (t i)-v*saddle e (a+J)) (range n)).trans (sum_le_sum pt)
  rw [sum_sub_distrib,sum_range_sub (fun i => logΨ y (t i)) n,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_assoc,nv,tn,t0] at all
  apply all.trans
  rw [mul_add,← mul_assoc,nv]
  have er := mul_le_mul_of_nonneg_right nr ez
  dsimp only [R]
  nlinarith only [er,show J*(128*J/(a*L))=128*J^2/(a*L) by ring]

end SmoothRatios
#print axioms SmoothRatios.actualInterval
#print axioms SmoothRatios.parameter
#print axioms SmoothRatios.telescope
