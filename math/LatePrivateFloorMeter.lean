module

public import LateMainSourceWork
public import LateMainSourceFloorLink

@[expose] public section

/-! Astra 6.2. Costing of the actual reached source list. Factor and
failure stops retain the work of the last reached source without
charging any subsequent source. -/

noncomputable section
namespace LatePrivateFloorMeter

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainPrivateScreenReports (State)
open LatePrivatePhysicalSearch (Coins Addresses)
open PrivateFactorSearchLoop (slot consReturned)
open LateMainSourceWork (metered meteredExact chargeAmount)
open LateMainSourceFloorRecursion (descend)
open scoped Classical
set_option maxRecDepth 25500
set_option maxHeartbeats 14000000

def execute (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) :
    (fs : SmallPart.Factors)→Addresses k N Q r fs→ℝ×Outcome N (List ((ℕ×ℕ)×Word))
  | [],_ => (0,.row [])
  | pe::ps,(t,ts) =>
    let i:=slot N pe.1
    let row:=metered k N i n pe.1 Q r f xs bad (descend k N n Q r f xs bad i) t
    let c:=chargeAmount k N C d i row.1
    match row.2.2 with
    | .failed => (c,.failed)
    | .factor d h => (c,.factor d h)
    | .row w =>
      let out:=execute k N n Q r f xs bad C d ps ts
      (c+out.1,consReturned pe w out.2)

theorem result (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) :
    ∀fs (t : Addresses k N Q r fs),
      (execute k N n Q r f xs bad C d fs t).2=PrivateFactorSearchLoop.run (LatePrivateSourceList.Block k N Q r (Coins k N Q r))
        (fun p b=>LateMainSourceFloor.run k N (slot N p) n p Q r f xs bad
          (descend k N n Q r f xs bad (slot N p)) b) fs t := by
  intro fs
  induction fs with
  | nil => intro t; rfl
  | cons pe ps ih =>
    rintro ⟨u,us⟩
    let i:=slot N pe.1
    have e := (meteredExact k N i n pe.1 Q r f xs bad (descend k N n Q r f xs bad i) u).1
    let p := LateMainSourceFloor.run k N i n pe.1 Q r f xs bad (descend k N n Q r f xs bad i) u
    change (metered k N i n pe.1 Q r f xs bad (descend k N n Q r f xs bad i) u).2.2=p at e
    let D:=LatePrivateSourceList.Block k N Q r (Coins k N Q r)
    let old : ∀p : ℕ,D p→Outcome N Word := fun j b=>
      LateMainSourceFloor.run k N (slot N j) n j Q r f xs bad (descend k N n Q r f xs bad (slot N j)) b
    have head : old pe.1 u=p := rfl
    change (execute k N n Q r f xs bad C d (pe::ps) (u,us)).2=PrivateFactorSearchLoop.run D old (pe::ps) (u,us)
    simp only [execute,PrivateFactorSearchLoop.run,head]
    rw [e]
    cases p with
    | failed => rfl
    | factor _ _ => rfl
    | row w => exact congrArg (consReturned pe w) (ih us)
theorem within {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀{n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (fs : SmallPart.Factors) (t : Addresses k N Q r fs),
      (execute k N n Q r f xs bad C d fs t).1≤(fs.length:ℝ)*exp ((960/1000:ℝ)*H N) := by
  filter_upwards [LateMainSourceWork.charged late C d] with N charged
  intro n Q r f xs bad fs
  induction fs with
  | nil => intro _; simp [execute]
  | cons pe ps ih =>
    rintro ⟨u,us⟩
    let i:=slot N pe.1
    let row:=metered k N i n pe.1 Q r f xs bad (descend k N n Q r f xs bad i) u
    have m := (meteredExact k N i n pe.1 Q r f xs bad (descend k N n Q r f xs bad i) u).2
    have p := charged i row.1 m.1 m.2.1 m.2.2
    have tail := ih us
    have X := (exp_pos ((960/1000:ℝ)*H N)).le
    let c:=chargeAmount k N C d i row.1
    let out:=execute k N n Q r f xs bad C d ps us
    change ((match row.2.2 with
      | .failed => (c, .failed)
      | .factor b h => (c, .factor b h)
      | .row w => (c+out.1,consReturned pe w out.2) : ℝ×Outcome N (List ((ℕ×ℕ)×Word)))).1≤_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    have rest : 0≤(ps.length:ℝ)*exp ((960/1000:ℝ)*H N) := mul_nonneg (Nat.cast_nonneg _) X
    cases row.2.2 with
    | failed => exact p.trans (le_add_of_nonneg_left rest)
    | factor _ _ => exact p.trans (le_add_of_nonneg_left rest)
    | row _ =>
      calc
        _ ≤ exp ((960/1000:ℝ)*H N)+(ps.length:ℝ)*exp ((960/1000:ℝ)*H N) := add_le_add p tail
        _ = _ := add_comm _ _
private theorem factorsValue (fs : SmallPart.Factors) (ok : ∀pe∈fs,pe.1.Prime ∧ 0<pe.2) :
    2^fs.length≤SmallPart.value fs := by
  induction fs with
  | nil => exact le_rfl
  | cons pe ps ih =>
    have ⟨prime,pos⟩ := ok pe (List.mem_cons_self ..)
    have head : 2≤pe.1^pe.2 := prime.two_le.trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right prime.pos pos)
    have tail := ih (fun e he=>ok e (List.mem_cons_of_mem _ he))
    rw [List.length_cons,pow_succ,Nat.mul_comm (2^ps.length)]
    exact Nat.mul_le_mul head tail

theorem length {a : ℕ} (st : State a) : st.factors.length≤a.size := by
  have p := factorsValue st.factors st.valid
  have pa : SmallPart.value st.factors≤a := by
    conv_rhs => rw [←st.product]
    exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ st.remaining_pos)
  exact (Nat.lt_size.mpr (p.trans pa)).le

theorem state {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀{n Q r a : ℕ} (f : FieldIncidences.Form (n+2))
      (xs : List (Option ℤ)) (bad : ℤ) (st : State a) (t : Addresses k N Q r st.factors),
    a≤N →
    (execute k N n Q r f xs bad C d st.factors t).1≤exp ((1921/2000:ℝ)*H N) := by
  filter_upwards [within late C d,LateInternalOverhead.polynomial (1/2000) 1 (by norm_num) (by norm_num) 1]
    with N cap overhead
  intro n Q r a f xs bad st t ha
  have h : (st.factors.length:ℝ)≤(N.size:ℝ)+1 := by
    have s := (length st).trans (Nat.size_le_size ha)
    exact (Nat.cast_le.mpr s).trans (by linarith)
  have Hh : (st.factors.length:ℝ)≤exp ((1/2000:ℝ)*H N) := h.trans (by simpa only [pow_one,one_mul] using overhead)
  refine (cap f xs bad st.factors t).trans ?_
  calc
    _ ≤ exp ((1/2000:ℝ)*H N)*exp ((960/1000:ℝ)*H N) :=
      mul_le_mul_of_nonneg_right Hh (exp_pos _).le
    _ = _ := by rw [←exp_add];congr 1;ring

end LatePrivateFloorMeter
set_option linter.hashCommand false in
#print axioms LatePrivateFloorMeter.state
