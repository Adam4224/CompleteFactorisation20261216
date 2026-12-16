module

public import PhysicalUnmarkedMainGuard

@[expose] public section

/-! Astra 6.2. The joint rational and coefficient experiment on a finite unmarked source. -/
noncomputable section
namespace PhysicalUnmarkedLaw
open FiniteExpectation Finset FifthIncoming OriginalFieldLaw
open scoped Classical BigOperators
set_option maxHeartbeats 1100000

def rational (M : ℕ) (pos : 0<envSize M) : Law (ℕ×ℕ) where
  support := (fieldPrimes M) ×ˢ (offsets M)
  weight _ := 1/envSize M
  positive _ _ := div_nonneg zero_le_one pos.le
  total := by
    simp only [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]
    change envSize M*(1/envSize M)=1
    field_simp [pos.ne']

theorem rationalMean (M : ℕ) (pos : 0<envSize M) (f : ℕ→ℕ→ℝ) :
    (rational M pos).mean (fun t=>f t.1 t.2)=originalMean M f := by
  simp only [Law.mean,rational,originalMean,←mul_sum,Finset.sum_product]
  ring

theorem integrate {Ω : Type*} (P : Law Ω) (M : ℕ) (pos : 0<envSize M) (f : ℕ→ℕ→Ω→ℝ) :
    (joint (rational M pos) (fun _=>P)).mean (fun z=>f z.1.1 z.1.2 z.2)=
      originalMean M (fun Q r=>P.mean (f Q r)) := by
  rw [jointMean]
  exact rationalMean M pos (fun Q r=>P.mean (f Q r))

theorem retain {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (Z : Ω→ℝ)
    (C : ℝ) (cp : 0<C) (mp : 0<P.mean Z) (ap : 0<P.prob A)
    (square : P.mean (fun x=>(Z x)^2)/(P.mean Z)^2≤C)
    (price : 1-P.prob A≤1/(4*C)) :
    P.mean Z/2≤(conditioned P A).mean Z ∧
    (conditioned P A).mean (fun x=>(Z x)^2)/((conditioned P A).mean Z)^2≤4*C := by
  let μ:=P.mean Z
  let a:=P.prob A
  let t:=C*μ
  have tp : 0<t:=mul_pos cp mp
  let S:=P.mean (fun x=>(Z x)^2)
  let X:=P.mean (keep A Z)
  let B:=fun x=>¬A x
  have complement:=AcceptedCountTransfer.complement P A
  have a1 : a≤1:=(P.mono (g:=fun _=>1) (fun _ _=>by split <;> norm_num)).trans_eq (P.mean_const 1)
  have zsum : X+P.mean (keep B Z)=μ:=by
    rw [←P.mean_add];apply P.congr;intro x _;by_cases h : A x <;> simp [keep,B,h]
  have debt:=P.mono (f:=keep B Z) (g:=fun x=>(1/(4*t))*(Z x)^2+t*(if B x then 1 else 0))
    (fun x _=>by by_cases h : B x
                 · simp only [keep,if_pos h,mul_one]
                   apply (mul_le_mul_iff_right₀ (show 0<4*t by positivity)).mp
                   have cancel : 4*t*((1/(4*t))*(Z x)^2+t)=(Z x)^2+4*t^2:=by field_simp [tp.ne']
                   rw [cancel];nlinarith only [sq_nonneg (Z x-2*t)]
                 · simp only [keep,if_neg h,mul_zero,add_zero];exact mul_nonneg (by positivity) (sq_nonneg _))
  rw [P.mean_add,P.mean_scale,P.mean_scale] at debt
  have beq : P.mean (fun x=>if B x then 1 else 0)=P.prob B:=by
    apply P.congr
    intro x _
    split_ifs <;> rfl
  rw [beq] at debt
  have sb : S≤C*μ^2:=(div_le_iff₀ (sq_pos_of_pos mp)).mp square
  have lb : P.prob B≤1/(4*C):=by linarith only [complement,price]
  have paid : (1/(4*t))*S+t*P.prob B≤μ/2:=calc
    _ ≤ (1/(4*t))*(C*μ^2)+t*(1/(4*C)):=add_le_add
      (mul_le_mul_of_nonneg_left sb (by positivity)) (mul_le_mul_of_nonneg_left lb tp.le)
    _ = _:=by dsimp only [t];field_simp [cp.ne',mp.ne'];ring
  have xlow : μ/2≤X:=by linarith only [zsum,debt,paid]
  have xp : 0<X:=(half_pos mp).trans_le xlow
  have meanEq : (conditioned P A).mean Z=X/a:=(eq_div_iff ap.ne').mpr
    ((mul_comm _ _).trans (conditionalIntegral P A Z))
  have upper := AcceptedCountTransfer.square_restriction P A Z
  have ul : (conditioned P A).mean (fun x=>(Z x)^2)≤S/a:=(le_div_iff₀ ap).mpr
    ((mul_comm _ _).le.trans upper)
  rw [meanEq]
  refine ⟨xlow.trans ((le_div_iff₀ ap).mpr (mul_le_of_le_one_right xp.le a1)),?_⟩
  have sq := pow_le_pow_left₀ (half_pos mp).le xlow 2
  calc _ ≤ (S/a)/(X/a)^2:=div_le_div_of_nonneg_right ul (sq_nonneg _)
       _ = (S*a)/X^2:=by field_simp [ap.ne',xp.ne']
       _ ≤ 4*C:=by
          apply (div_le_iff₀ (sq_pos_of_pos xp)).mpr
          have s0 : 0≤S:=P.mean_nonneg (fun _ _=>sq_nonneg _)
          have n:=mul_le_of_le_one_right s0 a1
          nlinarith only [n,sb,mul_le_mul_of_nonneg_left sq cp.le]

end PhysicalUnmarkedLaw
#print axioms PhysicalUnmarkedLaw.integrate
#print axioms PhysicalUnmarkedLaw.retain
