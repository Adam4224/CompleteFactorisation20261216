module

public import PhysicalLateMainAssembly

@[expose] public section

/-! Astra 6.2. The terminal field-prime guard on the original finite marked law. -/
noncomputable section
namespace LateInternalGuard
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthOwnRationalPopulation (mainRanges scaleTop timeTop rationalBits workScale)
open FifthIncomingPublic (markedMean)
open PhysicalLateMainAssembly (Word nonunit)
open PhysicalLateCountArithmetic (exceeds)
open NativeWeightedPooledCentre (primeBias)
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem cutoff : ∀ᶠ N : ℕ in atTop,y N≤2^topBits N:=by
  filter_upwards [mainRanges,scaleTop.eventually_ge_atTop 4000,timeTop.eventually_ge_atTop 0] with N r x h
  have d : 4000*H N≤workScale N:=mul_le_mul_of_nonneg_right x h
  have l : log ((y N:ℕ):ℝ)≤1100*H N:=r.2.2.2.2.2.2.2
  have g : log ((y N:ℕ):ℝ)≤log (((2^topBits N:ℕ)):ℝ):=by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    linarith only [l,r.1,d,h]
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))) (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))).mp g)

theorem square {N n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form n)
    (c : ℝ) (cp : 0<c) (field : 32≤M) (X S : Word q) :
    let ν:=markedMean u M f (q:=q)
    let Z:=fun (Q r : ℕ) t xs=>if IsUnit (Q:ZMod N) then X Q r t xs else 0
    ν (fun Q r t xs=>(Z Q r t xs-c*primeBias M Q)^2)≤c^2*(
      2*ν (fun Q r t xs=>(X Q r t xs/c-S Q r t xs/c)^2)+
      2*ν (fun Q r t xs=>(S Q r t xs/c-primeBias M Q)^2)+
      4*ν (fun Q _ _ _=>nonunit N Q)):=by
  intro ν Z
  let U:=fun Q r t xs=>(X Q r t xs/c-S Q r t xs/c)^2
  let V:=fun Q r t xs=>(S Q r t xs/c-primeBias M Q)^2
  have t:=FifthIncomingPublic.orderedOnMarks u M f (fun Q r t xs=>(Z Q r t xs-c*primeBias M Q)^2)
    (fun Q r t xs=>c^2*(2*U Q r t xs+2*V Q r t xs+4*nonunit N Q)) (by
      intro Q hQ r _ t xs _
      have b:=NativeJointRoutedBound.bias field hQ
      let x:=X Q r t xs/c
      let s:=S Q r t xs/c
      let v:=primeBias M Q
      have id : X Q r t xs=c*x:=by dsimp only [x];field_simp [cp.ne']
      by_cases g : IsUnit (Q:ZMod N)
      · simp only [Z,nonunit,if_pos g,mul_zero,add_zero]
        change (X Q r t xs-c*v)^2≤c^2*(2*(x-s)^2+2*(s-v)^2)
        rw [id,←mul_sub,mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg ((x-s)-(s-v))]) (sq_nonneg _)
      · simp only [Z,nonunit,if_neg g,zero_sub,neg_sq,mul_pow,mul_one]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have vb:=pow_le_pow_left₀ (zero_le_one.trans b.1) b.2 2
        change v^2≤2*(x-s)^2+2*(s-v)^2+4
        linarith only [vb,sq_nonneg (x-s),sq_nonneg (s-v)])
  rw [FifthIncomingPublic.scaleOnMarks,FifthIncomingPublic.addOnMarks,FifthIncomingPublic.addOnMarks,
    FifthIncomingPublic.scaleOnMarks,FifthIncomingPublic.scaleOnMarks,FifthIncomingPublic.scaleOnMarks] at t
  exact t

theorem tail {N n q M : ℕ} [NeZero q] (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form n)
    (c : ℝ) (cp : 0<c) (X S : Word q) :
    let ν:=markedMean u M f (q:=q)
    let Z:=fun (Q r : ℕ) t xs=>if IsUnit (Q:ZMod N) then X Q r t xs else 0
    ν (fun Q r t xs=>exceeds (c/20) (Z Q r t xs-c*primeBias M Q))≤
      ν (fun Q r t xs=>exceeds (c/100) (X Q r t xs-S Q r t xs))+
      ν (fun Q r t xs=>exceeds (1/100) (S Q r t xs/c-primeBias M Q))+
      ν (fun Q _ _ _=>nonunit N Q):=by
  intro ν Z
  let U:=fun Q r t xs=>exceeds (c/100) (X Q r t xs-S Q r t xs)
  let V:=fun Q r t xs=>exceeds (1/100) (S Q r t xs/c-primeBias M Q)
  have a:=FifthIncomingPublic.orderedOnMarks u M f (fun Q r t xs=>exceeds (c/20) (Z Q r t xs-c*primeBias M Q))
    (fun Q r t xs=>U Q r t xs+V Q r t xs+nonunit N Q) (by
      intro Q _ r _ t xs _
      dsimp only [Z,U,V,nonunit,exceeds]
      by_cases h : IsUnit (Q:ZMod N)
      · simp only [if_pos h,add_zero]
        split_ifs with hx hu hv hv hu hv hv <;> try norm_num
        have e : S Q r t xs-c*primeBias M Q=c*(S Q r t xs/c-primeBias M Q):=by field_simp
        have d:=abs_add_le (X Q r t xs-S Q r t xs) (S Q r t xs-c*primeBias M Q)
        rw [sub_add_sub_cancel,e,abs_mul,abs_of_pos cp] at d
        push_neg at *
        have bound:=mul_le_mul_of_nonneg_left (show |S Q r t xs/c-primeBias M Q|≤1/100 by assumption) cp.le
        linarith
      · simp only [if_neg h]
        split_ifs <;> norm_num)
  rw [FifthIncomingPublic.addOnMarks,FifthIncomingPublic.addOnMarks] at a
  exact a
end LateInternalGuard
#print axioms LateInternalGuard.square
#print axioms LateInternalGuard.tail
