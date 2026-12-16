module

public import PhysicalCellCover

@[expose] public section

/-! Astra 6.2. The two numerical contents in a physical grid agree
for a full homogeneous field polynomial, including repeated primes and
the signs used when reflecting the two arithmetic cells separately. -/
noncomputable section
namespace PhysicalCommonContent
open Finset PairGeometry CoefficientCellLaw CoefficientPhaseLattice CoefficientRectangles PhysicalCellCover
open BinaryCoefficientLaw PhysicalCoefficientGrid SignedCellTransport
open scoped Classical

variable (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)

structure FieldForm where
  fixed : Form (n+2)
  s : ℤ
  t : ℤ
  F₁ : value fixed g.a g.b=a.F
  F₂ : value fixed g.A g.B=a.F'
  mult₁ : s*g.a+t*g.b=a.h
  mult₂ : s*g.A+t*g.B=a.h'

theorem attained (p : Tags g n r) :
    ∃c : Fin (n+2)→ℤ,a.F-a.h*left g n c=r.q*xval g n r a p ∧
      a.F'-a.h'*right g n c=r.q*yval g n r a p := by
  have possible := ((Set.ext_iff.mp (CoefficientRectangles.support g n r) _).mpr (Set.mem_range_self p)).1
  obtain ⟨c,hc⟩ := possible
  rw [physicalTarget] at hc
  have l : left g n c=leftAt g n r (index (slopePower g n) r.k p).1 := by
    have left_eq := congrArg Prod.fst hc
    change (left g n c:ℚ)/(g.b:ℚ)^(n+1) =
      (leftAt g n r (index (slopePower g n) r.k p).1:ℚ)/(g.b:ℚ)^(n+1) at left_eq
    have same := (div_left_inj₀ (pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hb : (g.b:ℚ)≠0))).mp left_eq
    exact_mod_cast same
  have rr : right g n c=rightAt g n r (index (slopePower g n) r.k p) := by
    have right_eq := congrArg Prod.snd hc
    change (right g n c:ℚ)/(g.B:ℚ)^(n+1) =
      (rightAt g n r (index (slopePower g n) r.k p):ℚ)/(g.B:ℚ)^(n+1) at right_eq
    have same := (div_left_inj₀ (pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hB : (g.B:ℚ)≠0))).mp right_eq
    exact_mod_cast same
  refine ⟨c,?_,?_⟩
  · rw [l,leftAt,xval,Nat.cast_mul,Int.natCast_natAbs,abs_of_pos a.hpos]
    dsimp only [index];linear_combination a.base₁
  · simp only [rr,rightAt,rightIndex,yval,Nat.cast_mul,Int.natCast_natAbs,abs_of_pos a.h'pos]
    linear_combination a.base₂

theorem same (f : FieldForm g n r a) (K : ℕ) (Kk : K∣r.k.natAbs) (p : Tags g n r) :
    (xval g n r a p).natAbs.gcd K=(yval g n r a p).natAbs.gcd K := by
  obtain ⟨c,l,v⟩ := attained g n r a p
  let F := plus f.fixed (scale (-1) (timesLinear f.s f.t (form (n+1) c)))
  have first : value F g.a g.b=r.q*xval g n r a p := by
    dsimp only [F];rw [plusValue,scaleValue,linearValue,f.F₁,f.mult₁,←associated _ _ _ g.hb]
    change a.F+ -1*(a.h*left g n c)=_;linarith only [l]
  have second : value F g.A g.B=r.q*yval g n r a p := by
    dsimp only [F];rw [plusValue,scaleValue,linearValue,f.F₂,f.mult₂,←associated _ _ _ g.hB]
    change a.F'+ -1*(a.h'*right g n c)=_;linarith only [v]
  have each (j : ℕ) (dv : j∣K) : j∣(yval g n r a p).natAbs ↔ j∣(xval g n r a p).natAbs := by
    rw [←Int.ofNat_dvd_left,←Int.ofNat_dvd_left]
    exact commonContent F _ _ _ _ _ _ _ _ r.q r.k _ _ (j:ℤ) g.first g.second r.qpos.ne' r.detEq first second
      (Int.ofNat_dvd_left.mpr (dv.trans Kk))
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((each _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd ((each _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)

theorem residueGcd (m K : ℕ) (mp : 0<m) (dv : K∣m) (v : ℤ) :
    ((v:ZMod m).val).gcd K=v.natAbs.gcd K := by
  letI : NeZero m := ⟨mp.ne'⟩
  have iff (d : ℕ) (dk : d∣K) : d∣(v:ZMod m).val ↔ d∣v.natAbs := by
    rw [←Int.ofNat_dvd,←Int.ofNat_dvd_left,ZMod.val_intCast,Int.emod_def]
    exact dvd_sub_left (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (dk.trans dv)) _)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((iff _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd ((iff _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)

theorem signGcd {k : ℕ} (w : Window k) (K : ℕ) (dv : K∣w.period) (t : Fin k) :
    (w.residue t).gcd K=(w.origin t).natAbs.gcd K := by
  rw [Window.residue,residueGcd w.period K w.pp dv,Int.natAbs_mul]
  have eq := congrArg Int.natAbs w.unit
  rw [Int.natAbs_mul] at eq
  rw [Nat.eq_one_of_mul_eq_one_left eq,one_mul]

theorem phases (f : FieldForm g n r a) (K : ℕ) (kd : K∣r.k.natAbs) (kp : 0<K)
    (hk : a.h.natAbs.Coprime K) (I : leftInterval g n r a) (J : rightInterval g n r a) (t : Fin r.k.natAbs) :
    let A := (a.x:ZMod K).val
    let B := ((-a.h:ℤ):ZMod K).val
    let key := SignedPhases.key A B K t.val
    B.Coprime K ∧ ((leftWindow g n r a I).residue t).gcd K=key ∧ ((rightWindow g n r a J).residue t).gcd K=key := by
  letI : NeZero K := ⟨kp.ne'⟩
  intro A B key
  have b : B.Coprime K := by change B.gcd K=1;rw [show B.gcd K=(-a.h).natAbs.gcd K from residueGcd K K kp dvd_rfl _,Int.natAbs_neg];exact hk
  have keyEq : key=(a.x-a.h*(t.val:ℤ)).natAbs.gcd K := by
    let z : ℤ := a.x-a.h*(t.val:ℤ)
    have val : ((A+B*t.val:ℕ):ZMod K)=(z:ZMod K) := by
      rw [Nat.cast_add,Nat.cast_mul];dsimp only [A,B,z];rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];push_cast;ring
    have mod : (A+B*t.val)≡(z:ZMod K).val [MOD K] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (val.trans (ZMod.natCast_zmod_val _).symm)
    exact mod.gcd_eq.trans (residueGcd K K kp dvd_rfl z)
  let p : Tags g n r := (t,0,0)
  have gcd := same g n r a f K kd p
  simp only [xval,yval,p,mul_zero,add_zero] at gcd
  rw [keyEq,signGcd (leftWindow g n r a I) K (kd.trans (dvd_mul_left r.k.natAbs a.h.natAbs)),
    signGcd (rightWindow g n r a J) K (kd.trans (dvd_mul_left r.k.natAbs a.h'.natAbs))]
  exact ⟨b,rfl,gcd.symm⟩

end PhysicalCommonContent
#print axioms PhysicalCommonContent.phases
