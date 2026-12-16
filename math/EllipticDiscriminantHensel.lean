module

public import EllipticKroneckerRoots

@[expose] public section

/-! Astra 6.2. Every simple root of the actual discriminant polynomial has
one and only one lift over the next prime-power modulus. -/

noncomputable section
namespace EllipticDiscriminantHensel
open EllipticKroneckerRoots
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def assembled {p q : ℕ} (a : ZMod q) (j : ZMod p) : ZMod (q*p) :=
  ((a.val+q*j.val:ℕ):ZMod (q*p))

private theorem assembledVal {p q : ℕ} [NeZero p] [NeZero q] (a : ZMod q) (j : ZMod p) :
    (assembled a j).val=a.val+q*j.val := by
  apply ZMod.val_natCast_of_lt
  have x := ZMod.val_lt a
  have y := ZMod.val_lt j
  have t : j.val+1≤p := y
  have qp := Nat.mul_le_mul_left q t
  rw [Nat.mul_add,Nat.mul_one] at qp
  omega

theorem reduced {p q : ℕ} [NeZero q] (a : ZMod q) (j : ZMod p) :
    ZMod.castHom (dvd_mul_right q p) (ZMod q) (assembled a j)=a := by
  unfold assembled
  rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]

theorem decompose {p q : ℕ} [NeZero p] [NeZero q] (b : ZMod (q*p)) :
    ∃ (a : ZMod q) (j : ZMod p),assembled a j=b := by
  let a : ZMod q := (b.val:ZMod q)
  let j : ZMod p := ((b.val/q:ℕ):ZMod p)
  have q0 : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have p0 : 0<p := Nat.pos_of_ne_zero (NeZero.ne p)
  have b0 : q*p≠0 := Nat.mul_ne_zero q0.ne' p0.ne'
  letI : NeZero (q*p) := ⟨b0⟩
  have v := ZMod.val_lt b
  have jl : b.val/q<p := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm p q] using v)
  have je : j.val=b.val/q := ZMod.val_natCast_of_lt jl
  have ae : a.val=b.val%q := ZMod.val_natCast q b.val
  refine ⟨a,j,?_⟩
  rw [assembled,ae,je,Nat.mod_add_div,ZMod.natCast_zmod_val]

private theorem intValue (D : ℤ) (a : ℤ) {n : ℕ} :
    ((evaluate D a:ℤ):ZMod n)=evaluate D (a:ZMod n) :=
  eval_map (Int.castRingHom (ZMod n)) D a

private theorem expand (D x q j : ℤ) :
    evaluate D (x+q*j)=evaluate D x+q*(j*(2*x+parity D))+q^2*j^2 := by
  unfold evaluate
  norm_num
  ring

theorem liftCondition {D : ℤ} {p q : ℕ} [NeZero p] [NeZero q] (div : p∣q)
    (a : ModRoots D q) (j : ZMod p) :
    evaluate D (assembled a.1 j)=0 ↔
       ((evaluate D (a.1.val:ℤ)/(q:ℤ):ℤ):ZMod p)+j*(2*(a.1.val:ZMod p)+(parity D:ZMod p))=0 := by
  have q0 : (q:ℤ)≠0 := by exact_mod_cast (NeZero.ne q)
  have rootEq : ((evaluate D (a.1.val:ℤ):ℤ):ZMod q)=0 := by
    rw [intValue,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact a.2
  have rootDiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp rootEq
  let c := evaluate D (a.1.val:ℤ)/(q:ℤ)
  have ce := Int.ediv_mul_cancel rootDiv
  change c*(q:ℤ)=evaluate D (a.1.val:ℤ) at ce
  let b := ((a.1.val:ℤ)+(q:ℤ)*(j.val:ℤ))
  have castB : (b:ZMod (q*p))=assembled a.1 j := by
    dsimp only [b,assembled]
    push_cast
    rfl
  have de : evaluate D b=(q:ℤ)*(c+(j.val:ℤ)*(2*(a.1.val:ℤ)+parity D)+(q:ℤ)*(j.val:ℤ)^2) := by
    dsimp only [b]
    rw [expand,←ce]
    ring
  let u := c+(j.val:ℤ)*(2*(a.1.val:ℤ)+parity D)+(q:ℤ)*(j.val:ℤ)^2
  have possible : ((q*p:ℕ):ℤ)∣(q:ℤ)*u ↔ (p:ℤ)∣u := by
    rw [Nat.cast_mul]
    constructor
    · rintro ⟨w,h⟩
      exact ⟨w,mul_left_cancel₀ q0 (by linear_combination h)⟩
    · rintro ⟨w,hw⟩
      exact ⟨w,by rw [hw]; ring⟩
  have zq : (q:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  rw [←castB,←intValue,ZMod.intCast_zmod_eq_zero_iff_dvd,de,possible,
    ←ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (u:ZMod p)=0 ↔ _
  dsimp only [u]
  push_cast
  rw [zq,zero_mul,add_zero,ZMod.natCast_zmod_val]

theorem liftDigitUnique {p : ℕ} [Fact p.Prime] (offset slope j : ZMod p)
    (nz : slope ≠ 0) (root : offset + j * slope = 0) : j = -offset / slope :=
  (eq_div_iff nz).mpr (eq_neg_of_add_eq_zero_right root)

/-- Reduction is a bijection on the roots whose residue derivative is a
unit. This applies to the derivative of the exact quadratic-root polynomial. -/
def simpleLift {D : ℤ} {p q : ℕ} [Fact p.Prime] [NeZero q] (div : p∣q)
    (simple : ∀ a : ModRoots D q, (2*(a.1.val:ZMod p)+(parity D:ZMod p))≠0) :
    ModRoots D (q*p) ≃ ModRoots D q := by
  let r := ZMod.castHom (dvd_mul_right q p) (ZMod q)
  let reduce (u : ModRoots D (q*p)) : ModRoots D q := ⟨r u.val,by
      rw [←eval_map r,u.2,map_zero]⟩
  let offset (a : ModRoots D q) : ZMod p :=
    ((evaluate D (a.val.val : ℤ) / (q : ℤ) : ℤ) : ZMod p)
  let slope (a : ModRoots D q) : ZMod p := 2 * (a.val.val : ZMod p) + (parity D : ZMod p)
  let digit (a : ModRoots D q) : ZMod p := -offset a / slope a
  have slopeNonzero (a : ModRoots D q) : slope a ≠ 0 := simple a
  let extension (a : ModRoots D q) : ModRoots D (q*p) := ⟨assembled a.1 (digit a),by
    apply (liftCondition div a (digit a)).mpr
    change offset a + (-offset a / slope a) * slope a = 0
    rw [div_mul_cancel₀ _ (slopeNonzero a), add_neg_cancel]⟩
  refine ⟨reduce,extension,?_,?_⟩
  · intro u
    let a := reduce u
    obtain ⟨b,j,h⟩ := decompose (p:=p) (q:=q) u.1
    have e : a.1=b := by
      change r u.1=b
      rw [←h]
      exact reduced b j
    have lifted : evaluate D (assembled a.1 j)=0 := by
      rw [e,h]
      exact u.2
    have el : offset a + j * slope a = 0 := (liftCondition div a j).mp lifted
    have jEq : j = digit a := liftDigitUnique (offset a) (slope a) j (slopeNonzero a) el
    apply Subtype.ext
    change assembled a.1 (digit a)=u.1
    rw [←jEq,e,h]
  · intro a
    exact Subtype.ext (reduced a.1 (digit a))

theorem goodDerivative {D : ℤ} (disc : D%4=0 ∨ D%4=1) {p q : ℕ} [Fact p.Prime] [NeZero q]
    (div : p∣q) (good : (D:ZMod p)≠0) (a : ModRoots D q) :
    (2*(a.1.val:ZMod p)+(parity D:ZMod p))≠0 := by
  let f := ZMod.castHom div (ZMod p)
  have mapped : evaluate D (a.1.val:ZMod p)=0 := by
    have e := congrArg f a.2
    change f (evaluate D a.1)=f 0 at e
    rw [eval_map f,map_zero] at e
    rw [←ZMod.natCast_zmod_val a.1,map_natCast] at e
    exact e
  have e := congrArg (Int.castRingHom (ZMod p)) (eval_identity disc (a.1.val:ℤ))
  simp only [map_mul,map_sub,map_pow,map_add,map_ofNat] at e
  change (4:ZMod p)*((evaluate D (a.1.val:ℤ):ℤ):ZMod p)=
    (2*((a.1.val:ℤ):ZMod p)+(parity D:ZMod p))^2-(D:ZMod p) at e
  rw [intValue,Int.cast_natCast,mapped,mul_zero] at e
  intro no
  rw [no,zero_pow (by decide : (2:ℕ)≠0),zero_sub] at e
  exact good (neg_eq_zero.mp e.symm)

theorem goodPrimePowers {D : ℤ} (disc : D%4=0 ∨ D%4=1) (p : ℕ) [Fact p.Prime]
    (good : (D:ZMod p)≠0) (k : ℕ) (k0 : 0<k) :
    Nat.card (ModRoots D (p^k))=Nat.card (ModRoots D p) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k
      simp
    letI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have dv : p∣p^k := dvd_pow_self _ z
    have eq := Nat.card_congr (simpleLift dv (goodDerivative disc dv good))
    exact (by simpa only [pow_succ] using eq : Nat.card (ModRoots D (p^(k+1)))=Nat.card (ModRoots D (p^k))).trans
      (ih (Nat.pos_of_ne_zero z))

end EllipticDiscriminantHensel

#print axioms EllipticDiscriminantHensel.simpleLift
#print axioms EllipticDiscriminantHensel.goodPrimePowers
