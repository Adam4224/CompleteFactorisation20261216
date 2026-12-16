module

public import CurveTuples
public import RecognitionGroup
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The finite joint law of the eight residue blocks in
the genus-two recognizer, including composite moduli with repeated
prime factors. -/
noncomputable section
namespace GenusTwoCompositeDraw
open Finset Polynomial
open scoped Classical

abbrev Tape (n : ℕ) := Fin 8 → ZMod n

def red {n m : ℕ} (h : m∣n) : ZMod n →+* ZMod m := ZMod.castHom h (ZMod m)

theorem redVal {n m : ℕ} [NeZero n] (h : m∣n) (x : ZMod n) :
    red h x=(x.val:ZMod m) := by
  unfold red
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]

def residueQuotient {n m : ℕ} [NeZero n] [NeZero m] (h : m∣n) :
    ZMod n ≃ ZMod m × Fin (n/m) where
  toFun x := (red h x,⟨x.val/m,by
    apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).mpr
    rw [Nat.div_mul_cancel h]
    exact ZMod.val_lt x⟩)
  invFun x := (x.1.val + m*x.2.val : ℕ)
  left_inv x := by
    change (((red h x).val+m*(x.val/m):ℕ):ZMod n)=x
    rw [redVal,ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]
  right_inv x := by
    have bound : x.1.val+m*x.2.val<n := calc
      _ < m+m*x.2.val := Nat.add_lt_add_right (ZMod.val_lt x.1) _
      _ = m*(x.2.val+1) := by ring
      _ ≤ m*(n/m) := Nat.mul_le_mul_left _ (Nat.succ_le_iff.mpr x.2.isLt)
      _ = n := Nat.mul_div_cancel' h
    apply Prod.ext
    · change red h ((x.1.val+m*x.2.val:ℕ):ZMod n)=x.1
      rw [show red h ((x.1.val+m*x.2.val:ℕ):ZMod n)=((x.1.val+m*x.2.val:ℕ):ZMod m) from map_natCast (red h) _]
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]
    · apply Fin.ext
      change (((x.1.val+m*x.2.val:ℕ):ZMod n).val/m)=x.2.val
      rw [ZMod.val_natCast_of_lt bound,Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne m)),
        Nat.div_eq_of_lt (ZMod.val_lt x.1),zero_add]

def scalarCRT {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n) (cop : p.Coprime q) :
    ZMod n ≃ (ZMod p × ZMod q) × Fin (n/(p*q)) :=
  (residueQuotient h).trans (Equiv.prodCongr (ZMod.chineseRemainder cop).toEquiv (Equiv.refl _))

theorem scalarCRTLeft {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n) (cop : p.Coprime q)
    (x : ZMod n) : (scalarCRT h cop x).1.1=red ((dvd_mul_right p q).trans h) x := by
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective x
  change (ZMod.chineseRemainder cop (red h (j:ZMod n))).1=_
  simp only [map_natCast,Prod.fst_natCast]

theorem scalarCRTRight {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n) (cop : p.Coprime q)
    (x : ZMod n) : (scalarCRT h cop x).1.2=red ((dvd_mul_left q p).trans h) x := by
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective x
  change (ZMod.chineseRemainder cop (red h (j:ZMod n))).2=_
  simp only [map_natCast,Prod.snd_natCast]

def leftTape {n p q : ℕ} (h : p*q∣n) (x : Tape n) : Tape p :=
  fun i => red ((dvd_mul_right p q).trans h) (x i)

def rightTape {n p q : ℕ} (h : p*q∣n) (x : Tape n) : Tape q :=
  fun i => red ((dvd_mul_left q p).trans h) (x i)

/-- Every fixed pair of residue tapes has exactly the same hidden lifts.
No coprimality assumption is imposed on the leftover modulus. -/
def tapeEventEquiv {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n) (cop : p.Coprime q)
    (A : Tape p→Tape q→Prop) :
    {x : Tape n // A (leftTape h x) (rightTape h x)} ≃
      {z : Tape p × Tape q // A z.1 z.2} × (Fin 8→Fin (n/(p*q))) where
  toFun x := (⟨(leftTape h x.1,rightTape h x.1),x.2⟩,fun i => (scalarCRT h cop (x.1 i)).2)
  invFun z :=
    let x : Tape n := fun i => (scalarCRT h cop).symm ((z.1.1.1 i,z.1.1.2 i),z.2 i)
    ⟨x,by
      have pEq : leftTape h x=z.1.1.1 := by
        funext i
        change red _ (x i)=_
        rw [←scalarCRTLeft h cop,show scalarCRT h cop (x i)=_ from (scalarCRT h cop).apply_symm_apply _]
      have qEq : rightTape h x=z.1.1.2 := by
        funext i
        change red _ (x i)=_
        rw [←scalarCRTRight h cop,show scalarCRT h cop (x i)=_ from (scalarCRT h cop).apply_symm_apply _]
      rw [pEq,qEq]
      exact z.1.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (scalarCRT h cop).symm ((leftTape h x.1 i,rightTape h x.1 i),(scalarCRT h cop (x.1 i)).2)=x.1 i
    rw [show leftTape h x.1 i=(scalarCRT h cop (x.1 i)).1.1 from (scalarCRTLeft h cop _).symm,
      show rightTape h x.1 i=(scalarCRT h cop (x.1 i)).1.2 from (scalarCRTRight h cop _).symm]
    exact (scalarCRT h cop).symm_apply_apply _
  right_inv z := by
    let x : Tape n := fun i => (scalarCRT h cop).symm ((z.1.1.1 i,z.1.1.2 i),z.2 i)
    have atI (i : Fin 8) : scalarCRT h cop (x i)=((z.1.1.1 i,z.1.1.2 i),z.2 i) :=
      (scalarCRT h cop).apply_symm_apply _
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · funext i
        change red _ (x i)=_
        rw [←scalarCRTLeft h cop,atI]
      · funext i
        change red _ (x i)=_
        rw [←scalarCRTRight h cop,atI]
    · funext i
      change (scalarCRT h cop (x i)).2=_
      rw [atI]

theorem tapeEventCard {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q] (h : p*q∣n) (cop : p.Coprime q)
    (A : Tape p→Tape q→Prop) :
    Nat.card {x : Tape n // A (leftTape h x) (rightTape h x)} =
      Nat.card {z : Tape p × Tape q // A z.1 z.2}*(n/(p*q))^8 := by
  classical
  rw [Nat.card_congr (tapeEventEquiv h cop A),Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

/-- This includes a nonzero nilpotent coefficient that vanishes
in every prime reduction of the current modulus. -/
theorem nonunitGcd {n p : ℕ} [NeZero n] (hp : p∣n) (pp : p.Prime)
    (x : ZMod n) (zero : red hp x=0) (nonzero : x≠0) :
    1<x.val.gcd n ∧ x.val.gcd n<n ∧ x.val.gcd n∣n := by
  rw [redVal,ZMod.natCast_eq_zero_iff] at zero
  have dv := Nat.dvd_gcd zero hp
  have dg : 0<x.val.gcd n := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
  have first : 1<x.val.gcd n := pp.one_lt.trans_le (Nat.le_of_dvd dg dv)
  have valp : 0<x.val := Nat.pos_of_ne_zero (fun h => nonzero (by
    simpa only [h,Nat.cast_zero] using (ZMod.natCast_zmod_val x).symm))
  exact ⟨first,(Nat.le_of_dvd valp (Nat.gcd_dvd_left x.val n)).trans_lt (ZMod.val_lt x),
    Nat.gcd_dvd_right x.val n⟩

theorem discordantGcd {n p q : ℕ} [NeZero n] (hp : p∣n) (hq : q∣n) (pp : p.Prime)
    (x : ZMod n) (zero : red hp x=0) (nonzero : red hq x≠0) :
    1<x.val.gcd n ∧ x.val.gcd n<n ∧ x.val.gcd n∣n :=
  nonunitGcd hp pp x zero (fun h => nonzero (by rw [h,map_zero]))

inductive Guard where
  | zero
  | unit
  | factor (d : ℕ)
  deriving DecidableEq

/-- The arithmetic zero test used before polynomial trimming or
inversion. Its proper-divisor outcome concerns this modulus. -/
def test {n : ℕ} (x : ZMod n) : Guard :=
  if x=0 then .zero else if x.val.gcd n=1 then .unit else .factor (x.val.gcd n)

theorem testSound {n : ℕ} [NeZero n] (x : ZMod n) :
    match test x with
    | .zero => x=0
    | .unit => IsUnit x
    | .factor d => 1<d ∧ d<n ∧ d∣n := by
  by_cases nz : x=0
  · rw [test, if_pos nz]
    exact nz
  · by_cases g : x.val.gcd n=1
    · simp only [test,if_neg nz,if_pos g]
      rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime,Nat.coprime_iff_gcd_eq_one]
      exact g
    · simp only [test,if_neg nz,if_neg g]
      have hp : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
      have valp : 0<x.val := Nat.pos_of_ne_zero (fun h => nz (by
        simpa only [h,Nat.cast_zero] using (ZMod.natCast_zmod_val x).symm))
      have dpos := Nat.gcd_pos_of_pos_right x.val hp
      exact ⟨by omega,(Nat.le_of_dvd valp (Nat.gcd_dvd_left x.val n)).trans_lt (ZMod.val_lt x),
        Nat.gcd_dvd_right _ _⟩

theorem testDiscordant {n p q : ℕ} [NeZero n] (hp : p∣n) (hq : q∣n) (pp : p.Prime)
    (x : ZMod n) (zero : red hp x=0) (nonzero : red hq x≠0) :
    test x=.factor (x.val.gcd n) := by
  unfold test
  rw [if_neg (fun eq => nonzero (by rw [eq,map_zero]))]
  exact if_neg (ne_of_gt (discordantGcd hp hq pp x zero nonzero).1)

/-- A completed globally monic Mumford result cannot have
opposite identity statuses in the two prime reductions. -/
theorem monicEndpoint {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    (pp : p.Prime) (qp : q.Prime) (hp : p∣n) (hq : q∣n)
    {U : (ZMod n)[X]} (monic : U.Monic) :
    (U.map (red hp)).natDegree=0 ↔ (U.map (red hq)).natDegree=0 := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  rw [monic.natDegree_map,monic.natDegree_map]

private def oppositeEquiv {α β : Type*} (G : Finset α) (flag : α→Bool) (second : β→Option Bool) :
    {z : α × β // z.1∈G ∧ second z.2≠some (flag z.1)} ≃
      (Σ b : β, {x : α // x∈G ∧ second b≠some (flag x)}) where
  toFun z := ⟨z.1.2,⟨z.1.1,z.2⟩⟩
  invFun z := ⟨(z.2.1,z.1),z.2.2⟩
  left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
  right_inv := by rintro ⟨_,⟨_,_⟩⟩; rfl

private theorem oppositeCount {α β : Type*} [Fintype α] [Fintype β] (G : Finset α)
    (flag : α→Bool) (second : β→Option Bool)
    (enough : ∀ b : Bool,G.card≤3*(G.filter (fun x=>flag x=b)).card) :
    Fintype.card β*G.card≤
      3*Nat.card {z : α × β // z.1∈G ∧ second z.2≠some (flag z.1)} := by
  classical
  have column (y : β) : G.card≤3*Fintype.card {x : α // x∈G ∧ second y≠some (flag x)} := by
    cases e : second y with
    | none =>
      let f (x : {x // x∈G}) : {x : α // x∈G ∧ none≠some (flag x)} :=
        ⟨x.1,x.2,by simp⟩
      have c := Fintype.card_le_of_injective f (by
        intro x z eq
        apply Subtype.ext
        exact congrArg (fun w : {x : α // x∈G ∧ none≠some (flag x)}=>w.val) eq)
      rw [Fintype.card_coe] at c
      exact c.trans (by omega)
    | some b =>
      let f (x : {x // x∈G.filter (fun x=>flag x= !b)}) :
          {x : α // x∈G ∧ some b≠some (flag x)} := ⟨x.1,(mem_filter.mp x.2).1,by
        rw [(mem_filter.mp x.2).2]
        cases b <;> decide⟩
      have c := Fintype.card_le_of_injective f (by
        intro x z eq
        apply Subtype.ext
        exact congrArg (fun w : {x : α // x∈G ∧ some b≠some (flag x)}=>w.val) eq)
      rw [Fintype.card_coe] at c
      exact (enough (!b)).trans (Nat.mul_le_mul_left _ c)
  rw [Nat.card_congr (oppositeEquiv G flag second),Nat.card_eq_fintype_card,Fintype.card_sigma,Finset.mul_sum]
  simpa [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using
    (Finset.sum_le_sum (s:=(univ:Finset β)) (fun y _=>column y))

/-- The unconditional-on-guards lower bound for a whole accepted
range block. A second-prime guard rejection is represented by
none and contributes for either useful first-prime endpoint. -/
theorem splitCount {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    (h : p*q∣n) (cop : p.Coprime q) (G : Finset (Tape p))
    (flag : Tape p→Bool) (second : Tape q→Option Bool) (split : Tape n→Prop)
    (enough : ∀ b : Bool,G.card≤3*(G.filter (fun x=>flag x=b)).card)
    (found : ∀ x : Tape n,leftTape h x∈G →
      second (rightTape h x)≠some (flag (leftTape h x)) → split x) :
    q^8*G.card*(n/(p*q))^8≤3*Nat.card {x : Tape n // split x} := by
  classical
  let A : Tape p→Tape q→Prop := fun x y => x∈G ∧ second y≠some (flag x)
  have prod := tapeEventCard h cop A
  let emb (x : {x : Tape n // A (leftTape h x) (rightTape h x)}) : {x : Tape n // split x} :=
    ⟨x.1,found x.1 x.2.1 x.2.2⟩
  have c := Nat.card_le_card_of_injective emb (by
    intro x y e
    apply Subtype.ext
    exact congrArg (fun w : {x : Tape n // split x} => w.val) e)
  rw [prod] at c
  have low := oppositeCount G flag second enough
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at low
  apply (Nat.mul_le_mul_right _ low).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ c

theorem retainedIdentityOdds {G : Type*} [CommGroup G] [Fintype G]
    {m K : ℕ} (card : Fintype.card G=2*m) (mo : Odd m) (ko : Odd K) (divides : m∣K)
    (E : Finset G) (small : 6*E.card≤Fintype.card G) (b : Bool) :
    (univ \ E).card≤3*((univ \ E).filter (fun x : G => decide (x^K=1)=b)).card := by
  obtain ⟨c,cnz,_,measure⟩ := RecognitionGroup.afterDeletion card mo ko divides E small
  cases b
  · have cIn : c∈({1,c}:Finset G) := by simp
    have sub : ((univ \ E).filter (fun x : G => x^K=c))⊆
        (univ \ E).filter (fun x : G => decide (x^K=1)=false) := by
      intro x hx
      obtain ⟨inside,eq⟩ := mem_filter.mp hx
      have no : x^K≠1 := eq.symm ▸ cnz
      exact mem_filter.mpr ⟨inside,by simp [no]⟩
    exact (measure c cIn).trans (Nat.mul_le_mul_left _ (card_le_card sub))
  · have h := measure 1 (by simp)
    simpa only [decide_eq_true_eq] using h

abbrev Bits (n : ℕ) := Fin 8 → Fin (2^n.size)

def inRange {n : ℕ} (b : Bits n) : Prop := ∀i,(b i).val<n

def fromBits {n : ℕ} (b : Bits n) : Tape n := fun i => ((b i).val : ZMod n)

/-- The actual dyadic sampler gives each residue tape one accepted
bit block. The additional bit blocks are whole-trial rejections. -/
def acceptedEquiv (n : ℕ) [NeZero n] :
    {b : Bits n // inRange b} ≃ Tape n where
  toFun b := fromBits b.1
  invFun x := ⟨fun i => ⟨(x i).val,(ZMod.val_lt _).trans (Nat.lt_size_self _)⟩,
    fun i => ZMod.val_lt (x i)⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact ZMod.val_natCast_of_lt (b.2 i)
  right_inv x := by
    funext i
    exact ZMod.natCast_zmod_val (x i)

theorem acceptedCard {n : ℕ} [NeZero n] (S : Tape n→Prop) :
    Nat.card {b : Bits n // inRange b ∧ S (fromBits b)}=Nat.card {x : Tape n // S x} := by
  let e : {b : Bits n // inRange b ∧ S (fromBits b)} ≃
      {b : {b : Bits n // inRange b} // S (fromBits b.1)} := {
    toFun := fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
    invFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
    left_inv := fun ⟨_,_,_⟩=>rfl
    right_inv := fun ⟨⟨_,_⟩,_⟩=>rfl }
  exact Nat.card_congr (e.trans ((acceptedEquiv n).subtypeEquiv (fun _ => Iff.rfl)))

theorem twoBitCapacity (n : ℕ) [NeZero n] : n≤2^n.size ∧ 2^n.size≤2*n := by
  refine ⟨(Nat.lt_size_self n).le,?_⟩
  have ns : 0<n.size := Nat.pos_of_ne_zero (fun h => NeZero.ne n (Nat.size_eq_zero.mp h))
  have e : (n.size-1)+1=n.size := Nat.sub_add_cancel ns
  have h := Nat.lt_size.mp (show n.size-1<n.size by omega)
  rw [←e,pow_succ]
  omega

theorem originalBlockCount {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    (h : p*q∣n) (cop : p.Coprime q) (G : Finset (Tape p)) (flag : Tape p→Bool)
    (second : Tape q→Option Bool) (split : Tape n→Prop)
    (enough : ∀ b : Bool,G.card≤3*(G.filter (fun x=>flag x=b)).card)
    (found : ∀ x : Tape n,leftTape h x∈G →
      second (rightTape h x)≠some (flag (leftTape h x)) → split x) :
    q^8*G.card*(n/(p*q))^8≤3*Nat.card {b : Bits n // inRange b ∧ split (fromBits b)} := by
  rw [acceptedCard]
  exact splitCount h cop G flag second split enough found

open Real in
/-- The lower bound includes all rejected eight-block draws.
Each useful first-prime tape contributes at least one third
after fixing the second-prime tape. -/
theorem originalBlockProbability {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    (h : p*q∣n) (cop : p.Coprime q) (G : Finset (Tape p)) (flag : Tape p→Bool)
    (second : Tape q→Option Bool) (split : Tape n→Prop)
    (enough : ∀ b : Bool,G.card≤3*(G.filter (fun x=>flag x=b)).card)
    (found : ∀ x : Tape n,leftTape h x∈G →
      second (rightTape h x)≠some (flag (leftTape h x)) → split x) :
    (G.card:ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : Bits n // inRange b ∧ split (fromBits b)}:ℝ)/((2:ℝ)^n.size)^8 := by
  let k := n/(p*q)
  let t := Nat.card {b : Bits n // inRange b ∧ split (fromBits b)}
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have order : (p:ℝ)*q*k=(n:ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' h
  have c : (q:ℝ)^8*(G.card:ℝ)*(k:ℝ)^8≤3*(t:ℝ) := by
    exact_mod_cast originalBlockCount h cop G flag second split enough found
  have combined : (G.card:ℝ)*(n:ℝ)^8≤3*(t:ℝ)*(p:ℝ)^8 := calc
    _ = ((q:ℝ)^8*(G.card:ℝ)*(k:ℝ)^8)*(p:ℝ)^8 := by
      rw [←order,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)
  have bits : (2:ℝ)^n.size≤2*n := by exact_mod_cast (twoBitCapacity n).2
  have cap := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^n.size) bits 8
  change (G.card:ℝ)/(768*(p:ℝ)^8)≤(t:ℝ)/((2:ℝ)^n.size)^8
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (G.card:ℝ)*(2*(n:ℝ))^8 := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)
    _ = 256*((G.card:ℝ)*(n:ℝ)^8) := by rw [mul_pow];ring
    _ ≤ 256*(3*(t:ℝ)*(p:ℝ)^8) := mul_le_mul_of_nonneg_left combined (by norm_num)
    _ = _ := by ring

/-- The scalar trace only needs to certify the ordinary reduction of
its globally monic finished polynomial on a useful first-prime tape.
If the trace cannot finish jointly, earlier guarded arithmetic
accounts for its proper-divisor outcome. -/
theorem checkedTerminalProbability {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    (h : p*q∣n) (cop : p.Coprime q) (pp : p.Prime) (qp : q.Prime)
    (G : Finset (Tape p)) (flag : Tape p→Bool) (second : Tape q→Option Bool) (split : Tape n→Prop)
    (enough : ∀ b : Bool,G.card≤3*(G.filter (fun x=>flag x=b)).card)
    (terminal : ∀ x : Tape n,leftTape h x∈G → ¬split x →
      ∃ U : (ZMod n)[X],U.Monic ∧
        flag (leftTape h x)=decide ((U.map (red ((dvd_mul_right p q).trans h))).natDegree=0) ∧
        second (rightTape h x)=some (decide ((U.map (red ((dvd_mul_left q p).trans h))).natDegree=0))) :
    (G.card:ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : Bits n // inRange b ∧ split (fromBits b)}:ℝ)/((2:ℝ)^n.size)^8 := by
  refine originalBlockProbability h cop G flag second split enough ?_
  intro x good opposite
  by_contra no
  obtain ⟨U,mon,hp,hq⟩ := terminal x good no
  have transfer := monicEndpoint pp qp ((dvd_mul_right p q).trans h) ((dvd_mul_left q p).trans h) mon
  apply opposite
  rw [hp,hq]
  by_cases a : (Polynomial.map (red ((dvd_mul_right p q).trans h)) U).natDegree=0
  · simp only [a,transfer.mp a,decide_eq_true_eq]
  · have b := mt transfer.mpr a
    simp [a,b]

end GenusTwoCompositeDraw
#print axioms GenusTwoCompositeDraw.tapeEventCard
#print axioms GenusTwoCompositeDraw.discordantGcd
#print axioms GenusTwoCompositeDraw.splitCount
#print axioms GenusTwoCompositeDraw.originalBlockCount
#print axioms GenusTwoCompositeDraw.originalBlockProbability
#print axioms GenusTwoCompositeDraw.checkedTerminalProbability
