module

public import PrivateCanonicalProduct

@[expose] public section

/-! Astra 6.2. The data path takes the modulus and accepted arithmetic
pair codes. It checks the common norm and then each reached half and
endpoint in chronological order. All inverse operations are on the
continuing branch after their three gcds. -/
namespace PrivateChronological
open PrivateCanonicalProduct ConcretePrivateMultiplier
open KalaiAcceptedIdeal KalaiCompositeHalving RamifiedTranslation
open KalaiCompositeRow PrivateLocalization
set_option maxHeartbeats 5000000

structure Row (N : ℕ) where
  endpoint : PairCode
  scalar : ZMod N
  deriving Repr

inductive Slot (N : ℕ) where
  | factor (d : ℕ)
  | accepted (row : Row N)
  deriving Repr

def guard (N a : ℕ) : Option ℕ :=
  let g := a.gcd N
  if g=1 then none else some g

def readScalar (N t : ℕ) {d : ℤ} (z w : Zsqrtd d) : ZMod N :=
  (z.re:ZMod N)*(index z w:ZMod N)⁻¹*(t:ZMod N)

def stepCore (N : ℕ) (D : ℤ) (I T : PairCode) : Slot N :=
  match guard N T.a with
  | some d => .factor d
  | none =>
    let out := PairCode.reduce D I T
    match guard N out.1.a with
    | some d => .factor d
    | none => .accepted ⟨out.1,readScalar N T.a out.2.1 out.2.2⟩

def step (N : ℕ) (I T : PairCode) : Slot N :=
  stepCore N (KalaiClassLaw.disc N) I T

inductive Result (N : ℕ) (ι : Type*) where
  | factor (d : ℕ)
  | rows (log : List (ι × Row N))
  deriving Repr

def scan (N : ℕ) {ι : Type*} (I : PairCode) (half : ι → PairCode) :
    List ι → Result N ι
  | [] => .rows []
  | i::is =>
    match step N I (half i) with
    | .factor d => .factor d
    | .accepted row =>
      match scan N I half is with
      | .factor d => .factor d
      | .rows rest => .rows ((i,row)::rest)

def run (N : ℕ) {ι : Type*} (I : PairCode) (half : ι → PairCode)
    (visit : List ι) : Result N ι :=
  match guard N I.a with
  | some d => .factor d
  | none => scan N I half visit

theorem guard_succeeds {N a : ℕ} :
    guard N a=none ↔ IsUnit (a:ZMod N) := by
  rw [ZMod.isUnit_iff_coprime]
  unfold guard Nat.Coprime
  by_cases e : a.gcd N=1 <;> simp [e]

theorem guard_factor {N a g : ℕ} (h : guard N a=some g) :
    g=a.gcd N ∧ ¬IsUnit (a:ZMod N) := by
  constructor
  · change (if a.gcd N=1 then none else some (a.gcd N))=some g at h
    split at h
    · contradiction
    · exact (Option.some.inj h).symm
  · intro u
    rw [guard_succeeds.mpr u] at h
    contradiction

private theorem discEq (u v : ℕ) :
    (-3*(u:ℤ)*(v:ℤ))=KalaiClassLaw.disc (u*v) := by
  simp only [KalaiClassLaw.disc,Nat.cast_mul]
  ring

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

abbrev orderDisc (u v : ℕ) : ℤ := -3*(u:ℤ)*(v:ℤ)

theorem orderNegative : orderDisc u v<0 := by
  rw [orderDisc,discEq]
  have h : (0:ℤ)<((u*v:ℕ):ℤ) := Int.natCast_pos.mpr (KalaiCompositeRow.positive (u:=u) (v:=v))
  change -(3*((u*v:ℕ):ℤ))<0
  omega

noncomputable def canonPair (c : Classes u v) : Accepted (orderDisc u v) :=
  reducedEquiv (classEquiv.symm c)

theorem canonPair_class (c : Classes u v) : (canonPair c).classOf=c :=
  canonical_represents c

theorem canonPair_unique (x : Accepted (orderDisc u v)) : canonPair x.classOf=x := by
  apply KalaiClassDistinct.class_injective (orderNegative (u:=u) (v:=v)).le
  exact canonPair_class x.classOf

noncomputable def normRep (x : Accepted (orderDisc u v)) : NormRep u v :=
  ⟨x.unitIdeal,x.ideal,x.integral_eq,x.a,x.norm_witness⟩

theorem normRep_canonical (x : Accepted (orderDisc u v)) : normRep x=canonical x.classOf := by
  change normRep x=normRep (canonPair x.classOf)
  rw [canonPair_unique]

theorem canonPair_norm (c : Classes u v) : (canonPair c).a=(canonical c).norm := rfl

theorem guard_proper (x : Accepted (orderDisc u v)) {g : ℕ}
    (h : guard (u*v) x.a=some g) : proper (u*v) g := by
  obtain ⟨he,hu⟩ := guard_factor h
  rw [he]
  have e : (canonical x.classOf).norm=x.a := congrArg NormRep.norm (normRep_canonical x).symm
  have hb : ¬IsUnit ((canonical x.classOf).norm:A u v) := by rwa [e]
  simpa only [e] using norm_divisor x.classOf hb

theorem readScalar_ofBasis (I T J : Accepted (orderDisc u v)) (z w : R u v)
    (basis : I.ideal*T.ideal^2=pair z w)
    (det : index z w=(I.a:ℤ)*(T.a:ℤ)^2)
    (lead : leading z w=(J.a:ℤ)) (mid : middle z w=J.r)
    (iu : IsUnit (I.a:A u v)) (tu : IsUnit (T.a:A u v)) (ju : IsUnit (J.a:A u v)) :
    ∃ r : RowReduction (normRep I) (normRep J) T.classOf,
      r.T=normRep T ∧ r.value=readScalar (u*v) T.a z w := by
  have rep : (normRep J).integral=pair (leading z w:R u v) (QuadraticIdeals.shift _ (middle z w)) := by
    rw [lead,mid,Int.cast_natCast]
    rfl
  obtain ⟨r,hT,obs⟩ := ConcretePrivateRow.ofBasis (normRep I) (normRep T) (normRep J)
    z w basis det rep lead iu tu ju
  refine ⟨r,hT,?_⟩
  have br : ((index z w:ℤ):A u v)=(I.a:A u v)*(T.a:A u v)^2 := by
    rw [det,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_natCast]
  have bu : IsUnit ((index z w:ℤ):A u v) := br.symm ▸ iu.mul (tu.pow 2)
  have er : eval u v (star z)=(z.re:A u v) := by rw [RamifiedTranslation.realPart];rfl
  change observe (eval u v) (r.γ:Local (eval u v))*((I.a:A u v)*(T.a:A u v)^2)=_ at obs
  rw [←br,er] at obs
  have o : observe (eval u v) (r.γ:Local (eval u v))=(z.re:A u v)*(index z w:A u v)⁻¹ := by
    let b : A u v := (index z w:ℤ)
    have one : b*b⁻¹=1 := (mul_comm b b⁻¹).trans (ZMod.inv_mul_of_unit b bu)
    change observe (eval u v) (r.γ:Local (eval u v))=(z.re:A u v)*b⁻¹
    calc
      _ = observe (eval u v) (r.γ:Local (eval u v))*(b*b⁻¹) := by rw [one,mul_one]
      _ = (z.re:A u v)*b⁻¹ := by rw [←mul_assoc,obs]
  change observe (eval u v) (r.γ:Local (eval u v))*(r.T.norm:A u v)=_
  rw [o,hT]
  rfl

theorem step_exact (I T : Accepted (orderDisc u v)) (iu : IsUnit (I.a:A u v)) :
    let N := u*v
    let J := canonPair (I.classOf*T.classOf^2)
    match step N (.ofAccepted I) (.ofAccepted T) with
    | .factor d => proper N d ∧
        ((guard N T.a=some d) ∨ (guard N T.a=none ∧ guard N J.a=some d))
    | .accepted row =>
      row.endpoint=.ofAccepted J ∧ IsUnit (J.a:A u v) ∧
        ∃ r : RowReduction (normRep I) (normRep J) T.classOf,
          r.T=normRep T ∧ r.value=row.scalar := by
  let N := u*v
  let IC := PairCode.ofAccepted I
  let TC := PairCode.ofAccepted T
  let J := canonPair (I.classOf*T.classOf^2)
  have stepeq : step N IC TC=stepCore N (orderDisc u v) IC TC := by
    change stepCore N (KalaiClassLaw.disc N) IC TC=_
    rw [orderDisc,discEq]
  let out := PairCode.reduce (orderDisc u v) IC TC
  change match step N IC TC with
    | .factor d => proper N d ∧
        ((guard N T.a=some d) ∨ (guard N T.a=none ∧ guard N J.a=some d))
    | .accepted row => row.endpoint=.ofAccepted J ∧ IsUnit (J.a:A u v) ∧
        ∃ r : RowReduction (normRep I) (normRep J) T.classOf,
          r.T=normRep T ∧ r.value=row.scalar
  rw [stepeq]
  cases hT : guard N T.a with
  | some d =>
    have eq : stepCore N (orderDisc u v) IC TC=.factor d := by simp only [stepCore,hT,TC,PairCode.ofAccepted]
    rw [eq]
    exact ⟨guard_proper T hT,Or.inl rfl⟩
  | none =>
    obtain ⟨Y,y,basis,det,lead,mid,cl⟩ := exactEndpoint orderNegative I T
    have same : Y=J := by
      rw [←canonPair_unique Y,cl]
    subst Y
    have eq : stepCore N (orderDisc u v) IC TC =
        match guard N J.a with
        | some g => .factor g
        | none => .accepted ⟨PairCode.ofAccepted J,readScalar N T.a out.2.1 out.2.2⟩ := by
      change out.1=PairCode.ofAccepted J at y
      change (match guard N T.a with
        | some d => Slot.factor d
        | none => match guard N out.1.a with
          | some d => Slot.factor d
          | none => Slot.accepted ⟨out.1,readScalar N T.a out.2.1 out.2.2⟩)=_
      rw [hT,y]
      rfl
    rw [eq]
    cases hJ : guard N J.a with
    | some d => exact ⟨guard_proper J hJ,Or.inr ⟨rfl,rfl⟩⟩
    | none =>
      have tu := guard_succeeds.mp hT
      have ju := guard_succeeds.mp hJ
      exact ⟨rfl,ju,readScalar_ofBasis I T J out.2.1 out.2.2 basis det lead mid iu tu ju⟩

end PrivateChronological

set_option linter.hashCommand false in
#print axioms PrivateChronological.step_exact
