module

public import Lean

@[expose] public section

/-! Astra 6.2. Exact two-point evaluation support for binary forms. -/
namespace PairGeometry

-- The entries are the coefficients of X^d, X^(d-1)Y, ..., Y^d.
inductive Form : Nat → Type
  | scalar (c : Int) : Form 0
  | extend (head : Form d) (last : Int) : Form (d+1)

def value : Form d → Int → Int → Int
  | .scalar c, _, _ => c
  | @Form.extend k rest c, x, y => x * value rest x y + c*y^(k+1)

def plus : Form d → Form d → Form d
  | .scalar a, .scalar b => .scalar (a+b)
  | .extend f a, .extend g b => .extend (plus f g) (a+b)

def scale (c : Int) : Form d → Form d
  | .scalar a => .scalar (c*a)
  | .extend f a => .extend (scale c f) (c*a)

def timesY : Form d → Form (d+1)
  | .scalar c => .extend (.scalar 0) c
  | .extend f c => .extend (timesY f) c

def timesLinear (s t : Int) (f : Form d) : Form (d+1) :=
  plus (scale s (.extend f 0)) (scale t (timesY f))

def powerLinear (s t : Int) : (d : Nat) → Form d
  | 0 => .scalar 1
  | d+1 => timesLinear s t (powerLinear s t d)

theorem plusValue (f g : Form d) (x y : Int) : value (plus f g) x y = value f x y + value g x y := by
  induction f with
  | scalar => cases g; rfl
  | extend f _ ih =>
    cases g
    simp only [value, plus, ih, Int.mul_add, Int.add_mul]
    ac_rfl

theorem scaleValue (c : Int) (f : Form d) (x y : Int) : value (scale c f) x y = c*value f x y := by
  induction f with
  | scalar => rfl
  | extend f _ ih =>
    simp only [scale,value,ih,Int.mul_add]; ac_rfl

theorem yValue (f : Form d) (x y : Int) : value (timesY f) x y = y*value f x y := by
  induction f with
  | scalar => simp [timesY,value,Int.pow_succ,Int.pow_zero,Int.mul_comm]
  | @extend k f c ih =>
    simp only [timesY,value,ih, Int.mul_add, Int.pow_succ y (k+1)]
    ac_rfl

theorem linearValue (s t : Int) (f : Form d) (x y : Int) :
    value (timesLinear s t f) x y = (s*x+t*y)*value f x y := by
  rw [timesLinear,plusValue,scaleValue,scaleValue,yValue]
  change s*(x*value f x y + 0*y^(d+1)) + t*(y*value f x y) = _
  rw [Int.zero_mul, Int.add_zero, Int.add_mul]
  ac_rfl

theorem powerValue (s t : Int) (d : Nat) (x y : Int) :
    value (powerLinear s t d) x y = (s*x+t*y)^d := by
  induction d with
  | zero => simp only [powerLinear, value, Int.pow_zero]
  | succ d ih => simp only [powerLinear, linearValue, ih, Int.pow_succ]; ac_rfl

def Rel (m a b : Int) := ∃ k, a = b+m*k

theorem relSelf (m a : Int) : Rel m a a := ⟨0,by simp⟩

theorem relAdd (h : Rel m a b) (k : Rel m c e) : Rel m (a+c) (b+e) := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨i,rfl⟩ := k
  exact ⟨j+i, by simp only [Int.mul_add]; ac_rfl⟩

theorem relMul (h : Rel m a b) (k : Rel m c e) : Rel m (a*c) (b*e) := by
  obtain ⟨j,rfl⟩ := h
  obtain ⟨i,rfl⟩ := k
  exact ⟨b*i+j*e+m*j*i, by simp only [Int.mul_add, Int.add_mul]; ac_rfl⟩

theorem relPow (h : Rel m a b) (d : Nat) : Rel m (a^d) (b^d) := by
  induction d with
  | zero => simpa only [Int.pow_zero] using relSelf m 1
  | succ d ih => simpa only [Int.pow_succ] using relMul ih h

theorem valueRel (f : Form d) (hx : Rel m x X) (hy : Rel m y Y) :
    Rel m (value f x y) (value f X Y) := by
  induction f with
  | scalar => exact relSelf _ _
  | extend f c ih => exact relAdd (relMul hx ih) (relMul (relSelf _ _) (relPow hy _))

theorem powerMul (u a : Int) (d : Nat) : (u*a)^d = u^d*a^d := by
  induction d with
  | zero => simp only [Int.pow_zero, Int.one_mul]
  | succ d ih => rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]; ac_rfl

theorem homogeneous (f : Form d) (u x y : Int) : value f (u*x) (u*y) = u^d * value f x y := by
  induction f with
  | scalar => simp [value,Int.pow_zero]
  | @extend k f c ih =>
    simp only [value, ih, powerMul, Int.pow_succ u k, Int.mul_add]; ac_rfl

def det (a b A B : Int) := a*B-A*b
def slope (s t A B : Int) := s*A+t*B

theorem coords (a b A B s t : Int) (primitive : s*a+t*b = 1) :
    Rel (det a b A B) A (slope s t A B*a) ∧ Rel (det a b A B) B (slope s t A B*b) := by
  have ha := congrArg (fun z => z*A) primitive
  have hb := congrArg (fun z => z*B) primitive
  constructor
  · refine ⟨-t,?_⟩
    simp only [slope,det,Int.sub_eq_add_neg,Int.add_mul,Int.mul_add,Int.mul_neg,Int.neg_mul,Int.neg_neg,
      Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at ha ⊢
    omega
  · refine ⟨s,?_⟩
    simp only [slope,det,Int.sub_eq_add_neg,Int.add_mul,Int.mul_add,Int.mul_neg,Int.neg_mul,Int.neg_neg,
      Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at hb ⊢
    omega

theorem onePow (k : Nat) : (1:Int)^k=1 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih, Int.mul_one]

theorem image (a b A B s t S T : Int) (p1 : s*a+t*b=1) (p2 : S*A+T*B=1)
    (d : Nat) (v w : Int) :
    (∃ f : Form (d+1), value f a b = v ∧ value f A B = w) ↔
      Rel (det a b A B) w ((slope s t A B)^(d+1)*v) := by
  constructor
  · rintro ⟨f,rfl,rfl⟩
    obtain ⟨hx,hy⟩ := coords a b A B s t p1
    have h := valueRel f hx hy
    rwa [homogeneous] at h
  · rintro ⟨h,hh⟩
    let f := plus (scale v (powerLinear s t (d+1))) (scale h (timesLinear (-b) a (powerLinear S T d)))
    refine ⟨f,?_,?_⟩
    · have z : -b*a+a*b = 0 := by rw [Int.neg_mul, Int.mul_comm b]; omega
      simp [f, plusValue, scaleValue, linearValue, powerValue, p1, z, onePow]
    · have z : -b*A+a*B = det a b A B := by
        simp only [det,Int.sub_eq_add_neg,Int.neg_mul,Int.mul_comm b A]; ac_rfl
      simp only [f, plusValue,scaleValue, linearValue, powerValue, z, p2, onePow,Int.mul_one]
      rw [hh]
      unfold slope
      ac_rfl

-- Dividing two values by a common root prime changes the phase modulus from
-- det to det/q. Here q*k=det is signed, so no division by zero occurs.
theorem dividedPair (f : Form d) (x y X Y s t q k z w : Int)
    (primitive : s*x+t*y=1) (hq : q ≠ 0) (factor : det x y X Y=q*k)
    (first : value f x y=q*z) (second : value f X Y=q*w) :
    Rel k w ((slope s t X Y)^d*z) := by
  obtain ⟨hx,hy⟩ := coords x y X Y s t primitive
  obtain ⟨h,hh⟩ := valueRel f hx hy
  rw [homogeneous, first, second, factor] at hh
  refine ⟨h, Int.eq_of_mul_eq_mul_left hq ?_⟩
  rw [Int.mul_add, hh]
  ac_rfl

theorem shiftRel (q k U a b e f : Int) (hq : q ≠ 0) (base : Rel (q*k) b (U*a)) :
    Rel (q*k) (b+q*f) (U*(a+q*e)) ↔ Rel k f (U*e) := by
  obtain ⟨j,hbase⟩ := base
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i-j, Int.eq_of_mul_eq_mul_left hq ?_⟩
    rw [hbase] at hi
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm] at hi ⊢
    omega
  · rintro ⟨i,hi⟩
    refine ⟨j+i,?_⟩
    rw [hi,hbase]
    simp only [Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    ac_rfl

-- The exact pair of evaluated perturbations about one attainable base
-- value. Different residue classes neither disappear nor gain phases.
theorem shiftedImage (a b A B s t S T : Int) (p1 : s*a+t*b=1) (p2 : S*A+T*B=1)
    (d : Nat) (base : Form (d+1)) (q k e f : Int) (hq : q ≠ 0) (factor : det a b A B = q*k) :
    (∃ row : Form (d+1), value row a b = value base a b+q*e ∧
      value row A B = value base A B+q*f) ↔ Rel k f ((slope s t A B)^(d+1)*e) := by
  have hb := (image a b A B s t S T p1 p2 d _ _).mp ⟨base,rfl,rfl⟩
  rw [factor] at hb
  rw [image a b A B s t S T p1 p2, factor]
  exact shiftRel q k _ _ _ _ _ hq hb

-- Both differences are integer multiples of their expected steps, even
-- when the common root prime divides the original determinant repeatedly.
theorem commonStep (q h r s z w : Int) (unit : r*q+s*h=1) (link : q*z=h*w) :
    ∃ e : Int, z=h*e ∧ w=q*e := by
  refine ⟨r*w+s*z,?_,?_⟩
  · calc
      z = (r*q+s*h)*z := by rw [unit,Int.one_mul]
      _ = r*(q*z)+s*(h*z) := by rw [Int.add_mul]; ac_rfl
      _ = h*(r*w+s*z) := by rw [link,Int.mul_add]; ac_rfl
  · calc
      w = (r*q+s*h)*w := by rw [unit,Int.one_mul]
      _ = r*(q*w)+s*(h*w) := by rw [Int.add_mul]; ac_rfl
      _ = q*(r*w+s*z) := by rw [← link,Int.mul_add]; ac_rfl

-- The full support of (F(P)/q,F(P')/q) on the root lattice:
-- ci are the evaluations of F0 and hi are the spacings 2G(Pi).
theorem conditionedImage (a b A B s t S T : Int) (p1 : s*a+t*b=1) (p2 : S*A+T*B=1)
    (d : Nat) (base : Form (d+1)) (q k c1 c2 h1 h2 z1 z2 : Int)
    (hq : q ≠ 0) (factor : det a b A B = q*k)
    (unit1 : ∃ r s : Int, r*q+s*h1=1) (unit2 : ∃ r s : Int, r*q+s*h2=1)
    (base1 : c1+h1*value base a b=q*z1) (base2 : c2+h2*value base A B=q*z2) (x y : Int) :
    (∃ row : Form (d+1), c1+h1*value row a b=q*x ∧ c2+h2*value row A B=q*y) ↔
    ∃ e f : Int, x=z1+h1*e ∧ y=z2+h2*f ∧ Rel k f ((slope s t A B)^(d+1)*e) := by
  constructor
  · rintro ⟨row,hx,hy⟩
    obtain ⟨r1,s1,hbe1⟩ := unit1
    obtain ⟨r2,s2,hbe2⟩ := unit2
    have link1 : q*(x-z1)=h1*(value row a b-value base a b) := by rw [Int.mul_sub,Int.mul_sub]; omega
    have link2 : q*(y-z2)=h2*(value row A B-value base A B) := by rw [Int.mul_sub,Int.mul_sub]; omega
    obtain ⟨e,he,he'⟩ := commonStep _ _ _ _ _ _ hbe1 link1
    obtain ⟨f,hf,hf'⟩ := commonStep _ _ _ _ _ _ hbe2 link2
    refine ⟨e,f,by omega,by omega,?_⟩
    apply (shiftedImage _ _ _ _ _ _ _ _ p1 p2 d base q k e f hq factor).mp
    exact ⟨row,by omega,by omega⟩
  · rintro ⟨e,f,rfl,rfl,phase⟩
    obtain ⟨row,hx,hy⟩ := (shiftedImage _ _ _ _ _ _ _ _ p1 p2 d base q k e f hq factor).mpr phase
    refine ⟨row,?_,?_⟩
    · rw [hx,Int.mul_add,← Int.add_assoc,base1,Int.mul_add]; ac_rfl
    · rw [hy,Int.mul_add,← Int.add_assoc,base2,Int.mul_add]; ac_rfl

theorem slopeUnit (a b A B s t S T q k : Int) (p1 : s*a+t*b=1) (p2 : S*A+T*B=1)
    (factor : det a b A B=q*k) : Rel k (slope s t A B*(S*a+T*b)) 1 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := coords a b A B s t p1
  rw [factor] at hi hj
  let u := slope s t A B
  change A=u*a+q*k*i at hi
  change B=u*b+q*k*j at hj
  have hh : S*(u*a+q*k*i)+T*(u*b+q*k*j)=1 := by rw [← hi,← hj]; exact p2
  refine ⟨-(q*(S*i+T*j)),?_⟩
  change u*(S*a+T*b)=_
  simp only [Int.mul_add, Int.add_mul, Int.mul_neg,Int.neg_add,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] at hh ⊢
  omega

theorem divisorRel (p m a b : Int) (pm : p ∣ m) (h : Rel m a b) : p ∣ a ↔ p ∣ b := by
  obtain ⟨j,rfl⟩ := h
  exact Int.dvd_add_left (Int.dvd_trans pm (Int.dvd_mul_right _ j))

-- Every divisor of the divided determinant has identical divisibility on
-- the two homogeneous values after root division, including prime powers.
theorem commonContent (f : Form d) (a b A B s t S T q k z w p : Int)
    (p1 : s*a+t*b=1) (p2 : S*A+T*B=1) (hq : q ≠ 0) (factor : det a b A B=q*k)
    (first : value f a b=q*z) (second : value f A B=q*w) (pk : p ∣ k) :
    p ∣ w ↔ p ∣ z := by
  let u := slope s t A B
  let v := S*a+T*b
  have pair : Rel k w (u^d*z) := dividedPair f _ _ _ _ _ _ _ _ _ _ p1 hq factor first second
  have unit : Rel k (u*v) 1 := slopeUnit _ _ _ _ _ _ _ _ _ _ p1 p2 factor
  have inv := relPow unit d
  rw [powerMul,onePow] at inv
  have remove := relMul inv (relSelf k z)
  rw [Int.one_mul] at remove
  rw [divisorRel _ _ _ _ pk pair]
  constructor
  · intro h
    have hv := Int.dvd_trans h (Int.dvd_mul_right (u^d*z) (v^d))
    apply (divisorRel _ _ _ _ pk remove).mp
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hv
  · intro h
    exact Int.dvd_trans h (Int.dvd_mul_left _ _)

#print axioms commonContent
#print axioms conditionedImage
#print axioms image
#print axioms dividedPair
end PairGeometry
